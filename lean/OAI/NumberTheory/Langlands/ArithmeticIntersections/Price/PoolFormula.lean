module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PoolMatch
import OAI.ArithmeticGeometry.Langlands.PlaceEmbedding

/-!
Subfield contact formula on any two different pooling legs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open ArithmeticGeometry.Langlands

open _root_.NumberField AinfOrder

variable {p : ℕ} [Fact p.Prime] [BoxBranchAPI]
  {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

private theorem sheet_restrict (f : L →+* K) {σ τ : K →+* Cp p} {i j : ℤ}
    (e : sheet p σ i = sheet p τ j) :
    sheet p (σ.comp f) i = sheet p (τ.comp f) j := by
  wlog hij : i ≤ j
  · exact (this f e.symm (le_of_not_ge hij)).symm
  rw [(BoxBranchAPI.branch ..).sheet_iff _ _ hij] at e ⊢
  exact fun x => e (RingOfIntegers.mapRingHom f x)

omit [BoxBranchAPI] in
private theorem place {σ τ : L →+* Cp p} {v w} (hs : PlaceNorm v σ)
    (ht : PlaceNorm w τ) {i j : ℤ} (e : sheet p σ i = sheet p τ j) : v = w := by
  apply PlaceNorm.unique _ ht
  apply hs.of_equiv
  intro x
  have h : (algebraMap _ _ x) ∈ sheet p τ j ↔ (algebraMap _ _ x) ∈ sheet p σ i := by rw [e]
  simpa [sheet, eval_right] using h

def poolMap (f : L →+* K) (g : Gal(K/ℚ)) : L →+* K :=
  g.symm.toRingHom.comp f

variable [IsGalois ℚ K]

theorem poolFormula (v : FinPlace K) (S : Subgroup Gal(K/ℚ)) (f : L →+* K)
    (hf : ∀ a : Gal(K/ℚ), a ∈ S ↔ ∀ x, a (f x) = f x)
    {g h : Gal(K/ℚ)} {j : ℤ} (hm : ∃ b ∈ pool S h, Matched v j g b)
    (hne : j ≠ 0 ∨ g ∉ pool S h) :
    let w := v.restrict (poolMap f g)
    w = v.restrict (poolMap f h) ∧
    (j ≠ 0 → poolCoeff (coeff v) S j g h =
      logPrime v.p / w.absRamIdx * min 1 (Real.exp (j * logPrime v.p))) ∧
    (j = 0 → ∀ π : 𝓞 L, w.intValuation π = WithZero.exp (-1) →
      let x := poolMap f g π - poolMap f h π
      x ≠ 0 ∧ poolCoeff (coeff v) S j g h = -Real.log (v.toPlace.abv x)) := by
  intro w
  let p := v.p.val
  have pp : 0 < (p : ℝ) := by exact_mod_cast v.p.property.pos
  have : Fact p.Prime := ⟨v.p.property⟩
  obtain ⟨σ, hp⟩ := PlaceNorm.exists_embedding (p := p) v rfl
  let G a := (Fσ σ (a⁻¹)).comp f
  have hw : PlaceNorm w (G g) := hp.restrict (poolMap f g)
  have hs : sheet p (G g) (-0) = sheet p (G h) (-j) := by
    obtain ⟨b, hb, hm⟩ := hm
    rw [show G h = G b from ((pool_comp f hf σ b h).mp hb).symm]
    exact sheet_restrict f ((sheet_iff hp ..).mpr (by simpa))
  have depth {r : ℚ} (hm : BoxMatch p (branch p (G g) (-0)) (branch p (G h) (-j)) r) :
      poolCoeff (coeff v) S j g h = r * Real.log p := by
    simpa using (poolSeed_depth hp (hne.imp_left Ne.symm)
      (poolSeed_match_of_match f hf hm)).symm
  refine ⟨place hw (hp.restrict (poolMap f h)) hs, ?_, ?_⟩
  · intro hj
    obtain ⟨π, hu⟩ := hw.uniform_exists
    rw [depth ((BoxBranchAPI.sheet hu _).match_diff_index hs (neg_injective.ne hj.symm)),
      show logPrime v.p = Real.log p from rfl, ← Real.log_zpow, Real.exp_log (zpow_pos pp _)]
    simp only [neg_neg, zpow_zero, Rat.cast_div, Rat.cast_min, Rat.cast_one,
      Rat.cast_zpow, Rat.cast_natCast]
    ring
  · rintro rfl π hπ x
    obtain ⟨r,hr⟩ := (BoxBranchAPI.branch (G g) (-0)).match_exists (k := -0)
      (Or.inl ((pool_comp f hf σ g h).not.mp (hne.resolve_left (by simp))))
    have n := ((BoxBranchAPI.sheet (hw.uniform hπ) _).match_eq_index hs r).mp hr
    have e : v.toPlace.abv x = pRad p r := by
      rw [← hp, show σ x = G g π - G h π from map_sub σ .., n, neg_zero, zpow_zero, one_mul]
    refine ⟨fun hz => (pRad_pos p r).ne (by rw [← e, hz, map_zero]), ?_⟩
    rw [depth hr, e, pRad, Real.log_rpow pp, neg_mul, neg_neg]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
