module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.BoxMatch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Pair
import OAI.ArithmeticGeometry.Langlands.MatchingDepthBounds

/-!
# Contact of pools

Multiplying physical branches of embeddings extending one embedding of a
subfield gives, up to a unit, the branch of the subfield in the larger
order. Thus two pool products have a matched depth. For the price formula
calculate it using just one factor on the source side.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Price

open ArithmeticGeometry.Langlands

open _root_.NumberField AinfOrder

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

/-- Product branch of the pool. We define with a type product since
`pool` here is a set. -/
def poolSeed [NumberField K] (σ : K →+* Cp p) (S : Subgroup Gal(K/ℚ)) (i : ℤ)
    (g : Gal(K/ℚ)) : AinfOrder p K := by
  letI := Fintype.ofFinite (pool S g)
  exact ∏ h : pool S g, branch p (Fσ σ (h.val)⁻¹) (-i)

variable [NumberField K] {σ : K →+* Cp p} {S : Subgroup Gal(K/ℚ)}

theorem poolSeed_eq (i : ℤ) (g : Gal(K/ℚ)) [Fintype (pool S g)] :
    poolSeed σ S i g = ∏ h : pool S g, branch p (Fσ σ (h.val)⁻¹) (-i) := by
  unfold poolSeed
  rw [Subsingleton.elim (Fintype.ofFinite (pool S g)) ‹_›]

section

variable {L : Type} [Field L] (f : L →+* K)
  (hf : ∀ a : Gal(K/ℚ), a ∈ S ↔ ∀ x, a (f x) = f x)
include hf

theorem pool_comp (σ : K →+* Cp p) (g h : Gal(K/ℚ)) :
    g ∈ pool S h ↔ (Fσ σ g⁻¹).comp f = (Fσ σ h⁻¹).comp f := by
  change g*h⁻¹ ∈ S ↔ _
  rw [hf, RingHom.ext_iff]
  change (∀ x, g (h⁻¹ (f x)) = f x) ↔
      ∀ x, σ (g⁻¹ (f x)) = σ (h⁻¹ (f x))
  apply forall_congr'
  intro x
  rw [σ.injective.eq_iff, ← g.injective.eq_iff (a := g⁻¹ (f x))]
  simp [eq_comm]

variable [NumberField L] [IsGalois ℚ K] [BoxBranchAPI]

theorem poolSeed_associated (i : ℤ) (g : Gal(K/ℚ)) :
    Associated (poolSeed σ S i g)
      (map p f (branch p ((Fσ σ g⁻¹).comp f) (-i))) := by
  let e := Equiv.ofBijective (fun h : Gal(K/ℚ) ↦ Fσ σ h⁻¹)
    ((Fσ_bijective σ).comp (Equiv.inv _).bijective)
  let T := {τ : K →+* Cp p // τ.comp f = (Fσ σ g⁻¹).comp f}
  let e' : (pool S g) ≃ T := e.subtypeEquiv (fun h ↦ pool_comp f hf σ h g)
  let := Fintype.ofFinite (pool S g)
  let := Fintype.ofEquiv _ e'
  have he : poolSeed σ S i g = ∏ τ : T, branch p τ.val (-i) := by
    rw [poolSeed_eq]
    exact e'.prod_comp (fun τ ↦ branch p τ.val (-i))
  rw [he]
  exact BoxBranchAPI.extension ..

theorem poolSeed_match_of_match {i j : ℤ} {g h : Gal(K/ℚ)} {r : ℚ}
    (hm : BoxMatch p (branch p ((Fσ σ g⁻¹).comp f) (-i))
      (branch p ((Fσ σ h⁻¹).comp f) (-j)) r) :
    BoxMatch p (poolSeed σ S i g) (poolSeed σ S j h) r :=
  (hm.map (map p f)).associated (poolSeed_associated f hf i g).symm
    (poolSeed_associated f hf j h).symm

end

variable [IsGalois ℚ K] [BoxBranchAPI] {i j : ℤ} {g h : Gal(K/ℚ)}

theorem poolSeed_match (hne : i ≠ j ∨ g ∉ pool S h) :
    ∃ r, BoxMatch p (poolSeed σ S i g) (poolSeed σ S j h) r := by
  let L := IntermediateField.fixedField S
  let f := algebraMap L K
  have hf (a : Gal(K/ℚ)) : a ∈ S ↔ ∀ x, a (f x) = f x := by
    have eq : L.fixingSubgroup = S := IntermediateField.fixingSubgroup_fixedField S
    rw [← eq, IntermediateField.mem_fixingSubgroup_iff]
    exact ⟨fun ha x ↦ ha _ x.property, fun ha x hx ↦ ha ⟨x,hx⟩⟩
  have d := (BoxBranchAPI.branch _ _).match_exists
    (Or.imp (not_congr (pool_comp f hf σ g h)).mp
      (fun hn : i ≠ j ↦ (neg_injective.ne hn)) hne.symm)
  exact d.imp (fun _ ↦ poolSeed_match_of_match f hf)

variable {v : FinPlace K}

theorem poolSeed_depth (hp : PlaceNorm v σ) (hne : i ≠ j ∨ g ∉ pool S h)
    {r : ℚ} (hr : BoxMatch p (poolSeed σ S i g) (poolSeed σ S j h) r) :
    (r:ℝ) * Real.log p = (p:ℝ)^i * poolCoeff (coeff v) S (j-i) g h := by
  have dv : branch p (Fσ σ g⁻¹) (-i) ∣ poolSeed σ S i g := by
    let := Fintype.ofFinite (pool S g)
    have hg : g ∈ pool S g := by change g*g⁻¹ ∈ S; simp
    rw [poolSeed_eq]
    have hd := Finset.dvd_prod_of_mem (fun b : pool S g ↦ branch p (Fσ σ (b.val)⁻¹) (-i))
      (Finset.mem_univ ⟨g, hg⟩)
    exact hd
  have hr' := BoxMatch.of_mem hr.nonneg
    (boxSlice_mono p dv le_rfl hr.mem) (boxPair_mono dv dvd_rfl hr.scale)
  let := Fintype.ofFinite (pool S h)
  choose q hq hq' using fun b : pool S h ↦ match_coeff hp
    (hne.symm.imp_left fun hn ↦ show g ≠ b.val from fun e ↦ hn (e ▸ b.property))
  rw [poolSeed_eq] at hr'
  have eq := hr'.unique (BoxBranchAPI.branch _ _).letter
    (BoxMatch.prod Finset.univ fun b _ ↦ hq b)
  rw [eq, Rat.cast_sum, Finset.sum_mul, poolCoeff, tsum_fintype, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ hq' b

theorem pooled (hp : PlaceNorm v σ) (hne : j ≠ 0 ∨ g ∉ pool S h) :
    ∃ r, BoxMatch p (poolSeed σ S i g) (poolSeed σ S (i+j) h) r ∧
      (r:ℝ) * Real.log p = (p:ℝ)^i * poolCoeff (coeff v) S j g h := by
  have hne' := hne.imp_left (show j ≠ 0 → i ≠ i+j by simp)
  obtain ⟨r,hr⟩ := poolSeed_match (σ := σ) hne'
  exact ⟨r,hr,by simpa using poolSeed_depth hp hne' hr⟩

theorem pooled_restrict {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (hp : PlaceNorm v σ) (f : L →+* K)
    (hf : ∀ a : Gal(K/ℚ), a ∈ S ↔ ∀ x, a (f x) = f x)
    {g' h' : Gal(L/ℚ)}
    (hg : ∀ x, g (f x) = f (g' x)) (hh : ∀ x, h (f x) = f (h' x))
    (hne : j ≠ 0 ∨ g ∉ pool S h) :
    poolCoeff (coeff v) S j g h = coeff (v.restrict f) j g' h' := by
  have c (a : Gal(K/ℚ)) {a' : Gal(L/ℚ)} (ha : ∀ x, a (f x) = f (a' x)) :
      Fσ (σ.comp f) a'⁻¹ = (Fσ σ a⁻¹).comp f := by
    ext x
    change σ (f (a'⁻¹ x)) = σ (a⁻¹ (f x))
    congr 1
    apply a.injective
    simp [ha]
  have hne' : g' ≠ h' ∨ 0 ≠ j := by
    rw [pool_comp f hf σ, ← c g hg, ← c h hh] at hne
    exact hne.symm.imp (fun hn e ↦ hn (by rw [e])) Ne.symm
  obtain ⟨r, hr, eq⟩ := match_coeff (hp.restrict f) hne'
  rw [c g hg, c h hh] at hr
  have e := poolSeed_depth hp (hne.imp_left Ne.symm)
    (poolSeed_match_of_match f hf hr)
  simpa using e.symm.trans eq

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Price
