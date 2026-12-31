module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Displaced
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Guard.GuardBudget
import OAI.NumberTheory.Langlands.GField.ContactTwo

/-!
# Sharp mask budget for the Kummer mesh

Guard cost on a short seam of height `b`, splitting one color from its
complement. Compared with `MaskCost`, get leading coefficient arbitrarily
close to 1 by slicing the single-color side; no saving needed at infinity.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Classical Filter

variable (F : GField)

/-- Guard duration at a finite place. -/
@[expose] public def meshFee (b : ℝ) (r : ℕ) (p : Nat.Primes) : ℝ :=
  logPrime p * ((r:ℝ)⁻¹ * b + b) * (F.toll p + r * min 2 (F.toll p))

private def maxFee : Pin :=
  Pin.purse (fun p => logPrime p * min 2 (F.toll p)) (by
    filter_upwards [F.eventually_toll] with _ hp; simp [hp]) 2

private def baseFee (d : F.G) : Place F → ℝ
  | .finite v => v.contact d
  | .infinite _ => 2

private lemma base_nonneg (d : F.G) : ∀ v, 0 ≤ baseFee F d v
  | .finite _ => FinPlace.contact_nonneg ..
  | .infinite _ => by simp [baseFee]

private lemma base_le (d : F.G) (x : PinPoint) :
    baseFee F d (x.place F.toLField) ≤ maxFee F x := by
  have h := (x.rational_place F.toLField).symm
  cases hv : x.place F.toLField with
  | infinite v =>
    rw [hv,Place.restrict_infinite] at h
    erw [maxFee,Pin.purse_infinite _ _ _ h]; exact le_rfl
  | finite v =>
    rw [hv,Place.restrict_finite] at h
    erw [maxFee,Pin.purse_finite _ _ _ h, FinPlace.p_restrict]
    rcases min_choice 2 (F.toll v.p) with h|h <;> rw [h]
    · exact F.contact_le v d
    · rw [← F.sum_contact v]
      exact Finset.single_le_sum (f := v.contact) (fun _ _ => v.contact_nonneg _)
        (Finset.mem_univ d)

private lemma maxFee_nonneg : 0 ≤ maxFee F :=
  fun x => (base_nonneg F 1 _).trans (base_le F 1 x)

private def pairFee (d : F.G) : Pin :=
  ⟨fun x => baseFee F d (x.place F.toLField), (show Pin.Good _ from ⟨by
    filter_upwards [(maxFee F).finite] with _ hv x hx
    exact le_antisymm ((base_le F d x).trans (hv x hx).le) (base_nonneg F d _), by
    filter_upwards [eventually_ge_atTop F.toLField] with _ h x y hxy
    dsimp only at hxy ⊢
    rw [← x.restrict_place h, ← y.restrict_place h, hxy]⟩)⟩

private lemma fee (d : F.G) {t : ℝ} (ht : 0 ≤ t) :
    DisplacementFee F {d} t (t • pairFee F d) where
  nonneg _ := mul_nonneg ht (base_nonneg F d _)
  finite {x} _ h := by
    rw [Finset.sum_singleton]
    change _ ≤ t * baseFee F d (x.place _)
    rw [h]
    exact le_rfl
  infinite {x} _ h _ := by
    change _ ≤ t * baseFee F d (x.place _)
    rw [h,mul_comm]
    exact le_rfl

private def total (t : ℝ) (r : ℕ) : Pin :=
  r • t • maxFee F + ∑ d ∈ Finset.univ.erase 1, t • pairFee F d

private lemma total_nonneg {t : ℝ} (ht : 0 ≤ t) (r : ℕ) : 0 ≤ total F t r :=
  add_nonneg (nsmul_nonneg (smul_nonneg ht (maxFee_nonneg F)) _)
    (Finset.sum_nonneg fun d _ => (fee F d ht).nonneg)

private lemma finite (b : ℝ) (r : ℕ) {x : PinPoint} {v} (hv : x.rational = .finite v) :
    total F ((r:ℝ)⁻¹*b+b) r x = meshFee F b r v.p := by
  have h := (x.rational_place F.toLField).trans hv
  cases hw : x.place F.toLField with
  | infinite w => rw [hw,Place.restrict_infinite] at h; contradiction
  | finite w =>
    rw [hw,Place.restrict_finite] at h
    have hp : v.p = w.p := by rw [← Place.finite.inj h, FinPlace.p_restrict]
    have he (d) : pairFee F d x = w.contact d := by
      change baseFee F d (x.place _) = _
      rw [hw]
      rfl
    simp only [total,Voice.add_apply,Voice.nsmul_apply,nsmul_eq_mul,Voice.sum_apply,
      Voice.smul_apply,he]
    erw [maxFee,Pin.purse_finite _ _ _ hv,hp,← Finset.mul_sum, Finset.sum_erase _ w.contact_one,
      F.sum_contact,meshFee]
    ring

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

private lemma residual (e : Seam K) (σ : F.G) :
    (∑ d ∈ Finset.univ.erase (1 : F.G), e.piece F (d⁻¹ * σ)) = e - e.piece F σ := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),inv_one,one_mul]
  congr 1
  exact ((Equiv.inv F.G).trans (Equiv.mulRight σ)).sum_comp (e.piece F) |>.trans (e.sum_piece F)

variable [MeasurableSpace K] [BorelSpace K] {R : Type} [Ring R]

public theorem DisplacementGuard.mesh {A : Fabric R (Paint K)} (h : DisplacementGuard A)
    {i j : ℕ} (hij : i ≠ j) {e : Seam K} {l u b : ℝ} (he : e.Sash l u b)
    {r : ℕ} (hr : 0 < r) :
    ∃ g : Pin, 0 ≤ g ∧
      (∀ ⦃x : PinPoint⦄ ⦃v⦄, x.rational = .finite v → g x = meshFee F b r v.p) ∧
      ∀ σ : F.G, A.Guard {seam i j (e.piece F σ), seam i j (e - e.piece F σ)}
        (mark i (Pole.pin K g)) := by
  let t := (r:ℝ)⁻¹*b+b
  have hb := he.thick
  have ht : 0 ≤ t := by unfold t; positivity
  refine ⟨total F t r, total_nonneg F ht r, fun _ _ => finite F b r, fun σ => ?_⟩
  let c := (r:ℝ)⁻¹ • e.piece F σ
  have hc : c.Sash l u ((r:ℝ)⁻¹*b) := (he.piece F σ).smul (by positivity)
  have hm : c.MonoHue F σ := (e.monoHue_piece F σ).smul _
  have hr' : r • c = e.piece F σ := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    exact smul_inv_smul₀ (by positivity) _
  rw [← residual F, ← hr', total, map_add, map_add, map_nsmul, map_nsmul, map_nsmul,
    map_sum, map_sum, map_sum]
  refine Fabric.Guard.budget (seam_nonneg hc.nonneg)
    (fun d _ => seam_nonneg (he.piece F (d⁻¹ * σ)).nonneg) (fun d hd => ?_) ?_ (fun d _ => ?_) r
  · refine h.guard hij hc (he.piece F _) ⟨?_,?_⟩ (fee F d ht)
    · exact mt Finset.mem_singleton.mp (Finset.mem_erase.mp hd).1.symm
    · intro x y hx hy
      rw [hm x hx, e.monoHue_piece F _ y hy, mul_inv_rev, inv_inv, mul_inv_cancel_left]
      exact Finset.mem_singleton_self _
  · rw [mark_nonneg, Pole.pin_nonneg]
    exact smul_nonneg ht (maxFee_nonneg F)
  · rw [mark_le_mark, ← sub_nonneg, ← map_sub, Pole.pin_nonneg, sub_nonneg]
    intro x
    exact mul_le_mul_of_nonneg_left (base_le F d x) ht

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
