module
public import OAI.NumberTheory.BSD.C05.Var.Border.Curve
public import OAI.NumberTheory.BSD.C05.Var.Border.Compare
import OAI.NumberTheory.RankCircuits.Cash.Field

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C05

open scoped Matrix

variable {ι κ : Bool → Type} {b : Bool}

namespace Plot

/-- Subtract the Schur correction in a single block. -/
def lag (A : DWidth ι) (b) (p : ι b → ℝ) (s : ℝ) :=
  A - DWidth.single b (s⁻¹ • Herm.outer p)

theorem curve_lag (f : DWidth ι → ℝ) (A) (b) (p) {s} (hs : 0 < s) :
    curve f A b p s = s * f (lag A b p s) := curve_pos f A b p hs

theorem lag_res (A : DWidth ι) (b p s) (e : DInc κ ι) :
    (lag A b p s).res e = lag (A.res e) b (p ∘ e b) s := by
  funext k
  simp only [DWidth.res_apply, lag, Pi.sub_apply]
  by_cases hk : k = b
  · subst k
    rw [DWidth.single_same, DWidth.single_same]
    rfl
  · rw [DWidth.single_ne hk, DWidth.single_ne hk, sub_zero, sub_zero]

private theorem lag_comm (A : DWidth ι) (p c : ι b → ℝ) {s r h : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hd : 0 < r*s - h^2) :
    lag (lag A b c s) b (p - (h/s) • c) (r-h^2/s) =
      lag (lag A b p r) b (c - (h/r) • p) (s-h^2/r) := by
  rw [show r-h^2/s = (r*s-h^2)/s by cash, show s-h^2/r = (r*s-h^2)/r by cash]
  funext k
  simp only [lag, Pi.sub_apply]
  by_cases hk : k = b
  · subst k
    apply Herm.ext
    intro i j
    simp only [DWidth.single_same, Herm.sub_apply, Herm.smul_apply, Herm.outer_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_trivial]
    generalize hd' : r*s - h^2 = d at *
    field_simp
    subst d
    ring
  · simp only [DWidth.single_ne hk]

end Plot

namespace DWidth
open DPlus Plot

variable (A : DWidth (DPlus ι b))

/-- Final cross column. -/
def last : ι b → ℝ := fun i => A b (.inl i) (tip ι b)

/-- Final diagonal entry. -/
def pivot : ℝ := A b (tip ι b) (tip ι b)

theorem lag_last (c : DPlus ι b b → ℝ) (s) :
    (lag A b c s).last = A.last - (c (tip ι b)/s) • (c ∘ Sum.inl) := by
  funext i
  simp only [lag, last, Pi.sub_apply, single_same, Herm.sub_apply, Herm.smul_apply,
    Herm.outer_apply, star_trivial, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
  ring

theorem lag_pivot (c : DPlus ι b b → ℝ) (s) :
    (lag A b c s).pivot = A.pivot - c (tip ι b)^2 / s := by
  simp only [lag, pivot, Pi.sub_apply, single_same, Herm.sub_apply, Herm.smul_apply,
    Herm.outer_apply, star_trivial, smul_eq_mul]
  ring

end DWidth

namespace Plot

/-- One-spectator extension formula with multiplier. -/
def Turns (f : DWidth ι → ℝ) (g : DWidth (DPlus ι b) → ℝ) (m : ℝ) : Prop :=
  ∀ A, g A = m * curve f (A.res .inl) b A.last A.pivot

variable {f : DWidth ι → ℝ} {g : DWidth (DPlus ι b) → ℝ} {m : ℝ} (h : Turns f g m)
variable {A : DWidth (DPlus ι b)}

include h

theorem Turns.same (hr : 0 < A.pivot) (c : DPlus ι b b → ℝ) (s : ℝ) :
    curve g A b c s = (m * A.pivot) *
      curve f (lag (A.res .inl) b A.last A.pivot) b
        ((c ∘ Sum.inl) - (c (DPlus.tip ι b)/A.pivot) • A.last)
        (s - c (DPlus.tip ι b)^2 / A.pivot) := by
  rcases le_or_gt s 0 with hs|hs
  · rw [curve_nonpos _ _ _ _ hs, curve_nonpos _ _ _ _ (by cash), mul_zero]
  rw [curve_lag _ _ _ _ hs, h, lag_res, A.lag_last, A.lag_pivot]
  rcases le_or_gt (A.pivot*s - c (DPlus.tip ι b)^2) 0 with hd|hd
  · rw [curve_nonpos _ _ _ _ (by cash), curve_nonpos _ _ _ _ (by cash), mul_zero, mul_zero, mul_zero]
  rw [curve_lag _ _ _ _ (by cash), curve_lag _ _ _ _ (by cash),
    show c ∘ DInc.inl b = c ∘ Sum.inl from rfl,
    lag_comm (A.res .inl) A.last (c ∘ Sum.inl) hs hr hd]
  rw [← mul_assoc m, ← mul_assoc s, ← mul_assoc (m * A.pivot)]
  exact congrArg (· * _) (by cash)

theorem Turns.diff {i} (hi : i ≠ b) (hr : 0 < A.pivot) (c : DPlus ι b i → ℝ) (s : ℝ) :
    curve g A i c s = (m * A.pivot) *
      curve f (lag (A.res .inl) b A.last A.pivot) i (c ∘ Sum.inl) s := by
  rcases le_or_gt s 0 with hs|hs
  · rw [curve_nonpos _ _ _ _ hs, curve_nonpos _ _ _ _ hs, mul_zero]
  have he : lag A i c s b = A b := by
    rw [lag, Pi.sub_apply, DWidth.single_ne hi.symm, sub_zero]
  have hel : (lag A i c s).last = A.last := by unfold DWidth.last; rw [he]
  have her : (lag A i c s).pivot = A.pivot := by rw [DWidth.pivot, he]; rfl
  rw [curve_lag _ _ _ _ hs, curve_lag _ _ _ _ hs, h, lag_res,
    hel, her, curve_lag _ _ _ _ hr,
    show c ∘ DInc.inl i = c ∘ Sum.inl from rfl, lag, lag, lag, lag,
    sub_right_comm]
  ac_rfl

end Plot

namespace DWidth

open DPlus Plot

variable (A : DWidth ι) (p : ι b → ℝ) (m a : ℝ)

def advanced :=
  A.advance b p m + tick ι b (a/m)

theorem tick_zero (ι) (b) : tick ι b 0 = 0 := by simp [tick, single_zero]

theorem advanced_zero :
    A.advanced p m 0 = A.advance b p m := by simp [advanced, tick_zero]

theorem advanced_pivot :
    (A.advanced p m a).pivot = (1+a)/m := by
  simp only [advanced, pivot, Pi.add_apply, tick, advance_self, single_same, Herm.add_apply,
    Herm.smul_apply, Herm.outer_apply, tip, plusCol_inr, smul_eq_mul, star_trivial]
  rw [Herm.pad_out_left _ _ (by simp)]
  ring

theorem advanced_last :
    (A.advanced p m a).last = m⁻¹ • p := by
  funext i
  simp only [advanced, last, Pi.add_apply, tick, advance_self, single_same, Herm.add_apply,
    Herm.smul_apply, Herm.outer_apply, tip, plusCol_inr, smul_eq_mul, star_trivial,
    plusCol_inl, Pi.smul_apply, Pi.zero_apply]
  rw [Herm.pad_out_right _ _ _ (by simp)]
  ring

variable {m a}

theorem advanced_lag (hm : 0 < m) (ha : 0 < 1 + a) :
    lag ((A.advanced p m a).res .inl) b (m⁻¹ • p) ((1+a)/m) =
      A + single b ((a/(1+a)/m) • Herm.outer p) := by
  funext k
  simp only [lag, res_apply, advanced, tick, advance, Pi.sub_apply, Pi.add_apply, pad_apply,
    DInc.inl_apply]
  by_cases hk : k = b
  · subst k
    rw [single_same, single_same, single_same, single_same]
    apply Herm.ext
    intro i j
    rw [Herm.sub_apply, Herm.res_apply, Herm.add_apply, Herm.add_apply, Herm.pad_in]
    simp only [Herm.add_apply, Herm.smul_apply,
      Herm.outer_apply, Function.Embedding.inl_apply, plusCol_inl, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul, star_trivial]
    field_simp
    ring
  · simp only [single_ne hk, add_zero, sub_zero]
    exact Herm.ext (Herm.pad_in _ _)

theorem advance_pivot :
    (A.advance b p m).pivot = m⁻¹ := by
  rw [← advanced_zero, advanced_pivot, add_zero, one_div]

theorem advance_lag (hm : 0 < m) :
    lag ((A.advance b p m).res .inl) b (A.advance b p m).last
      (A.advance b p m).pivot = A := by
  rw [← advanced_zero, advanced_pivot, advanced_last, advanced_lag _ _ hm (by cash)]
  simp [single_zero]

end DWidth

namespace Plot

variable {f : DWidth ι → ℝ} {g : DWidth (DPlus ι b) → ℝ}

theorem Turns.advance {k m : ℝ} (h : Turns f g k) (A) (p) (hm : 0 < m) :
    g (DWidth.advance A b p m) = k * (m⁻¹ * f A) := by
  rw [h, curve_lag (hs := by rw [DWidth.advance_pivot]; exact inv_pos.mpr hm),
    DWidth.advance_lag _ _ hm, DWidth.advance_pivot]

end Plot

namespace Border

open Matrix DPlus

variable [∀ b, Fintype (κ b)] (B : Border ι κ) (p : ι b → ℝ) (u : κ b → ℝ) (m : ℝ)

private theorem advance_cross (q : κ b → ℝ) :
    (B.advance b p u m).C b *ᵥ q =
      (((B b).pad .inl).C *ᵥ q) + m⁻¹ • ((u ⬝ᵥ q) • plusCol p) := by
  rw [C_apply, advance_self, Cell.add_C, Cell.smul_C, Cell.outer_C,
    add_mulVec, smul_mulVec, vecMulVec_mulVec]
  rw [op_smul_eq_smul]

theorem advance_cross_tip (q : κ b → ℝ) :
    ((B.advance b p u m).C b *ᵥ q) (tip ι b) = (u ⬝ᵥ q) / m := by
  rw [advance_cross, Pi.add_apply, Matrix.mulVec, Cell.pad_C_out _ _ (by simp [tip]),
    zero_dotProduct, zero_add, Pi.smul_apply, Pi.smul_apply, tip, plusCol_inr]
  simp only [smul_eq_mul]
  ring

private theorem pad_inl_cross {α β ν : Type} [Fintype β] (A : Cell α β) (q) (j) :
    ((A.pad (.inl : α ↪ α ⊕ ν)).C *ᵥ q) (.inl j) = (A.C *ᵥ q) j :=
  congrArg (· ⬝ᵥ q) (A.pad_C_in _ j)

theorem advance_cross_left (q : κ b → ℝ) :
    ((B.advance b p u m).C b *ᵥ q) ∘ Sum.inl =
      B.C b *ᵥ q + ((u ⬝ᵥ q) / m) • p := by
  funext j
  rw [advance_cross, Function.comp_apply, Pi.add_apply, pad_inl_cross]
  simp only [Pi.smul_apply, smul_eq_mul, plusCol_inl, Pi.add_apply, C_apply]
  ring

theorem advance_cross_diff {i} (hi : i ≠ b) (q : κ i → ℝ) :
    ((B.advance b p u m).C i *ᵥ q) ∘ Sum.inl = B.C i *ᵥ q := by
  rw [C_apply, advance_of_ne _ _ _ _ _ hi]
  exact funext (pad_inl_cross _ _)

theorem advance_quad (q : κ b → ℝ) :
    ((B.advance b p u m).D b).quad q =
      (B.D b).quad q + (u ⬝ᵥ q)^2 / m := by
  rw [D_apply, advance_self, Cell.add_D, Cell.smul_D, Cell.outer_D, Cell.pad_D, D_apply]
  simp only [Herm.quad_eq, Herm.mat_add, Herm.mat_smul, Herm.mat_outer, star_trivial]
  rw [add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, dotProduct_add,
    dotProduct_smul, dotProduct_smul, dotProduct_comm q u, smul_eq_mul, smul_eq_mul]
  ring

end Border

namespace Plot

open DWidth
variable [∀ b, Fintype (κ b)]
variable {f : DWidth ι → ℝ} {g : DWidth (DPlus ι b) → ℝ}
variable {m : ℝ} (h : Turns f g m) (hm : 0 < m)
variable (B : Border ι κ) (p : ι b → ℝ) (u : κ b → ℝ)

include h hm

/-- Change-of-profile formula with spectator increment. -/
theorem Turns.tick {a} (ha : 0 < 1 + a) (q : κ b → ℝ) (t : ℝ) :
    let B' := B.advance b p u m
    let r := a/(1+a)/m
    let z := u ⬝ᵥ q
    curve g (B'.A + DWidth.tick ι b (a/m)) b (B'.C b *ᵥ q) (t + (B'.D b).quad q) =
      (1+a) * curve f (B.A + single b (r • Herm.outer p)) b
        (B.C b *ᵥ q + (r*z) • p) (t + (B.D b).quad q + r*z^2) := by
  dsimp only
  rw [Border.advance_A, ← advanced]
  have hr : 0 < (B.A.advanced p m a).pivot := (advanced_pivot ..).symm ▸ div_pos ha hm
  rw [h.same hr, advanced_last, advanced_pivot, advanced_lag _ _ hm ha,
    B.advance_cross_tip, B.advance_cross_left, B.advance_quad,
    ← mul_smul, add_sub_assoc, ← sub_smul]
  congr 2
  · field_simp
  · congr 2; field_simp; ring
  · field_simp; ring

theorem Turns.profile (i) (q : κ i → ℝ) (t : ℝ) :
    let B' := B.advance b p u m
    curve g B'.A i (B'.C i *ᵥ q) (t + (B'.D i).quad q) =
      curve f B.A i (B.C i *ᵥ q) (t + (B.D i).quad q) := by
  by_cases hi : i = b
  · subst i
    simpa [tick_zero, single_zero] using h.tick hm B p u (a := 0) (by cash) q t
  dsimp only
  rw [Border.advance_A]
  have hr : 0 < (B.A.advance b p m).pivot := (advance_pivot ..).symm ▸ inv_pos.mpr hm
  rw [h.diff hi hr, advance_lag _ _ hm, B.advance_cross_diff _ _ _ hi, advance_pivot,
    mul_inv_cancel₀ hm.ne', one_mul, Border.D_apply, B.advance_of_ne _ _ _ _ hi]
  rfl

end Plot
end OAI.NumberTheory.BSD.C05
