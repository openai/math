module

public import OAI.NumberTheory.BSD.C04.PlaceEnv
public import OAI.NumberTheory.BSD.C04.LocalEval.Defs

import OAI.NumberTheory.BSD.C03.Place.Loss

@[expose] public noncomputable section

set_option autoImplicit false

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR MeasureTheory

namespace OAI.NumberTheory.BSD

/-- Loss on a reduction interval, on one evaluation piece, for the image of X
under f modulo Y. Evaluated length units (place weight divided out). -/
def AC.Place.evalLoss {A : AC} [A.Tensor] {B C : A.Bundle} (v : A.Place)
    (e : v.Eval) (t : ℝ) (f : B ⟶ᵦ C) (X : B.Cut) (Y : C.Cut) : ℝ :=
  max t 0 * gap (f.fiber.map X) Y -
    e.slice.gap (((v.red t).map f.obj).map (v.spec t B X)) (v.spec t C Y)

theorem AC.Place.evalLoss_id {A : AC} [A.Tensor] {B : A.Bundle} (v : A.Place)
    (e : v.Eval) (t : ℝ) (X Y : B.Cut) :
    v.evalLoss e t B.id X Y =
      max t 0 * gap X Y - e.slice.gap (v.spec t B X) (v.spec t B Y) := by
  simp [evalLoss]

namespace AC.Place

variable {A : AC} [A.Tensor] {B C : A.Bundle} (v : A.Place)

/-- Relative evaluation loss as a cokernel gap. -/
theorem evalLoss_eq_gap (e : v.Eval) (t : ℝ) (f : B ⟶ᵦ C) (X : B.Cut) (Y : C.Cut) :
    v.evalLoss e t f X Y =
      e.slice.gap (v.spec t C (f.fiber.map X ⊔ Y))
        (((v.red t).map f.obj).map (v.spec t B X) ⊔ v.spec t C Y) := by
  have hl : ((v.red t).map f.obj).map (v.spec t B X) ⊔ v.spec t C Y ≤
      v.spec t C (f.fiber.map X ⊔ Y) :=
    sup_le (v.map_spec_le _ _ le_sup_left) (v.spec_mono _ _ le_sup_right)
  rw [evalLoss, e.slice.gap_of_ge hl, gap_eq_sup, e.slice.gap_eq_sup (v.isLocal_R t C),
    v.eval_len_spec, v.eval_len_spec, mul_sub, sub_sub_sub_cancel_right]

/-- Relative evaluation loss as an excess kernel. -/
theorem evalLoss_eq_excess (e : v.Eval) (t : ℝ) (f : B ⟶ᵦ C) (X : B.Cut) (Y : C.Cut) :
    v.evalLoss e t f X Y =
      e.slice.gap
        (v.spec t B X ⊓ ((v.red t).map f.obj).comap (v.spec t C Y))
        (v.spec t B (X ⊓ f.fiber.comap Y)) := by
  have hl : v.spec t B (X ⊓ f.fiber.comap Y) ≤
      v.spec t B X ⊓ ((v.red t).map f.obj).comap (v.spec t C Y) :=
    le_inf (v.spec_mono _ _ inf_le_left)
      ((((v.red t).map f.obj).gc ..).mp (v.map_spec_le _ _ ((f.fiber.gc ..).mpr inf_le_right)))
  rw [evalLoss, e.slice.gap_of_ge hl, Hom.gap_map, e.slice.gap_map (v.isLocal_R t B), gap_eq,
    e.slice.gap_eq, v.eval_len_spec, v.eval_len_spec, mul_sub, sub_sub_sub_cancel_left]

/-- For generically surjective f, kernel excess testing modulo any Y is bounded
by the same loss (the loss with Y = ⊥). Useful also when Y is not Good. -/
theorem gap_preimage_le_evalLoss (e : v.Eval) (t : ℝ) (f : B ⟶ᵦ C)
    (hf : Function.Surjective f.fiber) (Y : C.Cut) :
    e.slice.gap
        (((v.red t).map f.obj).comap (v.spec t C Y))
        (v.spec t B (f.fiber.comap Y)) ≤
      v.evalLoss e t f ⊤ ⊥ := by
  have h := v.evalLoss_eq_excess e t f ⊤ Y
  rw [v.spec_top, top_inf_eq, top_inf_eq] at h
  rw [← h, v.evalLoss_eq_gap, v.evalLoss_eq_gap, f.fiber.map_top,
    Hom.range_eq_top.mpr hf, top_sup_eq, top_sup_eq]
  exact e.slice.gap_anti_right (v.isLocal_R t C) _
    (sup_le_sup le_rfl (v.spec_mono _ _ bot_le))

theorem evalLoss_nonneg (e : v.Eval) (t : ℝ) (f : B ⟶ᵦ C) (X : B.Cut) (Y : C.Cut) :
    0 ≤ v.evalLoss e t f X Y := by
  rw [v.evalLoss_eq_gap]
  exact e.slice.gap_nonneg (v.isLocal_R t C) ..

theorem evalLoss_mono (e : v.Eval) {s t : ℝ} (hst : s ≤ t)
    (f : B ⟶ᵦ C) (X : B.Cut) (Y : C.Cut) :
    v.evalLoss e s f X Y ≤ v.evalLoss e t f X Y := by
  rw [v.evalLoss_eq_gap, v.evalLoss_eq_gap]
  apply le_trans ?_ (e.slice.gap_map_le (v.isLocal_R t C) (v.shorter hst C.obj) ..)
  rw [v.shorter_spec, Hom.map_sup, ← Hom.comp_map, v.shorter_natural, Hom.comp_map,
    v.shorter_spec, v.shorter_spec]

theorem integrable_evalLoss (t : ℝ) (f : B ⟶ᵦ C) (X : B.Cut) (Y : C.Cut) :
    Integrable (fun e => v.evalLoss e t f X Y) v.prob := by
  simp_rw [v.evalLoss_eq_gap]
  exact v.integrable_gap ..

private theorem integral_eq (hw : v.n = 1) (t : ℝ) (f : B ⟶ᵦ C)
    {X : B.Cut} {Y : C.Cut} (hx : B.Good X) (hy : C.Good Y) :
    ∫ e, v.evalLoss e t f X Y ∂v.prob = v.altLoss t f X Y := by
  unfold evalLoss
  rw [integral_sub (integrable_const _) (v.integrable_gap ..), v.integral_gap,
    integral_const, probReal_univ, one_smul,
    v.ord.gap_eq_sup (v.isLocal_R t C),
    v.spec_eq_sp t hx, v.spec_eq_sp t hy, v.ord_len, v.ord_len,
    v.altLoss_gap f hx hy t, hw, one_mul, div_one, div_one]

end AC.Place

namespace PlaceEnv

theorem sum_evalLoss_le {A : AC} [A.Tensor] {pr : Set Nat.Primes} (V : PlaceEnv A pr)
    (s : Finset pr) (t : pr → ℝ) {B C : A.Bundle} (f : B ⟶ᵦ C)
    {X : B.Cut} {Y : C.Cut} (hx : B.Good X) (hy : C.Good Y) :
    ∑ p ∈ s, ∫ e, (V.place p).evalLoss e (t p) f X Y ∂(V.place p).prob ≤
      C.price (Y ⊔ f.fiber.map X) - C.price Y - B.price X + B.price (X ⊓ f.fiber.comap Y) := by
  have h := AC.BarePlace.sum_altLoss_le (fun p => (V.place p).toBarePlace) t f hx hy s
    (fun _ _ _ _ h => V.coprime h)
  refine le_trans ?_ (h.trans_eq ?_)
  · exact le_of_eq (Finset.sum_congr rfl fun p _ =>
      (V.place p).integral_eq (V.wt_one p) (t p) f hx hy)
  · unfold AC.Bundle.Hom.regret
    abel

variable {A : AC} [A.Tensor] {pr : Set Nat.Primes} (V : PlaceEnv A pr)
  (t : pr → ℝ) {B C : A.Bundle} (f : B ⟶ᵦ C) {X : B.Cut} {Y : C.Cut}

theorem summable_evalLoss (hx : B.Good X) (hy : C.Good Y) :
    Summable (fun p => ∫ e, (V.place p).evalLoss e (t p) f X Y ∂(V.place p).prob) :=
  summable_of_sum_le
    (fun p => integral_nonneg fun e => (V.place p).evalLoss_nonneg e ..)
    (fun s => V.sum_evalLoss_le s t f hx hy)

theorem tsum_evalLoss_le (hx : B.Good X) (hy : C.Good Y) :
    ∑' p, ∫ e, (V.place p).evalLoss e (t p) f X Y ∂(V.place p).prob ≤
      C.price (Y ⊔ f.fiber.map X) - C.price Y - B.price X + B.price (X ⊓ f.fiber.comap Y) :=
  (V.summable_evalLoss t f hx hy).tsum_le_of_sum_le (fun s => V.sum_evalLoss_le s t f hx hy)

end PlaceEnv
end OAI.NumberTheory.BSD
