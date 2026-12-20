module

public import OAI.NumberTheory.BSD.C04.LocalEval.Defs
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import OAI.NumberTheory.BSD.Cat.TensorBasic
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.BSD.C03.Place.Prefix

/-!
# Midpoint flatness

For objects of duration t, the midpoint defect is twice the weight after
reduction to t/2, minus the weight.

* Two half-reduction computations inside bundle intervals.
* Vanishing of defect on specialized cuts and quotients (ordinary weight).
* At states satisfying our midpoint law, defect is nonnegative; if zero,
  we have tensor multiplicativity against arbitrary objects of the duration.
* Zero ordinary defect implies zero defect at every evaluation.
* Consequently we have multiplicativity against specializations at evaluations,
  and for ordinary weight by averaging.

Assertions on general `EvalPack` in this file are independent of `EvalGap`,
to also apply *during* the construction of evaluations.
-/

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Function MeasureTheory

namespace OAI.NumberTheory.BSD.AC

@[expose] public section

variable {A : AC} {v : A.BarePlace} {X Y : A.C.Obj} {r s t : ℝ}

namespace BarePlace

/-! ## Basic lengths -/

variable {w : A.C.Obj → ℝ}

/-- Slice associated to a law. -/
@[implicit_reducible] def BaseLaw.slice (_ : v.BaseLaw w) : Slice A.C := ⟨v.IsLocal, w⟩

instance (h : v.BaseLaw w) : h.slice.Law := v.slice_law w h.nonneg h.short

theorem BaseLaw.wt_iso (h : v.BaseLaw w) (hx : v.IsLocal X) (e : X ≅ₒ Y) :
    w X = w Y := h.slice.wt_iso hx e

theorem BaseLaw.iso (h : v.BaseLaw w) (e : X ≅ₒ Y) : w X = w Y := by
  by_cases hx : v.IsLocal X
  · exact h.wt_iso hx e
  · have hy : ¬ v.IsLocal Y := fun hy => hx (hy.iso e.symm)
    rw [h.other hx, h.other hy, ord_wt, ord_wt, A.degree_iso e]

theorem Eval.wt_iso [A.Tensor] (e : v.Eval) (f : X ≅ₒ Y) :
    e.slice.wt X = e.slice.wt Y := e.baseLaw.iso f

theorem BaseLaw.wt_red (h : v.BaseLaw w) (hx : v.IsLocal X) (t : ℝ) :
    w ((v.red t).obj X) = w X - w (v.ideal t X).sub :=
  h.slice.wt_quot hx _

variable (v)

/-- Shift invariance for a local weight. -/
def Invariant (w : A.C.Obj → ℝ) : Prop :=
  ∀ (s : ℝ) {X}, v.IsLocal X → w ((v.SH s).obj X) = w X

theorem baseLaw_ord : v.BaseLaw v.ord.wt :=
  ⟨v.ord.wt_nonneg, v.ord.wt_short, v.ord_wt_R, fun _ => rfl⟩

theorem invariant_ord : v.Invariant v.ord.wt := by
  intro s X h
  simp [ord_wt, v.degree_SH, h.vol]

variable {v}

theorem BaseLaw.wt_SH_cut (h : v.BaseLaw w) (hi : v.Invariant w)
    (hx : v.IsLocal X) (s : ℝ) (U : X.Cut) :
    w ((v.SH s).cut U).sub = w U.sub := by
  let e : (v.SH s).obj U.sub ≅ₒ ((v.SH s).cut U).sub :=
    ((v.SH s).map U.incl).subIso ((v.SH s).map_injective U.incl_injective) rfl
  exact (h.wt_iso ((hx.sub U).shift s) e).symm.trans (hi s (hx.sub U))

/-! ## Quotient and subobject suffix computations -/

theorem suffix_cut (hs : s ≤ t) (U : ((v.red t).obj X).Cut) :
    (AddFun.Link.mk (F := v.red s) (v.shorterIso hs X)).relCut U
      ((v.shorter hs X).map U) := by
  rw [AddFun.Link.relCut, AddFun.Link.cut, red_cut, ← Hom.comp_map]
  congr 1
  exact Hom.ext fun x => v.shorterIso_proj hs X x

/-- Reducing a quotient uses the image under suffix projection. -/
def redQuotIso (v : A.BarePlace) (hs : s ≤ t) (U : ((v.red t).obj X).Cut) :
    (v.red s).obj U.quot ≅ₒ ((v.shorter hs X).map U).quot :=
  ((AddFun.Link.mk _).quot (suffix_cut hs U)).iso

theorem BaseLaw.wt_red_quot (h : v.BaseLaw w)
    (hs : s ≤ t) (U : ((v.red t).obj X).Cut) :
    w ((v.red s).obj U.quot) = w ((v.shorter hs X).map U).quot :=
  h.wt_iso (v.isLocal_red ..) (v.redQuotIso hs U)

private theorem incl_ideal_sub (hs : 0 ≤ s) (U : X.Cut) :
    U.incl.map (v.ideal s U.sub) =
      (v.enter (neg_nonpos.mpr hs) X).map ((v.SH (-s)).cut U) := by
  rw [v.ideal_eq hs, ← Hom.range_comp, ← v.enter_natural, Hom.range_comp]
  rfl

private theorem ideal_sub_suffix (hs : 0 ≤ s) (hr : 0 ≤ r)
    (e : t = s + r) (hrt : r ≤ t) (U : ((v.red t).obj X).Cut) :
    U.incl.map (v.ideal s U.sub) =
      (v.earlier hs hr e X).map ((v.SH (-s)).cut ((v.shorter hrt X).map U)) := by
  rw [incl_ideal_sub hs, ← v.earlier_shorter hs hr e, Hom.comp_map, AddFun.cut_map]

/-- Computing weight of reduction of a subobject. -/
theorem BaseLaw.wt_red_sub (h : v.BaseLaw w) (hi : v.Invariant w)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (e : t = s + r) (hrt : r ≤ t)
    (hx : TF X) (U : ((v.red t).obj X).Cut) :
    w ((v.red s).obj U.sub) = w U.sub - w ((v.shorter hrt X).map U).sub := by
  have hu := (v.isLocal_red t X).sub U
  rw [h.wt_red hu]
  congr 1
  change h.slice.len _ = _
  rw [← h.slice.len_map_of_injective hu U.incl U.incl_injective,
    ideal_sub_suffix hs hr e hrt,
    h.slice.len_map_of_injective ((v.isLocal_red r X).shift _) _
      (v.earlier_injective hs hr e hx)]
  exact h.wt_SH_cut hi (v.isLocal_red r X) _ _

/-! ## Midpoint defect and flatness -/

variable (v)

/-- Defect at the midpoint of an object of duration t. -/
def midDefect (w : A.C.Obj → ℝ) (t : ℝ) (X : A.C.Obj) : ℝ :=
  2 * w ((v.red (t/2)).obj X) - w X

variable {v}

theorem BaseLaw.midDefect_sub (h : v.BaseLaw w) (hi : v.Invariant w)
    (ht : 0 ≤ t) (B : A.Bundle) (U : (v.R t B).Cut) :
    v.midDefect w t U.sub =
      w U.sub - 2 * w ((v.shorter (half_le_self ht) B.obj).map U).sub := by
  rw [midDefect, h.wt_red_sub hi (div_nonneg ht zero_le_two) (div_nonneg ht zero_le_two)
    (add_halves t).symm (half_le_self ht) B.free U]
  ring

theorem BaseLaw.midDefect_quot (h : v.BaseLaw w)
    (ht : 0 ≤ t) (B : A.Bundle) (U : (v.R t B).Cut) :
    v.midDefect w t U.quot =
      w U.sub - 2 * w ((v.shorter (half_le_self ht) B.obj).map U).sub := by
  have mass (s : ℝ) (hs : 0 ≤ s) (V : (v.R s B).Cut) :
      w V.quot = s * B.rank - w V.sub := by
    have e := h.R s B; rw [max_eq_left hs] at e
    rw [← e]
    exact h.slice.wt_quot (v.isLocal_R ..) _
  rw [midDefect, h.wt_red_quot (half_le_self ht) U, mass _ ht U, mass _ (div_nonneg ht zero_le_two)]
  ring

section
variable [A.Tensor]

theorem MidLaw.midDefect_nonneg (h : v.MidLaw w) (ht : 0 < t) (hx : v.Killed t X) :
    0 ≤ v.midDefect w t X := by
  have h0 : 0 ≤ 3 * t * A.unit.rank * v.midDefect w t X :=
    (abs_nonneg _).trans (h.midpoint ht hx (v.killed_R t A.unit) A.unit _ (show
      Surjective (v.R t A.unit).id from surjective_id))
  exact nonneg_of_mul_nonneg_right h0 (by simp; positivity)

theorem MidLaw.wt_tens_of_zero (h : v.MidLaw w) (ht : 0 < t)
    (hx : v.Killed t X) (hy : v.Killed t Y) (hd : v.midDefect w t X = 0) :
    t * w (X ⊗ₒ Y) = w X * w Y := by
  obtain ⟨B, f, hf⟩ := hy.exists_cover
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    ((h.midpoint ht hx hy B f hf).trans_eq (mul_eq_zero_of_right _ hd)))

end

theorem BaseLaw.midDefect_R (h : v.BaseLaw w) (ht : 0 ≤ t) (B : A.Bundle) :
    v.midDefect w t (v.R t B) = 0 := by
  have hw := h.wt_iso (v.isLocal_red ..) (v.shorterIso (half_le_self ht) B.obj)
  rw [midDefect, hw, h.R, h.R, max_eq_left ht, max_eq_left (div_nonneg ht zero_le_two)]
  ring

namespace EvalPack
variable (P : v.EvalPack)

theorem integrable_cont {f : P.E → ℝ} (hf : Continuous f) : Integrable f P.μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integrable (X : A.C.Obj) : Integrable (fun e => P.wt e X) P.μ :=
  P.integrable_cont (P.cont X)

theorem zero_of_int {f : P.E → ℝ} (hf : Continuous f) (hn : 0 ≤ f)
    (hz : ∫ e, f e ∂P.μ = 0) (e : P.E) : f e = 0 :=
  congrFun (Measure.eq_of_ae_eq
    ((integral_eq_zero_iff_of_nonneg hn (P.integrable_cont hf)).mp hz) hf continuous_const) e

theorem integral_midDefect (t : ℝ) (X : A.C.Obj) :
    ∫ e, v.midDefect (P.wt e) t X ∂P.μ = v.midDefect v.ord.wt t X := by
  simp only [midDefect]
  rw [integral_sub ((P.integrable _).const_mul _) (P.integrable _),
    integral_const_mul, P.bary, P.bary]

theorem midDefect_zero [A.Tensor] (h : ∀ e, v.MidLaw (P.wt e))
    (ht : 0 < t) (hx : v.Killed t X) (hd : v.midDefect v.ord.wt t X = 0)
    (e : P.E) : v.midDefect (P.wt e) t X = 0 :=
  P.zero_of_int (f := fun e => v.midDefect (P.wt e) t X)
    ((continuous_const.mul (P.cont _)).sub (P.cont _))
    (fun e => (h e).midDefect_nonneg ht hx)
    ((P.integral_midDefect t X).trans hd) e

end EvalPack

variable [A.Tensor]

namespace Eval

variable (e : v.Eval)

theorem wt_red_quot (hs : s ≤ t) (U : ((v.red t).obj X).Cut) :
    e.slice.wt ((v.red s).obj U.quot) =
      e.slice.wt ((v.shorter hs X).map U).quot :=
  e.baseLaw.wt_red_quot hs U

theorem midDefect_quot (ht : 0 ≤ t) (B : A.Bundle) (U : (v.R t B).Cut) :
    v.midDefect e.slice.wt t U.quot =
      e.slice.len U - 2 * e.slice.len ((v.shorter (half_le_self ht) B.obj).map U) :=
  e.baseLaw.midDefect_quot ht B U

variable [EvalGap] [v.IsMonoidal]

theorem midpoint (ht : 0 < t) (hx : v.Killed t X) (hy : v.Killed t Y)
    (B : A.Bundle) (f : v.R t B ⟶ₒ Y) (hf : Surjective f) :
    |t * e.slice.wt (X ⊗ₒ Y) - e.slice.wt X * e.slice.wt Y| ≤
      3 * t * B.rank * v.midDefect e.slice.wt t X :=
  e.midLaw.midpoint ht hx hy B f hf

theorem midDefect_nonneg (ht : 0 < t) (hx : v.Killed t X) :
    0 ≤ v.midDefect e.slice.wt t X :=
  e.midLaw.midDefect_nonneg ht hx

theorem midDefect_zero (ht : 0 < t) (hx : v.Killed t X)
    (hd : v.midDefect v.ord.wt t X = 0) :
    v.midDefect e.slice.wt t X = 0 :=
  v.evalPack.midDefect_zero v.evalPack_good.mid ht hx hd e

theorem wt_tens_of_zero (ht : 0 < t)
    (hx : v.Killed t X) (hy : v.Killed t Y)
    (hd : v.midDefect e.slice.wt t X = 0) :
    t * e.slice.wt (X ⊗ₒ Y) = e.slice.wt X * e.slice.wt Y :=
  e.midLaw.wt_tens_of_zero ht hx hy hd

theorem wt_tens_of_fixed (ht : 0 < t)
    (hx : v.Killed t X) (hy : v.Killed t Y)
    (hd : v.midDefect v.ord.wt t X = 0)
    {c : ℝ} (hx' : e.slice.wt X = t * c) :
    e.slice.wt (X ⊗ₒ Y) = c * e.slice.wt Y := by
  apply mul_left_cancel₀ ht.ne'
  rw [e.wt_tens_of_zero ht hx hy (e.midDefect_zero ht hx hd), hx', mul_assoc]

theorem wt_R_tens (ht : 0 < t) (B : A.Bundle) (hy : v.Killed t Y) :
    e.slice.wt (v.R t B ⊗ₒ Y) = B.rank * e.slice.wt Y :=
  e.wt_tens_of_fixed ht (v.killed_R ..) hy (v.baseLaw_ord.midDefect_R ht.le B)
    (by rw [wt_R, max_eq_left ht.le])

end Eval

theorem ord_wt_of_forall_eval_mul (v : A.BarePlace) {c : ℝ}
    (h : ∀ e : v.Eval, e.slice.wt X = c * e.slice.wt Y) :
    v.ord.wt X = c * v.ord.wt Y := by
  rw [← v.integral_wt, ← v.integral_wt, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall h)

theorem ord_wt_R_tens_eval [EvalGap] (v : A.BarePlace) [v.IsMonoidal]
    (ht : 0 < t) (B : A.Bundle) (hy : v.Killed t Y) :
    v.ord.wt (v.R t B ⊗ₒ Y) = B.rank * v.ord.wt Y :=
  v.ord_wt_of_forall_eval_mul fun e => e.wt_R_tens ht B hy

end BarePlace

namespace Place

open BarePlace

variable [A.Tensor] (v : A.Place)

/-! ## Specializations have zero defect -/

theorem midDefect_ord_spec_sub (ht : 0 ≤ t) (B : A.Bundle) (U : B.Cut) :
    v.midDefect v.ord.wt t (v.spec t B U).sub = 0 := by
  rw [v.baseLaw_ord.midDefect_sub v.invariant_ord ht, shorter_spec,
    Slice.wt_sub, Slice.wt_sub, ord_len_spec, ord_len_spec,
    max_eq_left ht, max_eq_left (div_nonneg ht zero_le_two)]
  ring

theorem midDefect_ord_spec_quot (ht : 0 ≤ t) (B : A.Bundle) (U : B.Cut) :
    v.midDefect v.ord.wt t (v.spec t B U).quot = 0 := by
  rw [v.baseLaw_ord.midDefect_quot ht, ← v.baseLaw_ord.midDefect_sub v.invariant_ord ht,
    v.midDefect_ord_spec_sub ht]

@[simp] theorem eval_wt_spec_quot (e : v.Eval) (t : ℝ) (B : A.Bundle) (U : B.Cut) :
    e.slice.wt (v.spec t B U).quot = max t 0 * (B.rank - len U) := by
  rw [e.slice.wt_quot (v.isLocal_R ..), Eval.wt_R, eval_len_spec, mul_sub]

theorem midDefect_eval_spec_quot (e : v.Eval) (ht : 0 ≤ t) (B : A.Bundle) (U : B.Cut) :
    v.midDefect e.slice.wt t (v.spec t B U).quot = 0 := by
  rw [e.midDefect_quot ht, shorter_spec, eval_len_spec, eval_len_spec,
    max_eq_left ht, max_eq_left (div_nonneg ht zero_le_two)]
  ring

variable [EvalGap]

theorem midDefect_eval_spec_sub (e : v.Eval) (ht : 0 < t) (B : A.Bundle) (U : B.Cut) :
    v.midDefect e.slice.wt t (v.spec t B U).sub = 0 :=
  e.midDefect_zero ht ((v.killed_R ..).sub _) (v.midDefect_ord_spec_sub ht.le B U)

theorem eval_wt_spec_sub_tens (e : v.Eval) (ht : 0 < t) (B : A.Bundle) (U : B.Cut)
    (hy : v.Killed t Y) :
    e.slice.wt ((v.spec t B U).sub ⊗ₒ Y) = len U * e.slice.wt Y :=
  e.wt_tens_of_fixed ht ((v.killed_R ..).sub _) hy (v.midDefect_ord_spec_sub ht.le B U)
    (by rw [Slice.wt_sub, eval_len_spec, max_eq_left ht.le])

theorem eval_wt_spec_quot_tens (e : v.Eval) (ht : 0 < t) (B : A.Bundle) (U : B.Cut)
    (hy : v.Killed t Y) :
    e.slice.wt ((v.spec t B U).quot ⊗ₒ Y) = (B.rank - len U) * e.slice.wt Y :=
  e.wt_tens_of_fixed ht ((v.killed_R ..).quot _) hy (v.midDefect_ord_spec_quot ht.le B U)
    (by rw [eval_wt_spec_quot, max_eq_left ht.le])

theorem ord_wt_spec_sub_tens (ht : 0 < t) (B : A.Bundle) (U : B.Cut)
    (hy : v.Killed t Y) :
    v.ord.wt ((v.spec t B U).sub ⊗ₒ Y) = len U * v.ord.wt Y :=
  v.ord_wt_of_forall_eval_mul fun e => v.eval_wt_spec_sub_tens e ht B U hy

theorem ord_wt_spec_quot_tens (ht : 0 < t) (B : A.Bundle) (U : B.Cut)
    (hy : v.Killed t Y) :
    v.ord.wt ((v.spec t B U).quot ⊗ₒ Y) = (B.rank - len U) * v.ord.wt Y :=
  v.ord_wt_of_forall_eval_mul fun e => v.eval_wt_spec_quot_tens e ht B U hy

end Place

namespace BarePlace

/-! ## Initial dyadic densities -/

open Filter Topology

variable {w : A.C.Obj → ℝ}

/-- Suffix density. -/
def redDensity (v : A.BarePlace) (w : A.C.Obj → ℝ) (X : A.C.Obj) (t : ℝ) : ℝ :=
  w ((v.red t).obj X) / t

theorem BaseLaw.redDensity_nonneg (h : v.BaseLaw w) (X : A.C.Obj) (ht : 0 < t) :
    0 ≤ v.redDensity w X t :=
  div_nonneg (h.nonneg (v.isLocal_red ..)) ht.le

theorem BaseLaw.redDensity_le (h : v.BaseLaw w) (ht : 0 < t)
    (B : A.Bundle) (f : B.obj ⟶ₒ X) (hf : Surjective f) :
    v.redDensity w X t ≤ B.rank := by
  have le : w ((v.red t).obj X) ≤ w (v.R t B) :=
    h.slice.wt_le_of_surjective (v.isLocal_R ..) ((v.red t).map f)
      ((v.red t).map_surjective hf)
  rw [h.R, max_eq_left ht.le] at le
  exact (div_le_iff₀' ht).mpr le

theorem BaseLaw.redDensity_half_sub (h : v.BaseLaw w) (X : A.C.Obj) (ht : 0 < t) :
    v.redDensity w X (t/2) - v.redDensity w X t =
      v.midDefect w t ((v.red t).obj X) / t := by
  rw [redDensity, redDensity, midDefect,
    h.wt_iso (v.isLocal_red ..) (v.shorterIso (half_le_self ht.le) X)]
  ring

/-- Basic dyadic positivity. We later also prove it for states before
proving that extreme states satisfy the midpoint law. -/
def IncreasingDensity (v : A.BarePlace) (w : A.C.Obj → ℝ) : Prop :=
  ∀ (X : A.C.Obj) {t : ℝ}, 0 < t → v.redDensity w X t ≤ v.redDensity w X (t/2)

theorem MidLaw.increasingDensity [A.Tensor] (h : v.MidLaw w) : v.IncreasingDensity w := by
  intro X t ht
  rw [← sub_nonneg, h.toBaseLaw.redDensity_half_sub X ht]
  exact div_nonneg (h.midDefect_nonneg ht (v.killed_red ..)) ht.le

def halve (t : ℝ) (n : ℕ) : ℝ := t / 2^n

@[simp] theorem halve_zero (t : ℝ) : halve t 0 = t := by simp [halve]

theorem halve_succ (t : ℝ) (n : ℕ) : halve t (n+1) = halve t n / 2 := by
  rw [halve, halve, pow_succ, div_mul_eq_div_div]

theorem halve_pos (ht : 0 < t) (n : ℕ) : 0 < halve t n :=
  div_pos ht (pow_pos zero_lt_two _)

/-- Initial density along one dyadic grid. -/
def initDensity (v : A.BarePlace) (w : A.C.Obj → ℝ) (X : A.C.Obj) (t : ℝ) : ℝ :=
  ⨆ n, v.redDensity w X (halve t n)

theorem IncreasingDensity.monotone (hi : v.IncreasingDensity w)
    (X : A.C.Obj) (ht : 0 < t) :
    Monotone (fun n => v.redDensity w X (halve t n)) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [halve_succ]
  exact hi X (halve_pos ht n)

namespace BaseLaw

variable (h : v.BaseLaw w)
include h

theorem bdd_redDensity (X : A.C.Obj) (ht : 0 < t) :
    BddAbove (Set.range fun n => v.redDensity w X (halve t n)) := by
  obtain ⟨Z,hZ,f,hf⟩ := A.exists_cover X
  let B := Bundle.mkObj A Z hZ
  exact ⟨B.rank, by rintro _ ⟨n,rfl⟩; exact h.redDensity_le (halve_pos ht n) B f hf⟩

theorem redDensity_le_initDensity (X : A.C.Obj) (ht : 0 < t) :
    v.redDensity w X t ≤ v.initDensity w X t := by
  simpa only [halve_zero, initDensity] using le_ciSup (h.bdd_redDensity X ht) 0

theorem initDensity_nonneg (X : A.C.Obj) (ht : 0 < t) :
    0 ≤ v.initDensity w X t :=
  (h.redDensity_nonneg X ht).trans (h.redDensity_le_initDensity X ht)

theorem tendsto_redDensity (hi : v.IncreasingDensity w) (X : A.C.Obj) (ht : 0 < t) :
    Tendsto (fun n => v.redDensity w X (halve t n)) atTop (𝓝 (v.initDensity w X t)) :=
  tendsto_atTop_ciSup (hi.monotone X ht) (h.bdd_redDensity X ht)

theorem tendsto_midDefect (hi : v.IncreasingDensity w) (X : A.C.Obj) (ht : 0 < t) :
    Tendsto (fun n =>
      v.midDefect w (halve t n) ((v.red (halve t n)).obj X) / halve t n)
      atTop (𝓝 0) := by
  have htend := h.tendsto_redDensity hi X ht
  have hdiff := (htend.comp (tendsto_add_atTop_nat 1)).sub htend
  rw [sub_self] at hdiff
  refine hdiff.congr (fun n => ?_)
  rw [Function.comp_apply, halve_succ, h.redDensity_half_sub X (halve_pos ht n)]

theorem wt_div_le_initDensity (hx : v.Killed t X) (ht : 0 < t) :
    w X / t ≤ v.initDensity w X t := by
  apply le_trans _ (h.redDensity_le_initDensity X ht)
  rw [redDensity, ← h.wt_iso hx.isLocal hx.projIso]

end BaseLaw

variable [A.Tensor]

namespace MidLaw

private theorem scale_aux {a b c d r s : ℝ} (hs : 0 < s)
    (h : |s * c - a * b| ≤ 3 * s * r * d) :
    |c / s - a / s * (b / s)| ≤ (3 * r) * (d / s) := by
  have h1 : c / s - a / s * (b / s) = (s * c - a * b) / s^2 := by
    field_simp
  have h2 : (3 * r) * (d / s) = (3 * s * r * d) / s^2 := by
    field_simp
  rw [h1, h2, abs_div, abs_of_pos (pow_pos hs _)]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)


variable (h : v.MidLaw w)
include h

/-- Density product limit. -/
theorem tendsto_tens (X Y : A.C.Obj) (ht : 0 < t) :
    Tendsto (fun n =>
      w (((v.red (halve t n)).obj X) ⊗ₒ ((v.red (halve t n)).obj Y)) / halve t n)
      atTop (𝓝 (v.initDensity w X t * v.initDensity w Y t)) := by
  obtain ⟨Z,hZ,f,hf⟩ := A.exists_cover Y
  let B := Bundle.mkObj A Z hZ
  have bound (s : ℝ) (hs : 0 < s) :
      |w (((v.red s).obj X) ⊗ₒ ((v.red s).obj Y)) / s -
        v.redDensity w X s * v.redDensity w Y s| ≤
        (3 * B.rank) * (v.midDefect w s ((v.red s).obj X) / s) := by
    have hm := h.midpoint hs (v.killed_red s X) (v.killed_red s Y)
      B ((v.red s).map f) ((v.red s).map_surjective hf)
    exact scale_aux hs hm
  have hu := (h.toBaseLaw.tendsto_redDensity h.increasingDensity X ht).mul
    (h.toBaseLaw.tendsto_redDensity h.increasingDensity Y ht)
  have hd := (h.toBaseLaw.tendsto_midDefect h.increasingDensity X ht).const_mul (3 * B.rank)
  rw [mul_zero] at hd
  have hl := hu.sub hd
  have hr := hu.add hd
  rw [sub_zero] at hl
  rw [add_zero] at hr

  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hr (fun n => ?_) (fun n => ?_)
  · linarith only [(abs_le.mp (bound _ (halve_pos ht n))).1]
  · linarith only [(abs_le.mp (bound _ (halve_pos ht n))).2]

theorem wt_tens_pos_of_local (hx : v.IsLocal X) (hy : v.IsLocal Y)
    (hxy : v.IsLocal (X ⊗ₒ Y)) (hx' : 0 < w X) (hy' : 0 < w Y) :
    0 < w (X ⊗ₒ Y) := by
  obtain ⟨s,hs,hxs⟩ := hx.exists_pos
  obtain ⟨r,hr,hyr⟩ := hy.exists_pos
  let t := max s r
  have ht : 0 < t := lt_of_lt_of_le hs (le_max_left ..)
  have pos : 0 < v.initDensity w X t * v.initDensity w Y t :=
    mul_pos
      ((div_pos hx' ht).trans_le (h.toBaseLaw.wt_div_le_initDensity
        (hxs.mono (le_max_left ..)) ht))
      ((div_pos hy' ht).trans_le (h.toBaseLaw.wt_div_le_initDensity
        (hyr.mono (le_max_right ..)) ht))
  obtain ⟨n,hn⟩ := ((h.tendsto_tens X Y ht).eventually (lt_mem_nhds pos)).exists
  exact lt_of_lt_of_le ((div_pos_iff_of_pos_right (halve_pos ht n)).mp hn)
    (h.toBaseLaw.slice.wt_le_of_surjective hxy _ (Hom.tens_surjective
      (v.proj_surjective (halve t n) X) (v.proj_surjective (halve t n) Y)))

theorem not_subsingleton_tens (hx : v.IsLocal X) (hy : v.IsLocal Y)
    (hx' : 0 < w X) (hy' : 0 < w Y) : ¬ Subsingleton (X ⊗ₒ Y) :=
  fun hs => (h.wt_tens_pos_of_local hx hy (v.isLocal_of_subsingleton _) hx' hy').ne
    (h.toBaseLaw.slice.wt_zero hs).symm

end MidLaw

theorem Eval.wt_tens_pos [EvalGap] [v.IsMonoidal]
    (e : v.Eval) (hx : v.IsLocal X) (hy : v.IsLocal Y)
    (hx' : 0 < e.slice.wt X) (hy' : 0 < e.slice.wt Y) :
    0 < e.slice.wt (X ⊗ₒ Y) := by
  by_cases hxy : v.IsLocal (X ⊗ₒ Y)
  · exact e.midLaw.wt_tens_pos_of_local hx hy hxy hx' hy'
  · -- impossible; avoid needing the tensor closure theorem in this file
    rw [e.baseLaw.other hxy]
    have hz : (X ⊗ₒ Y).vol = 0 := by simp [hx.vol]
    exact div_pos (A.degree_pos hz (e.midLaw.not_subsingleton_tens hx hy hx' hy')) v.n_pos

theorem Eval.not_subsingleton_tens [EvalGap] [v.IsMonoidal]
    (e : v.Eval) (hx : v.IsLocal X) (hy : v.IsLocal Y)
    (hx' : 0 < e.slice.wt X) (hy' : 0 < e.slice.wt Y) :
    ¬ Subsingleton (X ⊗ₒ Y) :=
  e.midLaw.not_subsingleton_tens hx hy hx' hy'

end BarePlace
end
end OAI.NumberTheory.BSD.AC
