module

public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.GenericExtend
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.FlowPole
public import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cost
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Generic
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Wt

/-!
# Integral extension and restriction

For full source and sharp target:

* A generic morphism integral on tape is integral.
* A tape morphism extends if evaluation kernels respected eventually
  for each box. (See GenericExtend for necessity and uniqueness.)
* Restriction maps are epi in full families.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Table
open Arr Coh Filter

variable {W : Coh} {P : GoodSet} {F G : W.C.RF}

theorem IsHom.integral_lift {N : Net} {X Y : W.C.Table N} {f : N.V → W.G.Arr}
    (hf : (W.η.table X).IsHom (W.η.table Y) f)
    (hx : X.Valid) (hy : Y.Valid)
    (i : ∀ v, W.Integral (X.obj v) (Y.obj v) (f v)) :
    X.IsHom Y (fun v ↦ W.lift (X.obj v) (Y.obj v) (f v)) where
  on _ := W.lift_on ..
  comm e := by
    apply (i (N.tgt e)).right.ext ((W.lift_on ..).comp (hx e)) ((hy e).comp (W.lift_on ..))
    rwₒ [W.η.arr_compT, W.η.arr_compT, (i _).eta_lift, (i _).eta_lift]
    exact hf.comm e

namespace IsRF
variable [W.Here] (h : F.IsRF P)
include h

/-- Detect integrality after evaluation. -/
theorem integral_of_eval {Y : W.C.Radial} (hy : Y.IsFlow P) {B : Box} {f : ℝ → W.G.Arr}
    (hf : (W.η.table (F.slot B)).IsHom (W.η.table Y) f)
    (ev : ∀ᶠ w in atTop, W.Integral (F.T w) (Y.obj w) (f w ⊚ W.η.arr (F.eval B w)))
    (u : ℝ) :
    W.Integral (F.S B u) (Y.obj u) (f u) := by
  have le : ∀ᶠ w in atTop, W.Rational (F.S B w) (Y.obj w) (f w) ∧
      W.pole (F.S B w) (Y.obj w) (f w) ≤ W.loss (F.eval B w) := by
    filter_upwards [h.eventually_epi_eval B, ev] with w e i
    exact W.pole_le_loss (h.valid.eval B w) (W.lift_on ..) (hf.on w)
      (h.bundle_S ..) (hy.bundle w) e i.eta_lift.symm
  obtain ⟨_, r, _⟩ := le.exists
  have ru := hf.rational_all (h.flow B) hy r u
  exact ru.pole_le_iff.mp (ge_of_tendsto (h.eval_loss_tendsto B) (le.mono fun w hw ↦
    (hf.pole_eq (h.flow B) hy ru w).le.trans hw.2))

theorem integral (k : G.SharpRF P) {f : SlotV → W.G.Arr}
    (hf : (W.η.table F).IsHom (W.η.table G) f)
    (t : ∀ w, W.Integral (F.T w) (G.T w) (f (.tape w))) (i : SlotV) :
    W.Integral (F.obj i) (G.obj i) (f i) := by
  cases i with
  | tape w => exact t w
  | slot B w =>
    refine h.integral_of_eval (k.flow B) (hf.slot B) (.of_forall fun v ↦ ?_) w
    have sq := hf.eval B v
    rw [eval_table, eval_table] at sq
    rw [sq]
    exact (W.integral_eta (k.bundle_T v) (k.bundle_S B v) (k.valid.eval B v)).comp (t v)

theorem extend (k : G.SharpRF P) {t : ℝ → W.C.Arr}
    (ht : F.tape.IsHom G.tape t)
    (ker : ∀ B, ∀ᶠ w in atTop, (W.η.arr (t w)).map (F.evalKer B w) ≤ G.evalKer B w) :
    ∃ m, F.IsHom G m ∧ ∀ w, m (.tape w) = t w := by
  obtain ⟨_,hf,e⟩ := h.generic_extend k.toPeriodRF
    (ht.map W.η h.valid.tape k.valid.tape) ker
  have i := h.integral k hf (fun w ↦ W.integral (h.bundle_T _) (k.bundle_T _)
    (ht.on w) (e w).symm)
  exact ⟨_, hf.integral_lift h.valid k.valid i,
    fun w ↦ W.lift_eq (h.bundle_T _) (k.bundle_T _) (ht.on w) (e w).symm⟩

theorem epi_res {B A : Box} (ha : A ≤ B) (u : ℝ) : (F.res B A u).Epi := by
  rw [← W.loss_eq_zero_iff_epi (h.valid.res ..) (h.bundle_S ..) (h.epi_eta_res ha u)]
  refine le_antisymm (ge_of_tendsto (h.eval_loss_tendsto A) ?_)
    (W.loss_nonneg (h.valid.res ..) (h.bundle_S ..))
  filter_upwards [h.eventually_epi_eval B, h.eventually_epi_eval A] with w eb ea
  rw [(h.res_hom B A).loss_eq (h.flow B) (h.flow A) u w,
    W.loss_of_eta_epi (h.valid.res ..) (h.epi_eta_res ha w),
    W.loss_of_eta_epi (h.valid.eval ..) ea]
  have := (h.qdeg_eval eb ((h.bundle_S B w).reg_ker (h.valid.res B A w).src)).1
  rwₒ [← ker_comp, ← W.η.arr_compT, h.res_eval ha, qdeg, qdeg] at this
  linarith only [this]

end IsRF
end OAI.NumberTheory.BSD.RADCOM.Sheet.Table
