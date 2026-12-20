module
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.HatTask
public import OAI.NumberTheory.BSD.RADCOM.C07.E.Kernel
public import OAI.NumberTheory.BSD.RADCOM.C07.PrSlot.Task
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.Task
public import OAI.NumberTheory.BSD.RADCOM.C08.Core.Theory
public import OAI.NumberTheory.BSD.RADCOM.C08.Hat.Growth
import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Slice
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.FlowOps
import OAI.NumberTheory.BSD.RADCOM.Pressure.Cap
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductTopology
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Product
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Semi
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# The hat via width limits

Application of Gather. The induced cut is the limit of evaluated
sections at growing widths. We get its compatibilities and compute
its length by the capacity formula.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF

/-- Alias for organizing the proof of the hat laws. -/
abbrev HatBase [EvalTheory] {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
    (F : PhaseRF W S G) (R : Rotation (W.evalBase S) G) := F.Ready R

namespace HatBase
open Sheet Arr OAI.NumberTheory.HeckeWeil.AR Coh Renew Filter Topology

set_option linter.unusedSectionVars false

variable [EvalTheory]
  [KernelTheory] [PrSlotTheory] [InputThm] [C08.CoreTheory] [C08.SectionTheory]
  {W : Coh} [W.Here] [W.Scaled] [W.TorComplete]
  {S : GoodSet} {G : QGroup}
  {R : Rotation (W.evalBase S) G} [R.rotor.Law] [R.rotor.HasTapes]
  {F : PhaseRF W S G} (h : F.HatBase R) {B : Box} {P : Profile G}
  (m : F.Mark B P) {A : W.C.Ob} {X : W.G.Cut} (c : R.rotor.action.Code A X)
include h m

local notation "Φ" => R.rotor.action
local notation "Dₚ" => F.PS B P
local notation "U" => F.hat R B P

include c

theorem hat_flow :
    ((F.prSlot B P).right A).FlowsIn S B :=
  (h.ps.flow m.regular B).right c.reg.bundle

omit m in
theorem clear_gamma (w) : W.Clear (F.fam.T w * A) (F.Γ R w A X) :=
  (h.input w).clear_Γ c.core

theorem reg_evaluated (w) : W.Reg (Dₚ w * A) (F.evaluated R B P w A X) :=
  (h.clear_gamma c w).reg.map ((h.hat_flow m c).bundle w) ((h.ps.eval m.regular B |>.on w).mul (by wt))

omit c in
theorem ker_eval_tensor (w) (A : W.C.Ob) :
    (W.η.arr (F.prEval B P w * A.id)).ker = F.ker w P * (W.η.ob A).full := by
  rwₒ [W.η.arr_mul, W.η.arr_id, ker_mul_id _ (W.η.ob A), h.ps.eval_ker m.regular, inf_eq_left.mpr m.le]

theorem len_evaluated (w) : len (F.evaluated R B P w A X) =
    F.fam.ρ * (W.cap A X (max w 0) - W.cap A X (max w 0 - P.mass)) := by
  have g := h.clear_gamma c w |>.reg
  have o := PhaseRF.prEval_on h.rf.valid B P w
  have gl := g.le
  rwₒ [evaluated, len_map, h.ker_eval_tensor m, gap_eq, mul_sub]
  exact congrArg₂ _ ((h.input w).len_Γ c.core) ((h.input w).len_masked c.core P)

theorem gather :
    Gather ((F.prSlot B P).right A) S S.exists_mem.choose
      (fun v => F.evaluated R B P v A X) (fun w => U w A X) where
  toIsFlow := (h.hat_flow m c).toIsFlow
  hp := S.exists_mem.choose_spec
  leI v := (h.reg_evaluated m c v).le
  lim _ := rfl
  step {q} hq {u v} l := by
    have vt := h.rf.valid.tape
    have vs := (h.ps.flow m.regular B).valid
    have e := h.ps.eval m.regular B
    change (W.η.arr ((F.prSlot B P).rad q u v * A.id)).map _ ≤ _
    rwₒ [evaluated, evaluated, ← map_comp, ← W.η.arr_compT,
      ← comp_mul_id, ← e.rad, comp_mul_id, W.η.arr_compT, map_comp,
      ← h.Γ_rad c hq l]
    apply Arr.map_mono
    rwₒ [Arr.map_comap]
    exact inf_le_right

theorem len_hat (w) : len (U w A X) = W.r (Dₚ w) * len X := by
  apply tendsto_nhds_unique ((h.gather m c).len w)
  have a := c.reg.bundle.tendsto_cap_sub c.reg
  have d := ((a.sub (a.comp (tendsto_atTop_add_const_right _ (-P.mass) tendsto_id))).add_const
    (P.mass * len X)).const_mul F.fam.ρ
  rw [sub_self, zero_add, ← mul_assoc, ← h.rank_PS m w] at d
  apply d.congr'
  filter_upwards [eventually_ge_atTop 0] with v hv
  rw [h.len_evaluated m c, max_eq_left hv]
  simp only [Function.comp_apply, id_eq, ← sub_eq_add_neg]
  ring

theorem mono_hat {Y} (d : (Φ).Code A Y) (l : X ≤ Y) (w) :
    U w A X ≤ U w A Y :=
  (h.gather m c).mono (h.gather m d)
    (fun v => Arr.map_mono _ ((h.input v).Γ_mono c.core d.core l)) w

omit m in
theorem box_gather (B) :
    Gather ((F.fam.slot B).right A) S S.exists_mem.choose
      (fun v => (W.η.arr (F.fam.eval B v * A.id)).map (F.Γ R v A X))
      (fun w => F.boxHat R B w A X) := by
  simpa only [evaluated, h.ps.eval_box, h.ps.slot_box] using h.gather (h.mark_box B) c

omit h m c in
private theorem square {J K : W.C.Radial} (j : J.Valid) (k : K.Valid)
    {f} (hf : J.IsHom K f) (A : W.C.Ob) (p u v) :
    W.η.arr ((K.right A).rad p u v) ⊚ W.η.arr (f u * A.id) =
      W.η.arr (f v * A.id) ⊚ W.η.arr ((J.right A).rad p u v) := by
  change W.η.arr (K.rad .. * _) ⊚ _ = _ ⊚ W.η.arr (J.rad .. * _)
  rwₒ [← W.η.arr_compT, ← W.η.arr_compT, ← comp_mul_id, ← comp_mul_id, hf.rad]

theorem exit_hat (w) :
    (W.η.arr (F.prExit B P w * A.id)).map (F.boxHat R B w A X) = U w A X := by
  have v := h.rf.valid
  have s := (h.ps.flow m.regular B).valid
  have e := h.ps.exit m.regular B
  refine (h.box_gather c B).map_eq (h.gather m c) ?_
    (square (v.slot B) s e A _) ?_ w
  · intro u
    exact W.η.arr_on ((e.on u).mul (show A.id :ₒ A ⟶ A by wt))
  intro u
  rwₒ [evaluated, prEval, ← map_comp, ← W.η.arr_compT, ← comp_mul_id]

omit m in
theorem res_hat {D : Box} (l : D ≤ B) (w) :
    (W.η.arr (F.fam.res B D w * A.id)).map (F.boxHat R B w A X) = F.boxHat R D w A X := by
  have v := h.rf.valid
  have e := h.rf.res_hom B D
  refine (h.box_gather c B).map_eq (h.box_gather c D) ?_
    (square (v.slot B) (v.slot D) e A _) ?_ w
  · intro u
    exact W.η.arr_on ((e.on u).mul (show A.id :ₒ A ⟶ A by wt))
  intro u
  rwₒ [← map_comp, ← W.η.arr_compT, ← comp_mul_id, h.rf.res_eval l]

omit m in
theorem hom_hat {F' : PhaseRF W S G} (h' : F'.HatBase R) {f} (hf : F.IsHom F' f)
    (B : Box) (w) :
    (W.η.arr (f (.slot B w) * A.id)).map (F.boxHat R B w A X) ≤ F'.boxHat R B w A X := by
  have v := h.rf.valid
  have v' := h'.rf.valid
  have g := hf.fam
  have e := g.slot B
  refine (h.box_gather c B).map_le (h'.box_gather c B) ?_
    (square (v.slot B) (v'.slot B) e A _) ?_ w
  · intro u
    exact W.η.arr_on ((e.on u).mul (show A.id :ₒ A ⟶ A by wt))
  intro u
  rwₒ [← map_comp, ← W.η.arr_compT, ← comp_mul_id, g.eval, comp_mul_id,
    W.η.arr_compT, map_comp]
  exact Arr.map_mono _ (h.Γ_hom c h' hf u)

variable {D : W.C.Ob} {Y : W.G.Cut}

omit h m c in
private theorem coeff_square {f : W.G.Arr} (hf : W.Integral A D f) {J K g}
    (hg : g :ₒ J ⟶ K) :
    W.η.arr (g * D.id) ⊚ ((W.η.ob J).id * f) =
      ((W.η.ob K).id * f) ⊚ W.η.arr (g * A.id) := by
  have t := hf.on
  rwₒ [W.η.arr_mul, W.η.arr_mul, W.η.arr_id, W.η.arr_id, ← comp_mul_comp,
    ← comp_mul_comp, comp_id, id_comp, id_comp, comp_id]

theorem map_hat_le (d : (Φ).Code D Y) {f} (hf : W.Integral A D f) (l : f.map X ≤ Y) (w) :
    ((W.η.ob (Dₚ w)).id * f).map (U w A X) ≤ U w D Y := by
  have t := hf.on
  have v := (h.ps.flow m.regular B).valid
  refine (h.gather m c).map_le (h.gather m d) ?_ (fun u v' =>
    coeff_square hf (v.rad _ u v')) ?_ w
  · intro u
    simp only [Table.right]
    wt
  intro u
  have o := PhaseRF.prEval_on h.rf.valid B P u
  rwₒ [evaluated, evaluated, ← map_comp, ← coeff_square hf o, map_comp]
  exact Arr.map_mono _ ((h.input u).map_Γ_le c.core d.core hf l)

theorem hat_le (w) : U w A X ≤ (W.η.ob (Dₚ w) * W.η.ob A).full := by
  rwₒ [← W.η.ob_mul]; exact (h.gather m c).le w

omit c in
theorem hat_full (n : W.Neutral A) (w) :
    U w A (W.η.ob A).full = (W.η.ob (Dₚ w)).full * (W.η.ob A).full := by
  have d := n.code_full Φ
  refine eq_of_len_eq (by rw [← Ob.full_mul]; exact h.hat_le m d w) ?_
  rw [h.len_hat m d, Cut.len_mul le_rfl le_rfl]
  rfl

omit c in
theorem clear_hat (a : W.Clear A X) (w) : U w A X = (W.η.ob (Dₚ w)).full * X := by
  have d := a.code Φ
  have i := a.reg.integral_incl
  have eq : ((W.η.ob A).incl X).map (W.η.ob (W.pre A X)).full = X := by
    rw [← i.on.src, map_full, Ob.im_incl d.le]
    rfl
  have b := h.map_hat_le m (a.neutral_pre.code_full Φ) d i eq.le w
  rw [h.hat_full m a.neutral_pre, map_id_mul le_rfl (by rw [i.on.src]), eq] at b
  refine (eq_of_len_eq b ?_).symm
  rw [h.len_hat m d, Cut.len_mul le_rfl d.le]
  rfl

omit h m c in
private theorem with_right (g : W.C.Arr) (A D : W.C.Ob) :
    W.η.arr (g * (A*D).id) = W.η.arr (g * A.id) * (W.η.ob D).id := by
  rwₒ [Ob.id_mul, ← mul_assoc, W.η.arr_mul, W.η.arr_id]

theorem right_hat (d : W.Neutral D) (w) :
    U w (A*D) (X * (W.η.ob D).full) = U w A X * (W.η.ob D).full := by
  apply tendsto_nhds_unique_of_eventuallyEq
    ((h.gather m (c.mul (d.code_full Φ))).tendsto w)
    (((h.gather m c).tendsto w).mul_const _)
  refine Eventually.of_forall fun v => ?_
  have vld := (h.ps.flow m.regular B).valid
  have o := PhaseRF.prEval_on h.rf.valid B P v
  have e : F.evaluated R B P v (A*D) (X * (W.η.ob D).full) =
      F.evaluated R B P v A X * (W.η.ob D).full := by
    have l := (h.clear_gamma c v).reg.le
    rwₒ [evaluated, with_right, Γ, (h.input v).Γ_mul_full c.core d, map_mul_id]
    rfl
  have le := (h.reg_evaluated m c v).le
  dsimp only [grab]
  change (W.η.arr ((F.prSlot B P).rad .. * (A*D).id)).comap _ = _
  rwₒ [with_right, e, comap_mul_id]
  rfl

end HatBase
end OAI.NumberTheory.BSD.RADCOM.PhaseRF
