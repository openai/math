module

public import OAI.NumberTheory.BSD.C10.Stage.Widen
public import OAI.NumberTheory.BSD.C10.Stage.Rank
public import OAI.NumberTheory.BSD.C10.Outer.Grow
import OAI.NumberTheory.BSD.C10.Stage.SlotVol

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10

open ShaFiniteness Stage Transport
open scoped ShaFiniteness.Stage.Transport.External

variable {e : Engine} {Ω : Sample} {I J K : Idx} {E F G : e.External}

namespace PConfig

variable (p : PConfig) (X : QHerm p.A)
variable (t : Formula e p.cfg E) {r : ℝ} (hv : F.lim.vol = E.lim.vol * r)
include hv

theorem rank_grow (s : E.Slot F) :
    p.rank X (t.grow s) = p.rank X t * r := by
  rw [rank, rank, Formula.lim_eval_grow, div_mul_eq_mul_div, Slot.len_cut_of_vol]
  rw [TensorVol.vol_tens, TensorVol.vol_tens, hv, mul_assoc]

theorem rank_growLim (s : Slot E.lim F.lim) :
    p.rank X (t.growLim s) = p.rank X t * r := by
  rw [rank, rank, Formula.lim_eval_growLim, div_mul_eq_mul_div, Slot.len_cut_of_vol]
  rw [TensorVol.vol_tens, TensorVol.vol_tens, hv, mul_assoc]

end PConfig

namespace XStage

variable (s : XStage I Ω) (Z : QHerm I)
variable (u : Formula e s.cfg E) {r : ℝ} (hv : F.lim.vol = E.lim.vol * r)
include hv

theorem rho_grow (p : E.Slot F) :
    s.rho Z (u.grow p) = s.rho Z u * r := by
  simp [rho, PConfig.rank_grow _ _ _ hv]

theorem rho_growLim (p : Slot E.lim F.lim) :
    s.rho Z (u.growLim p) = s.rho Z u * r := by
  simp [rho, PConfig.rank_growLim _ _ _ hv]

end XStage

namespace XSystem

variable (S : XSystem e Ω) {i j k : S.Sel}

/-- Templates. -/
abbrev Tpl (i : S.Sel) (I : Idx) (E : e.External) :=
  Formula e (S.space i I).cfg (S.total i I E)

/-- Lift to a higher selection. -/
def lift (h : i ≤ j) : BoundedLatticeHom (S.Tpl i I E) (S.Tpl j I E) :=
  (Formula.growHom (S.liftSlot h I E)).comp (Formula.trHom (S.stepPow h I).hom)

/-- Push along an embedding of words. -/
def push (i : S.Sel) (a : I ↪ J) (p : E.Slot F) :
    BoundedLatticeHom (S.Tpl i I E) (S.Tpl i J F) :=
  (Formula.growHom (S.pushSlot i a p)).comp
    (Formula.trHom (((S.stage i).p.inj I J a).hom))

theorem lift_apply (h : i ≤ j) (u : S.Tpl i I E) :
    S.lift h u = (u.tr (S.stepPow h I).hom).grow (S.liftSlot h I E) := rfl

theorem push_apply (a : I ↪ J) (p : E.Slot F) (u : S.Tpl i I E) :
    S.push i a p u =
      (u.tr ((S.stage i).p.inj I J a).hom).grow (S.pushSlot i a p) := rfl

@[simp] theorem lift_refl (u : S.Tpl i I E) :
    S.lift (le_refl i) u = u := by
  rw [lift_apply, stepPow_refl, liftSlot_refl, XStage.Emb.refl_hom,
      Formula.tr_id, Formula.grow_id]

theorem lift_lift (h : i ≤ j) (g : j ≤ k) (u : S.Tpl i I E) :
    S.lift g (S.lift h u) = S.lift (h.trans g) u := by
  rw [lift_apply, lift_apply, lift_apply, Formula.tr_grow, Formula.tr_tr,
    ← Formula.grow_comp, ← XStage.Emb.trans_hom, stepPow_trans, liftSlot_comp]

theorem push_refl (p : E.Slot F) (u : S.Tpl i I E) :
    S.push i (.refl I) p u = u.grow ((External.Slot.id _).tens p) := by
  rw [push_apply, pushSlot_refl]
  rfl

@[simp] theorem push_id (u : S.Tpl i I E) :
    S.push i (.refl I) (.id E) u = u := by
  rw [push_refl, External.Slot.tens_id_id, Formula.grow_id]

theorem push_push (a : I ↪ J) (b : J ↪ K) (p : E.Slot F) (q : F.Slot G)
    (u : S.Tpl i I E) :
    S.push i b q (S.push i a p u) = S.push i (a.trans b) (q.comp p) u := by
  rw [push_apply, push_apply, push_apply, Formula.tr_grow, ← Formula.grow_comp,
    pushSlot_trans]
  rfl

theorem lift_push (h : i ≤ j) (a : I ↪ J) (p : E.Slot F) (u : S.Tpl i I E) :
    S.lift h (S.push i a p u) = S.push j a p (S.lift h u) := by
  simp only [lift_apply, push_apply, Formula.tr_grow, ← Formula.grow_comp,
    liftSlot_comp_pushSlot]
  rfl

namespace Widen

variable {S} {t : XStage I (Ω.pow I)}
variable {f : (S.space i I).Emb t} (w : S.Widen f F)

/-- Transport a formula to a higher selection, absorbing the amplifier. -/
def capture :
    BoundedLatticeHom (Formula e t.cfg (S.total i I E ⊗ₓ F)) (S.Tpl w.j I E) :=
  (Formula.growHom (w.slot E)).comp (Formula.trHom w.emb.hom)

theorem capture_apply (u : Formula e t.cfg (S.total i I E ⊗ₓ F)) :
    w.capture u = (u.tr w.emb.hom).grow (w.slot E) := rfl

theorem capture_under (u : S.Tpl i I E) :
    w.capture ((u.tr f.hom).cyl F) = S.lift w.le u := by
  rw [capture_apply, lift_apply, Formula.tr_cyl, Formula.tr_tr,
    ← XStage.Emb.trans_hom, emb_under, ← Formula.grow_left, ← Formula.grow_comp, slot_under]

theorem capture_natural (p : E.Slot G) (u : Formula e t.cfg (S.total i I E ⊗ₓ F)) :
    w.capture (u.grow (((External.Slot.id _).tens p).tens (.id F))) =
      S.push w.j (.refl I) p (w.capture u) := by
  rw [push_refl, capture_apply, capture_apply, Formula.tr_grow, ← Formula.grow_comp,
    slot_natural, Formula.grow_comp]

end Widen
end XSystem
end OAI.NumberTheory.BSD.C10
