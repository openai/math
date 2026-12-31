module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Kite
import OAI.NumberTheory.Langlands.DG.Pre
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Whisk

/-!
# Vert on kite cable
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

set_option autoImplicit false

open _root_.CategoryTheory DG Probe LatticeModifications Cache Sweep ArithmeticGeometry.Langlands.Slot

variable {M : Type} {X Y : Dial} {d : ℕ}

lemma rocket [RoofLaw] (k : Kite M X Y) (p : k.x.Rod d)
    (t : ℚ) (v : X.C.Obj) (w : M) :
    IsoArrow ((tap d Y.C t).map (atV ((k.line p).cash w) v))
      (atV ((k.rack.SAt (k.x.wave p t)).cash w) v) := by
  let a := vert Y.C (Probe.corner (one d) (pt t))
  have av : a.comp (p.arm.pre Y.C) = k.u.atPacket Y.C (k.x.wave p t) :=
    (p.arm.barMap.vert_pull Y.C _).trans
      (congrArg (fun l => vert Y.C (K := k.u.T.bar) l) (p.arm_ob (pt t)))
  have b : k.rack.SAt (k.x.wave p t) = (k.line p).post a.enh := by
    unfold Rack.SAt
    rw [← av, Strict.comp_enh, Nick.post_comp]
    rfl
  have y : ((k.rack.SAt (k.x.wave p t)).eval v) =
      ((k.line p).eval v).map (tap d Y.C t) := by
    rw [b, Nick.eval_post, Strict.enh_h]
  change IsoArrow ((((k.line p).eval v).map (tap d Y.C t)).cash w) (((k.rack.SAt (k.x.wave p t)).eval v).cash w)
  rw [y]
  exact ⟨Iso.refl _, Iso.refl _, (Category.comp_id _).trans (Category.id_comp _).symm⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
