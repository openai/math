module

public import OAI.NumberTheory.Langlands.Cloud.CloudArmor
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.NumberTheory.Langlands.RawPP.Hom.PPHomBasic

/-!
# Comparing armor observations on original wires

`A.armorCompare`: Restricting the observing socket of the armor at each positive
width (along the given inner functor), we recover the original porthole up to
surjective embedding preserving support and the action by moves.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Cloud

open Depths
open scoped Ac

variable (A : Cloud) [Wires.ExtensionKit.{0,0}]
  (d : {x : ℝ // 0 < x}) {X : A.N}

private theorem cyl_eq (Y : A.N) (p : Sb (A.W.eval d X)) :
    A.R.center.cyl (X := A.R.stored.into X) (d := d) (A.R.stored.into Y) p = A.R.cyl Y p := by
  obtain ⟨Z,f,rfl⟩ := A.W.X_range_surj p
  rw [A.R.cyl_range]
  exact A.R.center.cyl_range (X := A.R.stored.into Z) (Y := A.R.stored.into X) _ _

private theorem move_eq (m) (p : Sb (A.W.eval d X)) :
    A.R.center.moveSb m (X := A.R.stored.into X) (d := d) p = A.R.moveSb m p := by
  obtain ⟨Z,f,rfl⟩ := A.W.X_range_surj p
  rw [A.R.moveSb_range]
  exact A.R.center.moveSb_range (X := A.R.stored.into Z) (Y := A.R.stored.into X) _ _

variable [QLinear A.C]

abbrev armorPullback := (A.armor.port d).pull A.armorInner.incl

theorem armorPullback_cyl (Y : A.N)
    (p : Sb ((A.armor.eye d).eval (A.armorInner.incl X))) :
    (A.armorPullback d).cyl Y p = (A.armor.port d).cyl (A.armorInner.incl Y) p := by
  exact Mor.aid_push _

def armorCompare : (A.armorPullback d).Emb (A.R.port d.property) where
  toHom := (A.widen d).hom.pull A.armorInner.incl.toAF
  rk_app {X} p := (A.widen d).rk_app (X := A.armorInner.incl X) p
  app_cyl Y {X} p := by
    exact (congrArg (A.widen d).sb (A.armorPullback_cyl d Y p)).trans
      (((A.widen d).cyl p (A.armorInner.incl Y)).trans (cyl_eq A d Y _))

theorem armorCompare_surjective : (A.armorCompare d).Surjective :=
  fun X => A.widen_surjective d (X := A.armorInner.incl X)

variable (a : Sb ((A.armor.eye d).eval (A.armorInner.incl X)))

theorem armorCompare_sb :
    (A.armorCompare d).sb a = Aperture.incl.sub a :=
  A.widen_sb d a

theorem armorCompare_map {Y : A.N} (f : Mor ((A.armor.eye d).eval (A.armorInner.incl X))
    ((A.armor.eye d).eval (A.armorInner.incl Y))) :
    (A.armorCompare d).map f = Aperture.incl.map f := by
  have h : (A.armorCompare d).map f = (A.widen d).map f := by
    apply (A.W.eval d).graphSb_inj.mp
    exact ((A.armorCompare d).graph f).symm.trans
      ((A.widen d).hom.wireSb_graph_seq A.armorInner.incl.toAF f)
  exact h.trans (A.widen_map d f)

theorem armorCompare_run (m) :
    (A.armorCompare d).sb (((A.armor.ctrl d).run m).wireSb a) =
      ((A.R.controller d).run m).wireSb ((A.armorCompare d).sb a) :=
  (A.widen_run d m a).trans (move_eq A d m _)

theorem armorCompare_supports (r) :
    (A.R.controller d).Supports r ((A.armorCompare d).sb a) ↔
      (A.armor.ctrl d).Supports r a := by
  constructor
  · intro h m n hmn
    apply (A.armorCompare d).sb_injective (X := X)
    exact (A.armorCompare_run d a m).trans ((h hmn).trans (A.armorCompare_run d a n).symm)
  · intro h m n hmn
    exact (A.armorCompare_run d a m).symm.trans
      ((congrArg ((A.armorCompare d).sb (X := X)) (h hmn)).trans (A.armorCompare_run d a n))

end OAI.NumberTheory.Langlands.Cloud
