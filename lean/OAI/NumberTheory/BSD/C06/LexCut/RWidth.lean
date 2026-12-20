module
public import OAI.NumberTheory.BSD.C06.LexCut.Width
public import OAI.NumberTheory.BSD.C06.LexCut.RCut
import OAI.NumberTheory.BSD.C03.Strict

/-!
# Rational cuts on the width chart

* `X.eval W`, `X.Good W` inherited from `Cut`.
  In particular goodness refers to the *generic* functor,
  not the saturation.
* `X.len W`, `X.degree W` specialize cut length and price.
* Bundle expressions `F.obj (.ofTag W)` are simply `F.eval W`
  (when that notation is imported).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.BLex

open ShaFiniteness ShaFiniteness.Stage HeckeWeil.AR AG
open RankCircuits.EC (Geo)

variable {E : Geo} {J : Scope} {A : AC}
variable {F G : BLex (widthChart E J) A}

namespace RCut

variable (X : F.RCut)

/-- Length of the cut. -/
protected def len (W : Width) : ℝ := HeckeWeil.AR.len (X.eval W)

/-- Degree (price) of the cut. -/
protected def degree (W : Width) : ℝ := (F.obj (.ofTag W)).price (X.eval W)

theorem rational_eval (W : Width) : (F.obj (.ofTag W)).Good (X.eval W) :=
  X.rational _

theorem satCut_eval (W : Width) :
    X.satCut.eval W = (F.obj (.ofTag W)).sat (X.eval W) := rfl

protected theorem len_def (W : Width) : X.len W = HeckeWeil.AR.len (X.eval W) := rfl

theorem degree_def (W : Width) :
    X.degree W = (F.obj (.ofTag W)).price (X.eval W) := rfl

protected theorem len_top (W : Width) : (⊤ : F.RCut).len W = (F.gen.eval W).vol :=
  Obj.len_top _

@[simp] protected theorem len_bot (W : Width) : (⊥ : F.RCut).len W = 0 := Obj.Cut.len_bot

theorem degree_top (W : Width) :
    (⊤ : F.RCut).degree W = (F.obj (.ofTag W)).mass := (F.obj _).price_top

@[simp] theorem degree_bot (W : Width) : (⊥ : F.RCut).degree W = 0 :=
  (F.obj _).price_bot

@[gcongr] protected theorem len_mono {X Y : F.RCut} (h : X ≤ Y) (W : Width) :
    X.len W ≤ Y.len W := HeckeWeil.AR.len_mono (h _)

protected theorem len_nonneg (W : Width) : 0 ≤ X.len W :=
  (RCut.len_bot W).ge.trans (RCut.len_mono bot_le W)

protected theorem len_le_vol (W : Width) : X.len W ≤ (F.gen.eval W).vol :=
  (RCut.len_mono le_top W).trans (RCut.len_top W).le

theorem sat_rank (W : Width) : (X.sat.obj (.ofTag W)).rank = X.len W :=
  (X.eval W).vol_sub

theorem sat_mass (W : Width) : (X.sat.obj (.ofTag W)).mass = X.degree W := rfl

end RCut

namespace Hom

variable (p : F.Hom G) (hp : ∀ U, Function.Injective (p.gen.app U))

@[simp] protected theorem len_mapInj (X : F.RCut) (W : Width) :
    (p.mapInj hp X).len W = X.len W :=
  Obj.Hom.len_map_of_injective (hp _) _

theorem degree_le_mapInj (X : F.RCut) (W : Width) :
    X.degree W ≤ (p.mapInj hp X).degree W :=
  (p.app (.ofTag W)).price_le_map_of_injective (hp _) _

end Hom

namespace Iso

variable (e : F.Iso G)

@[simp] protected theorem len_rcut (X : F.RCut) (W : Width) :
    (e.rcut X).len W = X.len W := (e.gen.eval W).len_cut _

@[simp] theorem degree_rcut (X : F.RCut) (W : Width) :
    (e.rcut X).degree W = X.degree W := (e.app (.ofTag W)).price_map _

protected theorem len_comap (Y : G.RCut) (W : Width) :
    (e.hom.comap Y).len W = Y.len W := by rw [e.comap_eq_rcut, Iso.len_rcut]

theorem degree_comap (Y : G.RCut) (W : Width) :
    (e.hom.comap Y).degree W = Y.degree W := by rw [e.comap_eq_rcut, degree_rcut]

end Iso
end OAI.NumberTheory.BSD.BLex
