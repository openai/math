module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Arrow
public import OAI.NumberTheory.Transcendence.Deep.Et.Map

/-!
# Witnesses for permutation coefficients
-/
@[expose] public section
noncomputable section
open Function _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence

def OAI.NumberTheory.Transcendence.AbSh.Arrow.appAt {S T : Site} {A : AbSh S} {B : AbSh T}
    (i : A.Arrow B) {x y} (h : i.base y = x) : A.stalk x →+ B.stalk y :=
  h ▸ i.app y

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle

variable {U V U' V' : Scheme.{0}}

/-- Evaluation of a permutation sheaf along a cover. -/
structure Witness (g : V ⟶ U) (A : AbSh.{1,0} (EtSite U)) (R : Type) [AddCommGroup R] where
  ev : A.Arrow (AbSh.const (EtSite V) R)
  base : ev.base = EtSite.map g
  bij (x : U.GeomPt) :
    Bijective (fun (a : A.stalk x) (t : x.Lift g) =>
      ev.appAt (y := t.up) (by rw [base]; exact t.push_up) a)

namespace Witness

variable {g : V ⟶ U} {g' : V' ⟶ U'} {A : AbSh.{1,0} (EtSite U)}
    {A' : AbSh.{1,0} (EtSite U')} {R R' : Type} [AddCommGroup R] [AddCommGroup R']

def Align (w : Witness g A R) (w' : Witness g' A' R')
    (i : A.Arrow A') (r : V' ⟶ V) (ψ : R →+ R') : Prop :=
  w'.ev.comp i = (AbSh.Arrow.const (EtSite.map r) ψ).comp w.ev

end Witness
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
