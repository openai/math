module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.FiberSky
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbCohom

import OAI.NumberTheory.Transcendence.Geo.Topos.Radjoint

/-!
# Finite direct image cohomology criterion

An arrow of abelian étale sheaves along a finite morphism
that identifies downstairs stalks with products over the fibers
induces isomorphism on cohomology. Uses integral base change.
-/

namespace OAI.NumberTheory.Transcendence.EtSite
open CategoryTheory _root_.AlgebraicGeometry OverPoint Function

universe u
variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f] [EtIntegralBC.{u}]

local notation "π" => map f


public lemma qiso_of_fiber {A : CxSh (EtSite Y)} {B : CxSh.{_,u} (EtSite X)}
    (u : ((map f).pullCx A).Hom B) (bd : B.BoundedBelow)
    (h : ∀ i y, Bijective (fiberLift f (A := fun y => (A.stalk y).E i)
      (B := fun x => (B.stalk x).E i) (fun x => (u.app x).f i) y)) :
    (CxSh.Arrow.ofHom π u).rg.Qiso := by
  let a := (map f).adjoint (.ofHom π u) rfl
  have e : ((map f).counitCx B).comp a.arrow = .ofHom π u := (map f).counit_adjoint _ rfl
  have qa : a.Qiso := by
    intro y
    apply Cx.Hom.qiso_of_bijective
    intro i
    apply ((bijective_fiber_counit f (B.term i) y).of_comp_iff' _).mp
    convert! h i y using 1
    funext v t
    induction y,t using Lift.induction with
    | taut x =>
      exact Cx.Hom.congr_f (eq_of_heq (CxSh.Arrow.congr_heq_app e x)) v
  rw [←e,CxSh.Arrow.rg_comp,CxSh.Hom.rg_arrow]
  exact ((map f).counit_rg_qiso_of_pushToR bd (EtIntegralBC.pushToR f bd)).comp qa.rg

public lemma bijective_H_of_fiber {A : AbSh (EtSite Y)} {B : AbSh.{_,u} (EtSite X)}
    (u : ((map f).pullAb A).Hom B)
    (h : ∀ y, Bijective (fiberLift f (A := fun y => A.stalk y)
      (B := fun x => B.stalk x) (fun x => u.app x) y))
    (i : ℤ) :
    Bijective ((AbSh.Arrow.ofHom π u).H i) := by
  let v := ((AbSh.Arrow.ofHom π u).single 0).hom
  let k (j) := fiberLift f (A := fun y => ((A.single 0).stalk y).E j)
      (B := fun x => ((B.single 0).stalk x).E j) (fun x => (v.app x).f j)
  let l := fiberLift f (A := fun y => A.stalk y) (B := fun x => B.stalk x) (fun x => u.app x)
  refine qiso_of_fiber f v ⟨_,AbSh.single.isGE _ _⟩ (fun j y => ?_) i
  by_cases e : j = 0
  swap
  · exact ⟨fun _ _ _ => (Cx.single.subsingleton e).allEq .., fun _ =>
      ⟨0,funext fun _ => (Cx.single.subsingleton e).allEq ..⟩⟩
  subst j
  have val (y a t) : Cx.single.val (k 0 y a t) = l y (Cx.single.val a) t := by
    induction y,t using Lift.induction with | taut _ => rfl
  change Bijective (k 0 y)
  constructor
  · intro a b e
    exact Cx.single.ext ((h y).1 (funext fun t => by
      change l y _ t = l y _ t
      rw [← val, ← val,e]))
  · intro z
    obtain ⟨a,ha⟩ := (h y).2 (fun t => Cx.single.val (z t))
    exact ⟨Cx.single.mk 0 a, funext fun t => Cx.single.ext ((val ..).trans (congrFun ha t))⟩

end OAI.NumberTheory.Transcendence.EtSite
