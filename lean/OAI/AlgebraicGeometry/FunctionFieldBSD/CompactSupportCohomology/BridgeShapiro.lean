module
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CompactSupportCohomology.Witness
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
public import OAI.NumberTheory.Transcendence.Geo.Topos.Radjoint
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbSingle

/-!
# Cochain Shapiro map of a witness

For a finite morphism, witnessing the permutation sheaf identifies the
sheaf with the direct image of the constant coefficients. By integral
base change this computes derived direct image.
-/

@[expose] public section
noncomputable section
open CategoryTheory Limits _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
open Cx Function

variable {U V : Scheme.{0}} {g : V ⟶ U}

attribute [local irreducible] CxSh.Arrow.rg CxSh.Hom.rg

private lemma finite_rg_qiso [EtIntegralBC.{0}] [IsFinite g]
    {A : CxSh.{1,0} (EtSite U)} {B : CxSh.{1,0} (EtSite V)}
    (u : A.Arrow B) (hb : u.base = EtSite.map g)
    (hB : B.BoundedBelow)
    (he : ∀ (x : U.GeomPt) (i : ℤ),
      Bijective (fun (a : (A.stalk x).E i) (t : x.Lift g) =>
        (u.appAt (q := t.up) (by rw [hb]; exact t.push_up)).f i a)) :
    u.rg.Qiso := by
  let f := EtSite.map g
  obtain ⟨v, rfl⟩ : ∃ v : A.Hom (f.pushCx B), (f.counitCx B).comp v.arrow = u :=
    ⟨(f.intoPush (.id _) u (hb.trans (Geom.id_comp _).symm)).vertical rfl, by
      rw [CxSh.Arrow.arrow_vertical, Geom.counit_intoPush]⟩
  have hv : v.Qiso := by
    intro x
    refine Hom.qiso_of_bijective _ fun i => ?_
    rw [← (EtIntegralBC.finite g B x i).of_comp_iff']
    refine Eq.mp (congrArg Bijective ?_) (he x i)
    funext a t
    rw [CxSh.Arrow.appAt_comp v.arrow (f.counitCx B) (p := x) (q := x) rfl t.push_up]
    rfl
  rw [CxSh.Arrow.rg_comp, CxSh.Hom.rg_arrow]
  exact (f.counit_rg_qiso_of_pushToR hB (EtIntegralBC.pushToR g hB)).comp hv.rg

namespace Witness

variable {A : AbSh.{1,0} (EtSite U)} {R : Type} [AddCommGroup R]
variable (w : Witness g A R)

def evalConst : (A.single 0).Arrow (Et.coeff R V) :=
  (AbSh.single.toConst _ 0 R).arrow.comp (w.ev.single 0)

def shapiroMap : (A.single 0).Rsections ⟶ₖ Et.cochain R V := w.evalConst.rg

private lemma eval_base : w.evalConst.base = EtSite.map g :=
  (Geom.comp_id _).trans w.base

private lemma eval_at {x y} (h : w.ev.base y = x) :
    w.evalConst.appAt (p := x) (q := y) h = single.map 0 (w.ev.appAt h) := by
  subst x
  rfl

private lemma single_pi {I : Type*} {M : Type*} [AddCommGroup M] (f : I → M →+ R)
    (h : Bijective (fun a t => f t a)) (i : ℤ) :
    Bijective (fun a t => (single.map 0 (f t)).f i a) := by
  refine ⟨fun a b e => single.ext (h.1 (funext fun t => ?_)), ?_⟩
  · exact congrArg single.val (congrFun e t)
  intro c
  by_cases e : i = 0
  · subst i
    obtain ⟨a, ha⟩ := h.2 (fun t => single.val (c t))
    exact ⟨single.mk _ a, funext fun t => single.ext (congrFun ha t)⟩
  · exact ⟨0, funext fun _ => (single.subsingleton e).allEq ..⟩

lemma shapiroMap_qiso [EtIntegralBC.{0}] [IsFinite g] :
    w.shapiroMap.Qiso := by
  apply finite_rg_qiso w.evalConst w.eval_base ⟨0, Et.coeff_isGE R V⟩
  intro x i
  let f (t : x.Lift g) := w.ev.appAt (x := x) (y := t.up) (by rw [base]; exact t.push_up)
  refine Eq.mp (congrArg Bijective ?_) (single_pi f (w.bij x) i)
  funext a t
  have e := w.eval_at (x := x) (y := t.up) (by rw [base]; exact t.push_up)
  exact (congrArg (fun m => m.f i a) e).symm

variable {U' V' : Scheme.{0}} {g' : V' ⟶ U'}
  {A' : AbSh.{1,0} (EtSite U')} {R' : Type} [AddCommGroup R']
  {w} {w' : Witness g' A' R'} {a : A.Arrow A'} {r : V' ⟶ V} {ψ : R →+ R'}

lemma Align.shapiroMap (h : w.Align w' a r ψ) :
    w'.shapiroMap.comp (a.single 0).rg =
      ((Et.post _ ψ).comp (Et.pull R r)).comp w.shapiroMap := by
  unfold Witness.shapiroMap
  rw [Et.rg_post_pull, ← CxSh.Arrow.rg_comp, ← CxSh.Arrow.rg_comp]
  congr 1
  rw [evalConst, evalConst, CxSh.Arrow.comp_assoc, ← AbSh.Arrow.single_comp,
    show _ = _ from h, AbSh.Arrow.single_comp, ← CxSh.Arrow.comp_assoc,
    AbSh.single.toConst_natural, CxSh.Arrow.comp_assoc]

end Witness
end OAI.AlgebraicGeometry.FunctionFieldBSD.Elle
