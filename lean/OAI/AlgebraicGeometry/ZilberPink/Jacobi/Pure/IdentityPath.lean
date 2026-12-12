/-
The original formalization records similarities to the sources cited below.
Their notices are reproduced here.

Mathlib.GroupTheory.GroupAction.Quotient
Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Thomas Browning
-/

module

public import OAI.AlgebraicGeometry.ZilberPink.PurePeriod.PeriodQuotient
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Pure.MarkedLoops
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Routes.Loop

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Curves.Paths Curves _root_.AlgebraicGeometry CategoryTheory PurePeriod
open PeriodBounds.MarkedSystems Route

attribute [local instance] etaleAnFacts

/-- The route at equal endpoints. -/
def Route.id {X : Scheme.{0}} {x y : X.pt ℂ} (e : x = y) : ComplexEtalePath x y :=
  Site.FPath.cast (congrArg _ e)

lemma Route.id_send {X Y : Scheme.{0}} (f : X ⟶ Y) {x y : X.pt ℂ} {a b : Y.pt ℂ}
    (hx : f.pt x = a) (hy : f.pt y = b) (e : x = y) :
    mapEtalePath f hx hy (Route.id e) = Route.id (by rw [← hx,← hy,e]) := by
  subst a b y
  exact Geom.sendPath_refl (EtSite.map f) _

open AG
namespace Pure

variable {s : PureDomain}

/-- An arithmetization of a venue giving exactness. -/
structure GeometricSystem (V : PeriodQuotient s) where
  Y : Scheme.{0}
  base : Y ⟶ Sp ℚ
  spot : C(V.X,Y.pt ℂ)
  exact_spot : Exact spot base

variable (V : PeriodQuotient s)

abbrev proj : C(s.D,V.X) := ⟨_,V.cover.continuous⟩

lemma quot : IsQuotientCoveringMap V.p V.Γ := by
  rw [isQuotientCoveringMap_iff_isCoveringMap_and]
  refine ⟨V.cover,V.surj,⟨fun g => continuous_iff_continuousAt.mpr
    fun x => (s.hol g.val x).continuousAt⟩,⟨?_⟩,?_⟩
  · intro g h x e
    rw [← inv_mul_eq_one]
    apply Subtype.ext
    exact V.free _ (g⁻¹*h).property x (by
      change (g⁻¹ * h) • x = _
      rw [mul_smul, ← e, inv_smul_smul])
  · intro x y
    rw [eq_comm,V.fiber]
    exact ⟨by rintro ⟨g,hg,e⟩; exact ⟨⟨g,hg⟩,e⟩, by rintro ⟨g,e⟩; exact ⟨_,g.property,e⟩⟩

lemma proj_shift (g : V.Γ) (x : s.D) : V.p (g • x) = V.p x :=
  ((V.fiber ..).mpr ⟨_,g.property,rfl⟩).symm

def path : V.Γ ≃* FundamentalGroup V.X (V.p s.o) :=
  (MulEquiv.inv' _).trans ((quot V).fundamentalGroupEquiv ⟨s.o,rfl⟩).symm

def idPath {x y : V.X} (e : x = y) : πpath x y :=
  e ▸ Path.Homotopic.Quotient.refl x

lemma monodromy_idPath {x y : V.X} (e : x = y) (u : Pfiber V.p x) :
    (V.cover.monodromy (idPath V e) u).val = u.val := by
  subst y
  exact congrArg Subtype.val (congrFun V.cover.monodromy_refl u)

lemma path_eq (g : V.Γ) {x y : s.D} (he : g • x = y) (e : V.p x = V.p y)
    (p : πpath s.o x) (q : πpath y s.o) :
    path V g = ((p.map (proj V)).trans (idPath V e)).trans (q.map (proj V)) := by
  apply ((quot V).fundamentalGroupEquiv ⟨s.o,rfl⟩).symm_apply_eq.mpr
  symm
  apply (quot V).fundamentalGroupToMulOpposite_apply_eq_Iff.mpr
  change g⁻¹ • s.o = (V.cover.monodromy _ _).val
  rw [IsCoveringMap.monodromy_trans_apply, IsCoveringMap.monodromy_trans_apply, V.cover.monodromy_map]
  have hl := Covering.monodromy_lift V.cover (proj V) (fun a => g⁻¹ • a)
    (continuous_iff_continuousAt.mpr fun a => (s.hol (g⁻¹).val a).continuousAt)
    (proj_shift V _) q
  rw [show V.cover.monodromy (idPath V e) ⟨x,rfl⟩ = ⟨g⁻¹ • y,proj_shift V _ _⟩ from
    Subtype.ext (by rw [monodromy_idPath]; exact (inv_smul_eq_iff.mpr he.symm).symm),hl]

namespace GeometricSystem

variable {V} (v : GeometricSystem V)

abbrev loopMarking : LoopMarking s.D v.Y :=
  ⟨s.o,v.spot.comp (proj V),v.base⟩

abbrev complete : ProPath (V.p s.o) (V.p s.o) ≃ₜ* v.loopMarking.N :=
  v.exact_spot.loop _

def gap : V.Γ →* v.loopMarking.N :=
  v.complete.toMonoidHom.comp ((ProPath.ofLoop _).comp (path V).toMonoidHom)

lemma gap_val (g : V.Γ) :
    (v.gap g).val = Arch.path v.spot (path V g) :=
  cross_of ..

lemma gap_dense : DenseRange v.gap :=
  v.complete.surjective.denseRange.comp
    (ProPath.denseRange_of.mono (by rintro _ ⟨p,rfl⟩; obtain ⟨g,rfl⟩ := (path V).surjective p; exact ⟨g,rfl⟩))
    v.complete.continuous

lemma idPath_route {x y} (e : x = y) :
    Arch.path v.spot (idPath V e) = Route.id (congrArg _ e) := by
  cases e
  exact Arch.path_refl _

lemma gap_read (g : V.Γ) {x y} (he : g • x = y)
    (e : v.loopMarking.mark x = v.loopMarking.mark y) :
    (v.gap g).val = v.loopMarking.read x y (Route.id e) := by
  let p : πpath s.o x := .mk (PathConnectedSpace.somePath ..)
  let q : πpath y s.o := .mk (PathConnectedSpace.somePath ..)
  have hx : V.p x = V.p y := by rw [← he, proj_shift]
  rw [gap_val,path_eq _ _ he hx p q, Arch.path_trans, Arch.path_trans, Arch.path_map, Arch.path_map,
    idPath_route, LoopMarking.read, v.loopMarking.trail_eq p, v.loopMarking.trail_eq q]

lemma mark_shift (g : V.Γ) (x : s.D) : v.loopMarking.mark (g • x) = v.loopMarking.mark x :=
  congrArg v.spot (proj_shift ..)

lemma gap_map {U : PeriodQuotient s} (u : GeometricSystem U)
    (f : LoopMarking.Map v.loopMarking u.loopMarking)
    (a : V.Γ) (b : U.Γ) (sq : ∀ x, b • f.lift x = f.lift (a • x)) :
    f.hom (v.gap a).val = (u.gap b).val := by
  let x := s.o
  have e : u.loopMarking.mark (f.lift x) = u.loopMarking.mark (f.lift (a • x)) :=
    by rw [← sq,u.mark_shift]
  rw [v.gap_read a rfl (v.mark_shift a x).symm,f.read,Route.id_send,
      u.gap_read b (sq x) e]

lemma gap_extend {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [CompactSpace D] [TotallyDisconnectedSpace D] (i : V.Γ →* D) :
    ∃ f : v.loopMarking.N →* D, Continuous f ∧ ∀ g, f (v.gap g) = i g := by
  let j := i.comp (path V).symm.toMonoidHom
  refine ⟨(ProPath.extendHom j).toMonoidHom.comp v.complete.symm.toMonoidHom,
    (ProPath.extendHom j).continuous.comp v.complete.symm.continuous, fun g => ?_⟩
  change ProPath.extendHom j (v.complete.symm (v.complete (.of (path V g)))) = _
  rw [ContinuousMulEquiv.symm_apply_apply, ProPath.extendHom_of]
  exact congrArg i ((path V).symm_apply_apply g)

end GeometricSystem

end Pure

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
