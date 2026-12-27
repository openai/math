module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Scene.Feeds.Adjunction
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Sing.Pair
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.SNC.CacheBetti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.QP.Purity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Dia.Betti
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Elementary
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.EvalFiber
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Stage.StageLC
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LocalLift
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SmoothIntegral
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DescentProps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DG.Triangle

/-!
# Presenting compact pull by diagrams

* Extend a map `X → E` to a smooth projective SNC compactification
  sending the boundary into a point; respecting the point is the
  algebraic counterpart of the topological tendsto hypothesis.
  Hence a diagram map from cache to (E,point).
* Compose with an arrow (E,point) → E given by identity minus
  the constant map (extended by zero on cone component).
  On cohomology it's a retraction of the forget map.
* After projecting to degree one, this diagram presentation
  gives exactly compact pull.
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
open CategoryTheory AlgebraicGeometry Common Sing
open scoped Common.Analytic

namespace Spout
open Dia

variable {k : Type} [Field k] {X E : QP k} {s : k →+* ℂ}
variable {t : ℕ} {f : X ⟶ E} {e : E.space.pt s}

public abbrev plug (z : E.space.pt (.id k)) : QP.trivial k ⟶ E :=
  QP.const _ z

private lemma curve_ext (s : k →+* ℂ) {f g : X ⟶ E}
    (h : ∀ x, f.pt s x = g.pt s x) : f = g := by
  apply QP.hom_ext
  apply Sch.bc_injective_ff (ff_field s)
  change (f.bc s).hom = (g.bc s).hom
  have := SmoothIntegral.reduced (X.bc s).space.scheme.hom
  exact Sch.hom_ext_ac h

/-- Eliminate into the case with compactification fixed. -/
public lemma compactify {P : ∀ X : QP k, (X ⟶ E) → Prop}
    (h : (X.scene s).Feeds (E.scene s) t e (f.pt s))
    (proj : E.Proj) (z : E.space.pt (.id k)) (hz : E.space.map s rfl z = e)
    (step : ∀ (K : SNC k) (a : K.D.ccube.Aug (plug z)) (f : K.U ⟶ E),
      K.X.Dim (t+1) → K.j ≫ a.main = f → P K.U f) : P X f := by
  obtain ⟨B,D,j,g,p,d,c,eq,r⟩ := h.exists_compactification proj
  let K : SNC k := ⟨B,p,D,X,j,c⟩
  have fac (w : Finset D.I) (hw : w.Nonempty) :
      (D.cell w).toTrivial ≫ plug z = D.cellι w ≫ g := by
    apply curve_ext s
    intro x
    exact hz.trans (r _ (fun ⟨y,hy⟩ => D.cell_bad hw x (hy ▸ c.good y))).symm
  let a : D.ccube.Aug (plug z) :=
    ⟨g,fun w _ => (D.cell w).toTrivial,fac,fun _ _ => Subsingleton.elim ..⟩
  exact step K a f d eq

private lemma cone_lift {C : Type*} [Category* C] {D T L : Dia C}
    (m : D ⟶ᵈ T) (n : T ⟶ᵈ L) (h : m ≫ᵈ n = 0) :
    ∃ g : m.cone ⟶ᵈ L, m.ι ≫ᵈ g = n := by
  have e : m.mat ≫ₘ n.mat = 0 := congrArg Dia.Hom.mat h
  refine ⟨m.view.desc 0 n DMat.Deg.zero (by simp [e]), ?_⟩
  exact Dia.Hom.ext (m.view.inr_desc ..)

private lemma plug_lift (z : E.space.pt (.id k)) :
    ∃ g : pair (plug z) ⟶ᵈ of E, pairι (plug z) ≫ᵈ g =
      (of E).id - (ofHom E.toTrivial ≫ᵈ ofHom (plug z)) := by
  apply cone_lift
  rw [Dia.Hom.post_sub,Dia.Hom.post_id, ← Dia.Hom.post_assoc, ← ofHom_comp,
    show plug z ≫ E.toTrivial = 𝟙 _ from Subsingleton.elim .., ofHom_id,Dia.Hom.id_post,sub_self]


private def Sect {A B : DG} (g : B.Hom A) (j : A.Hom B) :=
  g.composeRight j = A.id

private def Short {A B C : DG} (j : A.Hom B) (u : B.Hom C) :=
  ∃ d : C.Hom A 1, DG.LES j u d

private lemma fiberShort {B C : DG} (f : B.Hom C) :
    Short f.fiberFst.H f.H := ⟨_,f.fiber_les⟩

private lemma short {A B C : DG} (j : A.Hom B) (u : B.Hom C)
    (les : Short j u)
    (r : C.Hom B) (g : B.Hom A)
    (right : u.composeRight r = C.id)
    (left : j.composeRight g = B.id - r.composeRight u) :
    g.composeRight j = A.id := by
  obtain ⟨_,s⟩ := les
  have inj : Function.Injective j := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a e
    obtain ⟨b,rfl⟩ := (s.left _).mp e
    exact (s.right b).mpr ⟨r b,by rw [← DG.Hom.composeRight_apply,right]; rfl⟩
  ext x
  apply inj
  rw [DG.Hom.composeRight_apply, ← DG.Hom.composeRight_apply, left, DG.Hom.sub_apply,
    DG.Hom.composeRight_apply, s.middle.apply_apply_eq_zero, map_zero,sub_zero]
  rfl

private lemma plug_ev {C : Type*} [Category* C] {X Y : C}
    (u : X ⟶ Y) (v : Y ⟶ X) (r : u ≫ v = 𝟙 X)
    (g : pair u ⟶ᵈ of Y)
    (w : pairι u ≫ᵈ g = (of Y).id - (ofHom v ≫ᵈ ofHom u)) (T : Theory C) :
    Sect (g.ev T) ((pairι u).ev T) := by
  refine short _ ((ofHom u).ev T) ?_ ((ofHom v).ev T) _ ?_ ?_
  · unfold Dia.Hom.ev
    rw [eval_pairι]
    exact fiberShort ..
  · rw [← Dia.Hom.ev_post, ← ofHom_comp, r, ofHom_id, Dia.Hom.ev_id]
  · rw [← Dia.Hom.ev_post, w, Dia.Hom.ev_sub, Dia.Hom.ev_id, Dia.Hom.ev_post]

private def capMap (z : E.space.pt (.id k)) := (plug_lift z).choose

private lemma capMap_sect (z : E.space.pt (.id k)) (T : Theory (QP k)) :
    Sect ((capMap z).ev T)
      ((T.pull (plug z)).fiberFst.H) := by
  have i := plug_ev (plug z) E.toTrivial (Subsingleton.elim ..)
    (capMap z) (plug_lift z).choose_spec T
  unfold Dia.Hom.ev at i
  rw [eval_pairι] at i
  exact i

/-- Diagram giving compact pull in degree one. -/
public def tap {K : SNC k} [LinearOrder K.D.I] {z : E.space.pt (.id k)}
    (a : K.D.ccube.Aug (plug z)) : K.cache ⟶ᵈ of E :=
  a.toPair ≫ᵈ capMap z

open _root_.Topology Topology Filter

private lemma sect_dry {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [OpenLC Y]
    {e : Y} {f : X → Y} (h : Continuous f)
    (k : principal (Set.range f) ≤ 𝓝 e)
    {M : Type} [AddCommGroup M]
    {g : (Betti Y M).Hom (RelBetti h M)}
    (t : Sect g (bRelOut h M))
    (y : Betti Y M) :
    g ((Betti Y M).part 1 y) = (kRel h k M).H (dry e M y) := by
  rw [← kι_dry e y, ← bRelOut_kRel h k, ← DG.Hom.composeRight_apply]
  exact DFunLike.congr_fun (show _ = _ from t) _

public lemma plug_filter {z : E.space.pt (.id k)} (hz : E.space.map s rfl z = e) :
    principal (Set.range ((plug z).pt s)) ≤ 𝓝 e := by
  rintro _ h _ ⟨x,rfl⟩
  subst e
  exact mem_of_mem_nhds h

public lemma tap_dry {K : SNC k} [LinearOrder K.D.I] {z : E.space.pt (.id k)}
    (hz : E.space.map s rfl z = e) [OpenLC (E.space.pt s)]
    (a : K.D.ccube.Aug (plug z))
    {M : Type} [AddCommGroup M]
    (y : Betti (E.space.pt s) M) :
    ((tap a).pt s).B M ((Betti (E.space.pt s) M).part 1 y) =
      (a.toPair.pt s).B M
        ((kRel ((plug z).pt s).hom.continuous (plug_filter hz) M).H (dry e M y)) := by
  unfold tap
  unfold Dia.Hom.pt Dia.Hom.B
  rw [Dia.Hom.map_post, Dia.Hom.ev_post,DG.Hom.composeRight_apply]
  refine congrArg _ ?_
  refine sect_dry ((plug z).pt s).hom.continuous (plug_filter hz)
    (g := ((capMap z).map (QP.ptFunctor s)).ev (Sing M)) ?_ y
  exact capMap_sect z ((Sing M).pre (QP.ptFunctor s))

/-- Diagram adjunction. The compact-side pairing on the cache
against ordinary cohomology transposes `tap` on degree one to push. -/
public theorem pd_tap {K : SNC k} [LinearOrder K.D.I]
    {z : E.space.pt (.id k)} {f : K.U ⟶ E}
    (h : (K.U.scene s).Feeds (E.scene s) t e (f.pt s))
    (proj : E.Proj) (hz : E.space.map s rfl z = e)
    (a : K.D.ccube.Aug (plug z)) (fac : K.j ≫ a.main = f)
    {A : Type} [CommRing A] (x : K.U.B s A) (y : E.B s A) :
    E.pd proj s A y (h.pour A x) =
      K.pd s A (((tap a).pt s).B A ((E.B s A).part 1 y)) x := by
  have := (E.scene s).openLC
  have w := (tap_dry hz a y).trans
    (K.toCache_kPull s a f fac.symm (plug_filter hz) h.tends (dry e A y)).symm
  erw [E.pd_eq, E.trace_eq, w, K.pd_toCache]
  exact h.classic_pour y x

end Spout
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate
