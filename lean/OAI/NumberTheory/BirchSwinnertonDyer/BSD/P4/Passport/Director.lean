module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Germ.Germ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Sheet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.NatHom.Tangent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AffineFunc
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Sch.EtaleTopology
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.NilPullback

/-!
# Scene for the kiosk

On the affine curve, at any anchor we can track a generic moving point
so that, for any profile cost, we can obtain a sheet with uniform cost
on each safe set. The sheet uses an étale parameter chosen at the start.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport
open Slicing P2 Common AlgebraicGeometry CategoryTheory Filter

local notation "Ω" => AlgebraicClosure ℚ
local notation "Ga" => GS.space (GS.Ga Ω)

variable {X : Sch Ω}

/-- Scene tracking a generic point, realizable with uniform cost on
safe sets of a sheet. -/
structure Director (x : X.pts Ω) where
  I : Type
  scene : Scene I
  point : I → X.pts Ω
  tracks : scene.scalar.Tracks X x point
  q : X ⟶ Ga
  localCoord : q.ramification x = 1
  extract (H : I → Prop) (p : I → Pole) : (∀ᶠ i in scene.base, H i) → scene.Profile p →
    ∃ F : Sheet X, F.φ ≫ q = F.z ∧ (∃ y, F.φ.onPts Ω y = x) ∧
      ∃ idx : F.V.pts Ω → I, (∀ y, point (idx y) = F.φ.onPts Ω y ∧ H (idx y)) ∧
        ∀ S, Safe S → ∃ b : Pole, 0 ≤ b ∧ b.IsPin ∧ ∀ y ∈ S, p (idx y) ≤ b


variable [hx : SmoothOfRelativeDimension 1 X.scheme.hom]

attribute [local instance] Sch.smooth_ga

private def eval (f : X.Func) : X ⟶ Ga where
  app := fun _ y => X.eval y f
  naturality := fun i hi y => DFunLike.congr_fun (Sch.eval_map i hi y) f

lemma exists_q (x : X.pts Ω) [X.Aff] :
    ∃ q : X ⟶ Ga, q.ramification x = 1 := by
  let p : X.Param x := Classical.choice (X.nonempty_param x)
  by_contra! h
  apply p.regular
  apply Sch.eval_injective
  ext f
  let q := eval f
  have qq := h q
  rw [q.ramification_eq p, Ne, Sch.arcOrder_eq_one] at qq
  have e := not_not.mp qq
  rw [q.center_app, ← q.app_constArc] at e
  rw [Sch.eval_map, Sch.eval_map]
  exact e


open Germ

omit hx in
private theorem spec {A : Type} [CommRing A] [Algebra Ω A] [Countable A]
    (φ : Sch.spec (algebraMap Ω A) ⟶ X) (q : X ⟶ Ga)
    (hφ : Etale φ.scheme.left) (hq : Etale (φ ≫ q).scheme.left)
    (x : X.pts Ω) (a : A →ₐ[Ω] Ω)
    (ha : φ.onPts Ω ⟨a.toRingHom, by ext z; exact a.commutes z⟩ = x)
    (h : q.ramification x = 1) : Nonempty (Director x) := by
  subst x
  let Z := Sch.spec (algebraMap Ω A)
  obtain ⟨G⟩ := garden a
  let o : Z.pts Ω := ⟨a.toRingHom, by ext z; exact a.commutes z⟩
  let pnt (i : Param A) : Z.pts Ω := ⟨i.val.comp MvPolynomial.C, i.property⟩
  have tr : G.scene.scalar.Tracks Z o pnt :=
    (Control.tracks_spec _ _ _).mpr fun f =>
      ⟨MvPolynomial.C f, center_C _ _, .of_forall (fun _ => rfl)⟩
  refine ⟨Param A, G.scene, _, tr.map φ, q, h, fun H p hH hp => ?_⟩
  obtain ⟨U, hu, paid⟩ := G.uniform hp
  obtain ⟨⟨s, B, _, u, b, h₁,h₂,h₃⟩, Hs⟩ := G.realize _ (hH.and (eventually_mem_set.mpr hu))

  let V := Sch.spec (u.comp k)
  let y0 : V.pts Ω := ⟨b, by ext z; change (b.comp u) (k z) = z; rw [h₂, center_k]⟩
  let e : V ⟶ Z := Sch.specMap (u.comp MvPolynomial.C) rfl
  have ee : Etale e.scheme.left :=
    (Sch.prop_specMap (@Etale) _).mpr (HasRingHomProperty.Spec_iff.mpr h₁)
  let F : Sheet X := {
    V := V
    aff := by unfold V; infer_instance
    φ := e ≫ φ
    z := e ≫ (φ ≫ q)
    etaleφ := by rw [Sch.scheme_comp, Over.comp_left]; infer_instance
    etalez := by rw [Sch.scheme_comp, Over.comp_left]; infer_instance
  }
  let idx (y : V.pts Ω) : Param A := ⟨y.val.comp u, y.property⟩
  have both (y) : H (idx y) ∧ idx y ∈ U := Hs (idx y) fun f hf => by
    change y.val (u f) = _
    rw [h₃ f hf, map_zero]
  refine ⟨F, Category.assoc .., ⟨y0, ?_⟩, idx, fun y => ⟨rfl,(both y).1⟩, fun S hS => ?_⟩
  · change φ.onPts Ω (e.onPts Ω y0) = _
    refine congrArg (φ.onPts Ω) (Subtype.ext ?_)
    ext g
    change (b.comp u) (MvPolynomial.C g) = a g
    rw [h₂, center_C]

  · have bd : Garden.Bounded (idx '' S) := by
      intro f
      let g := V.mkFunc (fun y => y.val (u f)) (fun _ _ _ => rfl)
      obtain ⟨c, hc⟩ := hS g
      refine ⟨c, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      have k : V.eval y g = y.val (u f) := V.eval_mkFunc ..
      exact k ▸ hc y hy
    obtain ⟨b,hb,kb,fb⟩ := paid _ (by rintro _ ⟨y, _, rfl⟩; exact (both y).2) bd
    exact ⟨b,hb,kb,fun _ hy => fb _ (Set.mem_image_of_mem _ hy)⟩

private theorem finite_countable (A : Type) [CommRing A] [Algebra Ω A]
    (h : Algebra.FiniteType Ω A) : Countable A := by
  obtain ⟨ι, _, _, he⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial'.mp h
  have := mv_countable ι Ω
  exact he.countable

theorem director [X.Aff] (x : X.pts Ω) : Nonempty (Director x) := by
  obtain ⟨q, h⟩ := exists_q x
  obtain ⟨U, hu, he⟩ := q.exists_etale_open _ h
  let y : U.obj.pts Ω := ⟨x,hu⟩
  obtain ⟨c,hc⟩ := U.obj.exists_affChart_contains y
  obtain ⟨o,ho⟩ := (c.contains_iff_range _).mp hc

  let := c.a.toAlgebra
  have : LocallyOfFiniteType U.obj.scheme.hom := by
    have := SmoothOfRelativeDimension.smooth 1 X.scheme.hom
    rw [← Over.w U.ι.scheme]
    infer_instance
  have : Countable c.S := finite_countable _ c.finiteType
  refine spec (A := c.S) (c.hom ≫ U.ι) q ?_ ?_ x
    ⟨o.val, DFunLike.congr_fun o.property⟩ (congrArg Subtype.val ho) h
  · rw [Sch.scheme_comp, Over.comp_left]; infer_instance
  · rw [Category.assoc, Sch.scheme_comp, Over.comp_left]; infer_instance


omit hx

/-- A finite generating set of regular functions. -/
structure Cage (X : Sch Ω) where
  s : Finset X.Func
  spans : Algebra.adjoin Ω (s : Set X.Func) = ⊤

theorem cage [X.Aff] [LocallyOfFiniteType X.scheme.hom] : Nonempty (Cage X) := by
  have h := (Sch.prop_func X (@LocallyOfFiniteType)).mp inferInstance
  have : Algebra.FiniteType Ω X.Func := by
    rw [← RingHom.finiteType_algebraMap]
    exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp h
  obtain ⟨s,e⟩ := this.out
  exact ⟨s,e⟩


namespace Cage
variable (C : Cage X)

def range (b : Pole) : Set (X.pts Ω) := {x | ∀ f ∈ C.s, b.Fits (X.eval x f)}

open Pole in
lemma safe (b : Pole) : Safe (C.range b) := by
  intro f
  have : f ∈ Algebra.adjoin Ω (C.s : Set X.Func) := C.spans ▸ trivial
  induction this using Algebra.adjoin_induction with
  | mem _ hf => exact ⟨b, fun _ hx => hx _ hf⟩
  | algebraMap r =>
    refine ⟨growth r, fun x _ => ?_⟩
    rw [Sch.eval_algebraMap]
    exact Fits.self _
  | add _ _ _ _ ih ik =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨d,hd⟩ := ik
    exact ⟨(c ⊔ d) + Real.log 2 • H,
      fun x hx => by rw [map_add]; exact ((hc x hx).mono le_sup_left).add ((hd x hx).mono le_sup_right)⟩
  | mul _ _ _ _ ih ik =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨d,hd⟩ := ik
    exact ⟨c+d, fun x hx => by rw [map_mul]; exact (hc x hx).mul (hd x hx)⟩

lemma cost {I} {S : Scene I} {a : X.pts Ω} {x : I → X.pts Ω}
    (h : S.scalar.Tracks X a x) :
    ∀ᶠ t in S.cost, ∀ f ∈ C.s, t.v.abs (X.eval (x t.i) f) ≤ t.c := by
  refine (eventually_all_finset C.s).mpr fun f _ => ?_

  exact S.cost_scalar ((Control.tracks_ga ..).mp (h.map (eval f)))

end Cage


open scoped unitInterval BSD.Common.Analytic

/-- The projected path is uniquely determined among continuous paths
by its initial value and its trace in the étale coordinate. We don't
require that coordinate on X to be étale away from the sheet image. -/
lemma Sheet.path_eq (F : Sheet X) (q : X ⟶ Ga) (e : F.φ ≫ q = F.z)
    (τ : Ω →+* ℂ) [T2Space (X.pt τ)]
    (f : I → F.V.pt τ) (cf : Continuous f)
    (p : I → X.pt τ) (cp : Continuous p) (h₀ : p 0 = F.φ.app τ (f 0))
    (h : ∀ t, q.app _ (p t) = F.z.app _ (f t)) : ∀ t, p t = F.φ.app τ (f t) := by
  let g (t) := F.φ.app τ (f t)
  have hf := F.φ.isLocalHomeomorph_app τ
  have cg : Continuous g := hf.continuous.comp cf
  have hh := (F.z.isLocalHomeomorph_app τ).isLocalHomeomorphOn (s := Set.univ)
  rw [← e] at hh
  change IsLocalHomeomorphOn (q.app τ ∘ F.φ.app τ) _ at hh
  have he := hh.of_comp_right hf.isLocalHomeomorphOn

  have open_eq : IsOpen {t | p t = g t} := by
    apply isOpen_iff_mem_nhds.mpr
    intro t (ht : p t = g t)
    obtain ⟨u, hu, eq⟩ := he (g t) ⟨f t, trivial, rfl⟩
    filter_upwards [cg.continuousAt (u.open_source.mem_nhds hu),
      cp.continuousAt (u.open_source.mem_nhds (ht.symm ▸ hu))] with t' hg hp
    apply u.injOn hp hg
    rw [← eq, h, ← e]
    rfl
  have both : IsClopen {t | p t = g t} := ⟨isClosed_eq cp cg, open_eq⟩
  exact fun t => Set.ext_iff.mp (both.eq_univ ⟨0,h₀⟩) t |>.mpr trivial

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport
