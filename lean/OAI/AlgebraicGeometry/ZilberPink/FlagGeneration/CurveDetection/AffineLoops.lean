module

public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.PrincipalOpen
import OAI.Analysis.AnalyticPathAvoidance
import OAI.Analysis.AnalyticRetraction
import Mathlib.Analysis.Analytic.Polynomial

/-!
# Loop avoidance in an open affine chart

Uses the path removal theorem in OAI.Analysis.HasAnalyticAvoidanceAt.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open _root_.Topology Set Filter

variable {X : Type} [TopologicalSpace X]

structure Arena (X : Type) [TopologicalSpace X] where
  ι : Type
  [fin : Fintype ι]
  pr : X → ι → ℂ
  emb : IsOpenEmbedding pr
  x : X

attribute [instance] Arena.fin

namespace Arena
variable (A : Arena X)

def ev (y : X) := MvPolynomial.aeval (R := ℂ) (A.pr y)

def near : Filter X where
  sets := {s | ∃ p, A.ev A.x p ≠ 0 ∧ ∀ y, A.ev y p ≠ 0 → y ∈ s}
  univ_sets := ⟨1,by simp,fun _ _ => mem_univ _⟩
  sets_of_superset := fun ⟨_,h,k⟩ t => ⟨_,h,fun y e => t (k y e)⟩
  inter_sets := by
    rintro s t ⟨p,h,k⟩ ⟨q,h',k'⟩
    refine ⟨p*q,by rw [map_mul]; exact mul_ne_zero h h',fun y e => ?_⟩
    rw [map_mul,mul_ne_zero_iff] at e
    exact ⟨k y e.1,k' y e.2⟩

lemma self {P : X → Prop} (h : ∀ᶠ y in A.near, P y) : P A.x :=
  let ⟨_,n,k⟩ := h
  k _ n

lemma away {p} (h : A.ev A.x p ≠ 0) : ∀ᶠ y in A.near, A.ev y p ≠ 0 :=
  ⟨_,h,fun _ e => e⟩

private lemma entire (p : MvPolynomial A.ι ℂ) (x : A.ι → ℂ) :
    AnalyticAt ℂ (fun y => MvPolynomial.aeval y p) x := by
  exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p

lemma continuous_ev (p) : Continuous fun y => A.ev y p :=
  continuous_iff_continuousAt.mpr fun y =>
    (A.entire p (A.pr y)).continuousAt.comp A.emb.continuous.continuousAt

lemma eventually_nhds {P : X → Prop} (h : ∀ᶠ y in A.near, P y) :
    ∀ᶠ y in A.near, ∀ᶠ z in 𝓝 y, P z := by
  obtain ⟨p,n,k⟩ := h
  exact (A.away n).mono fun y hy => ((A.continuous_ev p).continuousAt.eventually_ne hy).mono k

private lemma route (p) (x : X) :
    OAI.Analysis.HasAnalyticAvoidanceAt {y | A.ev y p ≠ 0} x := by
  let s := range A.pr
  let e : X ≃ₜ s := A.emb.isEmbedding.toHomeomorph
  have r : OAI.Analysis.HasLocalAnalyticRetractions s :=
    OAI.Analysis.hasLocalAnalyticRetractions_of_eventually fun _ hx =>
      ⟨id,analyticAt_id,A.emb.isOpen_range.eventually_mem hx,.rfl⟩
  have h : OAI.Analysis.HasAnalyticAvoidanceAt {y | A.ev y p ≠ 0} (e.symm (e x)) := by
    refine OAI.Analysis.HasAnalyticAvoidanceAt.of_openEmbedding e.symm.isOpenEmbedding (r.analyticAvoidanceAt ?_ _)
    have g (u : s) : A.ev (e.symm u) p = MvPolynomial.aeval u.val p := by
      have : A.pr (e.symm u) = u.val := congrArg Subtype.val (e.apply_symm_apply u)
      rw [ev,this]
    intro u hu
    exact ⟨fun y => MvPolynomial.aeval y p, fun v _ => A.entire p v,
      by dsimp only; rw [← g]; exact hu,
      fun w hw => by dsimp only; rw [← g]; exact not_not.mp hw⟩
  rwa [e.symm_apply_apply] at h

lemma reroute {P : X → Prop} (h : ∀ᶠ y in A.near, P y) (q : Path A.x A.x) :
    ∃ r, q.Homotopic r ∧ ∀ i, P (r i) := by
  obtain ⟨p,n,k⟩ := h
  let s := {y | A.ev y p ≠ 0}
  have so : IsOpen s := isOpen_ne_fun (A.continuous_ev p) continuous_const
  let f : C(s,X) := ⟨_,continuous_subtype_val⟩
  let b : s := ⟨_,n⟩
  have r : range f = s := Subtype.range_coe
  obtain ⟨⟨a⟩,e⟩ := OAI.Analysis.pathClass_map_surjective_of_analyticAvoidance f so.isOpenEmbedding_subtypeVal
    (by rw [r]; exact A.route _) b b (.mk q)
  exact ⟨a.map f.continuous,Path.Homotopic.Quotient.eq.mp e.symm, fun i => k _ (a i).property⟩

lemma loop_section {Y : Type} [TopologicalSpace Y] (g : C(Y,X))
    (r : X → Y) (h : ∀ᶠ y in A.near, ContinuousAt r y ∧ g (r y) = y)
    (b : Y) (hb : r A.x = b) (q : Path (g b) (g b)) :
    ∃ p : Path b b, (p.map g.continuous).Homotopic q := by
  subst b
  have e := (A.self h).2.symm
  obtain ⟨q',he,h'⟩ := A.reroute h (q.cast e e)
  let p := q'.map' (f := r) (by rintro _ ⟨i,rfl⟩; exact (h' i).1.continuousWithinAt)
  have eq : p.map g.continuous = q'.cast e.symm e.symm := by ext i; exact (h' i).2
  refine ⟨p,?_⟩
  rw [eq]
  exact he.symm.pathCast e.symm e.symm
