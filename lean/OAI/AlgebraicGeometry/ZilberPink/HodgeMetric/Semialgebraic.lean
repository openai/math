module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.Segment
public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.CircleEstimate
public import OAI.NumberTheory.Transcendence.Geo.SA.Topology
import OAI.NumberTheory.Transcendence.Geo.SA.Quantifier

/-!
# Semialgebraic placements along lines and rims

SemialgebraicMark induction also like `FlagGeneration.GeometricDetection.Window`.
-/

public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

open Transport OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Elementwise

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
variable {ι : Type} [Fintype ι]
variable {B : BoundaryPair E ι}
variable {n : Type} [DecidableEq n] [Fintype n]

open Geo
open scoped unitInterval

omit [Fintype ι] [FiniteDimensional ℚ E] in
lemma sa_eval (P : Plain E ι) : SA Set.univ P.eval :=
  SA.mv_aeval P.poly SA.self (fun d => by sadef)

variable {X : Type} [SACoord X]

lemma mark_coord (P : Plain E ι) (f : X → P.H.Mark) :
    Coefficients.SemialgebraicMark f ↔ SA Set.univ (fun x => P.coord (P.H.loc (f x))) := by
  refine ⟨fun h => SA.pi (fun i => h (P.X i)), fun h a => ?_⟩
  change SA _ (fun x => P.H.loc (f x) a)
  induction a using P.induction with
  | base _ => simp_rw [Sol.commutes]; sadef
  | X i => exact (show SA Set.univ (fun b : ι → ℂ => b i) from by sadef).comp h
  | add _ _ g t => simp_rw [_root_.map_add]; exact g.add t
  | mul _ _ g t => simp_rw [_root_.map_mul]; exact g.mul t
  | inv => simp_rw [P.apply_inv]; exact ((sa_eval P).comp h).inv

lemma sa_center (p : Placement B.D) : SA Set.univ (fun x => center B (p.f x)) :=
  (mark_coord B.face _).mp p.sa

omit [Fintype ι] in
lemma sa_splice {u : X → (ι → ℂ)} {v : X → ℂ} (h : SA Set.univ u) (k : SA Set.univ v) :
    SA Set.univ (fun x => splice (u x) (v x)) := by
  apply SA.pi; rintro (_|i)
  · exact k
  · change SA _ (fun x => u x i); sadef

attribute [local sadef] sa_splice
attribute [local sadef comp] sa_eval

variable {S : Set B.D.Mark}

private lemma flow {H J : Hall} (R : H.Mark → J.Mark → Prop)
    (h : ∀ p : Placement H, ∃ q : Placement J, ∀ x y, R (p.f x) y → y ∈ Set.range q.f)
    {S} (w : Window S) :
    Window {y | ∃ z ∈ S, R z y} := by
  classical
  choose f hf using h
  obtain ⟨t,g⟩ := w
  refine ⟨t.image f,?_⟩
  rintro y ⟨z,hz,r⟩
  obtain ⟨p,hp,x,rfl⟩ := g z hz
  exact ⟨_,Finset.mem_image_of_mem _ hp,hf p x y r⟩

lemma Window.rims (h : Window S) (b : NearbyMark B) :
    Window {x | ∃ y ∈ S, ∃ z, b.rim y z = x} := by
  refine flow _ (fun p => ?_) h
  have : SASpace Set.univ ↥arcSet :=
    SASpace.subtype (p := fun z : ℂ => ‖z‖ = 1 ∧ 0 ≤ z.re) (by sadef)
  refine ⟨{ X := p.X × arcSet
            f := fun x => b.rim (p.f x.1) x.2
            cont := b.rim_cont.comp ((p.cont.comp continuous_fst).prodMk continuous_snd)
            sa := ?_ }, ?_⟩
  · apply (mark_coord B.open _).mpr
    simp_rw [NearbyMark.rim, b.coord _ _ (b.rim_ok ..), b.rim_q, b.formula,bulk,size,mass]
    have e : SA Set.univ (fun x : p.X × arcSet => center B (p.f x.1)) :=
      (sa_center p).comp (by sadef)
    sadef
  · rintro x _ ⟨z,rfl⟩
    exact ⟨(x,z),rfl⟩

@[expose] def corridor (B : BoundaryPair E ι) (y : B.D.Mark) (a : ι → ℂ) (s : ℂ) :=
  ∀ i : I, center B y + ((i : ℝ)*s : ℂ) • a ∈ B.face.good

@[expose] def legs (B : BoundaryPair E ι) (S : Set B.D.Mark) : Set B.D.Mark :=
  {z | ∃ y ∈ S, ∃ a s, corridor B y a s ∧ leg B y a s = z}

lemma Window.walk (h : Window S) : Window (legs B S) := by
  refine flow _ (fun p => ?_) h
  let P (x : p.X × (ι → ℂ) × ℂ) := corridor B (p.f x.1) x.2.1 x.2.2
  have : SASpace Set.univ (Subtype P) := by
    apply SASpace.subtype
    change SA Set.univ (fun x : p.X × (ι → ℂ) × ℂ => ∀ i : I, B.face.eval
      (center B (p.f x.1) + ((i : ℝ)*x.2.2 : ℂ) • x.2.1) ≠ 0)
    have e := sa_center p
    sadef
  refine ⟨{ X := Subtype P
            f := fun x => leg B (p.f x.val.1) x.val.2.1 x.val.2.2
            cont := (leg_family B (p.cont.comp (by fun_prop)) (by fun_prop) (by fun_prop)
              (fun x => x.property)).1
            sa := ?_ }, ?_⟩
  · apply (mark_coord B.face _).mpr
    change SA Set.univ (fun x : Subtype P => center B (leg B (p.f x.val.1) x.val.2.1 x.val.2.2))
    simp_rw [fun x : Subtype P => center_leg B (p.f x.val.1) x.val.2.1 x.val.2.2 x.property]
    have e := sa_center p
    sadef
  · rintro x _ ⟨a,s,g,rfl⟩
    exact ⟨⟨(x,a,s),g⟩,rfl⟩

end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
