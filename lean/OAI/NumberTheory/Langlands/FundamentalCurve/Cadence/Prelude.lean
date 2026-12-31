module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cadence.Chord
public import OAI.NumberTheory.Langlands.Provision
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Unique
public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RelAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Cadence.Wake
import OAI.NumberTheory.Langlands.FundamentalCurve.Camouflage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormShift
import OAI.NumberTheory.Langlands.AF
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LandingExists
import OAI.NumberTheory.Langlands.ED.Horizontal
import OAI.NumberTheory.Langlands.FundamentalCurve.Cadence.Play
import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Choir
import OAI.NumberTheory.Langlands.FundamentalCurve.Garden.Plots

/-! # Lifting a chord -/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cadence

open ArithmeticIntersections Arith
open scoped Ac

/-! ## Representatives across both limits -/

section

open ED Filter Topology

variable [Division] [RelAPI]
variable {I : Type} {U : UFrame I}
variable {d : Type} [Fintype d]

omit [Division] [RelAPI] in
private lemma shift_form {R : Arith} (w : R.Place) (A : R.Bundle) :
    ((w.addShift 0).bundle A).form = A.form := by
  have h {X Y : R.Bundle} (e : X = Y) : HEq X.form Y.form := by cases e; rfl
  refine Eq.trans (b := (A.shift w 0).form) (eq_of_heq (h (w.addShift_bundle ..))) ?_
  exact (A.shift_form w 0).symm.trans (Form.shift_zero ..)

private lemma shift {R S : Arith} [R.Coherent]
    {p : Passage U (fun _ => R) S} {X : I → RelDiagram d R} {A : Diagram d S.B}
    (l : Lands p X A) (w : R.Place) :
    Lands p (fun i => (X i).post (w.addShift 0)) A := by
  refine Mirage.lands (X := X) (Y := fun i => (X i).post (w.addShift 0))
    ⟨fun _ _ => .refl _,?_,?_⟩ l
  · intro W
    change Tendsto (fun i => edist ((X i W).form.reframe (.refl _))
      ((w.addShift 0).bundle (X i W)).form) _ _
    simp [shift_form]
  · intro i W V f
    change (AF.id _).relMap ((X i).rel f) =
      (aid _).asRel ≫ᵣ (X i).rel f ≫ᵣ (aid _).asRel
    simp

variable {G : Type} [Group G] [TopologicalSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {m : PrimeMotion P G} {close : Bool} {s : Scalar R}
variable {T S : Arith}
variable {u : Power U (m.horiz close).R T} {v : Power U R S}

private lemma ride [R.Coherent] (scene : Scene m close s u v) (w : R.Place)
    {A : Diagram d T.B} {X : I → RelDiagram d (m.horiz close).R} (l : Lands u.pass X A)
    {z y} (hz : Tendsto z U.f (𝓝 y))
    {g f} (hg : Swings m close u z y g) (hf : Sends m close u v f) :
    Lands v.pass (fun i => (X i).post (m.moved close w 0 (z i)))
      ((A.post g.bundleAF).post f.bundleAF) := by
  have t : Tendsto (fun i => (z i).scale) U.f (𝓝 y.scale) :=
    (TimeGroup.continuous_scale.tendsto _).comp hz
  have r := hg.lands (fun i => scene.zoom _) t l
  have k := hf.lands (fun _ => scene.az) tendsto_const_nhds r
  simp only [PrimeMotion.moved, WireSys.SubRightAct.moved, WireSys.SubRightAct.twist,
    ← RelDiagram.post_post, mul_zero, zero_div]
  exact shift k w

variable [BasedUniqueAPI] [BasedLiftAPI false] [BasedTestAPI]

lemma cross [U.CI] [R.Coherent] (scene : Scene m close s u v)
    (deck : close = true → DanceFloor m)
    (A : Diagram d T.B) (r : Width d → ℝ) :
    ∃ X : Raise I m false d, X.r = r ∧
      ∀ {z y}, Tendsto z U.f (𝓝 y) →
      ∀ {g f}, Swings m close u z y g → Sends m close u v f →
        Lands v.pass (X.moved z) ((A.post g.bundleAF).post f.bundleAF) := by
  obtain ⟨X,l⟩ := u.exists_lands A
  let w := P.place ⟨2,Nat.prime_two⟩
  cases close with
  | false =>
    exact ⟨⟨X,w,fun _ => 0,r⟩,rfl,fun {_ _} hz {_ _} hg hf => ride scene w l hz hg hf⟩
  | true =>
    obtain ⟨Y,h⟩ := Camouflage.possible (U := U) (deck rfl) X
    exact ⟨⟨Y,w,fun _ => 0,r⟩,rfl,fun {_ _} hz {_ _} hg hf =>
      h.moved (deck rfl) w (fun _ => 0) hz (ride scene w l hz hg hf)⟩

end

/-! ## Growing renewal data -/

section

open ED Garden Filter Topology _root_.MeasureTheory

variable [Division]
variable {I : Type} {U : UFrame I}
variable {G : Type} [Group G] [TopologicalSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {m : PrimeMotion P G} {close : Bool} {s : Scalar R}
variable {T S : Arith}
variable {u : Power U (m.horiz close).R T} {v : Power U R S}
variable {A : Diagram Unit T.B} {a : TimeGroup G → (chime v s).H}
variable (h : Chord m s close u v A a)
local notation "tH" => tone m close s u
local notation "tA" => chime v s

structure Loaded (s' : Scalar S) (p : Passage U (fun _ => R) S)
    (a : TimeGroup G → s'.H) (X : Raise I m false Unit) : Prop where
  zero : X.r 0 = 0
  continuous : Continuous a
  every {z y} (hz : Tendsto z U.f (𝓝 y)) (hc : IsCompact (closure (Set.range z))) :
    ∃ B, Blooms X p s' z y B ∧ s'.vec B (asVector 1) = a y ∧
      ‖a y‖ ^ 2 = y.scale * X.r (Width.sq 1)

omit [Division] in
lemma as_one : asVector (1 : Unit → GaussRat) = 1 := by
  ext
  simp [asVector]

omit [Division] in
private lemma mat_im (W : Width Unit) (i j) : (W.mat i j).im = 0 := by
  cases i
  cases j
  have e := congrArg (fun x => (x () ()).im) W.star_mat
  simp [Matrix.star_apply] at e
  linarith

include h

private lemma traced : traceWidth (inside A) (Width.sq 1) = ‖(tH).vec A 1‖ ^ 2 := by
  have unit : Pi.basisFun ℂ Unit () = 1 := by ext; simp
  have e := h.definite ()
  rw [DefiniteMark, unit] at e
  simp [traceWidth,inside,Width.mat_sq,dir,unit,e]

variable [Division.Laws] [PencilExtension.{0}] [DeviationAPI] [RelAPI]
variable [BasedUniqueAPI] [BasedLiftAPI false] [BasedTestAPI]

lemma loaded [U.CI] [R.Coherent]
    (song : Unison Unit)
    (deck : close = true → DanceFloor m)
    (scene : Scene m close s u v) :
    ∃ X : Raise I m false Unit, Loaded tA v.pass a X := by
  obtain ⟨X,e,l⟩ := cross scene deck A (traceWidth (inside A))
  refine ⟨X,?_,h.continuous,?_⟩
  · simp [e, traceWidth]
  intro z y hz hc
  obtain ⟨g,f,hg,hf,eq⟩ := h.vectors hz hc
  let := scene.left
  let := scene.right
  have zg := scene.similarity hg
  have zf := scene.isometric hf
  have hor := zg.horiz h.family
  obtain ⟨r⟩ := l hz hg hf
  refine ⟨_, ⟨?_, zf.horiz hor, ?_⟩, as_one ▸ eq, ?_⟩
  · exact ⟨fun W _ => r.bridge W, fun _ _ => r.lifts⟩
  · intro W _
    rw [e]
    let b : T.Bundle := A W
    refine ⟨(hf.rank _).trans ((hg.rank _).trans
      ((h.family.rank zg.src W).trans h.rank)),?_⟩
    have steady : b.slope = _ :=
      song.steady ⟨zg.src,h.family,h.rank⟩ h.definite h.neutral W (mat_im W)
    change (f.bundle (g.bundle b)).dAbs _ = _
    rw [Bundle.dAbs_integral, hf.slope, hg.slope, steady]
    rw [Measure.map_dirac, Measure.map_dirac, integral_dirac]
    simp
  · rw [e, traced h, ← eq]
    change ‖(tA).vec ((A.post g.bundleT.toAF).post f.bundleT.toAF) 1‖ ^ 2 = _
    rw [zf.vec_post_one hor, LinearIsometry.norm_map,
      zg.vec_post h.family, norm_smul, LinearIsometry.norm_map, mul_pow,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt y.scale_pos.le]

end

/-! ## A lift from chords -/

section

open ED Garden Filter Topology
open scoped InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable [Division]

section
variable {I : Type} {U : UFrame I}
variable {G : Type} [Group G] [TopologicalSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {m : PrimeMotion P G}
variable {S : Arith} {p : Passage U (fun _ => R) S} {s' : Scalar S}
variable {X : Raise I m false Unit} {a : TimeGroup G → s'.H}
variable [T2Space G]
variable (h : Loaded s' p a X)
include h

private lemma constant (y) :
    ∃ B, Blooms X p s' (fun _ => y) y B ∧ s'.vec B (asVector 1) = a y ∧
      ‖a y‖ ^ 2 = y.scale * X.r (Width.sq 1) :=
  h.every tendsto_const_nhds (Set.finite_range_const.isCompact.closure)

private lemma sprout : Seed X p s' :=
  let ⟨_,b,_⟩ := constant h 1
  ⟨h.zero,_,b⟩

private lemma references (y) :
    Reference X p s' 1 (a y) (fun z => ⟪a z, a y⟫_ℝ) := by
  obtain ⟨_,b,e,_⟩ := constant h y
  rw [as_one] at e
  refine ⟨⟨_,b.horizontal,e⟩, h.continuous.inner continuous_const, ?_⟩
  intro z t hz hc
  obtain ⟨_,b,e,_⟩ := h.every hz hc
  exact ⟨_,b,by rw [e]⟩

end

public lemma LiftSequence.complete
    [Division.Laws] [PencilExtension.{0}] [DeviationAPI] [RelAPI]
    [BasedUniqueAPI] [BasedLiftAPI false] [BasedTestAPI]
    [ProvisionAPI] [HeightAPI]
    (vr : VerticalRenewal) (song : Unison Unit)
    (mot : LimitMotions) : LiftSequence := by
  intro G _ _ _ _ _ L I U R P t _ l m s close S Q t' _ l' m' s' T u v φ _ fair form ballot
  have eq : s' = chime v s := funext fun x =>
    (ballot.scalar x).symm.trans (diagonal_chime ballot.diag.some s x)
  subst s'
  refine ⟨rfl,?_⟩
  intro A a h
  have deck (hc : close = true) : DanceFloor m :=
    let d c := (ProvisionAPI.get fair c (fun _ => form hc)).toDanceDeck
    ⟨fair.ambient, (d false).optimizer, (d false).regular,
      fun _ => (d _).horiz, fun _ => (d _).compatible, fun _ => (d _).translate⟩
  let := fair.ambient
  obtain ⟨X,k⟩ := loaded h song deck ((mot fair ballot.left_valid form).scene u v)
  have p := (vr fair ballot.left_valid).primavera ballot
  obtain ⟨_,b⟩ := p.renew X (sprout k)
  have r := choir p.target b
  have real : Width.sq (1 : Unit → GaussRat) ∈ realWidths := by
    simpa using! real_square (1 : Unit → ℚ)
  refine ⟨p.target, r.genuine, r.law, r.lift 1 real a k.continuous ?_ ?_⟩
  · exact fun y => Submodule.le_topologicalClosure _ (Submodule.subset_span (references k y))
  · exact fun y => (constant k y).choose_spec.2.2

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Cadence
