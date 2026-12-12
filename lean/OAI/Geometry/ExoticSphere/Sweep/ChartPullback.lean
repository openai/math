import OAI.Geometry.ExoticSphere.Sweep.ColoredLink
import OAI.Geometry.Skein.WeightedTangle.EnhancedComparison

/-!
Compare the phase and marks of a lifted term with those of a reference wire and restrict the
difference to disjoint charts.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.lazyProjDelta false

namespace Sweep

open Manifold.Gluing Set Function Filter _root_.Topology
open Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open Skein.Cylinder (PlacementPiecewiseSmooth)
open Skein.TangleCategory (Frame pullFrame support)
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

variable {X : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N : Manifold.Collars.CollaredPiece 2}
  {U : Manifold.Collars.OrientedManifold 2} [Nonempty U.X] {i j k : Interval} {t : OrderedTriple}

open Skein.WeightedTangle.EnhancedComparison

variable {s : Background .lifted M} {n : Background .lifted N}
  {A : OrdinaryTheory} {T : TwistedTheory A} {R : Manifold.Collars.CollaredPiece 2}

abbrev PhaseField (M : Manifold.Collars.CollaredPiece 2) := M.inside.X → Additive Circle

open scoped Classical in
def pushPhase (e : Skein.WeightedTangle.Placement M N) (a : PhaseField M) : PhaseField N :=
  Function.extend e.f a 0

lemma pushPhase_at (e : Skein.WeightedTangle.Placement M N) (a : PhaseField M) (x) :
    pushPhase e a (e.f x) = a x :=
  e.inj.extend_apply ..

lemma pushPhase_off (e : Skein.WeightedTangle.Placement M N) (a : PhaseField M) (y)
    (h : y ∉ range e.f) :
    pushPhase e a y = 0 :=
  dite_eq_right h

lemma pushPhase_zero (e : Skein.WeightedTangle.Placement M N) : pushPhase e 0 = 0 := by
  funext y
  by_cases h : y ∈ range e.f
  · obtain ⟨x, rfl⟩ := h; exact pushPhase_at ..
  exact pushPhase_off _ _ _ h

lemma pushPhase_add (e : Skein.WeightedTangle.Placement M N) (a b : PhaseField M) :
    pushPhase e (a+b) = pushPhase e a + pushPhase e b := by
  funext y
  rw [Pi.add_apply]
  by_cases h : y ∈ range e.f
  · obtain ⟨x, rfl⟩ := h; rw [pushPhase_at, pushPhase_at, pushPhase_at, Pi.add_apply]
  rw [pushPhase_off _ _ _ h, pushPhase_off _ _ _ h, pushPhase_off _ _ _ h, add_zero]

lemma pushPhase_then (e : Skein.WeightedTangle.Placement M N)
    (f : Skein.WeightedTangle.Placement N R) (a : PhaseField M) :
    pushPhase f (pushPhase e a) = pushPhase (e.comp f) a := by
  funext y
  by_cases h : y ∈ range (e.comp f).f
  · obtain ⟨x, rfl⟩ := h
    rw [pushPhase_at]; exact (pushPhase_at f _ (e.f x)).trans (pushPhase_at ..)
  rw [pushPhase_off _ _ _ h]
  by_cases k : y ∈ range f.f
  · obtain ⟨x, rfl⟩ := k
    rw [pushPhase_at, pushPhase_off]
    rintro ⟨_, rfl⟩
    exact h ⟨_, rfl⟩
  exact pushPhase_off _ _ _ k

def phase (a : DecoratedTangle s) : PhaseField M := Additive.ofMul ∘ a.phase

structure LiftData (T : TwistedTheory A) (M : Manifold.Collars.CollaredPiece 2) where
  phrase : MarkedWire T.labels M
  actual : MarkedWire T.labels M
  phaseField : PhaseField M
  liftedMarks : Set (PlacedLift T M)

namespace LiftData

lemma ext {d d' : LiftData T M} (p : d.phrase = d'.phrase)
    (a : d.actual = d'.actual) (s : d.phaseField = d'.phaseField)
    (m : d.liftedMarks = d'.liftedMarks) : d = d' := by
  cases d; cases d'; cases p; cases a; cases s; cases m; rfl

instance : Zero (LiftData T M) := ⟨⟨0, 0, 0,∅⟩⟩

instance : Add (LiftData T M) := ⟨fun d e =>
  ⟨d.phrase + e.phrase, d.actual + e.actual, d.phaseField + e.phaseField, d.liftedMarks ∪ e.liftedMarks⟩⟩

instance : AddCommMonoid (LiftData T M) where
  add_assoc _ _ _ := ext (add_assoc ..) (add_assoc ..) (add_assoc ..) (union_assoc ..)
  add_comm _ _ := ext (add_comm ..) (add_comm ..) (add_comm ..) (union_comm ..)
  zero_add _ := ext (zero_add _) (zero_add _) (zero_add _) (empty_union _)
  add_zero _ := ext (add_zero _) (add_zero _) (add_zero _) (union_empty _)
  nsmul := nsmulRec

def push (d : LiftData T M) (e : Skein.WeightedTangle.Placement M N) : LiftData T N :=
  ⟨d.phrase.push e, d.actual.push e, pushPhase e d.phaseField, PlacedLift.post e '' d.liftedMarks⟩

lemma push_add (d d' : LiftData T M) (e : Skein.WeightedTangle.Placement M N) :
    (d+d').push e = d.push e + d'.push e :=
  ext (MarkedWire.push_add ..) (MarkedWire.push_add ..) (pushPhase_add ..) (image_union ..)

lemma push_zero (T : TwistedTheory A) (e : Skein.WeightedTangle.Placement M N) :
    (0 : LiftData T M).push e = 0 :=
  ext (MarkedWire.push_zero _) (MarkedWire.push_zero _) (pushPhase_zero _) (image_empty _)

lemma push_push (d : LiftData T M) (e : Skein.WeightedTangle.Placement M N)
    (f : Skein.WeightedTangle.Placement N R) :
    (d.push e).push f = d.push (e.comp f) :=
  ext (MarkedWire.push_push ..) (MarkedWire.push_push ..) (pushPhase_then ..) (image_image ..)

lemma sum {I : Type} (S : Finset I) (f : I → LiftData T M) :
    ∑ i ∈ S, f i =
      ⟨∑ i ∈ S, (f i).phrase, ∑ i ∈ S, (f i).actual, ∑ i ∈ S, (f i).phaseField,
       ⋃ i ∈ S, (f i).liftedMarks⟩ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp; rfl
  | @insert i S h ih => simp [h,ih]; rfl

end LiftData

abbrev pureTerm (T : TwistedTheory A) (a : DecoratedTangle s) :=
  blackTerm T.labels a.forget

def totalLiftData (x : MarkedLift T s) : LiftData T M :=
  ⟨markedWire x.x, markedWire (pureTerm T x.w), phase x.w, x.marks⟩

lemma totalLiftData_injective : Injective (totalLiftData (T := T) (s := s)) := by
  intro x y e
  apply MarkedLift.ext
  · apply DecoratedTangle.ext
    have a := congrArg LiftData.actual e
    have h := congrFun (congrArg MarkedWire.w a) 0
    change (blackTerm T.labels x.w.forget).profile 0 = (blackTerm T.labels y.w.forget).profile
      0 at h
    rw [blackTerm_w, blackTerm_w] at h
    exact Field.ext h (congrArg LiftData.phaseField e)
  · exact markedWire_ext (congrArg LiftData.phrase e)
  · exact congrArg LiftData.liftedMarks e

def LiftDifference (a : DecoratedTangle s) (x : MarkedLift T s) (d : LiftData T M) :=
  totalLiftData x = totalLiftData (.actual T a) + d

lemma liftDifference_actual (T : TwistedTheory A) (a : DecoratedTangle s) :
    LiftDifference a (.actual T a) 0 := (add_zero _).symm

lemma LiftDifference.unique {a : DecoratedTangle s} {x y : MarkedLift T s} {d}
    (h : LiftDifference a x d) (k : LiftDifference a y d) : x = y :=
  totalLiftData_injective (h.trans k.symm)

lemma LiftDifference.draft {a : DecoratedTangle s} {x : MarkedLift T s} {d}
    (h : LiftDifference a x d) :
    markedWire x.x = markedWire (pureTerm T a) + d.phrase :=
  congrArg LiftData.phrase h

variable {I : Type} {L : I → Manifold.Collars.CollaredPiece 2} {t : ∀ i, Background .lifted (L i)}
  [Fintype I]

omit [Fintype I] in
lemma phase_read (F : Insertion t s) (a : ∀ i, DecoratedTangle (t i)) (i) (y) :
    phase (F.insert a) ((F.placements i).f y) = Additive.ofMul (F.gauges i y) + phase (a i) y :=
  (eq_sub_iff_add_eq.mp (congrArg Additive.ofMul (F.gauges_eq_ratio a i y))).symm

lemma phase_var (F : Insertion t s) (a b : ∀ i, DecoratedTangle (t i))
    (d : ∀ i, PhaseField (L i)) (h : ∀ i, phase (b i) = phase (a i) + d i) :
    phase (F.insert b) = phase (F.insert a) + ∑ i, pushPhase (F.placements i) (d i) := by
  classical
  funext y
  rw [Pi.add_apply, Finset.sum_apply]

  by_cases e : y ∈ ⋃ i, range (F.placements i).f
  · obtain ⟨i, x, rfl⟩ := mem_iUnion.mp e
    rw [phase_read, phase_read, h, Pi.add_apply, Finset.sum_eq_single i, pushPhase_at, add_assoc]
    · intro j _ ne
      exact pushPhase_off _ _ _ (disjoint_right.mp (F.disjoint_ranges ne) ⟨_, rfl⟩)
    · simp
  rw [Finset.sum_eq_zero, add_zero]
  · exact congrArg Fiber.phase (F.insert_eq_off b a e)
  · exact fun i _ => pushPhase_off _ _ _ (fun h => e (mem_iUnion.mpr ⟨_, h⟩))

abbrev insertedTerm (T : TwistedTheory A) (F : Insertion t s) (g : NondegenerateInputs L M)
    (a : ∀ i, DecoratedTangle (t i)) :
    Term T.labels True (fun i => profile (a i)) (profile (F.insert a)) :=
  Term.weightZero T.labels _ _ F.forget g

lemma insert_pure (T : TwistedTheory A) (F : Insertion t s) (g : NondegenerateInputs L M)
    (a b : ∀ i, DecoratedTangle (t i)) :
    (insertedTerm T F g a).plug (fun i => pureTerm T (b i)) = pureTerm T (F.insert b) := by
  unfold insertedTerm pureTerm
  refine (Term.plug_weightZero F.forget g (fun i => (b i).forget)).trans ?_
  rw [Insertion.forget_decoratedTangle]

lemma markedWire_screen (F : Insertion t s) (g : NondegenerateInputs L M)
    (a : ∀ i, DecoratedTangle (t i))
    (x : ∀ i, ClosedTerm T.labels True (profile (a i)))
    (d : ∀ i, MarkedWire T.labels (L i))
    (h : ∀ i, markedWire (x i) = markedWire (pureTerm T (a i)) + d i) :
    markedWire ((insertedTerm T F g a).plug x) =
      markedWire (pureTerm T (F.insert a)) + ∑ i, (d i).push (F.placements i) := by
  have e : (insertedTerm T F g a).placements = F.placements := rfl
  rw [← insert_pure T F g a, markedWire_plug, markedWire_plug, e]
  simp only [h, MarkedWire.push_add, finsum_eq_sum_of_fintype, Finset.sum_add_distrib, add_assoc]

lemma liftDifference_extend (F : Insertion t s) (g : NondegenerateInputs L M)
    (a : ∀ i, DecoratedTangle (t i))
    (x : ∀ i, MarkedLift T (t i)) {d : ∀ i, LiftData T (L i)}
    (h : ∀ i, LiftDifference (a i) (x i) (d i)) :
    LiftDifference (F.insert a) (MarkedLift.liftOperation F g x) (∑ i,
        (d i).push (F.placements i)) := by
  rw [LiftData.sum]
  apply LiftData.ext
  · exact markedWire_screen F g a (fun i => (x i).x)
      (fun i => (d i).phrase) (fun i => (h i).draft)
  · have eq := markedWire_screen F g a (fun i => pureTerm T (x i).w)
      (fun i => (d i).actual) (fun i => congrArg LiftData.actual (h i))
    rw [insert_pure] at eq
    exact eq

  · exact phase_var F a (fun i => (x i).w) (fun i => (d i).phaseField)
      (fun i => congrArg LiftData.phaseField (h i))
  · change (⋃ i, PlacedLift.post (F.placements i) '' (x i).marks) =
      ∅ ∪ ⋃ i ∈ Finset.univ, PlacedLift.post (F.placements i) '' (d i).liftedMarks
    have k (i) : (x i).marks = (d i).liftedMarks :=
      (congrArg LiftData.liftedMarks (h i)).trans (empty_union _)
    simp [k]

abbrev liftedVacuumSite (M : Manifold.Collars.CollaredPiece 2) : Background .lifted M :=
  site (Skein.EnhancedSewing.nil .lifted M)

abbrev liftedVacuum (M : Manifold.Collars.CollaredPiece 2) : DecoratedTangle (liftedVacuumSite M) :=
  decoratedTangle Skein.EnhancedSewing.emptyTangle

lemma liftedVacuum_pure (T : TwistedTheory A) (M : Manifold.Collars.CollaredPiece 2) :
    pureTerm T (liftedVacuum M) = empty T.labels True M := rfl

lemma liftedVacuum_wire (M : Manifold.Collars.CollaredPiece 2) :
    frame (liftedVacuum M).forget = 0 :=
  emptyTangle_blank _

lemma liftedVacuum_liftData (T : TwistedTheory A) (M : Manifold.Collars.CollaredPiece 2) :
    totalLiftData (.actual T (liftedVacuum M)) = 0 := by
  exact LiftData.ext (markedWire_empty ..) (markedWire_empty ..) rfl rfl

lemma liftDifference_liftedVacuum (x : MarkedLift T (liftedVacuumSite M)) :
    LiftDifference (liftedVacuum M) x (totalLiftData x) :=
  by rw [LiftDifference,liftedVacuum_liftData,zero_add]

variable {G : BareTheory} {E : DenseEmbedding G A} {H : LaurentExpansion E T}
  {d : ForgetfulTheory G}
  (J : LiftCompatibility d H)

def AdmissibleLift (a : DecoratedTangle s) (m : LiftData T M) :=
  ∃ x : MarkedLift T s, LiftDifference a x m ∧ J.Good x

def AdmissibleLiftPath (a : DecoratedTangle s) (m n : LiftData T M)
    (f : Arrow T.laurent (profile a)) :=
  ∃ x y : MarkedLift T s, LiftDifference a x m ∧ LiftDifference a y n ∧ J.routes x y f

lemma admissibleLift_zero (a : DecoratedTangle s) :
    AdmissibleLift J a 0 :=
  ⟨_, liftDifference_actual _ _, J.actual _⟩

variable {J} {a : DecoratedTangle s} {m p q : LiftData T M}

lemma AdmissibleLift.link (ff : d.FF s) (h : AdmissibleLift J a m) (k : AdmissibleLift J a p)
    {f : Arrow T.laurent (profile a)}
    (src : markedWire f.src = markedWire (pureTerm T a) + m.phrase)
    (tgt : markedWire f.tgt = markedWire (pureTerm T a) + p.phrase) :
    AdmissibleLiftPath J a m p f := by
  obtain ⟨x, r, u⟩ := h
  obtain ⟨y, l, v⟩ := k
  have route : f.Route x.x y.x :=
    ⟨markedWire_ext (src.trans r.draft.symm), markedWire_ext (tgt.trans l.draft.symm)⟩
  obtain ⟨_, e⟩ := route.write
  exact ⟨x, y, r, l, _, J.ff ff u v _, e.symm⟩

lemma AdmissibleLiftPath.mul {g f : Arrow T.laurent (profile a)}
    (k : AdmissibleLiftPath J a p q g) (h : AdmissibleLiftPath J a m p f) :
    AdmissibleLiftPath J a m q (g * f) := by
  obtain ⟨x, y, r, l, _, hf, rfl⟩ := h
  obtain ⟨y', z, l', n, _, hg, rfl⟩ := k
  cases l.unique l'
  exact ⟨x, z, r, n, _, J.comp (a := x) (b := y) (c := z) hf hg, (Interpretation.arrow_mul ..).symm⟩

lemma AdmissibleLiftPath.read {f : T.laurentHom a.forget a.forget}
    (h : AdmissibleLiftPath J a 0 0 (T.arrow _ _ f)) (i) :
    H.expand f i ∈ range (d.map (a := a) (b := a)) := by
  obtain ⟨x, y, r, l, h⟩ := h
  obtain rfl := r.unique (liftDifference_actual ..)
  obtain rfl := l.unique (liftDifference_actual ..)

  obtain ⟨_, c, e⟩ := h
  obtain rfl := T.laurent.arrow_injective _ _ e
  exact J.reads _ c _

structure ChartPullback (a : DecoratedTangle s) (b : DecoratedTangle n)
    (e : Skein.WeightedTangle.Placement N M) :
    Prop where
  wide : HasInterior N
  frame : pullFrame (Inner N) e.f (frame a.forget) = frame b.forget

def SeparatedChartPullbacks (a : DecoratedTangle s) (b : ∀ i, DecoratedTangle (t i))
    (e : ∀ i, Skein.WeightedTangle.Placement (L i) M) :=
  Pairwise (fun i j => Disjoint (range (e i).f) (range (e j).f)) ∧
  ∀ i, ChartPullback a (b i) (e i)

variable {b : ∀ i, DecoratedTangle (t i)} {e : ∀ i, Skein.WeightedTangle.Placement (L i) M}
  {ds : ∀ i, LiftData T (L i)}

lemma SeparatedChartPullbacks.op (k : SeparatedChartPullbacks a b e) :
    ∃ F : Insertion t s, F.placements = e ∧ F.insert b = a :=
  (insertionSample_insertion e k.1 b a (fun i => (k.2 i).frame)).exists

omit [Fintype I] in
lemma SeparatedChartPullbacks.big (k : SeparatedChartPullbacks a b e) : NondegenerateInputs L M :=
  fun i => .inl (k.2 i).wide

lemma SeparatedChartPullbacks.admissibleLift (k : SeparatedChartPullbacks a b e)
    (h : ∀ i, AdmissibleLift J (b i) (ds i)) :
    AdmissibleLift J a (∑ i, (ds i).push (e i)) := by
  obtain ⟨F, rfl, rfl⟩ := k.op
  choose x r g using h
  exact ⟨_, liftDifference_extend F k.big b _ r, J.preservesLift F k.big x g⟩

section
variable [DecidableEq I] (i : I)

def singlePullback (i : I) (e : ∀ j, Skein.WeightedTangle.Placement (L j) M)
    (ds : ∀ j, LiftData T (L j)) (d : LiftData T (L i)) :=
  ∑ j, (Function.update ds i d j).push (e j)

lemma admissibleLift_through (k : SeparatedChartPullbacks a b e)
    (h : ∀ j, AdmissibleLift J (b j) (ds j))
    {c l : LiftData T (L i)} {f}
    (u : AdmissibleLiftPath J (b i) c l f) :
    ∃ m : Context T.labels True (profile (b i)) (profile a), m.placements () = e i ∧
      markedWire (m.fill (pureTerm T (b i))) =
        markedWire (pureTerm T a) + (singlePullback i e ds 0).phrase ∧
      AdmissibleLiftPath J a (singlePullback i e ds c) (singlePullback i e ds l)
        ((T.action true).applyContext m f) := by
  obtain ⟨F, rfl, rfl⟩ := k.op
  choose x r g using h
  let out (z : MarkedLift T (t i)) := MarkedLift.liftOperation F k.big (update x i z)
  have shimmer {z w} (hz : LiftDifference (b i) z w) :
      LiftDifference (F.insert b) (out z) (singlePullback i F.placements ds w) :=
    liftDifference_extend F k.big b _ (d := update ds i w) (fun j => by
      rcases eq_or_ne j i with rfl|n
      · rw [update_self, update_self]; exact hz
      rw [update_of_ne n, update_of_ne n]
      exact r j)
  obtain ⟨y, z, sy, sz, route⟩ := u

  refine ⟨EnhancedComparison.partialSubstitution F k.big (update x i y) i,
      Term.partialSubstitution_placements .., ?_,
    out y, out z, shimmer sy, shimmer sz,
    J.carry F k.big (update x i y) (update x i z) i ?_ ?_ ?_⟩
  · apply Eq.trans _ (shimmer (liftDifference_actual T (b i))).draft
    apply congrArg markedWire
    let Z := update x i (.actual T (b i))
    have H := (insertedTerm T F k.big b).fill_partialSubstitution_at (fun j => (update x i y j).x) i
      (fun j => (Z j).x) (fun j n => by dsimp [Z]; rw [update_of_ne n, update_of_ne n])
    rw [show Z i = .actual T (b i) from update_self ..] at H
    exact H
  · exact fun j n => by rw [update_of_ne n,update_of_ne n]
  · intro j
    rcases eq_or_ne j i with rfl|n
    · rw [update_self]
      obtain ⟨_, v, _⟩ := route
      exact (J.admissible v).1
    rw [update_of_ne n]; exact g j
  · rw [update_self, update_self]; exact route

end

variable {β : DecoratedTangle n} {i : Skein.WeightedTangle.Placement N M} {d₁ d₁' : LiftData T N}

lemma ChartPullback.unaryDiagram (s : ChartPullback a β i) :
    SeparatedChartPullbacks a (fun _ : Unit => β) (fun _ => i) :=
  ⟨fun {_ _} ne => (ne rfl).elim, fun _ => s⟩

lemma ChartPullback.admissibleLift (s : ChartPullback a β i) (h : AdmissibleLift J β d₁) :
    AdmissibleLift J a (d₁.push i) := by
  simpa using s.unaryDiagram.admissibleLift (fun _ => h)

lemma ChartPullback.through (s : ChartPullback a β i) (m : Context T.labels True (profile β)
      (profile a))
    (e : m.placements () = i)
    (f : m.fill (pureTerm T β) = pureTerm T a)
    {u} (h : AdmissibleLiftPath J β d₁ d₁' u) :
    AdmissibleLiftPath J a (d₁.push i) (d₁'.push i) ((T.action true).applyContext m u) := by
  obtain ⟨c, ec, fc, v⟩ :=
    admissibleLift_through () s.unaryDiagram (fun _ => admissibleLift_zero J β) h
  simp only [singlePullback, Fintype.sum_unique, update_self, LiftData.push_zero] at fc v
  have e : m = c := Context.test _ _ (e.trans ec.symm)
    (f.trans (markedWire_ext (fc.trans (add_zero _))).symm)
  rwa [e]

variable {r : Background .lifted R} {γ : DecoratedTangle r} {j : Skein.WeightedTangle.Placement R M}
  {d₂ : LiftData T R}

private abbrev casesPair (A : Bool → Type*) (x : A true) (y : A false) :
    ∀ b, A b
  | true => x
  | false => y

private abbrev two := casesPair (fun _ => Manifold.Collars.CollaredPiece 2)

private lemma pairedPullbacks (s₀ : ChartPullback a β i) (s₁ : ChartPullback a γ j)
    (e : Disjoint (range i.f) (range j.f)) :
    SeparatedChartPullbacks (L := two N R) (t := casesPair _ n r) a (casesPair _ β γ)
      (casesPair _ i j) := by
  constructor
  · rintro (_|_) (_|_) ne
    exact (ne rfl).elim
    exact e.symm
    exact e
    exact (ne rfl).elim
  · rintro (_|_)
    exact s₁
    exact s₀

lemma ChartPullback.admissibleLift_pair (s₀ : ChartPullback a β i) (s₁ : ChartPullback a γ j)
    (e : Disjoint (range i.f) (range j.f))
    (h : AdmissibleLift J β d₁) (k : AdmissibleLift J γ d₂) :
    AdmissibleLift J a (d₁.push i + d₂.push j) :=
  by
    have u := (pairedPullbacks s₀ s₁ e).admissibleLift (ds := casesPair _ d₁ d₂)
      (by rintro (_|_); exact k; exact h)
    rw [Fintype.sum_bool] at u; exact u

lemma ChartPullback.through_pair (s₀ : ChartPullback a β i) (s₁ : ChartPullback a γ j)
    (e : Disjoint (range i.f) (range j.f))
    {f} (h : AdmissibleLiftPath J β d₁ d₁' f) (k : AdmissibleLift J γ d₂) :
    ∃ m : Context T.labels True (profile β) (profile a), m.placements () = i ∧
      markedWire (m.fill (pureTerm T β)) =
        markedWire (pureTerm T a) + d₂.phrase.push j ∧
      AdmissibleLiftPath J a (d₁.push i + d₂.push j) (d₁'.push i + d₂.push j)
        ((T.action true).applyContext m f) := by
  have u := admissibleLift_through true (pairedPullbacks s₀ s₁ e)
    (ds:=casesPair _ 0 d₂) (by rintro (_|_); exact k; exact admissibleLift_zero J β) h
  simp only [singlePullback, Fintype.sum_bool, update_self,
    update_of_ne (show false ≠ true from by decide),LiftData.push_zero,zero_add] at u
  exact u

end Sweep

end

end OAI.Geometry.ExoticSphere
