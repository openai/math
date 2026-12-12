import OAI.Geometry.Skein.WeightedTangle.RestrictedTransport
import OAI.Geometry.Skein.WeightedTangle.Reweighting
import OAI.Geometry.Skein.WeightedTangle.TwistSystem

/-!
Reversal and reweighting of labeled terms respect placements and plots.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

variable {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
  {L' : I → Manifold.Collars.CollaredPiece 2}
variable {X Y : Labels} {g : Prop}

structure OppositeLabels (X Y : Labels) where
  send {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} : X s → Y s.minus

namespace OppositeLabels
variable (k : OppositeLabels X Y)

abbrev label (z : LabelAtSite X) : LabelAtSite Y := labelAtSite (k.send z.name)

abbrev chain (d : LabelFamily X) : LabelFamily Y := ⟨_, k.label ∘ d.labelAtSite, d.fin⟩

def mark (z : Mark X M) : Mark Y M.neg := ⟨k.label z.labelAtSite, z.placement.neg⟩

lemma at_plot
    {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)} {x : ∀ p,
        Term X g (t p) (s p)}
    (h : TermPlot x)
    (u : P → ∀ i, WeightedTangle.Site (L' i)) (e : ∀ p i, (t p i).minus.bundledSite =
        (u p i).bundledSite) :
    ∃ y : ∀ p, Term Y g (u p) (s p).minus, TermPlot y ∧ ∀ p,
      (y p).profile = (x p).profile ∧ (y p).marks = k.mark '' (x p).marks ∧
      ∀ i, asInputPlacement ((y p).placements i) = asInputPlacement (N := M.neg) (M := (L i).neg)
        ((x p).placements i).neg := by
  let := (x P.point).finite
  obtain ⟨d, A, a, b⟩ := h
  have q (p : P) (i) : (d.site (t p) i).minus.bundledSite =
      ((k.chain d).site (u p) i).bundledSite := by
    cases i with
    | inl i => exact e p i
    | inr => rfl
  let C p := (A p).minus.shift _ (q p)
  have w (p) : (C p).profile = (x p).profile := (AdmissibleOp.shift_w ..).trans (b p).profile
  have m (p) (h : g) : DisjointWeights (C p).profile := by rw [w]; exact (x p).guarded h
  refine ⟨_, .write (a.minus.shift _ q) m, fun p => ⟨w p, ?_, fun i =>
    (AdmissibleOp.shift_inputPlacement ..).trans (congrArg (fun e => asInputPlacement (N := M.neg) (M := (L i).neg) (Manifold.Collars.OrientedEmbedding.neg e)) ((b p).placements i))⟩⟩
  change range (Presentation.mark (C p)) = _
  rw [← (b p).marks, ← range_comp]
  exact congrArg range <| funext fun i => congrArg (Mark.mk _)
    (InputPlacement.same ((A p).minus.shift_inputPlacement (q p) (.inr i)))

def term (x : Term X g t s) : Term Y g (fun i => (t i).minus) s.minus where
  profile := x.profile
  marks := k.mark '' x.marks
  placements i := (x.placements i).neg
  finite := x.finite
  guarded := x.guarded
  writes := by
    obtain ⟨y, _, h⟩ := k.at_plot (P := Topology.Prism.unit) (.const x) _ (fun _ _ => rfl)
    obtain ⟨w, m, r⟩ := h Topology.Prism.unit.point
    rw [← w, ← m]
    obtain ⟨_, _, a, b, c⟩ := (y Topology.Prism.unit.point).writes
    exact ⟨_, _, a, b, fun i => (c i).trans (InputPlacement.same (r i))⟩

def closedTerm (x : ClosedTerm X g s) : ClosedTerm Y g s.minus where
  profile := x.profile
  marks := k.mark '' x.marks
  placements i := i.elim
  finite := x.finite
  guarded := x.guarded
  writes := by
    obtain ⟨y, _, h⟩ :=
      k.at_plot (P := Topology.Prism.unit) (.const x) (fun _ => noSites) (fun _ i => i.elim)
    obtain ⟨w, m, _⟩ := h Topology.Prism.unit.point
    rw [← w, ← m]
    obtain ⟨_, _, a, b, _⟩ := (y _).writes
    exact ⟨_, _, a, b, fun i => i.elim⟩

lemma plot_closedTerm {s : P → WeightedTangle.Site M} {x : ∀ p, ClosedTerm X g (s p)}
    (h : TermPlot x) : TermPlot (fun p => k.closedTerm (x p)) := by
  obtain ⟨y, a, b⟩ := k.at_plot h (fun _ => noSites) (fun _ i => i.elim)
  have : y = fun p => k.closedTerm (x p) := funext fun p =>
    ClosedTerm.ext (b p).1 (b p).2.1
  rwa [← this]

def termMap (g : Prop) : TermMap X Y g where
  chamber := Manifold.Collars.CollaredPiece.neg
  site := Site.minus
  closedTerm := k.closedTerm
  disjointWeights _ h := h
  plot := k.plot_closedTerm
  context := k.term

lemma atom (x : X s) :
    k.closedTerm (ClosedTerm.atom (g := g) X x) = ClosedTerm.atom Y (k.send x) :=
  ClosedTerm.ext rfl image_singleton

lemma ofAdmissibleOp [Finite I] (A : AdmissibleOp t s) (h : g → DisjointWeights A.profile) :
    k.term (Term.ofAdmissibleOp X A h) = Term.ofAdmissibleOp Y A.minus h :=
  Term.ext rfl (image_empty _) (fun _ => rfl)

lemma ofColoredTangle (x : ColoredTangle s) (h : g → DisjointWeights x.profile) :
    k.closedTerm (ClosedTerm.ofColoredTangle X x h) = ClosedTerm.ofColoredTangle Y x.minus h :=
  ClosedTerm.ext rfl (image_empty _)

lemma of (x : RegularTangle s) :
    k.closedTerm (ClosedTerm.of (g := g) X x) = ClosedTerm.of Y x.minus :=
  k.ofColoredTangle ..

lemma weightZero {s : WeightedTangle.Boundary M} (x : DecoratedTangle s) :
    HEq (k.closedTerm (ClosedTerm.weightZero X (g := g) x)) (ClosedTerm.weightZero
        (g := g) Y x.opposite) := by
  have z {s t : WeightedTangle.Site M.neg} {x : RegularTangle s} {y : RegularTangle t} (e : s = t)
      (w : HEq x y) :
      HEq (ClosedTerm.of (g := g) Y x) (ClosedTerm.of (g := g) Y y) := by
    cases e; cases w; rfl
  exact (heq_of_eq (k.of _)).trans (z (Site.minus_weightZero ..) (RegularTangle.minus_weightZero _))

lemma plug (x : Term X g t s) (y : ∀ i, ClosedTerm X g (t i)) :
    k.closedTerm (x.plug y) = (k.term x).plug (fun i => k.closedTerm (y i)) := by
  refine ClosedTerm.ext ?_ ?_
  · rw [Term.plug_profile]
    exact Term.paste_unique (k.term x) _ _ (fun c _ h => x.pasted_out _ c h)
      (fun i c => x.pasted_read _ i c)
  rw [Term.plug_marks]
  change k.mark '' (x.plug y).marks =
    k.mark '' x.marks ∪ ⋃ i, (fun z => z.post (k.term x |>.placements i)) '' (k.mark '' (y i).marks)
  simp only [Term.plug_marks, image_union, image_iUnion, image_image]
  rfl

lemma fill {t : WeightedTangle.Site N} (A : Context X g t s) (x : ClosedTerm X g t) :
    k.closedTerm (A.fill x) = Context.fill (k.term A) (k.closedTerm x) :=
  k.plug ..

end OppositeLabels

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace Reweighting

variable {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
variable (r : Reweighting) (h : Injective r)

def profileMap (g : Prop) : ProfileMap g where
  site := r.site
  profile := r.pushforward
  zero := r.pushforward_zero
  disjointWeights := r.disjointWeights
  works a _ :=
    ⟨_, r.admissibleOp_plot a (fun _ => .inr h), fun _ => ⟨rfl, rfl⟩⟩

structure LabelAction (X Y : Labels) where
  mapLabel {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} : X s → Y (r.site s)
  injective : Injective r

namespace LabelAction
variable {r} {X Y : Labels} {g : Prop} (k : LabelAction r X Y)

abbrev functorialAction (g : Prop) : (r.profileMap k.injective g).LabelLift X Y :=
  ⟨fun _ => k.mapLabel⟩

abbrev termMap (g : Prop) := (k.functorialAction g).termMap

abbrev term (x : Term X g t s) : Term Y g (fun i => r.site (t i)) (r.site s) :=
  (k.functorialAction g).term x

abbrev closedTerm (x : ClosedTerm X g s) : ClosedTerm Y g (r.site s) :=
  (k.functorialAction g).closedTerm x

lemma of (x : RegularTangle s) :
    k.closedTerm (ClosedTerm.of (g := g) X x) = ClosedTerm.of Y (r.regularTangle x) :=
  ClosedTerm.ext rfl (image_empty _)

lemma pure [Finite I] (A : RegularOp t s) :
    k.term (Term.pure (g := g) X A) = Term.pure Y (r.regularOp A) :=
  Term.ext rfl (image_empty _) (fun _ => rfl)

lemma plug (x : Term X g t s) (y : ∀ i, ClosedTerm X g (t i)) :
    k.closedTerm (x.plug y) = (k.term x).plug (fun i => k.closedTerm (y i)) := by
  refine ClosedTerm.ext ?_ ((k.functorialAction g).plug_marks x y)
  rw [Term.plug_profile]
  apply Term.paste_unique
  · intro b p m
    exact pushforward_point (fun d => x.pasted_out _ d m) (.inr k.injective) (.inr k.injective) b
  · exact fun i => Reweighting.back_eq (.inr k.injective) (.inr k.injective) (x.pasted_read _ i)

lemma weightZero {s : WeightedTangle.Boundary M} (x : DecoratedTangle s) :
    HEq (k.closedTerm (ClosedTerm.weightZero (g := g) X x)) (ClosedTerm.weightZero
        (g := g) Y x) := by
  have z {s t : WeightedTangle.Site M} {x : RegularTangle s} {y : RegularTangle t} (e : s = t)
      (w : x.profile = y.profile) :
      HEq (ClosedTerm.of (g := g) Y x) (ClosedTerm.of (g := g) Y y) := by
    cases e; cases RegularTangle.by_w w; rfl
  exact (heq_of_eq (k.of _)).trans
    (z (r.site_weightZero ..) (r.pushforward_weightZero (RegularTangle.weightZero_weightZero x)))

end LabelAction

end Reweighting

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

variable {X Y Z : Labels} {g d e f : Prop} {s : WeightedTangle.Site M}
  {t : ∀ i, WeightedTangle.Site (L i)} {a : WeightedTangle.Site N} {C : Interpretation X}
    {E : Interpretation Y}

namespace ForgetfulLabels
variable (k : ForgetfulLabels X Y)

def placementMap : PlacementMap k.termMap where
  placement f := f
  refl _ := rfl
  comp _ _ := rfl
  term := k.term
  plot := k.plot_term
  slot _ _ := rfl
  plug := k.plug
  context _ := rfl

lemma holdsHasFiniteFibers (d e : Prop) : k.placementMap.HoldsHasFiniteFibers d e :=
  have g :
      ∀ {M : Manifold.Collars.CollaredPiece 2} (w : Profile M), FiniteNonzeroFibers
        (forgetWeight w) :=
    fun w c n => by rw [forgetWeight_weightZero _ c n,support_zero]; exact finite_empty
  ⟨fun _ _ => g _, fun _ _ => g _⟩

end ForgetfulLabels

namespace OppositeLabels
variable (k : OppositeLabels X Y)

lemma plot_term {g : Prop} {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X g (t p) (s p)} (h : TermPlot x) :
    TermPlot (fun p => k.term (x p)) := by
  obtain ⟨y, a, b⟩ := k.at_plot h _ (fun _ _ => rfl)
  have : y = fun p => k.term (x p) := funext fun p =>
    Term.ext (b p).1 (b p).2.1 (fun i => InputPlacement.same ((b p).2.2 i))
  rwa [← this]

end OppositeLabels

namespace Reweighting.LabelAction
variable {r : Reweighting} (k : Reweighting.LabelAction r X Y)

def placementMap : PlacementMap (k.termMap True) where
  placement f := f
  refl _ := rfl
  comp _ _ := rfl
  term := k.term
  plot := (k.functorialAction True).plot_term
  slot _ _ := rfl
  plug := k.plug
  context _ := rfl

lemma holdsHasFiniteFibers (d : Prop) : k.placementMap.HoldsHasFiniteFibers d d := by
  have g {M : Manifold.Collars.CollaredPiece 2} {w : Profile M} (h : FiniteNonzeroFibers w) :
      FiniteNonzeroFibers (r.pushforward w) := by
    intro c n
    by_cases j : ∃ a, r a = c
    · obtain ⟨a, rfl⟩ := j
      rw [pushforward_inj k.injective]
      exact h _ (mt (r.zero _).mpr n)
    · exact finite_empty.subset fun _ hx =>
        let ⟨a, e, _⟩ := pushforward_obtain hx
        (j ⟨a, e⟩).elim
  exact ⟨fun h x => g (h x), fun h x => g (h x)⟩

end Reweighting.LabelAction

end

end OAI.Geometry.Skein.WeightedTangle
