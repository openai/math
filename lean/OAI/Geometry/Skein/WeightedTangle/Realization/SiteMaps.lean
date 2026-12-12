import OAI.Geometry.Skein.WeightedTangle.DecoratedOperations
import OAI.Geometry.Skein.WeightedTangle.RestrictedTransport

/-!
Transformations of sites respecting grafting and variables induce compatible maps on labels and
presentations.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

namespace Realization
open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction

structure SiteTransformation where
  chamber : Manifold.Collars.CollaredPiece 2 → Manifold.Collars.CollaredPiece 2
  site {M : Manifold.Collars.CollaredPiece 2} : WeightedTangle.Site M → WeightedTangle.Site (chamber M)
  site_plot {M : Manifold.Collars.CollaredPiece 2} {P : Topology.Prism} {s : P → WeightedTangle.Site M} :
    SitePlot s → SitePlot (fun p => site (s p))
  placement {M N : Manifold.Collars.CollaredPiece 2} : WeightedTangle.Placement M N → WeightedTangle.Placement (chamber M) (chamber N)
  refl (M : Manifold.Collars.CollaredPiece 2) : placement (Manifold.Collars.OrientedEmbedding.refl M.inside) = Manifold.Collars.OrientedEmbedding.refl _
  comp {M N R : Manifold.Collars.CollaredPiece 2} (f : WeightedTangle.Placement M N) (g : WeightedTangle.Placement N R) :
    placement (f.comp g) = (placement f).comp (placement g)
  regularOp {M : Manifold.Collars.CollaredPiece 2} {I : Type} [Finite I] {L : I → Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M}
    {t : ∀ i, WeightedTangle.Site (L i)} :
    RegularOp t s → RegularOp (fun i => site (t i)) (site s)
  var {I : Type} [Subsingleton I] {L : I → Manifold.Collars.CollaredPiece 2}
    (t : ∀ i, WeightedTangle.Site (L i)) (i : I) :
    regularOp (.var t i) = .var (fun j => site (t j)) i
  graft {M : Manifold.Collars.CollaredPiece 2} {I : Type} [Finite I] {L : I → Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M}
    {t : ∀ i, WeightedTangle.Site (L i)}
    {J : I → Type} {K : Type} [Finite K] [∀ i, Finite (J i)]
    {R : K → Manifold.Collars.CollaredPiece 2} {r : ∀ i, J i → K}
    (A : RegularOp t s) (u : ∀ k, WeightedTangle.Site (R k)) (hr : InputPartition r)
    (B : ∀ i, RegularOp (fun j => u (r i j)) (t i)) :
    regularOp (A.graft u hr B) =
      (regularOp A).graft (fun k => site (u k)) hr (fun i => regularOp (B i))
  plot {M : Manifold.Collars.CollaredPiece 2} {P : Topology.Prism} {I : Type} [Finite I] {L : I → Manifold.Collars.CollaredPiece 2}
    {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {A : ∀ p, RegularOp (t p) (s p)} :
    RegularOpPlot A → RegularOpPlot (fun p => regularOp (A p))
  finiteTransport {M : Manifold.Collars.CollaredPiece 2} {I : Type} [Finite I] {L : I → Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M}
    {t : ∀ i, WeightedTangle.Site (L i)} (A : RegularOp t s) :
    WeightedTangle.FiniteNonzeroFibers A.profile → WeightedTangle.FiniteNonzeroFibers (regularOp A).profile

namespace SiteTransformation
variable (g h : SiteTransformation)

def id : SiteTransformation where
  chamber M := M
  site s := s
  site_plot z := z
  placement f := f
  refl _ := rfl
  comp _ _ := rfl
  regularOp A := A
  var _ _ := rfl
  graft _ _ _ _ := rfl
  plot z := z
  finiteTransport _ z := z

def compose : SiteTransformation where
  chamber M := h.chamber (g.chamber M)
  site s := h.site (g.site s)
  site_plot z := h.site_plot (g.site_plot z)
  placement f := h.placement (g.placement f)
  refl M := (congrArg h.placement (g.refl M)).trans (h.refl _)
  comp f k := (congrArg h.placement (g.comp f k)).trans (h.comp ..)
  regularOp A := h.regularOp (g.regularOp A)
  var t i := (congrArg h.regularOp (g.var t i)).trans (h.var ..)
  graft A u hr B := (congrArg h.regularOp (g.graft A u hr B)).trans (h.graft ..)
  plot z := h.plot (g.plot z)
  finiteTransport _ z := h.finiteTransport _ (g.finiteTransport _ z)

lemma ext (r : g.chamber = h.chamber)
    (s : ∀ {M : Manifold.Collars.CollaredPiece 2} (s : WeightedTangle.Site M),
        HEq (g.site s) (h.site s))
    (l : ∀ {M N : Manifold.Collars.CollaredPiece 2} (f : WeightedTangle.Placement M N),
        HEq (g.placement f) (h.placement f))
    (b : ∀ {M : Manifold.Collars.CollaredPiece 2} {I : Type} [Finite I] {L : I →
          Manifold.Collars.CollaredPiece 2}
      {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)} (A : RegularOp t s),
      HEq (g.regularOp A) (h.regularOp A)) :
    g = h := by
  rcases g with ⟨r1, s1, _, l1, _, _, b1, _⟩
  rcases h with ⟨r2, s2, _, l2, _, _, b2, _⟩
  cases r
  obtain rfl : @s1 = @s2 := by funext _ x; exact eq_of_heq (s x)
  obtain rfl : @l1 = @l2 := by funext _ _ f; exact eq_of_heq (l f)
  obtain rfl : @b1 = @b2 := by funext _ _ _ _ _ _ A; exact eq_of_heq (b A)
  rfl

def siteFamily (x : SiteFamily P) : SiteFamily P :=
  ⟨_, _, g.site_plot x.plot⟩

def movingOp [Finite I] {x : I → SiteFamily P} {s : SiteFamily P}
    (A : MovingOp x s) : MovingOp (fun i => g.siteFamily (x i)) (g.siteFamily s) where
  dom := A.dom
  admissibleOp p := g.regularOp (A.admissibleOp p)
  plot := g.plot A.plot
  finiteNonzeroFibers p := g.finiteTransport _ (A.finiteNonzeroFibers p)

private lemma movingOp_ext {x : I → SiteFamily P} {s : SiteFamily P} {A B : MovingOp x s}
    (d : A.dom = B.dom) (f : ∀ p, HEq (A.admissibleOp p) (B.admissibleOp p)) : A = B := by
  cases A; cases B; cases d
  cases funext (fun p => eq_of_heq (f p))
  rfl

def sub : IndexedSubstitution.Map SitePresheaf SitePresheaf (𝟭 _) where
  send _ := g.siteFamily
  map _ := {
    term := g.movingOp
    support _ := rfl
    variable_eq x i := movingOp_ext rfl fun _ =>
      heq_of_eq (g.var (I := ({i} : Set x.Pos)) _ _)
    substitution A _ _ _ := movingOp_ext rfl fun p =>
      heq_of_eq (g.graft (A.admissibleOp p) _ _ _)
  }
  nat _ := rfl

abbrev move : SiteContexts ⥤ SiteContexts := g.sub.totalMap

lemma move_then : (g.compose h).move = g.move ⋙ h.move := rfl

end SiteTransformation

structure LabelAction (g : SiteTransformation) (X Y : Labels) where
  label {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} : X s → Y (g.site s)
  closedTerm {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} :
    ClosedTerm X True s → ClosedTerm Y True (g.site s)
  term {M : Manifold.Collars.CollaredPiece 2} {I : Type} {L : I → Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M}
    {t : ∀ i, WeightedTangle.Site (L i)} :
    Term X True t s → Term Y True (fun i => g.site (t i)) (g.site s)
  atom {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x : X s) :
    closedTerm (ClosedTerm.atom X x) = ClosedTerm.atom Y (label x)
  pure {M : Manifold.Collars.CollaredPiece 2} {I : Type} [Finite I] {L : I → Manifold.Collars.CollaredPiece 2}
    {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)} (A : RegularOp t s) :
    term (Term.pure X A) = Term.pure Y (g.regularOp A)
  slot {M : Manifold.Collars.CollaredPiece 2} {I : Type} {L : I → Manifold.Collars.CollaredPiece 2}
    {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)} (x : Term X True t s) (i) :
    (term x).placements i = g.placement (x.placements i)
  plug {M : Manifold.Collars.CollaredPiece 2} {I : Type} {L : I → Manifold.Collars.CollaredPiece 2}
    {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
    (x : Term X True t s) (y : ∀ i, ClosedTerm X True (t i)) :
    closedTerm (x.plug y) = (term x).plug (fun i => closedTerm (y i))
  plot {M : Manifold.Collars.CollaredPiece 2} {P : Topology.Prism} {s : P → WeightedTangle.Site M}
    {x : ∀ p, ClosedTerm X True (s p)} :
    TermPlot x → TermPlot (fun p => closedTerm (x p))
  plot_term {M : Manifold.Collars.CollaredPiece 2} {I : Type} {L : I → Manifold.Collars.CollaredPiece 2} {P : Topology.Prism}
    {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {x : ∀ p, Term X True (t p) (s p)} :
    TermPlot x → TermPlot (fun p => term (x p))
  hasFiniteFibers {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} {x : ClosedTerm X True s} :
    x.HasFiniteFibers True → (closedTerm x).HasFiniteFibers True
  hasFiniteFibers_term {M : Manifold.Collars.CollaredPiece 2} {I : Type} {L : I → Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M}
    {t : ∀ i, WeightedTangle.Site (L i)} {x : Term X True t s} :
    x.HasFiniteFibers True → (term x).HasFiniteFibers True

variable {g h : SiteTransformation} {X Y Z : Labels} {s : WeightedTangle.Site M}

namespace LabelAction

variable (v : LabelAction g X Y)

def termMap : TermMap X Y True where
  chamber := g.chamber
  site := g.site
  closedTerm := v.closedTerm
  disjointWeights x _ := (v.closedTerm x).disjointWeights
  plot := v.plot
  context := v.term

def placementMap : PlacementMap v.termMap where
  placement := g.placement
  refl := g.refl
  comp := g.comp
  term := v.term
  plot := v.plot_term
  slot := v.slot
  plug := v.plug
  context _ := rfl

def id (X : Labels) : LabelAction SiteTransformation.id X X where
  label x := x
  closedTerm x := x
  term x := x
  atom _ := rfl
  pure _ := rfl
  slot _ _ := rfl
  plug _ _ := rfl
  plot a := a
  plot_term a := a
  hasFiniteFibers a := a
  hasFiniteFibers_term a := a

def compose (w : LabelAction h Y Z) : LabelAction (g.compose h) X Z where
  label x := w.label (v.label x)
  closedTerm x := w.closedTerm (v.closedTerm x)
  term x := w.term (v.term x)
  atom x := (congrArg w.closedTerm (v.atom x)).trans (w.atom _)
  pure A := (congrArg w.term (v.pure A)).trans (w.pure _)
  slot x i := (w.slot ..).trans (congrArg h.placement (v.slot x i))
  plug x y := (congrArg w.closedTerm (v.plug x y)).trans (w.plug ..)
  plot a := w.plot (v.plot a)
  plot_term a := w.plot_term (v.plot_term a)
  hasFiniteFibers a := w.hasFiniteFibers (v.hasFiniteFibers a)
  hasFiniteFibers_term a := w.hasFiniteFibers_term (v.hasFiniteFibers_term a)

end LabelAction

/-! Vanes are determined by the label action. -/

lemma plain_exists_presentation (x : ClosedTerm X True s) :
    ∃ (I : Type) (_ : Finite I) (L : I → Manifold.Collars.CollaredPiece 2) (t : ∀ i,
        WeightedTangle.Site (L i))
      (A : RegularOp t s) (z : ∀ i, X (t i)),
      x = (Term.pure X A).plug (fun i => ClosedTerm.atom X (z i)) := by
  obtain ⟨d, B, e⟩ := x.rep
  let t := d.site noSites
  let A : RegularOp t s := ⟨B, e.profile.symm ▸ x.disjointWeights⟩
  let z : ∀ i, X (t i)
    | .inl i => i.elim
    | .inr j => (d.labelAtSite j).name
  let T := Term.pure X (g := True) A
  refine ⟨_, inferInstance, _, t, A, z, ClosedTerm.ext ?_ ?_⟩
  · rw [Term.plug_profile, ← e.profile]
    change T.profile = T.paste (fun _ => 0)
    funext c y
    rcases T.orOuter y with a|⟨i,p,rfl⟩
    · exact (T.pasted_out _ _ a).symm
    rw [T.erase]
    exact (not_not.mp ((T.pasted_supp _ i c p).not.mpr (not_not.mpr rfl))).symm
  rw [Term.plug_marks, ← e.marks]
  rw [show (Term.pure X (g := True) A).marks = ∅ from rfl, empty_union]
  apply Set.ext; intro _
  rw [mem_iUnion]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨.inr j, _, mem_singleton _, rfl⟩
  · rintro ⟨i, b, u, rfl⟩
    rcases i with i|j
    · exact i.elim
    obtain rfl := u
    exact ⟨j, rfl⟩

lemma LabelAction.ext (v w : LabelAction g X Y)
    (e : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x : X s),
        v.label x = w.label x) :
    v = w := by
  have L : @v.label = @w.label := by funext _ _ x; exact e x
  have P : @v.closedTerm = @w.closedTerm := by
    funext M s x
    obtain ⟨_, _, _, _, _, _, rfl⟩ := plain_exists_presentation x
    rw [v.plug, w.plug, v.pure, w.pure]
    simp_rw [v.atom, w.atom, L]
  have T : @v.term = @w.term := by
    funext M I K s t x
    let y (i : I) := ClosedTerm.movingContext X (t i)
    apply Term.plug_ext (fun i => v.closedTerm (y i)) (fun i => w.closedTerm (y i))
      (fun i => (v.slot ..).trans (w.slot ..).symm)
    rw [← v.plug, ← w.plug, P]
  cases v; cases w
  cases L; cases P; cases T
  rfl

lemma LabelAction.hext (v : LabelAction g X Y) (w : LabelAction h X Y) (r : g = h)
    (e : ∀ {M : Manifold.Collars.CollaredPiece 2} {s : WeightedTangle.Site M} (x : X s),
        HEq (v.label x) (w.label x)) :
    HEq v w := by
  cases r
  exact heq_of_eq (v.ext w (fun x => eq_of_heq (e x)))

end Realization

end

end OAI.Geometry.Skein.WeightedTangle
