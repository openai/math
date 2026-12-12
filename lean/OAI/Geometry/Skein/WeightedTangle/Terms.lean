import OAI.Geometry.Skein.WeightedTangle.SingleWeight

/-!
Terms combine a weighted operation, marked labels and variable inputs. Their plots include those of
ordinary regular tangles.
-/

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false
open Manifold.Gluing Set Function Filter _root_.Topology PhasedTangle FramedFamily
open TangleCategory (Frame support pullFrame)
set_option genInjectivity false

variable {M N : Manifold.Collars.CollaredPiece 2} {P Q : Topology.Prism} {I : Type}
  {L : I → Manifold.Collars.CollaredPiece 2}

structure BundledSite where
  chamber : Manifold.Collars.CollaredPiece 2
  site : WeightedTangle.Site chamber

abbrev Site.bundledSite (s : WeightedTangle.Site M) : BundledSite := ⟨_, s⟩

abbrev Placement (M N : Manifold.Collars.CollaredPiece 2) :=
  Manifold.Collars.OrientedEmbedding M.inside N.inside

structure InputPlacement (N : Manifold.Collars.CollaredPiece 2) where
  chamber : Manifold.Collars.CollaredPiece 2
  placement : WeightedTangle.Placement chamber N

abbrev asInputPlacement (e : WeightedTangle.Placement M N) : InputPlacement N := ⟨_, e⟩

lemma InputPlacement.same {e f : WeightedTangle.Placement M N} (h : asInputPlacement e =
      asInputPlacement f) :
    e = f := by
  cases h; rfl

variable {s : WeightedTangle.Site M} {t : ∀ i, WeightedTangle.Site (L i)}
  {L' : I → Manifold.Collars.CollaredPiece 2}
variable {t' : ∀ i, WeightedTangle.Site (L' i)}

lemma BundledSite.same {s s' : WeightedTangle.Site M} (e : s.bundledSite = s'.bundledSite) :
    s = s' := by
  cases e; rfl

lemma AdmissibleOp.shift_exists (A : AdmissibleOp t s) (h : ∀ i, (t i).bundledSite =
      (t' i).bundledSite) :
    ∃ B : AdmissibleOp t' s, A.profile = B.profile ∧ ∀ i, asInputPlacement (A.placements i) =
      asInputPlacement (B.placements i) := by
  cases (show L = L' from funext fun i => congrArg BundledSite.chamber (h i))
  cases (funext fun i => BundledSite.same (h i))
  exact ⟨A, rfl, fun _ => rfl⟩

def AdmissibleOp.shift (A : AdmissibleOp t s) (t' : ∀ i, WeightedTangle.Site (L' i))
    (h : ∀ i, (t i).bundledSite = (t' i).bundledSite) :
    AdmissibleOp t' s := (A.shift_exists h).choose

lemma AdmissibleOp.shift_w (A : AdmissibleOp t s) (h : ∀ i, (t i).bundledSite =
      (t' i).bundledSite) :
    (A.shift t' h).profile = A.profile := (A.shift_exists h).choose_spec.1.symm

lemma AdmissibleOp.shift_inputPlacement (A : AdmissibleOp t s) (h : ∀ i, (t i).bundledSite =
      (t' i).bundledSite) (i) :
    asInputPlacement ((A.shift t' h).placements i) = asInputPlacement (A.placements i) :=
      ((A.shift_exists h).choose_spec.2 _).symm

lemma AdmissibleOp.shift_refl (A : AdmissibleOp t s) : A.shift t (fun _ => rfl) = A :=
  AdmissibleOp.ext
  (ColoredOp.ext (fun i => congrArg Manifold.Collars.OrientedEmbedding.f
        (InputPlacement.same (A.shift_inputPlacement _ i))) (A.shift_w _))

lemma AdmissibleOpPlot.shift
    {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {A : ∀ p, AdmissibleOp (t p) (s p)} (a : AdmissibleOpPlot A)
    (t' : P → ∀ i, WeightedTangle.Site (L' i))
    (h : ∀ p i, (t p i).bundledSite = (t' p i).bundledSite) :
    AdmissibleOpPlot (fun p => (A p).shift (t' p) (h p)) := by
  cases (show L = L' from funext fun i => congrArg BundledSite.chamber (h P.point i))
  cases funext fun p => funext fun i => BundledSite.same (h p i)
  simp only [AdmissibleOp.shift_refl]
  exact a

def InputPlacement.post (x : InputPlacement M) (e : WeightedTangle.Placement M N) :
    InputPlacement N :=
  ⟨x.chamber, x.placement.comp e⟩

section join
variable {J : I → Type} {K : Type} {R : K → Manifold.Collars.CollaredPiece 2}
variable {r : ∀ i, J i → K} {S : ∀ i, J i → Manifold.Collars.CollaredPiece 2}
variable {v : ∀ i j, WeightedTangle.Site (S i j)}
variable [Finite I] [∀ i, Finite (J i)]
variable (A : AdmissibleOp t s) (u : ∀ k, WeightedTangle.Site (R k)) (hr : InputPartition r)
  (B : ∀ i, AdmissibleOp (v i) (t i)) (h : ∀ i j, (v i j).bundledSite = (u (r i j)).bundledSite)

def AdmissibleOp.join : AdmissibleOp u s := A.graft u hr fun i => (B i).shift _ (h i)

lemma AdmissibleOp.join_w :
    (A.join u hr B h).profile = A.paste fun i => (B i).profile := by
  change A.paste (fun i => ((B i).shift _ (h i)).profile) = _
  simp only [shift_w]

lemma AdmissibleOp.join_inputPlacement (i j) :
    asInputPlacement ((A.join u hr B h).placements (r i j)) =
      asInputPlacement (((B i).placements j).comp (A.placements i)) := by
  have hn := A.toColoredOp.nested u hr (fun i => ((B i).shift _ (h i)).toColoredOp) i j
  exact (congrArg asInputPlacement (Manifold.Collars.OrientedEmbedding.ext_fun (funext hn))).trans
    (congrArg (·.post (A.placements i)) ((B i).shift_inputPlacement (h i) j))

lemma AdmissibleOpPlot.join {s : P → WeightedTangle.Site M} {t : P → ∀ i, WeightedTangle.Site (L i)}
    {A : ∀ p, AdmissibleOp (t p) (s p)}
    {v : P → ∀ i j, WeightedTangle.Site (S i j)} {B : ∀ p i, AdmissibleOp (v p i) (t p i)}
    (a : AdmissibleOpPlot A) (b : ∀ i, AdmissibleOpPlot (fun p => B p i)) (u : P → ∀ k,
        WeightedTangle.Site (R k))
    (hr : InputPartition r) (h : ∀ p i j, (v p i j).bundledSite = (u p (r i j)).bundledSite) :
    AdmissibleOpPlot (fun p => (A p).join (u p) hr (B p) (h p)) := by
  unfold AdmissibleOp.join
  apply AdmissibleOpPlot.graft
  · exact a
  exact fun i => (b i).shift _ _

end join

/-! Reindex along bijection. -/

variable [Finite I]
variable {K : Type} {R : K → Manifold.Collars.CollaredPiece 2} {r : I → K}
variable (A : AdmissibleOp t s) (u : ∀ k, WeightedTangle.Site (R k)) (hr : Bijective r)
  (h : ∀ i, (t i).bundledSite = (u (r i)).bundledSite)

omit [Finite I] in
lemma forkSplit (hr : Bijective r) : InputPartition (fun i (_ : Unit) => r i) := by
  constructor
  · rintro ⟨i, _⟩ ⟨j, _⟩ e; cases hr.1 (a₁ := i) (a₂ := j) e; rfl
  · intro k; obtain ⟨i, rfl⟩ := hr.2 k; exact ⟨⟨i, ()⟩, rfl⟩

def AdmissibleOp.shuffle : AdmissibleOp u s :=
  A.join u (forkSplit hr) (fun i => AdmissibleOp.var (fun _ => t i) ()) (fun i _ => h i)

omit [Finite I] in
lemma ColoredOp.paste_empty (D : ColoredOp t s) :
    D.paste (fun _ => 0) = D.profile := by
  funext c y
  rcases D.orOuter y with r|⟨i,x,rfl⟩
  · exact D.pasted_out _ c r
  rw [D.erased c (D.occupy i x)]
  exact not_not.mp ((D.pasted_supp _ i c x).not.mpr (fun h => h rfl))

lemma AdmissibleOp.shuffle_w : (A.shuffle u hr h).profile = A.profile :=
  (AdmissibleOp.join_w ..).trans A.toColoredOp.paste_empty

lemma AdmissibleOp.shuffle_inputPlacement (i) :
    asInputPlacement ((A.shuffle u hr h).placements (r i)) = asInputPlacement (A.placements i) :=
  (A.join_inputPlacement u (forkSplit hr) (fun i => AdmissibleOp.var (fun _ => t i) ())
      (fun i _ => h i)
    i ()).trans <| congrArg asInputPlacement <| Manifold.Collars.OrientedEmbedding.ext_fun <| funext fun x =>
    congrArg (A.placements i).f (var_eq (t := fun _ => t i) () x)

lemma AdmissibleOpPlot.shuffle {s : P → WeightedTangle.Site M}
    {t : P → ∀ i, WeightedTangle.Site (L i)} {A : ∀ p, AdmissibleOp (t p) (s p)}
    (a : AdmissibleOpPlot A) (u : P → ∀ k, WeightedTangle.Site (R k))
    (hr : Bijective r) (h : ∀ p i, (t p i).bundledSite = (u p (r i)).bundledSite) :
    AdmissibleOpPlot (fun p => (A p).shuffle (u p) hr (h p)) := by
  unfold AdmissibleOp.shuffle
  apply AdmissibleOpPlot.join a
  exact fun i => AdmissibleOpPlot.var () (a.dom i)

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

/-! Externally labelled terms with extra variable slots in geometry. -/

abbrev Labels := {M : Manifold.Collars.CollaredPiece 2} → WeightedTangle.Site M → Type

structure LabelAtSite (X : Labels) extends BundledSite where
  name : X site

variable {X : Labels}

abbrev labelAtSite {s : WeightedTangle.Site M} (x : X s) : LabelAtSite X := ⟨s.bundledSite, x⟩

structure Mark (X : Labels) (M : Manifold.Collars.CollaredPiece 2) where
  labelAtSite : LabelAtSite X
  placement : WeightedTangle.Placement labelAtSite.chamber M

def Mark.post (z : Mark X M) (e : WeightedTangle.Placement M N) : Mark X N :=
  ⟨z.labelAtSite, z.placement.comp e⟩

lemma Mark.same {x : LabelAtSite X} {e f : WeightedTangle.Placement x.chamber M}
    (h : Mark.mk x e = Mark.mk x f) :
    e = f := by cases h; rfl

structure LabelFamily (X : Labels) where
  slot : Type
  labelAtSite : slot → LabelAtSite X
  fin : Finite slot

attribute [instance] LabelFamily.fin

abbrev LabelFamily.chambers (d : LabelFamily X) (L : I → Manifold.Collars.CollaredPiece 2) :
    I ⊕ d.slot → Manifold.Collars.CollaredPiece 2 :=
  Sum.elim L (fun j => (d.labelAtSite j).chamber)

def LabelFamily.site (d : LabelFamily X) (t : ∀ i, WeightedTangle.Site (L i)) :
    ∀ k, WeightedTangle.Site (d.chambers L k)
  | .inl i => t i
  | .inr j => (d.labelAtSite j).site

abbrev Presentation (d : LabelFamily X) (t : ∀ i, WeightedTangle.Site (L i))
    (s : WeightedTangle.Site M) :=
  AdmissibleOp (d.site t) s

variable {t : ∀ i, WeightedTangle.Site (L i)} {s : WeightedTangle.Site M} {g g' : Prop}
  {d : LabelFamily X}

def Presentation.mark (A : Presentation d t s) (j : d.slot) : Mark X M :=
  ⟨d.labelAtSite j, A.placements (.inr j)⟩

structure Term (X : Labels) (g : Prop) (t : ∀ i, WeightedTangle.Site (L i))
    (s : WeightedTangle.Site M) where
  profile : Profile M
  marks : Set (Mark X M)
  placements : Slots L M
  guarded : g → DisjointWeights profile
  finite : Finite I
  writes : ∃ (d : LabelFamily X) (A : Presentation d t s),
    A.profile = profile ∧ range (Presentation.mark A) = marks ∧ ∀ i, A.placements (.inl i) = placements i

lemma Term.ext {x y : Term X g t s} (w : x.profile = y.profile) (marks : x.marks = y.marks)
    (e : ∀ i, x.placements i = y.placements i) : x = y := by
  cases x; cases y; cases w; cases marks; cases funext e; rfl

lemma Term.disjointWeights (x : Term X True t s) : DisjointWeights x.profile := x.guarded trivial

def Term.changeConstraint (x : Term X g t s) (h : g' → DisjointWeights x.profile) : Term X g' t s :=
  ⟨x.profile, x.marks, x.placements, h, x.finite, x.writes⟩

def Term.valid (x : Term X g t s) (h : DisjointWeights x.profile) : Term X True t s :=
  x.changeConstraint fun _ => h

def Term.allowCollisions (x : Term X g t s) : Term X False t s := x.changeConstraint False.elim

structure Represents (A : Presentation d t s) (x : Term X g t s) : Prop where
  profile : A.profile = x.profile
  marks : range (Presentation.mark A) = x.marks
  placements i : A.placements (.inl i) = x.placements i

lemma Term.rep (x : Term X g t s) :
    ∃ (d : LabelFamily X) (A : Presentation d t s), Represents A x :=
  let ⟨d, A, w, m, e⟩ := x.writes
  ⟨d, A, w, m, e⟩

lemma Represents.wrap {A : Presentation d t s} {x : Term X g t s} (hx : Represents A x)
    (h : g' → DisjointWeights x.profile) : Represents A (x.changeConstraint h) :=
  ⟨hx.profile, hx.marks, hx.placements⟩

def Term.write [Finite I] (A : Presentation d t s) (h : g → DisjointWeights A.profile) :
    Term X g t s :=
  ⟨A.profile, range (Presentation.mark A), fun i => A.placements (.inl i), h, inferInstance, d, A,
      rfl, rfl, fun _ => rfl⟩

lemma Represents.write [Finite I] (A : Presentation d t s) (h : g → DisjointWeights A.profile) :
    Represents A (Term.write A h) :=
  ⟨rfl, rfl, fun _ => rfl⟩

abbrev noSites : (i : Empty) → WeightedTangle.Site (Empty.elim i) :=
  fun i => i.elim

abbrev ClosedTerm (X : Labels) (g : Prop) (s : WeightedTangle.Site M) :=
  Term X g noSites s

abbrev Context (X : Labels) (g : Prop) (t : WeightedTangle.Site N) (s : WeightedTangle.Site M) :=
  Term X g (fun _ : Unit => t) s

lemma ClosedTerm.ext {x y : ClosedTerm X g s} (w : x.profile = y.profile) (m : x.marks = y.marks) :
    x = y := Term.ext w m fun i => i.elim

section pp
variable {t : P → ∀ i, WeightedTangle.Site (L i)} {s : P → WeightedTangle.Site M}
variable {x : ∀ p, Term X g (t p) (s p)}

def TermPlot (x : ∀ p, Term X g (t p) (s p)) : Prop :=
  ∃ (d : LabelFamily X) (A : ∀ p, Presentation d (t p) (s p)), AdmissibleOpPlot A ∧ ∀ p,
    Represents (A p) (x p)

lemma TermPlot.write [Finite I] {A : ∀ p, Presentation d (t p) (s p)} (a : AdmissibleOpPlot A)
    (h : ∀ p, g → DisjointWeights (A p).profile) :
    TermPlot (fun p => Term.write (A p) (h p)) :=
  ⟨d, A, a, fun _ => Represents.write ..⟩

lemma TermPlot.wrap (a : TermPlot x) (h : ∀ p, g' → DisjointWeights (x p).profile) :
    TermPlot (fun p => (x p).changeConstraint (h p)) :=
  let ⟨d, A, f, e⟩ := a
  ⟨d, A, f, fun p => (e p).wrap _⟩

lemma TermPlot.allowCollisions (a : TermPlot x) : TermPlot (fun p => (x p).allowCollisions) :=
  a.wrap _

lemma TermPlot.valid (a : TermPlot x) (h : ∀ p, DisjointWeights (x p).profile) :
    TermPlot (fun p => (x p).valid (h p)) :=
  a.wrap _

lemma TermPlot.dom (a : TermPlot x) (i) : SitePlot (fun p => t p i) :=
  let ⟨_, _, f, _⟩ := a
  f.dom (.inl i)

lemma TermPlot.cod (a : TermPlot x) : SitePlot s :=
  let ⟨_, _, f, _⟩ := a
  f.cod

open _root_.CategoryTheory in
lemma TermPlot.reindex (a : TermPlot x) (j : Q ⟶ P) :
    TermPlot (fun p => x (j p)) :=
  let ⟨d, _, f, e⟩ := a
  ⟨d, _, f.reindex j, fun _ => e _⟩

end pp

lemma TermPlot.const (x : Term X g t s) : TermPlot (fun _ : P => x) := by
  obtain ⟨d, A, e⟩ := x.rep
  let := x.finite
  exact ⟨d, _, .const A, fun _ => e⟩

abbrev emptyLabels (X : Labels) : LabelFamily X :=
  ⟨Empty, Empty.elim, inferInstance⟩

abbrev singleLabel (y : LabelAtSite X) : LabelFamily X :=
  ⟨Unit, fun _ => y, inferInstance⟩

section
variable [Finite I]

omit [Finite I] in
private lemma inl_empty : Bijective (Sum.inl : I → I ⊕ (emptyLabels X).slot) := by
  constructor
  · exact Sum.inl_injective
  · rintro (i|e)
    · exact ⟨_, rfl⟩
    · exact (e : Empty).elim

def Presentation.transparent (X : Labels) (A : AdmissibleOp t s) :
    Presentation (emptyLabels X) t s :=
  A.shuffle ((emptyLabels X).site t) inl_empty fun _ => rfl

def Term.ofAdmissibleOp (X : Labels) (A : AdmissibleOp t s) (h : g → DisjointWeights A.profile) :
    Term X g t s where
  profile := A.profile
  marks := ∅
  placements := A.placements
  guarded := h
  finite := inferInstance
  writes := ⟨_, Presentation.transparent X A, A.shuffle_w _ _ _, range_eq_empty _, fun _ => InputPlacement.same (A.shuffle_inputPlacement _ _ _ _)⟩

lemma Represents.ofAdmissibleOp (X : Labels) (A : AdmissibleOp t s)
    (h : g → DisjointWeights A.profile) :
    Represents (Presentation.transparent X A) (Term.ofAdmissibleOp X A h) :=
  ⟨A.shuffle_w _ _ _, range_eq_empty _, fun _ => InputPlacement.same
      (A.shuffle_inputPlacement _ _ _ _)⟩

lemma TermPlot.ofAdmissibleOp (X : Labels) {s : P → WeightedTangle.Site M}
    {t : P → ∀ i, WeightedTangle.Site (L i)}
    {A : ∀ p, AdmissibleOp (t p) (s p)}
    (a : AdmissibleOpPlot A) (h : ∀ p, g → DisjointWeights (A p).profile) :
    TermPlot (fun p => Term.ofAdmissibleOp X (A p) (h p)) :=
  ⟨_, fun p => Presentation.transparent X (A p), a.shuffle _ inl_empty _,
      fun _ => Represents.ofAdmissibleOp ..⟩

abbrev Term.pure (X : Labels) {g : Prop} (A : RegularOp t s) : Term X g t s :=
  Term.ofAdmissibleOp X A.toAdmissibleOp fun _ => A.disjointWeights

lemma TermPlot.pure (X : Labels) {s : P → WeightedTangle.Site M}
    {t : P → ∀ i, WeightedTangle.Site (L i)}
    {A : ∀ p, RegularOp (t p) (s p)}
    (a : RegularOpPlot A) :
    TermPlot (fun p => Term.pure X (g := g) (A p)) :=
  TermPlot.ofAdmissibleOp X a _

end

def Context.id (X : Labels) (s : WeightedTangle.Site M) : Context X g s s :=
  Term.pure X (.var _ ())

lemma TermPlot.id (X : Labels) {s : P → WeightedTangle.Site M} (a : SitePlot s) :
    TermPlot (fun p => Context.id X (g := g) (s p)) :=
  TermPlot.ofAdmissibleOp _ (.var () a) _

lemma Context.id_e (X : Labels) (s : WeightedTangle.Site M) :
    (Context.id X (g := g) s).placements () = Manifold.Collars.OrientedEmbedding.refl _ :=
  Manifold.Collars.OrientedEmbedding.ext_fun <| funext fun x => var_eq (t:=fun _ => s) () x

def ClosedTerm.ofColoredTangle (X : Labels) (z : ColoredTangle s)
    (h : g → DisjointWeights z.profile) :
    ClosedTerm X g s :=
  Term.ofAdmissibleOp X (AdmissibleOp.null _ z) h

lemma TermPlot.ofColoredTangle (X : Labels) {s : P → WeightedTangle.Site M} (a : SitePlot s)
    {z : ∀ p, ColoredTangle (s p)} (b : ColoredTanglePlot z) (h : ∀ p, g →
        DisjointWeights (z p).profile) :
    TermPlot (fun p => ClosedTerm.ofColoredTangle X (z p) (h p)) :=
  TermPlot.ofAdmissibleOp _ (.null _ a b) _

abbrev ClosedTerm.of (X : Labels) {g : Prop} (z : RegularTangle s) : ClosedTerm X g s :=
  .ofColoredTangle X z.toColoredTangle fun _ => z.disjointWeights

lemma TermPlot.of (X : Labels) {s : P → WeightedTangle.Site M} (a : SitePlot s)
    {z : ∀ p, RegularTangle (s p)} (b : RegularTanglePlot z) :
    TermPlot (fun p => ClosedTerm.of X (g := g) (z p)) :=
  TermPlot.ofColoredTangle X a b _

local instance : Subsingleton (Empty ⊕ Unit) :=
  ⟨by
    rintro (e|_) y
    · exact e.elim
    cases y with
    | inl e => exact e.elim
    | inr => rfl⟩

def Presentation.atom (x : X s) :
    Presentation (singleLabel (labelAtSite x)) noSites s :=
  AdmissibleOp.var ((singleLabel (labelAtSite x)).site noSites) (.inr ())

lemma Presentation.atom_mark (x : X s) :
    Presentation.mark (Presentation.atom x) () = ⟨labelAtSite x,
        Manifold.Collars.OrientedEmbedding.refl _⟩ :=
  congrArg (Mark.mk (labelAtSite x)) <| Manifold.Collars.OrientedEmbedding.ext_fun <|
    funext <| var_eq (t:=(singleLabel (labelAtSite x)).site noSites) (.inr ())

private lemma range_mark_atom (x : X s) :
    range (Presentation.mark (Presentation.atom x)) =
      {⟨labelAtSite x, Manifold.Collars.OrientedEmbedding.refl _⟩} := by
  rw [← Presentation.atom_mark x]
  ext m
  exact ⟨fun ⟨(), e⟩ => e.symm, fun e => ⟨(), e.symm⟩⟩

def ClosedTerm.atom (X : Labels) {g : Prop} (x : X s) : ClosedTerm X g s where
  profile := 0
  marks := {⟨labelAtSite x, Manifold.Collars.OrientedEmbedding.refl _⟩}
  placements := fun e => e.elim
  guarded _ := DisjointWeights.zero
  finite := inferInstance
  writes := ⟨_, Presentation.atom x, rfl, range_mark_atom x, fun e => e.elim⟩

end

end OAI.Geometry.Skein.WeightedTangle

namespace OAI.Geometry.Skein.WeightedTangle

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! Terms with no labels have canonical pure representatives. -/

open Manifold.Gluing Set Function PhasedTangle

variable {X : Labels} {g : Prop} {P : Topology.Prism}
  {M : Manifold.Collars.CollaredPiece 2} {I : Type} {L : I → Manifold.Collars.CollaredPiece 2}
  {s : Site M} {t : ∀ i, Site (L i)}
  {d : LabelFamily X}

def Term.Unmarked (x : Term X g t s) := x.marks = ∅

lemma Represents.unmarked {A : Presentation d t s} {x : Term X g t s}
    (h : Represents A x) : x.Unmarked ↔ IsEmpty d.slot := by
  rw [Term.Unmarked, ← h.marks]
  constructor
  · intro e
    exact ⟨fun j => (Set.ext_iff.mp e (Presentation.mark A j)).mp ⟨j, rfl⟩⟩
  · intro i
    exact range_eq_empty _

private lemma unmarked_plot {s : P → Site M} {t : P → ∀ i, Site (L i)}
    {x : ∀ p, Term X g (t p) (s p)}
    (h : TermPlot x) (k : ∀ p, (x p).Unmarked) :
    ∃ A : ∀ p, AdmissibleOp (t p) (s p), AdmissibleOpPlot A ∧
      ∀ p, (A p).profile = (x p).profile ∧ (A p).placements = (x p).placements := by
  have := (x P.point).finite
  obtain ⟨d, A, pp, w⟩ := h
  have : IsEmpty d.slot := (w P.point).unmarked.mp (k P.point)
  let r : I ⊕ d.slot → I := Sum.elim id isEmptyElim
  have hr : Bijective r := by
    constructor
    · rintro (i|a) (j|b)
      · exact fun e => congrArg Sum.inl e
      · exact isEmptyElim b
      · exact isEmptyElim a
      · exact isEmptyElim a
    · exact fun i => ⟨.inl i, rfl⟩
  have eq (p i) : (d.site (t p) i).bundledSite = (t p (r i)).bundledSite := by
    cases i with
    | inl _ => rfl
    | inr a => exact isEmptyElim a
  exact ⟨_, pp.shuffle t hr eq, fun p =>
    ⟨((A p).shuffle_w ..).trans (w p).profile, funext fun i =>
      (InputPlacement.same ((A p).shuffle_inputPlacement _ _ _ (.inl i))).trans ((w p).placements i)⟩⟩

namespace Term
variable (x : Term X g t s) (h : x.Unmarked)

private lemma unmarked_one (x : Term X g t s) (h : x.Unmarked) :
    ∃ A : AdmissibleOp t s, A.profile = x.profile ∧ A.placements = x.placements := by
  obtain ⟨A, _, e⟩ := unmarked_plot (TermPlot.const (P := Topology.Prism.unit) x) (fun _ => h)
  exact ⟨_, e Topology.Prism.unit.point⟩

def asAdmissibleOp := (unmarked_one x h).choose

lemma asAdmissibleOp_profile : (x.asAdmissibleOp h).profile = x.profile :=
  (unmarked_one x h).choose_spec.1

lemma asAdmissibleOp_placements : (x.asAdmissibleOp h).placements = x.placements :=
  (unmarked_one x h).choose_spec.2

lemma asAdmissibleOp_guard : g → DisjointWeights (x.asAdmissibleOp h).profile := by
  rw [asAdmissibleOp_profile]; exact x.guarded

lemma of_asAdmissibleOp [Finite I] :
    Term.ofAdmissibleOp X (x.asAdmissibleOp h) (x.asAdmissibleOp_guard h) = x :=
  Term.ext (x.asAdmissibleOp_profile h) h.symm (fun i => congrFun (x.asAdmissibleOp_placements h) i)

end Term

namespace Term
variable (x : Term X True t s) (h : x.Unmarked)

def asRegularOp : RegularOp t s := ⟨x.asAdmissibleOp h, x.asAdmissibleOp_guard h trivial⟩

lemma asRegularOp_placements : (x.asRegularOp h).placements = x.placements :=
  x.asAdmissibleOp_placements h

lemma pure_asRegularOp [Finite I] : Term.pure X (x.asRegularOp h) = x :=
  x.of_asAdmissibleOp h

end Term

section
variable {s : P → Site M} {t : P → ∀ i, Site (L i)}

lemma TermPlot.asAdmissibleOp {x : ∀ p, Term X g (t p) (s p)}
    (h : TermPlot x) (k : ∀ p, (x p).Unmarked) :
    AdmissibleOpPlot (fun p => (x p).asAdmissibleOp (k p)) := by
  have := (x P.point).finite
  obtain ⟨A, pp, e⟩ := unmarked_plot h k
  suffices (fun p => (x p).asAdmissibleOp (k p)) = A from this.symm ▸ pp
  funext p
  apply AdmissibleOp.ext
  refine ColoredOp.ext (fun i => ?_) (((x p).asAdmissibleOp_profile _).trans (e p).1.symm)
  rw [Term.asAdmissibleOp_placements, (e p).2]

end

namespace ClosedTerm
variable (x : ClosedTerm X g s) (h : x.Unmarked)

def asColoredTangle : ColoredTangle s := (x.asAdmissibleOp h).regularOp (fun i => i.elim)

lemma asColoredTangle_w : (x.asColoredTangle h).profile = x.profile := by
  rw [← x.asAdmissibleOp_profile h]
  funext c y
  exact (x.asAdmissibleOp h).exterior _ c (by simp [Exterior])

lemma asColoredTangle_guard : g → DisjointWeights (x.asColoredTangle h).profile := by
  rw [asColoredTangle_w]; exact x.guarded

lemma of_asColoredTangle :
    ClosedTerm.ofColoredTangle X (x.asColoredTangle h) (x.asColoredTangle_guard h) = x :=
  ClosedTerm.ext (x.asColoredTangle_w h) h.symm

end ClosedTerm

namespace ClosedTerm
variable (x : ClosedTerm X True s) (h : x.Unmarked)

def asRegularTangle : RegularTangle s := ⟨x.asColoredTangle h, x.asColoredTangle_guard h trivial⟩

lemma of_asRegularTangle : ClosedTerm.of X (x.asRegularTangle h) = x := x.of_asColoredTangle h

end ClosedTerm

section
variable {s : P → Site M}

lemma TermPlot.asColoredTangle {x : ∀ p, ClosedTerm X g (s p)}
    (h : TermPlot x) (k : ∀ p, (x p).Unmarked) :
    ColoredTanglePlot (fun p => (x p).asColoredTangle (k p)) :=
  (h.asAdmissibleOp k).regularOp (fun i => i.elim)

end

lemma ofRegularTangle_injective :
    Injective (ClosedTerm.of X (g := g) : RegularTangle s → ClosedTerm X g s) :=
  fun _ _ e => RegularTangle.by_w (congrArg Term.profile e)

end

end OAI.Geometry.Skein.WeightedTangle
