import OAI.Geometry.ExoticSphere.Sweep.Superposition

/-!
Construct insertion slots with empty exterior, including pairs of disjoint slots.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false

namespace Sweep

open Manifold.Gluing Set Function Filter _root_.Topology
open Skein.FramedFamily Skein.PhasedTangle Skein.WeightedTangle
open Skein.Cylinder (PlacementPiecewiseSmooth)
open Skein.TangleCategory (Frame pullFrame support)

variable {X : Labels} {g : Prop} {P Q : Topology.Prism}
  {M N R : Manifold.Collars.CollaredPiece 2} {I : Type} {L : I → Manifold.Collars.CollaredPiece 2}
  {t : ∀ i, Skein.WeightedTangle.Site (L i)} {s : Skein.WeightedTangle.Site M}
    {u : Skein.WeightedTangle.Site N}

/-! Window-shaped slots with empty exteriors. -/

abbrev HasInterior (M : Manifold.Collars.CollaredPiece 2) := Nonempty M.inside.X

structure Window (M N : Manifold.Collars.CollaredPiece 2) where
  e : Skein.WeightedTangle.Placement M N
  wide : HasInterior M

namespace Window

lemma ext {A B : Window M N} (h : A.e = B.e) : A = B := by
  cases A; cases B; cases h; rfl

lemma wide_target (A : Window M N) : HasInterior N := A.wide.map A.e.f

def id (m : HasInterior M) : Window M M := ⟨.refl _, m⟩

def pre (B : Window N R) (A : Window M N) : Window M R :=
  ⟨A.e.comp B.e, A.wide⟩

def support (A : Window M N) := diagonalSupport (range A.e.f)

lemma pre_le (B : Window N R) (A : Window M N) : (B.pre A).support ≤ B.support :=
  diagonalSupport_mono (range_comp_subset_range A.e.f B.e.f)

lemma push_le (A : Window M N) (U) : supportPush A.e.f U ≤ A.support :=
  ⟨image_subset_range .., image_subset_range ..⟩

lemma push_support (B : Window N R) (A : Window M N) :
    (B.pre A).support = supportPush B.e.f A.support :=
  Prod.ext (range_comp B.e.f A.e.f) (range_comp B.e.f A.e.f)

lemma separate {A : Window M N} {B : Window R N}
    (d : Disjoint (range A.e.f) (range B.e.f)) :
    Separated A.support B.support :=
  Separated.boxes A.e.embedding.isOpen_range B.e.embedding.isOpen_range d

lemma separated_push (B : Window N R) {U V} (sep : Separated U V) :
    Separated (supportPush B.e.f U) (supportPush B.e.f V) :=
  sep.push B.e.embedding.isOpenMap B.e.inj

def graph (A : P → Window M N) (z : P × M.inside.X) :=
  (z.1, (A z.1).e.f z.2)

lemma graph_inj (A : P → Window M N) : Injective (graph A) := by
  rintro ⟨p, x⟩ ⟨q, y⟩ e
  cases (show p = q from congrArg Prod.fst e)
  exact Prod.ext rfl ((A p).e.inj (congrArg Prod.snd e))

def span (A : P → Window M N) := diagonalSupport (range (graph A))

lemma slice (A : P → Window M N) (p) :
    (A p).support ≤ supportBack (Prod.mk p) (span A) := by
  have h : range (A p).e.f ⊆ Prod.mk p ⁻¹' range (graph A) := by
    rintro _ ⟨x, rfl⟩; exact ⟨(p, x), rfl⟩
  exact ⟨h, h⟩

end Window

def SmoothWindows (A : P → Window M N) := PlacementPiecewiseSmooth (fun p => (A p).e)

namespace SmoothWindows
variable {A : P → Window M N}

lemma place (h : SmoothWindows A) : PlacementPiecewiseSmooth (fun p => (A p).e) := h

lemma const (A : Window M N) : SmoothWindows (fun _ : P => A) := PlacementPiecewiseSmooth.const A.e

open _root_.CategoryTheory in
lemma pull (h : SmoothWindows A) (f : Q ⟶ P) :
    SmoothWindows (fun q => A (f q)) :=
  h.place.reindex (Topology.Prism.piecewiseLinear f)

lemma pre {B : P → Window N R} (k : SmoothWindows B) (h : SmoothWindows A) :
    SmoothWindows (fun p => (B p).pre (A p)) :=
  h.place.thenP k.place

lemma graph_open (h : SmoothWindows A) : IsOpenMap (Window.graph A) := by
  apply isOpenMap_iff_nhds_le.mpr
  rintro ⟨p, x⟩ _ e
  exact (h.place.piecewiseSmoothAt p x).lift (place_here _ _) e

end SmoothWindows

abbrev vacuumSites (L : I → Manifold.Collars.CollaredPiece 2) (i) := vac (L i)

structure DisjointWindows (L : I → Manifold.Collars.CollaredPiece 2)
    (M : Manifold.Collars.CollaredPiece 2) where
  box (i : I) : Window (L i) M
  apart : Pairwise fun i j => Disjoint (range (box i).e.f) (range (box j).e.f)

namespace DisjointWindows

variable (A : DisjointWindows L M)

def sample : Sample (vacuumSites L) (vac M) where
  e i := (A.box i).e
  disjoint_ranges := A.apart
  nondegenerateInputs i := .inl (A.box i).wide
  x i := (emptyRegularTangle (L i)).toColoredTangle
  z := (emptyRegularTangle M).toColoredTangle
  read i c := by rw [blank_w,blank_w]; exact pullFrame_zero ..

variable [Finite I]

lemma draft_w : A.sample.coloredOp.profile = 0 := by
  funext c
  change (Exterior A.sample.e).indicator ((emptyRegularTangle M).profile c) = 0
  rw [blank_w, Pi.zero_apply, indicator_zero']

def motion : RegularOp (vacuumSites L) (vac M) :=
  ⟨⟨A.sample.coloredOp, MatchedPorts.weightZero (by intro; rfl) rfl (by
      rw [A.draft_w]; exact fun _ _ => rfl)⟩, by rw [A.draft_w]; exact DisjointWeights.zero⟩

def term (X : Labels) (g : Prop) : Term X g (vacuumSites L) (vac M) :=
  Term.pure X A.motion

lemma markedWire_term (X : Labels) (g : Prop) : markedWire (A.term X g) = 0 :=
  MarkedWire.ext A.draft_w rfl

lemma fullSupport_le {U} (h : ∀ i, (A.box i).support ≤ U) (X : Labels) (g : Prop) :
    fullSupport (A.term X g) ≤ U := by
  unfold fullSupport framedSupport
  have w : (A.term X g).profile = 0 := A.draft_w
  rw [w, markedWire_term, MarkedWire.framedSupport_zero]
  simp only [show RawSupport.hole (0 : FramedSupport M) = ∅ from rfl, empty_union,
      RawSupport.fullSupport, RawSupport.active,
    RawSupport.nonblackSupport, Pi.zero_apply, support_zero, union_empty]
  constructor
  · change (slotImages _ ∪ _) ⊆ _
    exact union_subset (iUnion_subset fun i => (h i).1)
      (by rintro _ ⟨_, _, n⟩; exact (n rfl).elim)
  change (slotImages _ ∪ _) ⊆ _
  exact union_subset (iUnion_subset fun i => (h i).2)
    (by rintro _ ⟨_, _, n⟩; exact (n rfl).elim)

lemma motion_smoothFamily {A : P → DisjointWindows L M}
    (h : ∀ i, SmoothWindows (fun p => (A p).box i)) :
    RegularOpPlot (fun p => (A p).motion) := by
  refine Sample.plot (g := fun p => (A p).sample)
    (fun _ => .const _) (.const _) h (fun _ => ColoredTanglePlot.const _) (ColoredTanglePlot.const _) ?_
  intro p
  exact MatchedPorts.weightZero (by intro; rfl) rfl (by
    rw [draft_w]; exact fun _ _ => rfl)

lemma term_smoothFamily {A : P → DisjointWindows L M}
    (h : ∀ i, SmoothWindows (fun p => (A p).box i))
    (X : Labels) (g : Prop) :
    TermPlot (fun p => (A p).term X g) :=
  .pure X (motion_smoothFamily h)

end DisjointWindows

def empty (X : Labels) (g : Prop) (M : Manifold.Collars.CollaredPiece 2) : ClosedTerm X g (vac M) :=
  ClosedTerm.of X (emptyRegularTangle M)

lemma markedWire_empty (X : Labels) (g : Prop) (M : Manifold.Collars.CollaredPiece 2) :
    markedWire (empty X g M) = 0 :=
  MarkedWire.ext (blank_w M) rfl

lemma fullSupport_empty (X : Labels) (g : Prop) (M : Manifold.Collars.CollaredPiece 2) :
    fullSupport (empty X g M) = ⊥ := by
  rw [fullSupport_phrase, markedWire_empty, MarkedWire.framedSupport_zero,
      RawSupport.fullSupport_zero]

namespace Window
variable (A : Window N M)

def disjointWindows : DisjointWindows (fun _ : Unit => N) M :=
  ⟨fun _ => A, fun _ _ n => (n rfl).elim⟩

def hole (X : Labels) (g : Prop) : Context X g (vac N) (vac M) :=
  A.disjointWindows.term X g

lemma markedWire_hole (X : Labels) (g : Prop) : markedWire (A.hole X g) = 0 :=
  A.disjointWindows.markedWire_term ..

lemma hole_e (X : Labels) (g : Prop) : (A.hole X g).placements () = A.e := rfl

lemma hole_fullSupport (X : Labels) (g : Prop) :
    fullSupport (A.hole X g) ≤ A.support :=
  A.disjointWindows.fullSupport_le (fun _ => le_rfl) _ _

lemma hole_footprint (X : Labels) (g : Prop) :
    footprint (A.hole X g) ≤ A.support :=
  (footprint_le _).trans (A.hole_fullSupport X g)

def up (x : Term X g t (vac N)) : Term X g t (vac M) :=
  (A.hole X g).onTerm x

lemma up_e (x : Term X g t (vac N)) (i) :
    (A.up x).placements i = (x.placements i).comp A.e := (A.hole X g).onTerm_e x i

lemma markedWire_up (x : Term X g t (vac N)) :
    markedWire (A.up x) = (markedWire x).push A.e := by
  rw [up, markedWire_on, markedWire_hole, hole_e, zero_add]

lemma fill (x : ClosedTerm X g (vac N)) :
    (A.hole X g).fill x = A.up x := by
  apply markedWire_ext; rw [markedWire_fill, markedWire_up, markedWire_hole, hole_e, zero_add]

lemma up_up (B : Window R N) (x : Term X g t (vac R)) :
    A.up (B.up x) = (A.pre B).up x := by
  apply term_ext
  · rw [markedWire_up, markedWire_up, markedWire_up, MarkedWire.push_push]; rfl
  · funext i; rw [up_e, up_e, up_e]; rfl

lemma up_id (n : HasInterior N) (x : Term X g t (vac N)) :
    (id n).up x = x := by
  apply term_ext
  · rw [markedWire_up]; exact MarkedWire.push_refl _
  · funext i; rw [up_e]; rfl

lemma up_empty : A.up (empty X g N) = empty X g M := by
  apply markedWire_ext; rw [markedWire_up, markedWire_empty, markedWire_empty, MarkedWire.push_zero]

lemma up_inside (x : Term X g t (vac N)) :
    RawSupport.Inside A.e.f (framedSupport (A.up x)) (framedSupport x) :=
  framedSupport_push _ (A.markedWire_up x) (A.up_e x)

lemma fullSupport_push (x : Term X g t (vac N)) :
    fullSupport (A.up x) ≤ supportPush A.e.f (fullSupport x) :=
  (A.up_inside x).fullSupport

lemma footprint_push (x : Term X g t (vac N)) :
    footprint (A.up x) ≤ supportPush A.e.f (footprint x) :=
  (A.up_inside x).footprint A.e.embedding.isOpenMap A.e.inj

lemma fullSupport_up (x : Term X g t (vac N)) :
    fullSupport (A.up x) ≤ A.support := (A.fullSupport_push x).trans (A.push_le _)

lemma footprint_up (x : Term X g t (vac N)) :
    footprint (A.up x) ≤ A.support := (A.footprint_push x).trans (A.push_le _)

def socket (d : Portless s) (x : ClosedTerm X g s) (sep : Separated (footprint x) A.support) :
    Context X g (vac N) s :=
  superpose d x (A.hole X g) (sep.mono le_rfl (A.hole_footprint X g))

section
variable (d : Portless s) (x : ClosedTerm X g s) (sep : Separated (footprint x) A.support)

lemma socket_e : (A.socket d x sep).placements () = A.e := rfl

lemma markedWire_socket : markedWire (A.socket d x sep) = markedWire x := by
  rw [socket, markedWire_superpose, markedWire_hole, add_zero]

lemma markedWire_slot (y : ClosedTerm X g (vac N)) :
    markedWire ((A.socket d x sep).fill y) = markedWire x + markedWire (A.up y) := by
  rw [markedWire_fill, markedWire_socket, socket_e, markedWire_up]

lemma slot_superpose (y : ClosedTerm X g (vac N)) :
    (A.socket d x sep).fill y = superpose d x (A.up y) (sep.mono le_rfl (A.footprint_up y)) :=
  markedWire_ext (A.markedWire_slot ..)

lemma fill_empty : (A.socket d x sep).fill (empty X g N) = x := by
  apply markedWire_ext; rw [markedWire_slot, up_empty, markedWire_empty, add_zero]

end

abbrev port (d : Portless s) (x : ClosedTerm X True s)
    (sep : Separated (fullSupport x) A.support) :=
  A.socket d x (sep.mono (footprint_le x) le_rfl)

variable (d : Portless s) (x : ClosedTerm X True s) (sep : Separated (fullSupport x) A.support)

lemma port_e : (A.port d x sep).placements () = A.e := rfl

lemma markedWire_port : markedWire (A.port d x sep) = markedWire x := A.markedWire_socket ..

lemma markedWire_load (y : ClosedTerm X True (vac N)) :
    markedWire ((A.port d x sep).fill y) = markedWire x + markedWire (A.up y) :=
  A.markedWire_slot ..

lemma load_adjoin (y : ClosedTerm X True (vac N)) :
    (A.port d x sep).fill y = adjoin d x (A.up y) (sep.mono le_rfl (A.fullSupport_up y)) :=
  A.slot_superpose ..

lemma fullSupport_load (y : ClosedTerm X True (vac N)) :
    fullSupport ((A.port d x sep).fill y) = fullSupport x ⊔ fullSupport (A.up y) := by
  rw [load_adjoin, fullSupport_adjoin]

lemma load_empty : (A.port d x sep).fill (empty X True N) = x :=
  A.fill_empty ..

end Window

variable {s : P → Skein.WeightedTangle.Site M} {t : P → ∀ i, Skein.WeightedTangle.Site (L i)}

lemma familyFootprint_le {x : ∀ p, Term X g (t p) (s p)} {U}
    (h : ∀ p, fullSupport (x p) ≤ supportBack (Prod.mk p) U) :
    familyFootprint x ≤ U :=
  RawSupport.footprint_fullSupport.trans ⟨fun z r => (h z.1).1 r, fun z r => (h z.1).2 r⟩

lemma Window.path_hole (A : P → Window N M) (X : Labels) (g : Prop) :
    familyFootprint (fun p => (A p).hole X g) ≤ Window.span A :=
  familyFootprint_le fun p => ((A p).hole_fullSupport X g).trans (Window.slice A p)

namespace SmoothWindows
variable {A : P → Window N M}

lemma path_push (h : SmoothWindows A) (x : ∀ p, Term X g (t p) (vac N)) :
    familyFootprint (fun p => (A p).up (x p)) ≤ supportPush (Window.graph A) (familyFootprint x) :=
  (RawSupport.Inside.totalSupport (fun p => (A p).up_inside (x p))).footprint h.graph_open
    (Window.graph_inj A)

lemma hole (h : SmoothWindows A) (X : Labels) (g : Prop) :
    TermPlot (fun p => (A p).hole X g) :=
  DisjointWindows.term_smoothFamily (A := fun p => (A p).disjointWindows) (fun _ => h) X g

lemma up (h : SmoothWindows A) {x : ∀ p, Term X g (t p) (vac N)}
    (hx : TermPlot x) :
    TermPlot (fun p => (A p).up (x p)) :=
  (h.hole X g).splice t (Context.unitSplit I) (fun _ => hx)

end SmoothWindows

variable {A : P → Window N M} {x : ∀ p, ClosedTerm X g (s p)}

lemma Separated.window (sep : Separated (familyFootprint x) (Window.span A)) (p : P) :
    Separated (footprint (x p)) (A p).support :=
  (sep.pull (continuous_const.prodMk continuous_id)).mono (familyFootprint_slice x p)
    (Window.slice A p)

lemma SmoothWindows.socket (h : SmoothWindows A) (d : ∀ p, Portless (s p))
    (hx : TermPlot x) (sep : Separated (familyFootprint x) (Window.span A)) :
    TermPlot (fun p => (A p).socket (d p) (x p) (sep.window p)) :=
  superpose_smoothFamily d hx (h.hole X g) (sep.mono le_rfl (Window.path_hole ..))

end Sweep

end

end OAI.Geometry.ExoticSphere
