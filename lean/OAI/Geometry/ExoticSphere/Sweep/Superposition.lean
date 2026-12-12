import OAI.Geometry.ExoticSphere.Sweep.MarkedWire

/-!
Regularity of a sum and one of its summands implies regularity of the other summand when their
supports are separated.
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

structure Portless (s : Skein.WeightedTangle.Site M) : Prop where
  ne : Nonempty M.inside.X
  ports : s.count = 0

lemma Portless.vacuum (ne : Nonempty M.inside.X) : Portless (vac M) := ⟨ne, rfl⟩

lemma admissible_gather
    {I J K : Type} {i : I → K} {j : J → K}
    {L : I → Manifold.Collars.CollaredPiece 2} {G : J → Manifold.Collars.CollaredPiece 2}
      {H : K → Manifold.Collars.CollaredPiece 2}
    [Finite I] [Finite J] [Finite K]
    {s : P → Skein.WeightedTangle.Site M}
    {l : P → ∀ x, Skein.WeightedTangle.Site (L x)} {r : P → ∀ y, Skein.WeightedTangle.Site (G y)}
    {t : P → ∀ k, Skein.WeightedTangle.Site (H k)}
    {a : P → RawDiagram L M} {b : P → RawDiagram G M} {c : P → RawDiagram H M}
    (deck : ∀ p, Portless (s p))
    (fork : Partition i j)
    (A : Sweep.AdmissibleFamily l s a)
    (B : Sweep.AdmissibleFamily r (fun _ => vac M) b)
    (sep : Separated (SupportGluing.seen a).reducedSupport (SupportGluing.seen b).reducedSupport)
    (hl : ∀ p x, (l p x).bundledSite = (t p (i x)).bundledSite)
    (hr : ∀ p y, (r p y).bundledSite = (t p (j y)).bundledSite)
    (il : ∀ p x, asInputPlacement ((c p).e (i x)) = asInputPlacement ((a p).e x))
    (ir : ∀ p y, asInputPlacement ((c p).e (j y)) = asInputPlacement ((b p).e y))

    (sum : ∀ p, (c p).w = (a p).w + (b p).w) :
    Sweep.AdmissibleFamily t s c := by
  have E : L = H ∘ i := funext fun x => congrArg BundledSite.chamber (hl P.point x)
  have F : G = H ∘ j := funext fun y => congrArg BundledSite.chamber (hr P.point y)
  subst L G
  have e : l = fun p x => t p (i x) := funext fun p => funext fun x => BundledSite.same (hl p x)
  have f : r = fun p y => t p (j y) := funext fun p => funext fun y => BundledSite.same (hr p y)
  subst l r
  exact admissible_sumDiagram (deck P.point).ne (fun p => (deck p).ports) A B (fun p =>
    ⟨fork, fun x => InputPlacement.same (il p x), fun y => InputPlacement.same (ir p y), sum p⟩) sep

namespace Superpose

abbrev combinedSlots (l r : LabelFamily X) : LabelFamily X :=
  ⟨l.slot ⊕ r.slot, Sum.elim l.labelAtSite r.labelAtSite, inferInstance⟩

abbrev li (I U V : Type) : Empty ⊕ U → I ⊕ (U ⊕ V) :=
  Sum.elim Empty.elim (fun i => .inr (.inl i))

abbrev ri (I U V : Type) : I ⊕ V → I ⊕ (U ⊕ V) :=
  Sum.elim .inl (fun i => .inr (.inr i))

lemma partition (I U V : Type) : Partition (li I U V) (ri I U V) where
  left := by
    rintro (e|x)
    · exact e.elim
    rintro (e|y) h
    · exact e.elim
    cases h; rfl
  right := by
    rintro (x|x) (y|y) h <;> cases h <;> rfl
  disjoint := by
    rintro (e|x)
    · exact e.elim
    rintro (y|y) h <;> cases h
  cover := by
    rintro (x|(x|x))
    · exact .inr ⟨.inl x, rfl⟩
    · exact .inl ⟨.inr x, rfl⟩
    exact .inr ⟨.inr x, rfl⟩

variable {l r : LabelFamily X}

def gluedDiagram (A : Presentation l noSites s) (B : Presentation r t (vac M)) :
    RawDiagram ((combinedSlots l r).chambers L) M where
  e
    | .inl i => B.placements (.inl i)
    | .inr (.inl j) => A.placements (.inr j)
    | .inr (.inr j) => B.placements (.inr j)
  w := A.profile + B.profile

lemma marks {A : Presentation l noSites s} {B : Presentation r t (vac M)}
    {C : Presentation (combinedSlots l r) t s} (f : underlyingDiagram C = gluedDiagram A B) :
    range (Presentation.mark C) = range (Presentation.mark A) ∪ range (Presentation.mark B) := by
  have e : Presentation.mark C = Sum.elim (Presentation.mark A) (Presentation.mark B) := by
    funext j
    unfold Presentation.mark
    rw [show C.placements = (gluedDiagram A B).e from congrArg RawDiagram.e f]
    cases j <;> rfl
  rw [e]
  exact Sum.elim_range ..

end Superpose

def fullSupport (x : Term X g t s) := (framedSupport x).fullSupport

def footprint (x : Term X g t s) := (framedSupport x).footprint g

lemma footprint_le (x : Term X g t s) : footprint x ≤ fullSupport x :=
  RawSupport.footprint_fullSupport

lemma fullSupport_phrase (x : ClosedTerm X g s) :
    fullSupport x = (markedWire x).framedSupport.fullSupport := by rw [fullSupport,framedSupport_phrase]

lemma Separated.safe {x : ClosedTerm X g s} {y : Term X g t (vac M)}
    (h : Separated (footprint x) (footprint y)) (u : g) : DisjointWeights (x.profile +
        y.profile) := by
  rw [footprint, footprint, RawSupport.footprint_pos u, RawSupport.footprint_pos u] at h
  exact h.disjointColors (x.guarded u) (y.guarded u)

section
variable {s : P → Skein.WeightedTangle.Site M} {t : P → ∀ i, Skein.WeightedTangle.Site (L i)}

def totalSupport (x : ∀ p, Term X g (t p) (s p)) :=
  RawSupport.totalSupport fun p => framedSupport (x p)

def familyFootprint (x : ∀ p, Term X g (t p) (s p)) := (totalSupport x).footprint g

lemma familyFootprint_slice (x : ∀ p, Term X g (t p) (s p)) (p : P) :
    footprint (x p) ≤ supportBack (Prod.mk p) (familyFootprint x) :=
  RawSupport.slice_footprint (fun q => framedSupport (x q)) p

variable {x : ∀ p, ClosedTerm X g (s p)} {y : ∀ p, Term X g (t p) (vac M)}

lemma Separated.path (h : Separated (familyFootprint x) (familyFootprint y)) (p : P) :
    Separated (footprint (x p)) (footprint (y p)) :=
  (h.pull (continuous_const.prodMk continuous_id)).mono
    (familyFootprint_slice x p) (familyFootprint_slice y p)

lemma superpose_plot (deck : ∀ p, Portless (s p))
    (hx : TermPlot x) (hy : TermPlot y) (sep : Separated (familyFootprint x) (familyFootprint y)) :
    ∃ z : ∀ p, Term X g (t p) (s p), TermPlot z ∧
      ∀ p, markedWire (z p) = markedWire (x p) + markedWire (y p) ∧ (z p).placements =
        (y p).placements := by
  obtain ⟨l, A, a, u⟩ := hx
  obtain ⟨r, B, b, v⟩ := hy
  have := (y P.point).finite
  have h : Sweep.AdmissibleFamily (fun p => (Superpose.combinedSlots l r).site (t p)) s
      (fun p => Superpose.gluedDiagram (A p) (B p)) := by
    refine admissible_gather (l := fun _ => l.site noSites) (r := fun p => r.site (t p))
      deck (Superpose.partition I l.slot r.slot)
      ⟨A, a, fun _ => rfl⟩ ⟨B, b, fun _ => rfl⟩ ?_ ?_ ?_ ?_ ?_ (fun _ => rfl)
    · unfold SupportGluing.seen
      simp_rw [framedSupport_writer (u _), framedSupport_writer (v _)]
      exact sep.mono RawSupport.reducedSupport_footprint RawSupport.reducedSupport_footprint
    · rintro _ (e|_)
      · exact e.elim
      rfl
    · rintro _ (_|_) <;> rfl
    · rintro _ (e|_)
      · exact e.elim
      rfl
    · rintro _ (_|_) <;> rfl

  obtain ⟨C, c, f⟩ := h
  have w (p) : (C p).profile = (x p).profile + (y p).profile := by
    rw [← (u p).profile, ← (v p).profile]; exact congrArg RawDiagram.w (f p)
  have guard (p) : g → DisjointWeights (C p).profile := by rw [w]; exact (sep.path p).safe
  refine ⟨_, TermPlot.write c guard, fun p => ⟨MarkedWire.ext (w p) ?_, funext fun i => ?_⟩⟩
  · exact (Superpose.marks (f p)).trans (congrArg₂ _ (u p).marks (v p).marks)
  · rw [← (v p).placements]
    exact congrFun (congrArg RawDiagram.e (f p)) (.inl i)

end

lemma familyFootprint_const (x : Term X g t s) :
    familyFootprint (fun _ : P => x) ≤ supportBack Prod.snd (footprint x) :=
  RawSupport.const_footprint _

def superpose (deck : Portless s)
    (x : ClosedTerm X g s) (y : Term X g t (vac M)) (sep : Separated (footprint x) (footprint y)) :
    Term X g t s where
  profile := x.profile + y.profile
  marks := x.marks ∪ y.marks
  placements := y.placements
  guarded := sep.safe
  finite := y.finite
  writes := by

    obtain ⟨z, _, k⟩ :=
      superpose_plot (P := Topology.Prism.unit) (fun _ => deck) (.const x) (.const y)
      ((sep.pull continuous_snd).mono (familyFootprint_const x) (familyFootprint_const y))
    obtain ⟨f, r⟩ := k Topology.Prism.unit.point
    obtain ⟨d, A, h⟩ := (z Topology.Prism.unit.point).rep
    exact ⟨d, A, h.profile.trans (congrArg MarkedWire.w f), h.marks.trans
        (congrArg MarkedWire.marks f),
      fun i => (h.placements i).trans (congrFun r i)⟩

lemma superpose_smoothFamily
    {s : P → Skein.WeightedTangle.Site M} {t : P → ∀ i, Skein.WeightedTangle.Site (L i)}
    {x : ∀ p, ClosedTerm X g (s p)} {y : ∀ p, Term X g (t p) (vac M)}
    (deck : ∀ p, Portless (s p))
    (hx : TermPlot x) (hy : TermPlot y) (sep : Separated (familyFootprint x) (familyFootprint y)) :
    TermPlot (fun p => superpose (deck p) (x p) (y p) (sep.path p)) := by
  obtain ⟨z, hz, f⟩ := superpose_plot deck hx hy sep
  exact (show z = fun p => superpose (deck p) (x p) (y p) (sep.path p)
    from funext fun p => term_ext (f p).1 (f p).2) ▸ hz

section
variable (d : Portless s)
    (x : ClosedTerm X g s) (y : Term X g t (vac M)) (sep : Separated (footprint x) (footprint y))

lemma markedWire_superpose : markedWire (superpose d x y sep) = markedWire x + markedWire y := rfl

lemma framedSupport_superpose :
    framedSupport (superpose d x y sep) = framedSupport x + framedSupport y :=
  framedSupport_add rfl rfl

lemma fullSupport_superpose :
    fullSupport (superpose d x y sep) = fullSupport x ⊔ fullSupport y := by
  rw [fullSupport, framedSupport_superpose]
  exact (sep.mono RawSupport.reducedSupport_footprint
      RawSupport.reducedSupport_footprint).fullSupport_sum

end

/-- Common variant, regular. -/
abbrev adjoin (d : Portless s)
    (x : ClosedTerm X True s) (y : Term X True t (vac M)) (sep : Separated (fullSupport x)
        (fullSupport y)) :=
  superpose d x y (sep.mono (footprint_le _) (footprint_le _))

lemma markedWire_adjoin (d : Portless s)
    (x : ClosedTerm X True s) (y : Term X True t (vac M)) (sep : Separated (fullSupport x)
        (fullSupport y)) :
    markedWire (adjoin d x y sep) = markedWire x + markedWire y := rfl

lemma fullSupport_adjoin (d : Portless s)
    (x : ClosedTerm X True s) (y : Term X True t (vac M)) (sep : Separated (fullSupport x)
        (fullSupport y)) :
    fullSupport (adjoin d x y sep) = fullSupport x ⊔ fullSupport y := fullSupport_superpose ..

def Realized (s : Skein.WeightedTangle.Site M) (p : MarkedWire X M) :=
  ∃ x : ClosedTerm X True s, markedWire x = p

namespace Realized

variable {p : MarkedWire X M}

lemma large (h : Realized s p) (ne : Nonempty M.inside.X) : p.InhabitedMarks := by
  obtain ⟨_, rfl⟩ := h; exact markedWire_large _ ne

lemma disjointColors (h : Realized s p) : DisjointWeights p.w := by
  obtain ⟨x, rfl⟩ := h; exact x.disjointWeights

structure Listing (p : MarkedWire X M) (v : I → Mark X M) : Prop where
  inj : Injective v
  exact : range v = p.marks

lemma injective_marks {d : LabelFamily X} (A : Presentation d noSites s) :
    Injective (Presentation.mark A) := by
  intro i j e
  by_contra n
  have u : (Sum.inr i : Empty ⊕ d.slot) ≠ Sum.inr j := Sum.inr_injective.ne n
  obtain ⟨p⟩ := (A.nondegenerateInputs (.inr i)).resolve_right (fun k => u (k.2.allEq ..))
  have eq : range (A.placements (.inr i)).f = range (A.placements (.inr j)).f :=
    congrArg (fun z => range z.placement.f) e
  exact A.distinct u p (eq ▸ mem_range_self _)

lemma enumerated (h : Realized s p) :
    ∃ (K : Type) (_ : Finite K) (v : K → Mark X M), Listing p v := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨d, A, k⟩ := x.rep
  exact ⟨_, d.fin, _, injective_marks A, k.marks⟩

abbrev chambers (v : I → Mark X M) (i : I) := (v i).labelAtSite.chamber

abbrev sites (v : I → Mark X M) (i : I) := (v i).labelAtSite.site

def diagramOfMarks (p : MarkedWire X M) (v : I → Mark X M) : RawDiagram (chambers v) M :=
  ⟨fun i => (v i).placement, p.w⟩

variable {v : I → Mark X M}

lemma diagramOfMarks_support (l : Listing p v) :
    (diagramOfMarks p v).framedSupport = p.framedSupport :=
  RawSupport.ext (by
    change (⋃ i, range (v i).placement.f) = MarkedWire.chartRanges p.marks
    rw [← l.exact, MarkedWire.chartRanges, biUnion_range]) rfl

lemma diagramOfMarks_admissible (h : Realized s p) (l : Listing p v) :
    Admissible (sites v) s (diagramOfMarks p v) := by
  obtain ⟨x, rfl⟩ := h
  obtain ⟨d, A, k⟩ := x.rep
  have rg := l.exact.trans k.marks.symm
  choose f ef using fun j => (Set.ext_iff.mp rg _).mpr ⟨j, rfl⟩
  let g := Sum.elim (Empty.elim : Empty → I) f
  have bij : Bijective g := by
    constructor
    · rintro (e|i)
      · exact e.elim
      rintro (e|j)
      · exact e.elim
      exact fun h => congrArg _ (injective_marks A (by rw [← ef, ← ef, show f i = f j from h]))
    · intro i
      obtain ⟨j, e⟩ := (Set.ext_iff.mp rg _).mp ⟨i, rfl⟩
      exact ⟨.inr j, l.inj ((ef j).trans e)⟩
  have flag : ∀ i, (d.site noSites i).bundledSite = (sites v (g i)).bundledSite := by
    rintro (e|j)
    · exact e.elim
    exact congrArg (fun z => z.labelAtSite.site.bundledSite) (ef j).symm
  refine ⟨A.shuffle _ bij flag, RawDiagram.ext (funext fun i => ?_)
    ((A.shuffle_w _ bij flag).trans k.profile)⟩
  obtain ⟨e, rfl⟩ := bij.2 i
  refine InputPlacement.same ((A.shuffle_inputPlacement _ bij flag e).trans ?_)
  rcases e with e|j
  · exact e.elim
  exact congrArg (fun z => asInputPlacement z.placement) (ef j).symm

lemma of_admissible [Finite I] (guard : DisjointWeights p.w) (l : Listing p v)
    (live : Admissible (sites v) s (diagramOfMarks p v)) : Realized s p := by
  obtain ⟨A, h⟩ := live
  let d : LabelFamily X := ⟨I, fun i => (v i).labelAtSite, inferInstance⟩
  have bij : Bijective (Sum.inr : I → Empty ⊕ I) :=
    ⟨Sum.inr_injective,fun | .inl e => e.elim | .inr i => ⟨i,rfl⟩⟩
  let B : Presentation d noSites s := A.shuffle _ bij (fun _ => rfl)
  have w : B.profile = p.w :=
    (A.shuffle_w (d.site noSites) bij (fun _ => rfl)).trans (congrArg RawDiagram.w h)
  have m : Presentation.mark B = v := by
    funext i
    have e : B.placements (.inr i) = (v i).placement :=
      (InputPlacement.same (A.shuffle_inputPlacement (d.site noSites) bij (fun _ => rfl) i)).trans (congrFun (congrArg RawDiagram.e h) i)
    rw [Presentation.mark, e]
  exact ⟨Term.write B (fun _ => w.symm ▸ guard),
    MarkedWire.ext w ((congrArg range m).trans l.exact)⟩

lemma Listing.select {q : MarkedWire X M} (l : Listing (p+q) v) :
    Listing p (fun i : {i // v i ∈ p.marks} => v i.val) where
  inj := l.inj.comp Subtype.val_injective
  exact := by
    refine Subset.antisymm (range_subset_iff.mpr fun i => i.property) ?_
    intro z hz
    obtain ⟨i, rfl⟩ := (Set.ext_iff.mp l.exact z).mpr (.inl hz)
    exact ⟨⟨i, hz⟩, rfl⟩

lemma erase (d : Portless s) {q : MarkedWire X M}
    (h : Realized s (p+q)) (k : Realized (vac M) q)
    (sep : Separated p.framedSupport.fullSupport q.framedSupport.fullSupport) : Realized s p := by
  obtain ⟨K, _, v, l⟩ := h.enumerated
  let i := (Subtype.val : {i // v i ∈ p.marks} → K)
  let j := (Subtype.val : {i // v i ∈ q.marks} → K)
  have lp := l.select
  have lq := (show Listing (q+p) v by rwa [add_comm]).select
  have g : Partition i j := by
    refine ⟨Subtype.val_injective, Subtype.val_injective, ?_, ?_⟩
    · rintro ⟨x, hx⟩ ⟨y, hy⟩ e
      cases (show x = y from e)
      exact disjoint_left.mp (MarkedWire.disjoint_marks sep.symm (k.large d.ne)) hy hx
    intro x
    rcases (Set.ext_iff.mp l.exact _).mp ⟨x,rfl⟩ with e|e
    · exact .inl ⟨⟨x, e⟩, rfl⟩
    · exact .inr ⟨⟨x, e⟩, rfl⟩
  have b :
      Decomposition (L := chambers v) i j (diagramOfMarks p (v ∘ i)) (diagramOfMarks q (v ∘ j))
        (diagramOfMarks (p+q) v) :=
    ⟨g, fun _ => rfl, fun _ => rfl, rfl⟩
  refine of_admissible (sep.thinner.sub_disjointColors h.disjointColors) lp
    ((b.admissible_iff (t := sites v) d.ne d.ports ?_ (k.diagramOfMarks_admissible lq)).mp (h.diagramOfMarks_admissible l))
  erw [diagramOfMarks_support lp, diagramOfMarks_support lq]
  exact sep.thinner

end Realized

lemma cancel (d : Portless s)
    {a b : ClosedTerm X True s} {c : ClosedTerm X True (vac M)}
    (eq : markedWire a + markedWire c = markedWire b + markedWire c)
    (h : Separated (fullSupport a) (fullSupport c)) (k : Separated (fullSupport b)
        (fullSupport c)) : a = b := by
  rw [fullSupport_phrase, fullSupport_phrase] at h k
  exact markedWire_ext (MarkedWire.cancel eq h k (markedWire_large c d.ne))

lemma residue (d : Portless s)
    {a b : ClosedTerm X True s} {x y : ClosedTerm X True (vac M)}
    {U V : SupportPair M.inside.X}
    (eq : markedWire a + markedWire x = markedWire b + markedWire y)
    (h : Separated (fullSupport a) U) (k : Separated (fullSupport b) V) (g : Separated U V)
    (u : fullSupport x ≤ U) (v : fullSupport y ≤ V) :
    ∃ z : ClosedTerm X True s, Separated (fullSupport z) U ∧ Separated (fullSupport z) V ∧
      markedWire a = markedWire z + markedWire y ∧ markedWire b = markedWire z + markedWire x := by
  rw [fullSupport_phrase] at h k u v
  obtain ⟨p, l, r, sx, sy⟩ := MarkedWire.residue eq (h.mono le_rfl u)
    (k.mono le_rfl v) (g.mono u v) (markedWire_large x d.ne)
  have w : Realized s p := Realized.erase d ⟨a, l.symm⟩ ⟨y, rfl⟩ sy
  rw [← l, MarkedWire.framedSupport_add, sy.thinner.fullSupport_sum] at h
  rw [← r, MarkedWire.framedSupport_add, sx.thinner.fullSupport_sum] at k
  obtain ⟨z, rfl⟩ := w
  refine ⟨z, ?_, ?_, l.symm, r.symm⟩ <;> rw [fullSupport_phrase]
  · exact h.mono le_sup_left le_rfl
  · exact k.mono le_sup_left le_rfl

end Sweep

end

end OAI.Geometry.ExoticSphere
