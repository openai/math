import OAI.CategoryTheory.StrictBar.WeightedSites
import OAI.Geometry.Manifold.Collars.CollarEquivalences
import OAI.Geometry.Skein.WeightedTangle.SiteTransformations

/-!
A change of chamber preserving the framed ports gives invertible unary operations and commutes with
forgetting and rescaling weights.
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

namespace ChangeChamber
variable (e : Manifold.Collars.CollarEquiv M N)

lemma boundaryFrame (d : WeightedTangle.Boundary N) :
    BoundaryFrame (e.pull d) = pullFrame M.bd e.boundaryEquiv (BoundaryFrame d) :=
  congrArg Field.frame (e.isPullback d).pullback_frame

def port (p : Port N) : Port M :=
  ⟨p.weight, p.ne, e.symm.boundaryEquiv ∘ p.chart, p.out, p.pos.comp (by
    split
    · exact e.symm.boundaryOrientation.pointwise _
    · exact e.symm.boundaryOrientation.neg.pointwise _)⟩

lemma half (p : Port N) (z) :
    (port e p).half z = e.symm.inside (p.half z) :=
  (e.symm.map_innerCollar ..).symm

lemma disjointWeights (w : Profile N) (h : DisjointWeights w) :
    DisjointWeights (fun c => pullFrame (Inner M) e.inside (w c)) :=
  fun c d x hc hd => h c d (e.inside x) (fun y => hc (pullFrame_mono (b' := 0) y))
    (fun y => hd (pullFrame_mono (b' := 0) y))

lemma finiteWeights (w : Profile N) (h : FiniteWeights w) :
    FiniteWeights (fun c => pullFrame (Inner M) e.inside (w c)) :=
  Set.Finite.subset h fun _ k t => k (congrArg (pullFrame _ _) t)

def site (s : WeightedTangle.Site N) : WeightedTangle.Site M where
  boundary := e.pull s.boundary
  fiber c := e.pull (s.fiber c)
  mergesWeights := by
    simp only [boundaryFrame]
    exact s.mergesWeights.back' _
  count := s.count
  port i := port e (s.port i)
  injective_center := e.symm.boundaryEquiv.injective.comp s.injective_center
  marked i := by
    rw [boundaryFrame, (LocalDiffeoAt.smoothAt (port e (s.port i)).pos.regular).pullFrame_comp
        (e.hereR _).smoothAt,
      show e.boundaryEquiv ∘ (port e (s.port i)).chart = (s.port i).chart from
        funext fun _ => e.boundaryEquiv.apply_symm_apply _]
    exact s.marked i
  covers c n x k := by
    rw [boundaryFrame] at k
    obtain ⟨i, w, h⟩ := s.covers c n (e.boundaryEquiv x)
      (fun y => k (pullFrame_mono (b' := 0) y))
    exact ⟨i, w, e.boundaryEquiv.symm_apply_eq.mpr h⟩
  realizable := by
    obtain ⟨x, b, c⟩ := s.realizable
    exact ⟨fun c => (e.isPullback _).act (x c), disjointWeights e _ b, finiteWeights e _ c⟩

def regularTangle {s : WeightedTangle.Site N} (x : RegularTangle s) :
    RegularTangle (ChangeChamber.site e s) :=
  ⟨⟨fun c => (e.isPullback _).act (x.fiber c), finiteWeights e _ x.finiteWeights⟩,
      disjointWeights e _ x.disjointWeights⟩

lemma site_plot {s : P → WeightedTangle.Site N} (h : SitePlot s) :
    SitePlot (fun p => ChangeChamber.site e (s p)) where
  sig := h.sig.mono fun _ k => e.pull_family k
  count := h.count
  realizable := by
    obtain ⟨x, g, b⟩ := h.realizable
    refine ⟨fun p => regularTangle e (x p), fun c => (g c).mono ?_, ?_⟩
    · exact fun _ k ρ h => Manifold.Collars.CollarEquiv.wide_act (fun _ => e.isPullback _) (k ρ h)
    · exact Set.Finite.subset b fun _ k y =>
        k (funext fun p => congrArg (pullFrame _ _) (congrFun y p))
  port i hi := by
    obtain ⟨w, g⟩ := h.port i hi
    exact ⟨w, fun p => (PlotAt.const (e.symm.hereR _).smoothAt).comp (g p)⟩

structure Pairing (a : WeightedTangle.Site M) (b : WeightedTangle.Site N) : Prop where
  mirrors (c : ℝ) : e.IsPullback (a.fiber c) (b.fiber c)
  count : a.count = b.count
  port (i : a.ports) (j : b.ports) (h : i.val = j.val) :
    (b.port j).weight = (a.port i).weight ∧
    (b.port j).out = (a.port i).out ∧
    ∀ z, e.symm.inside ((b.port j).half z) = (a.port i).half z

lemma pairs (b : WeightedTangle.Site N) : Pairing e (ChangeChamber.site e b) b where
  mirrors _ := e.isPullback _
  count := rfl
  port i j h := by
    cases show i = j from Fin.ext h
    exact ⟨rfl, rfl, fun _ => (half ..).symm⟩

variable {e}

namespace Pairing

lemma symm {a : WeightedTangle.Site M} {b : WeightedTangle.Site N} (h : Pairing e a b) :
    Pairing e.symm b a where
  mirrors c := (h.mirrors c).symm
  count := h.count.symm
  port i j k := by
    obtain ⟨x, y, z⟩ := h.port j i k.symm
    exact ⟨x.symm, y.symm, fun p => e.inside.eq_symm_apply.mp (z p).symm⟩

variable [Subsingleton I]

def coloredOp {a : WeightedTangle.Site M} {b : WeightedTangle.Site N} (h : Pairing e a b) (i : I) :
    ColoredOp (fun _ : I => b) a where
  placements _ := ⟨_, e.symm.interiorOrientation, e.symm.inside.injective⟩
  fiber c := (h.mirrors c).op i
  placements_eq _ := rfl
  profile := 0
  out c x := by
    funext z
    rw [indicator_of_notMem (by
      intro d; exact d (mem_iUnion.mpr ⟨i, e.symm.inside.surjective z⟩))]
    rfl
  finiteWeights := by simp [FiniteWeights]
  nondegenerateInputs _ := by
    cases isEmpty_or_nonempty N.inside.X
    · exact .inr ⟨⟨fun x => isEmptyElim (e.inside x)⟩, inferInstance⟩
    · exact .inl ‹_›

section
variable {a : P → WeightedTangle.Site M} {b : P → WeightedTangle.Site N}
  (h : ∀ p, Pairing e (a p) (b p)) (i : I)

lemma carry (p) (j : I) (r : ∀ q, (a q).ports) (s : ∀ q, (b q).ports)
    (k : ∀ q, (r q).val = (s q).val) :
    carries (fun q => (h q).coloredOp i) p j
      (fun q => (b q).port (s q)) (fun q => (a q).port (r q)) :=
  let v q := (h q).port _ _ (k q)
  ⟨(v p).1, (v p).2.1, .of_forall (fun _ => (v _).2.2 _)⟩

lemma clear (p) : MatchedPorts (fun q => (h q).coloredOp i) p where
  input j u r := by
    obtain ⟨s, f, d⟩ := r
    cases funext d
    exact .inl ⟨_, ⟨(fun q => (s q).cast (h q).count.symm), f, fun _ => rfl⟩,
      carry h _ _ _ _ _ (fun _ => rfl)⟩
  output v r := by
    obtain ⟨s, f, d⟩ := r
    cases funext d
    exact .inr ⟨i, _, ⟨(fun q => (s q).cast (h q).count), f, fun _ => rfl⟩,
      carry h _ _ _ _ _ (fun _ => rfl)⟩
  free_or_seam _ _ _ d := (d rfl).elim

lemma plot (sa : SitePlot a) (sb : SitePlot b) :
    ColoredOpPlot (fun q => (h q).coloredOp i) where
  dom _ := sb
  cod := sa
  fiber c := (sb.fiber c).mono fun _ k ρ g =>
    Manifold.Collars.CollarEquiv.wide_op (fun _ => (h _).mirrors _) (k ρ g) _
  uniformlyFiniteWeights := FiniteWeights.const (w := 0) (by simp [FiniteWeights]) _
  clear := clear h i

end

def regularOp {a : WeightedTangle.Site M} {b : WeightedTangle.Site N} (h : Pairing e a b) (i : I) :
    RegularOp (fun _ : I => b) a :=
  ⟨⟨h.coloredOp i, clear (fun _ => h) _ _⟩, .zero⟩

end Pairing

structure Coupling (a b : SiteFamily P) where
  e : Manifold.Collars.CollarEquiv a.chamber b.chamber
  pairs (p) : Pairing e (a.s p) (b.s p)

def Coupling.symm {a b : SiteFamily P} (h : Coupling a b) : Coupling b a :=
  ⟨h.e.symm, fun p => (h.pairs p).symm⟩

def unaryOp {a b : SiteFamily P} (h : Coupling a b) :
    MovingOp (fun _ : Unit => b) a where
  dom := univ
  admissibleOp p := (h.pairs p).regularOp ⟨(), trivial⟩
  plot := Pairing.plot h.pairs _ a.plot b.plot
  finiteNonzeroFibers _ _ _ := by
    change (_root_.Function.support (0 : FrameField _)).Finite
    rw [support_zero]; exact finite_empty

variable {x : I → SiteFamily P} {s : SiteFamily P}

def reindexUnary [Finite I] (i) (h : Coupling s (x i)) :
    MovingOp x s :=
  (unaryOp h).send (r := fun _ => i) (injective_of_subsingleton _)

lemma thread_dom [Finite I] (i) (h : Coupling s (x i)) :
    (reindexUnary i h).dom = {i} := by
  rw [reindexUnary, PartialOp.dom_send]
  simp [unaryOp]

lemma thread_in [Finite I] (i) (h : Coupling s (x i)) :
    i ∈ (reindexUnary i h).dom := by rw [thread_dom]; rfl

lemma thread_leg [Finite I] (i) (h : Coupling s (x i)) (p : P) :
    (reindexUnary i h).leg p (thread_in _ h) = h.e.symm.inside :=
  by
    unfold reindexUnary
    rw [PartialOp.leg_send _ _ _ (j := ()) (show () ∈ (unaryOp h).dom from trivial)]
    rfl

lemma null_out (A : MovingOp x s) (p : P) (i) (d : i ∈ A.dom)
    (g : Surjective (A.leg p d)) :
    (A.admissibleOp p).profile = 0 := by
  funext c z
  rw [← (A.admissibleOp p).out c (fun j => ((x j).s p).exists_regularTangle.some.fiber c),
      indicator_of_notMem (by
        intro h; exact h (mem_iUnion.mpr ⟨⟨i, d⟩, g z⟩))]
  rfl

lemma as_var (i) (A : MovingOp x (x i)) (d : A.dom = {i})
    (g : ∀ p (h : i ∈ A.dom), A.leg p h = id) :
    A = PartialOp.var _ i :=
  PartialOp.ext _ _ d
    (fun p _ h e => by cases show _ = i from e; exact g p h)
    (fun p => null_out A p i (by rw [d]; rfl)
        (by rw [g]; exact surjective_id))

variable {n : ℕ} {x y : Fin n → SiteFamily P}

def seam (h : ∀ i, Coupling (y i) (x i)) :
    TermContext.mk n x ⟶ TermContext.mk n y :=
  ⟨fun i => reindexUnary i (h i), by
    change DisjointSupports (fun i => (reindexUnary i (h i)).dom)
    simp [thread_dom, DisjointSupports]⟩

lemma change_comp_inverse (h : ∀ i, Coupling (y i) (x i)) :
    seam h ≫ seam (fun i => (h i).symm) = 𝟙 _ := by
  refine TermContext.Hom.ext (funext fun i => ?_)
  let k := (h i).symm
  change (reindexUnary i k).sub (fun j => reindexUnary j (h j)) (seam h).2 = PartialOp.var _ i
  apply as_var
  · ext j
    simp [PartialOp.mem_sub, thread_dom]
  intro p d
  rw [PartialOp.leg_sub _ _ _ p (thread_in i k) (thread_in i (h i)),
    thread_leg, thread_leg]
  exact (h i).e.inside.self_comp_symm

def changeIso (h : ∀ i, Coupling (y i) (x i)) :
    TermContext.mk n x ≅ TermContext.mk n y :=
  ⟨seam h, seam (fun i => (h i).symm), change_comp_inverse h, change_comp_inverse
      (fun i => (h i).symm)⟩

end ChangeChamber

variable (K : ChamberFamily)

def includeSite : IndexedSubstitution.Map (IndexedSitePresheaf K) SitePresheaf (𝟭 _) where
  send _ s := ⟨_, _, s.interior.plot⟩
  map _ := {
    term A := { dom := A.dom, admissibleOp := A.admissibleOp, plot := A.plot, finiteNonzeroFibers := A.finiteNonzeroFibers }
    support _ := rfl
    variable_eq _ _ := rfl
    substitution _ _ _ _ := rfl
  }
  nat _ := rfl

def restrictSite {x y : TotalContext (IndexedSitePresheaf K)}
    (f : (includeSite K).totalMap.obj x ⟶ (includeSite K).totalMap.obj y) : x ⟶ y :=
  ⟨f.base, ⟨fun i => {
      dom := (f.fiber.term i).dom
      admissibleOp := (f.fiber.term i).admissibleOp
      plot := (f.fiber.term i).plot
      finiteNonzeroFibers := (f.fiber.term i).finiteNonzeroFibers
    }, f.fiber.apart⟩⟩

instance : (includeSite K).totalMap.Full where
  map_surjective f := ⟨restrictSite K f, rfl⟩

instance : (includeSite K).totalMap.Faithful where
  map_injective h := congrArg (restrictSite K) h

def CoversChambers : Prop := ∀ M, ∃ i, Nonempty (Manifold.Collars.CollarEquiv (K.chamber i) M)

def SiteHasNoPorts (x : SiteFamily P) : Prop := ∀ p, (x.s p).count = 0

lemma includeSite_lift (o : CoversChambers K) (x : SiteContexts) :
    ∃ y, Nonempty ((includeSite K).totalMap.obj y ≅ x) ∧
      ((∀ i, SiteHasNoPorts (x.fiber.color i)) →
        ∀ i, SiteHasNoPorts (((includeSite K).totalMap.obj y).fiber.color i)) := by
  choose j e using fun i => o (x.fiber.color i).chamber
  let m i : IndexedSite K x.base.unop :=
    ⟨j i, .ofPlot _ (ChangeChamber.site_plot (e i).some (x.fiber.color i).plot)⟩
  refine ⟨⟨x.base, ⟨x.fiber.len, m⟩⟩, ⟨?_⟩, fun h i => h i⟩
  exact (Grothendieck.fiberInclusion (IndexedSubstitution.indexedCat SitePresheaf) x.base).mapIso
    (ChangeChamber.changeIso
    (x := x.fiber.color) (y := fun i => (includeSite K).send _ (m i))
    (fun i => ⟨_, fun _ => ChangeChamber.pairs (e i).some _⟩)).symm

lemma includeSite_equivalence (o : CoversChambers K) :
    (includeSite K).totalMap.IsEquivalence := by
  have : (includeSite K).totalMap.EssSurj :=
    ⟨fun x => let ⟨y, e, _⟩ := includeSite_lift K o x; ⟨y, e⟩⟩
  exact { }

end Realization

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

namespace Realization
open _root_.CategoryTheory OAI.CategoryTheory.DG PortAction

open OAI.CategoryTheory.StrictBar Category

variable (K : ChamberFamily)

abbrev SiteLists := TotalContext (IndexedSitePresheaf K)

abbrev SiteOperations := WeightedSites (ExtendedSitePresheaf K) false

lemma includeSite_reweighting (r : Reweighting) :
    (reweight r K).totalMap ⋙ (includeSite K).totalMap = (includeSite K).totalMap ⋙
      (SiteTransformation.reweighting r).move := rfl

lemma includeSite_minus :
    (indexedSitePresheafMinus K).totalMap ⋙ (includeSite (ChamberFamily.inputPoints K)).totalMap =
      (includeSite (ChamberFamily.inputPoints K)).totalMap ⋙ SiteTransformation.minus.move := rfl

abbrev forgetWeights := reweight Reweighting.collapse K

abbrev forgetFunctor := (forgetWeights K).totalMap ⋙ (includeSites K).totalMap

def weightAt (s : EnumeratedSiteFamily M P) (n : ℕ) :=
  if h : n < s.n then s.weight ⟨n, h⟩ else 0

variable {K}

def manifold (x : SiteLists K) : SiteOperations K where
  context := (forgetFunctor K).obj x
  site i := ((x.fiber.color i).reweighting Reweighting.collapse).extendedSite_ne
  weight i := weightAt (x.fiber.color i).interior

lemma forgetFunctor_plot {x y : SiteLists K} (f : x ⟶ y) (j) :
    forest ((forgetFunctor K).map f) j = (f.fiber.term j).outline :=
  PartialOp.outline_reweighting Reweighting.collapse (f.fiber.term j)

lemma weightAt_fin (s : EnumeratedSiteFamily M P) (i : Fin s.n) :
    weightAt s i = s.weight i := dite_eq_left i.isLt

section
variable [Finite I] {x : ∀ i, EnumeratedSiteFamily (L i) P} {s : EnumeratedSiteFamily M P}
  (A : PartialOp x s)

omit [Finite I] in
lemma weightAt_atom (a : A.UsedPort) :
    weightAt (x a.inputPort.slot) a.inputPort.num = a.weight :=
  weightAt_fin _ a.n

lemma weightAt_root (n) (b) (h : b ∈ A.outline.root n) :
    weightAt s n = weightAt (x b.slot) b.num := by
  by_cases l : n < s.n
  · rw [A.outline_root ⟨n, l⟩] at h
    cases List.mem_singleton.mp h
    rw [weightAt_atom, (A.source_joinsOutput _).weight]
    exact weightAt_fin s ⟨n, l⟩
  · simp [PartialOp.outline, l] at h

lemma weightAt_knot {l} (hl : l ∈ A.outline.joinsInputs)
    {a b} (ha : a ∈ l) (hb : b ∈ l) :
    weightAt (x a.slot) a.num = weightAt (x b.slot) b.num := by
  obtain ⟨p, q, k, _, rfl⟩ := hl
  simp at ha hb
  rcases ha with rfl | rfl <;>
    rcases hb with rfl | rfl <;>
    simp only [weightAt_atom, k.weight]

end

lemma manifold_scales {x y : SiteLists K} (f : x ⟶ y) :
    WeightedSites.Scales (manifold x) (manifold y) ((forgetFunctor K).map f) 1 where
  root {j n a} ha := by
    rw [forgetFunctor_plot] at ha
    rw [Units.val_one, one_mul]
    exact weightAt_root _ n a ha
  pairedAt hl _ _ ha hb := by
    rw [forgetFunctor_plot] at hl
    exact weightAt_knot _ hl ha hb

variable (K)

def forgetOnContexts : SiteLists K ⥤ SiteOperations K where
  obj := manifold
  map f := WeightedSites.make (manifold_scales f)
  map_id x := WeightedSites.arrow_ext ((forgetFunctor K).map_id x)
  map_comp f g := WeightedSites.arrow_ext ((forgetFunctor K).map_comp f g)

lemma forgetFunctor_inputIsos : StrictOnSlots (forgetFunctor K) :=
  by unfold forgetFunctor; rw [← IndexedSubstitution.Map.totalMap_comp]; exact IndexedSubstitution.Map.strictOnSlots _

lemma forgetWeights_inputIsos : StrictOnSlots (forgetOnContexts K) where
  slots _ := rfl
  slotMaps f i := (forgetFunctor_inputIsos K).slotMaps f i
  proj {x y f} hf := by
    refine ⟨(forgetFunctor_inputIsos K).proj hf, ?_⟩
    intro i j e
    have h : OAI.CategoryTheory.DG.slotMap f i = some j :=
      (((forgetFunctor_inputIsos K).slotMaps f i).trans (congrFun Option.map_id _)).symm.trans e
    rcases hf with ⟨_, r, hr⟩
    rw [Grothendieck.slotMap_fiberInclusion] at h
    have k : i = r j :=
      Set.mem_singleton_iff.mp (by simpa using (TermContext.slotMap_some_iff ..).mp h)
    subst i
    rfl

variable {K}

lemma manifold_ext {x y : SiteOperations K} (e : x.context = y.context)
    (p : HEq x.weight y.weight) :
    x = y := by
  cases x; cases y; cases e; cases p; rfl

lemma forgetWeights_ext {F G : SiteLists K ⥤ SiteOperations K}
    (e : F ⋙ WeightedSites.forget _ _ = G ⋙ WeightedSites.forget _ _)
    (p : ∀ x, HEq (F.obj x).weight (G.obj x).weight) :
    F = G := by
  refine CategoryTheory.Functor.ext (fun x =>
    manifold_ext (congrArg (·.obj x) e) (p x)) ?_
  intro x y f
  apply WeightedSites.arrow_ext
  have t {F G : SiteLists K ⥤ TotalContext (ExtendedSitePresheaf K)} (w : F = G) :
      F.map f = eqToHom (congrArg (·.obj x) w) ≫ G.map f ≫
        eqToHom (congrArg (·.obj y) w.symm) := by
    subst G
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  have u {x y : SiteOperations K} (v : x = y) :
      (eqToHom v).context = eqToHom (congrArg WeightedSites.context v) := by subst y; rfl
  rw [WeightedSites.context_comp, WeightedSites.context_comp, u, u]
  exact t e

variable (K)

abbrev forgetThenReflect :=
  WeightedSites.mirrorIndex (m := false) (extendedSitePresheafMinus K)
    (extendedSitePresheafMinus_preservesWiring K)

lemma forgetWeights_minus :
    (indexedSitePresheafMinus K).totalMap ⋙ forgetOnContexts (ChamberFamily.inputPoints K) =
      forgetOnContexts (ChamberFamily.inputPoints K) ⋙ forgetThenReflect K := by
  apply forgetWeights_ext
  · change (indexedSitePresheafMinus K).totalMap ⋙ (forgetWeights _).totalMap ⋙
      (includeSites _).totalMap =
      (forgetWeights _).totalMap ⋙ (includeSites _).totalMap ⋙ (extendedSitePresheafMinus K).totalMap
    rw [includeSites_minus, ← CategoryTheory.Functor.assoc, reweight_minus]
    rfl
  · intro x; rfl

lemma reduceHom_forgetWeights (r : Reweighting) :
    (reweight r K).totalMap ⋙ (forgetWeights K).totalMap = (forgetWeights K).totalMap := by
  rw [reweight_then, Reweighting.over_collapse]

variable (k : ℝ) (h : 0 < k)

lemma weightAt_scale (s : EnumeratedSiteFamily M P) (n) :
    weightAt (s.reweighting (.scale k h)) n = k * weightAt s n := by
  by_cases v : n < s.n
  · rw [weightAt_fin (s.reweighting (.scale k h)) ⟨n, v⟩, weightAt_fin s ⟨n, v⟩]; rfl
  simp [weightAt, EnumeratedSiteFamily.reweighting, v]

lemma forgetWeights_scale :
    (reweight (.scale k h) K).totalMap ⋙ forgetOnContexts K =
      forgetOnContexts K ⋙ WeightedSites.scaledMap _ false k := by
  apply forgetWeights_ext
  · change ((reweight (.scale k h) K).totalMap ⋙ (forgetWeights K).totalMap) ⋙
      (includeSites _).totalMap =
      (forgetWeights K).totalMap ⋙ (includeSites _).totalMap
    rw [reduceHom_forgetWeights]
  · intro x
    have p := heq_of_eq (funext fun i => funext (weightAt_scale k h (x.fiber.color i).interior))
    exact p

lemma forgetWeights_dark (x : SiteLists K)
    (d : ∀ i, SiteHasNoPorts (((includeSite K).totalMap.obj x).fiber.color i)) :
    ((forgetOnContexts K).obj x).Portless :=
  fun i => ((x.fiber.color i).interior.count x.base.unop.point).trans (d i _)

end Realization

end

end OAI.Geometry.Skein.WeightedTangle
