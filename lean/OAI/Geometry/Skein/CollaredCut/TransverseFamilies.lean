import OAI.CategoryTheory.DG.SimplexTest
import OAI.Geometry.Skein.CollaredCut.LocalTests
import OAI.Geometry.Skein.CollaredCut.Straightening
import OAI.Geometry.Skein.FramedDisk.Shrinking
import OAI.Geometry.Skein.SpatialAlgebra.CoveringPlacements

/-!
Collar reparametrization deforms families of operations to ones admitting transverse cuts, while
preserving straightness at specified levels.
-/

namespace OAI.Geometry.Skein.CollaredCut

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting
open EnhancedSewing FramedFamily PhasedTangle
open _root_.CategoryTheory SpatialAlgebra OAI.CategoryTheory.DG OAI.Topology.PrismDescent Opposite
open Set Function Filter _root_.Topology
variable {h : PhaseMode} {P Q : Topology.Prism}

abbrev inputs (a : DiskTest h) (P : Topology.Prism) (i : Fin a.n) :=
  constantFamily P (a.signature i)

abbrev inputFamily (a : DiskTest h) (P : Topology.Prism) (i : Fin a.n) :
    ObjectFamily (inputs a P i) :=
  constantFamilyObjectFamily P (a.fill i)

structure FullOperation (G : CutCollar h) (a : DiskTest h) (P : Topology.Prism) where
  operation : Operation (inputs a P) (G.target P)
  full (i : Fin a.n) : i ∈ operation.used

namespace FullOperation
variable {G : CutCollar h} {a : DiskTest h}

lemma ext {x y : FullOperation G a P} (e : x.operation = y.operation) : x = y := by
  cases x; cases y; cases e; rfl

variable (x : FullOperation G a P)

abbrev sample : ObjectFamily (G.target P) := x.operation.evaluate (inputFamily a P)

abbrev field (p : P) := (x.sample.get p).field

abbrev slot (p : P) (i : Fin a.n) := x.operation.placement p (x.full i)

lemma by_seed {x y : FullOperation G a P} (s : ∀ p, x.field p = y.field p)
    (e : ∀ p i, x.slot p i = y.slot p i) :
    x = y :=
  ext (Operation.ext_seed (inputFamily a P)
    (Set.ext fun i => ⟨fun _ => y.full i, fun _ => x.full i⟩)
    (ObjectFamily.ext fun p => DecoratedTangle.ext (s p))
    (fun i _ _ p => e p i))

def pull (r : Q ⟶ P) : FullOperation G a Q :=
  ⟨x.operation.pull r, x.full⟩

lemma field_pull (r : Q ⟶ P) (q : Q) :
    (x.pull r).field q = x.field (r q) := rfl

def plots (G : CutCollar h) (a : DiskTest h) : Plots where
  obj p := FullOperation G a p.unop
  map r := ↾fun x => x.pull r.unop
  map_id _ := rfl
  map_comp _ _ := rfl

def Avoids (t : Band) :=
  ∀ p y, G.band (y, t) ∉ x.operation.supportRegion p

/-- Uniform open tube around t avoids the slots. -/
def Gap (t : Band) :=
  ∀ᶠ r in 𝓝 t, x.Avoids r

def Transverse (t : Band) :=
  ∀ p, G.TransverseToSlice (x.field p) t

def Straight (t : Band) :=
  ∃ l : G.LabelFamily P, G.ConstantNear x.field t l.pointLabel

variable {x} {t : Band}

lemma Avoids.pull (h : x.Avoids t) (r : Q ⟶ P) : (x.pull r).Avoids t :=
  fun q => h (r q)

lemma Gap.pull (h : x.Gap t) (r : Q ⟶ P) : (x.pull r).Gap t :=
  h.mono fun _ hi => hi.pull r

lemma Transverse.pull (h : x.Transverse t) (r : Q ⟶ P) : (x.pull r).Transverse t :=
  fun q => h (r q)

lemma Straight.pull (h : x.Straight t) (r : Q ⟶ P) : (x.pull r).Straight t :=
  let ⟨l, h⟩ := h
  ⟨l.pull r, h.pre r⟩

lemma Gap.avoids (h : x.Gap t) : x.Avoids t := h.self_of_nhds

lemma Straight.transverse (h : x.Straight t) : x.Transverse t :=
  let ⟨_, k⟩ := h
  k.transverseToSlice

variable (G a)

def straightAvoidance : LevelTest (plots G a) where
  ok t {_} x := Avoids x t ∧ Straight x t
  map {_ _} r {_ _} h := ⟨h.1.pull r, h.2.pull r⟩

def straightGap : LevelTest (plots G a) where
  ok t {_} x := Gap x t ∧ Straight x t
  map {_ _} r {_ _} h := ⟨h.1.pull r, h.2.pull r⟩

def transverseGap : LevelTest (plots G a) where
  ok t {_} x := Gap x t ∧ Transverse x t
  map {_ _} r {_ _} h := ⟨h.1.pull r, h.2.pull r⟩

end FullOperation

namespace LevelTest
variable {X : Plots} {A B : LevelTest X}

def Implies (A B : LevelTest X) :=
  ∀ {t P} {x : X.obj (op P)}, A.ok t x → B.ok t x

def Implies.into (h : Implies A B) (S : Set Band) :
    A.testedPlots S ⟶ B.testedPlots S where
  app _ := ↾fun x => ⟨x.val, fun _ ht => h (x.prop _ ht)⟩
  naturality _ _ _ := rfl

structure Slide (A B : LevelTest X) (S : Set Band) {ι : Type}
    (P : ι → Topology.Prism) (x : ∀ i, X.obj (op (P i))) where
  T : Topology.Prism
  s : T
  t : T
  deform (i) : X.obj (op ((P i).prod T))
  natural (i j : ι) (r : P i ⟶ P j) : X.map r.op (x j) = x i →
    X.map (Topology.Prism.prodMap r (𝟙 T)).op (deform j) = deform i
  start (i) : X.map (Topology.Prism.onLeft _ s).op (deform i) = x i
  finish (i) : A.PassesAll S (X.map (Topology.Prism.onLeft _ t).op (deform i))
  keep (i) : A.PassesAll S (x i) → A.PassesAll S (deform i)
  preservesTests (i) : B.PassesAll S (deform i)

def Slides (A B : LevelTest X) :=
  ∀ S : Set Band, S.Finite → ∀ {ι : Type} [Finite ι] (P : ι → Topology.Prism)
    (x : ∀ i, X.obj (op (P i))), (∀ i, B.PassesAll S (x i)) →
      Nonempty (Slide A B S P x)

lemma Slides.testedPlots [Descent] (k : Slides A B) (h : Implies A B)
    (S : Set Band) (hs : S.Finite) :
    Resolves (h.into S) := by
  apply Descent.shrinking
  · intro P a b e
    have v := congrArg Subtype.val e
    exact Subtype.ext v
  intro ι _ P y
  obtain ⟨w⟩ := k S hs P (fun i => (y i).val) (fun i => (y i).prop)
  exact ⟨{
    T := w.T
    s := w.s
    t := w.t
    deform i := ⟨w.deform i, w.preservesTests i⟩
    natural i j r e := Subtype.ext (w.natural i j r (congrArg Subtype.val e))
    start i := Subtype.ext (w.start i)
    finish i := ⟨⟨_, w.finish i⟩, rfl⟩
    keep := by
      rintro i ⟨x, d⟩
      have p : A.PassesAll S (y i).val := by rw [← d]; exact x.prop
      exact ⟨⟨_, w.keep i p⟩, rfl⟩
  }⟩

def MatchesCutScale (A : LevelTest X) :=
  DiscreteHocolimEquiv (Y := X) (paramProj CutScale) (A.aug CutScale.finiteLevelSets)

lemma Slides.iff [Descent] (k : Slides A B) (h : Implies A B) :
    A.MatchesCutScale ↔ B.MatchesCutScale := by
  let f : A.testDiagram CutScale.finiteLevelSets ⟶ B.testDiagram CutScale.finiteLevelSets :=
    { app := fun i => (h.into (CutScale.finiteLevelSets.set i.1)).app i.2
      naturality := fun _ _ _ => rfl }
  have e : Resolves f := .rows _ fun s => k.testedPlots h _ (CutScale.finiteLevelSets.fin s)
  exact DiscreteHocolimEquiv.pre_iff (Y := X) (f := B.aug CutScale.finiteLevelSets) e

end LevelTest

/-! ## Precomposition of inputs -/
namespace FullOperation
open FramedDisk
local instance compact (P : Topology.Prism) : CompactSpace P :=
  isCompact_iff_compactSpace.mp P.cell.compact

abbrev Inputs (a : DiskTest h) (P : Topology.Prism) :=
  ∀ i, SpatialAlgebra.Unary (inputs a P i) (inputs a P i)

variable {G : CutCollar h} {a : DiskTest h}

section
variable (x : FullOperation G a P) (f : Inputs a P)

def pre : FullOperation G a P where
  operation := x.operation.sub (fun i => (f i).atInput _ i) (by
    rintro i j _ ⟨_, rfl⟩ ⟨_, d⟩
    exact d)
  full i := ⟨⟨i, x.full i⟩, (f i).mem_atInput i⟩

lemma slot_pre (p : P) (i) :
    (x.pre f).slot p i = ((f i).embedding p).comp (x.slot p i) := by
  unfold slot pre
  erw [Operation.e_sub _ _ _ (x.full i) ((f i).mem_atInput i)]
  rw [show ((f i).atInput (inputs a P) i).placement p ((f i).mem_atInput i) = _ from
    congrArg Leg.embedding ((f i).leg_atInput i p)]
  rfl

lemma pull_pre (r : Q ⟶ P) :
    (x.pre f).pull r = (x.pull r).pre (fun i => (f i).pull r) := by
  exact by_seed (fun _ => rfl) (fun _ _ => rfl)

lemma pre_id :
    x.pre (fun _ => .id _) = x :=
  by_seed (fun _ => rfl) (fun p i => by rw [slot_pre]; rfl)

variable {x} {t : Band}

lemma Avoids.pre (h : x.Avoids t) : (x.pre f).Avoids t :=
  fun p y e => h p y (x.operation.sub_supportRegion _ _ p e)

lemma Gap.pre (h : x.Gap t) : (x.pre f).Gap t :=
  h.mono fun _ d => d.pre _

variable (x) in
lemma field_pre_out (p : P) :
    EqOn ((x.pre f).field p) (x.field p) (x.operation.supportRegion p)ᶜ :=
  (x.operation.op p).insert_eq_off _ _

lemma Transverse.pre (k : x.Transverse t) (h : x.Avoids t) :
    (x.pre f).Transverse t := by
  intro p y
  have e : (x.pre f).field p (G.sliceMap t y) = x.field p (G.sliceMap t y) :=
    x.field_pre_out f p (h p y)
  have d := k p y
  unfold CutCollar.TransverseAt at *
  rw [show G.slice t ((x.pre f).field p) y = _ from gaugePull_mono e]
  intro m
  apply d
  change ((x.pre f).field p (G.sliceMap t y)).frame ≠ 0 at m
  rwa [e] at m

lemma slot_ct (x : FullOperation G a P) (i) :
    Continuous (fun z : P × Interior => (x.slot z.1 i).f z.2) :=
  DiskDensity.place_ct (x.operation.placePP _)

lemma Avoids.band_compact (h : x.Avoids t) (i) {K : Set Interior} (k : IsCompact K) :
    ∀ᶠ r in 𝓝 t, ∀ p y, G.band (y, r) ∉ (x.slot p i).f '' K := by
  have hy := G.band_avoids ((isCompact_univ.prod k).image (x.slot_ct i)) (t := t)
    (fun y => by
      rintro ⟨⟨p, z⟩, -, e⟩
      exact h p y (x.operation.supportRegion_range (x.full i) p ⟨z, e⟩))
  refine hy.mono ?_
  rintro r hr p y ⟨z, hz, e⟩
  exact hr y ⟨(p, z), ⟨trivial, hz⟩, e⟩

lemma Avoids.pre_gap (h : x.Avoids t)
    (k : ∀ i, ∃ K, IsCompact K ∧ ∀ p, range ((f i).embedding p).f ⊆ K) :
    (x.pre f).Gap t := by
  choose K k s using k
  refine (eventually_all.mpr fun i => h.band_compact i (k i)).mono ?_
  intro r hr p y m
  obtain ⟨⟨i, _⟩, z, e⟩ := mem_iUnion.mp m
  change ((x.pre f).slot p i).f z = _ at e
  rw [slot_pre] at e
  exact hr i p y ⟨_, s i p (mem_range_self z), e⟩

/-- Uniformly on the slot the changed sample agrees off compact, by testing on the input. -/
lemma pre_slot_tail (x : FullOperation G a P) (i) :
    ∀ᶠ z in cocompact Interior, ∀ p,
      (x.pre f).field p ((x.slot p i).f z) = x.field p ((x.slot p i).f z) := by
  let n := inputFamily a P
  let n' := fun j => (f j).apply (n j)
  refine ((UniformEnds.piecewiseSmooth (n' i).pp).agree (UniformEnds.piecewiseSmooth (n i).pp)).mono
    ?_
  intro z hz p
  refine (gaugePull_cancel (g := x.operation.phase p (x.full i))
      (place_here (x.slot p i) z).bij.2).mp ?_
  exact (congrFun (x.operation.evaluate_read n' (x.full i) p) z).trans
    ((hz p).trans (congrFun (x.operation.evaluate_read n (x.full i) p) z).symm)

lemma Straight.pre (mh : x.Straight t) (h : x.Avoids t) :
    (x.pre f).Straight t := by
  obtain ⟨l, mh⟩ := mh
  choose K k d using fun i => mem_cocompact.mp (pre_slot_tail f x i)
  refine ⟨l, (mh.and (eventually_all.mpr fun i => h.band_compact i (k i))).mono ?_⟩
  intro r hr p y
  refine (gaugePull_mono ?_).trans (hr.1 p y)
  by_cases m : G.band (y, r) ∈ x.operation.supportRegion p
  · obtain ⟨⟨i, _⟩, z, e⟩ := mem_iUnion.mp m
    rw [← e]
    exact d i (fun hz => hr.2 i p y ⟨z, hz, e⟩) p
  · exact x.field_pre_out f p m

end

open OAI.Topology.Prism (interval piecewiseLinear fst snd onLeft left right)

abbrev ShrinkHomotopies (a : DiskTest h) := ∀ i, ShrinkHomotopy (a.signature i)

def chooseShrinks (tips : HasShrinkHomotopies) (a : DiskTest h) : ShrinkHomotopies a :=
  fun i => Classical.choice (tips h _ ⟨a.fill i⟩)

variable (w : ShrinkHomotopies a) (n : ℕ)

def power (r : P ⟶ interval) : Inputs a P :=
  fun i => plainOperationFamily (fun p => iterateUnary ((w i).op (r p)) n)
    ((iterateUnary_plotSmooth (w i).plotSmooth n).reindex (piecewiseLinear r))

lemma power_start :
    power w n (OAI.Topology.Prism.const P 0) = fun _ => .id _ := by
  funext i
  refine OperationFamily.ext (fun _ => ?_) rfl
  change iterateUnary ((w i).op 0) n = _
  rw [(w i).start, iterateUnary_id]
  rfl

def shrinkInputs (x : FullOperation G a P) : FullOperation G a (P.prod interval) :=
  (x.pull (fst _ _)).pre (power w n (snd _ _))

lemma shrinkInputs_natural (x : FullOperation G a P) (r : Q ⟶ P) :
    (shrinkInputs w n x).pull (OAI.Topology.Prism.prodMap r (𝟙 _)) = shrinkInputs w n (x.pull r) :=
  pull_pre _ _ _

lemma shrinkInputs_at (x : FullOperation G a P) (t : interval) :
    (shrinkInputs w n x).pull (onLeft _ t) =
      x.pre (power w n (OAI.Topology.Prism.const P t)) :=
  pull_pre _ _ _

lemma shrinkInputs_start (x : FullOperation G a P) :
    (shrinkInputs w n x).pull (onLeft _ 0) = x := by
  rw [shrinkInputs_at, power_start, pre_id]

lemma shrinkInputs_straightAvoidance {x : FullOperation G a P} {t}
    (e : (straightAvoidance G a).ok t x) :
    (straightAvoidance G a).ok t (shrinkInputs w n x) :=
  ⟨(e.1.pull _).pre _, (e.2.pull _).pre _ (e.1.pull _)⟩

lemma shrinkInputs_straightGap {x : FullOperation G a P} {t} (e : (straightGap G a).ok t x) :
    (straightGap G a).ok t (shrinkInputs w n x) :=
  ⟨(e.1.pull _).pre _, (e.2.pull _).pre _ (e.1.avoids.pull _)⟩

lemma shrinkInputs_transverseGap {x : FullOperation G a P} {t} (e : (transverseGap G a).ok t x) :
    (transverseGap G a).ok t (shrinkInputs w n x) :=
  ⟨(e.1.pull _).pre _, (e.2.pull _).pre _ (e.1.avoids.pull _)⟩

lemma shrinkInputs_finish_straightGap {x : FullOperation G a P} {t}
    (e : (straightAvoidance G a).ok t x) :
    (straightGap G a).ok t ((shrinkInputs w 1 x).pull (onLeft _ 1)) := by
  rw [shrinkInputs_at]
  refine ⟨e.1.pre_gap _ (fun i => ?_), e.2.pre _ e.1⟩
  refine ⟨_, inner_compact (by norm_num : (1/2 : ℝ)^1 < 1), fun p z hz => ?_⟩
  exact le_of_lt (a := ‖coords z‖) (b := (1/2)^1) ((w i).pow_small 1 hz)

lemma less_straightAvoidance : (straightGap G a).Implies (straightAvoidance G a) :=
  fun d => ⟨d.1.avoids, d.2⟩

lemma less_transverseGap : (straightGap G a).Implies (transverseGap G a) :=
  fun d => ⟨d.1, d.2.transverse⟩

include w in
lemma slides_straightAvoidance : (straightGap G a).Slides (straightAvoidance G a) := by
  intro S _ ι _ R x k
  exact ⟨{
    T := interval
    s := 0
    t := 1
    deform i := shrinkInputs w 1 (x i)
    natural i j r e := (shrinkInputs_natural w 1 (x j) r).trans (congrArg _ e)
    start i := shrinkInputs_start w 1 (x i)
    finish i := fun _ h => shrinkInputs_finish_straightGap w (k i _ h)
    keep _ m := fun _ h => shrinkInputs_straightGap w 1 (m _ h)
    preservesTests i := fun _ h => shrinkInputs_straightAvoidance w 1 (k i _ h)
  }⟩

/-! ## Resolution with open tubes and transverse levels -/

def shrinkDeformation : (transverseGap G a).Deformation where
  T := interval
  s := 0
  t := 1
  deform := shrinkInputs w n
  natural r x := shrinkInputs_natural w n x r
  start x := shrinkInputs_start w n x
  keep hx := shrinkInputs_transverseGap w n hx

/-- Around the slot centers choose one level missing all, with a closed vertical neighborhood. -/
lemma away_centers (x : FullOperation G a P) (p : P) :
    ∃ u v : Band, u < v ∧
      ∀ i, (x.slot p i).f center ∉ G.band '' (Prod.snd ⁻¹' Icc u v) := by
  let K := range (fun i => (x.slot p i).f center)
  have k : K.Finite := finite_range _
  have fin : (Prod.snd '' (G.band ⁻¹' K)).Finite :=
    (k.preimage G.inj.injOn).image _
  obtain ⟨t, b⟩ := fin.bddAbove
  obtain ⟨u, hu⟩ := exists_gt t
  obtain ⟨v, hv⟩ := exists_gt u
  refine ⟨u, v, hv, ?_⟩
  rintro i ⟨z, hz, e⟩
  exact (hu.trans_le hz.1).not_ge (b (mem_image_of_mem _ (show G.band z ∈ K from ⟨i, e.symm⟩)))

/-- Some locally clear vertical tube. -/
def LocalGap (x : FullOperation G a P) (p : P) :=
  ∃ u v : Band, u < v ∧
    ∀ᶠ q in 𝓝 p, ∀ r ∈ Ioo u v, ∀ y, G.band (y, r) ∉ x.operation.supportRegion q

lemma LocalGap.locallyPasses {x : FullOperation G a P} (s : ∀ p, x.LocalGap p) :
    (transverseGap G a).LocallyPasses univ x := by
  intro p
  obtain ⟨u, v, h, qn⟩ := s p
  obtain ⟨r, hr, hr'⟩ := exists_between h
  obtain ⟨t, k, ht⟩ := ((G.transverseToSlice_often (x.sample.get p) r).and_eventually
    (Ioo_mem_nhds hr hr')).exists
  have tr : ∀ᶠ q in 𝓝 p, G.TransverseToSlice (x.field q) t :=
    (continuous_id.prodMk continuous_const).continuousAt.eventually
      (G.transverseToSlice_piecewiseSmooth x.sample.pp (p, t) k)
  obtain ⟨V, m, o, pv⟩ := mem_nhds_iff.mp (qn.and tr)
  refine ⟨V, o, pv, fun Q b l => ?_⟩
  refine ⟨t, trivial, ?_, fun z => (m (l (mem_range_self z))).2⟩
  exact mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun s hs z =>
    (m (l (mem_range_self z))).1 s hs

lemma at_shrinkDeformation (x : FullOperation G a P) (p : P) :
    ∃ V : Set P, IsOpen V ∧ p ∈ V ∧
      ∀ᶠ m in atTop, ∀ q ∈ V, LocalGap ((shrinkDeformation w m).finish x) q := by
  obtain ⟨u, v, h, e⟩ := away_centers x p
  let K := G.band '' (Prod.snd ⁻¹' Icc u v)
  have l : ∀ᶠ z in 𝓝 (p, FramedDisk.center), ∀ i, (x.slot z.1 i).f z.2 ∉ K :=
    eventually_all.mpr fun i =>
      ((x.slot_ct i).continuousAt (x := (p, FramedDisk.center))).eventually
        ((G.proper u v).isOpen_compl.eventually_mem (e i))
  rw [nhds_prod_eq] at l
  obtain ⟨A, hA, B, hB, m⟩ := mem_prod_iff.mp l
  obtain ⟨V, j, o, pv⟩ := mem_nhds_iff.mp hA
  refine ⟨V, o, pv, (eventually_all.mpr fun i => (w i).small hB).mono ?_⟩
  intro n hn q qv
  change LocalGap ((shrinkInputs w n x).pull (onLeft _ 1)) q
  rw [shrinkInputs_at]
  refine ⟨u, v, h, (o.eventually_mem qv).mono ?_⟩
  intro z zv r hr y g
  obtain ⟨⟨i, _⟩, d, eq⟩ := mem_iUnion.mp g
  change ((x.pre (power w n (OAI.Topology.Prism.const _ 1))).slot z i).f d = _ at eq
  rw [slot_pre] at eq
  exact m (show (z, _) ∈ A ×ˢ B from ⟨j zv, hn i (mem_range_self d)⟩) i
    ⟨(y, r), Ioo_subset_Icc_self hr, eq.symm⟩

include w in
lemma transverseGap_matches [Descent] : (transverseGap G a).MatchesCutScale := by
  apply LevelTest.resolve
  apply LevelTest.shrinks _ (L := atTop) (shrinkDeformation w)
  intro R x
  choose V o j e using at_shrinkDeformation w x
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover V o
    (fun p _ => mem_iUnion.mpr ⟨p, j p⟩)
  refine (eventually_all.mpr (fun p : S => e p)).mono ?_
  intro n hn
  apply LocalGap.locallyPasses
  intro q
  obtain ⟨p, ps, pv⟩ := mem_iUnion₂.mp (hS (mem_univ q))
  exact hn ⟨p, ps⟩ q pv

end FullOperation

namespace FullOperation
open OAI.Topology.Prism (interval piecewiseLinear fst snd onLeft left right)

variable {G : CutCollar h} {a : DiskTest h} {S : Set Band} (w : Reparametrization S)

private abbrev time (z : (P.prod interval)) : ℝ := z.val.2

private def reparamSample (x : FullOperation G a P)
    (tr : ∀ r ∈ S, x.Transverse r) :
    ObjectFamily (G.target (P.prod interval)) where
  get z := w.act G (time z) (x.sample.get (left z))
    (fun r hr => tr r hr _)
  pp := by
    refine (x.pull (fst P interval)).sample.pp.mono fun p hp ρ hρ => ?_
    refine w.family G (hp ρ hρ) (fun _ _ r hr => tr r hr _) Prod.snd
      (fun j _ => ((smoothAt_self_iff rfl (by simp : Module.finrank ℝ ℝ = 1) (Prod.snd : P.E × ℝ → _) j).mpr
        (Eventually.of_forall fun _ => contDiff_snd.contDiffAt)).smoothGermWithin) ?_
    intro j hj
    have e : time (p.i (ρ j)) = j.2 := congrArg Prod.snd (hρ.fix hj)
    rw [← e]
    rfl

structure Safe (x : FullOperation G a P) : Prop where
  tr : ∀ r ∈ S, x.Transverse r
  still : w.Still {r | x.Avoids r}

private lemma Safe.fixes {x : FullOperation G a P} (s : Safe w x)
    (t : ℝ) (p : P) {z} (hz : z ∈ x.operation.supportRegion p) :
    w.lift G t z = z := by
  by_contra ne
  obtain ⟨y, r, rfl, e⟩ := w.where_change G ne
  exact e (s.still _ _ (fun h => h p y hz))

open Skein TangleCategory in
private def deformedData (x : FullOperation G a P) (s : Safe w x) :=
  (x.pull (fst P Topology.Prism.interval)).operation.alter (inputFamily a _)
    (reparamSample w x s.tr) (by
      intro i hi z
      let p := left z
      let f := (x.slot p i).f
      have eq : w.lift G (time z) ∘ f = f := funext fun u =>
        s.fixes w _ p (x.operation.supportRegion_range hi p (mem_range_self u))
      change pullFrame (Inner diskCylinder) f (pullFrame G.inner (w.lift G (time z))
          (x.field p).frame) = _
      funext u
      refine Eq.trans ((place_here (x.slot p i) u).smoothAt.pullFrame_comp
        (w.lift_smooth G (time z, _)).slice (x.field p).frame) ?_
      change pullFrame (Inner diskCylinder) (w.lift G (time z) ∘ f) (x.field p).frame u = _
      rw [eq]
      exact congrFun (x.operation.evaluate_frame (inputFamily a P) hi p) u)

def reparam (x : FullOperation G a P) (s : Safe w x) :
    FullOperation G a (P.prod Topology.Prism.interval) :=
  ⟨(deformedData w x s).operation, x.full⟩

variable {w} {x : FullOperation G a P} (s : Safe w x)

lemma reparam_field (z) :
    (reparam w x s).field z = w.field G (time z) (x.field (left z)) :=
  congrArg (fun m => (m.get z).field) (deformedData w x s).operation_evaluate

lemma reparam_natural {y : FullOperation G a Q} (t : Safe w y)
    (r : Q ⟶ P) (e : x.pull r = y) :
    (reparam w x s).pull (OAI.Topology.Prism.prodMap r (𝟙 _)) = reparam w y t := by
  subst y
  refine by_seed (fun z => ?_) (fun _ _ => rfl)
  rw [field_pull, reparam_field, reparam_field]
  rfl

lemma reparam_start :
    (reparam w x s).pull (onLeft _ 0) = x := by
  refine by_seed (fun p => ?_) (fun _ _ => rfl)
  rw [field_pull, reparam_field]
  exact w.field_zero G _

lemma Gap.reparamKeep {t} (h : x.Gap t) : (reparam w x s).Gap t :=
  h.pull (fst ..)

lemma Transverse.reparamKeep {t} (h : x.Transverse t) (ht : t ∈ S) :
    (reparam w x s).Transverse t := by
  intro z
  rw [reparam_field]
  apply Reparametrization.crosses
  rw [w.fix _ ht]
  exact h _

lemma Straight.reparamKeep {t} (h : x.Straight t) (ht : t ∈ S) :
    (reparam w x s).Straight t := by
  obtain ⟨l, k⟩ := h.pull (fst P Topology.Prism.interval)
  refine ⟨l, ?_⟩
  rw [funext (reparam_field s)]
  exact w.keep ht k time isCompact_Icc (fun z => z.prop.2)

lemma reparam_flat {t} (ht : t ∈ S) (wf : w.Flat t t) :
    ((reparam w x s).pull (onLeft _ 1)).Straight t := by
  choose d e using fun p => G.exists_pointLabel (x.sample.get p) t (s.tr t ht p)
  refine ⟨⟨d, G.sliceMapsPiecewiseSmooth x.sample.pp t (s.tr t ht) d e⟩, ?_⟩
  rw [show ((reparam w x s).pull (onLeft _ 1)).field = (fun p => w.field G 1 (x.field p))
    from funext fun _ => reparam_field s _]
  exact wf.through (x := x.sample.get) d e

lemma slides_transverseGap : (straightGap G a).Slides (transverseGap G a) := by
  intro T hs ι _ R y k
  let U := {r | ∀ i, Avoids (y i) r}
  obtain ⟨u, flat, still⟩ := Reparametrization.many T hs U
    (fun t ht => eventually_all.mpr (fun i => (k i t ht).1))
  have safe (i) : Safe u (y i) :=
    ⟨fun t h => (k i t h).2, fun v r n => still v r (fun e => n (e i))⟩
  refine ⟨{
    T := Topology.Prism.interval
    s := 0
    t := 1
    deform i := reparam u (y i) (safe i)
    natural i j := reparam_natural (safe j) (safe i)
    start i := reparam_start (safe i)
    finish i t ht := ⟨((k i t ht).1.reparamKeep _).pull _, reparam_flat _ ht (flat t ht)⟩
    keep i m t ht := ⟨(m t ht).1.reparamKeep _, (m t ht).2.reparamKeep _ ht⟩
    preservesTests i t ht := ⟨(k i t ht).1.reparamKeep _, (k i t ht).2.reparamKeep _ ht⟩
  }⟩

/-- Resolution theorem. -/
lemma straightAvoidance_matches [Descent] (tips : FramedDisk.HasShrinkHomotopies) (G : CutCollar h)
    (a : DiskTest h) :
    (straightAvoidance G a).MatchesCutScale :=
  ((slides_straightAvoidance (chooseShrinks tips a)).iff less_straightAvoidance).mp
    ((slides_transverseGap.iff less_transverseGap).mpr (transverseGap_matches
          (chooseShrinks tips a)))

end FullOperation

end

end OAI.Geometry.Skein.CollaredCut
