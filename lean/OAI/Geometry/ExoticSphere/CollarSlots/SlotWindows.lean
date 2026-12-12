import OAI.Geometry.ExoticSphere.CollarSlots.CompatiblePlacements
import OAI.Geometry.Manifold.Collars.DisjointUnions
import OAI.Geometry.Skein.Collar.PlacementClasses

/-!
Each slot has a torus window whose chart extends across the vacuum.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CollarSlots

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Incidence
open Decomposition SlotAction

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}

open Skein.Collar hiding ActivePlacement
open Skein.FramedFamily
open Skein.EnhancedSewing (PhaseMode)

def collarProfile (c : Color) (s : Slot) : Manifold.Collars.IncreasingDiffeo :=
  if c = .band then .refl else
    (Manifold.Collars.IncreasingDiffeo.through (show (-1 : ℝ) < 1 by norm_num)
        (depths c s).2.1).choose

lemma tips (c s) :
    collarProfile c s (-1) = left c s ∧ collarProfile c s 1 = right c s := by
  by_cases e : c = .band
  · subst c; exact ⟨rfl, rfl⟩
  rw [collarProfile, ite_eq_right e]
  exact (Manifold.Collars.IncreasingDiffeo.through (show (-1 : ℝ) < 1 by norm_num)
      (depths c s).2.1).choose_spec

abbrev collarHeight (c s) (t : Band) := collarProfile c s t

lemma located (c s t) : collarHeight c s t ∈ openSlot c s :=
  ((collarProfile c s).maps_Ioo (tips c s).1 (tips c s).2 _).mpr t.prop

def sideVertex (s : Slot) (b : Bool) : Seam := if b then hi s else lo s

def cap (b : Bool) : ℝ := if b then collarLength else -collarLength

lemma collarHeight_horizon {c s b} (hs : s ∈ SlotAction.slots c) (a : sideVertex s b ∈ vertices c)
    {l : Filter Band} {f : Band → Band} :
    Tendsto f l (endFilter b) ↔ Tendsto (collarHeight c s ∘ f) l (𝓝 (cap b)) := by
  have aux {y : ℝ} : Tendsto (fun x => (f x).val) l (𝓝 y) ↔
      Tendsto (collarHeight c s ∘ f) l (𝓝 (collarProfile c s y)) := by
    refine ⟨fun h => (collarProfile c s).continuous.continuousAt.tendsto.comp h, ?_⟩

    intro h
    simpa only [comp_def, collarHeight, Manifold.Collars.IncreasingDiffeo.left] using
      (collarProfile c s).symm.continuous.continuousAt.tendsto.comp h
  cases b with
  | false =>
    rw [show cap false = collarProfile c s (-1) from
      ((tips c s).1.trans ((left_root c s).mpr a)).symm,
      ← aux, show endFilter false = atBot from rfl, tendsto_Ioo_atBot, tendsto_nhdsWithin_iff]
    exact and_iff_left (.of_forall fun x => (f x).prop.1)
  | true =>
    rw [show cap true = collarProfile c s 1 from
      ((tips c s).2.trans ((right_root hs).mpr a)).symm,
      ← aux, show endFilter true = atTop from rfl, tendsto_Ioo_atTop, tendsto_nhdsWithin_iff]
    exact and_iff_left (.of_forall fun x => (f x).prop.2)

/-- Disjoint union of tori, one per slot. -/
abbrev boundaryTori (c : Color) : OpenManifold 2 :=
  Manifold.Collars.DisjointUnion.smooth (fun _ :
      SlotAction.slots c => AnnularWords.models.torus.toOpenManifold)

abbrev boundaryPoint {c} (s : SlotAction.slots c) (z : Angles) : (boundaryTori c).X := ⟨s, z⟩

lemma here_boundaryPoint {c} (s : SlotAction.slots c) (z) :
    LocalDiffeoAt AnnularWords.models.torus.toOpenManifold (boundaryTori c) (boundaryPoint s) z :=
  Manifold.Collars.DisjointUnion.localDiffeo (fun _ => AnnularWords.models.torus.toOpenManifold) s z

def anchor (c) (x : (boundaryTori c).X) (b : Bool) : Prop :=
  sideVertex x.1 b ∈ vertices c

namespace SlotAtlas
variable (W : SlotAtlas O)

abbrev frame (c) (x : (boundaryTori c).X × Band) : (chamberSpace O c).X :=
  W.tube c _ x.1.1.prop (x.1.2, collarHeight c x.1.1 x.2)

lemma pointLabel_frame {c} (s : SlotAction.slots c) (z t) :
    W.pointLabel c (W.frame c (boundaryPoint s z, t)) = .tube s z (collarHeight c s t) :=
  W.pointLabel_tube (located ..) z

lemma via_collarProfile {c s z t y} (e : W.pointLabel c y = .tube s z (collarProfile c s t)) :
    ∃ hs ht, W.frame c (boundaryPoint ⟨s, hs⟩ z, ⟨t, ht⟩) = y := by
  have v := W.pointLabel_valid c y
  rw [e] at v
  exact ⟨v.1, ((collarProfile c s).maps_Ioo (tips c s).1 (tips c s).2 _).mp v.2,
    W.pointLabel_inj c ((W.pointLabel_frame ..).trans e.symm)⟩

lemma here_frame (c) (x) :
    LocalDiffeoAt ((boundaryTori c).prod openBand) (chamberSpace O c).toOpenManifold (W.frame c) x := by
  obtain ⟨⟨s, z⟩, t⟩ := x
  apply SmoothStructure.LocalDiffeoAt.cancel_right ((here_boundaryPoint s z).prod
      (localDiffeoAt_id (A := openBand) (x := t)))
  have h :=
    ((Manifold.Orientation.positive_band_val.comp (collarProfile c s).positive).pointwise t).regular
  have h' : LocalDiffeoAt openBand Manifold.Orientation.realLine (collarHeight c s) t := h
  exact LocalDiffeoAt.comp (A := AnnularWords.models.torus.toOpenManifold.prod openBand)
    (B := AnnularWords.models.torus.toOpenManifold.prod Manifold.Orientation.realLine) (C := (chamberSpace O c).toOpenManifold)
    (x := (z, t)) (f := Prod.map id (collarHeight c s))
    (g := W.tube c _ s.prop) (W.tube_pos (located c _ t) z).regular
    ((localDiffeoAt_id (A := AnnularWords.models.torus.toOpenManifold)).prod h')

private def moderate (c : Color) (s : Slot) (d : Half) : Set ℝ :=
  Icc (-1) 1 ∩ ⋂ b, ⋂ (_ : sideVertex s b ∈ vertices c),
    {t | (if b then t else -t) ≤ d.val}

private lemma temperate (c s) (hs : s ∈ SlotAction.slots c) (d) :
    IsCompact (collarProfile c s '' moderate c s d) ∧ collarProfile c s '' moderate c s d ⊆
      full := by
  refine ⟨IsCompact.image ?_ (collarProfile c s).continuous, ?_⟩
  · exact isCompact_Icc.inter_right (isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le (by cases b; exact continuous_id.neg; exact continuous_id)
        continuous_const)
  rintro _ ⟨t, ⟨⟨l, r⟩, h⟩, rfl⟩
  have cap := d.prop.2
  simp only [mem_iInter, mem_ofPred] at h
  constructor
  · rcases (depths c s).1.lt_or_eq with e|e
    · exact lt_of_lt_of_le (e.trans_eq (tips c s).1.symm) ((collarProfile c s).mono l)
    rw [e, ← (tips c s).1]
    apply (collarProfile c s).strict
    have : -t ≤ d := h false ((left_root c s).mp e.symm)
    linarith
  · rcases (depths c s).2.2.lt_or_eq with e|e
    · exact lt_of_le_of_lt ((collarProfile c s).mono r) ((tips c s).2.trans_lt e)
    rw [← e, ← (tips c s).2]
    exact (collarProfile c s).strict (lt_of_le_of_lt (h true ((right_root hs).mp e)) cap)

lemma proper_frame (c) (d) :
    IsClosed (W.frame c '' freeInterior (anchor c) d) := by
  have e : W.frame c '' freeInterior (anchor c) d =
      ⋃ s : SlotAction.slots c, {y | ∃ z w, w ∈ collarProfile c s '' moderate c s d ∧
        W.pointLabel c y = .tube s z w} := by
    ext y
    rw [mem_iUnion]
    constructor

    · rintro ⟨⟨⟨s, z⟩, t⟩, h, rfl⟩
      exact ⟨s, z, _, ⟨t, ⟨Ioo_subset_Icc_self t.prop,
        mem_iInter.mpr fun b => mem_iInter.mpr (h b)⟩, rfl⟩, W.pointLabel_frame ..⟩
    · rintro ⟨s, z, _, ⟨t, ⟨-, h⟩, rfl⟩, e⟩
      obtain ⟨hs, ht, g⟩ := W.via_collarProfile e
      simp only [mem_iInter, mem_ofPred] at h
      exact ⟨(boundaryPoint s z, ⟨t, ht⟩), h, g⟩
  rw [e]
  exact isClosed_iUnion_of_finite fun s =>
    W.closed_lake c s (temperate _ _ s.prop d).1 (temperate _ _ s.prop d).2

def window (c : Color) : CollaredRegion where
  chamber := chamber O c
  surface := boundaryTori c
  slot := W.frame c
  localDiffeo := W.here_frame c
  inj := by
    rintro ⟨⟨s, z⟩, t⟩ ⟨⟨s', z'⟩, t'⟩ e
    have :=
      (W.pointLabel_frame s z t).symm.trans ((congrArg _ e).trans (W.pointLabel_frame s' z' t'))
    injection this with es ez et
    cases Subtype.ext es; cases ez
    cases Subtype.ext ((collarProfile c s).inj et)
    rfl
  anchor := anchor c
  proper := W.proper_frame c
  sep := inferInstanceAs (T2Space (Σ _ : SlotAction.slots c, Angles))

def collarInput (h : PhaseMode) (c : Color) : BoundaryColor h :=
  ⟨W.window c, 0⟩

lemma core_window {c x} :
    x ∈ (W.window c).core ↔ ∃ i y, W.pointLabel c x = .core i y := by
  constructor
  · intro h
    cases e : W.pointLabel c x with
    | core => exact ⟨_,_,rfl⟩
    | tube s _ w =>
      obtain ⟨t, rfl⟩ := (collarProfile c s).onto w
      obtain ⟨_, _, g⟩ := W.via_collarProfile e
      exact (h ⟨_, g⟩).elim
  · rintro ⟨i, y, e⟩ ⟨⟨⟨s, z⟩, t⟩, rfl⟩
    cases e.symm.trans (W.pointLabel_frame s z t)

end SlotAtlas

namespace Admissible
variable {c d : Color} {s r' : Slot} {t : TorusMatrix} {f : ℝ → ℝ}
variable (h : Admissible c d s r' t f)

def through (u : Band) : Band :=
  ⟨(collarProfile d r').symm (f (collarHeight c s u)),
   ((collarProfile d r').maps_Ioo (tips d r').1 (tips d r').2 _).mp
    (by rw [Manifold.Collars.IncreasingDiffeo.right]; exact h.maps (located ..))⟩

def slide : BandEmbedding where
  mapBand := h.through
  localDiffeo := localDiffeo_interval openBand.atlas h.through <|
    ((Manifold.Orientation.positive_band_val.regular.comp (collarProfile c s).positive.regular).comp h.compatible.reg).comp
      (collarProfile d r').symm.positive.regular
  rev := rev t
  strict := by
    rcases det_sign t with e|e
    · rw [ite_eq_right (by simp [rev, e])]
      exact fun _ _ l => (collarProfile d r').symm.strict
        (h.compatible.mono e ((collarProfile c s).strict l))
    · rw [ite_eq_left (by simp [rev, e])]
      exact fun _ _ l => (collarProfile d r').symm.strict
        (h.compatible.anti e ((collarProfile c s).strict l))

lemma collarHeight_slide (u) :
    collarHeight d r' (h.slide.mapBand u) = f (collarHeight c s u) :=
  Manifold.Collars.IncreasingDiffeo.right ..

lemma germ {b} (a : sideVertex s b ∈ vertices c) :
    sideVertex r' b ∈ vertices d ∧
      collarHeight d r' ∘ h.slide.mapBand =ᶠ[endFilter b] collarHeight c s := by
  have atCap : Tendsto (collarHeight c s) (endFilter b) (𝓝 (cap b)) :=
    (collarHeight_horizon h.src a).mp tendsto_id

  obtain ⟨a', e⟩ : sideVertex r' b ∈ vertices d ∧ f =ᶠ[𝓝 (cap b)] id := by
    cases b
    · exact h.left a
    · exact h.right a
  exact ⟨a', (atCap.eventually e).mono fun u e => (h.collarHeight_slide u).trans e⟩

lemma end_ok {b} (a : sideVertex s b ∈ vertices c) :
    sideVertex r' (h.slide.activePlacement b) ∈ vertices d ∧
      Tendsto h.slide.mapBand (endFilter b) (endFilter (h.slide.activePlacement b)) := by
  obtain ⟨a', e⟩ := h.germ a
  rw [show h.slide.activePlacement b = b from by
    change (rev t ^^ b) = b; rw [(h.fixed_outside_slot (vertices_nonP a)).2, rev_one, Bool.false_xor],
    collarHeight_horizon h.dest a']
  exact ⟨a', ((collarHeight_horizon h.src a).mp tendsto_id).congr' e.symm⟩

lemma same {g} (k : Admissible c d s r' t g) {b}
    (a : sideVertex s b ∈ vertices c) :
    h.slide.mapBand =ᶠ[endFilter b] k.slide.mapBand :=
  ((h.germ a).2.trans (k.germ a).2.symm).mono fun _ e =>
    Subtype.ext ((collarProfile d r').inj e)

end Admissible

end CollarSlots

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace CollarSlots

open Set Function Filter _root_.Topology
open Manifold.Gluing Manifold.Cutting Manifold.TorusGluing
open Incidence
open Decomposition SlotAction

variable {r : HeightSplitting} {p : SeamDecomposition r} {O : WestComplement p}

open Skein.Collar hiding ActivePlacement Leg
open Skein.FramedFamily
open Skein.EnhancedSewing (PhaseMode)

namespace SlotAtlas

open OAI.CategoryTheory.DG (DisjointSupports)

variable {I J : Type} {a : I → Color} {b : Color}

variable {W : SlotAtlas O} {q : SlotOperation a b} {e d : SlotPlacements O q} {f g : HeightMaps I}

structure Route (q : SlotOperation a b) (i : I) (r : SlotAction.slots (a i)) where
  slot : SlotAction.slots b
  turn : TorusMatrix
  mem : (i, turn) ∈ q.slotWord slot
  port_eq : port (a i) slot = r

variable {i : I}

def route (hi : i ∈ q.used) (r : SlotAction.slots (a i)) : Route q i r :=
  let h := q.port_use hi r.prop
  let s := h.choose
  let t := h.choose_spec.choose
  have m := h.choose_spec.choose_spec
  ⟨⟨s, q.dest m.1⟩, t, m.1, m.2⟩

def torusMap (hi : i ∈ q.used) (x : (boundaryTori (a i)).X) : (boundaryTori b).X :=
  boundaryPoint (route hi x.1).slot ((route hi x.1).turn.act x.2)

lemma here_torusMap (hi : i ∈ q.used) (x) :
    LocalDiffeoAt (boundaryTori (a i)) (boundaryTori b) (torusMap hi) x := by
  obtain ⟨r, z⟩ := x
  apply SmoothStructure.LocalDiffeoAt.cancel_right (here_boundaryPoint r z)
  exact LocalDiffeoAt.comp (B := AnnularWords.models.torus.toOpenManifold) (C := boundaryTori b)
    (g := boundaryPoint (route hi r).slot) (f := (route hi r).turn.act) (x := z)
    (here_boundaryPoint (route hi r).slot _) (localDiffeoAt_diffeo (route hi r).turn.diffeomorph _)

lemma RealizesOrderedSlots.tracks_placement (v : W.RealizesOrderedSlots q e f) (hi : i ∈ q.used)
    (r : SlotAction.slots (a i)) :
    W.RealizesSlot (a i) b r (route hi r).slot (route hi r).turn (f i (route hi r).slot) (e i hi) :=
  (route hi r).port_eq ▸ v.realizesSlot (route hi r).mem

def slotPlacementOf (v : W.RealizesOrderedSlots q e f) (hi : i ∈ q.used) :
    Embedding (W.window (a i)) (W.window b) where
  ambient := e i hi
  core {x} hx := by
    obtain ⟨_, _, h⟩ := W.core_window.mp hx
    have : W.OrderedPlacements q e := ⟨_, v⟩
    exact W.core_window.mpr ⟨_, _, this.core hi h⟩
  base := torusMap hi
  localDiffeo := here_torusMap hi
  profile x := (v.tracks_placement hi x.1).admissible.slide
  fin := (finite_range (fun r => (v.tracks_placement hi r).admissible.slide)).subset (by
    rintro _ ⟨⟨_, _⟩, rfl⟩; exact ⟨_, rfl⟩)
  slot := by
    rintro ⟨r, z⟩ u
    apply W.pointLabel_inj b
    refine ((v.tracks_placement hi r).tube (W.pointLabel_frame r z u)).trans ?_
    refine Eq.trans ?_ (W.pointLabel_frame (route hi r).slot ((route hi r).turn.act z)
      ((v.tracks_placement hi r).admissible.slide.mapBand u)).symm
    rw [Admissible.collarHeight_slide]
  anchor x _ := (v.tracks_placement hi x.1).admissible.end_ok

lemma slotPlacementOf_same (v : W.RealizesOrderedSlots q e f) (u : W.RealizesOrderedSlots q d g)
    (hi : i ∈ q.used) :
    (slotPlacementOf v hi).Equivalent (slotPlacementOf u hi) where
  f := rfl
  core {_} hx := by
    obtain ⟨_, _, h⟩ := W.core_window.mp hx
    apply W.pointLabel_inj b
    exact (OrderedPlacements.core ⟨_, v⟩ hi h).trans (OrderedPlacements.core ⟨_, u⟩ hi h).symm
  rev _ := rfl
  germ x _ h := (v.tracks_placement hi x.1).admissible.same (u.tracks_placement hi x.1).admissible h

lemma collarHeight_center (v : W.RealizesOrderedSlots q e f) (hi : i ∈ q.used)
    (x : (boundaryTori (a i)).X) (s : Slot) (h : (route hi x.1).slot.val = s) :
    collarHeight b s ((slotPlacementOf v hi).height x) =
      f i s (collarHeight (a i) (port (a i) s) 0) := by
  subst s
  rw [(route hi x.1).port_eq]
  exact (v.tracks_placement hi x.1).admissible.collarHeight_slide 0

lemma slotPlacementOf_align (v : W.RealizesOrderedSlots q e f) (u : W.RealizesOrderedSlots q d g)
    {j}
    (hi : i ∈ q.used) (hj : j ∈ q.used) :
    Align (slotPlacementOf v hi) (slotPlacementOf u hi) (slotPlacementOf v hj)
      (slotPlacementOf u hj) := by
  intro x y h
  let s := (route hi x.1).slot.val
  have h' : (route hj y.1).slot.val = s :=
    congrArg (fun z : (boundaryTori b).X => z.1.val) h.symm

  have m : StrictMono (collarHeight b s) := fun _ _ lt => (collarProfile b s).strict lt
  rw [← m.lt_iff_lt, collarHeight_center v hi x s rfl, collarHeight_center v hj y s h',
    ← m.lt_iff_lt (a := (slotPlacementOf u hi).height x), collarHeight_center u hi x s rfl, collarHeight_center u hj y s h']
  by_cases ne : i = j
  · rw [ne]; exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  have hy : (j, (route hj y.1).turn) ∈ q.slotWord s := h' ▸ (route hj y.1).mem
  rcases order_or (route hi x.1).mem hy (mt (congrArg Prod.fst) ne) with lt|gt
  · exact iff_of_true (lt (v.order s) _ (located ..) _ (located ..))
      (lt (u.order s) _ (located ..) _ (located ..))
  · exact iff_of_false (gt (v.order s) _ (located ..) _ (located ..)).not_gt
      (gt (u.order s) _ (located ..) _ (located ..)).not_gt

def insertionOf (h : PhaseMode) (v : W.RealizesOrderedSlots q e f) :
    Placement (W.collarInput h ∘ a) (W.collarInput h b) where
  used := q.used
  active := {
    embeddings := fun i => slotPlacementOf v i.prop
    disjoint_ranges := fun _ _ ne => OrderedPlacements.disjoint ⟨_, v⟩ (mt Subtype.ext ne) _ _
    flow := by
      intro y i s j t k
      apply Eq.trans (b := 0)
      · cases i
        · rfl
        · exact send_zero _
      cases j
      · rfl
      · exact (send_zero _).symm
  }

lemma insertionOf_same (h : PhaseMode) (v : W.RealizesOrderedSlots q e f)
    (u : W.RealizesOrderedSlots q d g) :
    (insertionOf h v).Equivalent (insertionOf h u) where
  used := rfl
  leg _ hi _ := slotPlacementOf_same v u hi
  align _ hi _ _ hj _ := slotPlacementOf_align v u hi hj

/-- To compare erasures to exact placement meanings, choose this layout as representative. -/
def OrderedPlacements.insertion (r : W.OrderedPlacements q e) (h : PhaseMode) :=
  insertionOf h r.choose_spec

lemma OrderedPlacements.insertion_eq (r : W.OrderedPlacements q e) (h)
    (t : Placement (W.collarInput h ∘ a) (W.collarInput h b)) (us : t.used = q.used)
    (law : ∀ i hi hi', (t.leg (i := i) hi).ambient = e i hi') :
    r.insertion h = t :=
  (Placement.ext (u := r.insertion h) us (fun i hi hi' =>
    Embedding.ext (congrArg Manifold.Collars.OrientedEmbedding.f (law i hi hi')))).symm

variable [Finite I]

def operation (W : SlotAtlas O) (h : PhaseMode) (q : SlotOperation a b) :
    PlacementClass (W.collarInput h ∘ a) (W.collarInput h b) :=
  ((W.exists_orderedPlacements q).choose_spec.insertion h).erase

lemma used_operation (W : SlotAtlas O) (h : PhaseMode) (q : SlotOperation a b) :
    (operation W h q).used = q.used := Placement.used_erase _

lemma OrderedPlacements.erase_insertion (r : W.OrderedPlacements q e) (h) :
    (r.insertion h).erase = W.operation h q :=
  (insertionOf_same h _ _).erase_eq

lemma operation_eq (q : SlotOperation a b) {h}
    (t : Placement (W.collarInput h ∘ a) (W.collarInput h b)) (us : t.used = q.used)
    (r : W.OrderedPlacements q (fun i hi => (t.leg (i := i) (us.symm ▸ hi)).ambient)) :
    W.operation h q = t.erase := by
  rw [← r.erase_insertion, r.insertion_eq h t us (fun _ _ _ => rfl)]

lemma operation_var (W : SlotAtlas O) (h : PhaseMode) (a : I → Color) (i) :
    operation W h (.var a i) = PlacementClass.var (W.collarInput h ∘ a) i := by
  rw [← Placement.erase_var]
  exact operation_eq _ _ ((SlotOperation.used_var ..).symm)
    (W.orderedPlacements_var a i fun _ => rfl)

lemma operation_sub (W : SlotAtlas O) (h : PhaseMode) [Finite J] (q : SlotOperation a b)
    {z : J → Color} (f : ∀ i, SlotOperation z (a i)) (hf) (k) :
    operation W h (q.sub f hf) =
      (operation W h q).sub (fun i => operation W h (f i)) k := by
  unfold operation
  rw [← Placement.erase_sub _ _ hf]
  apply operation_eq _ _ ?us
  case us =>
    rw [Placement.used_sub, SlotOperation.used_sub]; rfl
  apply OrderedPlacements.sub (W.exists_orderedPlacements q).choose_spec
    (fun i => (W.exists_orderedPlacements (f i)).choose_spec)
  intro i j hi hj
  rw [Placement.leg_sub _ _ _ hi hj]
  rfl

def rename (W : SlotAtlas O) (h : PhaseMode) : OAI.CategoryTheory.DG.SubstitutionMap (W.collarInput h) where
  term := W.operation h
  support := W.used_operation h
  variable_eq x := W.operation_var h x.color
  substitution q f hf k := W.operation_sub h q f hf k

end SlotAtlas
end CollarSlots

end

end OAI.Geometry.ExoticSphere
