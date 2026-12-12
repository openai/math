import OAI.Geometry.Manifold.CylinderOrientations
import OAI.Geometry.Skein.BallGerm.LabeledBalls
import OAI.Geometry.Skein.PhasedTangle.Placements

/-!
Cylinder movies have prescribed ends. Placement acts on one movie or a pair, and the idle movie
gives the unary restriction of a paired placement.
-/

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false
section
open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm

variable {h : PhaseMode} {K : BallOperations}
variable {M N T : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N}
  {d : Background h T}
variable {k l : ℕ} {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X} {t : Set Q.X}
variable {B : Bool → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)}

abbrev applyUnary (F : Unary b c) (x : DecoratedTangle b) := F.insert (fun _ => x)

abbrev applyBinary (F : Insertion e c) (x : DecoratedTangle (e false))
    (y : DecoratedTangle (e true)) :=
  F.insert (both x y)

def selfOp (b : Background h M) : Unary b b :=
  Insertion.unit (fun _ => b) ()

theorem wholeSplitter : InputPartition (fun (_ : Unit) (i : Unit) => i) :=
  ⟨by rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩ _; rfl, fun i => ⟨⟨(), i⟩, rfl⟩⟩

def nest (G : Unary c d) (F : Unary b c) : Unary b d :=
  G.subst _ wholeSplitter (fun _ => F)

theorem nest_e (G : Unary c d) (F : Unary b c) :
    (nest G F).placements () = (F.placements ()).comp (G.placements ()) :=
  G.placements_subst _ wholeSplitter (fun _ => F) () ()

theorem nest_g (G : Unary c d) (F : Unary b c) :
    (nest G F).gauges () = (G.gauges () ∘ (F.placements ()).f) * F.gauges () :=
  G.gauges_subst _ wholeSplitter (fun _ => F) () ()

theorem nest_applyUnary (G : Unary c d) (F : Unary b c) (x : DecoratedTangle b) :
    applyUnary (nest G F) x = applyUnary G (applyUnary F x) := rfl

theorem nest_wide
    {b : P.X → Background h M} {c : P.X → Background h N} {d : P.X → Background h T}
    {G : ∀ p, Unary (c p) (d p)} {F : ∀ p, Unary (b p) (c p)}
    (g : InsertionFamilyOn P s G) (f : InsertionFamilyOn P s F) :
    InsertionFamilyOn P s (fun p => nest (G p) (F p)) :=
  g.subst _ wholeSplitter (fun p _ => F p) (fun _ => f)

variable {ι : Type} {L : ι → Manifold.Collars.CollaredPiece 2} {a : ∀ i, Background h (L i)}

theorem slot_raw (F : Insertion a c) (i : ι) (x y : ∀ j, Undecorated (a j))
    (hxy : ∀ j, j ≠ i → x j = y j) :
    EqOn (F.insertRaw x).w (F.insertRaw y).w (range (F.placements i).f)ᶜ := by
  intro z hz
  by_cases h : z ∈ ⋃ j, range (F.placements j).f
  · obtain ⟨j, v, rfl⟩ := mem_iUnion.mp h
    rw [← (place_here (F.placements j) v).cancel, F.pull_insertRaw, F.pull_insertRaw, hxy j]
    rintro rfl; exact hz ⟨_, rfl⟩
  exact F.insertRaw_eq_off x y h

theorem slot_act (F : Insertion a c) (i : ι) (x y : ∀ j, DecoratedTangle (a j))
    (hxy : ∀ j, j ≠ i → x j = y j) :
    EqOn (F.insert x).field (F.insert y).field (range (F.placements i).f)ᶜ := by
  intro z hz
  by_cases h : z ∈ ⋃ j, range (F.placements j).f
  · obtain ⟨j, v, rfl⟩ := mem_iUnion.mp h
    rw [← gaugePull_cancel (g := F.gauges j) (place_here (F.placements j) v).bij.2, F.pull_insert,
        F.pull_insert, hxy j]
    rintro rfl; exact hz ⟨_, rfl⟩
  exact F.insert_eq_off x y h

def slotL (F : Insertion e c) (x : DecoratedTangle (e true)) : Unary (e false) c where
  placements _ := F.placements false
  disjoint_ranges := fun _ _ h => (h rfl).elim
  insertRaw t := F.insertRaw (both (t ()) x.tangle)
  pull_insertRaw t _ := F.pull_insertRaw (both (t ()) x.tangle) false
  insertRaw_eq_off t u := (slot_raw F false _ _ (fun j hj => by cases j; contradiction; rfl)).mono
    (compl_subset_compl.mpr (subset_iUnion (fun (_ : Unit) => range (F.placements false).f) ()))
  gauges _ := F.gauges false
  gaugeOn _ := F.gaugeOn false
  insert t := F.insert (both (t ()) x)
  underlying_insert t := by
    refine (F.underlying_insert _).trans (congrArg F.insertRaw ?_)
    funext i; cases i <;> rfl
  pull_insert t _ := F.pull_insert (both (t ()) x) false
  insert_eq_off t u := (slot_act F false _ _ (fun j hj => by cases j; contradiction; rfl)).mono
    (compl_subset_compl.mpr (subset_iUnion (fun (_ : Unit) => range (F.placements false).f) ()))

theorem slotL_wide {e : P.X → ∀ i, Background h (B i)} {c : P.X → Background h N}
    {F : ∀ p, Insertion (e p) (c p)} {x : ∀ p, DecoratedTangle (e p true)}
    (f : InsertionFamilyOn P s F) (hx : DecoratedTangleFamilyOn P s x) :
    InsertionFamilyOn P s (fun p => slotL (F p) (x p)) where
  dom _ := f.dom false
  cod := f.cod
  smooth _ := f.smooth false
  gauge _ := f.gauge false
  insertRaw_familyOn := by
    intro _ Q _ t r hr kt y hy
    exact f.insertRaw_familyOn hr kt (fun q => both (y q ()) (x (r q)).tangle)
      (fun i => by cases i; exact hy (); exact (hx.reparam hr).undecorated)
  insert_familyOn := by
    intro _ Q _ t r hr kt y hy
    exact f.insert_familyOn hr kt (fun q => both (y q ()) (x (r q)))
      (fun i => by cases i; exact hy (); exact (hx.reparam hr))

def slotR (F : Insertion e c) (x : DecoratedTangle (e false)) : Unary (e true) c where
  placements _ := F.placements true
  disjoint_ranges := fun _ _ h => (h rfl).elim
  insertRaw t := F.insertRaw (both x.tangle (t ()))
  pull_insertRaw t _ := F.pull_insertRaw (both x.tangle (t ())) true
  insertRaw_eq_off t u := (slot_raw F true _ _ (fun j hj => by cases j; rfl; contradiction)).mono
    (compl_subset_compl.mpr (subset_iUnion (fun (_ : Unit) => range (F.placements true).f) ()))
  gauges _ := F.gauges true
  gaugeOn _ := F.gaugeOn true
  insert t := F.insert (both x (t ()))
  underlying_insert t := by
    refine (F.underlying_insert _).trans (congrArg F.insertRaw ?_)
    funext i; cases i <;> rfl
  pull_insert t _ := F.pull_insert (both x (t ())) true
  insert_eq_off t u := (slot_act F true _ _ (fun j hj => by cases j; rfl; contradiction)).mono
    (compl_subset_compl.mpr (subset_iUnion (fun (_ : Unit) => range (F.placements true).f) ()))

theorem slotR_wide {e : P.X → ∀ i, Background h (B i)} {c : P.X → Background h N}
    {F : ∀ p, Insertion (e p) (c p)} {x : ∀ p, DecoratedTangle (e p false)}
    (f : InsertionFamilyOn P s F) (hx : DecoratedTangleFamilyOn P s x) :
    InsertionFamilyOn P s (fun p => slotR (F p) (x p)) where
  dom _ := f.dom true
  cod := f.cod
  smooth _ := f.smooth true
  gauge _ := f.gauge true
  insertRaw_familyOn := by
    intro _ Q _ t r hr kt y hy
    exact f.insertRaw_familyOn hr kt (fun q => both (x (r q)).tangle (y q ()))
      (fun i => by cases i; exact (hx.reparam hr).undecorated; exact hy ())
  insert_familyOn := by
    intro _ Q _ t r hr kt y hy
    exact f.insert_familyOn hr kt (fun q => both (x (r q)) (y q ()))
      (fun i => by cases i; exact (hx.reparam hr); exact hy ())

/-- Cylinder interior. -/
abbrev cylinder (M : Manifold.Collars.CollaredPiece 2) : Manifold.Collars.OrientedManifold 4 where
  toOpenManifold := (Inner M).prod openUnitInterval
  orientation := Manifold.Orientation.withOpenInterval M.inside.orientation
  hausdorff := inferInstanceAs (T2Space (M.inside.X × OpenUnit))
  secondCountable := inferInstanceAs (SecondCountableTopology (M.inside.X × OpenUnit))

abbrev Ambient (M : Manifold.Collars.CollaredPiece 2) := (CylinderMovie.cylinder M).toOpenManifold

abbrev ambientWeight (b : Background h M) (z : (CylinderMovie.cylinder M).X) := b.phases z.1

abbrev still (x : DecoratedTangle b) := gaugePull (Ambient M) Prod.fst 1 x.field

abbrev startFilter : Filter OpenUnit := comap Subtype.val (𝓝 (0 : ℝ))

abbrev endFilter : Filter OpenUnit := comap Subtype.val (𝓝 (1 : ℝ))

lemma eventually_startFilter {p : OpenUnit → Prop} :
    (∀ᶠ t in startFilter, p t) ↔ ∃ a : OpenUnit, ∀ t < a, p t := by
  constructor
  · intro h
    obtain ⟨⟨l, r⟩, ⟨hl, hr⟩, hs⟩ := (nhds_basis_Ioo _).eventually_iff.mp (eventually_comap.mp h)
    obtain ⟨a, ha, hb⟩ := exists_between (lt_min hr zero_lt_one)
    exact ⟨⟨a, ha, (lt_min_iff.mp hb).2⟩, fun t ht => hs
      ⟨hl.trans t.property.1, (show t.val < a from ht).trans (lt_min_iff.mp hb).1⟩ t rfl⟩
  · rintro ⟨a, ha⟩
    exact (tendsto_comap.eventually (gt_mem_nhds a.property.1)).mono (fun t ht => ha t ht)

lemma eventually_endFilter {p : OpenUnit → Prop} :
    (∀ᶠ t in endFilter, p t) ↔ ∃ a : OpenUnit, ∀ t, a < t → p t := by
  constructor
  · intro h
    obtain ⟨⟨l, r⟩, ⟨hl, hr⟩, hs⟩ := (nhds_basis_Ioo _).eventually_iff.mp (eventually_comap.mp h)
    obtain ⟨a, ha, hb⟩ := exists_between (max_lt hl zero_lt_one)
    exact ⟨⟨a, (max_lt_iff.mp ha).2, hb⟩, fun t ht =>
      hs ⟨lt_trans (max_lt_iff.mp ha).1 ht, t.property.2.trans hr⟩ t rfl⟩
  · rintro ⟨a, ha⟩
    exact (tendsto_comap.eventually (lt_mem_nhds a.property.2)).mono (fun t ht => ha t ht)

lemma misses_startFilter {A : Set OpenUnit} (hA : IsCompact A) :
    ∀ᶠ t in startFilter, t ∉ A :=
  let hu := (hA.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds
    (x := 0) (by rintro ⟨t, _, h⟩; exact t.property.1.ne h.symm)
  (tendsto_comap.eventually hu).mono (fun _ ht ha => ht ⟨_, ha, rfl⟩)

lemma misses_endFilter {A : Set OpenUnit} (hA : IsCompact A) :
    ∀ᶠ t in endFilter, t ∉ A :=
  let hu := (hA.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds
    (x := 1) (by rintro ⟨t, _, h⟩; exact t.property.2.ne h)
  (tendsto_comap.eventually hu).mono (fun _ ht ha => ht ⟨_, ha, rfl⟩)

lemma three_ends {X : Type} [TopologicalSpace X] {p : X × OpenUnit → Prop} :
    (∀ᶠ z in cocompact (X × OpenUnit), p z) ↔
      (∀ᶠ t in startFilter, ∀ x, p (x, t)) ∧
      (∀ᶠ t in endFilter, ∀ x, p (x, t)) ∧
      (∀ᶠ x in cocompact X, ∀ t, p (x, t)) := by
  constructor
  · intro h
    obtain ⟨_, hc, hi⟩ := mem_cocompact.mp h
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [misses_startFilter (hc.image continuous_snd)] with t ht x
      exact hi (fun h => ht ⟨_, h, rfl⟩)
    · filter_upwards [misses_endFilter (hc.image continuous_snd)] with t ht x
      exact hi (fun h => ht ⟨_, h, rfl⟩)
    · filter_upwards [(hc.image continuous_fst).compl_mem_cocompact] with x hx t
      exact hi (fun h => hx ⟨_, h, rfl⟩)
  · rintro ⟨h₁, h₂, h₃⟩
    obtain ⟨a, ha⟩ := eventually_startFilter.mp h₁
    obtain ⟨b, hb⟩ := eventually_endFilter.mp h₂
    have hc : IsCompact (Icc a b) := by
      rw [IsEmbedding.subtypeVal.isCompact_iff,
        show Subtype.val '' Icc a b = Icc a.val b.val from ?_]
      · exact isCompact_Icc
      · ext t
        exact ⟨by rintro ⟨_,h,rfl⟩; exact h, fun h =>
          ⟨⟨t, a.property.1.trans_le h.1, lt_of_le_of_lt h.2 b.property.2⟩, h, rfl⟩⟩
    obtain ⟨_, hx, hi⟩ := mem_cocompact.mp h₃
    refine mem_cocompact.mpr ⟨_, hx.prod hc, ?_⟩
    rintro ⟨x, t⟩ hz
    rcases lt_or_ge t a with ht|ht
    · exact ha t ht x
    rcases lt_or_ge b t with hu|hu
    · exact hb t hu x
    exact hi (fun h => hz ⟨h, ht, hu⟩) t

structure EndCondition (x y : DecoratedTangle b) (a : Field (Ambient M)) : Prop where
  initialSlice : ∀ᶠ t in startFilter, ∀ z, a (z, t) = still x (z, t)
  finalSlice : ∀ᶠ t in endFilter, ∀ z, a (z, t) = still y (z, t)
  off : ∀ᶠ z in cocompact M.inside.X, ∀ t, a (z, t) = still x (z, t)

def strip (x y : DecoratedTangle b) : BoundaryCondition h (CylinderMovie.cylinder M) where
  L := ambientWeight b
  base := b.regularBackground.comp continuous_fst.continuousOn (mapsTo_univ ..)
  ends := EndCondition x y
  change {a a'} ha e := by
    obtain ⟨l, r, o⟩ := three_ends.mp e.symm
    exact ⟨(l.and ha.initialSlice).mono (fun _ h z => (h.1 z).trans (h.2 z)),
      (r.and ha.finalSlice).mono (fun _ h z => (h.1 z).trans (h.2 z)),
      (o.and ha.off).mono (fun _ h z => (h.1 z).trans (h.2 z))⟩
  agreeAtInfinity ha hb :=
    three_ends.mpr
      ⟨(ha.initialSlice.and hb.initialSlice).mono (fun _ h z => (h.1 z).trans (h.2 z).symm),
        (ha.finalSlice.and hb.finalSlice).mono (fun _ h z => (h.1 z).trans (h.2 z).symm),
        (ha.off.and hb.off).mono (fun _ h z => (h.1 z).trans (h.2 z).symm)⟩

abbrev Picture (K : BallOperations) (M : Manifold.Collars.CollaredPiece 2) :=
  GermDiagram K (CylinderMovie.cylinder M)

abbrev Movie (K : BallOperations) (x y : DecoratedTangle b) := BallGerm.Generator K (strip x y)

abbrev SkeinModule (K : BallOperations) (x y : DecoratedTangle b) :=
  BallGerm.SkeinModule K (strip x y)

variable {x y z : DecoratedTangle b}

abbrev Movie.endCondition (a : Movie K x y) : EndCondition x y a.val.field := a.property.2

abbrev Movie.admissible (a : Movie K x y) : Admissible h (ambientWeight b) a.val := a.property.1

def boundaryShift (b : Background h M) : Bidegree :=
  (0, ((TangleCategory.support b.boundary.points.w).ncard : ℤ) / 2)

def degree (a : Movie K x y) := a.val.degree + boundaryShift b

abbrev SkeinClass (a : Movie K x y) := (classOf a : CylinderMovie.SkeinModule K x y)

/-- Smooth family of movies. -/
structure PictureFamily (P : OpenManifold k) (s : Set P.X)
    {b : P.X → Background h M} {x y : ∀ p, DecoratedTangle (b p)}
    (a : ∀ p, Movie K (x p) (y p)) : Prop where
  start : DecoratedTangleFamilyOn P s x
  finish : DecoratedTangleFamilyOn P s y
  regularFamily : DiagramFamily h P s (fun p => ambientWeight (b p)) (fun p => (a p).val)
  initialSlice : ∀ᶠ t in startFilter, ∀ p ∈ s, ∀ z, (a p).val.field (z, t) = still (x p) (z, t)
  finalSlice : ∀ᶠ t in endFilter, ∀ p ∈ s, ∀ z, (a p).val.field (z, t) = still (y p) (z, t)
  off : ∀ᶠ z in cocompact M.inside.X, ∀ p ∈ s, ∀ t, (a p).val.field (z, t) = still (x p) (z, t)

abbrev unitIntervalSet : Set ℝ := Icc 0 1

structure ObjectPath (x y : DecoratedTangle b) where
  curve : ℝ → DecoratedTangle b
  start : curve 0 = x
  finish : curve 1 = y
  smoothFamily : DecoratedTangleFamilyOn R unitIntervalSet curve

structure OperationPath (F G : Unary b c) where
  curve : ℝ → Unary b c
  start : curve 0 = F
  finish : curve 1 = G
  smoothFamily : InsertionFamilyOn R unitIntervalSet curve

def ConstantNearEnds {X : Type*} (f : ℝ → X) : Prop :=
  (∀ᶠ t in 𝓝[unitIntervalSet] (0 : ℝ), f t = f 0) ∧ (∀ᶠ t in 𝓝[unitIntervalSet] (1 : ℝ), f t = f 1)

def ObjectPath.constant (x : DecoratedTangle b) : ObjectPath x x :=
  ⟨fun _ => x, rfl, rfl, .const _⟩

def OperationPath.applyUnaryObjectPath {F G : Unary b c} (r : OperationPath F G)
    (j : ObjectPath x y) :
    ObjectPath (applyUnary F x) (applyUnary G y) where
  curve t := applyUnary (r.curve t) (j.curve t)
  start := by rw [r.start,j.start]
  finish := by rw [r.finish,j.finish]
  smoothFamily := r.smoothFamily.insert_familyOn (Q := R) .refl (show IsCompact unitIntervalSet from isCompact_Icc)
    (fun t _ => j.curve t) (fun _ => j.smoothFamily)

def OperationPath.constant (F : Unary b c) : OperationPath F F :=
  ⟨fun _ => F, rfl, rfl, .const _⟩

def OperationPath.onAct {F G : Unary b c} (r : OperationPath F G) (x : DecoratedTangle b) :
    ObjectPath (applyUnary F x) (applyUnary G x) :=
  r.applyUnaryObjectPath (.constant x)

def ObjectPath.apply (F : Unary b c) (j : ObjectPath x y) :
    ObjectPath (applyUnary F x) (applyUnary F y) :=
  (OperationPath.constant F).applyUnaryObjectPath j

lemma constantNearEnds_const {X : Type*} (x : X) : ConstantNearEnds (fun _ => x) :=
  ⟨Eventually.of_forall (fun _ => rfl), Eventually.of_forall (fun _ => rfl)⟩

lemma ObjectPath.constant_constantNearEnds (x : DecoratedTangle b) :
    ConstantNearEnds (ObjectPath.constant x).curve :=
  constantNearEnds_const _

lemma OperationPath.constant_constantNearEnds (F : Unary b c) :
    ConstantNearEnds (OperationPath.constant F).curve :=
  constantNearEnds_const _

def transition (t : ℝ) : ℝ := Real.smoothTransition (3*t-1)

lemma transition_change : SmoothChangeOn R R unitIntervalSet unitIntervalSet transition where
  maps := fun _ _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  smooth := fun _ _ => (smoothAt_of_global (A := R) (B := R)
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff _).smoothGermWithin

lemma transition_zero : transition 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)

lemma transition_one : transition 1 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)

lemma constantNearEnds_transition {X : Type*} (f : ℝ → X) :
    ConstantNearEnds (fun t => f (transition t)) := by
  constructor
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1/3 by norm_num))]
      with t ht
    rw [transition_zero]; exact congrArg _ (Real.smoothTransition.zero_of_nonpos (by linarith))
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (show (2 : ℝ)/3 < 1 by norm_num))]
      with t ht
    rw [transition_one]; exact congrArg _ (Real.smoothTransition.one_of_one_le (by linarith))

def ObjectPath.flattenEnds (j : ObjectPath x y) : ObjectPath x y where
  curve t := j.curve (transition t)
  start := by rw [transition_zero,j.start]
  finish := by rw [transition_one,j.finish]
  smoothFamily := j.smoothFamily.reparam transition_change

lemma ObjectPath.flattenEnds_constantNearEnds (j : ObjectPath x y) :
    ConstantNearEnds j.flattenEnds.curve :=
  constantNearEnds_transition j.curve

abbrev slice (t : OpenUnit) (a : Field (Ambient M)) :=
  gaugePull (Inner M) (fun z => (z, t)) 1 a

abbrev lowerMap (M : Manifold.Collars.CollaredPiece 2) :
    (CylinderMovie.cylinder M).X → (CylinderMovie.cylinder M).X :=
  Prod.map id lower

abbrev upperMap (M : Manifold.Collars.CollaredPiece 2) :
    (CylinderMovie.cylinder M).X → (CylinderMovie.cylinder M).X :=
  Prod.map id upper

abbrev midTime : OpenUnit := ⟨1/2, by norm_num⟩

def constantPicture (K : BallOperations) (x : DecoratedTangle b) : Picture K M := ⟨still x, []⟩

/-- Movie composition at half-lengths. -/
structure Spliced (a : Picture K M) (y : DecoratedTangle b) (g z : Picture K M) : Prop where
  lower : gaugePull (Ambient M) (lowerMap M) 1 z.field = g.field
  upper : gaugePull (Ambient M) (upperMap M) 1 z.field = a.field
  seam : ∀ q, z.field (q, midTime) = still y (q, midTime)
  pins : z.labeledGerms = a.labeledGerms.map (LabeledGerm.map _ (upperMap M)) ++
           g.labeledGerms.map (LabeledGerm.map _ (lowerMap M))

/-- A trace. -/
structure Traces (x : OpenUnit → DecoratedTangle b) (a : Picture K M) : Prop where
  pins : a.labeledGerms = []
  slices : ∀ t, slice t a.field = (x t).field

abbrev operationPathMap (f : OpenUnit → Unary b c) (z : (CylinderMovie.cylinder M).X) :
    (CylinderMovie.cylinder N).X :=
  (((f z.2).placements ()).f z.1, z.2)

abbrev operationPathGauge (f : OpenUnit → Unary b c) (z : (CylinderMovie.cylinder M).X) : Circle :=
  (f z.2).gauges () z.1

structure PlacedAlong (f : OpenUnit → Unary b c) (a : Picture K M) (z : Picture K N) : Prop where
  field : gaugePull (Ambient M) (operationPathMap f) (operationPathGauge f) z.field = a.field
  pins : z.labeledGerms = a.labeledGerms.map (LabeledGerm.map _ (operationPathMap f))
  out (x : DecoratedTangle b) (t) : EqOn (slice t z.field) (applyUnary (f t) x).field (range ((f t).placements ()).f)ᶜ

/-- Stronger form of exterior for fixed placement. -/
structure UnaryPlaced (F : Unary b c) (a : Picture K M) (z : Picture K N) : Prop where
  field : gaugePull (Ambient M) (B := Ambient N) (Prod.map (F.placements ()).f id) (F.gauges () ∘ Prod.fst) z.field = a.field
  pins : z.labeledGerms = a.labeledGerms.map (LabeledGerm.map _ (Prod.map (F.placements ()).f id))
  out (x : DecoratedTangle b) :
    EqOn z.field (still (applyUnary F x)) (Prod.fst ⁻¹' (range (F.placements ()).f)ᶜ)

structure BinaryPlaced (F : Insertion e c)
    (a : Picture K (B false)) (g : Picture K (B true)) (z : Picture K N) : Prop where
  fst : gaugePull (Ambient (B false)) (B := Ambient N) (Prod.map (F.placements false).f id) (F.gauges false ∘ Prod.fst) z.field = a.field
  snd : gaugePull (Ambient (B true)) (B := Ambient N) (Prod.map (F.placements true).f id) (F.gauges true ∘ Prod.fst) z.field = g.field
  pins : z.labeledGerms =
    a.labeledGerms.map (LabeledGerm.map _ (Prod.map (F.placements false).f id)) ++
    g.labeledGerms.map (LabeledGerm.map _ (Prod.map (F.placements true).f id))
  out (x : DecoratedTangle (e false)) (y : DecoratedTangle (e true)) :
    EqOn z.field (still (applyBinary F x y)) (Prod.fst ⁻¹' (range (F.placements false).f ∪ range (F.placements true).f)ᶜ)

abbrev backward (t : OpenUnit) : OpenUnit :=
  ⟨1-t.val, sub_pos.mpr t.property.2, sub_lt_self _ t.property.1⟩

abbrev reflectedPicture (a : Picture K M) : Picture K M.neg :=
  ⟨gaugePull (Ambient M.neg) (B := Ambient M) (Prod.map id backward) 1 a.field,
    a.labeledGerms.map (LabeledGerm.map _ (Prod.map id backward))⟩

abbrev forgetPhasePic {W : Manifold.Collars.OrientedManifold 4} (a : GermDiagram K W) :
    GermDiagram K W :=
  ⟨makeField a.w 1, a.labeledGerms⟩

end

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm

class HasMovieOperations : Prop where
  idle (K : BallOperations) {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} (x : DecoratedTangle b) :
    ∃ a : Movie K x x, a.val = constantPicture K x
  compose {K : BallOperations} {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} {x y z : DecoratedTangle b}
    (a : Movie K y z) (g : Movie K x y) :
    ∃! t : Movie K x z, Spliced a.val y g.val t.val
  trace (K : BallOperations) {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} {x y : DecoratedTangle b}
    (j : ObjectPath x y) (hj : ConstantNearEnds j.curve) :
    ∃! t : Movie K x y, Traces (j.curve ∘ Subtype.val) t.val
  placeAlong {K : BallOperations} {h : PhaseMode} {M N : Manifold.Collars.CollaredPiece 2}
    {b : Background h M} {c : Background h N} {F G : Unary b c}
    (r : OperationPath F G) (hr : ConstantNearEnds r.curve) {x y : DecoratedTangle b} (a : Movie K x y) :
    ∃! t : Movie K (applyUnary F x) (applyUnary G y), PlacedAlong (r.curve ∘ Subtype.val) a.val t.val
  placeUnary {K : BallOperations} {h : PhaseMode} {M N : Manifold.Collars.CollaredPiece 2}
    {b : Background h M} {c : Background h N}
    (F : Unary b c) {x y : DecoratedTangle b} (a : Movie K x y) :
    ∃! t : Movie K (applyUnary F x) (applyUnary F y), UnaryPlaced F a.val t.val
  pair {K : BallOperations} {h : PhaseMode} {B : Bool → Manifold.Collars.CollaredPiece 2} {N : Manifold.Collars.CollaredPiece 2}
    {e : ∀ i, Background h (B i)} {c : Background h N}
    (F : Insertion e c) {x y : DecoratedTangle (e false)} {x' y' : DecoratedTangle (e true)}
    (a : Movie K x y) (g : Movie K x' y') :
    ∃! t : Movie K (applyBinary F x x') (applyBinary F y y'), BinaryPlaced F a.val g.val t.val
  mirror {K : BallOperations} {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} {x y : DecoratedTangle b}
    (a : Movie K x y) :
    ∃ t : Movie K y.opposite x.opposite, t.val = reflectedPicture a.val
  forgetPhaseMovie {K : BallOperations} {h : PhaseMode} {M : Manifold.Collars.CollaredPiece 2} {b : Background h M} {x y : DecoratedTangle b}
    (a : Movie K x y) :
    ∃ t : Movie K x.forget y.forget, t.val = forgetPhasePic a.val

variable {h : PhaseMode} {K : BallOperations}
variable {M N T : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N}
  {d : Background h T}
variable {k l : ℕ} {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X} {t : Set Q.X}
variable {B : Bool → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)}
variable {x y z : DecoratedTangle b}

private theorem valid {W : Manifold.Collars.OrientedManifold 4} {D : BoundaryCondition h W}
    {a : GermDiagram K W}
    (ha : ∃ t : BallGerm.Generator K D, t.val = a) :
    Admissible h D.L a ∧ D.ends a.field := by
  obtain ⟨t, rfl⟩ := ha
  exact t.property

variable [HasMovieOperations]

def idle (K : BallOperations) {b : Background h M} (x : DecoratedTangle b) : Movie K x x :=
  ⟨constantPicture K x, valid (HasMovieOperations.idle ..)⟩

def mirror (a : Movie K x y) : Movie K y.opposite x.opposite :=
  ⟨reflectedPicture a.val, valid (HasMovieOperations.mirror a)⟩

def forgetPhaseMovie (a : Movie K x y) : Movie K x.forget y.forget :=
  ⟨forgetPhasePic a.val, valid (HasMovieOperations.forgetPhaseMovie a)⟩

def splice (a : Movie K y z) (g : Movie K x y) : Movie K x z :=
  (HasMovieOperations.compose a g).exists.choose

theorem splice_spec (a : Movie K y z) (g : Movie K x y) :
    Spliced a.val y g.val (splice a g).val :=
  (HasMovieOperations.compose a g).exists.choose_spec

theorem eq_splice (a : Movie K y z) (g : Movie K x y) (t : Movie K x z)
    (h : Spliced a.val y g.val t.val) : t = splice a g :=
  (HasMovieOperations.compose a g).unique h (splice_spec a g)

def ObjectPath.traceMovie (K : BallOperations) (j : ObjectPath x y)
    (hj : ConstantNearEnds j.curve) :
    Movie K x y :=
  (HasMovieOperations.trace K j hj).exists.choose

theorem ObjectPath.run_spec (K : BallOperations) (j : ObjectPath x y)
    (hj : ConstantNearEnds j.curve) :
    Traces (j.curve ∘ Subtype.val) (j.traceMovie K hj).val :=
  (HasMovieOperations.trace K j hj).exists.choose_spec

theorem eq_run (j : ObjectPath x y) (hj : ConstantNearEnds j.curve) (a : Movie K x y)
    (h : Traces (j.curve ∘ Subtype.val) a.val) : a = j.traceMovie K hj :=
  (HasMovieOperations.trace K j hj).unique h (j.run_spec K hj)

abbrev ObjectPath.trace (K : BallOperations) (j : ObjectPath x y) : Movie K x y :=
  j.flattenEnds.traceMovie K j.flattenEnds_constantNearEnds

variable {F G : Unary b c}

def placeAlong (r : OperationPath F G) (hr : ConstantNearEnds r.curve) (a : Movie K x y) :
    Movie K (applyUnary F x) (applyUnary G y) :=
  (HasMovieOperations.placeAlong r hr a).exists.choose

theorem placeAlong_spec (r : OperationPath F G) (hr : ConstantNearEnds r.curve) (a : Movie K x y) :
    PlacedAlong (r.curve ∘ Subtype.val) a.val (placeAlong r hr a).val :=
  (HasMovieOperations.placeAlong r hr a).exists.choose_spec

theorem eq_placeAlong (r : OperationPath F G) (hr : ConstantNearEnds r.curve) (a : Movie K x y)
    (t : Movie K (applyUnary F x) (applyUnary G y)) (h : PlacedAlong (r.curve ∘
          Subtype.val) a.val t.val) :
    t = placeAlong r hr a :=
  (HasMovieOperations.placeAlong r hr a).unique h (placeAlong_spec r hr a)

def placeUnary (F : Unary b c) (a : Movie K x y) : Movie K (applyUnary F x) (applyUnary F y) :=
  (HasMovieOperations.placeUnary F a).exists.choose

theorem placeUnary_spec (F : Unary b c) (a : Movie K x y) :
    UnaryPlaced F a.val (placeUnary F a).val :=
  (HasMovieOperations.placeUnary F a).exists.choose_spec

theorem eq_placeUnary (F : Unary b c) (a : Movie K x y)
    (t : Movie K (applyUnary F x) (applyUnary F y)) (h : UnaryPlaced F a.val t.val) : t =
      placeUnary F a :=
  (HasMovieOperations.placeUnary F a).unique h (placeUnary_spec F a)

variable {p q : DecoratedTangle (e false)} {u v : DecoratedTangle (e true)}

def placeBinary (F : Insertion e c) (a : Movie K p q) (g : Movie K u v) :
    Movie K (applyBinary F p u) (applyBinary F q v) :=
  (HasMovieOperations.pair F a g).exists.choose

theorem placeBinary_spec (F : Insertion e c) (a : Movie K p q) (g : Movie K u v) :
    BinaryPlaced F a.val g.val (placeBinary F a g).val :=
  (HasMovieOperations.pair F a g).exists.choose_spec

theorem eq_placeBinary (F : Insertion e c) (a : Movie K p q) (g : Movie K u v)
    (t : Movie K (applyBinary F p u) (applyBinary F q v)) (h : BinaryPlaced F a.val g.val t.val) :
    t = placeBinary F a g :=
  (HasMovieOperations.pair F a g).unique h (placeBinary_spec F a g)

end

end OAI.Geometry.Skein.CylinderMovie

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm

variable {h : PhaseMode} {K : BallOperations}
variable {N : Manifold.Collars.CollaredPiece 2} {c : Background h N}
variable {B : Bool → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)}

section Still
variable {ι : Type} {M : ι → Manifold.Collars.CollaredPiece 2} {b : ∀ i, Background h (M i)}

lemma look_still (F : Insertion b c) (x : ∀ i, DecoratedTangle (b i)) (i : ι) :
    gaugePull (Ambient (M i)) (B := Ambient N) (Prod.map (F.placements i).f id)
      (F.gauges i ∘ Prod.fst) (still (F.insert x)) =
    still (x i) := by
  funext z
  have h : LocalDiffeoAt (Ambient (M i)) (Ambient N) (Prod.map (F.placements i).f id) z :=
    (place_here _ _).prod localDiffeoAt_id
  rw [still, gaugePull_comp h.smoothAt smoothAt_fst, still, ← F.pull_insert x i,
    gaugePull_comp (A := Ambient (M i)) smoothAt_fst (place_here (F.placements i) _).smoothAt]
  have k : (1 : (CylinderMovie.cylinder N).X → Circle) ∘ Prod.map (F.placements i).f id = 1 := rfl
  rw [k, one_mul, mul_one]
  rfl

end Still

variable {F : Insertion e c} {z : Picture K N}
variable {x : DecoratedTangle (e false)} {y : DecoratedTangle (e true)}

private lemma on_side {i : Bool}
    (w : ∀ i, DecoratedTangle (e i))
    (h : gaugePull (Ambient (B i)) (B := Ambient N) (Prod.map (F.placements i).f id)
      (F.gauges i ∘ Prod.fst) z.field = still (w i))
    {p} (hp : p.1 ∈ range (F.placements i).f) :
    z.field p = still (F.insert w) p := by
  obtain ⟨p, t⟩ := p
  change p ∈ _ at hp
  obtain ⟨q, rfl⟩ := hp
  have k : LocalDiffeoAt (Ambient (B i)) (Ambient N) (Prod.map (F.placements i).f id) (q, t) :=
    (place_here _ _).prod localDiffeoAt_id
  exact (gaugePull_cancel k.bij.2).mp (congrFun (h.trans (look_still F w i).symm) (q, t))

lemma BinaryPlaced.unaryPlacedL {a} (h : BinaryPlaced F a (constantPicture K y) z) :
    UnaryPlaced (slotL F y) a z where
  field := h.fst
  pins := h.pins.trans (by simp [slotL, constantPicture])
  out x p hp := by
    by_cases r : p.1 ∈ range (F.placements true).f
    · exact on_side (F := F) (z := z) (both x y) h.snd r
    · exact h.out x y (fun e => e.elim hp r)

lemma BinaryPlaced.unaryPlacedR {a} (h : BinaryPlaced F (constantPicture K x) a z) :
    UnaryPlaced (slotR F x) a z where
  field := h.snd
  pins := h.pins
  out y p hp := by
    by_cases r : p.1 ∈ range (F.placements false).f
    · exact on_side (F := F) (z := z) (both x y) h.fst r
    · exact h.out x y (fun e => e.elim r hp)

variable [HasMovieOperations] (F)

lemma placeUnary_slotL (y : DecoratedTangle (e true)) {x' : DecoratedTangle (e false)}
    (a : Movie K x x') :
    placeUnary (slotL F y) a = placeBinary F a (idle K y) :=
  (eq_placeUnary _ _ _ (placeBinary_spec F a (idle K y)).unaryPlacedL).symm

lemma placeUnary_slotR (x : DecoratedTangle (e false)) {y' : DecoratedTangle (e true)}
    (a : Movie K y y') :
    placeUnary (slotR F x) a = placeBinary F (idle K x) a :=
  (eq_placeUnary _ _ _ (placeBinary_spec F (idle K x) a).unaryPlacedR).symm

end

end OAI.Geometry.Skein.CylinderMovie
