import OAI.Geometry.Skein.CylinderMovie.Families
import OAI.Geometry.Skein.CylinderMovie.MovingPlacements

/-!
An embedded cylinder interpolates between placements at its two ends. Disjoint slots support paired
movies.
-/

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm

variable {h : PhaseMode} {K : BallOperations}
variable {M N T : Manifold.Collars.CollaredPiece 2} {b : Background h M} {c : Background h N}
  {d : Background h T}
variable {k l : ℕ} {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X} {t : Set Q.X}
variable {B : Bool → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)}
variable {x y z w : DecoratedTangle b}

lemma time_cocompact {p : OpenUnit → Prop}
    (l : ∀ᶠ t in startFilter, p t) (r : ∀ᶠ t in endFilter, p t) : ∀ᶠ t in cocompact OpenUnit,
      p t := by
  obtain ⟨a, ha⟩ := eventually_startFilter.mp l
  obtain ⟨b, hb⟩ := eventually_endFilter.mp r
  have hc : IsCompact (Icc a b) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff,
      show Subtype.val '' Icc a b = Icc a.val b.val from ?_]
    · exact isCompact_Icc
    · ext t
      exact ⟨by rintro ⟨_,h,rfl⟩; exact h, fun h =>
        ⟨⟨t, a.property.1.trans_le h.1, lt_of_le_of_lt h.2 b.property.2⟩, h, rfl⟩⟩
  refine mem_cocompact.mpr ⟨_, hc, ?_⟩
  intro t h
  rcases lt_or_ge t a with ht|ht
  · exact ha t ht
  rcases lt_or_ge b t with hu|hu
  · exact hb t hu
  exact (h ⟨ht, hu⟩).elim

lemma time_local : LocallyCompactSpace OpenUnit :=
  (show IsOpen OpenUnit from isOpen_Ioo).locallyCompactSpace

/-- Embedding and gauge agree with the slot on a slice. -/
def SetsAt (e : Manifold.Collars.OrientedEmbedding (CylinderMovie.cylinder M)
      (CylinderMovie.cylinder N)) (g : (CylinderMovie.cylinder M).X → Circle)
    (F : Unary b c) (t : OpenUnit) : Prop :=
  ∀ q, e.f (q, t) = (frameMap F q, t) ∧ g (q, t) = F.gauges () q

lemma still_applyUnary_of_gaugePull {e : Manifold.Collars.OrientedEmbedding (CylinderMovie.cylinder M)
      (CylinderMovie.cylinder N)} {g : (CylinderMovie.cylinder M).X → Circle}
    {F : Unary b c} {t : OpenUnit}
    {u : Field (Ambient M)} {v : Field (Ambient N)}
    (time : ∀ z, (e.f z).2 = z.2)
    (sets : ∀ᶠ t in 𝓝 t, SetsAt e g F t)
    (matchPen : gaugePull (Ambient M) e.f g v = u)
    (row : ∀ q, u (q, t) = still x (q, t))
    (outside : ∀ q, (q, t) ∉ range e.f → v (q, t) = still (applyUnary F y) (q, t)) :
    ∀ q, v (q, t) = still (applyUnary F x) (q, t) := by
  intro q
  by_cases h : (q, t) ∈ range e.f
  · obtain ⟨⟨q', t'⟩, h⟩ := h
    obtain rfl : t' = t := (time (q', t')).symm.trans (congrArg Prod.snd h)
    rw [← h, ← gaugePull_cancel (g := g) (place_here e _).bij.2,
      matchPen, row, ← look_still F (fun _ => x) ()]
    exact gaugePull_germ _
      ((continuous_snd.continuousAt.eventually sets).mono fun _ h => (h _).1.symm)
      (sets.self_of_nhds q').2.symm
  refine (outside q h).trans (gaugePull_mono (frame_out F y x ?_))
  rintro ⟨q', rfl⟩
  exact h ⟨_, (sets.self_of_nhds q').1⟩

structure MovingSlot (P : OpenManifold k) (s : Set P.X)
    {b : P.X → Background h M} {c : P.X → Background h N}
    (F G : ∀ p, Unary (b p) (c p))
    (e : P.X → Manifold.Collars.OrientedEmbedding (CylinderMovie.cylinder M)
        (CylinderMovie.cylinder N))
    (g : P.X → (CylinderMovie.cylinder M).X → Circle) : Prop where
  start : InsertionFamilyOn P s F
  finish : InsertionFamilyOn P s G
  pass : GaugedPlacementFamily h P s (fun p => ambientWeight (b p)) (fun p => ambientWeight (c p)) e g
  time : ∀ p ∈ s, ∀ z, ((e p).f z).2 = z.2
  left : ∀ᶠ t in startFilter, ∀ p ∈ s, SetsAt (e p) (g p) (F p) t
  right : ∀ᶠ t in endFilter, ∀ p ∈ s, SetsAt (e p) (g p) (G p) t

section
variable {b : P.X → Background h M} {c : P.X → Background h N}
    {F G : ∀ p, Unary (b p) (c p)}
    {e : P.X → Manifold.Collars.OrientedEmbedding (CylinderMovie.cylinder M)
        (CylinderMovie.cylinder N)}
    {g : P.X → (CylinderMovie.cylinder M).X → Circle}

/-- Spatially bounded on slabs above compact sets. -/
lemma MovingSlot.small (H : MovingSlot P s F G e g) (ks : IsCompact s)
    {A : Set M.inside.X} (ka : IsCompact A) :
    ∀ᶠ q in cocompact N.inside.X, ∀ p ∈ s, ∀ t,
      (q, t) ∉ (e p).f '' (Prod.fst ⁻¹' A) := by
  have hm : ∀ᶠ t in cocompact OpenUnit, ∀ p ∈ s, ∀ q,
      ((e p).f (q, t)).1 = frameMap (F p) q ∨ ((e p).f (q, t)).1 = frameMap (G p) q :=
    time_cocompact
      (H.left.mono fun _ h p hp q => .inl (congrArg Prod.fst (h p hp q).1))
      (H.right.mono fun _ h p hp q => .inr (congrArg Prod.fst (h p hp q).1))
  obtain ⟨I, ki, hh⟩ := mem_cocompact.mp hm
  have main : IsCompact ((fun z => ((e z.1).f z.2).1) '' (s ×ˢ (A ×ˢ I))) :=
    (ks.prod (ka.prod ki)).image_of_continuousOn
      (ContinuousOn.mono (s := Prod.fst ⁻¹' s)
        (fun z hz => ((H.pass.smooth z.1 hz z.2).continuous hz).fst)
        (fun _ h => h.1))
  have edge {F : ∀ p, Unary (b p) (c p)} (hf : InsertionFamilyOn P s F) :
      IsCompact ((fun z => frameMap (F z.1) z.2) '' (s ×ˢ A)) :=
    (ks.prod ka).image_of_continuousOn
      (ContinuousOn.mono
        (fun z hz => (hf.smooth () z hz).continuous hz)
        (fun _ h => h.1))
  refine mem_cocompact.mpr ⟨_, main.union ((edge H.start).union (edge H.finish)), ?_⟩
  rintro q hq p hp t ⟨⟨x, u⟩, hx, h⟩
  apply hq
  rw [← show ((e p).f (x, u)).1 = q from congrArg Prod.fst h]
  by_cases hu : u ∈ I
  · exact .inl ⟨(p, x, u), ⟨hp, hx, hu⟩, rfl⟩
  right
  rcases hh hu p hp x with H|H
  · exact .inl ⟨(p, x), ⟨hp, hx⟩, H.symm⟩
  · exact .inr ⟨(p, x), ⟨hp, hx⟩, H.symm⟩

lemma MovingSlot.avoid (H : MovingSlot P s F G e g)
    {A : Set M.inside.X} (ka : IsCompact A) {p} (hp : p ∈ s)
    {z : (CylinderMovie.cylinder N).X} (hz : z ∉ range (e p).f) :
    ∀ᶠ w in fiberNhds s (p, z), w.2 ∉ (e w.1).f '' (Prod.fst ⁻¹' A) := by
  let := (CylinderMovie.cylinder N).hausdorff
  let := time_local
  obtain ⟨I, ki, hi⟩ := exists_compact_mem_nhds z.2
  have h := avoid_compact (f := fun w => (e w.1).f w.2)
    (fun w hw => (H.pass.smooth w.1 hw w.2).continuous hw) (ka.prod ki) hp
    (show z ∉ _ from fun ⟨_, _, h⟩ => hz ⟨_, h⟩)
  have near : ∀ᶠ w in fiberNhds s (p, z), w.2.2 ∈ I :=
    continuous_snd.snd.continuousWithinAt hi
  filter_upwards [h, near, self_mem_nhdsWithin] with w h hw he
  rintro ⟨v, hv, hf⟩
  exact h ⟨v, ⟨hv, by rw [← H.time w.1 he v, hf]; exact hw⟩, hf⟩

lemma applyUnary_wide [T2Space P.X] {x : ∀ p, DecoratedTangle (b p)}
    (hf : InsertionFamilyOn P s F) (hx : DecoratedTangleFamilyOn P s x) (ks : IsCompact s) :
    DecoratedTangleFamilyOn P s (fun p => applyUnary (F p) (x p)) :=
  hf.insert_familyOn .refl ks (fun p _ => x p) (fun _ => hx)

variable [T2Space P.X] {x y x' y' : ∀ p, DecoratedTangle (b p)}
    {l r : P.X → List (LabeledGerm K (CylinderMovie.cylinder N))}
    {a a' : P.X → Picture K M} {v v' : P.X → Picture K N}

lemma MovingSlot.change (H : MovingSlot P s F G e g) (ks : IsCompact s)
    (ha : MovieFamily P s x y a)
    (hv : MovieFamily P s (fun p => applyUnary (F p) (x p)) (fun p => applyUnary (G p) (y p)) v)
    (hh : PlacedFamily s e g l r a v)
    (ha' : MovieFamily P s x' y' a')
    (hp : ∀ p ∈ s, Placed (e p).f (g p) (l p) (r p) (a' p) (v' p))
    (ho : ∀ p ∈ s, EqOn (v' p).field (v p).field (range (e p).f)ᶜ) :
    MovieFamily P s (fun p => applyUnary (F p) (x' p)) (fun p => applyUnary (G p) (y' p)) v' := by
  obtain ⟨A, ka, eq⟩ := mem_cocompact.mp (ha'.agree ha)
  have off (p) (hs : p ∈ s) :
      EqOn (v' p).field (v p).field ((e p).f '' (Prod.fst ⁻¹' A))ᶜ :=
    (hp p hs).off (hh.placed p hs) (ho p hs) (fun z hz => eq hz p hs z.2)
  have start := applyUnary_wide H.start ha'.start ks
  refine ⟨start, applyUnary_wide H.finish ha'.finish ks, ?_, ?_, ?_, ?_⟩
  · refine hv.regularFamily.graft ha'.regularFamily H.pass hh hp (fun p hs z hz => ?_)
    filter_upwards [H.avoid ka hs hz, self_mem_nhdsWithin] with w hw he
    exact off w.1 he hw
  · filter_upwards [startFilter_near H.left, ha'.initialSlice, hv.initialSlice] with t ht hi hr p hs
    exact still_applyUnary_of_gaugePull (y := x p) (H.time p hs) (ht.mono fun _ h => h p hs)
      (hp p hs).field (hi p hs) (fun q hq => (ho p hs hq).trans (hr p hs q))
  · filter_upwards [endFilter_near H.right, ha'.finalSlice, hv.finalSlice] with t ht hi hr p hs
    exact still_applyUnary_of_gaugePull (y := y p) (H.time p hs) (ht.mono fun _ h => h p hs)
      (hp p hs).field (hi p hs) (fun q hq => (ho p hs hq).trans (hr p hs q))
  · filter_upwards [H.small ks ka, hv.with_off start] with q hq hr p hs t
    exact (off p hs (hq p hs t)).trans (hr p hs t)

end

abbrev OperationPath.restrictedPath {F G : Unary b c} (r : OperationPath F G) :=
  r.curve ∘ (Subtype.val : OpenUnit → ℝ)

abbrev OperationPath.slot {F G : Unary b c} (r : OperationPath F G) := r.operationFamily.place

abbrev OperationPath.slotGauge {F G : Unary b c} (r : OperationPath F G) :=
  operationPathGauge r.restrictedPath

lemma OperationPathWide.movingSlotOfMatchingEnds {b : P.X → Background h M} {c : P.X → Background h N}
    {F G : ∀ p, Unary (b p) (c p)} {r : ∀ p, OperationPath (F p) (G p)}
    (hr : OperationPathWide P s r) (hb : MatchingEnds s (fun p => (r p).curve)) :
    MovingSlot P s F G (fun p => (r p).slot) (fun p => (r p).slotGauge) where
  start := hr.start
  finish := hr.finish
  pass :=
    let h : SmoothOperationPaths P s (fun p => (r p).restrictedPath) := hr.wide.reparam control_open
    ⟨fun _ hp _ => h.smoothOn _ hp, h.compatibleGauge⟩
  time _ _ _ := rfl
  left := (OperationPath.leftMatchingEnds hb).mono fun t h p hp q =>
    ⟨congrArg (fun F => (frameMap F q, t)) (h p hp),
      congrArg (fun F : Unary _ _ => F.gauges () q) (h p hp)⟩
  right := (OperationPath.rightMatchingEnds hb).mono fun t h p hp q =>
    ⟨congrArg (fun F => (frameMap F q, t)) (h p hp),
      congrArg (fun F : Unary _ _ => F.gauges () q) (h p hp)⟩

section
variable {F G : Unary b c} (r : OperationPath F G)

abbrev OperationPath.pathPicture (K : BallOperations) (x : DecoratedTangle b) : Picture K N :=
  sweptPicture K (fun t => applyUnary (r.restrictedPath t) x)

lemma OperationPath.placed (K : BallOperations) (x : DecoratedTangle b) :
    Placed r.slot.f r.slotGauge [] [] (constantPicture K x) (r.pathPicture K x) := by
  refine ⟨?_, rfl⟩
  have wide :
      DecoratedTangleFamilyOn openUnitInterval univ (fun t => applyUnary (r.restrictedPath t) x) :=
    (r.onAct x).smoothFamily.reparam (show SmoothChangeOn openUnitInterval R univ unitIntervalSet (fun t => t.val) from
      ⟨fun t _ => ⟨t.property.1.le, t.property.2.le⟩, fun t _ => (pos_localDiffeo t).smoothAt.smoothGermWithin⟩)
  funext ⟨q, t⟩
  have h :
      sweepField openUnitInterval (fun t => readFrame (r.restrictedPath t)
          (applyUnary (r.restrictedPath t) x).field)
      = still x := by
    rw [show (fun t => readFrame (r.restrictedPath t) (applyUnary (r.restrictedPath t) x).field) =
        (fun _ => x.field) from
      funext fun _ => read_applyUnary ..]
    exact sweepField_const _ _
  refine Eq.symm ((congrFun h.symm (q, t)).trans ?_)
  exact sweepField_natural (A := Inner M) (T := openUnitInterval) (P := openUnitInterval)
    (B := Inner N) (x := q) (t := t)
    (b := fun t => (applyUnary (r.restrictedPath t) x).field)
    (f := fun z => frameMap (r.restrictedPath z.2) z.1) (r := id)
    r.slotGauge (smoothAt_fst.comp (r.operationFamily.map_smooth (q, t))) smoothAt_id
    (wide.compatible _ trivial).regularFrame
    (fun h => (((applyUnary (r.restrictedPath t) x).compatible _).regularFrame.surjective h).comp (frame_localDiffeo (r.restrictedPath t) q).bij.2)

def OperationPath.CoversMotion (x : DecoratedTangle b) (a : Picture K M) (v : Picture K N) : Prop :=
  Placed r.slot.f r.slotGauge [] [] a v ∧
    EqOn v.field (r.pathPicture K x).field (range r.slot.f)ᶜ

lemma OperationPath.exists_coversMotion (x : DecoratedTangle b) (a : Picture K M) :
    ∃ v, r.CoversMotion x a v :=
  exists_placed ..

variable {r}

lemma OperationPath.CoversMotion.placeAlong {a : Picture K M} {v : Picture K N}
    (h : r.CoversMotion x a v) :
    PlacedAlong r.restrictedPath a v where
  field := h.1.field
  pins := h.1.labeledGerms.trans (List.append_nil _)
  out y t q hq :=
    (gaugePull_mono (f := fun z => (z, t)) (h.2 (mt (mem_operationPathMap r.restrictedPath (z := (q, t))).mp hq))).trans
      ((congrFun ((sweptPicture_traces K _).slices t) q).trans (frame_out _ x y hq))

end

lemma OperationPathWide.screen [T2Space P.X] {b : P.X → Background h M} {c : P.X → Background h N}
    {F G : ∀ p, Unary (b p) (c p)} {r : ∀ p, OperationPath (F p) (G p)}
    {x y : ∀ p, DecoratedTangle (b p)} {a : P.X → Picture K M} {v : P.X → Picture K N}
    (hr : OperationPathWide P s r) (hb : MatchingEnds s (fun p => (r p).curve)) (ks : IsCompact s)
    (ha : MovieFamily P s x y a)
    (hp : ∀ p ∈ s, (r p).CoversMotion (x p) (a p) (v p)) :
    MovieFamily P s (fun p => applyUnary (F p) (x p)) (fun p => applyUnary (G p) (y p)) v :=
  (hr.movingSlotOfMatchingEnds hb).change ks (.constantPicture K ha.start)
    ((hr.onAct ha.start ks).screen K (OperationPath.onAct_matchingEnds hb _))
    ⟨fun _ _ => OperationPath.placed ..,
      fun _ _ => centers_nil ▸ disjoint_empty _,
      ⟨_, fun _ _ => rfl⟩, ⟨_, fun _ _ => rfl⟩⟩
    ha (fun p h => (hp p h).1) (fun p h => (hp p h).2)

section
variable {F G : Unary b c}

theorem OperationPath.exists_movie_coversMotion (r : OperationPath F G) (hr : ConstantNearEnds r.curve)
    (a : Movie K x y) :
    ∃ v : Movie K (applyUnary F x) (applyUnary G y), r.CoversMotion x a.val v.val := by
  obtain ⟨v, hv⟩ := r.exists_coversMotion x a.val
  have he := OperationPathWide.screen (P := R) (s := unitIntervalSet)
    (.const r) hr.matchingEnds (show IsCompact unitIntervalSet from isCompact_Icc)
    (PictureFamily.screen (.const a))
    (v := fun _ => v) (fun _ _ => hv)
  exact ⟨he.movie (0 : ℝ) ⟨le_rfl, zero_le_one⟩, hv⟩

theorem actual_placeAlong (r : OperationPath F G) (hr : ConstantNearEnds r.curve)
    (a : Movie K x y) :
    ∃! v : Movie K (applyUnary F x) (applyUnary G y), PlacedAlong r.restrictedPath a.val v.val :=
  let ⟨v, h⟩ := r.exists_movie_coversMotion hr a
  ⟨v, h.placeAlong, fun _ h' => Subtype.ext (h'.unique r.operationFamily h.placeAlong)⟩

theorem actual_placeUnary (F : Unary b c) (a : Movie K x y) :
    ∃! v : Movie K (applyUnary F x) (applyUnary F y), UnaryPlaced F a.val v.val := by
  obtain ⟨v, h, m⟩ := actual_placeAlong (.constant F) (OperationPath.constant_constantNearEnds F) a
  exact ⟨v, h.unaryPlaced, fun _ h => m _ h.placedAlong⟩

variable [HasMovieOperations]

theorem placeAlong_coversMotion (r : OperationPath F G) (hr : ConstantNearEnds r.curve) (a : Movie K x y) :
    r.CoversMotion x a.val (placeAlong r hr a).val := by
  obtain ⟨v, h⟩ := r.exists_movie_coversMotion hr a
  rw [← eq_placeAlong r hr a v h.placeAlong]
  exact h

theorem placeAlong_lays (r : OperationPath F G) (hr : ConstantNearEnds r.curve) (K : BallOperations)
    (x y : DecoratedTangle b) :
    InducedByPlacement r.slot (fun a : Movie K x y => placeAlong r hr a) :=
  ⟨⟨_,[],[], r.operationFamily.compatibleGauge, centers_nil ▸ disjoint_empty _,
        fun a => (placeAlong_coversMotion r hr a).1⟩,
    fun a b => (placeAlong_coversMotion r hr a).2.trans (placeAlong_coversMotion r hr b).2.symm⟩

theorem placeAlong_constant (F : Unary b c) (a : Movie K x y) :
    placeAlong (.constant F) (OperationPath.constant_constantNearEnds F) a = placeUnary F a :=
  (eq_placeAlong (.constant F) _ a (placeUnary F a) (placeUnary_spec F a).placedAlong).symm

theorem placeUnary_lays (F : Unary b c) (K : BallOperations) (x y : DecoratedTangle b) :
    InducedByPlacement (OperationPath.constant F).slot (fun a : Movie K x y => placeUnary F a) := by
  simp_rw [← placeAlong_constant]
  exact placeAlong_lays ..

end

section
variable [HasMovieOperations] [T2Space P.X] {b : P.X → Background h M} {c : P.X → Background h N}
    {F G : ∀ p, Unary (b p) (c p)} {r : ∀ p, OperationPath (F p) (G p)}
    {x y : ∀ p, DecoratedTangle (b p)} {a : ∀ p, Movie K (x p) (y p)}

theorem PictureFamily.placeAlong (ha : PictureFamily P s a)
    (hs : ∀ p, ConstantNearEnds (r p).curve)
    (hr : OperationPathWide P s r) (hb : MatchingEnds s (fun p => (r p).curve))
    (ks : IsCompact s) :
    PictureFamily P s (fun p => placeAlong (r p) (hs p) (a p)) :=
  (hr.screen hb ks ha.screen fun _ _ => placeAlong_coversMotion ..).toPictureFamily

theorem PictureFamily.placeUnary (ha : PictureFamily P s a) (hf : InsertionFamilyOn P s F)
    (ks : IsCompact s) :
    PictureFamily P s (fun p => placeUnary (F p) (a p)) := by
  simp_rw [← placeAlong_constant]
  exact ha.placeAlong _ (.constant hf) (.constant F) ks

end

lemma UnaryPlaced.constantPlacement {F : Unary b c} {a : Picture K M} {v : Picture K N}
    (h : UnaryPlaced F a v) (x : DecoratedTangle b) :
    (OperationPath.constant F).CoversMotion x a v := by
  have e : (OperationPath.constant F).pathPicture K x = constantPicture K (applyUnary F x) :=
    sweptPicture_const (x := applyUnary F x) (K := K)
  refine ⟨⟨h.field, h.pins.trans (List.append_nil _).symm⟩, ?_⟩
  rw [e]
  exact fun z hz => h.out x (mt (mem_operationPathMap (fun _ => F) (z := z)).mpr hz)

lemma MovieFamily.unaryPlaced [T2Space P.X]
    {b : P.X → Background h M} {c : P.X → Background h N}
    {F : ∀ p, Unary (b p) (c p)}
    {x y : ∀ p, DecoratedTangle (b p)} {a : P.X → Picture K M} {v : P.X → Picture K N}
    (ha : MovieFamily P s x y a)
    (hf : InsertionFamilyOn P s F) (ks : IsCompact s)
    (hp : ∀ p ∈ s, UnaryPlaced (F p) (a p) (v p)) :
    MovieFamily P s (fun p => applyUnary (F p) (x p)) (fun p => applyUnary (F p) (y p)) v :=
  (OperationPathWide.constant hf).screen (.constant F) ks ha
    (fun p h => (hp p h).constantPlacement _)

end

end OAI.Geometry.Skein.CylinderMovie

namespace OAI.Geometry.Skein.CylinderMovie

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology _root_.Manifold
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle BallGerm

variable {h : PhaseMode} {K : BallOperations} {U V W : Manifold.Collars.OrientedManifold 4}
variable {k l : ℕ} {P : OpenManifold k} {Q : OpenManifold l} {s : Set P.X} {t : Set Q.X}
variable {D : BoundaryCondition h W}

structure SlotPair (U V W : Manifold.Collars.OrientedManifold 4) where
  L : Manifold.Collars.OrientedEmbedding U W
  R : Manifold.Collars.OrientedEmbedding V W
  disjoint_ranges : Disjoint (range L.f) (range R.f)
  g : U.X → Circle
  h : V.X → Circle
  field : Field W.toOpenManifold

abbrev SlotPair.slotRegion (C : SlotPair U V W) := range C.L.f ∪ range C.R.f

abbrev SlotPair.left (C : SlotPair U V W) (a : GermDiagram K U) :=
  a.labeledGerms.map (LabeledGerm.map W C.L.f)

abbrev SlotPair.right (C : SlotPair U V W) (b : GermDiagram K V) :=
  b.labeledGerms.map (LabeledGerm.map W C.R.f)

structure Overlaid (C : SlotPair U V W) (a : GermDiagram K U) (b : GermDiagram K V)
    (c : GermDiagram K W) :
    Prop where
  first : gaugePull U.toOpenManifold C.L.f C.g c.field = a.field
  last : gaugePull V.toOpenManifold C.R.f C.h c.field = b.field
  pins : c.labeledGerms = C.left a ++ C.right b
  off : EqOn c.field C.field C.slotRegionᶜ

lemma SlotPair.avoids_left (C : SlotPair U V W) (a : GermDiagram K U) :
    Disjoint (range C.R.f) (centers (C.left a)) := by
  rw [left, centers_map]
  exact C.disjoint_ranges.symm.mono_right (image_subset_range ..)

lemma SlotPair.avoids_right (C : SlotPair U V W) (b : GermDiagram K V) :
    Disjoint (range C.L.f) (centers (C.right b)) := by
  rw [right, centers_map]
  exact C.disjoint_ranges.mono_right (image_subset_range ..)

lemma SlotPair.exists (C : SlotPair U V W) (a : GermDiagram K U) (b : GermDiagram K V) :
    ∃ c, Overlaid C a b c := by
  obtain ⟨u, hl, ol⟩ := exists_field C.L C.g a.field C.field
  obtain ⟨v, hr, orr⟩ := exists_field C.R C.h b.field u
  refine ⟨⟨v, _⟩, ?_, hr, rfl, (orr.mono (compl_subset_compl.mpr subset_union_right)).trans
    (ol.mono (compl_subset_compl.mpr subset_union_left))⟩
  exact (funext fun x => gaugePull_mono (orr (disjoint_left.mp C.disjoint_ranges ⟨x, rfl⟩))).trans
    hl

section
variable {C : SlotPair U V W} {a a' : GermDiagram K U} {b b' : GermDiagram K V}
  {c c' : GermDiagram K W}

lemma Overlaid.placedL (m : Overlaid C a b c) :
    Placed C.L.f C.g [] (C.right b) a c :=
  ⟨m.first,m.pins⟩

lemma Overlaid.placedR (m : Overlaid C a b c) :
    Placed C.R.f C.h (C.left a) [] b c :=
  ⟨m.last, m.pins.trans (List.append_nil _).symm⟩

lemma Overlaid.offL (m : Overlaid C a b c) (n : Overlaid C a' b c') :
    EqOn c.field c'.field (range C.L.f)ᶜ := by
  intro z hz
  by_cases h : z ∈ range C.R.f
  · obtain ⟨z, rfl⟩ := h
    exact (gaugePull_cancel (place_here _ _).bij.2).mp (congrFun (m.last.trans n.last.symm) _)
  exact (m.off.trans n.off.symm) (fun e => e.elim hz h)

lemma Overlaid.offR (m : Overlaid C a b c) (n : Overlaid C a b' c') :
    EqOn c.field c'.field (range C.R.f)ᶜ := by
  intro z hz
  by_cases h : z ∈ range C.L.f
  · obtain ⟨z, rfl⟩ := h
    exact (gaugePull_cancel (place_here _ _).bij.2).mp (congrFun (m.first.trans n.first.symm) _)
  exact (m.off.trans n.off.symm) (fun e => e.elim h hz)

lemma Overlaid.unique (m : Overlaid C a b c) (n : Overlaid C a b c') :
    c = c' :=
  m.placedL.unique n.placedL (m.offL n)

end

lemma SlotPair.laysL {A : BoundaryCondition h U} {D : BoundaryCondition h W}
    (C : SlotPair U V W) (b : GermDiagram K V) (f : BallGerm.Generator K A → BallGerm.Generator K D)
    (shine : GaugeOn h A.L (D.L ∘ C.L.f) C.g univ)
    (m : ∀ a, Overlaid C a.val b (f a).val) :
    InducedByPlacement C.L f :=
  ⟨⟨_,[], _, shine, C.avoids_right b, fun a => (m a).placedL⟩, fun a a' => (m a).offL (m a')⟩

lemma SlotPair.laysR {B : BoundaryCondition h V} {D : BoundaryCondition h W}
    (C : SlotPair U V W) (a : GermDiagram K U) (f : BallGerm.Generator K B → BallGerm.Generator K D)
    (shine : GaugeOn h B.L (D.L ∘ C.R.f) C.h univ)
    (m : ∀ b, Overlaid C a b.val (f b).val) :
    InducedByPlacement C.R f :=
  ⟨⟨_,_,[],shine,by rw [List.append_nil]; exact C.avoids_left a,
    fun b => (m b).placedR⟩, fun b b' => (m b).offR (m b')⟩

lemma overlaid_regularFamily
    {a : P.X → GermDiagram K U} {b : P.X → GermDiagram K V} {c : P.X → GermDiagram K W}
    {L : P.X → U.X → LocalPhases} {R : P.X → V.X → LocalPhases} {T : P.X → W.X → LocalPhases}
    {C : P.X → SlotPair U V W}
    (ml : GaugedPlacementFamily h P s L T (fun p => (C p).L) (fun p => (C p).g))
    (mr : GaugedPlacementFamily h P s R T (fun p => (C p).R) (fun p => (C p).h))
    (ha : DiagramFamily h P s L a)
    (hb : DiagramFamily h P s R b)
    (m : ∀ p ∈ s, Overlaid (C p) (a p) (b p) (c p))
    (off : ∀ p ∈ s, ∀ z ∉ (C p).slotRegion,
      FamilyCompatibleAt h P W.toOpenManifold s T (fun p => (c p).field) (Prod.fst ⁻¹' s) (p, z)) :
    DiagramFamily h P s T c := by
  have ml' :
      Match s (fun p => (C p).L) (fun p => (C p).g) (fun p => (a p).field) (fun p => (c p).field) :=
    fun p hp => (m p hp).first
  have mr' :
      Match s (fun p => (C p).R) (fun p => (C p).h) (fun p => (b p).field) (fun p => (c p).field) :=
    fun p hp => (m p hp).last
  apply diagramFamily_mk
  · refine ((ha.compatibleGerms.map ml ml').append (hb.compatibleGerms.map mr mr') ?_).congr_list
      (fun p hp => (m p hp).pins.symm)
    intro p _
    rw [centers_map, centers_map]
    exact (C p).disjoint_ranges.mono (image_subset_range ..) (image_subset_range ..)
  intro p hp z hz
  by_cases h : z ∈ (C p).slotRegion
  · rw [GermDiagram.centers, (m p hp).pins, centers_append, SlotPair.left, SlotPair.right,
        centers_map, centers_map] at hz
    rcases h with (⟨z,rfl⟩|⟨z,rfl⟩)
    · exact ml.transport_phase ml' hp (ha.phaseCompatible p hp z (fun h => hz (.inl ⟨_, h, rfl⟩)))
    · exact mr.transport_phase mr' hp (hb.phaseCompatible p hp z (fun h => hz (.inr ⟨_, h, rfl⟩)))
  exact off p hp z h

/-! ## Pairing -/
variable {N : Manifold.Collars.CollaredPiece 2} {c : Background h N}
variable {B : Bool → Manifold.Collars.CollaredPiece 2} {e : ∀ i, Background h (B i)}

section
variable {F : Insertion e c}
    {x y : DecoratedTangle (e false)} {u v : DecoratedTangle (e true)}
    {a : Picture K (B false)} {b : Picture K (B true)} {z z' : Picture K N}

def pairBox (F : Insertion e c) (x : DecoratedTangle (e false)) (u : DecoratedTangle (e true)) :
    SlotPair (CylinderMovie.cylinder (B false)) (CylinderMovie.cylinder (B true))
      (CylinderMovie.cylinder N) where
  L := (OperationPath.constant (slotL F u)).slot
  R := (OperationPath.constant (slotR F x)).slot
  disjoint_ranges := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨q, rfl⟩ ⟨r, eq⟩
    exact disjoint_left.mp (F.disjoint_ranges (show false ≠ true by decide)) ⟨q.1, rfl⟩
      ⟨r.1, congrArg Prod.fst eq⟩
  g := F.gauges false ∘ Prod.fst
  h := F.gauges true ∘ Prod.fst
  field := still (applyBinary F x u)

lemma pairBox_field (F : Insertion e c) (x : DecoratedTangle (e false))
    (u : DecoratedTangle (e true)) :
    (pairBox F x u).slotRegion = Prod.fst ⁻¹' (range (F.placements false).f ∪
        range (F.placements true).f) :=
  Set.ext fun _ =>
    or_congr (mem_operationPathMap (fun _ => slotL F u)) (mem_operationPathMap (fun _ => slotR F x))

lemma BinaryPlaced.box (m : BinaryPlaced F a b z) (x : DecoratedTangle (e false))
    (u : DecoratedTangle (e true)) :
    Overlaid (pairBox F x u) a b z :=
  ⟨m.fst, m.snd, m.pins, by rw [pairBox_field]; exact m.out x u⟩

lemma Overlaid.binaryPlaced (m : Overlaid (pairBox F x u) a b z) :
    BinaryPlaced F a b z := by
  refine ⟨m.first,m.last,m.pins,fun y v => ?_⟩
  have h := m.off
  rw [pairBox_field] at h
  refine h.trans (fun z hz => gaugePull_mono (F.insert_eq_off (both x u) (both y v) ?_))
  intro e
  obtain ⟨i, hi⟩ := mem_iUnion.mp e
  cases i
  · exact hz (.inl hi)
  · exact hz (.inr hi)

lemma exists_pair (F : Insertion e c) (x : DecoratedTangle (e false)) (u : DecoratedTangle (e true))
    (a : Picture K (B false)) (b : Picture K (B true)) :
    ∃ z, BinaryPlaced F a b z :=
  let ⟨_, h⟩ := (pairBox F x u).exists a b
  ⟨_, h.binaryPlaced⟩

lemma BinaryPlaced.unique (m : BinaryPlaced F a b z) (n : BinaryPlaced F a b z')
    (x : DecoratedTangle (e false)) (u : DecoratedTangle (e true)) : z = z' :=
  (m.box x u).unique (n.box x u)

end

section
variable {e : P.X → ∀ i, Background h (B i)} {c : P.X → Background h N}
    {F : ∀ p, Insertion (e p) (c p)}
    {x y : ∀ p, DecoratedTangle (e p false)} {u v : ∀ p, DecoratedTangle (e p true)}
    {a : P.X → Picture K (B false)} {b : P.X → Picture K (B true)} {z : P.X → Picture K N}

lemma movingSlot_slotR (hf : InsertionFamilyOn P s F) (hx : DecoratedTangleFamilyOn P s x)
    (hy : DecoratedTangleFamilyOn P s y) :
    MovingSlot P s (fun p => slotR (F p) (x p)) (fun p => slotR (F p) (y p))
      (fun p => (OperationPath.constant (slotR (F p) (x p))).slot)
      (fun p => (F p).gauges true ∘ Prod.fst) :=
  let H := (OperationPathWide.constant (slotR_wide hf hx)).movingSlotOfMatchingEnds (.constant _)
  ⟨H.start, slotR_wide hf hy, H.pass, H.time, H.left,
    Eventually.of_forall fun _ _ _ _ => ⟨rfl, rfl⟩⟩

lemma MovieFamily.binaryPlaced [T2Space P.X]
    (ha : MovieFamily P s x y a)
    (hb : MovieFamily P s u v b)
    (hf : InsertionFamilyOn P s F) (ks : IsCompact s)
    (hp : ∀ p ∈ s, BinaryPlaced (F p) (a p) (b p) (z p)) :
    MovieFamily P s (fun p => applyBinary (F p) (x p) (u p))
      (fun p => applyBinary (F p) (y p) (v p)) z := by
  choose v hv using fun p =>
    exists_pair (F p) (x p) (u p) (a p) (CylinderMovie.constantPicture K (u p))
  have init := ha.unaryPlaced (v := v) (slotL_wide hf hb.start) ks
    (fun p _ => (hv p).unaryPlacedL)
  refine (movingSlot_slotR hf ha.start ha.finish).change ks (.constantPicture K hb.start) init
    ⟨fun p _ => ((hv p).box (x p) (u p)).placedR, ?_, ?_, ⟨_, fun _ _ => rfl⟩⟩
    hb (fun p h => ((hp p h).box (x p) (u p)).placedR)
    (fun p h => ((hp p h).box (x p) (u p)).offR ((hv p).box _ _))
  · intro p _
    rw [List.append_nil]
    exact (pairBox _ (x p) (u p)).avoids_left _
  · obtain ⟨n, hn⟩ := ha.regularFamily.compatibleGerms.length
    exact ⟨n, fun p hp => (List.length_map ..).trans (hn p hp)⟩

end

variable (F : Insertion e c)
    {x y : DecoratedTangle (e false)} {u v : DecoratedTangle (e true)}

theorem actual_pair (a : Movie K x y) (b : Movie K u v) :
    ∃! t : Movie K (applyBinary F x u) (applyBinary F y v), BinaryPlaced F a.val b.val t.val := by
  obtain ⟨z, hz⟩ := exists_pair F x u a.val b.val
  have m := MovieFamily.binaryPlaced (P := R) (s := unitIntervalSet)
    (PictureFamily.const a).screen (PictureFamily.const b).screen
    (.const F) (show IsCompact unitIntervalSet from isCompact_Icc) (z := fun _ => z) (fun _ _ => hz)
  exact ⟨m.movie (0 : ℝ) ⟨le_rfl, zero_le_one⟩, hz, fun _ h => Subtype.ext (h.unique hz x u)⟩

variable [HasMovieOperations]

theorem placeBinary_laysL (x y : DecoratedTangle (e false)) (b : Movie K u v) :
    InducedByPlacement (OperationPath.constant (slotL F u)).slot (fun a :
        Movie K x y => placeBinary F a b) :=
  (pairBox F x u).laysL b.val _
    (OperationPath.constant (slotL F u)).operationFamily.compatibleGauge
    (fun a => (placeBinary_spec F a b).box x u)

theorem placeBinary_laysR (a : Movie K x y) (u v : DecoratedTangle (e true)) :
    InducedByPlacement (OperationPath.constant (slotR F x)).slot (fun b :
        Movie K u v => placeBinary F a b) :=
  (pairBox F x u).laysR a.val _
    (OperationPath.constant (slotR F x)).operationFamily.compatibleGauge
    (fun b => (placeBinary_spec F a b).box x u)

theorem PictureFamily.placeBinary [T2Space P.X]
    {e : P.X → ∀ i, Background h (B i)} {c : P.X → Background h N}
    {F : ∀ p, Insertion (e p) (c p)}
    {x y : ∀ p, DecoratedTangle (e p false)} {u v : ∀ p, DecoratedTangle (e p true)}
    {a : ∀ p, Movie K (x p) (y p)} {b : ∀ p, Movie K (u p) (v p)}
    (ha : PictureFamily P s a) (hb : PictureFamily P s b) (hf : InsertionFamilyOn P s F)
      (ks : IsCompact s) :
    PictureFamily P s (fun p => placeBinary (F p) (a p) (b p)) :=
  (ha.screen.binaryPlaced hb.screen hf ks fun _ _ => placeBinary_spec ..).toPictureFamily

end

end OAI.Geometry.Skein.CylinderMovie
