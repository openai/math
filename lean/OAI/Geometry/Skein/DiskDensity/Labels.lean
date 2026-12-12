import OAI.Geometry.Skein.Cylinder.PhaseLifting
import OAI.Geometry.Skein.DiskDensity.Realization

/-!
Plotwise regular frames and labeled inputs characterize the operations realizing a given layout.
-/

/-! ## Name-localized criterion for a `Composition` and extraction -/

namespace OAI.Geometry.Skein.DiskDensity

noncomputable section

set_option backward.isDefEq.respectTransparency false

section
open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder

open SpatialAlgebra

variable {h : PhaseMode} {P : Topology.Prism}
  {I : Type} {X : I → Manifold.Collars.OrientedManifold 2} {Z : Manifold.Collars.OrientedManifold 2}
  {a : ∀ i, BoundaryPrism h (X i) P} {b : BoundaryPrism h Z P}

abbrev Label (b : BoundaryPrism h Z P) := ObjectFamily b.color

abbrev Label.flat (w : DiskDensity.Label b) (p : P) : ExtendedDecoration (b.get p) :=
  DecoratedTangle.flat (e := b.get p) (w.get p)

def Label.underlyingFrame (w : DiskDensity.Label b) (p : P) : DiskDensity.Frame Z :=
  (BoundaryPrism.mark w p).frame

namespace Label

lemma flat_pp (w : DiskDensity.Label b) : ExtendedDecorationPiecewiseSmooth w.flat :=
  DecoratedTanglePlot.flat (e := b.get) w.pp

lemma west (w : DiskDensity.Label b) (p : P) :
    Level (w.underlyingFrame p) (-1) (b.s.p p).w :=
  fun z => congrArg Fiber.frame ((w.flat p).west (z, -1) le_rfl)

lemma east (w : DiskDensity.Label b) (p : P) :
    Level (w.underlyingFrame p) 1 (b.t.p p).w :=
  fun z => congrArg Fiber.frame ((w.flat p).east (z, 1) le_rfl)

lemma straightNearEnds (w : DiskDensity.Label b) : StraightNearEnds w.underlyingFrame := by
  obtain ⟨d, pos, lt, k⟩ := flat_stops w.flat_pp
  exact ⟨d, pos, lt, fun p =>
    ⟨⟨b.s.p p, fun _ ht z => congrArg Fiber.frame ((k p).west (z, _) ht)⟩,
     ⟨b.t.p p, fun _ ht z => congrArg Fiber.frame ((k p).east (z, _) ht)⟩⟩⟩

abbrev dim (w : DiskDensity.Label b) : DiskDensity.Label b.forget := BoundaryPrism.forgetPhaseName w

lemma underlyingFrame_dim (w : DiskDensity.Label b) :
    w.dim.underlyingFrame = w.underlyingFrame := by
  funext p
  exact without_expected_type congrArg Field.frame (BoundaryPrism.mark_forgetPhase w p)

lemma bare_ext {b : BoundaryPrism .bare Z P} {w w' : DiskDensity.Label b}
    (e : ∀ p, SameOn (w.underlyingFrame p) (w'.underlyingFrame p) heightRange) : w = w' := by
  refine BoundaryPrism.mark_inj fun p => funext fun z => ?_
  by_cases hz : z.2 ∈ Band
  · refine Fiber.ext (e p z.2 (Ioo_subset_Icc_self hz) z.1) ?_
    exact (((w.flat p).phaseCondition z).unphased rfl).trans
      (((w'.flat p).phaseCondition z).unphased rfl).symm
  exact same_fixedEnds (w.flat p).fixedEnds (w'.flat p).fixedEnds z hz

end Label

def RealizesLayout (l : List (SlotTile P X Z)) (u : ∀ i, DiskDensity.Label (a i))
    (w : DiskDensity.Label b) :=
  ∀ p, Runs l p (fun i => (u i).underlyingFrame p) (w.underlyingFrame p)

namespace RealizesLayout

lemma dim (l : List (SlotTile P X Z)) (u : ∀ i, DiskDensity.Label (a i)) (w : DiskDensity.Label b) :
    RealizesLayout l (fun i => (u i).dim) w.dim ↔ RealizesLayout l u w := by
  unfold RealizesLayout
  simp only [Label.underlyingFrame_dim]

variable {l : List (SlotTile P X Z)} {u : ∀ i, DiskDensity.Label (a i)} {w : DiskDensity.Label b}

lemma framed (h : RealizesLayout l u w) : Framed l w.underlyingFrame :=
  framed_runs (fun i => (u i).straightNearEnds) w.straightNearEnds h

private lemma walk_from {x : P → ℝ} {d : EndpointFamily .bare Z P}
    (h : ∀ p, RealizesTiles l p (fun i => (u i).underlyingFrame p) (w.underlyingFrame p) (x p))
    (hd : ∀ p, Level (w.underlyingFrame p) (x p) (d.p p).w) :
    ComposableAlong (InputRect.endpointFamily (fun i => (a i).s)) (InputRect.endpointFamily
        (fun i => (a i).t)) d l b.t := by
  induction l generalizing x d with
  | nil =>
    exact EndpointFamily.bare_ext (funext fun p => spot_ext ((hd p).slice.symm.trans
      (((h p).nil.eq (left_mem_Icc.mpr (h p).le) (right_mem_Icc.mpr (h p).le)).trans
        (w.east p).slice)))
  | cons r l ih =>
    refine ⟨EndpointFamily.bare_ext (funext fun p => spot_ext ((hd p).slice.symm.trans ?_)),
      ih (fun p => (h p).tail) (fun p => ?_)⟩
    · refine ((h p).head.eq (left_mem_Icc.mpr (h p).head_base)
        (right_mem_Icc.mpr (h p).head_base)).trans ?_
      exact ((h p).head_fitsTile.send_level west_heightRange _ ((u r.i).west p)).slice
    · exact (h p).head_fitsTile.send_level east_heightRange _ ((u r.i).east p)

lemma walk (h : RealizesLayout l u w) :
    ComposableAlong (InputRect.endpointFamily (fun i => (a i).s)) (InputRect.endpointFamily
        (fun i => (a i).t)) b.s l b.t :=
  walk_from h w.west

end RealizesLayout

lemma RealizesLayout.output {a : ∀ i, BoundaryPrism .bare (X i) P} {b : BoundaryPrism .bare Z P}
    {l : List (SlotTile P X Z)} {u : ∀ i, DiskDensity.Label (a i)} {w w' : DiskDensity.Label b}
    (h : RealizesLayout l u w) (h' : RealizesLayout l u w') : w = w' :=
  Label.bare_ext fun p => (h p).same (h' p)
    ((w.west p).slice.trans (w'.west p).slice.symm)

abbrev evalLabel [Finite I] (t : Composition .spaced a b) (u : ∀ i, DiskDensity.Label (a i)) :
    DiskDensity.Label b :=
  t.operation.evaluate u

private lemma split {D : Type} {l : List D} {g : D → LittleDisks.LittleDisk ℝ}
    {x y : ℝ}
    (s : l.Pairwise fun i j => (g i).hi ≤ (g j).lo)
    (h : ∀ i ∈ l, (g i).hi ≤ x ∨ y ≤ (g i).lo) :
    ∃ a b, l = a ++ b ∧ (∀ i ∈ a, (g i).hi ≤ x) ∧ (∀ j ∈ b, y ≤ (g j).lo) := by
  induction l with
  | nil => exact ⟨[],[],rfl,by simp⟩
  | cons i l ih =>
    obtain ⟨f, s'⟩ := List.pairwise_cons.mp s
    obtain ⟨hi, h'⟩ := List.forall_mem_cons.mp h
    rcases hi with L|R
    · obtain ⟨a, b, rfl, ha, hb⟩ := ih s' h'
      exact ⟨i :: a, b, rfl, List.forall_mem_cons.mpr ⟨L, ha⟩, hb⟩
    · exact ⟨[],_,rfl,by simp,List.forall_mem_cons.mpr
        ⟨R, fun j hj => R.trans ((g i).lo_lt_hi.le.trans (f j hj))⟩⟩

section Bare

variable [Finite I] {a : ∀ i, BoundaryPrism .bare (X i) P} {b : BoundaryPrism .bare Z P}
  (t : Composition .spaced a b) (u : ∀ i, DiskDensity.Label (a i))

lemma bare_slot (r : SlotTile P X Z) (hr : r ∈ t.tiles) (p : P) (z)
    (hz : z.2 ∈ r.body p) :
    BoundaryPrism.mark (evalLabel t u) p z =
      (r.framePost p).push (BoundaryPrism.mark (u r.i) p) z := by
  rw [t.inputList.tiles] at hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  exact t.inputList.slot u p i z hz

lemma bare_fitsTile (r : SlotTile P X Z) (hr : r ∈ t.tiles) (p : P) :
    FitsTile r p ((u r.i).underlyingFrame p) ((evalLabel t u).underlyingFrame p) := by
  constructor
  · intro z hz hw
    by_contra off
    have e := (bare_slot t u r hr p z hz).trans ((r.framePost p).push_off _
      (mt ((r.box.rect p).post_range z).mp off))
    exact hw (congrArg Fiber.frame e)
  · intro x hx y
    have e := bare_slot t u r hr p ((r.framePost p).f (y, x)) (r.f_body.mpr hx)
    exact ((congrFun (congrArg Field.frame ((r.framePost p).pull_push (BoundaryPrism.mark _ p)))
          _).symm).trans
      (pullFrame_mono (congrArg Fiber.frame e.symm))

lemma bare_realizesLayout : RealizesLayout t.tiles u (evalLabel t u) := by
  refine fun p => ⟨t.fit.spaced rfl, by norm_num, fun r _ => r.left _,
    fun r hr => bare_fitsTile t u r hr p, ?_⟩
  intro x y _ _ _ free
  obtain ⟨l, m, eq, L, R⟩ := split (l := t.line) (g := fun i => (t.box i).height.get p)
    ((t.inputList.spaced rfl).imp fun h => h p) (fun i _ => free _ (t.box_mem i))
  have h := (t.inputList.orderedStack p).matchesEnds
  rw [eq] at h
  obtain ⟨d, hl, _⟩ := ComposableAlong.append_iff.mp h
  exact ⟨d.points.w, fun z hz b => congrArg Fiber.frame (t.inputList.gap u p eq hl (b, z)
    (fun i hi => (L i hi).trans hz.1)
    (fun i hi => hz.2.trans (R i hi)))⟩

end Bare

section Hue

variable [Finite I]

lemma realizesLayout_take (t : Composition .spaced a b) (u : ∀ i, DiskDensity.Label (a i)) :
    RealizesLayout t.tiles u (evalLabel t u) := by
  refine (RealizesLayout.dim ..).mp ?_
  have e : (evalLabel t u).dim = evalLabel t.forget (fun i => (u i).dim) :=
    (t.evaluate_forgetPhase u).symm
  rw [e]
  exact bare_realizesLayout t.forget _

lemma RealizesLayout.take {l : List (SlotTile P X Z)} {u : ∀ i, DiskDensity.Label (a i)}
    {w : DiskDensity.Label b}
    (g : RealizesLayout l u w) (fit : InputRect.Fit .spaced l) :
    ∃ t : Composition .spaced a b, t.tiles = l ∧ evalLabel t u = w := by
  cases h with
  | bare =>
    let t := Composition.bare l fit g.walk
    exact ⟨t, rfl, (realizesLayout_take t u).output g⟩
  | lifted =>
    have g' := (RealizesLayout.dim ..).mpr g
    let t := Composition.bare l fit g'.walk
    obtain ⟨v, ⟨e, h⟩, _⟩ := t.unique_lift u w ((realizesLayout_take t _).output g')
    exact ⟨v, without_expected_type congrArg Composition.tiles e, h⟩

lemma take_unique {t v : Composition .spaced a b} (u : ∀ i, DiskDensity.Label (a i))
    (e : t.tiles = v.tiles) (h : evalLabel t u = evalLabel v u) :
    t = v :=
  Composition.operation_evaluate_inj u e h

end Hue

lemma SlotTile.window (r : SlotTile P X Z) (p : P) (z : Z.X × ℝ) :
    (z.1 ∈ r.image p ∧ z.2 ∈ r.core p) ↔
      z ∈ range (bandIncl ∘ (r.box.rect p).placement.f) := by
  constructor
  · rintro ⟨⟨x, hx⟩, ht⟩
    have e := (r.interval p).f_inv z.2
    have k : (r.interval p).toHomothety⁻¹.f z.2 ∈ Band :=
      (r.f_core (p := p)).mp (by rw [e]; exact ht)
    exact ⟨(x, ⟨_, k⟩), Prod.ext hx e⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨_, rfl⟩, r.f_core.mpr y.2.prop⟩

lemma image_supportRegion_eq_windows (t : Composition .spaced a b) (p : P) :
    bandIncl '' (t.operation.supportRegion p : Set (cylinder Z).X) = windows t.tiles p := by
  let row (i : t.used) : SlotTile P X Z := ⟨i, t.box i⟩
  have e (i : t.used) :
      (t.operation.placement p i.prop : Manifold.Collars.OrientedEmbedding _ Z.cylinder.inside) =
        ((row i).box.rect p).placement :=
    (t.realizes p).placement i
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, hy⟩ := mem_iUnion.mp hy
    erw [e i] at hy
    obtain ⟨x, rfl⟩ := hy
    exact ⟨row i, t.box_mem i, ((row i).window ..).mpr ⟨x, rfl⟩⟩
  · rintro ⟨r, hr, h⟩
    rw [t.inputList.tiles] at hr
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
    obtain ⟨x, hx⟩ := ((row i).window ..).mp h
    erw [← e i] at hx
    exact ⟨_, t.operation.supportRegion_range i.prop p ⟨x, rfl⟩, hx⟩

end

open Manifold.Gluing Manifold.Cutting Set Function Filter _root_.Topology
open Skein TangleCategory EnhancedSewing FramedFamily PhasedTangle Cylinder SpatialAlgebra
  TransverseSlice

/-! Within one framed row, pull the wire back. -/

variable {k : ℕ} {B : OpenManifold k} {Z : Manifold.Collars.OrientedManifold 2} {P : Topology.Prism}

def PlotwiseRegular (F : P → TangleCategory.Frame B) :=
  ∀ᶠ q in plotFilter P.s, RegularFamily q.P B q.s (F ∘ q.r)

lemma PlotwiseRegular.regularAt {F : P → TangleCategory.Frame B} (h : PlotwiseRegular F) (p : P)
    (x) :
    RegularFrameAt B (F p) x :=
  ((at_plotFilter p h) ((0 : ℝ), x) rfl).slice rfl

lemma PlotwiseRegular.pin {F : P → TangleCategory.Frame Z.toOpenManifold}
    (h : PlotwiseRegular F) (small : ∀ᶠ z in cocompact Z.X, ∀ p, F p z = 0) :
    ∃ d : EndpointFamily .bare Z P, (fun p => (d.p p).w) = F := by
  obtain ⟨K, hK, hx⟩ := mem_cocompact.mp small
  have hs (p) : TangleCategory.support (F p) ⊆ K :=
    fun _ hz => not_not.mp fun hn => hz (hx hn p)
  choose a e using fun p => mk_spot (h.regularAt p)
    (hK.of_isClosed_subset (closed_of_regularFrameAt (h.regularAt p)) (hs p))
  refine ⟨⟨fun p => unphasedBoundary (a p), ?_⟩, funext e⟩
  apply markedPoint_plotFilter.mpr
  refine h.mono fun q hq => BoundaryFamilyOn.of_unphased ?_
  change SpotPlot _ _ _ (a ∘ q.r)
  have e' : (fun x => ((a ∘ q.r) x).w) = F ∘ q.r :=
    funext fun _ => e _
  refine ⟨e'.symm ▸ hq, K, hK, fun x _ => ?_⟩
  simp only [Function.comp_apply, e]
  exact hs _

lemma Label.promote (h : PhaseMode) {b : BoundaryPrism .bare Z P} (w : DiskDensity.Label b) :
    ∃ (c : BoundaryPrism h Z P) (w' : DiskDensity.Label c), w'.underlyingFrame =
      w.underlyingFrame := by
  cases h with
  | bare => exact ⟨_,w,rfl⟩
  | lifted =>
    obtain ⟨c, w', rfl, e⟩ := b.extendName w
    obtain rfl := eq_of_heq e
    exact ⟨_, w', (Label.underlyingFrame_dim w').symm⟩

variable {W : P → DiskDensity.Frame Z}

lemma PlotwiseRegular.spawn (h : PhaseMode) (pp : PlotwiseRegular W)
    (l r : EndpointFamily .bare Z P)
    (small : ∀ᶠ z in cocompact Z.X, ∀ p t, W p (z, t) = 0)
    {d : ℝ} (pos : 0 < d) (lt : d < 1)
    (L : ∀ p t, t ≤ -d → Level (W p) t (l.p p).w)
    (R : ∀ p t, d ≤ t → Level (W p) t (r.p p).w) :
    ∃ (b : BoundaryPrism h Z P) (w : DiskDensity.Label b), w.underlyingFrame = W := by
  let b := BoundaryPrism.bare l r
  have stop (p) : ConstantEnds (b.get p) (makeField (W p) 1) d := by
    constructor
    · intro z hz
      rw [gaugePull_one]
      exact Fiber.ext (L p _ hz _) (congrFun (l.get p).u_one z.1).symm
    · intro z hz
      rw [gaugePull_one]
      exact Fiber.ext (R p _ hz _) (congrFun (r.get p).u_one z.1).symm
  let g (p) : ExtendedDecoration (b.get p) :=
    ⟨makeField (W p) 1,
     fun z => ⟨pp.regularAt p z, fun _ => rfl, by simp⟩,
     small.mono fun _ h t => Fiber.ext (h p t) rfl,
     d, pos, lt, stop p⟩
  have hg : ExtendedDecorationPiecewiseSmooth g := by
    apply extendedDecoration_plotFilter.mpr
    filter_upwards [pp, boundary_plotFilter.mp b.piecewiseSmooth] with q hp hb
    exact ⟨hb, fun z hz => ⟨hp z hz, fun _ => rfl, by simp⟩,
      small.mono fun _ h a _ t => Fiber.ext (h _ t) rfl,
      d, pos, lt, fun a _ => stop _⟩
  let w : DiskDensity.Label b := ⟨fun p => (g p).act, hg.act⟩
  obtain ⟨c, w', e⟩ := w.promote h
  refine ⟨c, w', e.trans (funext fun p => ?_)⟩
  change (g p).act.flat.field.frame = _
  rw [ExtendedDecoration.act_extendedDecoration]

lemma PlotwiseRegular.slice (pp : PlotwiseRegular W) {t : ℝ} (h : ∀ p, Transverse (W p) t) :
    PlotwiseRegular (fun p => sliceW (W p) t) := by
  refine pp.mono fun q hp z hz => ?_
  exact RegularFamilyAt.pull (P := q.P) (A := Z.toOpenManifold) (B := infiniteCylinder Z)
    (F := fun y => (y.2, t)) (z := z)
    (hp _ hz) hz (smoothAt_snd.pair (smoothAt_const _)).smoothGermWithin (h _ _)

lemma PlotwiseRegular.through {F : P → TangleCategory.Frame Z.toOpenManifold}
    (pp : PlotwiseRegular F) :
    PlotwiseRegular (fun p => productFrame _ (F p)) := by
  refine pp.mono fun q hp z hz => ?_
  have g := hp (z.1, z.2.1) hz
  exact RegularFamilyAt.pull (P := q.P) (A := infiniteCylinder Z) (B := Z.toOpenManifold)
    (F := fun y => y.2.1) (z := z)
    g hz smoothAt_snd.fst.smoothGermWithin (fun hv => (g.surjective hz hv).comp surj_fst)

def uniformlyCompact (W : P → DiskDensity.Frame Z) :=
  ∀ᶠ z in cocompact Z.X, ∀ p, ∀ t ∈ heightRange, W p (z, t) = 0

lemma uniformlyCompact.slice {t : ℝ} (small : uniformlyCompact W) (ht : t ∈ heightRange) :
    ∀ᶠ z in cocompact Z.X, ∀ p, sliceW (W p) t z = 0 :=
  small.mono fun _ hz p => pullFrame_mono (b' := 0) (hz p _ ht)

lemma PlotwiseRegular.slice_strip (pp : PlotwiseRegular W) {t : ℝ} {K : Set ℝ} (ht : t ∈ K)
    (h : ∀ p, DiskDensity.Straight (W p) K) :
    PlotwiseRegular (fun p => sliceW (W p) t) :=
  pp.slice fun p => (h p).transverse ht (fun _ => pp.regularAt p _)

lemma PlotwiseRegular.crop (h : PhaseMode) (pp : PlotwiseRegular W) (small : uniformlyCompact W)
    {d : ℝ} (pos : 0 < d) (lt : d < 1)
    (L : ∀ p, DiskDensity.Straight (W p) (Icc (-1) (-d)))
    (R : ∀ p, DiskDensity.Straight (W p) (Icc d 1)) :
    ∃ (b : BoundaryPrism h Z P) (w : DiskDensity.Label b), ∀ p, SameOn (w.underlyingFrame p)
      (W p) heightRange := by
  have ld := left_mem_Icc.mpr (neg_le_neg lt.le)
  have rd := right_mem_Icc.mpr lt.le
  have pl := pp.slice_strip ld L
  have pr := pp.slice_strip rd R
  obtain ⟨l, le⟩ := pl.pin (small.slice west_heightRange)
  obtain ⟨r, re⟩ := pr.pin (small.slice east_heightRange)
  let left (p : P) := productFrame _ (sliceW (W p) (-1))
  let right (p : P) := productFrame _ (sliceW (W p) 1)
  let U (p : P) : DiskDensity.Frame Z := fun z =>
    if z.2 < -1 then left p z else if 1 < z.2 then right p z else W p z
  have eq (p) : SameOn (U p) (W p) heightRange := fun t ht z =>
    (ite_eq_right (not_lt_of_ge ht.1)).trans (ite_eq_right (not_lt_of_ge ht.2))
  have UL (p) : SameOn (U p) (left p) (Iic (-d)) := by
    intro t ht z
    rcases lt_or_ge t (-1) with a|a
    · exact ite_eq_left a
    exact (eq p t ⟨a, (mem_Iic.mp ht).trans (by linarith)⟩ z).trans
      ((L p).level ld ⟨a, ht⟩ z)
  have UR (p) : SameOn (U p) (right p) (Ici d) := by
    intro t ht z
    rcases lt_or_ge 1 t with a|a
    · exact (ite_eq_right (show ¬ t < -1 by linarith)).trans (ite_eq_left a)
    exact (eq p t ⟨(le_trans (by linarith) (mem_Ici.mp ht)), a⟩ z).trans
      ((R p).level rd ⟨ht, a⟩ z)
  have sm : ∀ᶠ z in cocompact Z.X, ∀ p t, U p (z, t) = 0 := by
    filter_upwards [small, small.slice west_heightRange, small.slice east_heightRange] with z k L R
      p t
    unfold U
    split
    · exact pullFrame_mono (b' := 0) (L p)
    split
    · exact pullFrame_mono (b' := 0) (R p)
    next hl hr => exact k p t ⟨le_of_not_gt hl, le_of_not_gt hr⟩
  suffices pu : PlotwiseRegular U by
    obtain ⟨b, w, e⟩ := pu.spawn h l r sm pos lt
      (fun p t ht => by rw [congrFun le p]; exact UL p t ht)
      (fun p t ht => by rw [congrFun re p]; exact UR p t ht)
    exact ⟨b, w, fun p => e.symm ▸ eq p⟩
  filter_upwards [pl.through, pr.through, pp] with q l r m z hz
  have ct : Tendsto (fun x => x.2.2) (fiberNhds q.s z) (𝓝 z.2.2) :=
    (continuous_snd.snd.tendsto z).mono_left nhdsWithin_le_nhds
  rcases lt_or_ge z.2.2 (-d) with h|h
  · exact (l z hz).congr ((ct.eventually (ge_mem_nhds h)).mono
      fun x hx => (UL _ _ hx _).symm)
  rcases lt_or_ge d z.2.2 with i|i
  · exact (r z hz).congr ((ct.eventually (le_mem_nhds i)).mono
      fun x hx => (UR _ _ hx _).symm)
  have mem : heightRange ∈ 𝓝 z.2.2 := Icc_mem_nhds ((neg_lt_neg lt).trans_le h) (i.trans_lt lt)
  exact (m z hz).congr ((ct.eventually mem).mono fun x hx => (eq _ _ hx _).symm)

variable {I : Type} {X : I → Manifold.Collars.OrientedManifold 2} {h : PhaseMode}
  {b : BoundaryPrism h Z P}

lemma Label.raw (w : DiskDensity.Label b) : PlotwiseRegular w.underlyingFrame :=
  (extendedDecoration_plotFilter.mp w.flat_pp).mono fun _ k z hz => (k.phaseCondition z
      hz).regularFrame

lemma PlotwiseRegular.slotTile (r : SlotTile P X Z) (pp : PlotwiseRegular W) :
    PlotwiseRegular (fun p => pullFrame (infiniteCylinder (X r.i)) (r.framePost p).f (W p)) := by
  filter_upwards [pp, r.box.placementPrism.piecewiseSmooth, height_plotFilter r.box.height] with q
    hp hw hg z hz
  have rect : RectFamily q.P q.s (r.box.rect ∘ q.r) := ⟨hw, hg⟩
  exact FiberwiseDiffeoAt.pull ⟨hz, rect.post z hz, (r.framePost (q.r z.1)).smoothAt z.2⟩ (hp _ hz)

lemma Label.compact (r : SlotTile P X Z) (w : DiskDensity.Label b) :
    IsCompact {z : P × (Z.X × ℝ) | z.2.2 ∈ r.body z.1 ∧ z.2 ∈ TangleCategory.support (w.underlyingFrame z.1)} := by
  let : CompactSpace P := isCompact_iff_compactSpace.mp P.cell.compact
  obtain ⟨K, hK, small⟩ := mem_cocompact.mp (flat_small w.flat_pp)
  have cl : IsClosed {z : P × (Z.X × ℝ) | z.2.2 ∈ r.body z.1} :=
    (isClosed_le (r.ct_lo.comp continuous_fst) continuous_snd.snd).inter
      (isClosed_le continuous_snd.snd (r.ct_hi.comp continuous_fst))
  refine (isCompact_univ.prod (hK.prod
        (show IsCompact heightRange from isCompact_Icc))).of_isClosed_subset
    (cl.inter (flat_support w.flat_pp)) (fun z hz => ⟨trivial, ?_, r.body_heightRange _ hz.1⟩)
  exact not_not.mp fun hn => hz.2 (congrArg Fiber.frame (small hn z.1 z.2.2))

lemma Label.slotTile_small (r : SlotTile P X Z) (w : DiskDensity.Label b)
    (pack : ∀ p z, z.2 ∈ r.body p → z ∈ TangleCategory.support (w.underlyingFrame p) → z.1 ∈ r.image p) :
    uniformlyCompact (fun p => pullFrame (infiniteCylinder (X r.i)) (r.framePost p).f
        (w.underlyingFrame p)) := by
  let K := (fun z => (z.1, z.2.1)) ''
    {z : P × (Z.X × ℝ) | z.2.2 ∈ r.body z.1 ∧ z.2 ∈ TangleCategory.support (w.underlyingFrame z.1)}
  let f (z : P × (X r.i).X) := (z.1, (r.place z.1).f z.2)
  have sub : K ⊆ range f := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx⟩ := pack z.1 z.2 hz.1 hz.2
    exact ⟨(z.1, x), Prod.ext rfl hx⟩
  have emb : IsOpenEmbedding f := place_embedding r.box.placementPrism.piecewiseSmooth
  have cp : IsCompact (f ⁻¹' K) := by
    rw [emb.isInducing.isCompact_iff, image_preimage_eq_of_subset sub]
    exact (w.compact r).image (continuous_fst.prodMk continuous_snd.fst)
  filter_upwards [(cp.image continuous_snd).compl_mem_cocompact] with x hx p t ht
  refine pullFrame_mono (b' := 0) (not_not.mp fun ne => hx ⟨(p, x),
    ⟨(p, (r.framePost p).f (x, t)), ⟨r.f_body.mpr ht, ne⟩, rfl⟩, rfl⟩)

open LittleDisks

lemma SlotTile.close (r : SlotTile P X Z) (p : P) {x y ε : ℝ}
    (hxy : dist x y < ε) :
    (r.interval p).f x ∈ strip ((r.interval p).f y) ε := by
  let u := r.interval p
  have le : u.r ≤ 1 := by linarith [u.bound, norm_nonneg u.c]
  refine Metric.mem_ball.mpr (lt_of_le_of_lt ?_ hxy)
  rw [dist_eq_norm, dist_eq_norm, Homothety.f, Homothety.f, add_sub_add_left_eq_sub,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos u.pos]
  exact mul_le_of_le_one_left (norm_nonneg _) le

lemma Framed.extract {l : List (SlotTile P X Z)} {w : DiskDensity.Label b}
    (hw : Framed l w.underlyingFrame) (sorted : l.Pairwise SlotTile.Before)
    {r : SlotTile P X Z} (hr : r ∈ l) :
    ∃ (a : BoundaryPrism h (X r.i) P) (u : DiskDensity.Label a),
      ∀ p, FitsTile r p (u.underlyingFrame p) (w.underlyingFrame p) := by
  let g := Layout.basic l sorted
  let U (p : P) := pullFrame (infiniteCylinder (X r.i)) (r.framePost p).f (w.underlyingFrame p)
  have feed (p) : FitsTile r p (U p) (w.underlyingFrame p) :=
    ⟨hw.pack r hr p, fun _ _ _ => rfl⟩
  obtain ⟨ε, pos, E⟩ := widths_exists hw.straight
  obtain ⟨d, ld, lt⟩ := exists_between (max_lt zero_lt_one (show 1-ε < 1 by linarith))
  obtain ⟨dpos, short⟩ := max_lt_iff.mp ld
  have L (p) : DiskDensity.Straight (U p) (Icc (-1) (-d)) := by
    obtain ⟨f, hf⟩ := E p _ (g.gap_lo hr p)
    refine ⟨pullFrame _ (r.place p).f f, ?_⟩
    rintro t ⟨t1, t2⟩
    exact (feed p).back_level ⟨t1, by linarith⟩ (hf _ (r.close p (y := -1)
      (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)))
  have R (p) : DiskDensity.Straight (U p) (Icc d 1) := by
    obtain ⟨f, hf⟩ := E p _ (g.gap_hi hr p)
    refine ⟨pullFrame _ (r.place p).f f, ?_⟩
    rintro t ⟨t1, t2⟩
    exact (feed p).back_level ⟨by linarith, t2⟩ (hf _ (r.close p (y := 1)
      (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)))
  obtain ⟨a, u, e⟩ := (w.raw.slotTile r).crop h (w.slotTile_small r (hw.pack r hr)) dpos lt L R
  exact ⟨a, u, fun p => ⟨(feed p).pack, e p⟩⟩

lemma MultiLayout.cast {n m : ℕ} {X : Fin n → Manifold.Collars.OrientedManifold 2}
    {Y : Fin m → Manifold.Collars.OrientedManifold 2}
    {b : ∀ j, BoundaryPrism h (Y j) P} {w : ∀ j, DiskDensity.Label (b j)}
    (g : MultiLayout P X Y)
    (hw : ∀ j, Framed (g.rows j) (w j).underlyingFrame) :
    ∃ (a : ∀ i, BoundaryPrism h (X i) P) (u : ∀ i, DiskDensity.Label (a i)),
      ∀ j, RealizesLayout (g.rows j) u (w j) := by
  obtain ⟨d, hd⟩ := g.assign (A := fun i => Σ a : BoundaryPrism h (X i) P, DiskDensity.Label a)
    (G := fun j r f => ∀ p, FitsTile r p (f.2.underlyingFrame p) ((w j).underlyingFrame p))
    fun j _ hr => let ⟨a, u, k⟩ := (hw j).extract (g.sorted j) hr; ⟨⟨a, u⟩, k⟩
  exact ⟨fun i => (d i).1, fun i => (d i).2,
    fun j p => (hw j).runs (g.sorted j) fun r hr => hd j r hr p⟩

end

end OAI.Geometry.Skein.DiskDensity
