import OAI.Geometry.Skein.Cylinder.BasicOperations
import OAI.Geometry.Skein.WeightedTangle.Crossing.StandardPosition

/-!
Strand profiles with stationary ends can be stacked by interpolating in the gaps. Restriction to a
strip recovers the corresponding layer.
-/

/-! ## Splicing braids -/

namespace OAI.Geometry.Skein.WeightedTangle.Crossing

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Manifold.Gluing Manifold.Cutting Set Filter Function _root_.Topology
open TangleCategory FramedFamily PhasedTangle FramedInsertion
open scoped ContDiff

open Cylinder CylinderReparam LittleDisks

variable {I : Type}

namespace Strand

lemma left_rest (s : Strand) {x : ℝ} (h : x ≤ -1) :
    s.framedPoint =ᶠ[𝓝 x] fun _ => s.framedPoint (-1) := by
  obtain ⟨r, d, t⟩ := s.constantNearEnds
  have f : far r false x := h.trans_lt (neg_lt_neg d.2)
  exact f.nhds.mono fun _ i => t _ _ i

lemma right_rest (s : Strand) {x : ℝ} (h : 1 ≤ x) :
    s.framedPoint =ᶠ[𝓝 x] fun _ => s.framedPoint 1 := by
  obtain ⟨r, d, t⟩ := s.constantNearEnds
  have f : far r true x := d.2.trans_le h
  exact f.nhds.mono fun _ i => t _ _ i

lemma rest {Z : Type} (f : ℝ → Z) (u v : Z)
    (l : ∀ x, x ≤ -1 → f =ᶠ[𝓝 x] fun _ => u)
    (r : ∀ x, 1 ≤ x → f =ᶠ[𝓝 x] fun _ => v) :
    ∃ d, InteriorRadius d ∧ ConstantNearEnds f d := by
  obtain ⟨a, ha, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds (l _ le_rfl))
  obtain ⟨b, hb, k⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (mem_nhdsWithin_of_mem_nhds (r _ le_rfl))
  obtain ⟨d, j, t⟩ := exists_between (show max (max 0 (-a)) b < 1 from
    max_lt (max_lt zero_lt_one (neg_lt.mp ha)) hb)
  simp only [max_lt_iff] at j
  refine ⟨d, ⟨j.1.1, t⟩, ?_⟩
  rintro (_|_) x m
  · refine Eq.trans ?_ (l _ le_rfl).eq_of_nhds.symm
    rcases le_or_gt x (-1) with y | y
    · exact (l _ y).eq_of_nhds
    exact h ⟨y, lt_trans m (neg_lt.mp j.1.2)⟩
  · refine Eq.trans ?_ (r _ le_rfl).eq_of_nhds.symm
    rcases le_or_gt 1 x with y | y
    · exact (r _ y).eq_of_nhds
    exact k ⟨lt_trans j.2 m, y⟩

variable (g : Interval)

lemma scale_smooth (u : Homothety ℝ) : ContDiff ℝ ∞ u.f :=
  contDiff_const.add (contDiff_const.mul contDiff_id)

lemma locally_constant_left (a : Strand) {x} (l : x ≤ g.lo) :
    a.framedPoint ∘ g.toHomothety⁻¹.f =ᶠ[𝓝 x] fun _ => a.framedPoint (-1) :=
  (scale_smooth _).continuous.continuousAt.eventually
    (a.left_rest ((g.low _).mpr l))

lemma locally_constant_right (a : Strand) {x} (r : g.hi ≤ x) :
    a.framedPoint ∘ g.toHomothety⁻¹.f =ᶠ[𝓝 x] fun _ => a.framedPoint 1 :=
  (scale_smooth _).continuous.continuousAt.eventually
    (a.right_rest ((g.high _).mpr r))

variable (f : OrderedPair)

private def concatenate (a b : Strand) (x : ℝ) :=
  if x ≤ f.l.hi then a.framedPoint (f.l.toHomothety⁻¹.f x)
    else b.framedPoint (f.r.toHomothety⁻¹.f x)

variable {a b : Strand} (e : a.framedPoint 1 = b.framedPoint (-1))
include e

private lemma knot :
    a.framedPoint ∘ f.l.toHomothety⁻¹.f =ᶠ[𝓝 f.l.hi] b.framedPoint ∘ f.r.toHomothety⁻¹.f :=
  (a.locally_constant_right _ le_rfl).trans (by rw [e]; exact (b.locally_constant_left _ f.le).symm)

private lemma concatenate_displacementProfile {x} (l : x ≤ f.l.hi) :
    concatenate f a b =ᶠ[𝓝 x] a.framedPoint ∘ f.l.toHomothety⁻¹.f := by
  rcases l.eq_or_lt with rfl|l
  · filter_upwards [knot f e] with y h
    rw [concatenate]; split; rfl; exact h.symm
  filter_upwards [gt_mem_nhds l] with y h
  exact ite_eq_left (le_of_lt h)

private lemma concatenate_r {x} (r : f.l.hi ≤ x) :
    concatenate f a b =ᶠ[𝓝 x] b.framedPoint ∘ f.r.toHomothety⁻¹.f := by
  rcases r.eq_or_lt with rfl|r
  · exact (concatenate_displacementProfile f e le_rfl).trans (knot f e)
  filter_upwards [lt_mem_nhds r] with y h
  exact ite_eq_right (not_le.mpr h)

private lemma concatenate_smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (u : FramedPoint → V) (p : ContDiff ℝ ∞ (u ∘ a.framedPoint))
      (q : ContDiff ℝ ∞ (u ∘ b.framedPoint)) :
    ContDiff ℝ ∞ (u ∘ concatenate f a b) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases le_total x f.l.hi with h|h
  · exact (p.comp (scale_smooth _)).contDiffAt.congr_of_eventuallyEq
      ((concatenate_displacementProfile f e h).fun_comp u)
  · exact (q.comp (scale_smooth _)).contDiffAt.congr_of_eventuallyEq
      ((concatenate_r f e h).fun_comp u)

private lemma concatenate_lo {x} (h : x ≤ f.l.lo) :
    concatenate f a b =ᶠ[𝓝 x] fun _ => a.framedPoint (-1) :=
  (concatenate_displacementProfile f e (h.trans f.l.lo_lt_hi.le)).trans
    (a.locally_constant_left _ h)

private lemma concatenate_hi {x} (h : f.r.hi ≤ x) :
    concatenate f a b =ᶠ[𝓝 x] fun _ => b.framedPoint 1 :=
  (concatenate_r f e (f.le.trans (f.r.lo_lt_hi.le.trans h))).trans (b.locally_constant_right _ h)

def stack : Strand where
  framedPoint := concatenate f a b
  smooth_position := concatenate_smooth f e _ a.smooth_position b.smooth_position
  smooth := concatenate_smooth f e _ a.smooth b.smooth
  constantNearEnds := rest _ (a.framedPoint (-1)) (b.framedPoint 1)
    (fun _ h => concatenate_lo f e (h.trans f.l.neg_one_le_lo))
    (fun _ h => concatenate_hi f e (f.r.hi_le_one.trans h))

lemma stack_displacementProfile {x} (l : x ≤ f.l.hi) :
    (stack f e).framedPoint =ᶠ[𝓝 x] a.framedPoint ∘ f.l.toHomothety⁻¹.f :=
  concatenate_displacementProfile f e l

lemma stack_r {x} (r : f.l.hi ≤ x) :
    (stack f e).framedPoint =ᶠ[𝓝 x] b.framedPoint ∘ f.r.toHomothety⁻¹.f :=
  concatenate_r f e r

lemma stack_lo {x} (l : x ≤ f.l.lo) :
    (stack f e).framedPoint =ᶠ[𝓝 x] fun _ => a.framedPoint (-1) :=
  concatenate_lo f e l

lemma stack_mid {x} (l : f.l.hi ≤ x) (r : x ≤ f.r.lo) :
    (stack f e).framedPoint =ᶠ[𝓝 x] fun _ => b.framedPoint (-1) :=
  (stack_r f e l).trans (b.locally_constant_left _ r)

lemma stack_hi {x} (r : f.r.hi ≤ x) :
    (stack f e).framedPoint =ᶠ[𝓝 x] fun _ => b.framedPoint 1 :=
  concatenate_hi f e r

end Strand

variable {p q r : EndpointConfig I} {σ τ : Equiv.Perm I}

structure Connects (u : Braid I) (p q : EndpointConfig I) (σ : Equiv.Perm I) : Prop where
  left (i) : (u.strands i).framedPoint (-1) = p.points i
  right (i) : (u.strands i).framedPoint 1 = q.points (σ i)

namespace Connects
variable {u v : Braid I} (j : Connects u p q σ) (k : Connects v q r τ)
variable (f : OrderedPair)
include j k

lemma collision (i) : (u.strands i).framedPoint 1 = (v.strands (σ i)).framedPoint (-1) :=
  (j.right i).trans (k.left _).symm

def stack : Braid I where
  strands i := Strand.stack f (j.collision k i)
  sep x := by
    intro a b e
    have e' : ((Strand.stack f (j.collision k a)).framedPoint x).pt =
      ((Strand.stack f (j.collision k b)).framedPoint x).pt := e
    rcases le_total x f.l.hi with h|h
    · rw [(Strand.stack_displacementProfile f _ h).eq_of_nhds,
          (Strand.stack_displacementProfile f _ h).eq_of_nhds] at e'
      exact u.sep _ e'
    rw [(Strand.stack_r f _ h).eq_of_nhds, (Strand.stack_r f _ h).eq_of_nhds] at e'
    exact σ.injective (v.sep _ e')

lemma stack_connects : Connects (j.stack k f) p r (σ.trans τ) :=
  ⟨fun i => ((Strand.stack_lo f (j.collision k i) f.l.neg_one_le_lo).eq_of_nhds).trans (j.left i),
   fun i => ((Strand.stack_hi f (j.collision k i) f.r.hi_le_one).eq_of_nhds).trans (k.right _)⟩

lemma stack_standard (bu : u.Standard) (bv : v.Standard) :
    (j.stack k f).Standard := by
  intro i x
  change ((Strand.stack f (j.collision k i)).framedPoint x).Standard
  rcases le_total x f.l.hi with h|h
  · rw [(Strand.stack_displacementProfile f _ h).eq_of_nhds]
    exact bu ..
  rw [(Strand.stack_r f _ h).eq_of_nhds]
  exact bv ..

end Connects

section slice
variable {s : WeightedTangle.Boundary Manifold.Collars.planeCylinder} {x : DecoratedTangle s}

/-- Transverse row on a slice. -/
def strip (x : DecoratedTangle s) (t : Band) : Frame DiskManifold :=
  pullFrame DiskManifold (fun y => (y, t)) (frame x)

lemma strip_eval (x : DecoratedTangle s) (t : Band) (y : Manifold.Collars.DiskPoint) (v : Plane) :
    strip x t y v = frame x (y, t) (v, 0) :=
  congrArg _ ((mapsTangent_id DiskManifold y v).pair (mapsTangent_const openBand t)).deriv_eq

lemma strip_support (x : DecoratedTangle s) (t : Band) (y : Manifold.Collars.DiskPoint) :
    y ∈ TangleCategory.support (strip x t) ↔ (y, t) ∈ TangleCategory.support (frame x) := by
  constructor
  · intro m n
    exact m (ContinuousLinearMap.ext fun v => by rw [strip_eval, n]; rfl)
  intro m n
  have sur : Surjective (frame x (y, t)) := (regularFrameAt_tangle x.tangle _).surjective m
  let L : ℝ →ₗ[ℝ] Plane :=
    ((frame x (y, t)).toLinearMap.comp (.inr ℝ _ _))
  have also : Surjective L := by
    intro w
    obtain ⟨⟨v, a⟩, rfl⟩ := sur w
    refine ⟨a, ?_⟩
    rw [show (v,a) = (v,0) + (0,a) by simp,map_add,← strip_eval,n,
      zero_apply, zero_add]
    rfl
  have := LinearMap.finrank_le_finrank_of_surjective also
  simp [Plane, Skein.Euclidean] at this

variable {u : Braid I}

private lemma tangent (s' : Strand) (m : ∀ t : Band, (s'.position t.val, t) ∈ TangleCategory.support (frame x))
    (t : Band) (a : ℝ) :
    frame x (s'.position t.val, t) (s'.slope t.val a, a) = 0 := by
  have n : MapsTangent openBand t a DiskManifold (fun v => s'.position v.val) (s'.slope t.val a) :=
    ((band_mapsTangent t).test (s'.position_smooth_position _)).revise (by rw [Strand.position_d]; rfl)
  obtain ⟨g, w, j⟩ := regularFrameAt_tangle x.tangle (s'.position t.val, t)
  have l := n.pair (mapsTangent_id openBand t a)
  have e := ((l.test w).congr (g := fun _ => 0) ?_).deriv_eq
  · erw [d_const, (j.self_of_nhds.2 (m _)).2] at e
    exact e.symm
  exact (l.smoothAt.continuous.eventually j).mono fun v k => k.1.mpr (m v)

variable [Finite I]

lemma realizes_iff :
    Crossing.Realizes x u ↔ ∀ t : Band, strip x t = (u.endpointsAt t.val).spots.w := by
  constructor
  · intro m t
    funext y
    rw [← u.pull]
    exact ContinuousLinearMap.ext fun v => by
      erw [strip_eval, m, pullFrame_eq, ContinuousLinearMap.comp_apply,
        ((mapsTangent_id DiskManifold y v).pair (mapsTangent_const R t.val)).deriv_eq]
      rfl
  intro m
  rintro ⟨y, t⟩
  have spot (i : I) (z : Band) : ((u.strands i).position z.val, z) ∈ TangleCategory.support (frame x) := by
    rw [← strip_support, m, EndpointConfig.supp]
    exact ⟨i, rfl⟩

  by_cases h : (y, t) ∈ TangleCategory.support (frame x)
  · rw [← strip_support, m, EndpointConfig.supp] at h
    obtain ⟨i, rfl⟩ := h
    apply ContinuousLinearMap.ext
    rintro ⟨v, a⟩
    erw [u.eval i t.val]
    let w := (u.strands i).slope t.val a
    change Plane at v; change ℝ at a
    change _ = ((u.strands i).framedPoint t.val).frame (v - w)
    erw [show (v,a) = (v-w,0)+(w,a) by simp,map_add,tangent _ (spot i),
      add_zero, ← strip_eval, m, EndpointConfig.eval]
    rfl
  rw [not_not.mp h]
  symm
  by_contra e
  obtain ⟨i, w⟩ := (u.support _).mp e
  change (u.strands i).position t.val = y at w
  subst y
  exact h (spot i t)

end slice

abbrev StackingBoundaries := Fin 3 → Configuration Manifold.Collars.planeDisk

namespace StackingBoundaries

abbrev source (d : StackingBoundaries) (i : Bool) : TangleCategory.Site :=
  spanSite Manifold.Collars.planeDisk (d (cond i 1 0)) (d (cond i 2 1))

abbrev target (d : StackingBoundaries) : TangleCategory.Site :=
  spanSite Manifold.Collars.planeDisk (d 0) (d 2)

variable (d : StackingBoundaries) (f : OrderedPair)

abbrev placements (f : OrderedPair) : Bool → Interval := Cylinder.both f.l f.r

private lemma pile :
    OrderedStack (fun i => Boundary.bare (d (cond i 1 0)) (d (cond i 2 1)))
      (Boundary.bare (d 0) (d 2)) [false, true] (placements f) := by
  have j :=
    OrderedStack.join (a := Boundary.bare (d 0) (d 1)) (b := Boundary.bare (d 1) (d 2)) rfl f
  convert! j using 1
  funext i
  cases i <;> rfl

def mix : Insertion (fun i => unphased (d.source i)) (unphased d.target) :=
  (pile d f).op

lemma mix_aim (i) :
    ((d.mix f).placements i).f = Prod.map id (placements f i).bandMap := rfl

lemma wide {k : ℕ} {P : OpenManifold k} {s : Set P.X} {u : P.X → OrderedPair}
    (h : OrderedPair.Family P s u) :
    InsertionFamilyOn P s (fun x => d.mix (u x)) :=
  OrderedStack.op_family (fun x => pile d (u x))
    (fun _ => ⟨.const _, .const _⟩) ⟨.const _, .const _⟩
    (fun | false => h.l | true => h.r)

lemma slide (g : OrderedPair) :
    InsertionFamily R (s := unitInterval) (fun t => d.mix (f.slide g t.val)) :=
  (d.wide (f.slide_family g)).family

/-- Index of a gap at height x. -/
inductive Gap (f : OrderedPair) (x : ℝ) : Fin 3 → Prop
  | left : x ≤ f.l.lo → Gap f x 0
  | seam : f.l.hi ≤ x → x ≤ f.r.lo → Gap f x 1
  | right : f.r.hi ≤ x → Gap f x 2

variable {f}

lemma value_in_gap {t : Band} {k} (g : Gap f t.val k) (x) (v) :
    ((d.mix f).insertRaw x).w (v, t) =
      pullFrame (cylinder Manifold.Collars.planeDisk) (B := DiskManifold) Prod.fst (d k).w
        (v, t) := by
  cases g with
  | left h =>
    refine (pile d f).gap_raw (s := []) (t := [false, true]) rfl (p := unphasedBoundary (d 0)) rfl
      (by simp) ?_ x
    rintro (_|_) _
    · exact h
    exact h.trans (f.l.lo_lt_hi.le.trans f.le)
  | seam h w =>
    refine (pile d f).gap_raw (s := [false]) (t := [true]) rfl (p := unphasedBoundary (d 1))
      ⟨rfl, rfl⟩ ?_ ?_ x
    · simpa only [List.mem_singleton, forall_eq] using! h
    · simpa only [List.mem_singleton, forall_eq] using! w
  | right h =>
    refine (pile d f).gap_raw (s := [false, true]) (t := []) rfl (p := unphasedBoundary (d 2))
      ⟨rfl, rfl, rfl⟩ ?_ (by simp) x
    rintro (_|_) _
    · exact f.le.trans (f.r.lo_lt_hi.le.trans h)
    exact h

lemma value_in_gap_act {t : Band} {k} (g : Gap f t.val k) (x) (v) :
    frame ((d.mix f).insert x) (v, t) =
      pullFrame (cylinder Manifold.Collars.planeDisk) (B := DiskManifold) Prod.fst (d k).w
        (v, t) := by
  rw [frame, Insertion.underlying_insert]
  exact d.value_in_gap g _ v

lemma mix_half (T : TangleOperations) :
    d.mix .half =
      binaryAt d.source (T.stack (d 0) (d 1) (d 2)) (C := d.target) := by
  obtain ⟨l, r, h⟩ := T.stack_eq (d 0) (d 1) (d 2)
  refine Insertion.unphased_ext ?_ (funext fun x => pushEndpoint_unique ?_ (h ..))
  · rintro (_|_)
    · exact (congrArg (Prod.map id) half_l_endpoint).trans l.symm
    · exact (congrArg (Prod.map id) half_r_endpoint).trans r.symm
  refine ⟨?_, ?_, d.value_in_gap ?_ _⟩
  · rw [← half_l_endpoint]
    exact (d.mix .half).pull_insertRaw x false
  · rw [← half_r_endpoint]
    exact (d.mix .half).pull_insertRaw x true
  · apply Gap.seam
    · change OrderedPair.half.l.f 1 ≤ 0
      rw [OrderedPair.half_l]
      norm_num
    · change 0 ≤ OrderedPair.half.r.f (-1)
      rw [OrderedPair.half_r]
      norm_num

lemma value_in_gap_strip {t : Band} {k} (g : Gap f t.val k) (x) :
    strip ((d.mix f).insert x) t = (d k).w := by
  funext y
  exact ContinuousLinearMap.ext fun v => by
    rw [strip_eval, value_in_gap_act d g]
    erw [pullFrame_fst]
    rfl

lemma mix_strip (f : OrderedPair) (x) (i) (t) :
    strip ((d.mix f).insert x) ((placements f i).bandMap t) =
      strip (x i) t := by
  let e := (d.mix f).placements i
  have r :
      pullFrame (cylinder Manifold.Collars.planeDisk) e.f (frame ((d.mix f).insert x)) =
        frame (x i) := by
    rw [frame, Insertion.underlying_insert]
    exact (d.mix f).pull_insertRaw (fun i => (x i).tangle) i
  funext y
  rw [strip, strip, ← r]
  symm
  have h : SmoothAt DiskManifold (cylinder Manifold.Collars.planeDisk) (fun z => (z, t)) y :=
    smoothAt_id.pair (smoothAt_const _)
  exact h.pullFrame_comp (place_here e _).smoothAt _

lemma enter (g : Interval) (t : Band) :
    g.lo < (g.bandMap t).val ∧ (g.bandMap t).val < g.hi :=
  ⟨g.mono t.prop.1, g.mono t.prop.2⟩

lemma mem_range (g : Interval) (t : Band) (l : g.lo < t.val) (h : t.val < g.hi) :
    t ∈ range g.bandMap := by
  let i := g.toHomothety⁻¹.f t.val
  have lt : -1 < i := lt_of_not_ge (mt (g.low _).mp (not_le.mpr l))
  have gt : i < 1 := lt_of_not_ge (mt (g.high _).mp (not_le.mpr h))
  exact ⟨⟨i, lt, gt⟩, Subtype.ext (g.f_inv _)⟩

lemma split (f : OrderedPair) (t : Band) :
    (∃ k, Gap f t.val k) ∨ ∃ i, t ∈ range (placements f i).bandMap := by
  rcases le_or_gt t.val f.l.lo with l|l
  · exact .inl ⟨_, .left l⟩
  rcases le_or_gt f.r.hi t.val with h|h
  · exact .inl ⟨_, .right h⟩
  rcases lt_or_ge t.val f.l.hi with u|u
  · exact .inr ⟨false, mem_range f.l t l u⟩
  rcases lt_or_ge f.r.lo t.val with v|v
  · exact .inr ⟨true, mem_range f.r t v h⟩
  exact .inl ⟨_, .seam u v⟩

end StackingBoundaries

variable [Finite I] {u v : Braid I}

abbrev bars (a : Fin 3 → EndpointConfig I) : StackingBoundaries :=
  fun k => (a k).spots

lemma mix_realizes (a : Fin 3 → EndpointConfig I)
    (j : Connects u (a 0) (a 1) σ) (k : Connects v (a 1) (a 2) τ)
    {x : ∀ i, DecoratedTangle (unphased ((bars a).source i))}
    (l : Crossing.Realizes (x false) u) (r : Crossing.Realizes (x true) v) (f : OrderedPair) :
    Crossing.Realizes (((bars a).mix f).insert x) (j.stack k f) := by
  apply realizes_iff.mpr
  intro t
  rcases StackingBoundaries.split f t with ⟨n,g⟩ | ⟨b,s,rfl⟩
  · rw [StackingBoundaries.value_in_gap_strip _ g]
    apply congrArg FramedPoints.w
    symm
    cases g with
    | left h =>
      exact EndpointConfig.same_spots (s := a 0) (.refl _) fun i =>
        ((Strand.stack_lo f (j.collision k i) h).eq_of_nhds.trans (j.left i)).symm
    | seam h m =>
      exact EndpointConfig.same_spots (s := a 1) σ fun i =>
        ((Strand.stack_mid f (j.collision k i) h m).eq_of_nhds.trans (k.left _)).symm
    | right h =>
      exact EndpointConfig.same_spots (s := a 2) (σ.trans τ) fun i =>
        ((Strand.stack_hi f (j.collision k i) h).eq_of_nhds.trans (k.right _)).symm
  rw [StackingBoundaries.mix_strip]
  cases b
  · rw [realizes_iff.mp l]
    symm
    apply congrArg FramedPoints.w
    apply EndpointConfig.same_spots (.refl _)
    intro i
    symm
    refine ((Strand.stack_displacementProfile f (j.collision k i)
      (StackingBoundaries.enter f.l s).2.le).eq_of_nhds).trans ?_
    exact congrArg (u.strands i).framedPoint (f.l.inv_cancel _)
  rw [realizes_iff.mp r]
  symm
  apply congrArg FramedPoints.w
  apply EndpointConfig.same_spots σ
  intro i
  symm
  refine ((Strand.stack_r f (j.collision k i)
    (f.le.trans (StackingBoundaries.enter f.r s).1.le)).eq_of_nhds).trans ?_
  exact congrArg (v.strands _).framedPoint (f.r.inv_cancel _)

end

end OAI.Geometry.Skein.WeightedTangle.Crossing
