import OAI.Geometry.Skein.FramedDisk.Linearization
import OAI.Geometry.Skein.PhasedTangle.IsotopyTransport

/-!
Local inverses and extension in the parameter direction realize families of disk germs by
placements, with control near stationary parameters.
-/

namespace OAI.Geometry.Skein.FramedDisk

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory SpatialAlgebra PhasedTangle EnhancedSewing LittleDisks Set Function
  Filter _root_.Topology

universe v u

open CouponArray OAI.Topology.Prism _root_.OAI.Geometry.Skein.FramedDisk.FramedFamily
open Manifold.Gluing
open _root_.OAI.Geometry.Skein.FramedFamily
open scoped ContDiff _root_.Manifold

namespace GermExtension

variable {P Q : Topology.Prism}
variable {f g : P → LocalMap}

abbrev SmoothSpace := vec Axis

def localInverse (f : LocalMap) (y : Axis) : Axis :=
  Classical.epsilon fun x => f x = y ∧ ∀ z, f z = y → ‖z‖ ≤ ‖x‖ → z = x

lemma localInverse_at (f : LocalMap) (x : Axis)
    (k : ∀ z, f z = f x → ‖z‖ ≤ ‖x‖ → z = x) : localInverse f (f x) = x := by
  have h :
      f (localInverse f (f x)) = f x ∧ ∀ z, f z = f x → ‖z‖ ≤ ‖localInverse f (f x)‖ → z =
        localInverse f (f x) :=
    Classical.epsilon_spec (p := fun a => f a = f x ∧ ∀ z, f z = f x → ‖z‖ ≤ ‖a‖ → z = a)
      ⟨x, rfl, k⟩
  exact (le_total ..).elim (k _ h.1) (fun l => (h.2 _ rfl l).symm)

abbrev extendParam (f : P → LocalMap) (z : P.E × Axis) := f (retractParam P z.1) z.2

lemma regular_extendParam (h : RegularGermFamily f) :
    ∀ᶠ q in coverFilter P, ∀ p ∈ q.v, FramedFamily.FiberwiseDiffeoAt (vec P.E) SmoothSpace SmoothSpace
      (extendParam f) q.v (p, 0) := by
  refine Eventually.mono h.smoothFamilyOn fun q H p hp =>
    ⟨hp, H p hp 0 rfl, (h.smoothFamilyOn.slice (retractParam P p) (mem_singleton 0)).localDiffeoAt ?_⟩
  rw [d_self]
  exact h.diff _

abbrev extendParam_localInverse (f : P → LocalMap) := extendParam (fun p => localInverse (f p))

lemma small_left {p : P.E} {s : Set P.E} (h : FramedFamily.FiberwiseDiffeoAt (vec P.E) SmoothSpace SmoothSpace
      (extendParam f) s (p, 0)) :
    «over» (extendParam_localInverse f) ∘ «over» (extendParam f) =ᶠ[FramedFamily.fiberNhds s (p, 0)] id := by
  obtain ⟨_, m, k⟩ := h.inj
  obtain ⟨r, rpos, l⟩ := (Metric.mem_nhdsWithin_iff (α := P.E × Axis)).mp m
  refine (Metric.mem_nhdsWithin_iff (α := P.E × Axis)).mpr ⟨r, rpos, fun x hx =>
    Prod.ext rfl (localInverse_at (f (retractParam P x.1)) x.2 ?_)⟩
  intro z e hz
  have a : (x.1, z) ∈ Metric.ball (p, (0 : Axis)) r := by
    refine lt_of_le_of_lt (b := dist x (p, 0)) ?_ hx.1
    simp only [Prod.dist_eq, dist_zero_right]
    exact max_le_max le_rfl hz
  exact congrArg Prod.snd (k (l ⟨a, hx.2⟩) (l hx) (Prod.ext rfl e))

lemma over_extendParam (h : RegularGermFamily f) (p : P.E) : «over» (extendParam f) (p, 0) = (p, 0) :=
  Prod.ext rfl (h.zero _)

lemma localInverse_smoothFamilyOn (h : RegularGermFamily f) :
    SmoothFamilyOn {0} (fun p => localInverse (f p)) := by
  refine (regular_extendParam h).mono fun q H p hp z ez => ?_
  obtain rfl : z = 0 := ez
  rw [← over_extendParam h p]
  exact ((H p hp).of_left (small_left (H p hp))).smoothGermWithin

lemma localInverse_left (h : RegularGermFamily f) :
    ∀ᶠ z in 𝓝 0, ∀ p, localInverse (f p) (f p z) = z :=
  SmoothFamilyOn.eventually_uniform ((regular_extendParam h).mono fun _ H p hp =>
    (small_left (H p hp)).mono fun _ e => congrArg Prod.snd e)

lemma localInverse_right (h : RegularGermFamily f) :
    ∀ᶠ z in 𝓝 0, ∀ p, f p (localInverse (f p) z) = z := by
  apply SmoothFamilyOn.eventually_uniform
  refine (regular_extendParam h).mono fun q H p hp => ?_
  rw [← over_extendParam h p]
  apply (H p hp).lift
  exact (small_left (H p hp)).mono fun z e =>
    congrArg (f (retractParam P z.1)) (congrArg Prod.snd e)

abbrev halfBall := Metric.closedBall (0 : Axis) (1/2)

lemma halfBall_compact : IsCompact halfBall := isCompact_closedBall ..

/-- A bump function. -/
structure Cutoff where
  toFun : Axis → ℝ
  smooth (z) : FramedFamily.SmoothAt SmoothSpace (vec ℝ) toFun z
  nearZero : ∀ᶠ z in 𝓝 0, toFun z = 1

def Cutoff.support (a : Cutoff) := {z : Axis | ¬ ∀ᶠ x in 𝓝 z, a.toFun x = 0}

def cutoffFilter := (𝓝 0).smallSets.comap Cutoff.support

instance : cutoffFilter.NeBot := by
  refine comap_neBot fun t ht => ?_
  obtain ⟨U, m, k⟩ := eventually_smallSets.mp ht
  let : SecondCountableTopology SmoothSpace.X := inferInstanceAs (SecondCountableTopology Axis)
  obtain ⟨b, s, _, z, h⟩ := bump SmoothSpace isOpen_interior.isClosed_compl isClosed_singleton
    (disjoint_compl_left_iff_subset.mpr
      (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr m)))
  rw [nhdsSet_singleton] at h
  exact ⟨⟨b, s, h⟩, k _ fun _ hx => interior_subset (by
    by_contra H
    exact hx (z.filter_mono (nhds_le_nhdsSet H)))⟩

lemma eventually_support_subset {U : Set Axis} (m : U ∈ 𝓝 0) :
    ∀ᶠ a in cutoffFilter, a.support ⊆ U :=
  tendsto_comap.eventually (eventually_smallSets.mpr ⟨U, m, fun _ => id⟩)

def localStep (a : Cutoff) (f g : LocalMap) (z : Axis) : Axis :=
  z + a.toFun z • (localInverse f (g z) - z)

lemma localStep_off {a : Cutoff} (f g : LocalMap) {z} (h : a.toFun z = 0) :
    localStep a f g z = z := by
  simp [localStep, h]

lemma localStep_nearZero {a : Cutoff} (f g : LocalMap) {z} (h : a.toFun z = 1) :
    localStep a f g z = localInverse f (g z) := by
  rw [localStep, h, one_smul, add_sub_cancel]

structure TransitionFamily (f g k : P → LocalMap) : Prop where
  smoothFamilyOn : SmoothFamilyOn univ k
  off (p) (z) : z ∉ halfBall → k p z = z
  zero (p) : k p 0 = 0
  germ : ∀ᶠ z in 𝓝 0, ∀ p, f p (k p z) = g p z

lemma TransitionFamily.pull {k : P → LocalMap} (h : TransitionFamily f g k) (r : Q ⟶ P) :
    TransitionFamily (fun q => f (r q)) (fun q => g (r q)) (fun q => k (r q)) :=
  ⟨h.smoothFamilyOn.pull r, fun _ => h.off _, fun _ => h.zero _, h.germ.mono fun _ i _ => i _⟩

lemma TransitionFamily.id : TransitionFamily f f (fun _ => id) :=
  ⟨.space, fun _ _ _ => rfl, fun _ => rfl, Eventually.of_forall fun _ _ => rfl⟩

lemma TransitionFamily.comp {k g' k' : P → LocalMap}
    (h : TransitionFamily f g k) (j : TransitionFamily g g' k') :
    TransitionFamily f g' (fun p => k p ∘ k' p) where
  smoothFamilyOn := h.smoothFamilyOn.compParam j.smoothFamilyOn fun _ _ _ => trivial
  off p z m := by rw [comp_apply,j.off p z m,h.off p z m]
  zero p := by rw [comp_apply,j.zero,h.zero]
  germ := by
    have i := j.smoothFamilyOn.near (mem_univ 0) fun p => (j.zero p).symm ▸ h.germ
    filter_upwards [i, j.germ] with z iz hz p
    exact (iz p p).trans (hz p)

lemma localSteps (h : RegularGermFamily f) (j : RegularGermFamily g) :
    ∀ᶠ a in cutoffFilter, TransitionFamily f g (fun p => localStep a (f p) (g p)) ∧
      ∀ p, f p = g p → localStep a (f p) (g p) = id := by
  obtain ⟨U, m, L⟩ := ((localInverse_smoothFamilyOn h).compParam j.smoothFamilyOn (by
    rintro p _ (rfl : _ = _)
    exact j.zero p)).spread (mem_singleton 0)
  have mv : halfBall ∈ 𝓝 0 := Metric.closedBall_mem_nhds _ (by norm_num)
  filter_upwards [eventually_support_subset m, eventually_support_subset mv,
      eventually_support_subset (localInverse_left h)] with a ma v r
  have out (p) (z) (n : z ∉ a.support) : localStep a (f p) (g p) z = z :=
    localStep_off _ _ ((not_not.mp n).self_of_nhds)
  refine ⟨⟨?_, fun p z d => out p z (fun i => d (v i)), ?_, ?_⟩, ?_⟩
  · refine Eventually.mono L fun q l p mp z _ => ?_
    by_cases b : z ∈ a.support
    · exact smoothAt_snd.smoothGermWithin.add
        (((a.smooth z).comp smoothAt_snd).smoothGermWithin.smul
        ((l p mp z (ma b)).sub smoothAt_snd.smoothGermWithin))
    · apply smoothAt_snd.smoothGermWithin.congr
      exact ((continuousWithinAt_snd (p := (p, z))).eventually
        (show ∀ᶠ x in 𝓝 z, a.toFun x = 0 from not_not.mp b)).mono fun _ e => (localStep_off _ _ e).symm
  · intro p
    rw [localStep_nearZero _ _ a.nearZero.self_of_nhds, j.zero, ← h.zero p]

    exact ((localInverse_left h).self_of_nhds p).trans (h.zero p).symm
  · have n :=
      j.smoothFamilyOn.near (mem_singleton 0) fun p => (j.zero p).symm ▸ localInverse_right h
    filter_upwards [n, a.nearZero] with z hz e p
    rw [localStep_nearZero _ _ e]
    exact hz p p
  · intro p e
    funext z
    by_cases i : z ∈ a.support
    · rw [localStep, ← e, r i p, sub_self, smul_zero, add_zero, id_eq]
    exact out p z i

def IsDiffeo (k : LocalMap) : Prop := ∃ e : Diffeo SmoothSpace SmoothSpace, ⇑e = k

lemma IsDiffeo.id : IsDiffeo id := ⟨.refl .., rfl⟩

lemma IsDiffeo.comp {k k' : LocalMap} (h : IsDiffeo k) (j : IsDiffeo k') : IsDiffeo (k ∘ k') :=
  let ⟨e, he⟩ := h
  let ⟨e', he'⟩ := j
  ⟨e'.trans e, show (⇑e ∘ ⇑e') = _ by rw [he, he']⟩

/-- A compact perturbation through identity is a diffeomorphism on every sufficiently thin
slice. -/
lemma isDiffeo_of_small {k : P → LocalMap} (h : TransitionFamily f g k)
    {w : P → ℝ} (d : PiecewiseSmooth w) (zero : ∀ p, w p = 0 → k p = id) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p, |w p| < ε → IsDiffeo (k p) := by
  suffices i : ∀ᶠ r in 𝓝 0, ∀ p, w p = r → IsDiffeo (k p) by
    obtain ⟨ε, pos, m⟩ := Metric.mem_nhds_iff.mp i
    exact ⟨ε, pos, fun p l => m (show w p ∈ Metric.ball 0 ε by simpa) p rfl⟩
  apply SmoothFamilyOn.eventually_uniform
  refine (d.and h.smoothFamilyOn).mono fun q ⟨D, L⟩ p hp => ?_
  have t : Tendsto Prod.fst (FramedFamily.fiberNhds q.v (p, (0 : ℝ))) (𝓝[q.v] p) :=
    continuousWithinAt_fst.tendsto_nhdsWithin (fun _ => id)
  by_cases e : w (retractParam P p) = 0
  · have m := FramedFamily.diffeoNearId_open (P := vec P.E) (A := SmoothSpace) (f := extendParam k) hp
      (fun _ => L p hp _ trivial) (congrFun (zero _ e)) halfBall_compact
      (Eventually.of_forall fun p => h.off (retractParam P p))
    exact (t.eventually m).mono fun _ ⟨g, k⟩ _ => ⟨g, funext k⟩
  · have u :
        Tendsto (fun z => w (retractParam P z.1)) (FramedFamily.fiberNhds q.v (p, (0 : ℝ)))
          (𝓝 (w (retractParam P p))) :=
      ((D p hp).continuous hp).tendsto.comp t
    have v := u.sub (continuousWithinAt_snd (p := (p, (0 : ℝ))))
    rw [sub_zero] at v
    exact (v.eventually_ne e).mono fun _ ne e => (ne (sub_eq_zero.mpr e)).elim

def subdivide (n i : ℕ) : interval ⟶ interval :=
  let r := min ((i : ℝ) / n) 1
  ⟨fun t => ⟨parameter t * r,
    mul_nonneg t.prop.1 (by unfold r; positivity),
    (mul_le_of_le_one_right t.prop.1 (min_le_right ..)).trans t.prop.2⟩,
   (piecewiseLinear (𝟙 interval)).mul r⟩

lemma subdivide_start (n t) : subdivide n 0 t = 0 :=
  Subtype.ext (show parameter t * min ((↑(0 : ℕ) : ℝ) / n) 1 = 0 by simp)

lemma subdivide_zero (n i) : subdivide n i 0 = 0 :=
  Subtype.ext (show (0 : ℝ) * _ = 0 from zero_mul _)

variable {n i : ℕ}

lemma tick_subdivide (hn : 0 < n) (hi : i ≤ n) (t) :
    parameter (subdivide n i t) = parameter t * (i / (n : ℝ)) :=
  congrArg (parameter t * ·) (min_eq_left ((div_le_one (by positivity)).mpr (by exact_mod_cast hi)))

lemma subdivide_end (hn : 0 < n) (t) : subdivide n n t = t :=
  Subtype.ext ((tick_subdivide hn le_rfl t).trans (by rw [div_self (by positivity), mul_one]))

lemma subdivide_gap (hn : 0 < n) (hi : i + 1 ≤ n) (t) :
    |parameter (subdivide n (i+1) t) - parameter (subdivide n i t)| ≤ 1 / (n : ℝ) := by
  rw [tick_subdivide hn hi, tick_subdivide hn (Nat.le_of_succ_le hi), ← mul_sub,
    ← sub_div, Nat.cast_add, Nat.cast_one, add_sub_cancel_left,
    abs_of_nonneg (mul_nonneg t.prop.1 (by positivity))]
  exact mul_le_of_le_one_left (by positivity) t.prop.2

def iterateSteps (a : Cutoff) (n : ℕ) (f : GermPath) (t : interval) : ℕ → LocalMap
  | 0 => id
  | i+1 => iterateSteps a n f t i ∘ localStep a (f (subdivide n i t)) (f (subdivide n (i+1) t))

abbrev SubdivisionData := Cutoff × ℕ

def composeSteps (u : SubdivisionData) (f : GermPath) (t : interval) := iterateSteps u.1 u.2 f t u.2

abbrev Span (P : Topology.Prism) := P.prod (interval.prod interval)

abbrev atLeftTime (F : P → GermPath) (x : Span P) := F (left x) (left (right x))

abbrev atRightTime (F : P → GermPath) (x : Span P) := F (left x) (right (right x))

structure GermLift (F : P → GermPath) (k : P → GermPath) : Prop where
  transitionFamily : TransitionFamily (fun x => F (left x) 0) (overTime F) (overTime k)
  isDiffeo (p t) : IsDiffeo (k p t)
  standardAtEnd (p t) : t = 0 ∨ (∀ s, F p s = F p 0) → k p t = id

variable {F : P → GermPath}

lemma composedSteps {a : Cutoff}
    (h : TransitionFamily (atLeftTime F) (atRightTime F) (fun x => localStep a (atLeftTime F x)
          (atRightTime F x)))
    (h0 : ∀ x, atLeftTime F x = atRightTime F x → localStep a (atLeftTime F x) (atRightTime F x) =
        id) :
    ∀ᶠ n in atTop, GermLift F (fun p => composeSteps (a, n) (F p)) := by
  have w :
      PiecewiseSmooth (fun x : Span P => parameter (right (right x)) -
          parameter (left (right x))) :=
    (PiecewiseSmooth.via (snd P (interval.prod interval))).post (fun x : ℝ × ℝ => x.2 - x.1)
      (contDiff_snd.sub contDiff_fst)
  obtain ⟨ε, pos, k⟩ := isDiffeo_of_small h w (fun x e => h0 x
    (congrArg (F (left x)) (Subtype.ext (sub_eq_zero.mp e).symm)))
  filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds pos),
    eventually_gt_atTop 0] with n he hn
  constructor
  · have pathSweep (i) :
        TransitionFamily (fun x : P.prod interval => F (left x) 0)
          (fun x => F (left x) (subdivide n i (right x)))
          (fun x => iterateSteps a n (F (left x)) (right x) i) := by
      induction i with
      | zero =>
        rw [show (fun x : P.prod interval => F (left x) (subdivide n 0 (right x))) =
          (fun x => F (left x) 0) by funext; rw [subdivide_start]]
        exact TransitionFamily.id
      | succ i ih =>
        exact ih.comp (h.pull (prodMap (𝟙 P) (liftProd (subdivide n i) (subdivide n (i+1)))))
    have v := pathSweep n
    simp only [subdivide_end hn] at v
    exact v
  · intro p t
    suffices ∀ i, i ≤ n → IsDiffeo (iterateSteps a n (F p) t i) from this n le_rfl
    intro i hi
    induction i with
    | zero => exact IsDiffeo.id
    | succ i ih =>
      exact (ih (Nat.le_of_succ_le hi)).comp
        (k (pair p (pair (subdivide n i t) (subdivide n (i+1) t))) ((subdivide_gap hn hi t).trans_lt he))
  · intro p t ht
    suffices ∀ i, iterateSteps a n (F p) t i = id from this n
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterateSteps, ih, id_comp]
      refine h0 (pair p (pair (subdivide n i t) (subdivide n (i+1) t))) ?_
      change F p (subdivide n i t) = F p (subdivide n (i+1) t)
      rcases ht with rfl|v
      · rw [subdivide_zero, subdivide_zero]
      · exact (v _).trans (v _).symm

lemma regular_pull (h : RegularGermFamily f) (r : Q ⟶ P) : RegularGermFamily (fun q => f (r q)) :=
  ⟨h.smoothFamilyOn.pull r, fun _ => h.zero _, fun _ => h.diff _⟩

abbrev subdivisionFilter : Filter SubdivisionData := cutoffFilter.curry atTop

lemma transitionFamily_composeSteps (d : RegularGermFamily (overTime F)) :
    ∀ᶠ u in subdivisionFilter, GermLift F (fun p => composeSteps u (F p)) :=
  have l : RegularGermFamily (atLeftTime F) :=
    regular_pull d (prodMap (𝟙 P) (fst interval interval))
  have r : RegularGermFamily (atRightTime F) :=
    regular_pull d (prodMap (𝟙 P) (snd interval interval))
  eventually_curry_iff.mpr ((localSteps l r).mono fun _ ⟨a, b⟩ => composedSteps a b)

structure SupportedDiffeo (k : LocalMap) : Prop where
  isDiffeo : IsDiffeo k
  off (z) : z ∉ halfBall → k z = z

variable {k : LocalMap}

lemma halfBall_mem : halfBall ⊆ unitBall := Metric.closedBall_subset_ball (by norm_num)

lemma eventually_outside_halfBall : ∀ᶠ x in cocompact Interior, coords x ∉ halfBall := by
  have h : IsCompact (fromCoords '' halfBall) := halfBall_compact.image_of_continuousOn
    (fun _ m => (here_fromCoords (halfBall_mem m)).continuous.continuousWithinAt)
  exact eventually_of_mem h.compl_mem_cocompact fun _ hx m => hx ⟨_, m, fromCoords_coords _⟩

lemma SupportedDiffeo.bij (h : SupportedDiffeo k) : Bijective k :=
  let ⟨e, v⟩ := h.isDiffeo
  v ▸ e.bijective

lemma SupportedDiffeo.unitBall (h : SupportedDiffeo k) (z) : k z ∈ unitBall ↔ z ∈ unitBall := by
  rw [← not_iff_not]
  constructor
  · intro m e
    have v := h.bij.1 (h.off _ (fun a => m (halfBall_mem a)))
    exact m (v.symm ▸ e)
  · intro m
    rwa [h.off _ (fun a => m (halfBall_mem a))]

def inducedPlacement (k : LocalMap) := FramedFamily.diffeoOrId interiorModel (fromCoords ∘ k ∘ coords)

lemma SupportedDiffeo.eq (h : SupportedDiffeo k) (x) :
    inducedPlacement k x = fromCoords (k (coords x)) := by
  have H (x) : LocalDiffeoAt interiorModel interiorModel (fromCoords ∘ k ∘ coords) x := by
    have v : LocalDiffeoAt SmoothSpace SmoothSpace k (coords x) :=
      let ⟨e, v⟩ := h.isDiffeo
      v ▸ localDiffeoAt_diffeo e _
    exact (here_fromCoords ((h.unitBall _).mpr (coords_mem _))).comp (v.comp (here_coords _))
  have L (x) : coords (fromCoords (k (coords x))) = k (coords x) :=
    coords_fromCoords ((h.unitBall _).mpr (coords_mem _))
  refine diffeoOrId_eq ⟨IsLocalDiffeomorph.diffeomorphOfBijective H ⟨?_, ?_⟩, fun _ => rfl⟩ _
  · intro x y e
    exact embedded.injective (h.bij.1 ((L x).symm.trans ((congrArg coords e).trans (L y))))
  · intro x
    obtain ⟨z, v⟩ := h.bij.2 (coords x)
    have m := (h.unitBall z).mp (v.symm ▸ coords_mem x)
    exact ⟨fromCoords z, by rw [comp_apply, comp_apply, coords_fromCoords m, v, fromCoords_coords]⟩

lemma SupportedDiffeo.stationary (h : SupportedDiffeo k) {x} (m : coords x ∉ halfBall) :
    inducedPlacement k x = x := by
  rw [h.eq, h.off _ m, fromCoords_coords]

lemma SupportedDiffeo.positive (h : SupportedDiffeo k) :
    Manifold.Orientation.PreservesOrientation diskCylinder.inside.orientation
      diskCylinder.inside.orientation (inducedPlacement k) := by
  let z : Axis := (0, 3/4)
  have N : dist z 0 = 3/4 := by norm_num [Prod.dist_eq,z]
  have m : coords (fromCoords z) ∉ halfBall := by
    rw [coords_fromCoords (Metric.mem_ball.mpr (N.trans_lt (by norm_num))), Metric.mem_closedBall,
        N]
    norm_num
  have i :
      Manifold.Orientation.PreservesOrientationAt diskCylinder.inside.orientation
        diskCylinder.inside.orientation (inducedPlacement k) (fromCoords z) :=
    ((Manifold.Orientation.PreservesOrientation.identity _).pointwise _).germ (eventually_of_mem
      ((here_coords _).continuous (halfBall_compact.isClosed.isOpen_compl.mem_nhds m))
      (fun _ e => (h.stationary e).symm))
  exact Manifold.Orientation.positive_of fun _ => i.extend interior_preconnected
    (fun _ _ => FramedFamily.localDiffeoAt_diffeo _ _) trivial trivial

abbrev boundaryIdentity : Diffeo diskCylinder.bd diskCylinder.bd := .refl ..

lemma inducedPlacement_isFamily {f : P → LocalMap} {b : P → Signature}
    (h : SmoothFamilyOn univ f) (d : ∀ p, SupportedDiffeo (f p)) (s : BackgroundPlot b) :
    ∀ᶠ q in coverFilter P, GaugedIsotopy (vec P.E) q.v (b ∘ retractParam P) (b ∘ retractParam P)
      (fun p => inducedPlacement (f (retractParam P p))) (fun _ => boundaryIdentity) 1 := by
  filter_upwards [h, retractParam_spec.backgroundPlot.mp s] with q L S
  refine IsotopyData.unphasedIsotopy rfl
    ⟨S, S, ?_, fun _ _ _ => (smoothAt_snd (B := diskCylinder.bd)).smoothGermWithin,
    fun p _ => (d (retractParam P p)).positive,
    (eventually_outside_halfBall.filter_mono (atInfinity_le diskCylinder)).mono (fun _ m p _ => (d (retractParam P p)).stationary m),
    Eventually.of_forall (fun _ _ _ => rfl),
    ((nearBoundary_tends diskCylinder).eventually eventually_outside_halfBall).mono (fun _ m p _ => (d (retractParam P p)).stationary m),
    fun _ _ => pullFrame_id _⟩
  intro p mp x
  have v : SmoothGermWithin ((vec P.E).prod interiorModel) SmoothSpace
      (fun z => f (retractParam P z.1) (coords z.2)) (Prod.fst ⁻¹' q.v) (p, x) :=
    (L p mp (coords x) trivial).comp (A := (vec P.E).prod interiorModel)
      (B := pairModel P.E Axis) (s := Prod.fst ⁻¹' q.v) (x := (p, x))
      (f := fun z : P.E × Interior => (z.1, coords z.2))
      (smoothAt_fst.pair ((here_coords x).smoothAt.comp
        (A := (vec P.E).prod interiorModel) (B := interiorModel) (x := (p, x)) (f := Prod.snd) smoothAt_snd)).smoothGermWithin mp self_mem_nhdsWithin
  exact ((here_fromCoords (((d (retractParam P p)).unitBall _).mpr (coords_mem x))).smoothAt.compOn
      v mp).congr
    (Eventually.of_forall fun z => ((d (retractParam P z.1)).eq z.2).symm)

open CylinderMovie

open scoped Classical in
def inducedUnary (b : Signature) (k : LocalMap) : Unary b b :=
  if h : SingleGaugedIsotopy b b (inducedPlacement k) boundaryIdentity 1 then h.insertion else
    selfOp _

lemma inducedUnary_spec {f : P → LocalMap} {b : P → Signature}
    (h : SmoothFamilyOn univ f) (d : ∀ p, SupportedDiffeo (f p)) (s : BackgroundPlot b) :
    InsertionPlot (fun p => inducedUnary (b p) (f p)) ∧
      ∀ p, ((inducedUnary (b p) (f p)).placements ()).f = inducedPlacement (f p) := by
  have w := inducedPlacement_isFamily h d s
  have c : ∀ p, SingleGaugedIsotopy (b p) (b p) (inducedPlacement (f p)) boundaryIdentity 1 :=
    SmoothFamilyOn.pieces (w.mono fun _ W _ m => W.one m)
  have e (p) : inducedUnary (b p) (f p) = (c p).insertion := dite_eq_left (c p)
  constructor
  · simp only [e]
    exact retractParam_spec.insertionPlot.mpr (w.mono fun _ W => W.insertionFamilyOn
        (fun x => c (retractParam P x)))
  · intro p; rw [e]; rfl

lemma inducedUnary_id (b) : inducedUnary b id = selfOp b := by
  unfold inducedUnary; split
  · have d : SupportedDiffeo id := ⟨.id, fun _ _ => rfl⟩
    unfold selfOp
    apply Insertion.eq_unit _ rfl
    exact funext fun x => (d.eq x).trans (fromCoords_coords _)
  · rfl

lemma GermLift.run {k : P → GermPath} {b : P → Signature} (h : GermLift F k)
    (s : BackgroundPlot b) :
    ExtendsGerms F (fun p t => inducedUnary (b p) (k p t)) := by
  have d (p t) : SupportedDiffeo (k p t) := ⟨h.isDiffeo p t, h.transitionFamily.off (pair p t)⟩
  obtain ⟨pp, e⟩ :=
    inducedUnary_spec h.transitionFamily.smoothFamilyOn (fun _ => d _ _)
      (s.reindex (piecewiseLinear (fst P interval)))
  have v (p t) :
      ((inducedUnary (b p) (k p t)).placements ()).f = inducedPlacement (k p t) := e (pair p t)
  refine ⟨pp, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [h.standardAtEnd p 0 (.inl rfl), inducedUnary_id]
  · intro j p t
    rw [h.standardAtEnd p t (.inr (j p)), inducedUnary_id]
  · intro p t
    rw [v, (d p t).eq, center_zero, show k p t 0 = 0 from h.transitionFamily.zero (pair p t),
        fromCoords_zero]
  · filter_upwards [h.transitionFamily.germ, unitBall_open.mem_nhds zero_in] with z hz m p t
    rw [coordMap, comp_apply, comp_apply, v, (d p t).eq, coords_fromCoords m,
      coords_fromCoords (((d p t).unitBall z).mpr m)]
    exact hz (pair p t)

instance : subdivisionFilter.NeBot := by
  refine ⟨fun e => ?_⟩
  have h : ∀ᶠ _ in subdivisionFilter, False := by rw [e]; exact eventually_bot
  exact (eventually_curry_iff.mp h).exists.choose_spec.exists.choose_spec

end GermExtension

open GermExtension in
theorem extend_germs : HasGermExtension :=
  ⟨SubdivisionData, subdivisionFilter, inferInstance, fun u b f t => inducedUnary b
      (composeSteps u f t),
   fun _ _ h s => (transitionFamily_composeSteps h).mono fun _ p => p.run s⟩

end

end OAI.Geometry.Skein.FramedDisk
