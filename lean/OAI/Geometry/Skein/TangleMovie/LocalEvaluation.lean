import OAI.Geometry.Skein.TangleMovie.EvaluationWithRegularEnds
import OAI.Geometry.Skein.TangleMovie.LocalRegularity

/-!
Extend a local movie to one with regular ends, keeping the same germ near the rectangle. The induced
map is independent of the extension up to chain homotopy and agrees with compact evaluation.
-/

/-! Common completion for all members of a family, with germ agreement. -/

namespace OAI.Geometry.Skein.TangleMovie.RegularEnds

noncomputable section

open Projection
open Set Filter Function
open scoped Classical _root_.Topology ContDiff
open Equivariant (AgreeOnBox)

variable {W Z : FramedSurface} {a b l r : ℝ}

def AgreeAt (W Z : FramedSurface) (p : SpaceTime) : Prop :=
   (p ∈ W.support ↔ p ∈ Z.support) ∧ (p ∈ W.support → W.conormal p = Z.conormal p)

/-- A germ of equivalence, ensured by our particular squeezing. -/
def AgreeNearBox (W Z : FramedSurface) (a b l r : ℝ) : Prop :=
   ∀p ∈ cube a b l r, ∀ᶠ u in 𝓝 p, AgreeAt W Z u

lemma AgreeNearBox.agreeOnBox (h : AgreeNearBox W Z a b l r) : Equivariant.AgreeOnBox W Z a b l r :=
   fun _ i _ j _ => (h _ ⟨i, j⟩).self_of_nhds

lemma AgreeNearBox.symm (h : AgreeNearBox W Z a b l r) : AgreeNearBox Z W a b l r :=
   fun p i => (h p i).mono fun _ e => ⟨e.1.symm, fun z => (e.2 (e.1.mpr z)).symm⟩

lemma AgreeNearBox.restrict (h : AgreeNearBox W Z a b l r) {c d s t}
    (i : a ≤ c)(j : d ≤ b)(g : l ≤ s)(k : t ≤ r) : AgreeNearBox W Z c d s t :=
  fun _ m => h _ ⟨Icc_subset_Icc i j m.1, Icc_subset_Icc g k m.2⟩

lemma AgreeNearBox.pullbackHorizontal {δ : ℝ} {g : ℝ→ℝ} (s : SmoothClip l r δ g) :
    AgreeNearBox W (RegularEnds.pullbackHorizontal W g) a b l r :=
  fun p i =>
    ((continuousAt_snd.fst (x := p)).eventually ((s.locally_id i.2).eventually_nhds)).mono
      fun _ m => ⟨(pullbackHorizontal.mem_iff _ m.self_of_nhds).symm,
          fun _ => (pullbackHorizontal.frame_eq m _).symm⟩

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {σ : J→FramedSurface} {K : Set J}
variable [FiniteDimensional ℝ J]

lemma eventually_regularSide
    (k : IsCompact K)
    {x : ℝ}
    (h : ∀p ∈ K, ∀t ∈ Icc a b,
         RegularAt σ p t x ∧ RegularFiber ((σ p).slice t).curve x) :
    ∀ᶠ y in 𝓝 x, ∀ p ∈ K, ∀ t ∈ Icc a b,
        RegularAt σ p t y ∧ RegularFiber ((σ p).slice t).curve y := by
  let N y (z : J×ℝ) := RegularAt σ z.1 z.2 y ∧ RegularFiber ((σ z.1).slice z.2).curve y
  exact (UpperCompactAt.near_uniform (P := N) (k.prod isCompact_Icc)
     (fun ⟨p, t⟩ m =>
       (continuous_swap.continuousAt (x := (x, p, t))).eventually
        ((h _ m.1 _ m.2).1.eventually_regular.and
         ((h _ m.1 _ m.2).1.eventually_regularFiber (h _ m.1 _ m.2).2)))).mono
    fun y g p u t v => g (p, t) ⟨u, v⟩

lemma exists_regular_collar
    (k : IsCompact K)
    (h : ∀p ∈ K, RegularBoxFamily σ p a b l r) :
    ∃δ : ℝ, 0 < δ ∧
      ∀ x ∈ Icc (l-δ) l ∪ Icc r (r+δ), ∀ p ∈ K, ∀t ∈ Icc a b,
         RegularAt σ p t x ∧ RegularFiber ((σ p).slice t).curve x := by
  obtain ⟨ε, u, y⟩ :=
    Metric.eventually_nhds_iff_ball.mp (eventually_regularSide k (a := a) (b := b) (x := l) (σ := σ)
      fun p i z m => ⟨(h p i).regularAt z m _ (left_mem_Icc.mpr (h p i).width_pos.le), (h p i).left z m⟩)
  obtain ⟨ν, v, w⟩ :=
    Metric.eventually_nhds_iff_ball.mp (eventually_regularSide k (a := a) (b := b) (x := r) (σ := σ)
      fun p i z m => ⟨(h p i).regularAt z m _ (right_mem_Icc.mpr (h p i).width_pos.le), (h p i).right z m⟩)
  refine ⟨min ε ν / 2, half_pos (lt_min u v), ?_⟩
  rintro x (⟨e,f⟩|⟨e,f⟩)
  · exact y x (by simp [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr f)];linarith [min_le_left ε ν])
  exact w x (by simp[Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr e)];linarith [min_le_right ε ν])

structure Extension (W Z : FramedSurface) (a b l r : ℝ) :
    Prop extends RegularEnds.RegularSides Z a b l r where
  agreeNearBox : AgreeNearBox W Z a b l r
  regular_slice (t : ℝ) (i : t ∈ Icc a b) (u : W.genericOn t l r) : Z.genericSlice t
  regular_seam {x : ℝ} (m : x ∈ Icc l r) (v : W.regularSide a b x) : Z.regularSide a b x

variable {p : J} {δ : ℝ} {g : ℝ→ℝ}

theorem exists_extension_of_collar
    (h : RegularBoxFamily σ p a b l r)
    (q : ∀ x ∈ Icc (l-δ) l ∪ Icc r (r+δ), ∀t ∈ Icc a b,
         RegularAt σ p t x ∧ RegularFiber ((σ p).slice t).curve x)
    (s : SmoothClip l r δ g) :
    let τ := fun z => pullbackHorizontal (σ z) g
    RegularEnds.RegularMovie τ p a b ∧ Extension (σ p) (τ p) a b l r := by
  let τ := fun z => pullbackHorizontal (σ z) g
  have pure(t : ℝ)(i : t ∈ Icc a b)
       (u : (σ p).genericOn t l r) : (τ p).genericSlice t := by
    intro x
    by_cases e : x ∈ Icc l r
    · exact pullbackHorizontal.sharp (s.locally_id e) (u x e)
    exact let m := regularFiber_params (pullbackHorizontal.regularFiber s.smooth
       (q (g x) (s.mapsTo_collar e) _ i).2 (x := x))
     FramedCurve.generic_of_regular _ _ m.1 m.2
  have n : RegularEnds.RegularMovie τ p a b := by
    refine ⟨fun t i => RegularSlice.of_regularAt (fun x => ?_) ?_, h.time_lt,
      pure _ (left_mem_Icc.mpr h.time_lt.le) h.bottom,
      pure _ (right_mem_Icc.mpr h.time_lt.le) h.top⟩
    · by_cases e : x ∈ Icc l r
      · exact pullbackHorizontal.regularAt s.smooth
           (by rw[show g x = x from (s.locally_id e).self_of_nhds];exact h.regularAt _ i _ e)
           (.inl (s.locally_id e))
      exact pullbackHorizontal.regularAt s.smooth (q _ (s.mapsTo_collar e) _ i).1
        (.inr (q _ (s.mapsTo_collar e) _ i).2)
    refine ⟨|l| + |r| + 1,(UpperCompactAt.near_uniform
      (P := fun z : J×ℝ => RegularFiber ((σ z.1).slice z.2).curve)
      (IsCompact.union (s := Icc (l-δ) l) (t := Icc r (r+δ)) isCompact_Icc isCompact_Icc)
      (fun x m => (q x m t i).1.eventually_regularFiber (q x m t i).2)).mono ?_⟩
    intro z y x e
    have v : x ∉ Icc l r := by
      rintro ⟨w, h⟩
      rcases le_total 0 x with d|d
      · rw [abs_of_nonneg d] at e;linarith [abs_nonneg l, le_abs_self r]
      rw [abs_of_nonpos d] at e;linarith [abs_nonneg r, neg_le_abs l]
    exact pullbackHorizontal.regularFiber s.smooth (y (g x) (s.mapsTo_collar v))
  have u(x : ℝ)(m : x ∈ Icc l r) (v : (σ p).regularSide a b x) :
        (τ p).regularSide a b x := fun t i=> pullbackHorizontal.regularFiber s.smooth <| by
          rw [show g x = x from (s.locally_id m).self_of_nhds]
          exact v t i
  have z : RegularEnds.RegularSides (τ p) a b l r :=
     ⟨n.pull (p := (0 : ℝ)) (r := fun _ => p) (Eventually.of_forall fun _ => contDiffAt_const),
       h.width_pos, u l (left_mem_Icc.mpr h.width_pos.le) h.left,
         u r (right_mem_Icc.mpr h.width_pos.le) h.right⟩
  exact ⟨n, ⟨z, AgreeNearBox.pullbackHorizontal s, pure, u _⟩⟩

/-- Global completion, works also for smooth families of pictures. -/
theorem exists_uniform_extension
    (k : IsCompact K) (h : ∀p ∈ K, RegularBoxFamily σ p a b l r) :
    ∃ τ : J→FramedSurface, ∀p ∈ K, RegularEnds.RegularMovie τ p a b ∧ Extension (σ p)
      (τ p) a b l r := by
  by_cases e : K.Nonempty
  case neg=> exact ⟨σ,fun _ i=> (e (nonempty_of_mem i)).elim⟩
  obtain ⟨δ, v, q⟩ := exists_regular_collar k h
  obtain ⟨g, s⟩ := exists_smoothClip (h _ e.some_mem).width_pos.le v
  exact ⟨_, fun _ m => exists_extension_of_collar (h _ m) (fun x i => q x i _ m) s⟩

theorem RegularBox.exists_extension (w : RegularBox W a b l r) : ∃ Z, Extension W Z a b l r :=
   let h := w.constantFamily
   let ⟨_, g⟩ :=
     exists_uniform_extension (σ := fun _ => W) (K := {(0 : ℝ)}) isCompact_singleton fun p _ => h p
   ⟨_, (g 0 rfl).2⟩

theorem BoxDeformation.exists_extension (h : BoxDeformation W Z a b l r) :
    ∃ X Y, Extension W X a b l r ∧ Extension Z Y a b l r ∧ RegularEnds.Deforms X Y a b l r := by
   obtain ⟨σ, u, rfl, rfl⟩ := h
   obtain ⟨τ, i⟩ := exists_uniform_extension (K := unitSegment) isCompact_Icc u
   refine ⟨_, _, (i _ zero_mem_unitSegment).2, (i _ one_mem_unitSegment).2, τ, ?_, rfl, rfl⟩
   intro v j
   exact let d := i _ j
     ⟨d.1, d.2.width_pos, d.2.left, d.2.right⟩

namespace Extension

variable (e : Extension W Z a b l r)
include e

lemma restrict_space {s t : ℝ} (j : s < t) (p : l ≤ s) (q : t ≤ r) (v : W.regularSide a b s)
    (w : W.regularSide a b t) :
    RegularEnds.RegularSides Z a b s t :=
   ⟨e.regular, j, e.regular_seam ⟨p, j.le.trans q⟩ v, e.regular_seam ⟨p.trans j.le, q⟩ w⟩

lemma restrict_time {c d : ℝ} (i : c < d) (p : a ≤ c) (q : d ≤ b)
    (v : W.genericOn c l r)
    (w : W.genericOn d l r) :
    RegularEnds.RegularSides Z c d l r :=
   ⟨⟨fun t m => e.movie.regularSlab t (Icc_subset_Icc p q m),
     i, e.regular_slice _ ⟨p, i.le.trans q⟩ v, e.regular_slice _ ⟨p.trans i.le, q⟩ w⟩, e.width_pos,
     fun _ m => e.left _ (Icc_subset_Icc p q m),
     fun _ m => e.right _ (Icc_subset_Icc p q m)⟩

end Extension

end

end OAI.Geometry.Skein.TangleMovie.RegularEnds

namespace OAI.Geometry.Skein.TangleMovie.RegularEnds

noncomputable section

open Projection
open Set Filter Function
open scoped Classical _root_.Topology ContDiff
open Equivariant (AgreeOnBox RegularSides)
open GenericProjection

variable {W Z : FramedSurface} {a b l r : ℝ}

namespace AgreeNearBox

variable (h : AgreeNearBox W Z a b l r)
include h

lemma pullback {f : ℝ→SpaceTime→SpaceTime} (u : SupportedIsotopy (Equivariant.RegularSides.constraints a b l r)
      f) (s : ℝ) :
    AgreeNearBox (W.pullback (f s)) (Z.pullback (f s)) a b l r := fun p i =>
  ((u.diffeomorphism s).smooth.continuous.continuousAt.eventually
      (h _ ((Equivariant.isotopy_mem_box_iff u s p).mpr i))).mono
    fun _ n => ⟨n.1, fun e => congrArg (fun w : SurfaceFrame => w ∘L (fderiv ℝ (f s) _)) (n.2 e)⟩

def agreementLocus (W Z : FramedSurface) : Set SpaceTime := interior (Set.ofPred (AgreeAt W Z))

/-- Restrict charts retaining the very functions. -/
def restrictChart (c : GenericProjection.SurfaceChart W) (Z : FramedSurface) :
    GenericProjection.SurfaceChart Z where
  domain := c.domain ∩ (c.parametrization ⁻¹' agreementLocus W Z)
  parametrization := c.parametrization
  coord := c.coord
  isOpen_domain := ContinuousOn.isOpen_inter_preimage
      (fun z i => (c.smooth_parametrization z i).continuousAt.continuousWithinAt)
      c.isOpen_domain isOpen_interior
  smooth_parametrization := fun _ i => c.smooth_parametrization _ i.1
  smooth_coord := fun _ i => c.smooth_coord _ i.1
  mapsTo := fun _ i => (interior_subset i.2).1.mp (c.mapsTo _ i.1)
  left_inv := fun _ i => c.left_inv _ i.1
  eventually_right_inv := fun _ i => (
    (isOpen_interior.eventually_mem i.2).and (c.eventually_right_inv _ i.1)).mono fun _ ⟨e, t⟩ j =>
      t ((interior_subset e).1.mpr j)
  rank := fun _ i => (interior_subset i.2).2 (c.mapsTo _ i.1) ▸ c.rank _ i.1
  tangent := fun _ i => (interior_subset i.2).2 (c.mapsTo _ i.1) ▸ c.tangent _ i.1

lemma mem_chartDomain (c : GenericProjection.SurfaceChart W) {x}
    (v : x ∈ c.domain) (y : c.parametrization x ∈ W.rectangle a b l r) :
    x ∈ (restrictChart c Z).domain :=
   ⟨v, mem_interior_iff_mem_nhds.mpr (h _ ⟨y.1.1, y.2⟩)⟩

lemma frame_eq {x : SpaceTime} (u : x ∈ W.rectangle a b l r) :
    W.conormal x = Z.conormal x :=
    (h _ ⟨u.1.1, u.2⟩).self_of_nhds.2 u.1.2

lemma morsePoint {x : SpaceTime} (i : x ∈ W.rectangle a b l r) (v : MorsePoint W x) :
    MorsePoint Z x := by
  obtain ⟨q, c, r, m, e, z⟩ := v
  exact ⟨h.frame_eq i ▸ q, restrictChart c Z, _, h.mem_chartDomain _ m (e.symm ▸ i), e, z⟩

omit h in
lemma timed {c : GenericProjection.SurfaceChart W} (v : c.Timed) :
    (restrictChart c Z).Timed := fun _ i => v _ i.1

lemma reidemeisterI {x : SpaceTime} (i : x ∈ W.rectangle a b l r) (k : ReidemeisterI W x) :
    ReidemeisterI Z x := by
  obtain ⟨c, t, u, m, e, p⟩ := k
  exact ⟨restrictChart c Z, _, timed u, h.mem_chartDomain _ m (e.symm ▸ i), e, p⟩

lemma reidemeisterII {x y : SpaceTime} (i : x ∈ W.rectangle a b l r) (j : y ∈ W.rectangle a b l r)
    (k : ReidemeisterII W x y) : ReidemeisterII Z x y := by
  obtain ⟨c, d, t, u, v, s, n, g, m, z, e, f, q, p⟩ := k
  exact ⟨restrictChart c Z, restrictChart d Z, t, u, v, s, timed n, timed g,
     h.mem_chartDomain _ m (e.symm ▸ i), h.mem_chartDomain _ z (f.symm ▸ j), e, f, q, p⟩

lemma reidemeisterIII {x y v : SpaceTime} (i : x ∈ W.rectangle a b l r)
    (j : y ∈ W.rectangle a b l r)
    (u : v ∈ W.rectangle a b l r) (k : ReidemeisterIII W x y v) : ReidemeisterIII Z x y v := by
  obtain ⟨c, d, L, t, p, q, s, n, g, t', m, z, w, e, f, l, o⟩ := k
  exact ⟨restrictChart c Z, restrictChart d Z, restrictChart L Z, t, p, q, s, timed n, timed g,
      timed t',
      h.mem_chartDomain _ m (e.symm ▸ i), h.mem_chartDomain _ z (f.symm ▸ j), h.mem_chartDomain _ w (l.symm ▸ u), e, f, l, o⟩

lemma tangent_iff {x y : SpaceTime} (i : x ∈ W.rectangle a b l r) (j : y ∈ W.rectangle a b l r) :
    Tangent W x y ↔ Tangent Z x y:=by simp only [Tangent,h.frame_eq i,h.frame_eq j]

lemma genericEvents (k : GenericProjection.GenericEvents W (W.rectangle a b l r)) :
    GenericProjection.GenericEvents Z (Z.rectangle a b l r) := h.agreeOnBox.support_eq ▸ {
  morse := fun _ i => fun l => h.morsePoint i (k.morse _ i ((h.frame_eq i).symm ▸ l))
  cusp := fun _ i => fun l m => h.reidemeisterI i (k.cusp _ i ((h.frame_eq i).symm ▸ l)
                                          ((h.frame_eq i).symm ▸ m))
  immersed_at_crossing := fun _ i _ j e => h.frame_eq i ▸ k.immersed_at_crossing _ i _ j e
  tangency := fun _ i _ j e t => h.reidemeisterII i j (k.tangency _ i _ j e
      ((h.tangent_iff i j).mpr t))
  triple := fun _ i _ j _ m t u n =>
    let r := k.triple _ i _ j _ m t u n
    ⟨(h.tangent_iff i j).not.mp r.1, h.reidemeisterIII i j m r.2⟩
  no_quadruple := k.no_quadruple }

lemma events_subset :
    events Z (Z.rectangle a b l r) ⊆ GenericProjection.events W (W.rectangle a b l r) := by
  rw [←h.agreeOnBox.support_eq]
  rintro _ ⟨p, ⟨m, z⟩, rfl⟩
  refine ⟨p, ⟨m, ?_⟩, rfl⟩
  rcases z with y|⟨q,n,e,j⟩|u
  · exact .inl ((h.frame_eq m).symm ▸ y)
  · exact .inr (.inl ⟨q, n, e, (h.tangent_iff m n).mpr j⟩)
  exact .inr (.inr u)

lemma elementary (k : Elementary W a b l r) : Elementary Z a b l r :=
  ⟨h.genericEvents k.1, k.2.anti h.events_subset⟩

lemma separatedMorse (k : SeparatedMorse W (W.rectangle a b l r)) :
    SeparatedMorse Z (Z.rectangle a b l r) := h.agreeOnBox.support_eq ▸
     (show SeparatedMorse Z (W.rectangle a b l r) from fun _ m l =>
        k _ m ((h.frame_eq m).symm ▸ l))

lemma boundary_eq : W.border a b l r = Z.border a b l r := by
  unfold FramedSurface.border
  rw [h.agreeOnBox.support_eq]

theorem hasTightSubdivision (p : RegularEnds.HasTightSubdivision W a b l r) :
    RegularEnds.HasTightSubdivision Z a b l r := by
  obtain ⟨p, u⟩ := p
  induction p with
  | @tile A B s t e x =>
     let v := Classical.choice (RegularEnds.ElementaryMap.nonempty_map x)
     let g := h.agreeOnBox.realizesMap v.realizesMap x.regular_ends.1 x.regular_ends.2
     let f : RegularTile A B s t := ⟨{ e.box with W := Z }, g.boundaryReadings,
       (by simpa only [h.agreeOnBox.support_eq, h.boundary_eq] using e.measure),
        h.agreeOnBox.thinBox e.thin⟩
     suffices r : RegularEnds.ElementaryTile f from ⟨Subdivision.tile f r, h.separatedMorse u⟩
     refine ⟨h.elementary x.diagram, ⟨h.agreeOnBox.good_slice e.boundary.wide.le e.boundary.west
           e.boundary.east _ e.boundary.start_mem x.regular_ends.1,
       h.agreeOnBox.good_slice e.boundary.wide.le e.boundary.west e.boundary.east _ e.boundary.end_mem x.regular_ends.2⟩, ?_⟩
     rw [show f.support = e.support from h.agreeOnBox.support_eq.symm, show f.border =
         e.border from h.boundary_eq.symm, x.disks]
  | vertical i j y z =>
     obtain ⟨_, _, _, p⟩ := RegularEnds.exists_evaluation i
     obtain ⟨_, _, _, q⟩ := RegularEnds.exists_evaluation j
     change _ ∧ _ at u
     exact (y (h.restrict le_rfl q.tiledMap.lt.le le_rfl le_rfl) u.1).vertical
       (z (h.restrict p.tiledMap.lt.le le_rfl le_rfl le_rfl) u.2)
  | horizontal i j y z =>
     obtain ⟨_, _, _, p⟩ := RegularEnds.exists_evaluation i
     obtain ⟨_, _, _, q⟩ := RegularEnds.exists_evaluation j
     change _ ∧ _ at u
     exact (y (h.restrict le_rfl le_rfl le_rfl q.tiledMap.wide.le) u.1).horizontal
       (z (h.restrict le_rfl le_rfl p.tiledMap.wide.le le_rfl) u.2)

end AgreeNearBox

theorem RegularBox.exists_generic_isotopy (w : RegularBox W a b l r) :
    ∃ f, SupportedIsotopy (Equivariant.RegularSides.constraints a b l r) f ∧ RegularEnds.HasTightSubdivision
      (W.pullback (f 1)) a b l r :=
   let ⟨_, z⟩ := w.exists_extension
   let ⟨_, u, p⟩ := z.toRegularSides.exists_generic_isotopy
   ⟨_, u, (z.agreeNearBox.symm.pullback u 1).hasTightSubdivision p⟩

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
variable {σ : J→FramedSurface} {p : J} {t x : ℝ}

lemma RegularBoxFamily.regularAt_pullback
 {f : J→SpaceTime→SpaceTime}
 (h : RegularBoxFamily σ p a b l r)
 (i : t ∈ Icc a b) (j : x ∈ Icc l r)
 (n : ContDiff ℝ ∞ (uncurry f)) (m : SmoothInvertible (f p))
 (z : ∀v, f p (t, x, v) ∈ cube a b l r)
 (c : ∃K, IsCompact K ∧ ∀ᶠ q in 𝓝 p, ∀e : SpaceTime, e.2 ∉ K→f q e = e) :
 RegularAt (fun j => (σ j).pullback (f j)) p t x := by
 apply RegularAt.of_framedLocus
 · intro v
   exact ((h.regularAt _ (z v).1 _ (z v).2).framedLocus _).pullback
      (Eventually.of_forall fun _ => contDiffAt_id) (Eventually.of_forall fun _ => n.contDiffAt)
      (m.surjective_fderiv _)
 obtain ⟨K, k, u⟩ := c
 obtain ⟨H, b, d⟩ := (h.regularAt t i x j).locally_bounded.locally_compact_bound
 refine ⟨_∪H, (k.image continuous_snd).union b,
      ((continuousAt_fst.fst (x := ((p, t), x))|>.eventually u).and d).mono ?_⟩
 rintro ⟨⟨z, v⟩, y⟩ ⟨q, e⟩ w i
 by_cases m : (y, w) ∈ K
 · exact .inl ⟨_, m, rfl⟩
 exact Or.inr (e (by
    change f z (v, y, w) ∈ (σ z).support at i
    rwa [q _ m] at i))

variable {f : ℝ→SpaceTime→SpaceTime}

lemma RegularBox.pullback (h : RegularBox W a b l r)
    (u : SupportedIsotopy (Equivariant.RegularSides.constraints a b l r) f)
    (p : ℝ) :
    RegularBoxFamily (fun z => W.pullback (f z)) p a b l r :=
  ⟨h.regularFamily.time_lt, h.regularFamily.width_pos,
   fun t i x j => (h.constantFamily p).regularAt_pullback i j u.smooth (u.diffeomorphism _)
      (fun v => (Equivariant.isotopy_mem_box_iff u _ _).mpr ⟨i, j⟩)
      (let ⟨_, k, m⟩ := u.compact_support
       ⟨_, k.image continuous_snd, Eventually.of_forall fun t p e => m t p fun i => e ⟨_, i, rfl⟩⟩),
    fun t i => regularFiber_of_fixed (h.regularFamily.left t i) fun v => u.fixes_outside p (t, l, v)
        fun e => e.2 (.inl rfl),
    fun t i => regularFiber_of_fixed (h.regularFamily.right t i) fun v => u.fixes_outside p
      (t, r, v)
        fun e => e.2 (.inr rfl),
    fun _ i=> by rw [Equivariant.pullback_slice u left_notMem_Ioo];exact h.regularFamily.bottom _ i,
    fun _ i=> by rw [Equivariant.pullback_slice u right_notMem_Ioo];exact h.regularFamily.top _ i⟩

lemma RegularBox.deforms (h : RegularBox W a b l r)
    (u : SupportedIsotopy (Equivariant.RegularSides.constraints a b l r) f) :
    BoxDeformation W (W.pullback (f 1)) a b l r :=
  ⟨_, fun t _ => h.pullback u t, by rw [u.at_zero]; exact W.pullback_id, rfl⟩

end

end OAI.Geometry.Skein.TangleMovie.RegularEnds

namespace OAI.Geometry.Skein.TangleMovie.RegularEnds

noncomputable section

open Projection
open Lee.Diagram
open Set Filter Function
open scoped Classical _root_.Topology ContDiff
open Equivariant (AgreeOnBox RegularSides MovieMap)
open GenericProjection

def RepresentsOnBox (W : FramedSurface) (a b l r : ℝ) {A B : OrientedBoundary}
    (f : Equivariant.MovieMap A B) :
    Prop :=
   RegularBox W a b l r ∧
     ∃ g, SupportedIsotopy (Equivariant.RegularSides.constraints a b l r) g ∧ RegularEnds.DirectEvaluation
       (W.pullback (g 1)) a b l r f

def OrdinaryOnBox (W : FramedSurface) (a b l r : ℝ) {A B : OrientedBoundary}
    (i : Lee.Diagram.MovieMap A B) :
    Prop :=
   ∃ Z, BoxDeformation W Z a b l r ∧ Projection.TiledMap true Z a b l r i

variable {a b l r : ℝ} {W Z : FramedSurface} {A B : OrientedBoundary}

namespace OrdinaryOnBox

variable {i j : Lee.Diagram.MovieMap A B}

lemma of_tiledMap
    (h : RegularBox W a b l r)
    (p : Projection.TiledMap true W a b l r i) :
    OrdinaryOnBox W a b l r i := ⟨W, PathCondition.ConnectedBy.refl h, p⟩

lemma regularBox (p:OrdinaryOnBox W a b l r i):RegularBox W a b l r:=p.choose_spec.1.first

lemma of_regularEnds (p : RegularEnds.RepresentsOrdinary W a b l r i) : OrdinaryOnBox W a b l r i :=
  ⟨_, p.choose_spec.1.boxDeformation, p.choose_spec.2⟩

lemma of_deforms (p : OrdinaryOnBox W a b l r i)
    (u : BoxDeformation Z W a b l r) : OrdinaryOnBox Z a b l r i :=
  ⟨_, u.trans p.choose_spec.1, p.choose_spec.2⟩

lemma of_equivalent (p : OrdinaryOnBox W a b l r i) (e : i.Homotopic j) :
    OrdinaryOnBox W a b l r j := ⟨_, p.choose_spec.1, p.choose_spec.2.eqv e⟩

private lemma regularEnds_of_agree
    (p : RegularEnds.RepresentsOrdinary W a b l r i)
    (v : Equivariant.AgreeOnBox W Z a b l r)
    (h : RegularEnds.RegularSides Z a b l r) :
    RegularEnds.RepresentsOrdinary Z a b l r i :=
  let ⟨_, j, x, _⟩ := p.sides.exists_generic_isotopy
  ⟨_, h.deforms j, (v.pullback j 1).tiledMap (p.tiledMap_of_subdivision (p.sides.deforms j) x)⟩

/-- Resolves into *any* infinite-range extension. -/
theorem extend_to_regularEnds
    (p : OrdinaryOnBox W a b l r i)
    (v : Equivariant.AgreeOnBox W Z a b l r)
    (h : RegularEnds.RegularSides Z a b l r) :
    RegularEnds.RepresentsOrdinary Z a b l r i := by
   obtain ⟨_, u, tie⟩ := p
   obtain ⟨X, _, q, z, tileR⟩ := u.exists_extension
   have k : RegularEnds.RepresentsOrdinary X a b l r i :=
     ⟨_, tileR, z.agreeNearBox.agreeOnBox.tiledMap tie⟩
   refine regularEnds_of_agree k (fun t m x e y => ?_) h
   have b := q.agreeNearBox.symm.agreeOnBox t m x e y;have c := v t m x e y
   exact ⟨b.1.trans c.1, fun i => (b.2 i).trans (c.2 (b.1.mp i))⟩

theorem unique
    (p : OrdinaryOnBox W a b l r i)
    (q : OrdinaryOnBox W a b l r j) : i.Homotopic j :=
  let ⟨_, x⟩ := p.regularBox.exists_extension
  (p.extend_to_regularEnds x.agreeNearBox.agreeOnBox x.toRegularSides).unique
    (q.extend_to_regularEnds x.agreeNearBox.agreeOnBox x.toRegularSides)

lemma tiledMap (p : OrdinaryOnBox W a b l r i) (o : HasTiling W a b l r) :
    Projection.TiledMap true W a b l r i :=
  let ⟨_, _, _, u⟩ := o
  let ⟨_, x⟩ := p.regularBox.exists_extension
  let r := (p.extend_to_regularEnds x.agreeNearBox.agreeOnBox x.toRegularSides).tiledMap
    ⟨_, _, _, x.agreeNearBox.agreeOnBox.tiledMap u⟩
  x.agreeNearBox.symm.agreeOnBox.tiledMap r

lemma tiledMap_of_subdivision
    (p : OrdinaryOnBox W a b l r i)
    (u : BoxDeformation W Z a b l r)
    (v : RegularEnds.Subdivision Z a b l r) : Projection.TiledMap true Z a b l r i :=
  let ⟨_, _, _, q⟩ := RegularEnds.exists_evaluation v
  (p.of_deforms u.symm).tiledMap ⟨_, _, _, q.tiledMap⟩

theorem of_agreeOnBox
    (p : OrdinaryOnBox W a b l r i)
    (v : Equivariant.AgreeOnBox W Z a b l r)
    (h : RegularBox Z a b l r) :
    OrdinaryOnBox Z a b l r i :=
  let ⟨_, j, y, _⟩ := p.regularBox.exists_generic_isotopy
  ⟨_, h.deforms j, (v.pullback j 1).tiledMap (p.tiledMap_of_subdivision (p.regularBox.deforms j) y)⟩

lemma realizesMap (p : OrdinaryOnBox W a b l r i) : Projection.RealizesMap W a b l r i :=
  let ⟨_, x⟩ := p.regularBox.exists_extension
  x.agreeNearBox.symm.agreeOnBox.realizesMap (p.extend_to_regularEnds x.agreeNearBox.agreeOnBox
      x.toRegularSides).realizesMap
    (fun _ _ => x.movie.regular_start _) (fun _ _ => x.movie.regular_end _)

lemma iff_regularEnds (k : RegularEnds.RegularSides W a b l r) :
    OrdinaryOnBox W a b l r i ↔ RegularEnds.RepresentsOrdinary W a b l r i :=
  ⟨fun p => p.extend_to_regularEnds (fun _ _ _ _ _ => ⟨Iff.rfl, fun _ => rfl⟩) k, of_regularEnds⟩

end OrdinaryOnBox

variable {f g : Equivariant.MovieMap A B}

lemma RepresentsOnBox.ordinary
    (s : RepresentsOnBox W a b l r f) :
    OrdinaryOnBox W a b l r f.ordinary :=
  let ⟨h, _, u, j⟩ := s
  ⟨_, h.deforms u, j.tiledMap⟩

/-- Comparison on any tangle movie, any endpoints. -/
theorem representsOnBox_iff_ordinary :
    RepresentsOnBox W a b l r f ↔ OrdinaryOnBox W a b l r f.ordinary := by
   refine ⟨RepresentsOnBox.ordinary, fun i => ?_⟩
   obtain ⟨_, p, t, _⟩ := i.regularBox.exists_generic_isotopy
   have q := i.tiledMap_of_subdivision (i.regularBox.deforms p) t
   obtain ⟨_, _, _, u⟩ := RegularEnds.exists_evaluation t
   cases q.boundaryReadings.west.boundary_eq u.tiledMap.boundaryReadings.west q.lt.le
   cases q.boundaryReadings.east.boundary_eq u.tiledMap.boundaryReadings.east q.lt.le
   exact ⟨i.regularBox, _, p, _, _, u, MovieMap.equivalent_iff_ordinary.mpr
      ((OrdinaryOnBox.of_tiledMap (i.regularBox.deforms p).symm.first u.tiledMap).unique
       (OrdinaryOnBox.of_tiledMap (i.regularBox.deforms p).symm.first q))⟩

namespace RepresentsOnBox

theorem unique
    (p : RepresentsOnBox W a b l r f)
    (q : RepresentsOnBox W a b l r g) : f.Equivalent g :=
  MovieMap.equivalent_iff_ordinary.mpr (p.ordinary.unique q.ordinary)

lemma of_deforms
    (p : RepresentsOnBox W a b l r f)
    (u : BoxDeformation Z W a b l r) :
    RepresentsOnBox Z a b l r f := representsOnBox_iff_ordinary.mpr (p.ordinary.of_deforms u)

lemma iff_regularEnds (p : RegularEnds.RegularSides W a b l r) :
    RepresentsOnBox W a b l r f ↔ RegularEnds.Represents W a b l r f :=
  representsOnBox_iff_ordinary.trans ((OrdinaryOnBox.iff_regularEnds p).trans
      RegularEnds.represents_iff_ordinary.symm)

theorem iff_compact (p : Equivariant.RegularSides W a b l r) :
    RepresentsOnBox W a b l r f ↔ Equivariant.Represents W a b l r f :=
  (iff_regularEnds (RegularSides.of_compact p)).trans (Represents.iff_compact p)

lemma boundary (k : RepresentsOnBox W a b l r f) :
    Projection.BoundaryReadings W a b l r f.source f.target :=
      k.ordinary.realizesMap.boundaryReadings

open OAI.Topology.AlexanderSpanier

theorem quantumDegree_eq (k : RepresentsOnBox W a b l r f) :
    f.quantumDegree = boundaryCard A B - χ (W.rectangle a b l r) :=
   k.ordinary.realizesMap.q_eq

theorem exists_representation (w : RegularBox W a b l r) :
    ∃ A B, ∃ f : Equivariant.MovieMap A B, RepresentsOnBox W a b l r f :=
  let ⟨_, u, j, _⟩ := w.exists_generic_isotopy
  let ⟨_, _, _, e⟩ := RegularEnds.exists_evaluation j
  ⟨_, _, _, w, _, u, RegularEnds.DirectEvaluation.of_evaluation e⟩

end RepresentsOnBox

variable {t x : ℝ} {i j : Lee.Diagram.MovieMap A B}
variable {C : OrientedBoundary}

theorem OrdinaryOnBox.vertical
    (p : OrdinaryOnBox W a t l r i) (q : OrdinaryOnBox W t b l r j) :
    i.target = j.source ∧ OrdinaryOnBox W a b l r (i.vcomp j) := by
  have k := p.regularBox.regularFamily;have w := q.regularBox.regularFamily
  have s : RegularBox W a b l r := k.vertical w
  obtain ⟨_, e⟩ := s.exists_extension
  have z :=
    p.extend_to_regularEnds (e.agreeNearBox.restrict le_rfl w.time_lt.le le_rfl le_rfl).agreeOnBox
     (e.restrict_time k.time_lt le_rfl w.time_lt.le k.bottom k.top)
  have g :=
    q.extend_to_regularEnds (e.agreeNearBox.restrict k.time_lt.le le_rfl le_rfl le_rfl).agreeOnBox
     (e.restrict_time w.time_lt k.time_lt.le le_rfl w.bottom w.top)
  have d := z.vertical g
  exact ⟨d.1, (OrdinaryOnBox.of_regularEnds d.2).of_agreeOnBox e.agreeNearBox.symm.agreeOnBox s⟩

theorem OrdinaryOnBox.horizontal {j : Lee.Diagram.MovieMap B C}
    (p : OrdinaryOnBox W a b l x i) (q : OrdinaryOnBox W a b x r j) :
    OrdinaryOnBox W a b l r (i.horizontalComp j) := by
  have k := p.regularBox.regularFamily;have w := q.regularBox.regularFamily
  have s : RegularBox W a b l r := k.horizontal w
  obtain ⟨_, e⟩ := s.exists_extension
  have z :=
    p.extend_to_regularEnds (e.agreeNearBox.restrict le_rfl le_rfl le_rfl w.width_pos.le).agreeOnBox
     (e.restrict_space k.width_pos le_rfl w.width_pos.le k.left k.right)
  have g :=
    q.extend_to_regularEnds (e.agreeNearBox.restrict le_rfl le_rfl k.width_pos.le le_rfl).agreeOnBox
     (e.restrict_space w.width_pos k.width_pos.le le_rfl w.left w.right)
  exact (OrdinaryOnBox.of_regularEnds (z.horizontal g)).of_agreeOnBox e.agreeNearBox.symm.agreeOnBox
    s

theorem RepresentsOnBox.vertical
    (p : RepresentsOnBox W a t l r f) (q : RepresentsOnBox W t b l r g) :
    ∃e, RepresentsOnBox W a b l r (f.vertical g e) := by
  have d := p.ordinary.vertical q.ordinary
  refine ⟨d.1, representsOnBox_iff_ordinary.mpr ?_⟩
  erw [MovieMap.ordinary_vertical]
  exact d.2

theorem RepresentsOnBox.horizontal {g : Equivariant.MovieMap B C}
    (p : RepresentsOnBox W a b l x f) (q : RepresentsOnBox W a b x r g) :
    RepresentsOnBox W a b l r (f.horizontal g) := by
  apply representsOnBox_iff_ordinary.mpr
  rw [MovieMap.ordinary_horizontal]; exact p.ordinary.horizontal q.ordinary

end

end OAI.Geometry.Skein.TangleMovie.RegularEnds
