import OAI.Geometry.Skein.SignedDisk.MovieMap.Perturbation
import OAI.Geometry.Skein.SignedDisk.Writhe.Splicing

/-!
Closing a movie against a reflected copy of its initial tangle proves conservation of the framing
index with blackboard ends.
-/

/-! We close a movie (with moving feet allowed) against a *fixed reflected copy of its bottom*,
routing the return wires with a profile at each side. Throughout the motion the return is
`HasBlackboardEnds` and has no crossings. -/

namespace OAI.Geometry.Skein.SignedDisk.Writhe

noncomputable section

open MovieMap Framing
open SignedMovie.Framing hiding framingNumber_formula
open Projection hiding zeroSurfaceColor boundaryCard
open Lee.Diagram (OrientedBoundary)
open Set Function Filter
open scoped Classical _root_.Topology ContDiff

variable {A B C A' B' : OrientedBoundary} {X Y Z : Tangle A B}
variable {L M : Projection.FramedCurve}

structure ReflectedClosure (m : Movie X Y) where
  blackboard : m.HasBlackboardEnds
  reflectionHeight : ℝ
  high : 6 < reflectionHeight
  support_bound : ∀ p ∈ MovieMap.support m.field, |p.2.2.1| < reflectionHeight - 5 ∧ |p.2.2.2| < reflectionHeight

variable {m : Movie X Y}

lemma reflectedClosure_exists (b : m.HasBlackboardEnds) : Nonempty (ReflectedClosure m) := by
  obtain ⟨K, c, k⟩ := m.movieFamily.uniformlyBounded
  obtain ⟨d, h⟩ := c.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨r, hr⟩ := exists_gt (max (d+5) 6)
  obtain ⟨u, v⟩ := max_lt_iff.mp hr
  refine ⟨b, r, v, fun p n => ?_⟩
  have e : ‖p.2.2‖ ≤ d := h _ (k 0 n)
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at e
  exact ⟨e.1.trans_lt (by linarith), e.2.trans_lt (by linarith)⟩

namespace ReflectedClosure

variable (R : ReflectedClosure m) {t x y z : ℝ}

private lemma mix_l (a b : ℝ) {s} (h : s ≤ -1) : mix a b s = a := by
  have e : weight s = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
  simp [mix, e]

private lemma mix_r (a b : ℝ) {s} (h : 1 ≤ s) : mix a b s = b := by
  have e : weight s = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  simp [mix, e]

private lemma mix_le {a b c : ℝ} (h : a ≤ c) (k : b ≤ c) (s) : mix a b s ≤ c :=
  (mix_mono h k s).trans (mix_self ..).le

private lemma le_mix {a b c : ℝ} (h : c ≤ a) (k : c ≤ b) (s) : c ≤ mix a b s :=
  (mix_self _ s).ge.trans (mix_mono h k s)

/-! ## Profile geometry -/

def rise (x : ℝ) : ℝ := mix (mix (-x) 0 (x + 2)) x (x - 2)

lemma rise_zero (c : |x| < 1) : rise x = 0 := by
  obtain ⟨l, r⟩ := abs_lt.mp c
  rw [rise, mix_l, mix_r] <;> linarith

lemma rise_abs (c : 3 < |x|) : rise x = |x| := by
  rcases lt_max_iff.mp c with p|n
  · rw [rise, mix_r, abs_of_nonneg] <;> linarith
  · rw [rise, mix_l, mix_l, abs_of_nonpos] <;> linarith

lemma rise_le (x) : rise x ≤ |x| :=
  mix_le (mix_le (neg_le_abs x) (abs_nonneg _) _) (le_abs_self _) _

lemma rise_ge (x) : -3 ≤ rise x := by
  rcases le_or_gt |x| 3 with c|c
  · exact le_mix (le_mix (neg_le_neg ((le_abs_self _).trans c)) (by norm_num) _)
      (abs_le.mp c).1 _
  · rw [rise_abs c]; linarith

def foldY (y : ℝ) : ℝ := mix y (2*R.reflectionHeight - y) (y - R.reflectionHeight)

def clock (t y : ℝ) : ℝ := mix t (-1) (y - R.reflectionHeight)

lemma low (l : y < R.reflectionHeight - 1) : R.foldY y = y ∧ ∀ t, R.clock t y = t := by
  have h : y - R.reflectionHeight ≤ -1 := by linarith
  exact ⟨mix_l _ _ h, fun _ => mix_l _ _ h⟩

lemma rear (b : R.reflectionHeight + 1 < y) :
    R.foldY y = 2*R.reflectionHeight - y ∧ ∀ t, R.clock t y = -1 := by
  have h : 1 ≤ y - R.reflectionHeight := by linarith
  exact ⟨mix_r _ _ h, fun _ => mix_r _ _ h⟩

lemma thirds (y : ℝ) :
    y < R.reflectionHeight - 1 ∨ R.reflectionHeight + 1 < y ∨ y ∈ Icc (R.reflectionHeight-1)
      (R.reflectionHeight+1) := by
  rcases lt_or_ge y (R.reflectionHeight - 1) with l|l
  · exact .inl l
  right
  exact (lt_or_ge (R.reflectionHeight + 1) y).imp_right (fun h => ⟨l, h⟩)

lemma foldY_le (y) : R.foldY y ≤ R.reflectionHeight + 1 := by
  rcases R.thirds y with l|b|g
  · rw [(R.low l).1]; linarith
  · rw [(R.rear b).1]; linarith
  · exact mix_le g.2 (by linarith [g.1]) _

def fold (p : SpaceTime) : SpaceTime :=
  (R.clock p.1 p.2.2.1, p.2.1, R.foldY p.2.2.1 - rise p.2.1, p.2.2.2)

lemma far (h : R.fold (t, x, y, z) ∈ MovieMap.support m.field) (g : y ∈ Icc (R.reflectionHeight-1)
      (R.reflectionHeight+1)) :
    3 < |x| := by
  have k : R.reflectionHeight-1 ≤ R.foldY y := le_mix g.1 (by linarith [g.2]) _
  have u : R.foldY y - rise x < R.reflectionHeight - 5 := (abs_lt.mp (R.support_bound _ h).1).2
  linarith [rise_le x]

lemma bound :
    ∃ K, IsCompact K ∧ ∀ p, R.fold p ∈ MovieMap.support m.field → p.2 ∈ K := by
  refine ⟨Icc (-(2*R.reflectionHeight)) (2*R.reflectionHeight) ×ˢ Icc (-R.reflectionHeight)
      (3*R.reflectionHeight) ×ˢ Icc (-R.reflectionHeight) R.reflectionHeight,
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc), ?_⟩
  rintro ⟨t, x, y, z⟩ h
  obtain ⟨a, b⟩ := R.support_bound _ h
  have l : -(R.reflectionHeight - 5) < R.foldY y - rise x := (abs_lt.mp a).1
  refine ⟨abs_le.mp ?_, show y ∈ Icc _ _ from ?_, abs_le.mp b.le⟩
  · change |x| ≤ _
    rcases le_or_gt |x| 3 with c|c
    · linarith [R.high]
    rw [rise_abs c] at l
    linarith [R.foldY_le y]

  · have k : -R.reflectionHeight < R.foldY y := by linarith [rise_ge x]
    rcases R.thirds y with u|u|u
    · rw [(R.low u).1] at k; exact ⟨k.le, by linarith [R.high]⟩
    · rw [(R.rear u).1] at k; exact ⟨by linarith [R.high], by linarith⟩
    · exact ⟨by linarith [u.1, R.high], by linarith [u.2, R.high]⟩

lemma rise_sm : ContDiff ℝ ∞ rise :=
  smooth_mix (smooth_mix contDiff_id.neg contDiff_const (contDiff_id.add contDiff_const))
    contDiff_id (contDiff_id.sub contDiff_const)

lemma foldY_sm : ContDiff ℝ ∞ R.foldY :=
  smooth_mix contDiff_id (contDiff_const.sub contDiff_id)
    (contDiff_id.sub contDiff_const)

lemma clock_sm (t) : ContDiff ℝ ∞ (R.clock t) :=
  smooth_mix contDiff_const contDiff_const (contDiff_id.sub contDiff_const)

lemma smooth : ContDiff ℝ ∞ R.fold :=
  (smooth_mix contDiff_fst contDiff_const
    (contDiff_snd.snd.fst.sub contDiff_const)).prodMk
    (contDiff_snd.fst.prodMk
      (((R.foldY_sm.comp contDiff_snd.snd.fst).sub
        (rise_sm.comp contDiff_snd.fst)).prodMk contDiff_snd.snd.snd))

lemma spatialFold (t x y z dx dy dz) :
    fderiv ℝ R.fold (t, x, y, z) (0, dx, dy, dz) =
      (deriv (R.clock t) y * dy, dx,
        deriv R.foldY y * dy - deriv rise x * dx, dz) := by
  let p : Space := (x, y, z)
  have inc : HasFDerivAt (fun v : Space => (t, v)) (.inr ℝ ℝ Space) p :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have d := (R.smooth.differentiable (by simp) _).hasFDerivAt.comp p inc
  have f := hasFDerivAt_fst (p := p) (𝕜 := ℝ)
  have g := hasFDerivAt_snd (p := p) (𝕜 := ℝ)
  have e := d.unique
    ((((R.clock_sm t).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p
        g.fst).prodMk
      (f.prodMk
        ((((R.foldY_sm.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p g.fst).sub
          ((rise_sm.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt p f)).prodMk
            g.snd)))
  exact DFunLike.congr_fun e (dx, dy, dz)

lemma spat_z (t x y z) :
    fderiv ℝ R.fold (t, x, y, z) (0, e₃) = (0, e₃) := by
  rw [e₃, R.spatialFold, mul_zero, mul_zero, mul_zero, sub_self]

lemma rise_deriv_zero (c : |x| < 1) : deriv rise x = 0 := by
  apply HasDerivAt.deriv
  refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
  have e : ∀ᶠ x in 𝓝 x, |x| < 1 :=
    (isOpen_lt continuous_id.abs continuous_const).eventually_mem c
  exact e.mono fun _ a => rise_zero a

lemma rise_deriv_ne (g : 3 < |x|) : deriv rise x ≠ 0 := by
  rcases lt_max_iff.mp g with e|e
  · have h : rise =ᶠ[𝓝 x] fun x => x :=
      (lt_mem_nhds e).mono fun _ a =>
        (rise_abs (lt_max_iff.mpr (.inl a))).trans
          (abs_of_nonneg (le_trans (by norm_num) a.le))
    rw [((hasDerivAt_id' x).congr_of_eventuallyEq h).deriv]
    norm_num
  · have h : rise =ᶠ[𝓝 x] fun x => -x :=
      ((isOpen_lt continuous_const continuous_id.neg).eventually_mem e).mono fun _ a =>
        (rise_abs (lt_max_iff.mpr (.inr a))).trans
          (abs_of_nonpos (neg_nonneg.mp (le_trans (by norm_num) a.le)))
    rw [((hasDerivAt_id' x).neg.congr_of_eventuallyEq h).deriv]
    norm_num

lemma low_deriv (l : y < R.reflectionHeight - 1) (t) :
    deriv R.foldY y = 1 ∧ deriv (R.clock t) y = 0 :=
  ⟨((hasDerivAt_id' y).congr_of_eventuallyEq
    ((gt_mem_nhds l).mono fun _ a => (R.low a).1)).deriv,
   ((hasDerivAt_const y t).congr_of_eventuallyEq
    ((gt_mem_nhds l).mono fun _ a => (R.low a).2 t)).deriv⟩

lemma rear_deriv (b : R.reflectionHeight + 1 < y) (t) :
    deriv R.foldY y = -1 ∧ deriv (R.clock t) y = 0 :=
  ⟨(((hasDerivAt_id' y).const_sub _).congr_of_eventuallyEq
    ((lt_mem_nhds b).mono fun _ a => (R.rear a).1)).deriv,
   ((hasDerivAt_const y _).congr_of_eventuallyEq
    ((lt_mem_nhds b).mono fun _ a => (R.rear a).2 t)).deriv⟩

/-- Hit y,z velocities freely, possibly changing requested x velocity. -/
lemma steer (h : R.fold (t, x, y, z) ∈ MovieMap.support m.field) (dy dz) :
    ∃ (dx : ℝ) (v : Space), fderiv ℝ R.fold (t, x, y, z) (0, v) = (0, dx, dy, dz) := by
  rcases R.thirds y with l|b|g
  · obtain ⟨a, c⟩ := R.low_deriv l t
    exact ⟨0, (0, dy, dz), by simp [R.spatialFold, c, a]⟩
  · obtain ⟨a, c⟩ := R.rear_deriv b t
    exact ⟨0, (0, -dy, dz), by simp [R.spatialFold, c, a]⟩
  · have n := rise_deriv_ne (R.far h g)
    refine ⟨-dy / deriv rise x, (-dy / deriv rise x, 0, dz), ?_⟩
    rw [R.spatialFold, mul_zero, mul_zero, mul_div_cancel₀ _ n, zero_sub, neg_neg]

lemma at_front (c : |x| < 1) (l : y < R.reflectionHeight - 1) (t z) :
    R.fold (t, x, y, z) = (t, x, y, z) := by
  simp [fold, (R.low l).1, (R.low l).2, rise_zero c]

lemma deriv_front (c : |x| < 1) (l : y < R.reflectionHeight - 1) (t z) :
    fderiv ℝ R.fold (t, x, y, z) = ContinuousLinearMap.id ℝ SpaceTime := by
  apply HasFDerivAt.fderiv
  refine (hasFDerivAt_id _).congr_of_eventuallyEq ?_
  have e : ∀ᶠ p in 𝓝 (t,x,y,z), |p.2.1| < 1 :=
    (isOpen_lt continuous_snd.fst.abs continuous_const).eventually_mem c
  filter_upwards [e, continuousAt_snd.snd.fst.eventually (gt_mem_nhds l)]
    with p u v using R.at_front u v _ _

def mirror (p : Space) : Space := (p.1, 2 * R.reflectionHeight - p.2.1, p.2.2)

def flipY (v : Space) : Space := (v.1, -v.2.1, v.2.2)

lemma mirror_twice (p : Space) : R.mirror (R.mirror p) = p := by simp [mirror]

lemma flipY_twice (v : Space) : flipY (flipY v) = v := by simp [flipY]

lemma at_rear (c : |x| < 1) (b : R.reflectionHeight + 1 < y) (t z) :
    R.fold (t, x, y, z) = (-1, R.mirror (x, y, z)) := by
  simp [fold, (R.rear b).1, (R.rear b).2, rise_zero c, mirror]

lemma deriv_rear (c : |x| < 1) (b : R.reflectionHeight + 1 < y) (t z v) :
    fderiv ℝ R.fold (t, x, y, z) (0, v) = (0, flipY v) := by
  obtain ⟨vx, vy, vz⟩ := v
  obtain ⟨u, w⟩ := R.rear_deriv b t
  simp [R.spatialFold, rise_deriv_zero c, u, w, flipY]

end ReflectedClosure

end

end OAI.Geometry.Skein.SignedDisk.Writhe

namespace OAI.Geometry.Skein.SignedDisk.Writhe

noncomputable section

open MovieMap Framing
open SignedMovie.Framing hiding framingNumber_formula
open Projection hiding zeroSurfaceColor boundaryCard
open Lee.Diagram (OrientedBoundary)
open Set Function Filter
open scoped Classical _root_.Topology ContDiff

variable {A B C A' B' : OrientedBoundary} {X Y Z : Tangle A B}
variable {L M : Projection.FramedCurve}

variable {m : Movie X Y}

namespace ReflectedClosure

variable (R : ReflectedClosure m) {t x y z : ℝ}

def surface := pullback R.fold m.field

abbrev slice (t) := restrict R.surface t

abbrev framedSlice (t) := sliceLink R.surface t

lemma only {p} (h : p ∈ MovieMap.support R.surface) : R.fold p ∈ MovieMap.support m.field :=
  follow_support (w := m.field) (D := fderiv ℝ R.fold p) rfl h

lemma there {t p} (h : p ∈ (R.framedSlice t).support) :
    R.fold (t, p) ∈ MovieMap.support m.field :=
  R.only (support_restrict h)

lemma read (t p v) :
    R.slice t p v = m.field (R.fold (t, p)) (fderiv ℝ R.fold (t, p) (0, v)) :=
  rfl

lemma at_front_s (c : |x| < 1) (l : y < R.reflectionHeight - 1) (t z) :
    R.surface (t, x, y, z) = m.field (t, x, y, z) := by
  rw [surface, pullback, R.at_front c l, R.deriv_front c l]; rfl

lemma front_now (c : |x| < 1) (l : y < R.reflectionHeight - 1) (t z) :
    R.slice t (x, y, z) = restrict m.field t (x, y, z) := by
  rw [slice, MovieMap.restrict, R.at_front_s c l]; rfl

lemma rear_now (c : |x| < 1) (b : R.reflectionHeight + 1 < y) (t z v) :
    R.slice t (x, y, z) v = X.field (R.mirror (x, y, z)) (flipY v) := by
  rw [R.read, R.at_rear c b, R.deriv_rear c b, ← m.bottom]
  rfl

lemma rear_here (c : |x| < 1) (b : R.reflectionHeight + 1 < y)
    (h : R.fold (t, x, y, z) ∈ MovieMap.support m.field) :
    R.mirror (x, y, z) ∈ MovieMap.support X.field := by
  rw [R.at_rear c b] at h
  rw [← m.bottom]
  exact (crosses_bot m).mem.mp h

/-! ## Transversality -/

lemma rank (h : R.fold (t, x, y, z) ∈ MovieMap.support m.field) :
    (R.fold (t, x, y, z) = (t, x, y, z) ∧ R.surface (t, x, y, z) = m.field (t, x, y, z)) ∨
    Surjective (R.slice t (x, y, z)) := by
  rcases le_or_gt 1 |x| with g|c
  · right
    intro u
    obtain ⟨dy, dz, e⟩ := (side_boundaryCollar R.blackboard (R.clock t y) g).span _ h u
    obtain ⟨dx, v, d⟩ := R.steer h dy dz
    exact ⟨v, by rw [R.read, d]; exact e dx⟩

  rcases R.thirds y with l|b|g
  · exact .inl ⟨R.at_front c l .., R.at_front_s c l ..⟩
  · right
    intro u
    obtain ⟨w, rfl⟩ := X.regularFamily.rank (R.rear_here c b h) u
    exact ⟨flipY w, by rw [R.rear_now c b, flipY_twice]⟩
  · linarith [R.far h g]

lemma boundedSurface_s : BoundedSurface R.surface := by
  obtain ⟨K, c, k⟩ := R.bound
  refine ⟨RegularFamily.etch m.regularFamily (fun _ => R.fold) (fun _ => fderiv ℝ R.fold)
    (R.smooth.comp contDiff_snd)
    (fun _ p => (R.smooth.differentiable (by simp) p).hasFDerivAt)
    (fun _ _ => rfl) ?_,
    K, c, fun p h => k p (R.only h)⟩
  rintro _ ⟨t, x, y, z⟩ h
  rcases R.rank h with ⟨e,f⟩|g
  · rw [e] at h
    rw [f]
    exact m.regularFamily.rank h
  · intro u; obtain ⟨v, rfl⟩ := g u; exact ⟨(0, v), rfl⟩

lemma crosses (c : TransverseSlice m.field t) : TransverseSlice R.surface t := by
  rintro ⟨x, y, z⟩ h
  have k := R.only h
  rcases R.rank k with ⟨e,f⟩|g
  · rw [e] at k
    rw [MovieMap.restrict, f]
    exact c _ k
  · exact g

lemma side (t y) (g : 1 ≤ |x|) : BlackboardFiber (R.framedSlice t) (x,y) := by
  have h := side_boundaryCollar R.blackboard (R.clock t y) g
  have at_xy (p : Space) (e : xy p = (x, y)) : ∃ z, p = (x, y, z) := by
    obtain ⟨a, b⟩ := Prod.ext_iff.mp e
    exact ⟨p.2.2, Prod.ext a (Prod.ext b rfl)⟩
  have mem (z) (n : (x, y, z) ∈ (R.framedSlice t).support) :
      (R.clock t y, x, R.foldY y - rise x, z) ∈ MovieMap.support m.field := by
    have k := R.there n
    exact k
  constructor
  · intro p m e
    obtain ⟨z, rfl⟩ := at_xy p e
    change PositiveHorizontal (R.slice t (x, y, z) e₃)
    rw [R.read, R.spat_z]
    exact h.blackboard (R.foldY y - rise x, z) (mem z m)
  · intro p m e q n f
    obtain ⟨z, rfl⟩ := at_xy p e
    obtain ⟨w, rfl⟩ := at_xy q f
    have eq : z = w :=
      (Prod.ext_iff.mp (h.unique (x₁ := (R.foldY y - rise x, z))
        (x₂ := (R.foldY y - rise x, w)) (mem z m) (mem w n) rfl)).2
    rw [eq]

lemma ridge (t) {v : TransversePlane} (c : |v.1| < 1)
    (g : v.2 ∈ Icc (R.reflectionHeight-1) (R.reflectionHeight+1)) :
    BlackboardFiber (R.framedSlice t) v := by
  refine BlackboardFiber.vacant ?_
  rintro ⟨x, y, z⟩ m rfl
  change |x| < 1 at c
  linarith [R.far (R.there m) g]

variable {v : TransversePlane}

/-! ## Center -/

lemma diagramLink_high (f : restrict m.field t = Z.field) (u : R.reflectionHeight - 1 ≤ v.2) :
    BlackboardFiber Z.diagramLink v := by
  refine BlackboardFiber.vacant ?_
  rintro p n rfl
  have i := support_restrict (x := t) (f.symm ▸ n.1)
  have b : p.2.1 < R.reflectionHeight - 5 := (abs_lt.mp (R.support_bound _ i).1).2
  change _ ≤ p.2.1 at u
  linarith

lemma low_equalContribution (f : restrict m.field t = Z.field)
    (c : |v.1| < 1) (l : v.2 < R.reflectionHeight - 1) :
    EqualContribution (R.framedSlice t) Z.diagramLink v := by
  refine front_equalContribution (s := R.slice t) c ?_
  rintro p rfl
  rw [← f]
  have i : ∀ᶠ q in 𝓝 p, |q.1| < 1 :=
    (isOpen_lt continuous_fst.abs continuous_const).eventually_mem c
  have j : ∀ᶠ q in 𝓝 p, q.2.1 < R.reflectionHeight - 1 :=
    (isOpen_lt continuous_snd.fst continuous_const).eventually_mem l
  filter_upwards [i, j] with q a b using R.front_now a b t q.2.2

lemma high_equalContribution (c : |v.1| < 1) (u : R.reflectionHeight - 1 ≤ v.2) (t w) :
    EqualContribution (R.framedSlice t) (R.framedSlice w) v := by
  rcases le_or_gt v.2 (R.reflectionHeight + 1) with k|b
  · exact .inr ⟨R.ridge t c ⟨u, k⟩, R.ridge w c ⟨u, k⟩⟩

  left
  rintro p rfl
  have i : ∀ᶠ q in 𝓝 p, |q.1| < 1 :=
    (isOpen_lt continuous_fst.abs continuous_const).eventually_mem c
  have j : ∀ᶠ q in 𝓝 p, R.reflectionHeight + 1 < q.2.1 :=
    (isOpen_lt continuous_const continuous_snd.fst).eventually_mem b
  filter_upwards [i, j] with q a k
  have e : R.slice t q = R.slice w q :=
    ContinuousLinearMap.ext (fun d =>
      (R.rear_now a k t _ d).trans (R.rear_now a k w _ d).symm)
  exact ⟨show R.slice t q ≠ 0 ↔ R.slice w q ≠ 0 by rw [e], e⟩

lemma rear_regularFiber (c : |v.1| < 1) (b : R.reflectionHeight + 1 < v.2)
    (d : X.Diagram) (t) :
    Writhe.RegularFiber (R.framedSlice t) v := by
  refine RegularFiber.transport d R.mirror (v.1, 2*R.reflectionHeight - v.2)
    (Function.LeftInverse.injective R.mirror_twice) one_ne_zero
    (neg_ne_zero.mpr one_ne_zero) one_ne_zero ?_
  rintro ⟨x, y, z⟩ n rfl
  change |x| < 1 at c
  change R.reflectionHeight + 1 < y at b
  refine ⟨R.rear_here c b (R.there n), rfl, ?_⟩
  change RescaledFrame _ _ _ (R.slice t (x, y, z)) (X.field _)
  constructor
  · rw [one_smul, R.rear_now c b]; simp [flipY, e₁]; rfl
  · rw [neg_one_smul, R.rear_now c b, ← map_neg]; simp [flipY, e₂]
  · rw [one_smul, R.rear_now c b]; simp [flipY, e₃]

lemma diagram (d : X.Diagram) : RegularProjection (R.framedSlice (-1)) := by
  refine regularProjection_iff.mpr (fun v => ?_)
  rcases le_or_gt 1 |v.1| with g|c
  · exact (R.side _ v.2 g).regularFiber
  rcases R.thirds v.2 with l|b|k
  · exact (R.low_equalContribution m.bottom c l).symm.regularFiber (regularProjection_iff.mp
        (diagramLink_diag d) v)
  · exact R.rear_regularFiber c b d _
  · exact (R.ridge _ c k).regularFiber

lemma exchangesFibers :
    ExchangesFibers (R.framedSlice (-1)) Y.diagramLink (R.framedSlice 1) X.diagramLink := by
  intro v
  rcases le_or_gt 1 |v.1| with g|c
  · exact .inl ⟨.inr ⟨R.side _ v.2 g, R.side _ v.2 g⟩,
      .inr ⟨(side_blackboardFiber R.blackboard.top g).diagramLink, (side_blackboardFiber R.blackboard.bot g).diagramLink⟩⟩
  rcases lt_or_ge v.2 (R.reflectionHeight - 1) with l|u
  · exact .inr ⟨R.low_equalContribution m.bottom c l, (R.low_equalContribution m.top_eq c l).symm⟩
  · exact .inl ⟨R.high_equalContribution c u _ _,
      .inr ⟨R.diagramLink_high m.top_eq u, R.diagramLink_high m.bottom u⟩⟩

end ReflectedClosure

/-- Conservation of diagram Ω. -/
theorem conserved (b : m.HasBlackboardEnds) (d : X.Diagram) (e : Y.Diagram) :
    omega X.diagramLink = omega Y.diagramLink := by
  obtain ⟨R⟩ := reflectedClosure_exists b
  have s := R.boundedSurface_s
  have r := R.crosses (crosses_bot m)
  have u := R.crosses (crosses_top m)
  have j : PushOff.RegularFramedLink (R.framedSlice (-1)) := s.compact r
  have k : PushOff.RegularFramedLink (R.framedSlice 1) := s.compact u
  have p := R.diagram d
  have q := (R.exchangesFibers.diag p (diagramLink_diag e)).1
  have same : omega (R.framedSlice (-1)) = omega (R.framedSlice 1) := by
    rw [omega_screw j p, omega_screw k q]
    exact s.stable (by norm_num) r u
  have eq :=
    R.exchangesFibers.framingIndex_add (regularDiagram_regular j.1 p)
      (regularDiagram_diagramLink b.top (diagramLink_diag e))
    (regularDiagram_regular k.1 q) (regularDiagram_diagramLink b.bot (diagramLink_diag d))
  rw [same] at eq
  exact add_left_cancel eq.symm

end

end OAI.Geometry.Skein.SignedDisk.Writhe

namespace OAI.Geometry.Skein.SignedDisk.Writhe

noncomputable section

open MovieMap Framing
open SignedMovie.Framing hiding framingNumber_formula
open Projection hiding zeroSurfaceColor boundaryCard
open Lee.Diagram (OrientedBoundary)
open Set Function Filter
open scoped Classical _root_.Topology ContDiff

variable {A B C A' B' : OrientedBoundary} {X Y Z : Tangle A B}
variable {L M : Projection.FramedCurve}

lemma placed_blackboard (b : X.HasBlackboardEnds) {a : MovieMap.Isotopy X Y} (p : FixesBoundary a) :
    a.toMovie.HasBlackboardEnds := by
  rw [Isotopy.hasBlackboardEnds_iff]
  intro t
  rw [Tangle.HasBlackboardEnds, (p t).1, (p t).2]
  exact b

lemma framedLink_motion (b : X.HasBlackboardEnds) :
    ∃ (Y : Tangle A B) (a : MovieMap.Isotopy X Y), FixesBoundary a ∧ a.toMovie.HasBlackboardEnds ∧
      Y.Diagram := by
  obtain ⟨Y, d, a, p⟩ := X.sharpen
  exact ⟨Y, a, p, placed_blackboard b p, regularProjection_neat d⟩

lemma realized (b : X.HasBlackboardEnds) : X.HasFramingIndex X.framingIndex := by
  obtain ⟨Y, a, _, h, d⟩ := framedLink_motion b
  have e : ∃ n, X.HasFramingIndex n := ⟨_, Y, a.toMovie, h, d, rfl⟩
  rw [Tangle.framingIndex, dite_eq_left e]; exact e.choose_spec

lemma charge_unique (b : X.HasBlackboardEnds) {n} (h : X.HasFramingIndex n) :
    X.framingIndex = n := by
  obtain ⟨Z, a, _, g, d⟩ := framedLink_motion b
  have k := a.hasBlackboardEnds_rev g
  have val {n} (v : X.HasFramingIndex n) : omega Z.diagramLink = n := by
    obtain ⟨_, _, f, e, rfl⟩ := v
    exact conserved (k.cat f .mid) d e
  exact (val (realized b)).symm.trans (val h)

lemma stable {m : Movie X Y} (b : m.HasBlackboardEnds) : X.framingIndex = Y.framingIndex := by
  obtain ⟨Z, n, h, d, k⟩ := realized b.top
  exact charge_unique b.bot ⟨Z, _, b.cat h .mid, d, k⟩

lemma framingIndex_diagramLink (b : X.HasBlackboardEnds) (d : X.Diagram) :
    X.framingIndex = omega X.diagramLink :=
  charge_unique b ⟨X, _, b.still, d, rfl⟩

lemma closed (U : Tangle nil nil) : U.framingIndex = (framedLink U.field).framingNumber := by
  obtain ⟨W, m, _, d, k⟩ := realized U.hasBlackboardEnds_closed
  rw [← k, nil_omega d, nil_stable m]

lemma stable_fit (b : X.HasBlackboardEnds) (a : Subinterval) :
    (X.fit a).framingIndex = X.framingIndex := by
  have e := stable ((X.plot_const.fit (a.blend_plot .one)).hasBlackboardEnds_segmentIsotopy
    (fun _ => b.fit _) (-1) 1)
  simpa only [Subinterval.blend_left, Subinterval.blend_right, X.fit_one] using e

lemma partitionsFibers_framingIndex {U : Tangle A' B'} {D : OrientedBoundary} {W : Tangle C D}
    (s : PartitionsFibers X.diagramLink U.diagramLink W.diagramLink)
    (b : X.HasBlackboardEnds) (c : U.HasBlackboardEnds) (f : W.HasBlackboardEnds) (d : X.Diagram)
      (g : U.Diagram) :
    W.framingIndex = X.framingIndex + U.framingIndex := by
  have l := diagramLink_diag d
  have r := diagramLink_diag g
  have t := s.diag l r
  rw [framingIndex_diagramLink f (blackboard_diag f t), framingIndex_diagramLink b d,
      framingIndex_diagramLink c g]
  exact s.framingIndex_add (regularDiagram_diagramLink b l) (regularDiagram_diagramLink c r)
    (regularDiagram_diagramLink f t)

lemma stack_direct {U : Tangle B C}
    (b : X.HasBlackboardEnds) (c : U.HasBlackboardEnds) (d : X.Diagram) (g : U.Diagram)
    (e : X.rightEnd = U.leftEnd) (a) :
    (X.stack U e a).framingIndex = X.framingIndex + U.framingIndex := by
  have eq :=
    partitionsFibers_framingIndex (partitionsFibers_stack b c e a) (b.fit _) (c.fit _)
      (b.stack c e a)
    (fit_diag d _) (fit_diag g _)
  rwa [stable_fit b, stable_fit c] at eq

lemma stack_framingIndex {U : Tangle B C} (b : X.HasBlackboardEnds) (c : U.HasBlackboardEnds)
    (e : X.rightEnd = U.leftEnd) (a) :
    (X.stack U e a).framingIndex = X.framingIndex + U.framingIndex := by
  obtain ⟨Y, m, p, f, d⟩ := framedLink_motion b
  obtain ⟨W, n, q, h, g⟩ := framedLink_motion c
  have s : m.rightEdge = n.leftEdge := Isotopy.match_side (fun t =>
    ((p t).2.trans e).trans (q t).1.symm)
  rw [stable (f.stack h s a), stable f, stable h]
  exact stack_direct f.top h.top d g _ _

private lemma ct_y : Continuous y₁ := continuous_snd.fst

private lemma in_y {S : Set ℝ} (h : MapsTo y₁ X.diagramLink.support S) :
    MapsTo y₁ (MovieMap.support X.field) S := by
  rintro ⟨x, p⟩ m
  rcases le_or_gt x (-1) with l|l
  · have v := (west_zone X l).self_of_nhds.mem.mp m
    change y₁ (-1, p) ∈ S
    exact h (show (-1, p) ∈ X.diagramLink.support from
      ⟨support_restrict v,left_mem_Icc.mpr (by norm_num)⟩)
  rcases le_or_gt 1 x with r|r
  · have v := (east_zone X r).self_of_nhds.mem.mp m
    change y₁ (1, p) ∈ S
    exact h (show (1, p) ∈ X.diagramLink.support from
      ⟨support_restrict v,right_mem_Icc.mpr (by norm_num)⟩)
  exact h (show (x, p) ∈ X.diagramLink.support from ⟨m, l.le, r.le⟩)

lemma pair_framingIndex {U : Tangle A' B'} (b : X.HasBlackboardEnds) (c : U.HasBlackboardEnds)
    (l : X.lower U) :
    (X.pair U l).framingIndex = X.framingIndex + U.framingIndex := by
  obtain ⟨S, T, o, p, s, t, h⟩ := generalized_tube_lemma
    ((compact_diagramLink X).image ct_y) ((compact_diagramLink U).image ct_y)
    (isOpen_lt continuous_fst continuous_snd)
    (by rintro ⟨_, _⟩ ⟨⟨_, m, rfl⟩, _, n, rfl⟩; exact l m.1 n.1)
  obtain ⟨Y, d, m, q, a⟩ := X.sharpen_within (o.preimage ct_y)
    (in_y (mapsTo_iff_image_subset.mpr s))
  obtain ⟨W, e, n, r, w⟩ := U.sharpen_within (p.preimage ct_y)
    (in_y (mapsTo_iff_image_subset.mpr t))
  have k : m.toMovie.lower n.toMovie := by
    rintro ⟨x, v⟩ f ⟨y, u⟩ g
    exact @h (y₁ v, y₁ u) ⟨a x (m.transverseSlices.mem.mp f), w y (n.transverseSlices.mem.mp g)⟩
  have f := placed_blackboard b q
  have g := placed_blackboard c r
  rw [stable (f.pair g k), stable f, stable g]
  exact partitionsFibers_framingIndex (partitionsFibers_pair k.top) f.top g.top (f.top.pair g.top _)
    (regularProjection_neat d) (regularProjection_neat e)

theorem framingLaws : FramingLaws where
  stable _ := stable
  diagram b d := by
    have p := regularDiagram_diagramLink b (diagramLink_diag d)
    exact ⟨p.tracks, fun t => (p.framingIndex_eq t).trans (framingIndex_diagramLink b d).symm⟩
  blackboardFramed b d u := (framingIndex_diagramLink b d).trans
    ((regularDiagram_diagramLink b (diagramLink_diag d)).blackboard (fun p m => u p m.1))
  closed := closed
  overlays b c := stack_framingIndex b c
  beside b c := pair_framingIndex b c

end

end OAI.Geometry.Skein.SignedDisk.Writhe
