module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Transport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Impl.Collar

/-!
# Cost comparisons from collar data

The linear decay of discrepancies along log radii is used to
estimate cost differences by matching solutions on collars, and
to bound residual first variations about nearly stationary solutions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal

namespace W

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]

section

variable {s b : ℝ}

variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
  {ι : Type} [Finite ι] [Nonempty ι]

def loop (H : Config S ι) (x : ι → X) (i : ι) : ℂ → X :=
  solve H x ∘ (H.hole i).map

/-- Continuous disk field through depth s, constant on unit disk and W
out to the larger circle. -/
structure CollarMap (s : ℝ) (f : ℂ → X) (x : X) : Prop where
  cont : ContinuousOn f (closedBall 0 (Real.exp s))
  unit : ∀ z, ‖z‖ ≤ 1 → f z = x
  w : ∀ z, 1 < ‖z‖ → ‖z‖ < Real.exp s → At f z

lemma CollarMap.map {f : ℂ → X} {x} (hf : CollarMap s f x) {p : X → Y} (hp : Preserves p) :
    CollarMap s (p ∘ f) (p x) :=
  ⟨hp.continuous.comp_continuousOn hf.cont, fun _ hz => congrArg p (hf.unit _ hz),
    fun _ h k => hp.map_at (hf.w _ h k)⟩

lemma CollarMap.const (x : X) : CollarMap s (fun _ => x) x :=
  ⟨continuousOn_const, fun _ _ => rfl, fun _ _ _ => at_const ..⟩

lemma CollarMap.loop {H : Config S ι} (h : H.Room (Real.exp s)) (x : ι → X) (i) :
    CollarMap s (loop H x i) (x i) := by
  refine ⟨(solve_continuous H x).comp_continuousOn
    ((H.hole i).map.continuousOn.mono (h.domain i)),
    fun _ hz => solve_disk H x i (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hz)), ?_⟩
  exact fun z hl hu => (on_solve H x _ (h.free hu.le hl i)).comp
    ((H.hole i).map.holAt (h.domain i (mem_closedBall_zero_iff.mpr hu.le)))

lemma CollarMap.decay {f g : ℂ → X} {x} (hf : CollarMap s f x) (hg : CollarMap s g x)
    (hb : 0 ≤ b) (h : ∀ z, ‖z‖ = Real.exp s → dist (f z) (g z) ≤ s*b)
    {t} (ht : t ∈ Icc (0:ℝ) s) {z} (hz : ‖z‖ = Real.exp t) :
    dist (f z) (g z) ≤ t*b := by
  have e : dist z 0 = Real.exp t := (dist_zero_right _).trans hz
  have e' : 0 + b * (Real.log (dist z 0) - Real.log 1) = t*b := by simp [e, mul_comm]
  refine (Impl.annulus_barrier zero_lt_one hb
    ((continuous_dist.comp_continuousOn (hf.cont.prodMk hg.cont)).mono sdiff_subset)
    ?_ ?_ ?_ ((Real.one_le_exp ht.1).trans e.ge)
    (e.le.trans (Real.exp_le_exp.mpr ht.2))).trans_eq e'
  · intro z hl hu _
    rw [dist_zero_right] at hl hu
    exact (hf.w z hl hu).dist (hg.w z hl hu)
  · intro z hz
    dsimp
    have hz' := (mem_sphere_zero_iff_norm.mp hz).le
    rw [hf.unit z hz', hg.unit z hz', dist_self]
  · intro z hz
    simpa [mul_comm] using h z (mem_sphere_zero_iff_norm.mp hz)

end

variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
  {ι : Type} [Fintype ι] [Nonempty ι]
variable {T : Type} [MetricSpace T] [Surface T] [GoodMetric T] [CompactSpace T] [ConnectedSpace T]
  {κ : Type} [Fintype κ] [Nonempty κ]

section

variable {H : Config S ι} {G : Config T κ}
    {x x' : ι → X} {y y' : κ → Y}
    {i : ι} {k : κ}

lemma Matched.of_collar {s b : ℝ} (hs : 0 < s) (hb : 0 ≤ b)
    (hH : H.Room (Real.exp s)) (hG : G.Room (Real.exp s))
    {p : X → Y} (hp : Isometry p) (hw : Preserves p)
    (hx : p (x i) = y k) (hx' : p (x' i) = y' k)
    (h : ∀ r ∈ dom, ∀ z, ‖z‖ = Real.exp s →
        dist (p (loop H (seg x x' r) i z)) (loop G (seg y y' r) k z) ≤ s*b) :
    Matched H G x x' y y' i k b := by
  refine ⟨p,hp,hx,hx',?_⟩
  filter_upwards [Ioo_mem_nhdsGT hs] with t ht r hr
  have hf := (CollarMap.loop hH (seg x x' r) i).map hw
  have he : p (seg x x' r i) = seg y y' r k := by
    simp only [seg,mix_of_isometry hp hr,hx,hx']
  rw [he] at hf
  exact ⟨_, Mean.const _, fun _ hz =>
    hf.decay (CollarMap.loop hG _ k) hb (h r hr) ⟨ht.1.le,ht.2.le⟩ hz⟩

lemma collar_residual {s b : ℝ} (hb : 0 ≤ b) (hH : H.Room (Real.exp s))
    (h : x i ≠ x' i → ∀ z, ‖z‖ = Real.exp s → dist (x i) (loop H x i z) ≤ s*b)
    (u : Step) (hu : u.t ≤ s) (hr : u.r = 0) :
    -(2 * π * dist (x i) (x' i) * b) * u.h ≤ pace H (seg x x') u i := by
  by_cases e : x i = x' i
  · simp [pace_zero H u e, e]
  have hd := step_dist x x' u i
  unfold pace
  rw [hr,seg_zero] at hd ⊢
  have ht := u.t_pos
  refine (Mean.const _).mono' (mean_spray (hH.mono (Real.exp_le_exp.mpr hu)) ..)
    (Real.exp_pos _).le ?_
  intro z hz
  let p := loop H x i z
  let a := seg x x' u.s i
  have he : dist (x i) p ≤ u.t*b :=
    (CollarMap.const _).decay (CollarMap.loop hH x i) hb (h e) ⟨ht.le,hu⟩
      (mem_sphere_zero_iff_norm.mp hz)
  calc
    _ = π / u.t * (-(2*dist (x i) a * (u.t*b))) := by
      rw [show dist (x i) a = _ from hd]; field_simp
    _ ≤ π / u.t * (dist a p ^ 2 - dist (x i) p ^ 2) := by
      gcongr
      have h₁ := mul_le_mul_of_nonneg_left he (dist_nonneg (x:=x i) (y:=a))
      have h₂ := mul_le_mul_of_nonneg_left (dist_triangle (x i) a p) (dist_nonneg (x:=x i) (y:=p))
      linarith only [h₁, h₂, sq_nonneg (dist a p - dist (x i) p)]

lemma residual {s : ℝ} (hs : 0 < s) (hH : H.Room (Real.exp s))
    {b : ι → ℝ} (hb : ∀ i, 0 ≤ b i)
    (h : ∀ i, x i ≠ x' i → ∀ z, ‖z‖ = Real.exp s → dist (x i) (loop H x i z) ≤ s*b i) :
    j H x ≤ j H x' + 2 * π * ∑ i, dist (x i) (x' i) * b i := by
  have ht := tracks_seg H x x'
  suffices -(2 * π * ∑ i, dist (x i) (x' i) * b i) ≤ j H (seg x x' 1) - j H (seg x x' 0) by
    rw [seg_zero, seg_one] at this
    linarith
  refine ht.convex_lower (fun t ht => ?_) ?_
  · rw [seg_zero, seg_one]
    exact j_mix H ht x x'
  filter_upwards [Step.small_lt hs] with u hu hr
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [← mul_assoc]
  exact collar_residual (hb i) hH (h i) u hu.le hr

end

end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
