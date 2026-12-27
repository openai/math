module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Tint

/-!
# Symmetric and radial contraction inequalities

For pair interpolation before crossing, and also for contraction
to a point, the two frozen fluxes added together admit a sharp bound
by the change of paint energy of discrepancy data. Same proof,
with a factor of two when both move.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal


namespace W

section
variable {X : Type*} [MetricSpace X]

/-- `x` and `y` move inward. `x` moves a certain amount, `y` moves
`(n-1)` times as far. -/
structure Pinch (n : ℝ) (x y x' y' : X) : Prop where
  second : dist y y' = (n-1) * dist x x'
  close : dist x' y' = dist x y - n * dist x x'

variable [CAT0 X]
variable {n : ℝ} {x y x' y' : X}

namespace Pinch

lemma pair {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (x y : X) :
    Pinch 2 x y (mix t x y) (mix t y x) := by
  have ht'' : t ∈ dom := ⟨ht,by linarith⟩
  constructor
  · rw [dist_mix_left ht'',dist_mix_left ht'',dist_comm y x]
    ring
  · rw [dist_mix_left ht'',← mix_flip t x y,
      dist_mix_mix_of_le ht (by linarith) (by linarith)]
    ring

lemma one {t} (ht : t ∈ dom) (x y : X) :
    Pinch 1 x y (mix t x y) y :=
  ⟨by simp, by rw [dist_mix_left ht,dist_mix_right ht]; ring⟩

lemma dist_at (h : Pinch n x y x' y') {r} (hr : r ∈ dom) :
    dist (mix r x x') (mix r y y') = dist x y - r * n * dist x x' := by
  apply (dist_mix_mix_le hr .. |>.trans (le_of_eq (by rw [h.close]; ring))).antisymm
  have t := dist_triangle4 x (mix r x x') (mix r y y') y
  rw [dist_comm (mix r y y') y, dist_mix_left hr, dist_mix_left hr, h.second] at t
  linarith

lemma step (h : Pinch n x y x' y') (u : Step) :
    Pinch n (mix u.r x x') (mix u.r y y') (mix u.s x x') (mix u.s y y') := by
  have d := dist_mix_mix_of_le (X:=X) u.rm.1 u.lt.le u.sm.2
  exact ⟨by rw [d,d,h.second]; ring,
    by rw [d,h.dist_at u.sm,h.dist_at u.rm]; ring⟩

lemma together (h : Pinch n x y x' y') (v : X) (hn : n = 2 ∨ n = 1 ∧ v = y) :
    dist x' v ^ 2 - dist x v ^ 2 + (dist y' v ^ 2 - dist y v ^ 2) ≤
      -2 * dist x x' * dist x y + 2 * dist x x' ^ 2 := by
  rcases hn with rfl|⟨rfl,rfl⟩
  · have d : dist y y' = dist x x' := by rw [h.second]; ring
    have le : dist x x' ≤ dist x y := by
      linarith [h.close,dist_nonneg (x:=x') (y:=y'),dist_nonneg (x:=x) (y:=x')]
    let r := dist x x' / dist x y
    have hr : r ∈ dom :=
      ⟨by unfold r; positivity, div_le_one_of_le₀ le dist_nonneg⟩
    have hd : dist x x' = r * dist x y := by
      by_cases e : dist x y = 0
      · rw [e,mul_zero]
        exact (le.trans e.le).antisymm dist_nonneg
      · exact (div_mul_cancel₀ _ e).symm
    have ex : x' = mix r x y := by
      refine IsMix.eq_mix ⟨hd.le,(dist_triangle _ y' _).trans ?_⟩ hr
      rw [h.close, dist_comm y' y, d, hd]
      exact le_of_eq (by ring)
    have ey : y' = mix r y x := by
      refine IsMix.eq_mix ?_ hr
      rw [IsMix, dist_comm y x, d]
      refine ⟨hd.le,(dist_triangle _ x' _).trans ?_⟩
      rw [dist_comm y' x', h.close, dist_comm x' x, hd]
      exact le_of_eq (by ring)
    have ay := dist_mix_sq_le hr v y x
    rw [dist_comm y x] at ay
    rw [hd, dist_comm x' v, dist_comm x v, dist_comm y' v, dist_comm y v, ex, ey]
    linarith only [ay, dist_mix_sq_le hr v x y]
  · have e : v = y' := by simpa using h.second
    subst y'
    rw [h.close]
    linarith only [sq_nonneg (dist x x')]

lemma cost (h : Pinch n x y x' y') (u v : X) (hn : n = 2 ∨ n = 1 ∧ v = y) :
    dist x' u ^ 2 - dist x u ^ 2 + (dist y' v ^ 2 - dist y v ^ 2) ≤
      2 * dist x x' * (dist u v - dist x y) + 2 * dist x x' ^ 2 := by
  have d := quad x' x u v
  rw [dist_comm x' x] at d
  linarith only [d, h.together v hn]

end Pinch
end

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
  {ι : Type} [Fintype ι] [Nonempty ι]

section
variable {n : ℝ} (H : Config S ι)
variable {x y x' y' : ι → X}

/-- Pointwise distances. -/
def span {I : Type*} {Z : Type*} [MetricSpace Z] (x y : I → Z) :
    I → ℝ := fun i => dist (x i) (y i)

lemma mean_pinch (h : ∀ i, Pinch n (x i) (y i) (x' i) (y' i))
    (hn : n = 2 ∨ n = 1 ∧ ∃ o, y = fun _ => o)
    {t} (ht : 0 < t) (hr : H.Room (Real.exp t)) (i) :
    sprayMean H x x' t i + sprayMean H y y' t i ≤
      2 * π * (span x x' i * H.slope (span x y) i) + 2 * π * span x x' i ^ 2 / t := by
  let a := span x x' i
  let d := span x y
  have m := ((((mean_paint ht.le hr d i).sub (Mean.const (d i))).scale (2*a)).add
    (Mean.const (2*a^2))).scale (π/t)
  apply le_trans (((mean_spray hr ..).add (mean_spray hr ..)).mono m _)
  · rw [add_sub_cancel_left]
    change _ ≤ 2 * π * (a * H.slope d i) + 2 * π * a^2/t
    exact le_of_eq (by field_simp)
  · intro z _
    let p := (H.hole i).map z
    dsimp only [spray]
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine ((h i).cost _ _ ?_).trans (add_le_add
      (mul_le_mul_of_nonneg_left (sub_le_sub (dist_solve_le H (d:=d) (fun _ => le_rfl) p)
        le_rfl) (by positivity)) le_rfl)
    exact hn.imp_right fun ⟨e,o,hy⟩ => ⟨e,by simp [hy]⟩

lemma flux_pinch (h : ∀ i, Pinch n (x i) (y i) (x' i) (y' i))
    (hn : n = 2 ∨ n = 1 ∧ ∃ o, y = fun _ => o)
    {t} (ht : 0 < t) (hr : H.Room (Real.exp t)) :
    n * (∑ i, sprayMean H x x' t i + ∑ i, sprayMean H y y' t i) ≤
      H.P (span x' y') - H.P (span x y) +
        ∑ i, n * (2 * π * span x x' i ^ 2 / t) := by
  have hn0 : 0 ≤ n := by rcases hn with rfl|⟨rfl,-⟩ <;> norm_num
  have hp : 2 * π * ∑ i, (n • span x x') i * H.slope (span x y) i ≤
      H.P (span x' y') - H.P (span x y) := by
    rw [show span x' y' = span x y - n • span x x' from funext fun i => (h i).close,
      ← finsum_eq_sum_of_fintype, ← H.P_sub]
    exact sub_le_self _ (H.P_nonneg _)
  refine le_trans ?_ (add_le_add hp le_rfl)
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ =>
    (mul_le_mul_of_nonneg_left (mean_pinch H h hn ht hr i) hn0).trans (le_of_eq ?_)
  rw [Pi.smul_apply,smul_eq_mul]
  ring

lemma j_pinch (h : ∀ i, Pinch n (x i) (y i) (x' i) (y' i))
    (hn : n = 2 ∨ n = 1 ∧ ∃ o, y = fun _ => o) :
    n * (j H x' + j H y') - H.P (span x' y') ≤
      n * (j H x + j H y) - H.P (span x y) := by
  have hn0 : 0 ≤ n := by rcases hn with rfl|⟨rfl,-⟩ <;> norm_num
  have hn' (r : ℝ) : n = 2 ∨ n = 1 ∧ ∃ o, seg y y' r = fun _ => o := by
    rcases hn with hn|⟨rfl,o,rfl⟩
    · exact Or.inl hn
    exact Or.inr ⟨rfl,o,funext fun i => seg_const (by simpa using (h i).second) r⟩
  have tr := (((tracks_seg H x x').add (tracks_seg H y y')).scale n).sub
    (Tracks.direct fun r => H.P (span (seg x x' r) (seg y y' r)))
  have b := tr.bound_err (a:=0) (∑ i, n * (2*π * dist (x i) (x' i)^2)) (by
    filter_upwards [small_room H] with u hu
    rw [zero_mul,zero_add,Finset.sum_mul,sub_le_iff_le_add']
    refine (flux_pinch H (fun i => (h i).step u) (hn' _) u.t_pos hu).trans
      (add_le_add le_rfl (Finset.sum_le_sum (fun i _ => ?_)))
    rw [span,dist_mix_mix_of_le u.rm.1 u.lt.le u.sm.2, ← Step.h]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left u.sq_div_le_debt (by positivity)))
  simpa using b

end

lemma j_radial (H : Config S ι) (x : ι → X) (o : X) {t : ι → ℝ} (ht : ∀ i, t i ∈ dom) :
    j H (fun i => mix (t i) (x i) o) - H.P (fun i => dist (mix (t i) (x i) o) o) ≤
      j H x - H.P (fun i => dist (x i) o) := by
  simpa using! j_pinch H (fun i => Pinch.one (ht i) (x i) o) (Or.inr ⟨rfl,o,rfl⟩)

lemma j_pair (H : Config S ι) (x y : ι → X) {t : ι → ℝ} (ht : ∀ i, t i ∈ dom) :
    j H (fun i => mix (t i) (x i) (y i)) + j H (fun i => mix (t i) (y i) (x i)) ≤
      j H x + j H y +
        (H.P (fun i => (1 - 2*t i) * dist (x i) (y i)) - H.P (span x y)) / 2 := by
  let s i := min (t i) (1-t i)
  let x₁ i := mix (s i) (x i) (y i)
  let y₁ i := mix (s i) (y i) (x i)
  let x₂ i := mix (t i) (x i) (y i)
  let y₂ i := mix (t i) (y i) (x i)
  let g i := (1 - 2*t i) * dist (x i) (y i)
  have hp : ∀ i, Pinch 2 (x i) (y i) (x₁ i) (y₁ i) := fun i =>
    Pinch.pair (le_min (ht i).1 (sub_nonneg.mpr (ht i).2))
      (by rw [min_le_iff]; by_cases h : t i ≤ 1/2; exact Or.inl h; exact Or.inr (by linarith)) _ _
  have hd (i) : dist (x₂ i) (y₂ i) = |g i| := by
    rw [dist_comm]
    unfold x₂ y₂ g
    rw [← mix_flip (t i) (x i), dist_mix_mix _ (ht i),abs_mul,
      abs_of_nonneg dist_nonneg,show 1 - t i - t i = 1 - 2*t i from by ring]
    obtain ⟨a,b⟩ := ht i; constructor <;> linarith
  have he (i) : if g i < 0 then x₁ i = y₂ i ∧ y₁ i = x₂ i
      else x₁ i = x₂ i ∧ y₁ i = y₂ i := by
    unfold x₁ x₂ y₁ y₂ s g
    by_cases h : x i = y i
    · simp [h]
    have hi : (1-2*t i) * dist (x i) (y i) < 0 ↔ 1-2*t i < 0 := by
      simpa using (mul_lt_mul_iff_left₀ (dist_pos.mpr h) (b:=1-2*t i) (c:=0))
    simp only [hi]
    split
    · rw [min_eq_right (by linarith), mix_flip, mix_flip]
      exact ⟨rfl,rfl⟩
    · rw [min_eq_left (by linarith)]
      exact ⟨rfl,rfl⟩
  have d : span x₁ y₁ = fun i => |g i| := by
    ext i
    specialize he i
    rw [span,← hd]
    split at he <;> rw [he.1,he.2]
    exact dist_comm ..
  have a := (abs_le.mp (j_swap_wave H x₂ y₂ x₁ y₁ g 1 (by simp [hd]) he)).2
  have b := j_pinch H hp (Or.inl rfl)
  rw [d] at b
  change j H x₂ + j H y₂ ≤ _ + (H.P g - _) / 2
  linarith only [a,b]

end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
