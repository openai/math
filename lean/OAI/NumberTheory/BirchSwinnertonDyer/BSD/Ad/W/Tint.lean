module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Transport
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Flux

/-!
# Mixed fluxes via paint

Paint is scalar harmonic extension for a configuration.
Comparison bounds solution discrepancies by paint;
the paint slope controls flux differences on matched holes.
This yields in particular the mixed change bound when swapping
data on two disjoint sets of holes.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal


namespace W

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
  {ι : Type} [Fintype ι] [Nonempty ι]

omit [GoodMetric S] in
lemma mean_paint {H : Config S ι} {t} (ht : 0 ≤ t) (hr : H.Room (Real.exp t)) (d) (i) :
    Mean 0 (Real.exp t) (H.paint d ∘ (H.hole i).map) (d i + t * H.slope d i) :=
  ⟨(H.paint_continuous d).comp_continuousOn <|
    (H.hole i).map.continuousOn.mono <| by
      rw [abs_of_pos (Real.exp_pos _)]
      exact sphere_subset_closedBall.trans (hr.domain i),
    H.average_paint d ht hr i⟩

lemma dist_solve_le (H : Config S ι) {x y : ι → X} {d}
    (hd : ∀ i, dist (x i) (y i) ≤ d i)
    (z) : dist (solve H x z) (solve H y z) ≤ H.paint d z :=
  H.le_paint d ((solve_continuous ..).dist (solve_continuous ..))
    (fun _ hz => (on_solve H x _ hz).dist (on_solve H y _ hz))
    (fun i _ hz => by rw [solve_disk _ _ _ hz,solve_disk _ _ _ hz]; exact hd i)
    z

lemma solve_le (H : Config S ι) {x : ι → X} {y : X} {d}
    (hd : ∀ i, dist (x i) y ≤ d i)
    (z) : dist (solve H x z) y ≤ H.paint d z := by
  simpa using dist_solve_le H (y := fun _ => y) hd z

lemma paint_match {κ : Type} [Fintype κ] [Nonempty κ]
    {H : Config S ι} {G : Config S κ}
    {x x' : ι → X} {y y' : κ → X} {d : ι → ℝ}
    (hd : ∀ r ∈ dom, ∀ z, dist (solve H (seg x x' r) z) (solve G (seg y y' r) z) ≤ H.paint d z)
    {i k} (he : G.hole k = H.hole i)
    (hx : x i = y k) (hx' : x' i = y' k) (hi : d i = 0) :
    Matched H G x x' y y' i k (H.slope d i) := by
  refine ⟨id,isometry_id,hx,hx',?_⟩
  obtain ⟨δ,hδ,h⟩ := H.exists_room_exp
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  intro r hr
  have m := mean_paint ht.1.le (h.mono (Real.exp_le_exp.mpr ht.2.le)) d i
  rw [hi,zero_add] at m
  exact ⟨_,m,fun z _ => by rw [he]; exact hd r hr _⟩

/-- Swap. `a` bounds discrepancy on swapped indices, `b` on the rest. -/
lemma j_swap (H : Config S ι) (x y x' y' : ι → X) (a b : ι → ℝ)
    (hs : ∀ i, (dist (x i) (y i) ≤ a i ∧ b i = 0 ∧ x' i = y i ∧ y' i = x i)
            ∨ (dist (x i) (y i) ≤ b i ∧ a i = 0 ∧ x' i = x i ∧ y' i = y i)) :
    |j H x + j H y - (j H x' + j H y')| ≤
      (H.P (b-a) - H.P (b+a)) / 2 := by
  have hb : 0 ≤ b := by
    intro i
    rcases hs i with h|h
    · exact h.2.1.ge
    · exact dist_nonneg.trans h.1
  rw [show j H x + j H y - (j H x' + j H y') =
    (j H x - j H x') - (j H y' - j H y) by ring]
  apply (matched_change H H x' x y y' id ?_ (H.slope b) ?_).trans
  · have h₁ := H.P_add b a
    have h₂ := H.P_sub b a
    rw [finsum_eq_sum_of_fintype] at h₁ h₂
    rw [show (H.P (b-a) - H.P (b+a))/2 = 2*π * ∑ i, a i * H.slope b i by linarith]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    rcases hs i with ⟨hd,hi,hx,hy⟩|⟨hd,hi,hx,hy⟩
    · rw [hx,dist_comm]
      exact mul_le_mul_of_nonneg_right hd (H.slope_nonneg hb hi)
    · simp [hx,hi]
  · have h : {i | x' i ≠ x i} = {i | y i ≠ y' i} := by
      ext i
      rcases hs i with ⟨_,_,hx,hy⟩|⟨_,_,hx,hy⟩ <;> simp [hx,hy]
    rw [h]
    exact bijOn_id _
  · intro i hi
    obtain ⟨_,hb,hx,hy⟩ := (hs i).resolve_right (fun h => hi h.2.2.1)
    refine paint_match (fun r _ => dist_solve_le H (fun k => ?_)) rfl hx hy.symm hb
    rcases hs k with ⟨hd,hk,hx,hy⟩|⟨hd,hk,hx,hy⟩
    · simp [seg,hx,hy,hk]
    · simpa [seg,hx,hy]

lemma j_swap_wave (H : Config S ι) (x y x' y' : ι → X) (g : ι → ℝ) (L : ℝ)
    (hd : ∀ i, dist (x i) (y i) ≤ L * |g i|)
    (he : ∀ i, if g i < 0 then x' i = y i ∧ y' i = x i
      else x' i = x i ∧ y' i = y i) :
    |j H x + j H y - (j H x' + j H y')| ≤
      L^2 / 2 * (H.P g - H.P (fun i => |g i|)) := by
  let a i := L * max (-g i) 0
  let b i := L * max (g i) 0
  apply (j_swap H x y x' y' a b ?_).trans
  · rw [show b - a = L • g from ?_,
      show b + a = L • (fun i => |g i|) from ?_, H.P_smul, H.P_smul]
    · exact le_of_eq (by ring)
    all_goals
      ext i
      simp only [a,b,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
      rcases le_total (g i) 0 with h|h
      · simp [max_eq_right h,max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h]
      · simp [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h]
  · intro i
    specialize he i
    split at he
    · next h =>
        exact Or.inl ⟨by simpa [a,max_eq_left (neg_nonneg.mpr h.le),abs_of_neg h] using hd i,
          by simp [b,max_eq_right h.le], he⟩
    · next h =>
        replace h := not_lt.mp h
        exact Or.inr ⟨by simpa [b,max_eq_left h,abs_of_nonneg h] using hd i,
          by simp [a,max_eq_right (neg_nonpos.mpr h)], he⟩

omit [GoodMetric S] in
lemma P_cover {T : Type} [MetricSpace T] [Surface T] [CompactSpace T] [ConnectedSpace T]
    {κ : Type} [Fintype κ] [Nonempty κ]
    (H : Config S ι) (G : Config T κ)
    (p : S → T) (q : ι → κ) (d : ℝ)
    (hp : HolOn p univ)
    (hf : MapsTo p H.free G.free)
    (match_holes : ∃ δ > (0:ℝ), ∀ i z, ‖z‖ ≤ Real.exp δ →
      p ((H.hole i).map z) = (G.hole (q i)).map z)
    (mult : ∀ f : κ → ℝ, ∑ i, f (q i) = d * ∑ k, f k)
    (x : κ → ℝ) :
    H.P (x ∘ q) = d * G.P x := by
  obtain ⟨δ,hδ,h⟩ := match_holes
  have eq : H.paint (x ∘ q) = G.paint x ∘ p := by
    refine H.paint_eq _ ((G.paint_continuous x).comp <|
      continuousOn_univ.mp hp.continuousOn)
      ((G.paint_harm x).comp (hp.mono (subset_univ _)) hf) ?_
    rintro i _ ⟨z,hz,rfl⟩
    rw [Function.comp_apply,h i z ((mem_closedBall_zero_iff.mp hz).trans
      (Real.one_le_exp hδ.le))]
    exact G.paint_disk _ _ (mem_image_of_mem _ hz)
  rw [Config.P,Config.P,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype,
    mul_left_comm d,← mult]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  unfold Config.slope
  unfold limUnder
  congr 1
  apply Filter.map_congr
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  congr 2
  apply Real.circleAverage_congr_sphere
  intro z hz
  rw [mem_sphere_zero_iff_norm, abs_of_pos (Real.exp_pos _)] at hz
  rw [eq, Function.comp_apply, Function.comp_apply, h i z
    (hz.le.trans (Real.exp_le_exp.mpr ht.2.le))]
  rfl

/-- Inserting a single hole. If the old paint of distances to the new value
is bounded on a widened disk, agreement on all old data means the cost
increase is at most `2π b² / t`. -/
lemma j_insertion (H : Config S ι) {κ : Type} [Fintype κ] [Nonempty κ]
    (G : Config S κ) (x : ι → X)
    (m : ι) (e : κ ↪ ι) (surj : ∀ i, i ≠ m → i ∈ range e)
    (he : ∀ k, G.hole k = H.hole (e k))
    (t : ℝ) (ht : 0 < t)
    (hdom : closedBall 0 (Real.exp t) ⊆ (H.hole m).map.source)
    (hf : ∀ z, ‖z‖ ≤ Real.exp t → (H.hole m).map z ∈ G.free)
    (b : ℝ)
    (hb : ∀ z, ‖z‖ ≤ Real.exp t →
      G.paint (fun k => dist (x m) (x (e k))) ((H.hole m).map z) ≤ b) :
    j H x ≤ j G (x ∘ e) + (2 * π / t) * b^2 := by
  classical
  let d i := dist (x m) (x i)
  let P := G.paint (d ∘ e)
  change ∀ z, _ → P _ ≤ _ at hb
  have hp : 0 ≤ P := G.paint_nonneg (fun _ => dist_nonneg)
  have hb0 : 0 ≤ b := le_trans (hp _) (hb 0 (by rw [norm_zero]; positivity))
  have sub : H.free ⊆ G.free := by
    intro z hz
    exact G.mem_free.mpr fun k => by rw [he]; exact H.mem_free.mp hz _
  have dm : d m = 0 := dist_self _
  have le : H.paint d ≤ P := by
    intro z
    apply sub_nonpos.mp (H.exterior_max'
      ((H.paint_continuous d).sub (G.paint_continuous (d ∘ e)))
      ((H.paint_harm d).subOn.sub ((G.paint_harm _).mono sub)) _ z)
    intro i z hz
    rw [Pi.sub_apply,H.paint_disk _ _ hz,sub_nonpos]
    by_cases hi : i = m
    · rw [hi,dm]; exact hp z
    · obtain ⟨k,rfl⟩ := surj i hi
      rw [← he] at hz
      exact (G.paint_disk (d ∘ e) _ hz).ge
  have mean : Mean 0 (Real.exp t) (H.paint d ∘ (H.hole m).map)
      (d m + t * H.slope d m) := by
    refine ⟨(H.paint_continuous d).comp_continuousOn <|
        (H.hole m).map.continuousOn.mono <| by
          rw [abs_of_pos (Real.exp_pos _)]
          exact sphere_subset_closedBall.trans hdom,
      H.average_paint_of d ht.le m hdom (fun z hz hz' => H.mem_free.mpr ?_)⟩
    intro i
    by_cases hi : i = m
    · subst i
      rintro ⟨w,hw,h⟩
      have hw' := mem_closedBall_zero_iff.mp hw
      have eq := (H.hole m).map.injOn
        (hdom (mem_closedBall_zero_iff.mpr (hw'.trans (Real.one_le_exp ht.le))))
        (hdom (mem_closedBall_zero_iff.mpr hz'.le)) h
      subst w
      exact hz.not_ge hw'
    · obtain ⟨k,rfl⟩ := surj i hi
      rw [← he]
      exact G.mem_free.mp (hf z hz'.le) k
  rw [dm,zero_add] at mean
  have slope : H.slope d m ≤ b / t := by
    rw [le_div_iff₀' ht]
    apply mean.mono (Mean.const b)
    intro z hz
    rw [mem_sphere_zero_iff_norm,abs_of_pos (Real.exp_pos _)] at hz
    exact (le _).trans (hb z hz.le)
  let v i := if i = m then b else 0
  let a := fun _ : ι => x m
  have hd (r) (hr : r ∈ dom) (z) :
      dist (solve H (seg a x r) z) (solve G (seg a x r ∘ e) z) ≤ H.paint v z := by
    refine H.le_paint v ((solve_continuous ..).dist (solve_continuous ..))
      (fun w hw => (on_solve H _ w hw).dist (on_solve G _ w (sub hw))) ?_ z
    intro i w hw
    rw [solve_disk _ _ _ hw]
    by_cases hi : i = m
    · subst i
      rw [dist_comm,seg_const (show a m = x m from rfl)]
      apply le_trans (b := P w)
      · apply solve_le
        intro k
        rw [dist_comm]
        exact (dist_mix_left hr ..).trans_le
          (mul_le_of_le_one_left dist_nonneg hr.2)
      · obtain ⟨u,hu,rfl⟩ := hw
        simpa [v] using hb u ((mem_closedBall_zero_iff.mp hu).trans (Real.one_le_exp ht.le))
    · obtain ⟨k,rfl⟩ := surj i hi
      rw [← he] at hw
      rw [solve_disk _ _ _ hw]
      simp [v,hi]
  let q := Function.invFun e
  have q_e (k) : q (e k) = k := Function.leftInverse_invFun e.injective k
  have e_q {i} (hi : a i ≠ x i) : e (q i) = i := by
    obtain ⟨k,rfl⟩ := surj i (by rintro rfl; exact hi rfl)
    rw [q_e]
  have bij : BijOn q {i | a i ≠ x i} {k | a (e k) ≠ x (e k)} :=
    ⟨fun i hi => show a (e (q i)) ≠ x (e (q i)) from by rw [e_q hi]; exact hi,
      fun i hi j hj h => by rw [← e_q hi,h,e_q hj],
      fun k hk => ⟨_,hk,q_e k⟩⟩
  have h := (abs_le.mp (matched_change H G a x (a ∘ e) (x ∘ e) q bij (H.slope v)
    (fun i hi => paint_match hd (by rw [he,e_q hi]) rfl
      (by rw [e_q hi]) (_root_.ite_eq_right (by rintro rfl; exact hi rfl))))).2
  have c₁ : j H a = 0 := j_const ..
  have c₂ : j G (a ∘ e) = 0 := j_const ..
  rw [c₁,c₂,sub_zero,sub_zero,← finsum_eq_sum_of_fintype] at h
  change _ ≤ 2 * π * ∑ᶠ i, d i * H.slope v i at h
  rw [H.slope_symm,finsum_eq_sum_of_fintype] at h
  rw [← sub_le_iff_le_add']
  refine h.trans ?_
  simp [v]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left slope hb0)
    (show 0 ≤ 2 * π by positivity)).trans
  exact le_of_eq (by ring)

end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
