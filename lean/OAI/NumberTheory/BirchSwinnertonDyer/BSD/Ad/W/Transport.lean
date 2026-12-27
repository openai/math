module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Ledger
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.W.Disk

/-!
# Transporting costs

Exact W isometric embedding/tensor and exact cover formulas
by tracking on paths, thus reducing to identities of frozen fluxes.

Also a stability form for two configurations with matched holes
on which data change: the discrepancy of fluxes is estimated from
a bound on discrepancy of solutions at collar depth.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal

namespace W
variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {Y : Type*} [MetricSpace Y] [CAT0 Y] [CompleteSpace Y] [WSpace Y]
variable {Z : Type*} [MetricSpace Z] [CAT0 Z] [CompleteSpace Z] [WSpace Z]

namespace Impl
variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
  {ι : Type} [Finite ι] [Nonempty ι]

lemma Preserves.j_eq {p : X → Y} (hp : Preserves p) (hd : Isometry p)
    (H : Config S ι) (x) :
    j H (p ∘ x) = j H x := by
  let := Fintype.ofFinite ι
  let a : ι → X := fun _ => x (Classical.arbitrary ι)
  let y := fun r => p ∘ seg a x r
  have tr := tracks_j H y (fun i => dist (a i) (x i)) (by
    intro _ hr _ hs i
    exact (hd.dist_eq ..).trans (dist_mix_mix hr hs ..) |>.le)
  have e : ∀ᶠ u in Step.small,
      ∑ i, pace H y u i = ∑ i, pace H (seg a x) u i := by
    filter_upwards [small_room H] with u hu
    refine Finset.sum_congr rfl fun i _ => ?_
    apply (mean_spray hu ..).eq (mean_spray hu ..)
    intro z _
    simp only [spray, y, Function.comp_apply, ← hp.map_solve H, hd.dist_eq]
  simpa [y, a, Function.comp_def] using tr.same_change (tracks_seg H a x) e

lemma Preserves₂.j_eq {p : X → Y → Z} (hp : Preserves₂ p)
    (hd : ∀ x x' y y', dist (p x y) (p x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2)
    (H : Config S ι) (x y) :
    j H (fun i => p (x i) (y i)) = j H x + j H y := by
  let := Fintype.ofFinite ι
  let a : ι → X := fun _ => x (Classical.arbitrary ι)
  let b : ι → Y := fun _ => y (Classical.arbitrary ι)
  let z := fun r i => p (seg a x r i) (seg b y r i)
  have tr := tracks_j H z (fun i => dist (a i) (x i) + dist (b i) (y i)) (by
    intro r hr s hs i
    rw [mul_add, ← dist_mix_mix hr hs, ← dist_mix_mix hr hs,
      ← sq_le_sq₀ dist_nonneg (by positivity)]
    dsimp [z,seg]
    rw [hd, add_sq]
    exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl)
  have e : ∀ᶠ u in Step.small, ∑ i, pace H z u i =
      ∑ i, pace H (seg a x) u i + ∑ i, pace H (seg b y) u i := by
    filter_upwards [small_room H] with u hu
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply (mean_spray hu ..).eq ((mean_spray hu ..).add (mean_spray hu ..))
    intro w _
    simp only [spray,z, ← hp.map_solve H, hd]
    ring
  simpa [z,a,b] using tr.same_change ((tracks_seg H a x).add (tracks_seg H b y)) e

end Impl

variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
  {ι : Type} [Fintype ι] [Nonempty ι]
variable {T : Type} [MetricSpace T] [Surface T] [GoodMetric T] [CompactSpace T] [ConnectedSpace T]
  {κ : Type} [Fintype κ] [Nonempty κ]

/-- Cover formula. Data on κ holes (of G) pulled back to ι holes (of H);
the total cost is multiplied by the number of sheets.
We state multiplicity as the direct change-of-index identity needed. -/
lemma j_cover (H : Config S ι) (G : Config T κ)
    (p : S → T) (q : ι → κ) (d : ℝ)
    (hp : HolOn p univ)
    (hf : MapsTo p H.free G.free)
    (match_holes : ∃ δ > (0:ℝ), ∀ i z, ‖z‖ ≤ Real.exp δ →
      p ((H.hole i).map z) = (G.hole (q i)).map z)
    (mult : ∀ f : κ → ℝ, ∑ i, f (q i) = d * ∑ k, f k)
    (x : κ → X) :
    j H (x ∘ q) = d * j G x := by
  obtain ⟨δ,hδ,h⟩ := match_holes
  have eq (y : κ → X) :
      solve G y ∘ p = solve H (y ∘ q) := by
    refine eq_solve H _ ((solve_continuous ..).comp <|
      continuousOn_univ.mp hp.continuousOn)
      ((on_solve G y).comp (hp.mono (subset_univ _)) hf) ?_
    rintro i _ ⟨z,hz,rfl⟩
    rw [Function.comp_apply,h i z ((mem_closedBall_zero_iff.mp hz).trans
      (Real.one_le_exp hδ.le))]
    exact solve_disk _ _ _ (mem_image_of_mem _ hz)
  let a : κ → X := fun _ => x (Classical.arbitrary κ)
  have e : ∀ᶠ u in Step.small,
      ∑ i, pace H (seg (a ∘ q) (x ∘ q)) u i = d * ∑ k, pace G (seg a x) u k := by
    filter_upwards [Step.small_lt hδ, small_room H, small_room G] with u hu hr hr'
    rw [← mult]
    refine Finset.sum_congr rfl fun i _ => ?_
    apply (mean_spray hr ..).eq (mean_spray hr' ..)
    intro z hz
    change spray H (seg a x u.r ∘ q) _ _ _ _ = _
    simp only [spray, ← eq, Function.comp_apply]
    rw [h i z]
    · rfl
    · rw [mem_sphere_zero_iff_norm, abs_of_pos (Real.exp_pos _)] at hz
      exact hz.le.trans (Real.exp_le_exp.mpr hu.le)
  simpa [a,Function.comp_def] using
    (tracks_seg H _ _).same_change ((tracks_seg G a x).scale d) e

/-- Comparison condition at a matched pair of holes.
Using a fixed isometry, the hole data match for each problem and
the solution discrepancy through the data interpolation is bounded
in angular mean at rate b. -/
def Matched (H : Config S ι) (G : Config T κ)
    (x x' : ι → X) (y y' : κ → Y) (i : ι) (k : κ) (b : ℝ) : Prop :=
  ∃ p : X → Y, Isometry p ∧ p (x i) = y k ∧ p (x' i) = y' k ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ r ∈ dom, ∃ φ,
      Mean 0 (Real.exp t) φ (t*b) ∧
      ∀ z, ‖z‖ = Real.exp t →
        dist (p (solve H (seg x x' r) ((H.hole i).map z)))
          (solve G (seg y y' r) ((G.hole k).map z)) ≤ φ z

omit [CompleteSpace X] [CompleteSpace Y] [WSpace X] [WSpace Y] in
lemma mix_of_isometry {p : X → Y} (hp : Isometry p) {r : ℝ} (hr : r ∈ dom) (x y) :
    p (mix r x y) = mix r (p x) (p y) := by
  refine IsMix.eq_mix ?_ hr
  simpa [IsMix,hp.dist_eq] using isMix_mix hr x y

section
variable {H : Config S ι} {G : Config T κ}
    {x x' : ι → X} {y y' : κ → Y} {i : ι} {k : κ} {b : ℝ}

lemma Mean.abs_mono {c : ℂ} {R : ℝ} {f g : ℂ → ℝ} {a b : ℝ}
    (h : Mean c R f a) (k : Mean c R g b)
    (he : ∀ z ∈ sphere c |R|, |f z| ≤ g z) :
    |a| ≤ b :=
  abs_le.mpr ⟨by
    simpa using (k.scale (-1)).mono h fun z hz => by
      simpa using (abs_le.mp (he z hz)).1,
    h.mono k (fun z hz => (abs_le.mp (he z hz)).2)⟩

lemma Matched.cost (h : Matched H G x x' y y' i k b) :
    ∀ᶠ u in Step.small,
      |pace H (seg x x') u i - pace G (seg y y') u k| ≤
      2 * π * dist (x i) (x' i) * b * u.h := by
  obtain ⟨p,hp,hx,hx',h⟩ := h
  have eq (r) (hr : r ∈ dom) : p (seg x x' r i) = seg y y' r k := by
    rw [seg,mix_of_isometry hp hr,hx,hx']; rfl
  filter_upwards [small_room H,small_room G,Step.tendsto.eventually h] with u hu hv h
  obtain ⟨φ,m,hφ⟩ := h u.r u.rm
  have ht := u.t_pos
  let d := dist (seg x x' u.s i) (seg x x' u.r i)
  apply le_trans (b:=π/u.t * (2*d) * (u.t*b))
  · apply ((mean_spray hu ..).sub (mean_spray hv ..)).abs_mono (m.scale _)
    intro z hz
    rw [mem_sphere_zero_iff_norm, abs_of_pos (Real.exp_pos _)] at hz
    dsimp only [spray]
    rw [← mul_sub, abs_mul, abs_of_pos (show 0 < π/u.t by positivity),
      mul_assoc (_ / _) (2*d)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold d
    rw [← hp.dist_eq, ← hp.dist_eq (seg x x' u.r i), ← eq _ u.rm, ← eq _ u.sm,
      show ∀ a b c : ℝ, a - (b-c) = a-b+c from by intros; ring]
    apply (quad_abs ..).trans
    rw [hp.dist_eq (seg x x' u.s i) (seg x x' u.r i)]
    exact mul_le_mul_of_nonneg_left (hφ _ hz) (by positivity)
  · dsimp [d]
    rw [dist_comm (seg x x' u.s i),step_dist]
    apply le_of_eq
    field_simp

end

lemma matched_change (H : Config S ι) (G : Config T κ)
    (x x' : ι → X) (y y' : κ → Y)
    (q : ι → κ) (hq : BijOn q {i | x i ≠ x' i} {k | y k ≠ y' k})
    (b : ι → ℝ)
    (hm : ∀ i, x i ≠ x' i → Matched H G x x' y y' i (q i) (b i)) :
    |(j H x' - j H x) - (j G y' - j G y)| ≤
      2 * π * ∑ i, dist (x i) (x' i) * b i := by
  classical
  let s := ({i | x i ≠ x' i} : Set ι).toFinset
  let t := ({k | y k ≠ y' k} : Set κ).toFinset
  have h : ∀ᶠ u in Step.small, ∀ i ∈ s,
      |pace H (seg x x') u i - pace G (seg y y') u (q i)| ≤
        2 * π * dist (x i) (x' i) * b i * u.h :=
    eventually_all.mpr fun i => eventually_all.mpr fun hi =>
      (hm i (mem_toFinset.mp hi)).cost
  suffices h' : ∀ᶠ u in Step.small,
      |∑ i, pace H (seg x x') u i - ∑ k, pace G (seg y y') u k| ≤
        (2 * π * ∑ i, dist (x i) (x' i) * b i) * u.h by
    rw [sub_sub_sub_comm]
    simpa using ((tracks_seg H x x').sub (tracks_seg G y y')).abs_bound h'
  filter_upwards [h] with u hu
  have hq' : ∀ f : κ → ℝ, ∑ i ∈ s, f (q i) = ∑ k ∈ t, f k := by
    intro f
    refine Finset.sum_bij (fun i _ => q i)
      (fun _ hi => mem_toFinset.mpr (hq.1 (mem_toFinset.mp hi)))
      (fun _ hi _ hj => hq.2.1 (mem_toFinset.mp hi) (mem_toFinset.mp hj))
      ?_ (fun _ _ => rfl)
    intro k hk
    obtain ⟨i,hi,e⟩ := hq.2.2 (mem_toFinset.mp hk)
    exact ⟨i,mem_toFinset.mpr hi,e⟩
  rw [← Finset.sum_subset (Finset.subset_univ s),
    ← Finset.sum_subset (Finset.subset_univ t),
    ← hq', ← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ s),
    Finset.mul_sum,Finset.sum_mul]
  · apply (Finset.abs_sum_le_sum_abs ..).trans
    exact Finset.sum_le_sum fun i hi => by rw [← mul_assoc _ _ (b i)]; exact hu i hi
  · simp +contextual [s]
  · exact fun k _ hk => pace_zero _ _ (by simpa [t] using hk)
  · exact fun i _ hi => pace_zero _ _ (by simpa [s] using hi)

end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
