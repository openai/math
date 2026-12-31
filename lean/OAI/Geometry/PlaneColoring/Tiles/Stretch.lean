module

public import Mathlib.Analysis.Complex.Basic

/-!
# Make the rising-diagonal grid sufficiently fine

Use the inverse of a very expansive radial map. The forward scale has
wide plateaus at a prescribed locally finite set of radii. We require
this exact-scaling property to sample the wheel contacts without changing
their combinatorics.
-/

noncomputable section
namespace OAI.Geometry.PlaneColoring.Tiles

open Set Filter Metric _root_.Topology

/-- A monotone scale factor `≥1` gives a radial homeomorphism that expands
distances from `x` by at least half the scale factor there. -/
private theorem radial (g : ℝ → ℝ) (hc : Continuous g)
    (hm : Monotone g) (hg : ∀ t, 1 ≤ g t) :
    ∃ f : ℂ ≃ₜ ℂ, (∀ x, f x = g ‖x‖ • x) ∧
      ∀ x y, g ‖x‖ * dist x y ≤ 2 * dist (f x) (f y) := by
  let f (x : ℂ) := g ‖x‖ • x
  have hp t : 0 ≤ g t := le_trans zero_le_one (hg t)
  have nf x : ‖f x‖ = g ‖x‖ * ‖x‖ := by
    simp [f, abs_of_nonneg (hp _)]
  have hs (x y : ℂ) (h : ‖y‖ ≤ ‖x‖) :
      g ‖x‖ * dist x y ≤ 2 * dist (f x) (f y) := by
    have eq : dist (f x) (g ‖x‖ • y) = g ‖x‖ * dist x y := by
      rw [dist_eq_norm, dist_eq_norm]
      unfold f
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp _)]
    have eq' : dist (f y) (g ‖x‖ • y) = (g ‖x‖ - g ‖y‖) * ‖y‖ := by
      rw [dist_comm, dist_eq_norm]
      unfold f
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hm h))]
    have : dist (f y) (g ‖x‖ • y) ≤ ‖f x‖ - ‖f y‖ := by
      rw [eq', nf, nf, sub_mul]
      gcongr
      exact hp _
    rw [← eq, two_mul]
    apply dist_triangle _ (f y) _ |>.trans
    exact add_le_add le_rfl (this.trans (by rw [dist_eq_norm]; exact norm_sub_norm_le _ _))
  have exp (x y : ℂ) : g ‖x‖ * dist x y ≤ 2 * dist (f x) (f y) := by
    rcases le_total ‖y‖ ‖x‖ with h|h
    · exact hs x y h
    · rw [dist_comm, dist_comm (f x)]
      exact (mul_le_mul_of_nonneg_right (hm h) dist_nonneg).trans (hs y x h)
  have exp' (x y : ℂ) : dist x y ≤ 2 * dist (f x) (f y) :=
    (le_mul_of_one_le_left dist_nonneg (hg _)).trans (exp x y)
  have inj : Function.Injective f := by
    intro x y h
    simpa [h] using exp' x y
  have surj : Function.Surjective f := by
    intro y
    have hc' : Continuous fun t : ℝ => g ‖t • y‖ * t := by fun_prop
    obtain ⟨t,_,e⟩ := intermediate_value_Icc zero_le_one hc'.continuousOn
      (show 1 ∈ _ by constructor <;> simp [hg])
    dsimp only at e
    exact ⟨t • y, by unfold f; rw [smul_smul, e, one_smul]⟩
  let e := Equiv.ofBijective f ⟨inj,surj⟩
  have einv : Continuous e.symm := by
    refine Metric.continuous_iff.mpr fun x ε hε => ⟨ε/2, by positivity, fun y hy => ?_⟩
    apply (exp' _ _).trans_lt
    change 2 * dist (e (e.symm y)) (e (e.symm x)) < ε
    simpa using (show 2 * dist y x < ε by linarith)
  exact ⟨⟨e, show Continuous f by unfold f; fun_prop, einv⟩, fun _ => rfl, exp⟩

private structure Ramp (K : Set ℂ) (b : ℝ) where
  f : ℝ → ℝ
  cont : Continuous f
  mono : Monotone f
  nn (t) : 0 ≤ f t
  small : ∀ t ≤ b-1, f t = 0
  large : ∀ t ≥ b, f t = 1
  plateau : ∀ x ∈ K, ∀ᶠ t in 𝓝 ‖x‖, f t = f ‖x‖

private theorem exists_ramp (K : Set ℂ) (b : ℝ)
    (hk : {x ∈ K | ‖x‖ ≤ b}.Finite) : Nonempty (Ramp K b) := by
  let E := norm '' {x ∈ K | ‖x‖ ≤ b}
  have hf : E.Finite := hk.image _
  obtain ⟨r,hr⟩ := ((Ioo_infinite (show b-1 < b by linarith)).sdiff hf).nonempty
  obtain ⟨ε,hε,hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    ((isOpen_Ioo.sdiff hf.isClosed).mem_nhds hr)
  let f (t : ℝ) := max 0 (min 1 ((t-r)/ε))
  have h0 (t) (ht : t ≤ r) : f t = 0 :=
    max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hε.le))
  have h1 (t) (ht : r+ε ≤ t) : f t = 1 := by
    unfold f
    rw [min_eq_left ((le_div_iff₀ hε).mpr (by linarith)), max_eq_right zero_le_one]
  have hr' : r+ε < b :=
    (hsub (show r+ε ∈ closedBall r ε by simp [abs_of_pos hε])).1.2
  refine ⟨⟨f, by unfold f; fun_prop, ?_, fun _ => le_max_left _ _,
    fun _ ht => h0 _ (ht.trans hr.1.1.le), fun _ ht => h1 _ (hr'.le.trans ht), ?_⟩⟩
  · intro a b hab
    unfold f
    gcongr
  intro x hx
  rcases lt_or_ge ‖x‖ r with h|h
  · filter_upwards [gt_mem_nhds h] with t ht
    rw [h0 _ h.le, h0 _ (show t < r from ht).le]
  have h' : r+ε < ‖x‖ := by
    by_contra! hn
    have : ‖x‖ ∈ closedBall r ε := by
      rw [mem_closedBall, Real.dist_eq, abs_le]
      constructor <;> linarith
    exact (hsub this).2 ⟨x, ⟨hx,hn.trans hr'.le⟩, rfl⟩
  filter_upwards [lt_mem_nhds h'] with t ht
  rw [h1 _ h'.le, h1 _ (show r+ε < t from ht).le]

variable {K : Set ℂ} (r : ∀ n : ℕ, Ramp K n)

private theorem cutoff {t : ℝ} {M n : ℕ} (ht : t+1 < M)
    (hn : n ∉ Finset.range M) : (r n).f t = 0 := by
  simp only [Finset.mem_range, not_lt] at hn
  have : (M:ℝ) ≤ n := by exact_mod_cast hn
  exact (r n).small t (by linarith)

private theorem plateau (x) (hx : x ∈ K) :
    ∀ᶠ z in 𝓝 x, ∀ n, (r n).f ‖z‖ = (r n).f ‖x‖ := by
  obtain ⟨M,hM⟩ := exists_nat_gt (‖x‖+1)
  have hf : ∀ᶠ t in 𝓝 ‖x‖, ∀ n ∈ Finset.range M, (r n).f t = (r n).f ‖x‖ :=
    (Finset.eventually_all _).mpr fun n _ => (r n).plateau x hx
  suffices ∀ᶠ t in 𝓝 ‖x‖, ∀ n, (r n).f t = (r n).f ‖x‖ from
    (continuous_norm.tendsto x).eventually this
  filter_upwards [hf, gt_mem_nhds (lt_sub_iff_add_lt.mpr hM)] with t ht h
  have ht' := lt_sub_iff_add_lt.mp h
  intro n
  by_cases hn : n ∈ Finset.range M
  · exact ht _ hn
  · rw [cutoff r hM hn, cutoff r (show t+1 < M from ht') hn]

private theorem majorize (c : ℕ → ℝ) (hc : ∀ n, 0 ≤ c n) :
    ∃ g : ℝ → ℝ, Continuous g ∧ Monotone g ∧ (∀ t, 1 ≤ g t) ∧
      (∀ n t, ↑n ≤ t → c n < g t) ∧
      ∀ s t, (∀ n, (r n).f s = (r n).f t) → g s = g t := by
  let g (t : ℝ) := 1 + ∑ᶠ n, c n * (r n).f t
  let g' (M : ℕ) (t : ℝ) := 1 + ∑ n ∈ Finset.range M, c n * (r n).f t
  have eq (M : ℕ) (t : ℝ) (h : t+1 < M) : g t = g' M t := by
    unfold g g'
    refine congrArg _ (finsum_eq_sum_of_support_subset _ ?_)
    intro n hn
    by_contra hn'
    exact hn (by dsimp only; rw [cutoff r h hn', mul_zero])
  have nn n t : 0 ≤ c n * (r n).f t := mul_nonneg (hc n) ((r n).nn t)
  refine ⟨g, ?_, ?_, ?_, ?_, ?_⟩
  · refine continuous_iff_continuousAt.mpr fun t => ?_
    obtain ⟨M,hM⟩ := exists_nat_gt (t+1)
    have : Continuous (g' M) :=
      continuous_const.add <| continuous_finsetSum _ fun n _ =>
        continuous_const.mul (r n).cont
    refine this.continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds (lt_sub_iff_add_lt.mpr hM)] with s hs
    exact eq M s (lt_sub_iff_add_lt.mp hs)
  · intro s t h
    obtain ⟨M,hM⟩ := exists_nat_gt (t+1)
    rw [eq M t hM, eq M s (by linarith)]
    exact add_le_add le_rfl <| Finset.sum_le_sum fun n _ =>
      mul_le_mul_of_nonneg_left ((r n).mono h) (hc n)
  · intro t
    obtain ⟨M,hM⟩ := exists_nat_gt (t+1)
    rw [eq M t hM]
    exact le_add_of_nonneg_right <| Finset.sum_nonneg fun n _ => nn n t
  · intro n t h
    obtain ⟨M,hM⟩ := exists_nat_gt (t+1)
    have h' : n ∈ Finset.range M := Finset.mem_range.mpr (by
      exact_mod_cast (show (n:ℝ) < M by linarith))
    rw [eq M t hM]
    have this := Finset.single_le_sum (f := fun k => c k * (r k).f t)
      (fun k _ => nn k t) h'
    rw [(r n).large t h, mul_one] at this
    exact this.trans_lt (lt_add_of_pos_left _ zero_lt_one)
  · intro s t h
    unfold g
    simp_rw [h]

/-- Make the mesh arbitrarily fine, retaining exact similarity in every relevant
window based at the locally finite set `K`. The point `p` is a grid-coordinate
reference; at some base point `x`, all grid points `z` within the radius `R` of
`p` map into `U x`. Moreover when `x ∈ K`, order tests against the coordinates
of `x` can simply be applied in the grid, thanks to the scaling equation. -/
public theorem stretch (K : Set ℂ) (hk : ∀ b, {x ∈ K | ‖x‖ ≤ b}.Finite)
    (U : ℂ → Set ℂ) (hu : ∀ x, U x ∈ 𝓝 x) (R : ℝ) (hR : 0 ≤ R) :
    ∃ h : ℂ ≃ₜ ℂ, (∀ x, ∃ t : ℝ, 0 < t ∧ h x = t • x) ∧
      ∀ p, ∃ x, ∀ z, dist p z ≤ R →
        h z ∈ U x ∧ (x ∈ K → ∃ t : ℝ, 0 < t ∧ z - h.symm x = t • (h z - x)) := by
  let r (n : ℕ) : Ramp K n := (exists_ramp K n (hk n)).some
  let V (x) := U x ∩ {y | x ∈ K → ∀ n, (r n).f ‖y‖ = (r n).f ‖x‖}
  have hV x : V x ∈ 𝓝 x := by
    refine inter_mem (hu x) ?_
    by_cases hx : x ∈ K
    · exact (plateau r x hx).mono fun _ h _ => h
    · exact mem_of_superset univ_mem (fun _ _ h => (hx h).elim)

  have lebesgue (n : ℕ) : ∃ ε > (0:ℝ), ∀ y ∈ closedBall (0:ℂ) (n+1:ℝ),
      ∃ x, ball y ε ⊆ interior (V x) :=
    lebesgue_number_lemma_of_metric (isCompact_closedBall ..)
      (fun _ => isOpen_interior)
      (fun y _ => mem_iUnion.mpr ⟨y, mem_interior_iff_mem_nhds.mpr (hV y)⟩)
  choose ε hε cover using lebesgue

  obtain ⟨g,hc,hm,hg,hbig,hplateau⟩ := majorize r (fun n => 2*R / ε n)
    (fun n => div_nonneg (by positivity) (hε n).le)
  obtain ⟨f,hf,hexp⟩ := radial g hc hm hg
  have hp t : 0 < g t := lt_of_lt_of_le zero_lt_one (hg t)
  refine ⟨f.symm, fun x => ⟨(g ‖f.symm x‖)⁻¹, inv_pos.mpr (hp _), ?_⟩, ?_⟩
  · have e : x = g ‖f.symm x‖ • f.symm x := by rw [← hf, f.apply_symm_apply]
    conv_rhs => rhs; rw [e]
    rw [inv_smul_smul₀ (hp _).ne']

  intro p
  let n := ⌊‖f.symm p‖⌋₊
  obtain ⟨x,hx⟩ := cover n (f.symm p) (by
    rw [mem_closedBall, dist_zero_right]
    exact (Nat.lt_floor_add_one _).le)
  refine ⟨x, ?_⟩
  intro z hz
  have hz' : f.symm z ∈ ball (f.symm p) (ε n) := by
    rw [mem_ball, dist_comm]
    apply (mul_lt_mul_iff_right₀ (hp ‖f.symm p‖)).mp
    apply (hexp ..).trans_lt
    rw [f.apply_symm_apply, f.apply_symm_apply]
    exact (mul_le_mul_of_nonneg_left hz (by norm_num)).trans_lt
      ((div_lt_iff₀ (hε n)).mp (hbig _ _ (Nat.floor_le (norm_nonneg _))))
  have hz'' := interior_subset (hx hz')
  refine ⟨hz''.1, fun hxk => ⟨_, hp ‖f.symm z‖, ?_⟩⟩
  rw [smul_sub, ← hf, f.apply_symm_apply, hplateau _ _ (hz''.2 hxk), ← hf]
  rfl

end OAI.Geometry.PlaneColoring.Tiles
