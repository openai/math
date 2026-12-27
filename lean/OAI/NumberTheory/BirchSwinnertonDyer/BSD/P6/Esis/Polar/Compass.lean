module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar.Crystal
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

/-!
# Sums of homogeneous kernels

A smooth homogeneous kernel of negative degree on real nonzero rows,
weighted by coefficients of mean zero on tiles, yields a well-defined
lattice sum. Indeed after averaging twice over shifts the kernel gains
two orders of decay. Uniform on compact parameters.

For degree strictly below −2, also direct absolute convergence.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar

open Filter Topology

open Matrix
open scoped ContDiff ComplexConjugate



open Set

section NormalSeries

variable {X Y ι E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable {s : Set X} {f : X → ι → E}

/-- Normally convergent series of functions. -/
def NormalSeries (s : Set X) (f : X → ι → E) : Prop :=
  ∃ a : ι → ℝ, Summable a ∧ (∀ i, 0 ≤ a i) ∧ ∀ x ∈ s, ∀ i, ‖f x i‖ ≤ a i

namespace NormalSeries

theorem summable [CompleteSpace E] (h : NormalSeries s f) {x} (hx : x ∈ s) :
    Summable (f x) := by
  obtain ⟨_, ha, _, h⟩ := h
  exact ha.of_norm_bounded (h _ hx)

theorem bounded {a : ι → ℝ} (ha : Summable a)
    (hf : ∀ x ∈ s, ∀ i, ‖f x i‖ ≤ a i) :
    NormalSeries s f :=
  ⟨_, ha.norm, fun _ => norm_nonneg _, fun x hx i => (hf x hx i).trans (le_abs_self _)⟩


theorem cof [TopologicalSpace X] (hs : IsCompact s)
    (hc : ∀ i, ContinuousOn (fun x => f x i) s)
    {a : ι → ℝ} (ha : Summable a)
    (hf : ∀ᶠ i in cofinite, ∀ x ∈ s, ‖f x i‖ ≤ a i) :
    NormalSeries s f := by
  classical
  choose b hb using fun i => hs.exists_bound_of_continuousOn (hc i)
  let g i := if ∀ x ∈ s, ‖f x i‖ ≤ a i then a i else b i
  apply bounded (a := g)
  · refine ha.congr_cofinite (hf.mono fun i hi => ?_)
    exact (_root_.ite_eq_left hi).symm
  · intro x hx i
    unfold g
    split
    · rename_i h; exact h x hx
    · exact hb i _ hx

theorem mono (h : NormalSeries s f) {s'} (hs : s' ⊆ s) :
    NormalSeries s' f :=
  let ⟨_, h₁, h₂, h⟩ := h
  ⟨_, h₁, h₂, fun _ hx => h _ (hs hx)⟩

theorem comp (h : NormalSeries s f) {t : Set Y} {k : Y → X} (hk : MapsTo k t s) :
    NormalSeries t (fun y => f (k y)) :=
  let ⟨_, h₁, h₂, h⟩ := h
  ⟨_, h₁, h₂, fun _ hx => h _ (hk hx)⟩

theorem congr (h : NormalSeries s f) {g} (hg : ∀ x ∈ s, ∀ i, f x i = g x i) :
    NormalSeries s g :=
  let ⟨_, h₁, h₂, h⟩ := h
  ⟨_, h₁, h₂, fun x hx i => hg x hx i ▸ h x hx i⟩

theorem dominate (h : NormalSeries s f) {g : X → ι → F}
    (c : ℝ) (hg : ∀ x ∈ s, ∀ i, ‖g x i‖ ≤ c * ‖f x i‖) :
    NormalSeries s g := by
  obtain ⟨_, ha, _, h⟩ := h
  exact bounded (ha.mul_left |c|) fun x hx i => (hg x hx i).trans <|
    mul_le_mul (le_abs_self c) (h x hx i) (norm_nonneg _) (abs_nonneg _)

end NormalSeries

end NormalSeries

@[simp]
theorem norm_rowCast_real (v : Row ℤ) : ‖rowCast ℝ v‖ = ‖v‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    simpa [Int.norm_eq_abs] using norm_le_pi_norm v i
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    simpa [Int.norm_eq_abs] using norm_le_pi_norm (rowCast ℝ v) i

theorem large_row (b : ℝ) : ∀ᶠ v : Row ℤ in cofinite, b ≤ ‖v‖ := by
  rw [← cocompact_eq_cofinite]
  exact tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop b)

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E]

private theorem taylor [NormedSpace ℝ E] {s : Set X} (hs : Convex ℝ s)
    {x y} (hx : x ∈ s) (hy : y ∈ s) (hr : ∀ z ∈ s, ‖z-x‖ ≤ ‖y-x‖)
    {f : X → E} (hf : ∀ z ∈ s, ContDiffAt ℝ 2 f z)
    {C : ℝ} (hb : ∀ z ∈ s, ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ C) :
    ‖f y - f x - fderiv ℝ f x (y-x)‖ ≤ C * ‖y-x‖^2 := by
  have hC : 0 ≤ C := le_trans (b := ‖fderiv ℝ (fderiv ℝ f) x‖) (norm_nonneg (fderiv ℝ (fderiv ℝ f) x)) (hb x hx)
  rw [sq, ← mul_assoc]
  apply hs.norm_image_sub_le_of_norm_fderiv_le' _ _ hx hy
  · exact fun z hz => (hf z hz).differentiableAt (by decide)
  intro z hz
  exact (hs.norm_image_sub_le_of_norm_fderiv_le (fun w hw =>
    ((hf w hw).fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
    hb hx hz).trans (mul_le_mul_of_nonneg_left (hr z hz) hC)

-- Real action on E: already NormedSpace ℂ E and use [NormedSpace ℝ E] explicit
variable [NormedSpace ℝ E] [NormedSpace ℂ E]

/-- Smooth homogeneous (size exponent at least r) kernel with parameters.
Put the value at zero row to zero. -/
structure Compass (s : Set X) (r : ℝ) (f : X → Row ℝ → E) : Prop where
  smooth : ∀ x ∈ s, ∀ y ≠ 0, ContDiffAt ℝ 2 (Function.uncurry f) (x, y)
  zero : ∀ x ∈ s, f x 0 = 0
  scale : ∀ x ∈ s, ∀ t : ℝ, 1 ≤ t →
    ∃ a : ℂ, ‖a‖ ≤ t ^ (-r) ∧ ∀ y, f x (t • y) = a • f x y


namespace Compass

variable {s : Set X} {r : ℝ} {f : X → Row ℝ → E}

lemma cont (h : Compass s r f) (y) : ContinuousOn (fun x => f x y) s := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact continuousOn_const.congr h.zero
  intro x hx
  exact ((h.smooth x hx y hy).continuousAt.comp (f := fun x => (x,y)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt

/-- Direct absolute convergence above exponent two. -/
lemma normal (h : Compass s r f) (hs : IsCompact s) (hr : 2 < r) :
    NormalSeries s (fun x v => f x (rowCast ℝ v)) := by
  have hc : ContinuousOn (Function.uncurry f) (s ×ˢ Metric.sphere 0 1) := by
    intro ⟨x,y⟩ ⟨hx, hy⟩
    exact (h.smooth x hx y (by rintro rfl; simp at hy)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (hs.prod (isCompact_sphere ..)).exists_bound_of_continuousOn hc
  refine .cof hs (fun v => h.cont _) ((EisensteinSeries.summable_one_div_norm_rpow hr).mul_right C) ?_
  filter_upwards [large_row 1] with v hv x hx
  have v0 : 0 < ‖v‖ := lt_of_lt_of_le zero_lt_one hv
  obtain ⟨a,ha,hf⟩ := h.scale x hx _ hv
  let y := ‖v‖⁻¹ • rowCast ℝ v
  have hy : y ∈ Metric.sphere 0 1 := by simp [y, norm_smul, v0.ne']

  rw [show rowCast ℝ v = ‖v‖ • y from (smul_inv_smul₀ v0.ne' _).symm, hf, norm_smul]
  exact mul_le_mul ha (hC (x,y) ⟨hx,hy⟩) (norm_nonneg _) (Real.rpow_nonneg v0.le _)

private theorem bound (h : Compass s r f) (hs : IsCompact s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ s, ∀ y : Row ℝ, ‖y‖ = 1 →
      ∀ w : Row ℝ, ‖w‖ ≤ 1/2 →
      ‖f x (y+w) - f x y - fderiv ℝ (Function.uncurry f) (x,y) (0,w)‖ ≤ C * ‖w‖^2 := by
  let T := Metric.closedBall (0 : Row ℝ) 2 ∩ {y | 1/2 ≤ ‖y‖}
  have hT : IsCompact T :=
    (isCompact_closedBall ..).inter_right (isClosed_le continuous_const continuous_norm)
  have nz (y) (hy : y ∈ T) : y ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hy.2)
  have hc : ContinuousOn (fderiv ℝ (fderiv ℝ (Function.uncurry f))) (s ×ˢ T) := by
    intro ⟨x,y⟩ ⟨hx,hy⟩
    exact (((h.smooth x hx y (nz y hy)).fderiv_right (m := 1) (by decide)).fderiv_right
      (m := 0) (by decide)).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (hs.prod hT).exists_bound_of_continuousOn (f := fderiv ℝ (fderiv ℝ (Function.uncurry f))) hc
  refine ⟨|C|, abs_nonneg _, fun x hx y hy w hw => ?_⟩
  let Q := ({x} : Set X) ×ˢ Metric.closedBall y ‖w‖
  have sub : Q ⊆ s ×ˢ T := by
    rintro ⟨x',z⟩ ⟨hx', hz⟩
    change x' = x at hx'
    subst x'
    change dist z y ≤ ‖w‖ at hz
    have hd := abs_norm_sub_norm_le z y
    rw [← dist_eq_norm, abs_le] at hd
    exact ⟨hx, by simpa using (show ‖z‖ ≤ 2 by linarith), show 1/2 ≤ ‖z‖ by linarith⟩
  have sub_eq : (x,y+w) - (x,y) = ((0 : X), w) := by simp
  have norm_zw : ‖((0 : X), w)‖ = ‖w‖ := by simp [Prod.norm_def]
  rw [← norm_zw, ← sub_eq]
  refine taylor (s := Q) (f := Function.uncurry f) (x := (x,y)) (y := (x,y+w)) ?_ ?_ ?_ ?_ ?_ ?_
  · exact (convex_singleton _).prod (convex_closedBall ..)
  · simp [Q]
  · simp [Q]
  · rw [sub_eq, norm_zw]
    rintro ⟨x',z⟩ ⟨hx',hz⟩
    change x' = x at hx'
    subst x'
    simpa [Prod.norm_def, Metric.mem_closedBall, dist_eq_norm] using hz
  · exact fun z hz => h.smooth _ (sub hz).1 _ (nz _ (sub hz).2)
  · exact fun z hz => (hC _ (sub hz)).trans (le_abs_self _)



end Compass

omit [NormedSpace ℂ E] in
lemma norm_avg_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {g : ι → E} {b : ℝ} (h : ∀ i, ‖g i‖ ≤ b) : ‖avg g‖ ≤ b := by
  have hn : 0 < (Fintype.card ι : ℝ) := by positivity
  rw [avg, norm_smul, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ hn]
  simpa using norm_sum_le_of_le Finset.univ (fun i _ => h i)

variable {D : ℕ} [NeZero D] {c : Tile D → ℂ}

/-- In a twice-average, subtract arbitrary terms depending on only one
slot at a time. -/
lemma glaze_cancel (hc : ∑ P, c P = 0) (F : Row ℤ → E) (v : Row ℤ)
    (a b : Tile D → E) :
    glaze D (fun v => c (tile D v) • F v) v =
      avg fun i : Tile D × Tile D =>
        let w := reprTile i.1 + reprTile i.2
        c (tile D (v+w)) • (F (v+w) - (a i.1 + b i.2)) := by
  simp only [glaze, smul_sub, smul_add, avg_sub, avg_add]
  have he (P) : ∑ Q, c (P+Q) = 0 := (Equiv.sum_comp (Equiv.addLeft P) c).trans hc
  symm
  rw [sub_eq_self]
  simp_rw [map_add, tile_reprTile, avg]
  apply add_eq_zero_iff_eq_neg.mpr
  simp_rw [Fintype.sum_prod_type, ← add_assoc]
  simp only [← Finset.sum_smul, he, zero_smul, Finset.sum_const_zero, smul_zero]
  rw [Finset.sum_comm]
  have he' (p q) : ∑ i, c (p+i+q) = 0 := by
    simp_rw [add_right_comm _ _ q]
    exact he _
  simp only [← Finset.sum_smul, he', zero_smul, Finset.sum_const_zero, smul_zero, neg_zero]

namespace Compass
variable {s : Set X} {r : ℝ} {f : X → Row ℝ → E}

private lemma finite_bound {ι : Type*} [Finite ι] (k : ι → ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ i, k i ≤ M := by
  obtain ⟨b,hb⟩ := (Set.finite_range k).bddAbove
  exact ⟨max 0 b, le_max_left .., fun i => (hb ⟨i,rfl⟩).trans (le_max_right ..)⟩

lemma glaze_cont (h : Compass s r f) (c : Tile D → ℂ) (v) :
    ContinuousOn (fun x => glaze D (fun v => c (tile D v) • f x (rowCast ℝ v)) v) s := by
  unfold glaze avg
  exact (continuousOn_finsetSum _ fun i _ =>
    (h.cont _).const_smul _).const_smul _

/-- Two extra orders after glazing. -/
lemma normal_glaze (h : Compass s r f) (hs : IsCompact s) (hr : 0 < r)
    (hc : ∑ P, c P = 0) :
    NormalSeries s (fun x => glaze D (fun v => c (tile D v) • f x (rowCast ℝ v))) := by
  obtain ⟨C,hC,hb⟩ := h.bound hs
  obtain ⟨B,hB,hc'⟩ := finite_bound (fun P => ‖c P‖)
  obtain ⟨W,hW,hw⟩ := finite_bound
    (fun i : Tile D × Tile D => ‖reprTile i.1 + reprTile i.2‖)
  refine .cof hs (h.glaze_cont c)
    ((EisensteinSeries.summable_one_div_norm_rpow (k := r+2) (by linarith)).mul_right
      (B * C * W^2)) ?_
  filter_upwards [large_row 1, large_row (2*W)] with v hv hv' x hx
  obtain ⟨a,ha,hscale⟩ := h.scale x hx _ hv
  have v0 : 0 < ‖v‖ := lt_of_lt_of_le zero_lt_one hv
  let u : Row ℤ →+ Row ℝ :=
    ‖v‖⁻¹ • (rowCast ℝ)
  have hu (w) : ‖u w‖ = ‖v‖⁻¹ * ‖w‖ := by simp [u, norm_smul]
  let y := u v
  have hy : ‖y‖ = 1 := by rw [hu, inv_mul_cancel₀ v0.ne']
  have key (w) : f x (rowCast ℝ (v+w)) = a • f x (y + u w) := by
    unfold y
    rw [← hscale, ← map_add]
    simp [u, smul_inv_smul₀ v0.ne']
  let L := fderiv ℝ (Function.uncurry f) (x,y)
  rw [glaze_cancel hc (fun v => f x (rowCast ℝ v)) v
    (fun i => a • (f x y + L (0, u (reprTile i))))
    (fun i => a • L (0, u (reprTile i)))]
  refine norm_avg_le (fun i => ?_)
  let w := reprTile i.1 + reprTile i.2
  dsimp only
  rw [key w, ← smul_add, add_assoc, ← L.map_add,
    show ((0 : X), u (reprTile i.1)) + (0, u (reprTile i.2)) = (0, u w) by simp [w],
    ← smul_sub, ← sub_sub, norm_smul, norm_smul]
  have hw' : ‖u w‖ ≤ ‖v‖⁻¹ * W := by
    rw [hu]
    gcongr
    exact hw i
  have hw'' : ‖u w‖ ≤ 1/2 := hw'.trans ((inv_mul_le_iff₀ v0).mpr (by linarith))
  calc
    _ ≤ B * (‖v‖ ^ (-r) * (C * ‖u w‖^2)) := by
      gcongr
      · exact hc' _
      · exact hb x hx y hy _ hw''
    _ ≤ B * (‖v‖ ^ (-r) * (C * (‖v‖⁻¹ * W)^2)) := by gcongr
    _ = _ := by
      rw [neg_add, Real.rpow_add v0, Real.rpow_neg v0.le 2, Real.rpow_two, ← inv_pow]
      ring

end Compass
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Polar
