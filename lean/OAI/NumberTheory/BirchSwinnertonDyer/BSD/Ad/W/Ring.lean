module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.CCore

/-!
# Frozen fluxes and continuity

Elementary helpers for inequalities and linearity of circle averages.
Simple bound on the frozen fluxes on a fixed collar leads to
Lipschitz control for j from quantitative regularity; uniform through
changes of bounded data.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
open Set _root_.Filter Filter Metric RS CAT
open scoped Topology Real NNReal

namespace W
variable {c : ℂ} {R : ℝ}

/-- `Mean c R f a` says that f is continuous on the circle and has mean a. -/
structure Mean (c : ℂ) (R : ℝ) (f : ℂ → ℝ) (a : ℝ) : Prop where
  continuousOn : ContinuousOn f (sphere c |R|)
  eqn : Real.circleAverage f c R = a

namespace Mean
variable {f g : ℂ → ℝ} {a b : ℝ}

lemma mk' (h : ContinuousOn f (sphere c |R|)) :
    Mean c R f (Real.circleAverage f c R) := ⟨h,rfl⟩

lemma mk_pos (hr : 0 ≤ R) (h : ContinuousOn f (sphere c R)) :
    Mean c R f (Real.circleAverage f c R) :=
  mk' (by rwa [abs_of_nonneg hr])

lemma unique (h : Mean c R f a) (k : Mean c R f b) : a = b :=
  h.eqn.symm.trans k.eqn

lemma const (a : ℝ) : Mean c R (fun _ => a) a :=
  ⟨continuousOn_const, Real.circleAverage_const ..⟩

lemma integrable (h : Mean c R f a) : CircleIntegrable f c R :=
  h.continuousOn.circleIntegrable'

lemma mono (h : Mean c R f a) (k : Mean c R g b)
    (he : ∀ z ∈ sphere c |R|, f z ≤ g z) :
    a ≤ b := by
  rw [← h.eqn, ← k.eqn]
  exact Real.circleAverage_mono h.integrable k.integrable he

lemma mono' (h : Mean c R f a) (k : Mean c R g b) (hr : 0 ≤ R)
    (he : ∀ z ∈ sphere c R, f z ≤ g z) :
    a ≤ b :=
  h.mono k (by rwa [abs_of_nonneg hr])

lemma eq (h : Mean c R f a) (k : Mean c R g b)
    (he : EqOn f g (sphere c |R|)) :
    a = b := by
  rw [← h.eqn, ← k.eqn]
  exact Real.circleAverage_congr_sphere he

lemma add (h : Mean c R f a) (k : Mean c R g b) :
    Mean c R (fun z => f z + g z) (a+b) :=
  ⟨h.continuousOn.add k.continuousOn, by
    rw [Real.circleAverage_fun_add h.integrable k.integrable, h.eqn, k.eqn]⟩

lemma sub (h : Mean c R f a) (k : Mean c R g b) :
    Mean c R (fun z => f z - g z) (a-b) :=
  ⟨h.continuousOn.sub k.continuousOn, by
    rw [Real.circleAverage_fun_sub h.integrable k.integrable, h.eqn, k.eqn]⟩

lemma scale (h : Mean c R f a) (d : ℝ) :
    Mean c R (fun z => d * f z) (d*a) :=
  ⟨continuousOn_const.mul h.continuousOn, by
    rw [← h.eqn]
    exact Real.circleAverage_fun_smul (a:=d)⟩

lemma dist_le (h : Mean c R f a) (k : Mean c R g b) {d : ℝ}
    (he : ∀ z ∈ sphere c |R|, dist (f z) (g z) ≤ d) :
    dist a b ≤ d := by
  simp only [Real.dist_eq, abs_sub_le_iff] at he ⊢
  exact ⟨(h.sub k).mono (const d) (fun z hz => (he z hz).1),
    (k.sub h).mono (const d) (fun z hz => (he z hz).2)⟩

lemma tendsto {A : Type*} {l : Filter A} {g : A → ℂ → ℝ} {b : A → ℝ}
    (h : Mean c R f a) (k : ∀ᶠ i in l, Mean c R (g i) (b i))
    (he : TendstoUniformlyOn g f l (sphere c |R|)) :
    Tendsto b l (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [k, Metric.tendstoUniformlyOn_iff.mp he (ε/2) (by positivity)] with i hi hi'
  rw [dist_comm]
  exact lt_of_le_of_lt (h.dist_le hi (fun z hz => (hi' z hz).le)) (by linarith)

end Mean

/-! ## Elementary regularity -/

variable {X : Type*} [MetricSpace X] [CAT0 X] [CompleteSpace X] [WSpace X]
variable {S : Type} [MetricSpace S] [Surface S] [GoodMetric S] [CompactSpace S] [ConnectedSpace S]
  {ι : Type} [Finite ι] [Nonempty ι]

namespace Impl

lemma solve_lip (H : Config S ι) (x : ι → X) :
    ∃ L, LipschitzWith L (solve H x) := by
  obtain ⟨C, δ, h⟩ := regular X H
  let o := x (Classical.arbitrary ι)
  obtain ⟨D,hD⟩ := (finite_range (fun i => dist (x i) o)).bddAbove
  exact ⟨(C * D).toNNReal, LipschitzWith.of_dist_le_mul fun _ _ =>
    (h.lip x o D (fun i => hD (mem_range_self i)) ..).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ 0) dist_nonneg)⟩

end Impl

/-- Frozen flux integrand before averaging, including the coefficient. -/
def spray (H : Config S ι) (x y : ι → X) (t : ℝ) (i : ι) (z : ℂ) : ℝ :=
  let a := solve H x ((H.hole i).map z)
  π / t * (dist (y i) a ^ 2 - dist (x i) a ^ 2)

/-- Shorter notation. -/
def sprayMean (H : Config S ι) (x y : ι → X) (t : ℝ) : ι → ℝ :=
  frozen H x y (solve H x) t

lemma mean_spray {H : Config S ι} {t} (h : H.Room (Real.exp t))
    (x y : ι → X) (i) :
    Mean 0 (Real.exp t) (spray H x y t i) (sprayMean H x y t i) := by
  apply Mean.scale
  apply Mean.mk_pos (Real.exp_pos _).le
  have hc := (Impl.solve_lip H x).choose_spec.continuous.comp_continuousOn
    ((H.hole i).map.continuousOn.mono (sphere_subset_closedBall.trans (h.domain i)))
  have hh (a : X) := (continuous_const (y:=a)).dist continuous_id
  exact (((hh _).comp_continuousOn hc).pow 2).sub (((hh _).comp_continuousOn hc).pow 2)

variable {H : Config S ι} {C δ : ℝ}

def feeConstant (_H : Config S ι) (C δ : ℝ) : ℝ :=
  let t := δ/2
  Nat.card ι * (π/t * (2*C*diam (univ : Set S)+2)) + C * (t + 2/t)

lemma feeConstant_pos (h : Regular X H C δ) :
    0 < feeConstant H C δ := by
  have := h.c_pos
  have := h.pos
  unfold feeConstant
  dsimp
  positivity

lemma fee_le (h : Regular X H C δ)
    {x y : ι → X} {o : X} {D d}
    (hx : ∀ i, dist (x i) o ≤ D) (hy : ∀ i, dist (y i) o ≤ D)
    (hd : ∀ i, dist (x i) (y i) ≤ d) :
    j H y - j H x ≤ feeConstant H C δ * D * d := by
  have hC := h.c_pos
  have hδ := h.pos
  have hD := dist_nonneg.trans (hx (Classical.arbitrary ι))
  have hd0 := dist_nonneg.trans (hd (Classical.arbitrary ι))
  let b := min d (2*D)
  have hb0 : 0 ≤ b := le_min hd0 (by positivity)
  have hb : ∀ i, dist (x i) (y i) ≤ b := fun i =>
    le_min (hd i) ((dist_triangle_right _ _ o).trans (by linarith [hx i,hy i]))
  let t := δ/2
  have ht : t ∈ Ioo 0 δ := ⟨by unfold t; positivity, by unfold t; linarith⟩
  have room := h.room.mono (Real.exp_le_exp.mpr ht.2.le)
  have ht0 := ht.1
  let r := diam (univ : Set S)
  have hmean (i) : sprayMean H x y t i ≤ π/t * ((2*C*r+2)*D*d) := by
    refine (mean_spray room x y i).mono (Mean.const _) fun z _ => ?_
    let a := solve H x ((H.hole i).map z)
    have ha : dist (x i) a ≤ C * D * r := by
      rw [← solve_disk H x i (H.hole i).center_disk]
      exact (h.lip x o D hx ..).trans <|
        mul_le_mul_of_nonneg_left
          (dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _))
          (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    change dist (y i) a ^ 2 - dist (x i) a ^ 2 ≤ _
    rw [sq_sub_sq]
    have hm := dist_triangle (y i) (x i) a
    rw [dist_comm (y i) (x i)] at hm
    exact mul_le_mul_of_nonneg_left (by linarith [hd i]) (by positivity) |>.trans <|
      mul_le_mul_of_nonneg_right (by linarith [(hb i).trans (min_le_right ..)]) hd0
  classical
  let := Fintype.ofFinite ι
  refine (h.cost x y o D b hx hy hb t ht).trans ?_
  rw [finsum_eq_sum_of_fintype]
  apply (add_le_add (Finset.sum_le_sum fun i _ => hmean i)
    (mul_le_mul_of_nonneg_left
      (add_le_add
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (min_le_left ..) hD) ht0.le)
        (div_le_div_of_nonneg_right
          (show b^2 ≤ (2*D)*d by
            rw [sq]
            exact mul_le_mul (min_le_right ..) (min_le_left ..) hb0 (by positivity))
          ht0.le))
      hC.le)).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [feeConstant, Nat.card_eq_fintype_card]
  dsimp [r,t]
  exact le_of_eq (by ring)

lemma dist_j_le (h : Regular X H C δ)
    {x y : ι → X} {o : X} {D d}
    (hx : ∀ i, dist (x i) o ≤ D) (hy : ∀ i, dist (y i) o ≤ D)
    (hd : ∀ i, dist (x i) (y i) ≤ d) :
    dist (j H x) (j H y) ≤ feeConstant H C δ * D * d := by
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨fee_le h hy hx (fun i => by rw [dist_comm]; exact hd i),
    fee_le h hx hy hd⟩

lemma abs_j_le (h : Regular X H C δ) {x : ι → X} {o : X} {D}
    (hx : ∀ i, dist (x i) o ≤ D) :
    |j H x| ≤ feeConstant H C δ * D^2 := by
  have hd := dist_nonneg.trans (hx (Classical.arbitrary ι))
  simpa [Real.dist_eq, sq, mul_assoc] using
    dist_j_le h hx (y := fun _ => o) (fun _ => by simpa using hd) hx

lemma Impl.j_continuous (H : Config S ι) : Continuous (j H : (ι → X) → ℝ) := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨C,δ,h⟩ := regular X H
  refine continuous_iff_continuousAt.mpr fun x => ?_
  let o := x (Classical.arbitrary ι)
  let D := dist x (fun _ => o)
  have hD : 0 ≤ D := dist_nonneg
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hz : Tendsto (fun y => feeConstant H C δ * (1+D) * dist y x) (𝓝 x) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 x)).dist (tendsto_const_nhds (x:=x))).const_mul (feeConstant H C δ * (1+D))
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hz
  filter_upwards [ball_mem_nhds x one_pos] with y hy
  exact dist_j_le h (o:=o)
    ((dist_pi_le_iff (by positivity)).mp
      ((dist_triangle ..).trans (add_le_add (mem_ball.mp hy).le le_rfl)))
    ((dist_pi_le_iff (by positivity)).mp (le_add_of_nonneg_left zero_le_one))
    ((dist_pi_le_iff dist_nonneg).mp le_rfl)

end W
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
