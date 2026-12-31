module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Elliptic.Invertible
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Elliptic.Marker
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorConformal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsFields
import Mathlib.Algebra.Order.Star.Real
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierRoll
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorIdentities
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Yamabe construction

Part of the closed background construction ([V] P6.1). We prove
`Riem.exists_marked`: a smooth metric with scalar curvature
−6 and a marker patch against Killing fields.

* Build seed with a Sol patch and a marker patch. Sol gives a
  subsolution, the marker rules out symmetries.
* Solve the negative scalar curvature prescription equation by monotone
  iteration. Sobolev bounds to all orders follow by a compactness
  argument using the supremum bound and a tame estimate.
* Strong minimum principle to get positivity everywhere (local
  barriers by exponentiating a negative square).
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Elliptic

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Set Real Filter
open scoped ContDiff Topology

open scoped Est PD

section

/-! ### Strong minimum principle -/

variable {d : ℕ} {g : X d → Mat d} {x : X d} {f u : X d → ℝ}

variable {m : ℝ} {K : Set (X d)}

/-- Comparison (the implication hypothesis incorporates the boundary comparison). -/
theorem compare_min
    (hK : IsCompact K) (hg : ∀ y ∈ K, (g y).PosDef)
    (hm : 0 < m) (hf : COn 2 f K) (hu : COn 2 u K)
    (h : ∀ y ∈ K, u y < f y →
      K ∈ 𝓝 y ∧ m * f y - box g f y ≤ m * u y - box g u y) :
    ∀ x ∈ K, f x ≤ u x := by
  intro x hx
  have hreg : COn 2 (fun y => u y - f y) K := fun y hy => (hu y hy).sub (hf y hy)
  obtain ⟨y, hy, hy'⟩ := hK.exists_isMinOn (f := fun y => u y - f y) ⟨x, hx⟩
    hreg.continuousOn
  apply sub_nonneg.mp
  refine le_trans ?_ (hy' hx)
  by_contra! hn
  have hlt := sub_neg.mp hn
  obtain ⟨hny, hineq⟩ := h y hy hlt
  have q := box_min (hg y hy) (hreg y hy) (hy'.isLocalMin hny)
  rw [box_sub g (hu y hy) (hf y hy)] at q
  linarith only [q, hineq, mul_lt_mul_of_pos_left hlt hm]

variable (g)

def grad (f : X d → ℝ) (x : X d) : X d := fun i => pd i f x

theorem box_exp (k : ℝ) (hf : CAt 2 f x) :
    box g (fun y => exp (k * f y)) x =
      exp (k * f x) * (k * (box g f x + k * (g x).inv.bil (grad f x) (grad f x))) := by
  simp only [box, Mat.trace, Mat.bil, Finset.mul_sum, ← Finset.sum_add_distrib, grad]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [hess]
  pdiff
  rw [show (∑ l, christ g x l i j * (exp (k * f x) * (k * pd l f x))) =
        (exp (k * f x) * k) * ∑ l, christ g x l i j * pd l f x by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)]
  ring

variable {g}

/-- Propagate positivity with a barrier δ·(exp(k f) − exp(k b)).
Where u is small (≤δ), assume ‖∇f‖² is positive; this drives
the subsolution inequality. Use a nonpositive f so where u ≥ δ
we automatically have the comparison. -/
theorem exp_compare
    (hK : IsCompact K) (hg : ∀ y ∈ K, (g y).PosDef)
    (hmet : ∀ y ∈ K, MetricAt 1 g y)
    (hm : 0 < m) (hu : COn 2 u K)
    (hu₀ : ∀ y ∈ K, 0 ≤ u y)
    (hu₁ : ∀ y ∈ K, box g u y ≤ m * u y)
    (hr : COn 2 f K)
    (hf : ∀ y, f y ≤ 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ y ∈ K, u y ≤ δ → grad f y ≠ 0)
    {b : ℝ} (hint : ∀ y ∈ K, b < f y → K ∈ 𝓝 y) :
    ∀ x ∈ K, b < f x → 0 < u x := by
  let G y := (g y).inv.bil (grad f y) (grad f y)
  let S := {y ∈ K | u y ≤ δ}
  have hsub : S ⊆ K := fun _ hy => hy.1
  have hpos (y) (hy : y ∈ S) : 0 < G y :=
    (hg _ hy.1).inv.pos _ (hd _ hy.1 hy.2)
  have hn : ContinuousOn G K := by
    apply COn.continuousOn (k := 0)
    intro y hy
    have hi := (hmet _ hy).inv.reg
    have h := hr _ hy
    unfold G Mat.bil grad
    est
  have hbox : COn 0 (box g f) K := fun y hy =>
    box_reg (hmet _ hy).reg (hmet _ hy).det (hr _ hy)
  have hs : IsCompact S := hK.of_isClosed_subset
    (hu.continuousOn.preimage_isClosed_of_isClosed hK.isClosed (isClosed_Iic (a := δ))) hsub
  obtain ⟨c, hc⟩ := hs.bddAbove_image
    (((continuousOn_const (c := m)).sub (hbox.continuousOn.mono hsub)).div
      (hn.mono hsub) (fun y hy => (hpos y hy).ne'))
  let k := max c 1
  have hk1 : 1 ≤ k := le_max_right _ _
  have hk : 0 < k := one_pos.trans_le hk1
  let v y := exp (k * f y) - exp (k * b)
  have re : COn 2 (fun y => exp (k * f y)) K := fun y hy =>
    (contDiffAt_const.mul (hr y hy)).exp
  have rv : COn 2 v K := fun y hy => (re y hy).sub contDiffAt_const
  have sign (y) : 0 < δ * v y ↔ b < f y := by
    unfold v
    rw [mul_pos_iff_of_pos_left hδ, sub_pos, exp_lt_exp, mul_lt_mul_iff_right₀ hk]
  intro x hx hx'
  apply ((sign x).mpr hx').trans_le
  apply compare_min hK hg hm (f := δ • v)
    (fun y hy => contDiffAt_const.mul (rv y hy)) hu _ x hx
  intro y hy hneg
  refine ⟨hint y hy ((sign y).mp ((hu₀ y hy).trans_lt hneg)),
    le_trans ?_ (sub_nonneg.mpr (hu₁ y hy))⟩
  rw [sub_nonpos, box_const_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    mul_left_comm m]
  apply mul_le_mul_of_nonneg_left _ hδ.le
  have hv : v y ≤ exp (k * f y) := sub_le_self _ (exp_pos _).le
  have hys : y ∈ S := ⟨hy, hneg.le.trans (mul_le_of_le_one_right hδ.le
    (hv.trans (exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hk.le (hf y)))))⟩
  have hmain : m - box g f y ≤ k * G y := (div_le_iff₀ (hpos y hys)).mp
    (le_trans (hc (mem_image_of_mem _ hys)) (le_max_left ..))
  unfold v
  rw [box_sub g (re y hy) contDiffAt_const, box_const, Pi.zero_apply, sub_zero,
    box_exp g k (hr y hy), mul_comm m]
  exact mul_le_mul hv ((le_mul_of_one_le_left hm.le hk1).trans
    (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mp hmain) hk.le)) hm.le (exp_pos _).le

theorem grad_ne {z : X d}
    (h : grad (fun y => -((y-z) ⬝ᵥ (y-z))) x = 0) : x = z := by
  ext i
  have q := congrFun h i
  simp only [grad, Pi.zero_apply] at q
  pdiff at q
  rw [sub_zero, show axis (X d) i = Pi.single i 1 from rfl, single_dotProduct,
    dotProduct_single, Pi.sub_apply] at q
  linarith only [q]

open Metric

theorem zero_near {V : Set (X d)}
    (hx : V ∈ 𝓝 x)
    (hg : ∀ y ∈ V, (g y).PosDef)
    (hmet : ∀ y ∈ V, MetricAt 1 g y)
    (hm : 0 < m) (hu : COn 2 u V)
    (hu₀ : ∀ y ∈ V, 0 ≤ u y)
    (hu₁ : ∀ y ∈ V, box g u y ≤ m * u y)
    (h0 : u x = 0) : ∀ᶠ y in 𝓝 x, u y = 0 := by
  obtain ⟨s, hs, hs'⟩ := nhds_basis_closedBall.mem_iff.mp hx
  let r := s/2
  have hr : 0 < r := half_pos hs
  have ev : ∀ᶠ z in 𝓝 x, len (x-z) < r := by
    have h : ContinuousAt (fun z => len (x-z)) x := by fun_prop
    exact h.eventually (gt_mem_nhds (by simpa only [sub_self, len_zero]))
  filter_upwards [ev, hx] with z hz hzv
  apply le_antisymm _ (hu₀ _ hzv)
  by_contra! hzpos
  have hzx : dist x z < r := by rw [dist_eq_norm]; exact lt_of_le_of_lt (norm_le_len _) hz
  let f y := -((y-z) ⬝ᵥ (y-z))
  have cut (y) : - (r^2) < f y ↔ len (y-z) < r := by
    rw [← sq_lt_sq₀ (len_nonneg _) hr.le, len_sq_dot]
    exact neg_lt_neg_iff
  apply not_lt.mpr h0.le
  refine exp_compare (f := f) (isCompact_closedBall x s)
    (fun _ hy => hg _ (hs' hy)) (fun _ hy => hmet _ (hs' hy)) hm
    (fun _ hy => hu _ (hs' hy)) (fun _ hy => hu₀ _ (hs' hy)) (fun _ hy => hu₁ _ (hs' hy))
    (fun _ _ => by unfold f; est) (fun _ => neg_nonpos.mpr (by rw [← len_sq_dot]; positivity))
    (half_pos hzpos) ?_ ?_ x (mem_closedBall_self hs.le) ((cut x).mpr hz)
  · intro y _ hy h
    rw [grad_ne h] at hy
    exact not_le.mpr (half_lt_self hzpos) hy
  · intro y _ hy
    apply closedBall_mem_nhds_of_mem
    have d : dist y z < r := by
      rw [dist_eq_norm]
      exact (norm_le_len _).trans_lt ((cut y).mp hy)
    rw [mem_ball, ← add_halves s]
    exact (dist_triangle_right _ _ z).trans_lt (add_lt_add d hzx)

end

/-- Strong minimum principle. -/
theorem Riem.positive {M : Atlas 3} (G : Riem M) {m : ℝ} (hm : 0 < m)
    {u} (hu : Riem.C2 u) (hn : ∀ p, 0 ≤ u p) (hf : ∀ p, 0 ≤ G.op m u p)
    {q} (hq : 0 < u q) (p) : 0 < u p := by
  have h := G.closed
  have ho : IsOpen {a | u a = 0} := by
    refine isOpen_iff_mem_nhds.mpr fun a ha => ?_
    let c := M.chart a
    have hd : c ∈ M.charts := h.chart a
    have e := h.left hd (h.dom a)
    have hl := zero_near (u := u ∘ c.pt) (h.box hd (h.maps hd (h.dom a)))
      (fun _ hx => G.pdm hd hx) (fun _ hx => (G.met hd hx).lower le_top)
      hm (hu _ hd) (fun _ _ => hn _) (fun x hx => sub_nonneg.mp
        ((hf _).trans (G.op_pt hd hx hu m).le))
      ((congrArg u e).trans ha)
    filter_upwards [(h.nhds_coord hd (h.dom a)).eventually hl,
      (h.dom_open hd).mem_nhds (h.dom a)] with y hy hd'
    exact (congrArg u (h.left hd hd').symm).trans hy
  have : PreconnectedSpace M := ⟨h.pts ▸ h.connected.isPreconnected⟩
  have hc := isClosed_eq (continuous_scalar h.toClosed hu) (continuous_const (y := 0))
  refine (hn p).lt_of_ne fun e => hq.ne' ?_
  exact (IsClopen.eq_univ ⟨hc, ho⟩ ⟨p, e.symm⟩).ge (mem_univ q)

/-! ### Sol box as negative-Yamabe seed

Scalar curvature is −32 and the Laplacian has diagonal principal
part with zero drift. Thus a cosine product gives an explicit
Dirichlet subsolution.
-/

namespace Sol

local notation "I" => Fin 3

def c (i : I) : ℝ := if i = 0 then 0 else if i = 1 then 4 else -4

def g (i : I) (x : X 3) : ℝ := exp ((2 * c i) * x 0 + (c i)^2)

def δ (i j : I) : ℝ := if i = j then 1 else 0

/-- Rescaled Sol metric. -/
def sol (x : X 3) : Mat 3 := fun i j => δ i j * g j x

theorem g_pos (i : I) (x : X 3) : 0 < g i x := exp_pos _

theorem g0 (x : X 3) : g 0 x = 1 := by simp [g, c]

theorem pos (x : X 3) : (sol x).PosDef := by
  rw [Mat.posDef_iff, show Mat.toMatrix (sol x) = Matrix.diagonal (fun i => g i x) by
    ext i j
    by_cases h : i = j <;> simp [sol, δ, h]]
  exact Matrix.PosDef.diagonal fun i => g_pos i x

theorem reg (x) : CAt ⊤ sol x := by unfold sol g; est

variable (x : X 3) (i j k l : I)

def a (i j k : I) := δ 0 i * δ j k * c k

theorem inv :
    (sol x).inv i j = if i = j then (g i x)⁻¹ else 0 := by
  have : (sol x).inv = fun i j => if i = j then (g i x)⁻¹ else 0 := by
    apply Mat.inv_eq_left_inv
    ext i j
    simp only [Mat.mm_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    by_cases h : i = j <;> simp [Mat.one_apply, sol, δ, h, (g_pos _ _).ne']
  rw [this]

theorem pd_sol :
    pd k sol x i j = g j x * (2 * a k i j) := by
  unfold sol g
  pdiff
  simp only [Pi.mul_apply, axis_apply, add_zero, a, δ]
  ring

theorem christ_sol :
    christ sol x k i j = (a i j k + a j i k) - a k i j * g j x := by
  simp only [christ, inv, ite_mul, zero_mul, ite_div, zero_div, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, pd_sol]
  rw [mul_sub, ← mul_add, inv_mul_cancel_left₀ (g_pos _ _).ne']
  by_cases h : 0 = k
  · rw [← h, g0]; ring
  · rw [show a k i j = 0 by simp [a, δ, h]]
    ring

theorem pd_christ_sol :
    pd l (christ sol) x k i j = -(a k i j * (g j x * (2 * c j * δ 0 l))) := by
  rw [show christ sol = fun y k i j => (a i j k + a j i k) - a k i j * g j y from
    funext fun _ => funext fun _ => funext fun _ => funext fun _ => christ_sol ..]
  unfold g
  pdiff
  simp [axis_apply, δ]

theorem cases3 : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> decide

theorem ric_sol :
    ric sol x i i = if i = 0 then -32 else 0 := by
  simp only [ric, curvature, Fin.sum_univ_three]
  rcases cases3 i with rfl | rfl | rfl
  all_goals
    simp +decide only [pd_christ_sol, christ_sol, a, c, δ, one_mul, ↓reduceIte, g0,
      zero_mul, mul_zero, neg_zero, zero_add, add_zero, sub_zero]
    ring

theorem trace_sol (u : Mat 3) :
    (sol x).trace u = ∑ i, (g i x)⁻¹ * u i i := by
  simp only [Mat.trace, inv, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem scal_sol : scal sol x = -32 := by
  simp only [scal, trace_sol, ric_sol, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, g0, inv_one, one_mul]

theorem box_sol (u : X 3 → ℝ) :
    box sol u x = ∑ i, (g i x)⁻¹ * pd i (pd i u) x := by
  simp only [box, trace_sol, hess, mul_sub, Finset.sum_sub_distrib, sub_eq_self,
    Fin.sum_univ_three]
  simp +decide only [christ_sol, a, c, δ, one_mul, ↓reduceIte, add_zero, zero_mul, sub_zero,
    zero_sub, zero_add, mul_zero]
  have h (t : I) (a b : ℝ) : (g t x)⁻¹ * (-(a * g t x) * b) = -(a*b) := by
    rw [mul_comm a, neg_mul, mul_neg, mul_assoc (g t x), inv_mul_cancel_left₀ (g_pos t x).ne']
  rw [h, h]
  ring

/-- Box barrier. -/
def wave (x : X 3) : ℝ := ∏ i, cos (x i)

theorem wave_zero : wave 0 = 1 := by simp [wave]

theorem wave_reg : ContDiff ℝ ∞ wave :=
  contDiff_prod fun i _ => (contDiff_apply ℝ ℝ i).cos

theorem wave_pd2 : pd i (pd i wave) x = -wave x := by
  unfold wave
  simp only [Fin.prod_univ_three]
  pdiff
  rcases cases3 i with rfl | rfl | rfl
  all_goals simp [axis_apply]

variable {x}

theorem coord_bd (hx : ‖x‖ ≤ π / 2) : |x i| ≤ π / 2 :=
  le_trans (norm_le_pi_norm x i) hx

theorem wave_bd (hx : ‖x‖ ≤ π / 2) : wave x ∈ Icc (0 : ℝ) 1 := by
  have h (i) (_ : i ∈ Finset.univ) : 0 ≤ cos (x i) :=
    cos_nonneg_of_mem_Icc (abs_le.mp (coord_bd i hx))
  exact ⟨Finset.prod_nonneg h, Finset.prod_le_one₀ h fun _ _ => cos_le_one _⟩

theorem wave_eq (hx : ‖x‖ = π / 2) : wave x = 0 := by
  obtain ⟨i, hi⟩ := not_forall.mp ((pi_norm_lt_iff pi_div_two_pos).not.mp (not_lt.mpr hx.ge))
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have h : |x i| = π / 2 := le_antisymm (coord_bd i hx.le) (not_lt.mp hi)
  rw [← cos_abs, h, cos_pi_div_two]

theorem g_bd (hx : ‖x‖ ≤ π / 2) : (g i x)⁻¹ ≤ 1 := by
  refine inv_le_one_of_one_le₀ (one_le_exp ?_)
  have h := abs_le.mp (coord_bd 0 hx)
  unfold c
  split
  · simp
  · split <;> linarith only [h, pi_le_four]

/-- Yamabe subsolution. -/
theorem wave_sub (hx : ‖x‖ ≤ π / 2) :
    -8 * box sol wave x + scal sol x * wave x + 6 * wave x ^ 5 ≤ 0 := by
  obtain ⟨hx₀, hx₁⟩ := wave_bd hx
  have h : -(3 * wave x) ≤ box sol wave x := by
    simp only [box_sol, wave_pd2, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff]
    calc
      _ ≤ ∑ _i : I, 1 * wave x :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (g_bd i hx) hx₀
      _ = _ := by simp
  rw [scal_sol]
  have h5 : wave x ^ 5 ≤ wave x := pow_le_of_le_one hx₀ hx₁ (by decide)
  linarith only [h, h5, hx₀]

end Sol

namespace Riem

open Atlas _root_.Metric

local notation "D" => X 3

variable {M : Atlas 3} {c : Chart 3 M}

/-! ### Installing the patches -/

/-- Blend chart-wise metrics. If c is the unique allowed chart through
a point then we have the prescribed metric throughout a neighbourhood. -/
theorem install (h : M.ClosedConn)
    (v : Chart 3 M → D → Mat 3)
    (hv : ∀ c x, CAt ⊤ (v c) x ∧ (v c x).PosDef)
    (P : Chart 3 M → Prop)
    (ha : ∀ p, ∃ c ∈ M.charts, P c ∧ p ∈ c.dom) :
    ∃ G : Riem M, ∀ c ∈ M.charts, ∀ x ∈ c.box,
      (∀ d, P d → c.pt x ∈ d.dom → d = c) → c.metric G.g =ᶠ[𝓝 x] v c := by
  obtain ⟨ι, hι, a, hp, h1⟩ := Chip.partition h.toClosed ha
  let B := M.cov2Bundle
  let g := ∑ i, (a i).extd B (v (a i).c)
  have hg : B.IsC ⊤ g := Bundle.isC_sum fun i _ =>
    (a i).extd_smooth h.cov2 (fun x _ => (hv _ x).1)
  have pos (p) : (g p).PosDef := by
    simp only [g, Finset.sum_apply, Chip.extd, Pi.smul_apply']
    rw [← finsum_eq_sum_of_fintype]
    refine Mat.convex_posDef.finsum_mem (fun i => (a i).nonneg p)
      ((finsum_eq_sum_of_fintype _).trans (h1 p)) ?_
    intro i hi
    have hd := (a i).footprint (subset_tsupport _ hi)
    rw [B.paste_of_mem hd]
    exact h.covForm.ipos (a i).chart hd (hv _ _).2
  refine ⟨⟨h, g, hg, pos⟩, fun c hc x hx huniq => ?_⟩
  let f d := B.paste d (v d)
  have e : g =ᶠ[𝓝 (c.pt x)] f c := by
    have he (i) : ∀ᶠ p in 𝓝 (c.pt x),
        (a i).ψ p • f (a i).c p = (a i).ψ p • f c p := by
      by_cases hz : c.pt x ∈ tsupport (a i).ψ
      · rw [huniq _ (hp i) ((a i).footprint hz)]
        exact Eventually.of_forall fun _ => rfl
      · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with p hy
        simp only [hy, Pi.zero_apply, zero_smul]
    filter_upwards [eventually_all.mpr he] with p hp'
    rw [show g p = ∑ i, (a i).ψ p • f (a i).c p from Finset.sum_apply ..]
    simp only [hp', ← Finset.sum_smul, h1, one_smul]
  filter_upwards [(h.nhds_pt hc hx).eventually e, h.box hc hx] with y hy hyb
  change B.jac c (c.pt y) (g (c.pt y)) = _
  rw [hy]
  exact h.cov2.coord_paste hc _ hyb

abbrev boxK := closedBall (0 : D) (π/2)

theorem seed (h : M.ClosedConn) :
    ∃ G : Riem M,
      (∃ c ∈ M.charts, boxK ⊆ c.box ∧ ∀ x ∈ boxK, c.metric G.g =ᶠ[𝓝 x] Sol.sol) ∧
      ∃ c ∈ M.charts, 0 ∈ c.box ∧ c.metric G.g =ᶠ[𝓝 0] mark := by
  classical
  -- Choose disjoint charts s and d.
  obtain ⟨p, -⟩ := h.connected.nonempty
  have hc := h.chart p
  obtain ⟨x, hx, hne⟩ := (eventually_nhdsWithin_of_eventually_nhds
    (h.box hc (h.maps hc (h.dom p))) |>.and (self_mem_nhdsWithin
      (s := {(M.chart p).coord p}ᶜ))).exists
  obtain ⟨U, V, hu, hv, pu, qv, huv⟩ := t2_separation
    (show p ≠ (M.chart p).pt x from fun e =>
      hne ((h.right hc hx).symm.trans (congrArg _ e.symm)))
  obtain ⟨s, hs, es, su, -⟩ := small h (hu.mem_nhds pu) (show 0 < (3:ℝ) by norm_num)
  obtain ⟨d, hd, ed, dv, -⟩ := small h (hv.mem_nhds qv) one_pos
  have hz : 0 ∈ d.box := ed.symm ▸ mem_ball_self one_pos
  have hk : boxK ⊆ s.box := es.symm ▸ closedBall_subset_ball (by linarith only [pi_le_four])
  let K := s.pt '' boxK
  have hK : IsClosed K := ((isCompact_closedBall _ _).image_of_continuousOn
    fun _ hx => (h.nhds_pt hs (hk hx)).continuousWithinAt).isClosed
  have hsK : K ⊆ s.dom := image_subset_iff.mpr fun _ hx => h.into hs (hk hx)
  have hd0 := h.into hd hz
  have hnot : d.pt 0 ∉ s.dom := fun h => disjoint_left.mp huv (su h) (dv hd0)
  -- Install Sol on K and marker at d.pt 0.
  let v (c : Chart 3 M) := if c = s then Sol.sol else mark
  let P (c : Chart 3 M) :=
    (∀ p ∈ K, p ∈ c.dom → c = s) ∧ (d.pt 0 ∈ c.dom → c = d)
  have hv (c) (x) : CAt ⊤ (v c) x ∧ (v c x).PosDef := by
    unfold v
    split
    · exact ⟨Sol.reg x, Sol.pos x⟩
    · exact ⟨mark_smooth.contDiffAt, mark_pos x⟩
  have ha (p) : ∃ c ∈ M.charts, P c ∧ p ∈ c.dom := by
    by_cases hp : p ∈ s.dom
    · exact ⟨s, hs, ⟨fun _ _ _ => rfl, fun h => (hnot h).elim⟩, hp⟩
    by_cases hn : p ∈ d.dom
    · exact ⟨d, hd, ⟨fun _ hk hd =>
        (disjoint_left.mp huv (su (hsK hk)) (dv hd)).elim, fun _ => rfl⟩, hn⟩
    obtain ⟨c, hc, -, hl, hm⟩ := small h (inter_mem
      (hK.isOpen_compl.mem_nhds fun hk => hp (hsK hk))
      (compl_singleton_mem_nhds (fun e => hn (e.symm ▸ hd0)))) one_pos
    exact ⟨c, hc, ⟨fun _ hk hd => ((hl hd).1 hk).elim, fun hd => ((hl hd).2 rfl).elim⟩, hm⟩
  obtain ⟨G, e⟩ := install h v hv P ha
  have hds : d ≠ s := fun e => hnot (e ▸ hd0)
  refine ⟨G, ⟨s, hs, hk, fun x hx => ?_⟩, d, hd, hz, ?_⟩
  · simpa [v] using e s hs x (hk hx) (fun _ hc => hc.1 _ ⟨x, hx, rfl⟩)
  · simpa [v, hds] using e d hd _ hz (fun _ hc => hc.2)

/-! ### Tame bound

On sup-norm bounded sets the fifth power has linear growth in
Sobolev norm. Use this first on the torus, then locally.
-/

open Torus
variable {n : ℕ} {r : ℋ ℝ}

theorem torPow {u : ℋ (D → ℝ)} {B : ℝ} (hn : 0 < n)
    (hu : TDom n u r) (hb : Ev (∀ y, ‖u y‖ ≤ B)) (k : ℕ) :
    TDom n (u ^ (k+1)) r := by
  induction k with
  | zero => simpa
  | succ k ih =>
    simp only [pow_succ _ (k+1)]
    let m := ContinuousLinearMap.mul ℝ ℝ
    obtain ⟨K, _, hk⟩ := bd_bilin_tame 3 n (by exact_mod_cast hn) (E := ℝ) (F := ℝ) (G := ℝ)
    refine (RDom.tOfBd ?_).trans
      (((hu.tNorm.const_mul (B ^ (k+1))).add (ih.tNorm.const_mul B)).const_mul (K * ‖m‖))
    evt [hb, hu.tHas, ih.tHas] with hb h₁ h₂
    refine hk m h₂.bd h₁.bd (fun y => ?_) hb
    rw [Pi.pow_apply, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb y) _

theorem tame {u : ℋ (D → ℝ)} {B : ℝ} {x} (hn : 0 < n)
    (hu : LDom n u x r) (hb : Ev (∀ y, ‖u y‖ ≤ B)) : LDom n (u ^ 5) x r := by
  obtain ⟨s, hs, hd⟩ := hu
  have hx : x ∈ interior (s ∩ ball x 1) :=
    mem_interior_iff_mem_nhds.mpr (inter_mem hs (ball_mem_nhds x one_pos))
  obtain ⟨χ, hχ, e⟩ := WTest.exists_cutoff isCompact_singleton (singleton_subset_iff.mpr hx)
  obtain ⟨C, hc⟩ := hχ.compact.exists_bound_of_continuousOn hχ.smooth.continuous.continuousOn
  have h : Ev (∀ y, ‖roll (χ • u) y‖ ≤ |C| * |B|) := by
    evt [hb]
    intro y
    by_cases hy : roll (χ • u) y = 0
    · rw [hy, norm_zero]; positivity
    obtain ⟨k, hk⟩ := support_roll _ hy
    have ht := (tsupport_smul_subset_left χ u) (subset_tsupport _ hk)
    rw [← per_roll _ y k, roll_eq (hχ.support_smul _) inter_subset_right (hχ.support_sub ht)]
    change ‖χ _ * u _‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul ((hc _ ht).trans (le_abs_self _)) ((hb _).trans (le_abs_self _))
      (norm_nonneg _) (abs_nonneg _)
  have hp := torPow hn ((hχ.weaken inter_subset_left).sendRoll hd) h 4
  apply l_eq (torRead hp x) (V := {y | χ y = 1}) (e x rfl)
  evt []
  intro y hy
  simp only [Pi.pow_apply, hχ.readRoll inter_subset_right hy]

/-! ### Ordered iteration

Writing the Yamabe equation as (m−Δ)u = rhs(u), choose m large to
make the RHS monotone on [0,B], where B is a large constant supersolution.
Starting from B we thus get decreasing iterates between 0 and B.
Throughout, on the Sol box these iterates dominate the explicit wave.
-/

abbrev Smooth (u : M → ℝ) := (line M).IsC ⊤ u

def rhs (m R z : ℝ) := (m - R/8) * z - (6/8) * z^5

structure Plan (G : Riem M) where
  m : ℝ
  B : ℝ
  pos : 0 < m
  one : 1 ≤ B
  mono (p) : MonotoneOn (rhs m (G.scalF p)) (Icc 0 B)
  top (p) : rhs m (G.scalF p) B ≤ m * B
  c : Chart 3 M
  chart : c ∈ M.charts
  sub : boxK ⊆ c.box
  sol (x) : x ∈ boxK → c.metric G.g =ᶠ[𝓝 x] Sol.sol

theorem plan (G : Riem M) (hc : c ∈ M.charts) (hs : boxK ⊆ c.box)
    (he : ∀ x ∈ boxK, c.metric G.g =ᶠ[𝓝 x] Sol.sol) : Nonempty (Plan G) := by
  have h := G.closed.toClosed
  obtain ⟨b, hb⟩ := h.compact.exists_bound_of_continuousOn
    (continuous_scalar h G.scalF_smooth).continuousOn
  let B := max 1 b
  have ha : 1 ≤ B := le_max_left _ _
  have hp : 0 < B := lt_of_lt_of_le zero_lt_one ha
  have hB : B ≤ B ^ 4 := by simpa using pow_le_pow_right₀ ha (show 1 ≤ 4 by decide)
  have hd (p) : |G.scalF p| ≤ B := (hb _ (h.mem p)).trans (le_max_right _ _)
  let m := 6 * B ^ 4
  refine ⟨⟨m, B, by unfold m; positivity, ha, fun p => ?_, fun p => ?_, c, hc, hs, he⟩⟩
  · unfold rhs
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (by fun_prop)
      (fun z _ => (((hasDerivAt_id' z).const_mul _).sub
        ((hasDerivAt_pow 5 z).const_mul _)).hasDerivWithinAt)
    intro z hz
    have hw := interior_subset hz
    norm_num [m]
    linarith only [hB, pow_le_pow_left₀ hw.1 hw.2 4, (abs_le.mp (hd p)).2, hp]
  · unfold rhs
    have hw : 0 ≤ G.scalF p + 6 * B ^ 4 := by
      linarith only [hB, (abs_le.mp (hd p)).1, hp]
    linarith only [mul_nonneg hw hp.le]

namespace Plan
variable {G : Riem M} (P : Plan G)

def src (u : M → ℝ) (p) := rhs P.m (G.scalF p) (u p)

def seq : ℕ → M → ℝ
  | 0 => fun _ => P.B
  | i+1 => G.solve P.m (P.src (seq i))

theorem src_sm {u} (hu : Smooth u) : Smooth (P.src u) := by
  intro d hd x hx
  have a := G.scalF_smooth _ hd x hx
  have w := hu _ hd x hx
  exact ((contDiffAt_const.sub (a.div_const _)).mul w).sub
    (contDiffAt_const.mul (w.pow _))

theorem sm (i) : Smooth (P.seq i) := by
  induction i with
  | zero => exact fun _ _ _ _ => contDiffAt_const (c := P.B)
  | succ i ih =>
    refine Bundle.isC_top_iff.mpr fun n => ?_
    have a := (G.solves P.pos (n := n+2) (by omega)).1.has
      ((P.src_sm ih).isH_all _)
    exact Bundle.IsH.of_le a (by omega)

theorem c2 (i) : C2 (P.seq i) :=
  Bundle.IsC.of_le (P.sm i) le_top

theorem eqn (i) : G.op P.m (P.seq (i+1)) = P.src (P.seq i) :=
  (G.solves P.pos (n := 2) le_rfl).2 _ ((P.src_sm (P.sm i)).isH_all _)

theorem posB : 0 ≤ P.B := zero_le_one.trans P.one

theorem src_nonneg {u : M → ℝ} (p) (hu : u p ∈ Icc 0 P.B) :
    0 ≤ P.src u p := by
  have h := P.mono p ⟨le_rfl, P.posB⟩ hu hu.1
  simpa [src, rhs] using h

theorem interval (i) : ∀ p, P.seq i p ∈ Icc 0 P.B := by
  induction i with
  | zero => exact fun _ => ⟨P.posB, le_rfl⟩
  | succ i ih =>
    intro p
    constructor
    · exact G.nonneg P.pos (P.c2 _) (by rw [P.eqn]; exact fun q => P.src_nonneg q (ih q)) p
    · refine G.mono P.pos (P.c2 _) (P.c2 0) ?_ p
      rw [P.eqn]
      intro q
      change _ ≤ P.m * P.B - box _ (fun _ => P.B) _
      rw [box_const, Pi.zero_apply, sub_zero]
      exact (P.mono q (ih q) ⟨P.posB, le_rfl⟩ (ih q).2).trans (P.top q)

theorem dec : Antitone P.seq := by
  apply antitone_nat_of_succ_le
  intro i
  induction i with
  | zero => exact fun p => (P.interval _ p).2
  | succ i ih =>
    apply G.mono P.pos (P.c2 _) (P.c2 _)
    rw [P.eqn, P.eqn]
    exact fun p => P.mono p (P.interval _ p) (P.interval _ p) (ih p)

theorem barrier (i) : ∀ x ∈ boxK, Sol.wave x ≤ P.seq i (P.c.pt x) := by
  induction i with
  | zero =>
    exact fun _ hx => (Sol.wave_bd (mem_closedBall_zero_iff.mp hx)).2.trans P.one
  | succ i ih =>
    let g := P.c.metric G.g
    apply compare_min (g := g) (u := P.seq (i+1) ∘ P.c.pt)
      (isCompact_closedBall ..) (fun _ hx => G.pdm P.chart (P.sub hx)) P.pos
      (fun _ _ => CAt.lower (k := ⊤) Sol.wave_reg.contDiffAt le_top)
      (fun _ hx => P.c2 (i+1) _ P.chart _ (P.sub hx))
    intro x hx hu
    have hn := mem_closedBall_zero_iff.mp hx
    have hw := Sol.wave_bd hn
    constructor
    · refine closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr (hn.lt_of_ne ?_))
      intro e
      rw [Sol.wave_eq e] at hu
      exact not_lt.mpr (P.interval _ _).1 hu
    · suffices P.m * Sol.wave x - box g Sol.wave x ≤ G.op P.m (P.seq (i+1)) (P.c.pt x) by
        rw [G.op_pt P.chart (P.sub hx) (P.c2 _)] at this; exact this
      rw [P.eqn]
      refine le_trans ?_ (P.mono _ ⟨hw.1, hw.2.trans P.one⟩ (P.interval _ _) (ih x hx))
      rw [box_congr (P.sol x hx) .rfl, G.scalF_pt P.chart (P.sub hx), scal_congr (P.sol x hx)]
      unfold rhs
      linarith only [Sol.wave_sub hn]

theorem mem (n i) : (LS M n).Has (P.seq i) :=
  (P.sm i).isH_all _

theorem src_tame (hn : 2 ≤ n)
    {i : ℋ ℕ} (hu : RDom (LS M n) (P.seq i) r) :
    RDom (LS M n) (P.src (P.seq i)) r := by
  refine makeB G.line_good (fun c hc x hx => ?_)
  let u : ℋ (D → ℝ) := P.seq i ∘ c.pt
  have a : LDom n u x r := readB G.line_good hc hx hu
  have hb : Ev (∀ y, ‖u y‖ ≤ P.B) := by
    evt []
    intro y
    have d := P.interval i (c.pt y)
    exact (Real.norm_of_nonneg d.1).le.trans d.2
  have d : CAt ⊤ (fun y => P.m - G.scalF (c.pt y) / 8) x :=
    contDiffAt_const.sub ((G.scalF_smooth _ hc x hx).div_const _)
  exact (l_times hn d a).sub (l_times hn (a := fun _ => 6/8) contDiffAt_const
    (tame (by omega) a hb))

/-- Boundedness of the iteration in Sobolev spaces of any order. -/
theorem bounded (hn : 2 ≤ n) : ∃ C, ∀ i, (LS M n).size (P.seq i) ≤ C := by
  let S := LS M n
  let T := LS M (n+2)
  let a i := S.size (P.seq i)
  have step : ∃ C > 0, ∀ i, T.Bd (C * a i) (P.seq (i+1)) := by
    simpa using RDom.uniform_std (fun _ => T) (fun i => P.seq (i+1)) a (fun _ => True)
      (fun i _ => S.nonneg (P.mem _ _)) (fun i _ =>
        (G.solves P.pos hn).1.bd (P.src_tame hn (.self (Ev.all (P.mem n i)))))
  -- It's enough to rule out strict increase above a threshold.
  suffices ∃ b : ℝ, ∀ i, a (i+1) ≤ max (a i) b by
    obtain ⟨b, hb⟩ := this
    refine ⟨max (a 0) b, fun i => ?_⟩
    induction i with
    | zero => exact le_max_left _ _
    | succ i ih => exact (hb i).trans (max_le ih (le_max_right _ _))
  obtain ⟨C, hC, hstep⟩ := step
  by_contra! hg
  choose i hi using fun k : ℕ => hg k
  let r k := a (i k + 1)
  have hr k : 0 < r k := lt_of_le_of_lt (by positivity) (max_lt_iff.mp (hi k)).2
  -- Normalize along a sequence of unbounded increases.
  -- High norms are now bounded, and values tend to zero pointwise.
  -- By compactness we can take a limit subsequentially, which
  -- must then be zero, contradicting the normalization.
  let v k := (r k)⁻¹ • P.seq (i k + 1)
  have hv k : T.Bd C (v k) := by
    refine ⟨T.smul _ (P.mem _ _), ?_⟩
    rw [T.size_smul _ (P.mem _ _), abs_inv, abs_of_pos (hr k), inv_mul_le_iff₀ (hr k), mul_comm]
    exact (hstep _).2.trans (mul_le_mul_of_nonneg_left (max_lt_iff.mp (hi k)).1.le hC.le)
  obtain ⟨f, -, -, φ, hφ, hl, hp⟩ := G.line_good.compact_seq (by omega) (show n < n+2 by omega)
    (u := v) (fun k => (hv k).1) (fun k => (hv k).2)
  have ht : Tendsto r atTop atTop := tendsto_atTop_mono
    (fun k => (max_lt_iff.mp (hi k)).2.le) tendsto_natCast_atTop_atTop
  have h0 (p) : Tendsto (fun k => v k p) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => mul_nonneg (inv_pos.mpr (hr k)).le (P.interval _ p).1)
      (fun k => mul_le_mul_of_nonneg_left (P.interval _ p).2 (inv_pos.mpr (hr k)).le) ?_
    simpa using (tendsto_inv_atTop_zero.comp ht).mul_const P.B
  have : f = 0 := funext fun p => tendsto_nhds_unique (hp p) ((h0 p).comp hφ.tendsto_atTop)
  subst f
  obtain ⟨k, hk⟩ := (hl.eventually (gt_mem_nhds zero_lt_one)).exists
  change S.size (v (φ k) - 0) < 1 at hk
  rw [sub_zero, S.size_smul _ (P.mem _ _), abs_inv, abs_of_pos (hr _),
    inv_mul_lt_iff₀ (hr _), mul_one] at hk
  exact lt_irrefl _ hk

theorem fixed :
    ∃ u, Smooth u ∧ (∀ p, u p ∈ Icc 0 P.B) ∧ (∃ p, 0 < u p) ∧
      G.op P.m u = P.src u := by
  let u p := ⨅ i, P.seq i p
  have ht p : Tendsto (fun i => P.seq i p) atTop (𝓝 (u p)) :=
    tendsto_atTop_ciInf (fun _ _ h => P.dec h p)
      ⟨0, by rintro _ ⟨i, rfl⟩; exact (P.interval _ _).1⟩
  refine ⟨u, Bundle.isC_top_iff.mpr (fun n => ?_), fun p =>
    isClosed_Icc.mem_of_tendsto (ht p) (Eventually.of_forall fun i => P.interval i p), ?_, ?_⟩
  · obtain ⟨C, hC⟩ := P.bounded (n := n+2) (by omega)
    exact (G.line_good.fatou (by omega) (P.mem (n+2)) hC tendsto_const_nhds ht).1.of_le (by omega)
  · have hz : 0 ∈ boxK := mem_closedBall_self (by positivity)
    have hw := ge_of_tendsto' (ht (P.c.pt 0)) (fun i => P.barrier i 0 hz)
    rw [Sol.wave_zero] at hw
    exact ⟨_, lt_of_lt_of_le zero_lt_one hw⟩
  · -- Take a subsequence converging in H⁴, so that (m−Δ) applied to
    -- it converges in H² and thus pointwise.
    obtain ⟨C, hC⟩ := P.bounded (n := 5) (by decide)
    obtain ⟨v, hv, -, φ, hφ, hl, hp⟩ := G.line_good.compact_seq (by decide)
      (show 4 < 5 by decide) (u := fun i => P.seq (i+1)) (fun _ => P.mem _ _) (fun _ => hC _)
    have : v = u := funext fun p => tendsto_nhds_unique (hp p)
      (((ht p).comp (tendsto_add_atTop_nat 1)).comp hφ.tendsto_atTop)
    subst v
    have hu : (LS M 4).Has u := hv.of_le (by decide)
    have L := G.op_lin (n := 2) le_rfl P.m
    funext p
    obtain ⟨A, ha, hA⟩ := G.line_good.eval_bound (n := 2) (by decide) p
    obtain ⟨B, _, hB⟩ := L.bound
    have h1 : Tendsto (fun i => P.src (P.seq (φ i)) p) atTop (𝓝 (G.op P.m u p)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (g := fun i =>
        A * (B * (LS M 4).size (P.seq (φ i + 1) - u))) ?_ ?_
      · intro i
        have w := P.mem 4 (φ i + 1)
        have d := hB _ ((LS M 4).sub w hu)
        rw [← P.eqn, ← Pi.sub_apply, ← L.sub w hu]
        exact (hA _ d.1).trans (mul_le_mul_of_nonneg_left d.2 ha.le)
      · simpa using! (hl.const_mul B).const_mul A
    apply tendsto_nhds_unique h1
    have t := (ht p).comp hφ.tendsto_atTop
    exact (t.const_mul _).sub ((t.pow 5).const_mul _)

theorem solution :
    ∃ u, Smooth u ∧ (∀ p, 0 < u p) ∧ G.op P.m u = P.src u := by
  obtain ⟨u, hu, hb, ⟨p, hp⟩, he⟩ := P.fixed
  exact ⟨u, hu, G.positive P.pos (hu.of_le le_top) (fun _ => (hb _).1)
    (by rw [he]; exact fun _ => P.src_nonneg _ (hb _)) hp, he⟩

end Plan

/-! ### Conformal metric -/

/-- Conformal to the marker in some chart. -/
@[expose] public def Marked (G : Riem M) :=
  ∃ c ∈ M.charts, 0 ∈ c.box ∧
    ∃ f, CAt ⊤ f 0 ∧ 0 < f 0 ∧ c.metric G.g =ᶠ[𝓝 0] fun x => (f x : ℝ) • mark x

/-- Negative unit scalar-curvature scale, with a marker against Killing fields. -/
public theorem exists_marked (h : M.ClosedConn) :
    ∃ G : Riem M, G.Marked ∧ ∀ c ∈ M.charts, ∀ x ∈ c.box, scal (c.metric G.g) x = -6 := by
  obtain ⟨G, ⟨s, hs, hk, he⟩, d, hd, bd, em⟩ := seed h
  obtain ⟨P⟩ := plan G hs hk he
  obtain ⟨u, hu, hp, e⟩ := P.solution
  let g p := u p ^ 4 • G.g p
  have eqn c : Chart.metric c g = fun x => u (c.pt x) ^ 4 • c.metric G.g x :=
    funext fun _ => Mat.smul_pull _ _ _
  have hg : M.cov2Bundle.IsC ⊤ g := by
    intro c hc x hx
    rw [cov2_coord, eqn]
    exact ((hu _ hc x hx).pow 4).smul (G.met hc hx).reg
  refine ⟨⟨h, g, hg, fun p => (G.pos p).smul (pow_pos (hp _) _)⟩, ?_, ?_⟩
  · refine ⟨d, hd, bd, fun x => u (d.pt x) ^ 4, (hu _ hd _ bd).pow _, pow_pos (hp _) _, ?_⟩
    filter_upwards [em] with x hx
    simp only [eqn, hx]
  · intro c hc x hx
    have hv : C2 u := Bundle.IsC.of_le hu le_top
    have w := G.op_pt hc hx hv P.m
    rw [e, Plan.src, rhs, G.scalF_pt hc hx] at w
    change scal (c.metric g) x = _
    rw [eqn]
    refine (scal_conformal_three (u := u ∘ c.pt) ((G.met hc hx).lower le_top)
      (hv c hc x hx) (hp _).ne').trans ?_
    rw [Function.comp_apply, div_eq_iff (pow_ne_zero _ (hp _).ne')]
    linarith only [w]

end Riem

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Global.Elliptic
