module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Core.Mild

/-!
# Noisy waves and Hodge projections

We use Hodge multipliers as generators of angular tests. It is
important to control waves around the nodes even after applying
arbitrary finite products of these multipliers. This file does so
by a weighted elliptic estimate for Hessians. The multiplier proof
uses as stress tensor a Newton tensor, measuring the minors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise

namespace Stab.Laser.Core
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Set Filter MeasureTheory WJ Gauge Micro Ultra
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "X4" => V 4

variable {I E F : Type} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {T : ℝ} {P₀ : X4 → LC I ℝ} {P : Hy (X4 → LC I ℝ)}

structure Signal (T : ℝ) (f : Hy (X4 → E)) : Prop where
  field : Ev (TField 1 0 T f)
  bound : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 T) → slice f t ≲g[L2 tvol] 1

def Weighted (T : ℝ) (s : Scale) (z : Hy (ℝ → V 3)) (D : Set X4) (f : Hy (X4 → E)) : Prop :=
  (fun x => (√(radius s z x))⁻¹ • f x) ≲g[s.sub, L2 ((bulkμ 0 T).restrict D)] 1

structure Quiet (T : ℝ) (P₀ : X4 → LC I ℝ) (P : Hy (X4 → LC I ℝ))
    (f : Hy (X4 → E)) : Prop extends Signal T f where
  weight : ∀ {K D : Set X4} {s : Scale} {a : Hy Mor.Frame} {δ ε : Hy ℝ},
    Mild.NodeZone T P₀ P K s a δ ε →
    IsCompact D → D ⊆ interior K → Weighted T s a.z D f

variable {f : Hy (X4 → E)}

theorem Mild.Pulse.quiet [FiniteDimensional ℝ E]
    {G : Hy (X4 → ℝ)} (h : Pulse T P₀ P 0 T f G 1) (src : G ≲g[L2 (cyl 0 T)] 1) :
    Quiet T P₀ P (j1 f) :=
  ⟨⟨h.jet,h.slices⟩,fun z => h.weighted z (.of_bulk (src.lcyl h.forced.per z.compact))⟩

theorem Signal.bulk (h : Signal T f) (p : 0 < T) {D : Set X4} (d : IsCompact D) :
    f ≲g[L2 ((bulkμ 0 T).restrict D)] 1 :=
  ((cyl_spread (.of_forall p.le) (h.field.mono fun g => g.meas) h.bound).trans_base
    (by ugrow [])).lcyl (h.field.mono fun g => g.per) d

variable {s : Scale} {z : Hy (ℝ → V 3)} {D : Set X4}

theorem Signal.comp (h : Signal T f) (L : E →L[ℝ] F) :
    Signal T (L ∘ f) :=
  ⟨h.field.mono fun g => g.comp L,
    fun t ht => (h.bound t ht).ldom fun x => by change ‖L _‖ ≲[_] ‖f _‖; vgrow []⟩

theorem Weighted.comp (h : Weighted T s z D f) (L : E →L[ℝ] F) :
    Weighted T s z D (L ∘ f) := by
  apply GBound.ldom h
  intro x
  simp only [Function.comp_apply,← map_smul]
  vgrow []

theorem Quiet.comp (h : Quiet T P₀ P f) (L : E →L[ℝ] F) :
    Quiet T P₀ P (L ∘ f) := by
  exact ⟨h.toSignal.comp L,fun z k d => (h.weight z k d).comp L⟩

def cell (T : ℝ) : Set X4 := txProd (Icc 0 T) (Icc 0 1)

theorem cell_compact : IsCompact (cell T) :=
  isCompact_txProd isCompact_Icc isCompact_Icc

theorem cell_ae : Ev (∀ᵐ x ∂cyl 0 T, x ∈ cell T) :=
  .of_forall (by rw [cyl_eq]; exact ae_restrict_mem cell_compact.measurableSet)

open Mild

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.ltiny {α : Type} [MeasurableSpace α] [Nonempty α] {b : Budget}
    {p : OneTwo} {μ : Hy (Measure α)} {u : Hy (α → E)} {v : Hy (α → F)} {r : Hy ℝ}
    (hf : u ≲g[b, L p μ] r) (P : Hy (α → Prop)) (a : Ev (∀ᵐ x ∂μ, P x))
    (h : ∀ x : Hy α, Ev (P x) → ‖v x‖ ≺₀[b] ‖u x‖) :
    v ≺₀g[b, L p μ] r :=
  (hf.lscaleOn_left (s := 1) P a (by simpa only [one_mul])).trans_base (by ugrow [])

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.GBound.lprod_one {α : Type} [MeasurableSpace α] {b : Budget}
    {μ : Hy (Measure α)} {u : Hy (α → E)} {v : Hy (α → F)}
    (hf : u ≲g[b, L2 μ] 1) (hg : v ≲g[b, L2 μ] 1) :
    (fun x => ‖u x‖ * ‖v x‖) ≲g[b, L1 μ] 1 :=
  (hf.lprod hg).trans_base (by ugrow [])

theorem Calm.cross (h : Calm T P₀ P) {g : Hy (X4 → F)}
    (u : Quiet T P₀ P f) (v : Quiet T P₀ P g) :
    (fun x => defect P₀ P x * ‖f x‖ * ‖g x‖) ≺₀g[L1 (cyl 0 T)] 1 := by
  have m (K : Set X4) : Ev ((cyl 0 T).restrict K ≤ (bulkμ 0 T).restrict K) :=
    .of_forall (Measure.restrict_mono subset_rfl Measure.restrict_le_self)
  apply GBound.lcompact cell_compact id cell_ae
  intro p hp
  obtain ⟨K,k,q | ⟨s,a,δ,ε,q⟩⟩ := h.zones p hp.1
  · refine ⟨K,k,.of_forall q.compact.measurableSet,GBound.lmeasure ?_ (m K)⟩
    apply ((u.bulk h.positive q.compact).lprod_one (v.bulk h.positive q.compact)).ltiny _
      (Pulse.ae_local q.compact)
    intro x hx
    obtain ⟨hx,d⟩ := ev_and.mp hx
    simp only [Real.norm_eq_abs]
    ugrow [(q.point x hx d).1]
  · obtain ⟨r,hr,w⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (interior_mem_nhds.mpr k)
    have c := isCompact_closedBall p r
    refine ⟨_,Metric.closedBall_mem_nhds p hr,.of_forall c.measurableSet,
      GBound.lmeasure ?_ (m _)⟩
    let μ := (bulkμ 0 T).restrict (Metric.closedBall p r)
    have reg : (fun x => |ε| * ‖f x‖ * ‖g x‖) ≺₀g[L1 μ] 1 := by
      apply ((u.bulk h.positive c).lprod_one (v.bulk h.positive c)).ltiny _ (Pulse.ae_local c)
      intro x _
      simp only [Real.norm_eq_abs]
      ugrow [q.tiny]
    have sing : (fun x => δ / radius s a.z x * ‖f x‖ * ‖g x‖) ≺₀g[L1 μ] 1 := by
      refine GBound.little_mono ?_ (Budget.base_le s.sub)
      apply (GBound.lprod_one (u.weight q c w) (v.weight q c w)).ltiny _ (Pulse.ae_local c)
      intro x _
      simp only [norm_smul,Real.norm_eq_abs]
      ugrow [q.small,radius_pos s a.z x]
    apply (reg.ladd sing).ldomOn _ (Pulse.ae_local c)
    intro x hx
    obtain ⟨hx,d⟩ := ev_and.mp hx
    simp only [Real.norm_eq_abs]
    ugrow [(q.point x hx (d.mono fun h => interior_subset (w h))).2.1,q.pos,radius_pos s a.z x]

namespace Newton

local notation "J" => Fin 3
local notation "Field" => Fin 3 → Fin 3 → X4 → ℝ

def trace (H : Fin 3 → Fin 3 → X4 → E) (x : X4) : E :=
  ∑ i, H i i x

def size (H : Field) (x : X4) : ℝ := ∑ i, ∑ j, (H i j x)^2

def disc (H : Field) (x : X4) := (1/2 : ℝ) * (size H x - (trace H x)^2)

def eqd (i j : J) : ℝ := if i = j then 1 else 0

/-- Signed Newton tensor. -/
def stress (H : Field) (i j : J) (x : X4) :=
  disc H x * eqd i j + trace H x * H j i x - ∑ k, H i k x * H j k x

theorem size_nonneg (H : Field) (x : X4) : 0 ≤ size H x := by unfold size; positivity

theorem entry (H : Field) (x : X4) (i j) : (H i j x)^2 ≤ size H x := by
  unfold size
  refine le_trans ?_ (Finset.single_le_sum (by intros; positivity) (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun j => (H i j x)^2) (by intros; positivity) (Finset.mem_univ j)

theorem trace_stress (H : Field) (x : X4) : ∑ i, stress H i i x = disc H x := by
  simp [stress,Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,eqd,← sq]
  change _ * _ + trace H x * trace H x - size H x = _
  unfold disc
  ring

theorem bound (H : Field) (x : X4) (Y : V 3) (h : ∑ i, (Y i)^2 ≤ 1) :
    ∑ i, ∑ j, stress H i j x * (Y i * Y j) ≤ size H x / 2 := by
  let a k := ∑ i, H i k x * Y i
  calc
    _ = ∑ k, (disc H x * (Y k)^2 + trace H x * (a k * Y k) - (a k)^2) := by
      simp only [stress,a,sq,sub_mul,add_mul,Finset.sum_sub_distrib,
        Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
      congr 1
      · congr 1
        · simp [eqd]
        · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
          ring
      · conv_rhs =>
          rw [Finset.sum_comm]
          arg 2; ext; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => ?_
        ring
    _ ≤ ∑ k, size H x / 2 * (Y k)^2 := Finset.sum_le_sum fun k _ => by
      unfold disc
      nlinarith only [sq_nonneg (trace H x * Y k - a k),sq_nonneg (a k)]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (by have := size_nonneg H x; positivity) h

local notation:max "Ds " i:arg => pd (Fin.succ i)

structure Curl (H : J → J → X4 → E) (x : X4) : Prop where
  cd : ∀ i j, ContDiffAt ℝ 1 (H i j) x
  left : ∀ i j k, Ds i (H j k) x = Ds j (H i k) x
  right : ∀ i j k, Ds i (H j k) x = Ds k (H j i) x

theorem Curl.diff {H : J → J → X4 → E} {x} (h : Curl H x) (i j) :
    DifferentiableAt ℝ (H i j) x := (h.cd i j).differentiableAt (by decide)

section

variable {H : Field} {x : X4} (h : Curl H x)
include h

theorem stress_cd (i j : J) : ContDiffAt ℝ 1 (stress H i j) x := by
  have := h.cd
  unfold stress disc size trace
  fun_prop

theorem div (j : J) : ∑ i, Ds i (stress H i j) x = 0 := by
  have := h.diff
  have tr : DifferentiableAt ℝ (trace H) x := by unfold trace; fun_prop
  have dc : DifferentiableAt ℝ (disc H) x := by unfold disc size; fun_prop
  unfold stress
  simp (disch := fun_prop) only [pd_fun_sub, pd_fun_add, pd_fun_mul, pd_fun_sum,
    pd_const, mul_zero, add_zero, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have q : ∀ i, Ds i (trace H) x = ∑ k, Ds i (H k k) x :=
    fun i => pd_fun_sum fun k _ => h.diff k k
  have s : ∑ i, Ds i (H j i) x = Ds j (trace H) x := by
    rw [q]; exact Finset.sum_congr rfl fun i _ => h.left i j i
  have r (k) : ∑ i, Ds i (H i k) x = Ds k (trace H) x := by
    rw [q]; exact Finset.sum_congr rfl fun i _ => h.right i i k
  rw [Finset.sum_comm]
  simp [eqd, ← Finset.mul_sum,s, ← Finset.sum_mul,r]
  unfold disc size
  rw [pd_const_mul]
  simp (disch := fun_prop) only [sq, pd_fun_sub, pd_fun_sum, pd_fun_mul,
    show ∀ i k, Ds i (H j k) x = _ from fun i k => h.left i j k, Finset.sum_add_distrib]
  simp only [mul_comm]
  ring

end

def X (z : ℝ → V 3) (i : J) (x : X4) := x i.succ - z (x 0) i

def R (k : ℝ) (z : ℝ → V 3) (x : X4) := √(k^2 + ∑ i, (X z i x)^2)

def radial (p k : ℝ) (z : ℝ → V 3) (i : J) (x : X4) :=
  R k z x ^ (-p) * X z i x

def Y (k : ℝ) (z : ℝ → V 3) (x : X4) (i : J) := X z i x / R k z x

section
variable {z : ℝ → V 3}
variable {k : ℝ} {x : X4}

theorem pos (hk : 0 < k) : 0 < R k z x := by unfold R; positivity

theorem sq : (R k z x)^2 = k^2 + ∑ i, (X z i x)^2 :=
  Real.sq_sqrt (by positivity)

theorem Y_bound (hk : 0 < k) : ∑ i, (Y k z x i)^2 ≤ 1 := by
  simp only [Y,div_pow,← Finset.sum_div]
  rw [div_le_iff₀ (pow_pos (pos hk) _),one_mul,sq]
  exact le_add_of_nonneg_left (by positivity)

section

variable (hk : 0 < k) (hz : ContDiffAt ℝ 1 z (x 0))
include hz

theorem X_cd (i) : ContDiffAt ℝ 1 (X z i) x := by unfold X; fun_prop

theorem dX (i j) : Ds i (X z j) x = eqd i j := by
  have c : DifferentiableAt ℝ (fun t => z t j) (x 0) :=
    (differentiableAt_pi.mp (hz.differentiableAt (by decide))) j
  change Ds i (fun x : X4 => x j.succ - ((fun t => z t j) ∘ (fun x : X4 => x 0)) x) x = _
  rw [pd_fun_sub (by fun_prop) (c.comp x (by fun_prop)), pd_comp c (by fun_prop),
    pd_proj,pd_proj]
  simp [eqd,(Fin.succ_ne_zero i).symm,@eq_comm _ j i]

include hk

theorem R_cd : ContDiffAt ℝ 1 (R k z) x := by
  have := X_cd hz
  exact ContDiffAt.sqrt (by fun_prop) (by positivity)

theorem dR (i) : Ds i (R k z) x = Y k z x i := by
  have d := (R_cd hk hz).differentiableAt (by decide)
  have h i := (X_cd hz i).differentiableAt (by decide)
  have t := congrArg (fun f => Ds i f x) (funext fun y => sq (z := z) (k := k) (x := y))
  simp (disch := fun_prop) only [_root_.sq,pd_const_add,pd_fun_mul,pd_fun_sum,dX hz] at t
  simp [eqd,Finset.sum_add_distrib] at t
  rw [Y,eq_div_iff (pos hk).ne']
  linarith

theorem radial_cd (p i) : ContDiffAt ℝ 1 (radial p k z i) x :=
  ((R_cd hk hz).rpow contDiffAt_const (pos hk).ne').mul (X_cd hz i)

theorem d_radial (p i j) :
    Ds i (radial p k z j) x =
      R k z x ^ (-p) * (eqd i j - p * (Y k z x i * Y k z x j)) := by
  have d := ((R_cd hk hz).differentiableAt (by decide)).hasFDerivAt.rpow_const
    (p := -p) (.inl (pos hk).ne')
  unfold radial
  rw [pd_fun_mul d.differentiableAt ((X_cd hz j).differentiableAt (by decide)),
    dX hz,pd,d.fderiv,smul_apply, smul_eq_mul, ← pd, dR hk hz,
    Real.rpow_sub_one (pos hk).ne']
  unfold Y
  ring

end

def flux (p k : ℝ) (z : ℝ → V 3) (H : Field) (i : J) (x : X4) :=
  ∑ j, stress H i j x * radial p k z j x

def current (p k : ℝ) (z : ℝ → V 3) (χ : X4 → ℝ) (H : Field) (x : X4) :=
  tx 0 (fun i => (χ x)^2 * flux p k z H i x)

section
open SmoothBranching.Extensions

variable (hk : 0 < k) (hz : ContDiffAt ℝ 1 z (x 0)) {H : Field} (h : Curl H x)
include hk hz h

theorem flux_cd (p i) : ContDiffAt ℝ 1 (flux p k z H i) x := by
  have := stress_cd h
  have := radial_cd hk hz p
  unfold flux
  fun_prop

theorem main_eq (p) :
    ∑ i, Ds i (flux p k z H i) x =
      R k z x ^ (-p) * (disc H x -
        p * ∑ i, ∑ j, stress H i j x * (Y k z x i * Y k z x j)) := by
  have s i j := (stress_cd h i j).differentiableAt (by decide)
  have r j := (radial_cd hk hz p j).differentiableAt (by decide)
  unfold flux
  simp (disch := fun_prop) only [pd_fun_sum, pd_fun_mul, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,div h,zero_mul,Finset.sum_const_zero,zero_add,d_radial hk hz]
  rw [← trace_stress H x]
  have t i : ∑ j, stress H i j x * eqd i j = stress H i i x := by simp [eqd]
  conv_rhs => arg 2; lhs; arg 2; ext; rw [← t]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

theorem main_le {p : ℝ} (hp : 0 ≤ p) :
    R k z x ^ (-p) * ((1 - p) * size H x - (trace H x)^2) ≤
      2 * ∑ i, Ds i (flux p k z H i) x := by
  rw [main_eq hk hz h,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (pos hk).le _)
  unfold disc
  linarith only [mul_le_mul_of_nonneg_left (bound H x _ (Y_bound hk (x := x) (z := z))) hp]

variable {χ : X4 → ℝ} (c : Cut χ)
include c

theorem current_cd (p) : ContDiffAt ℝ 1 (current p k z χ H) x :=
  contDiffAt_const.tx (contDiffAt_pi.mpr fun i =>
    (c.c1.contDiffAt.pow _).mul (flux_cd hk hz h p i))

omit hk hz h c in
def err (p k : ℝ) (z : ℝ → V 3) (χ : X4 → ℝ) (H : Field) (x : X4) :=
  ∑ i, (Ds i χ x * χ x + χ x * Ds i χ x) * flux p k z H i x

theorem identity (p) :
    Gate.currentDiv (current p k z χ H) x =
      err p k z χ H x + (χ x)^2 * ∑ i, Ds i (flux p k z H i) x := by
  have f i := (flux_cd hk hz h p i).differentiableAt (by decide)
  have d := c.c1.differentiable (by decide) x
  unfold Gate.currentDiv current
  rw [Fin.sum_univ_succ]
  simp (disch := fun_prop) only [tx_zero,tx_succ,← pd.eq_1,pd_const,zero_add,_root_.sq,pd_fun_mul]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]; rfl

theorem positive {p : ℝ} (hp : 0 ≤ p) :
    (χ x)^2 * R k z x ^ (-p) * (1-p) * size H x ≤
      2 * (Gate.currentDiv (current p k z χ H) x - err p k z χ H x) +
      (χ x)^2 * R k z x ^ (-p) * (trace H x)^2 := by
  rw [identity hk hz h c]
  linarith only [mul_le_mul_of_nonneg_left (main_le hk hz h hp) (sq_nonneg (χ x))]

end
end

variable {x : X4}

open Mor

section Est

variable {x : Hy X4}

local notation "ρ" => radius s z x
local notation "r" => R s.K⁻¹ z x

theorem compare (s : Scale) (z : Hy (ℝ → V 3)) (x : Hy X4) :
    R s.K⁻¹ z x ≐ radius s z x ∧ Ev (s.K⁻¹ ≤ R s.K⁻¹ z x) := by
  have e : Ev (s.K⁻¹ ≤ R s.K⁻¹ z x ∧ ‖sp x - z (x 0)‖ ≤ R s.K⁻¹ z x ∧
      (R s.K⁻¹ z x)^2 ≤ 3 * (s.K⁻¹ + ‖sp x - z (x 0)‖)^2) := by
    filter_upwards [s.K_pos] with _ pos
    have n := (Newton.pos (x := x) (z := z) (inv_pos.mpr pos)).le
    refine ⟨le_of_sq_le_sq ?_ n, (pi_norm_le_iff_of_nonneg n).mpr ?_,?_⟩
    · rw [sq]; exact le_add_of_nonneg_right (by positivity)
    · intro i
      apply le_of_sq_le_sq _ n
      rw [Real.norm_eq_abs,sq_abs,sq]
      exact le_add_of_nonneg_of_le (by positivity) (Finset.single_le_sum
        (f := fun i => (X z i x)^2) (by intros; positivity) (Finset.mem_univ i))
    · rw [sq]
      exact Hardy.le_radius (by positivity)
  exact ⟨by unfold radius ShockData.r; ugrow [e,s.K_pos], e.mono fun h => h.1⟩

theorem weight (hr : ρ ≲ 1) :
    r ^ (-exponent s) ≐ ρ⁻¹ ∧ Ev (0 < r ^ (-exponent s)) := by
  obtain ⟨e,u⟩ := compare s z x
  exact ⟨by ugrow [radialWeight u (by ugrow [e,hr]),e],
    s.K_pos.mono fun h => Real.rpow_pos_of_pos (pos (inv_pos.mpr h)) _⟩

theorem radial_est (hr : ρ ≲ 1) (j : J) :
    radial (exponent s) s.K⁻¹ z j x ≲ 1 := by
  have v : X z j x ≲ ρ := by
    have w : Ev (|X z j x| ≤ ‖sp x - z (x 0)‖) :=
      .of_forall (norm_le_pi_norm (sp x - z (x 0)) j)
    unfold radius ShockData.r
    ugrow [w,s.K_pos]
  unfold radial
  ugrow [v,weight hr]

theorem stress_est (H : Hy (Field)) (x : Hy X4) (i j : J) :
    stress H i j x ≲ size H x := by
  have e i j : H i j x ≲ √(size H x) := by
    have w : Ev ((H i j x)^2 ≤ size H x) := .of_forall (entry ..)
    ugrow [w]
  have t : trace H x ≲ √(size H x) := sum_est_real fun i _ => e i i
  have v : ∑ k, H i k x * H j k x ≲ size H x :=
    sum_est_real fun k _ => by ugrow [e i k,e j k]
  unfold stress disc
  ugrow [e j i,t,v]

variable {χ : X4 → ℝ} (c : Cut χ) (hx : Ev (x ∈ tsupport χ))
  (hr : radius s z x ≲ 1)
  {H : Hy (Fin 3 → Fin 3 → X4 → ℝ)}

include c hx hr

local notation "G" => Gate.currentDiv (current (exponent s) s.K⁻¹ z χ H)
local notation "Err" => err (exponent s) s.K⁻¹ z χ H x

theorem err_est : Err ≲ size H x := by
  have u i : flux (exponent s) s.K⁻¹ z H i x ≲ size H x :=
    sum_est_real fun j _ => by
      ugrow [stress_est H x i j,radial_est hr j]
  apply sum_est_real
  intro i _
  have w : Ev (|Ds i χ x| ≤ ‖grad χ x‖) :=
    .of_forall (norm_le_pi_norm (grad χ x) i.succ)
  ugrow [w,c.bounds hx,u i]

theorem point (hz : Ev (ContDiffAt ℝ 1 z (x 0))) (h : Ev (Curl H x)) :
    (G x)⁻ ≲ size H x + ρ⁻¹ * (trace H x)^2 ∧
    (χ x)^2 * ρ⁻¹ * size H x ≲[s.sub] size H x + ρ⁻¹ * (trace H x)^2 + |G x| := by
  have e : Ev ((χ x)^2 * r ^ (-exponent s) * d s * size H x ≤
      2 * (G x - Err) + (χ x)^2 * r ^ (-exponent s) * (trace H x)^2) := by
    filter_upwards [h,hz,s.K_pos,(exponent_near s).mem (lt_mem_nhds zero_lt_one)]
      with _ h hz pos t
    simpa only [exponent,sub_sub_cancel] using
      positive (inv_pos.mpr pos) hz h c (show 0 < exponent s from t).le
  have a : Ev (0 ≤ size H x) := .of_forall (size_nonneg ..)
  obtain ⟨w,p⟩ := weight hr
  have n : Ev (0 ≤ (G x)⁻ ∧
      (G x)⁻ ≤ |Err| + (χ x)^2 * r ^ (-exponent s) * (trace H x)^2) := by
    filter_upwards [a,e,p,d_pos s] with _ a e p d
    have u : 0 ≤ (χ x)^2 * r ^ (-exponent s) * Mor.d s * size H x := by positivity
    have v : 0 ≤ (χ x)^2 * r ^ (-exponent s) * (trace H x)^2 := by positivity
    exact ⟨le_max_right _ _,max_le (by linarith only [u,v,e,neg_abs_le Err]) (by positivity)⟩
  have e' := err_est (s := s) (H := H) c hx hr
  constructor
  · ugrow [a,n,e',w,radius_pos s z x,c.bounds hx]
  · ugrow [e,a,d_pos s,d_sub s,radius_pos s z x,w,p,e',c.bounds hx]

end Est

theorem vanish {z : ℝ → V 3} {p k : ℝ} {χ : X4 → ℝ} {H : Field} :
    ∀ x ∉ tsupport χ, current p k z χ H x = 0 := by
  intro x hx
  have e := image_eq_zero_of_notMem_tsupport hx
  funext i
  cases i using Fin.cases <;> simp [current,e]

section
open scoped FilterAll

local notation "μ" => bulkμ 0 T

variable {χ : X4 → ℝ} (c : Cut χ)
  (hz : Ev (∀ y ∈ tsupport χ, ContDiffAt ℝ 1 z (y 0)))
  (hr : ∀ x : Hy (V 4), Ev (x ∈ slab T) → Ev (x ∈ tsupport χ) → radius s z x ≲ 1)
include c hz hr

theorem scalar (p : 0 < T)
    (k : IsCompact D) (one : ∀ x ∈ D, χ x = 1)
    {H : Hy (Field)}
    (sig : ∀ i j, Signal T (H i j))
    (curl : Ev (∀ x ∈ slab T, Curl H x))
    (w : Weighted T s z (tsupport χ) (trace H)) (i j) :
    Weighted T s z D (H i j) := by
  let F : Hy (X4 → X4) := current (exponent s) s.K⁻¹ z χ H
  have t : Ev (TestField 1 0 T F) := by
    filter_upwards [curl,s.K_pos,hz] with _ curl pos hz
    have a : TestField 1 0 T χ := ⟨fun _ _ => c.c1.contDiffAt,c.compact⟩
    exact a.on_support vanish fun x hx dx => current_cd (inv_pos.mpr pos) (hz x dx) (curl x hx) c _

  have sz : size H ≲g[s.sub,L1 ((μ).restrict (tsupport χ))] 1 := by
    apply GBound.lsum
    intro i _
    apply GBound.lsum
    intro j _
    simpa using ((sig i j).bulk p c.compact).lsq.mono (Budget.base_le s.sub)

  have tw : (fun x => (radius s z x)⁻¹ * (trace H x)^2)
      ≲g[s.sub,L1 ((μ).restrict (tsupport χ))] 1 := by
    apply ((GBound.lsq w).trans_base (by ugrow [])).ldom
    intro x
    simp only [norm_smul,Real.norm_eq_abs]
    ugrow [radius_pos s z x]
  have g := sz.ladd tw

  have pt := fun (x : Hy X4) (hx : Ev (x ∈ slab T)) d =>
    point c d (hr x hx d) (filter_all _ => (¡hz) x ¡d) (filter_all _ => (¡curl) x ¡hx)

  have dg : Gate.currentDiv F ≲g[s.sub, L1 μ] 1 := by
    apply GBound.lof_neg (t.mono fun t => t.div.integrable)
    · have z : Ev (∫ x, Gate.currentDiv F x ∂μ = 0) := by
        filter_upwards [t] with _ t
        rw [t.integral p.le]
        simp [Core.flux,slice,F,current]
      ugrow [z]
    apply GBound.lofSupport (.of_forall c.compact.measurableSet)
    · refine .of_forall fun x dx => ?_
      rw [div_vanish (vanish_soon vanish dx)]
      simp
    · apply g.ldomOn _ (Pulse.ae_local c.compact)
      intro x hx
      obtain ⟨hx,d⟩ := ev_and.mp hx
      have q := (pt x hx d).1
      simp only [Real.norm_eq_abs,F]
      ugrow [q]

  have sub : Ev (D ⊆ tsupport χ) := .of_forall fun hx =>
    subset_tsupport _ (by simp [Function.mem_support,one _ hx])
  apply GBound.lof_sq
  simp only [one_pow]
  apply ((g.lsubset sub).ladd dg.lnorm.lrestrict).ldomOn _ (Pulse.ae_local k)
  intro x hx
  obtain ⟨hx,d⟩ := ev_and.mp hx
  have q := (pt x hx (filter_all _ => (¡sub) ¡d)).2
  have a : Ev (χ x = 1) := d.mono fun dx => one x dx
  have b : Ev ((H i j x)^2 ≤ size H x) := .of_forall (entry ..)
  simp only [norm_smul,Real.norm_eq_abs,F]
  ugrow [q,a,b,radius_pos s z x]

end

theorem Curl.comp {H : J → J → X4 → E} (h : Curl H x) (L : E →L[ℝ] F) :
    Curl (fun i j => L ∘ H i j) x :=
  ⟨fun i j => L.contDiff.contDiffAt.comp x (h.cd i j),
    fun i j k => by unfold Function.comp; rw [pd_clm_comp L (h.diff ..),pd_clm_comp L (h.diff ..),h.left i j k],
    fun i j k => by unfold Function.comp; rw [pd_clm_comp L (h.diff ..),pd_clm_comp L (h.diff ..),h.right i j k]⟩

/-- Pass quietness to all entries of a Hodge splitting.
No symmetry is required if we give both curl identities. -/
theorem lift [FiniteDimensional ℝ E]
    (p : 0 < T) (q : Quiet T P₀ P f)
    {H : Hy (J → J → X4 → E)}
    (sig : ∀ i j, Signal T (H i j))
    (curl : Ev (∀ x ∈ slab T, Curl H x))
    (tr : Ev (∀ x ∈ slab T, trace H x = f x)) (i j) :
    Quiet T P₀ P (H i j) := by
  refine ⟨sig i j,?_⟩
  intro K D s a _ _ n k sub
  obtain ⟨χ,c,hc,one⟩ := Cut.make k isOpen_interior sub
  have d : tsupport χ ⊆ K := hc.trans interior_subset
  have hz : Ev (∀ y ∈ tsupport χ, ContDiffAt ℝ 1 a.z (y 0)) :=
    n.smooth.mono fun h _ hx => h _ (d hx)
  have hr (y : Hy X4) (hy : Ev (y ∈ slab T)) (dy : Ev (y ∈ tsupport χ)) :
      radius s a.z y ≲ 1 := by
    have g := (n.point y hy (dy.mono fun hy => d hy)).1.frame
    ugrow [g.r_limited s,Mild.compare g s]
  refine GBound.lof_clm fun L => ?_
  simp only [map_smul]
  apply scalar c hz hr p k
    (fun x hx => (one x hx).self_of_nhds) (fun i j => (sig i j).comp L)
    (curl.mono fun g x hx => (g x hx).comp L) _ i j
  apply GBound.lcongr ((q.weight n c.compact hc).comp L)
  filter_upwards [Pulse.ae_local c.compact,tr] with _ m t
  filter_upwards [m] with x hx
  rw [Function.comp_apply,← t x hx.1]
  simp [trace]

end Newton

namespace Hodge

abbrev Tag := Fin 3 × Fin 3
abbrev Word := Multiset Tag
abbrev Address := Word × Fin 4

def push (t : Tag) (a : Address) : Address := (t ::ₘ a.1,a.2)

structure Tower (T : ℝ) (u : Address → Hy (X4 → E)) : Prop where
  sig : ∀ a, Signal T (u a)
  grad : ∀ w i j, Ev (∀ x ∈ slab T, pd i (u (w,j)) x = pd j (u (w,i)) x)
  curl : ∀ a, Ev (∀ x ∈ slab T, Newton.Curl (fun i j => u (push (i,j) a)) x)
  trace : ∀ a, Ev (∀ x ∈ slab T, Newton.trace (fun i j => u (push (i,j) a)) x = u a x)

theorem Tower.quiet [FiniteDimensional ℝ E]
    {u : Address → Hy (X4 → E)} (h : Tower T u) (p : 0 < T)
    (z : ∀ i, Quiet T P₀ P (u (0,i))) (a : Address) :
    Quiet T P₀ P (u a) := by
  obtain ⟨w,i⟩ := a
  induction w using Multiset.induction_on with
  | empty => exact z i
  | cons t w ih =>
      exact Newton.lift p ih (fun _ _ => h.sig _) (h.curl (w,i)) (h.trace (w,i)) t.1 t.2

variable {A : Type} [AddCommGroup A]

/-- Formal properties of testing one tower element
against a weighted derivative of another. -/
structure Rule (b : Fin 4 → Address → Address → A) : Prop where
  skew : ∀ k x y, b k x y = -b k y x
  grad : ∀ w i j y, b i (w,j) y = b j (w,i) y
  fst : ∀ x l (i j : Fin 3) y, b i.succ (push (j,l) x) y = b j.succ (push (i,l) x) y
  snd : ∀ x l (i j : Fin 3) y, b i.succ (push (l,j) x) y = b j.succ (push (l,i) x) y
  trace : ∀ k x y, ∑ l : Fin 3, b k x (push (l,l) y) = b k x y

namespace Rule

variable {b : Fin 4 → Address → Address → A} (h : Rule b)
include h

theorem swap {J : Type} {k : J → Fin 4} {f g : J → Address}
    (hf : ∀ i j y, b (k i) (f j) y = b (k j) (f i) y)
    (hg : ∀ i j y, b (k i) (g j) y = b (k j) (g i) y)
    (l i j : J) :
    b (k l) (f i) (g j) = b (k l) (f j) (g i) := by
  rw [hf,h.skew,hg,h.skew,neg_neg,hf]

theorem trade (i j l k : Fin 3) (x y : Address) :
    b k.succ (push (i,j) x) (push (l,l) y) =
      b k.succ (push (l,l) x) (push (i,j) y) :=
  (h.swap (h.fst x j) (h.fst y l) k i l).trans
    (h.swap (h.snd x l) (h.snd y i) k j l)

theorem move (k : Fin 3) (t : Tag) (x y : Address) :
    b k.succ (push t x) y = b k.succ x (push t y) := by
  obtain ⟨i,j⟩ := t
  rw [← h.trace,h.skew k.succ x,← h.trace k.succ (push (i,j) y),← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun l _ => (h.trade i j l k x y).trans (h.skew ..)

theorem shift (k : Fin 3) (v w : Word) (i j : Fin 4) :
    b k.succ (v,i) (w,j) = b k.succ (0,i) (v+w,j) := by
  induction v using Multiset.induction_on generalizing w with
  | empty => rw [zero_add]
  | cons t v ih =>
      rw [Multiset.cons_add,← Multiset.add_cons]
      exact (h.move k t (v,i) (w,j)).trans (ih _)

theorem cancel (k : Fin 3) (w : Word) (i j : Fin 4) :
    b k.succ (0,i) (w,j) + b k.succ (0,i) (w,j) = 0 := by
  have t := h.swap (k := id) (h.grad 0) (h.grad w) k.succ i j
  simp only [id] at t
  nth_rw 1 [t]
  rw [h.skew,h.shift k w 0,add_zero,neg_add_cancel]

end Rule
end Hodge

end Stab.Laser.Core

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
