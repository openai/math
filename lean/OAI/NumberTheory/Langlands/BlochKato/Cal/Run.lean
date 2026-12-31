module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Tame
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Runs and widths
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open Filter Topology

/-- Exponential scale at width k. -/
def EE (a : ℝ) (k : ℕ) := Real.exp ((k : ℝ)^a)

/-- Long length. -/
def long (k : ℕ) := (k : ℝ)^(0.81 : ℝ)

lemma EE_pos (a k) : 0 < EE a k := Real.exp_pos _

/-- An asymptotic run. All widths tend to infinity according to one law. -/
structure Run (I : Type) where
  U : UFrame I
  k : I → ℕ
  tendsto : Tendsto k U.f UFrame.omega.f

/-- Plain asymptotic run. -/
def home : Run ℕ := ⟨UFrame.omega,id,tendsto_id⟩

variable {I : Type}

namespace Run

open Analysis.Langlands

variable (p : Run I)

abbrev f := p.U.f

def back : p.U.Reindex home.U := ⟨p.k,p.tendsto⟩

lemma wide : Tendsto p.k p.f atTop := p.tendsto.mono_right UFrame.omega_le_atTop

lemma grow : Tendsto (fun i => (p.k i : ℝ)) p.f atTop :=
  tendsto_natCast_atTop_atTop.comp p.wide

lemma grows_long : Tendsto (fun i => Cal.long (p.k i)) p.f atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.81)).comp p.grow

def scale (a : ℝ) := p.U.cls fun i => EE a (p.k i)

def M (a : ℝ) (x : I → ℝ) := Moderate (p.scale a) (p.U.cls x)

def N (a : ℝ) (x : I → ℝ) := Negligible (p.scale a) (p.U.cls x)

lemma wins {a : ℝ} (ha : 0 < a) : Huge (p.scale a) := by
  rw [huge_iff]
  intro n
  unfold scale
  ultra
  exact (Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop ha).comp p.grow)).eventually
    (eventually_gt_atTop (n:ℝ))

lemma e_pos (a) : 0 < p.scale a := by
  unfold scale
  ultra with i
  exact EE_pos ..

lemma scales {a b} (h : a ≤ b) : Moderate (p.scale b) (p.scale a) := by
  apply LeO.moderate
  apply leO_of_le (p.e_pos a).le
  unfold scale
  ultra
  filter_upwards [p.grow.eventually (eventually_ge_atTop 1)] with i hi
  exact Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hi h)

lemma gap {a b} (ha : 0 < a) (h : a < b) : PowerGap (p.scale a) (p.scale b) := by
  rw [← not_moderate, (p.wins ha).moderate_iff]
  rintro ⟨n,hn⟩
  suffices p.scale a ^ n < p.scale b from this.not_ge ((le_abs_self _).trans hn)
  unfold scale
  ultra
  have g := (tendsto_rpow_atTop (sub_pos.mpr h)).comp p.grow
  filter_upwards [p.grow.eventually (eventually_gt_atTop 0),g.eventually (eventually_gt_atTop (n:ℝ))]
    with i hi hn
  rw [EE, EE, ←Real.exp_nat_mul, Real.exp_lt_exp]
  exact (lt_div_iff₀ (Real.rpow_pos_of_pos hi a)).mp (by rw [←Real.rpow_sub hi]; exact hn)

lemma m_width {a} (ha : 0 < a) : p.M a (fun i => (p.k i : ℝ)) := by
  apply LeO.moderate
  apply leO_of_le (by ultra with i; positivity)
  unfold scale
  ultra
  have g := (isLittleO_log_rpow_atTop ha).bound (by norm_num : (0:ℝ) < 1)
  filter_upwards [p.grow.eventually (eventually_gt_atTop 0),p.grow.eventually g] with i hi hg
  rw [EE, ← Real.log_le_iff_le_exp hi]
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hi.le a)] at hg
  exact (le_abs_self _).trans hg

variable {p} {a b : ℝ} {x y : I → ℝ}

lemma M.const (c) : p.M a (fun _ => c) := (limited_std p.U c).moderate

lemma M.self : p.M a (fun i => EE a (p.k i)) := moderate_self

lemma M.of_limit {c} (h : Tendsto x p.f (𝓝 c)) : p.M a x := (limited_of_limit h).moderate

lemma M.weaken (hx : p.M a x) (h : a ≤ b) : p.M b x := (p.scales h).trans hx

lemma N.weaken (hx : p.N b x) (h : a ≤ b) : p.N a x := (p.scales h).of_negligible hx

lemma N.zero : p.N a (fun _ => 0) := negligible_zero

lemma N.m (hx : p.N a x) {b} : p.M b x := (Negligible.limited hx).moderate

lemma N.inv (ha : 0 < a) (h : a < b) : p.N a (fun i => (EE b (p.k i))⁻¹) :=
  (negligible_inv (p.e_pos b).ne').mpr (p.gap ha h).not_moderate

lemma M.mul (hx : p.M a x) (hy : p.M a y) : p.M a (fun i => x i * y i) := by
  rw [M, ← UFrame.cls_mul]
  exact Moderate.mul hx hy

lemma M.mn (hx : p.M a x) (hy : p.N a y) : p.N a (fun i => x i * y i) := by
  rw [N, ← UFrame.cls_mul]
  exact Moderate.mul_negligible hx hy

lemma N.nm (hx : p.N a x) (hy : p.M a y) : p.N a (fun i => x i * y i) := by
  rw [N, ← UFrame.cls_mul]
  exact Negligible.mul_moderate hx hy

lemma M.pow (hx : p.M a x) (n : ℕ) : p.M a (fun i => x i ^ n) := by
  unfold M
  exact Moderate.pow hx n

lemma M.neg (hx : p.M a x) : p.M a (fun i => -x i) := by
  rw [M, ← UFrame.cls_neg]
  exact Moderate.neg hx

lemma M.abs (hx : p.M a x) : p.M a (fun i => |x i|) := by
  rw [M, ← UFrame.cls_abs]
  exact Moderate.abs hx

lemma M.add (hx : p.M a x) (hy : p.M a y) : p.M a (fun i => x i + y i) := by
  rw [M, ← UFrame.cls_add]
  exact Moderate.add hx hy

lemma M.sub (hx : p.M a x) (hy : p.M a y) : p.M a (fun i => x i - y i) := by
  rw [M, ← UFrame.cls_sub]
  exact Moderate.sub hx hy

lemma M.bound (hx : p.M a x) (h : ∀ᶠ i in p.f, |y i| ≤ x i) : p.M a y := by
  apply Moderate.mono hx
  apply leO_of_abs_le
  ultra
  exact h.mono fun _ hh => hh.trans (le_abs_self _)

lemma M.congr (hx : p.M a x) (h : x =ᶠ[p.f] y) : p.M a y :=
  hx.abs.bound (h.mono fun _ hh => le_of_eq (congrArg _ hh.symm))

lemma M.lower (hx : p.M a x) (h : ∀ᶠ i in p.f, 0 ≤ y i ∧ y i ≤ x i) : p.M a y :=
  hx.bound (h.mono fun _ hh => (abs_of_nonneg hh.1).trans_le hh.2)

lemma N.neg (hx : p.N a x) : p.N a (fun i => -x i) := by
  rw [N, ← UFrame.cls_neg]
  exact Negligible.neg hx

lemma N.abs (hx : p.N a x) : p.N a (fun i => |x i|) := by
  rw [N, ← UFrame.cls_abs]
  exact Negligible.abs hx

lemma N.add (hx : p.N a x) (hy : p.N a y) : p.N a (fun i => x i + y i) := by
  rw [N, ← UFrame.cls_add]
  exact Negligible.add hx hy

lemma N.sub (hx : p.N a x) (hy : p.N a y) : p.N a (fun i => x i - y i) := by
  rw [N, ← UFrame.cls_sub]
  exact Negligible.sub hx hy

lemma N.bound (hx : p.N a x) (h : ∀ᶠ i in p.f, |y i| ≤ x i) : p.N a y := by
  apply Negligible.mono hx
  apply leO_of_abs_le
  ultra
  exact h.mono fun _ hh => hh.trans (le_abs_self _)

lemma N.congr (hx : p.N a x) (h : x =ᶠ[p.f] y) : p.N a y :=
  hx.abs.bound (h.mono fun _ hh => le_of_eq (congrArg _ hh.symm))

lemma N.lower (hx : p.N a x) (h : ∀ᶠ i in p.f, 0 ≤ y i ∧ y i ≤ x i) : p.N a y :=
  hx.bound (h.mono fun _ hh => (abs_of_nonneg hh.1).trans_le hh.2)

lemma tendsto_zero {u : UFrame I} (hx : Infinitesimal (u.cls x)) :
    Tendsto x u.f (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
  have h : (n+1 : u.H ℝ) * |u.cls x| < 1 := by
    exact_mod_cast infinitesimal_iff.mp hx (n+1)
  have h' : ∀ᶠ i in u.f, (n+1 : ℝ) * |x i| < 1 := h
  filter_upwards [h'] with i hi
  rw [Real.dist_eq,sub_zero]
  exact lt_trans ((lt_div_iff₀' (by positivity)).mpr hi) hn

lemma N.limit (hx : p.N a x) : Tendsto x p.f (𝓝 0) :=
  tendsto_zero (Negligible.infinitesimal hx)

lemma M.ev (hx : p.M a x) (ha : 0 < a) (h : a < b) :
    ∀ᶠ i in p.f, |x i| ≤ EE b (p.k i) :=
  show |p.U.cls x| ≤ p.scale b from
    ((p.gap ha h).mono_left (Moderate.abs hx)).ltO.lt (p.e_pos b).le |>.le

lemma N.ev (hx : p.N a x) :
    ∀ᶠ i in p.f, |x i| ≤ (EE a (p.k i))⁻¹ := by
  have h : p.N a (fun i => |x i| * EE a (p.k i)) := hx.abs.nm .self
  filter_upwards [h.limit.eventually (ge_mem_nhds zero_lt_one)] with i hi
  rwa [←one_div, le_div_iff₀ (EE_pos _ _)]

section
variable {J : Type} {u : UFrame I} {v : UFrame J} (r : u.Reindex v)

lemma mod_comp {x y : J → ℝ} :
    Moderate (u.cls fun i => y (r i)) (u.cls fun i => x (r i)) ↔
      Moderate (v.cls y) (v.cls x) := by
  apply exists_congr
  intro n
  rw [leO_iff, leO_iff]
  exact exists_congr fun m => r.eventually_iff (P := fun j => |x j| ≤ m * |y j ^ n|)

lemma neg_comp {x y : J → ℝ} :
    Negligible (u.cls fun i => y (r i)) (u.cls fun i => x (r i)) ↔
      Negligible (v.cls y) (v.cls x) := by
  apply forall_congr'
  intro n
  rw [infinitesimal_iff, infinitesimal_iff]
  exact forall_congr' fun m => r.eventually_iff (P := fun j => m * |x j * y j ^ n| < 1)
end

lemma m_pull {z : ℕ → ℝ} : p.M a (fun i => z (p.k i)) ↔ home.M a z := mod_comp p.back
lemma n_pull {z : ℕ → ℝ} : p.N a (fun i => z (p.k i)) ↔ home.N a z := neg_comp p.back
end Run

end OAI.NumberTheory.Langlands.BlochKato.Cal
