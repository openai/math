module

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManRadius
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Passing constraint errors to an intermediate annulus

Analytic sublemma at "transferring the constraint error to a fixed patch" in
[ADS]. March outward from the center and inward from
the wall, handling lower terms with up to critical inverse powers of the
respective distance scale. The annular propagation is implemented
continuously, passing errors via a supported conic kernel
(cf. also Zd1 of the manuscript), in place of discrete dyadic patches.
Data errors are flat at the starting boundary; solutions then have
controlled jets through all orders, and vary continuously in that topology.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Radial

set_option autoImplicit false
noncomputable section

open SmoothBranching.Extensions

open Constraint _root_.Filter _root_.Set Ultra
open scoped _root_.ContDiff Matrix.Norms.Elementwise Real Topology

inductive Side | center | wall

namespace Side

def w : Side → V 3 → ℝ
  | center, x => rad x
  | wall, x => Real.cos (rad x)

def D : Side → Set (V 3)
  | center => {x | rad x ≤ 0.7}
  | wall => {x | 0.8 ≤ rad x ∧ rad x ≤ π / 2}

def goal : Side → Set (V 3)
  | center => {x | 0 < rad x ∧ rad x < 0.6}
  | wall => {x | 0.9 < rad x ∧ rad x < π / 2}

def first (s : Side) (v : Pair) (x : V 3) : Change.Jet :=
  (((v x).1, s.w x • (v x).2), s.w x • (Change.jet v x).2)

end Side

abbrev Lower (E : Type) := (ℝ × E) × Change.Jet → ℝ × V 3

abbrev Solver (E : Type) := (V 3 → E) → Source → Pair

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Flat (s : Side) (f : V 3 → E) : Prop :=
  ∀ x ∈ s.D, s.w x = 0 → ∀ k : ℕ, jnorm k f x = 0

structure Good (s : Side) (a : V 3 → E) (f : Source) : Prop where
  cd : ∀ x ∈ s.D, ContDiffAt ℝ ∞ a x
  cd_f : ∀ x ∈ s.D, ContDiffAt ℝ ∞ f x
  flat : Flat s f

def Bounds (s : Side) (b : Budget) (δ : Hy ℝ) (a : Hy (V 3 → E)) : Prop :=
  ∀ x : Hy (V 3), Ev (x ∈ s.D) → AllJetAt b δ a x

structure Controlled (s : Side) (a : Hy (V 3 → E)) (f : Hy Source) : Prop where
  good : Ev (Good s a f)
  bound : Bounds s .base 1 a
  bound_f : Bounds s .base 1 f

structure Solution (s : Side) (Φ : Lower E) (a : V 3 → E) (f : Source) (v : Pair) : Prop where
  cd : ContDiff ℝ ∞ v
  symm : IsSymm v
  flat : Flat s v
  support : Function.support v ⊆ s.D
  solves : ∀ x ∈ s.goal, s.w x ^ 2 • L v x = f x - Φ ((s.w x, a x), s.first v x)
  early {r : ℝ} : EqOn f 0 (s.D ∩ {x | s.w x < r}) → EqOn v 0 {x | s.w x < r}

structure Law (s : Side) (Φ : Lower E) (solve : Solver E) : Prop where
  spec {a : V 3 → E} {f : Source} : Good s a f → Solution s Φ a f (solve a f)
  agree {a a' : V 3 → E} {f f' : Source} {r : ℝ} : Good s a f → Good s a' f' →
    EqOn a a' (s.D ∩ {x | s.w x < r}) → EqOn f f' (s.D ∩ {x | s.w x < r}) →
    EqOn (solve a f) (solve a' f') {x | s.w x < r}
  lip {a a' : Hy (V 3 → E)} {f f' : Hy Source} {b : Budget} {δ : Hy ℝ} :
    Controlled s a f → Controlled s a' f' →
    Bounds s b δ (a - a') → Bounds s b δ (f - f') →
    ∀ x : Hy (V 3), AllJetAt b δ (solve a f - solve a' f') x

class API : Prop where
  exists_solver (s : Side) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Φ : Lower E) : ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
    (∀ p, Φ (p, 0) = 0) → ∃ solve, Law s Φ solve

/-! ## Consequences of the estimates -/

variable {s : Side} {Φ : Lower E} {solve : Solver E}

theorem fin_le {k : ℕ} : (k : ℕ∞ω) ≤ ∞ := by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)

theorem Side.compact (s : Side) : IsCompact s.D := by
  cases s with
  | center => exact isCompact_rad_le _
  | wall =>
    exact (isCompact_rad_le _).inter_left (isClosed_le continuous_const continuous_rad)

theorem Bounds.of_cd {a : V 3 → E} (h : ∀ x ∈ s.D, ContDiffAt ℝ ∞ a x) : Bounds s .base 1 a := by
  intro x hx k
  have hc (y) (hy : y ∈ s.D) : ContDiffAt ℝ k a y := (h y hy).of_le fin_le
  obtain ⟨C, hC⟩ := s.compact.bddAbove_image fun y hy =>
    (hc y hy).continuousAt_jnorm.continuousWithinAt
  exact .of_bound (Budget.base.bound_one.mpr (Budget.base.const C))
    (hx.mono fun hy => ⟨hc _ hy, hC ⟨_, hy, rfl⟩⟩)

theorem Good.controlled {a : V 3 → E} {f : Source} (h : Good s a f) : Controlled s a f :=
  ⟨.of_forall h, .of_cd h.cd, .of_cd h.cd_f⟩

theorem Good.zero {a : V 3 → E} {f : Source} (h : Good s a f) : Good s a 0 :=
  ⟨h.cd, fun _ _ => contDiffAt_const, fun _ _ _ _ => (jnorm_const _ 0 _).trans (norm_zero)⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem Solution.zero {a : V 3 → E} {v : Pair} (h : Solution s Φ a 0 v) : v = 0 := by
  funext x
  exact h.early (r := s.w x + 1) (fun _ _ => rfl) (lt_add_one (s.w x))

theorem Law.bound (h : Law s Φ solve) {a : Hy (V 3 → E)} {f : Hy Source}
    (hc : Controlled s a f) {b : Budget} {δ : Hy ℝ} (hd : Bounds s b δ f)
    (x : Hy (V 3)) : AllJetAt b δ (solve a f) x := by
  have hz : Controlled s a 0 := ⟨hc.good.mono Good.zero, hc.bound, fun _ _ => .zero⟩
  have ha : Bounds s b δ (a - a) := fun _ _ =>
    AllJetAt.zero.congr (.of_forall (.of_eq (sub_self _)))
  have hf : Bounds s b δ (f - 0) := fun _ hx =>
    (hd _ hx).congr (.of_forall (.of_eq (sub_zero _)))
  refine (h.lip hc hz ha hf x).congr (hz.good.mono fun h0 => ?_)
  rw [(h.spec h0).zero, sub_zero]

private theorem close_bounds {a a' : Hy (V 3 → E)} {δ : Hy ℝ}
    (hc : Ev (∀ x ∈ s.D, ContDiffAt ℝ ∞ a x))
    (h' : Bounds s .base 1 a') (hd : δ ≲ 1)
    (h : Ev (∀ x ∈ s.D, jnorm UIdx.index (a - a') x ≤ δ)) :
    Bounds s .base 1 a ∧ Bounds s .base δ (a - a') := by
  have hg : Bounds s .base δ (a - a') := by
    intro x hx k
    refine .of_bound (.refl _) ?_
    filter_upwards [hc, (h' x hx k).cd, hx, h, ev_index k] with i hc hc' hx h hi
    exact ⟨((hc _ hx).of_le fin_le).sub hc', (jnorm_mono hi).trans (h _ hx)⟩
  refine ⟨fun x hx => ?_, hg⟩
  exact (((hg x hx).mono (Budget.bound_base.mpr hd)).add (h' x hx)).congr
    (.of_forall (Eventually.of_forall fun _ => (sub_add_cancel _ _).symm))

private theorem Law.close (h : Law s Φ solve) {a : V 3 → E} {f : Source}
    (h0 : Good s a f) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ j : ℕ, ∃ r > 0, ∀ a₁ f₁, Good s a₁ f₁ →
      (∀ x ∈ s.D, jnorm j (a₁ - a) x ≤ r) → (∀ x ∈ s.D, jnorm j (f₁ - f) x ≤ r) →
      ∀ x, jnorm k (solve a₁ f₁ - solve a f) x < ε := by
  by_contra! bad
  let r : Hy ℝ := 1 / (UIdx.index + 1 : ℝ)
  have hp : Ev (0 < r) := .of_forall (by intro; dsimp [r]; positivity)
  have hs : r ≲ 1 := bound_one_iff.mpr ⟨1, hp.mono fun hp => by
    rw [abs_of_pos hp]; dsimp [r]; exact one_div_le_one_div_of_le one_pos
      (le_add_of_nonneg_left (by positivity)) |>.trans (by simp)⟩
  obtain ⟨a₁, hb⟩ := ev_exists.mp (hp.mono fun hp => bad UIdx.index r hp)
  obtain ⟨f₁, hb⟩ := ev_exists.mp hb
  obtain ⟨x, hx⟩ := ev_exists.mp hb.right.right.right
  obtain ⟨ha, da⟩ := close_bounds (hb.left.mono Good.cd) h0.controlled.bound hs hb.right.left
  obtain ⟨hf, df⟩ := close_bounds (hb.left.mono Good.cd_f) h0.controlled.bound_f hs hb.right.right.left
  obtain ⟨C, _, hc⟩ := Budget.bound_base.mp (h.lip ⟨hb.left, ha, hf⟩ h0.controlled da df x k).bound
  obtain ⟨n, hn⟩ := exists_nat_gt (C / ε)
  obtain ⟨i, hy, hcx, hp, hi⟩ := (hx.and (hc.and (hp.and (ev_index n)))).exists
  rw [abs_of_pos hp] at hcx
  have hle := hy.trans ((le_abs_self _).trans hcx)
  dsimp [r] at hle
  rw [mul_one_div, le_div_iff₀ (by positivity)] at hle
  rw [div_lt_iff₀ he] at hn
  exact hn.not_ge ((mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg (by exact_mod_cast hi)
    zero_le_one) he.le).trans ((mul_comm _ _).trans_le hle))

variable {ι : Type*} {l : Filter ι}

private theorem close_ev {a : ι → V 3 → E} {a₀ : V 3 → E}
    (ha : ∀ x ∈ s.D, TendsCAt ∞ l a a₀ x) (j : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ i in l, ∀ x ∈ s.D, jnorm j (a i - a₀) x ≤ r := by
  have hon : TendsCOn ∞ l a a₀ s.D := ha
  obtain ⟨_, h₁, _, h₂, h⟩ := mem_prod_iff.mp
    ((hon.tendsto_jnorm_sub s.compact (fin_le (k := j))).eventually (ge_mem_nhds hr))
  filter_upwards [h₁] with i hi
  exact fun x hx => @h (i, x) ⟨hi, subset_of_mem_nhdsSet h₂ hx⟩

theorem Law.tends (h : Law s Φ solve)
    {a : ι → V 3 → E} {f : ι → Source} {a₀ : V 3 → E} {f₀ : Source}
    (h₀ : Good s a₀ f₀) (hg : ∀ᶠ i in l, Good s (a i) (f i))
    (ha : ∀ x ∈ s.D, TendsCAt ∞ l a a₀ x)
    (hf : ∀ x ∈ s.D, TendsCAt ∞ l f f₀ x) (x : V 3) :
    TendsCAt ∞ l (fun i => solve (a i) (f i)) (solve a₀ f₀) x := by
  refine .infty fun k => .of_tendsto_jnorm_sub
    ((h.spec h₀).cd.contDiffAt.of_le fin_le) ?_ (Metric.tendsto_nhds.mpr fun ε he => ?_)
  · filter_upwards [tendsto_fst.eventually hg] with p hp
    exact (h.spec hp).cd.contDiffAt.of_le fin_le
  · obtain ⟨j, r, hr, hclose⟩ := h.close h₀ k he
    filter_upwards [tendsto_fst.eventually hg, tendsto_fst.eventually (close_ev ha j hr),
      tendsto_fst.eventually (close_ev hf j hr)] with p hp qa qf
    rw [Real.dist_0_eq_abs, abs_of_nonneg (jnorm_nonneg ..)]
    exact hclose _ _ hp qa qf _

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Launch.WC.Radial
