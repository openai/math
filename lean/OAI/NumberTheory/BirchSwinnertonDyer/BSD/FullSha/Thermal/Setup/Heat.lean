module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Defs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SimpleScore.Single
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal.Fraction

/-!
# Heat and the balancing functional

We assign mass and signed mass to cuts, for each leg of a board.
Their aggregate signed mass F is supermodular. Maximizing F amounts to
a HN problem; padded boards inherit maximal values by fractional
projection.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal
universe uL

open BSD.P2 BSD.P2.SimpleScore
open scoped Topology

namespace Setup

variable (s : Setup.{uL})

lemma r_half : 1/2 < s.r := by unfold r; linarith only [s.θ_lt]
lemma r_pos : 0 < s.r := by linarith only [s.r_half]
lemma r_lt : s.r < 1 := by unfold r; linarith only [s.θ_pos]
lemma rθ : s.r + s.θ = 1 := by unfold r; ring
lemma rθ_pos : 0 < s.r * s.θ := mul_pos s.r_pos s.θ_pos
lemma rθ_lt : s.r * s.θ < 1 :=
  (mul_lt_of_lt_one_left s.θ_pos s.r_lt).trans (s.θ_lt.trans (by norm_num))

lemma N_pos : 0 < s.N := by unfold N; exact_mod_cast Fintype.card_pos (α := s.I)
lemma M_pos : 0 < s.M := one_pos.trans_le s.M_one

lemma G_nonneg (l) : 0 ≤ s.G l := (const_mono zero_le_one).trans (s.G_lo l)

lemma factor_pos (u) : 0 < s.factor u := by
  have := s.δ_pos
  unfold factor
  positivity

/-- The relative step size for stabilization. -/
def κ := s.δ * s.r ^ s.J / s.M

lemma κ_pos : 0 < s.κ := div_pos (mul_pos s.δ_pos (pow_pos s.r_pos _)) s.M_pos

variable {s} {c : ℝ}

lemma scale_pow {j : ℕ} (h : j ≤ s.J) : s.Scale (s.r ^ j) := ⟨j, h, rfl⟩

lemma scale_one : s.Scale 1 := ⟨0, Nat.zero_le _, (pow_zero _).symm⟩

lemma Scale.pos (h : s.Scale c) : 0 < c :=
  let ⟨_, _, e⟩ := h
  e.symm ▸ pow_pos s.r_pos _

lemma Scale.bottom (h : s.Scale c) : s.r ^ s.J ≤ c := by
  obtain ⟨j, hj, rfl⟩ := h
  exact pow_le_pow_of_le_one s.r_pos.le s.r_lt.le hj

lemma Scale.step (h : s.Scale c) : s.M * s.κ ≤ s.δ * c := by
  rw [κ, mul_div_cancel₀ _ s.M_pos.ne']
  exact mul_le_mul_of_nonneg_left h.bottom s.δ_pos.le

lemma Scale.κ_le (h : s.Scale c) : s.κ ≤ c :=
  (le_mul_of_one_le_left s.κ_pos.le s.M_one).trans
    (h.step.trans (mul_le_of_le_one_left h.pos.le s.δ_lt.le))

variable (s)

/-- Tangent-leg coefficients. -/
def v : Option s.I → ℝ
  | none => s.θ
  | some _ => s.r

/-- Endpoint averaging factors. -/
def w : Option s.I → ℝ
  | none => 1
  | some _ => s.N⁻¹

section
variable (l : Option s.I)

lemma a_ne : s.a l ≠ 0 := by
  cases l
  · exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) s.r_pos.ne'
  · exact div_ne_zero one_ne_zero s.θ_pos.ne'

lemma a_end (i : s.I) : 0 < s.a (some i) := one_div_pos.mpr s.θ_pos

lemma w_pos : 0 < s.w l := by
  cases l
  · exact one_pos
  · exact inv_pos.mpr s.N_pos

lemma v_pos : 0 < s.v l := by
  cases l
  · exact s.θ_pos
  · exact s.r_pos

lemma mix (f : Option s.I → ℝ) :
    ∑ l, s.v l * f l = s.θ * f none + s.r * ∑ i, f (some i) := by
  rw [Fintype.sum_option, Finset.mul_sum]
  rfl

lemma w_sum : ∑ i, s.w (some i) = s.w none := by
  simp only [w, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ s.N_pos.ne'

def φ (x : ℝ) := s.w l * Real.exp (s.a l*x)
def ψ (x : ℝ) := s.φ l x / s.a l

lemma φ_pos (x) : 0 < s.φ l x := mul_pos (s.w_pos l) (Real.exp_pos _)

lemma ψ_mono : Monotone (s.ψ l) := by
  intro x y h
  unfold ψ φ
  rcases (s.a_ne l).lt_or_gt with ha|ha
  · exact div_le_div_of_nonpos_of_le ha.le
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left h ha.le)) (s.w_pos l).le)
  · have := s.w_pos l
    gcongr

lemma φ_add (x z) : s.φ l (x+z) = Real.exp (s.a l*z) * s.φ l x := by
  rw [φ, φ, mul_add, Real.exp_add]
  ring

end

namespace Board

variable {s} (B : s.Board) (l : Option s.I)

def μ (x : B.amb.L) : ℝ :=
  (B.X l).localLaw B.amb.vol x (s.φ l)

def D (x : B.amb.L) : ℝ :=
  (B.X l).localLaw B.amb.vol x (s.ψ l)

/-- Aggregate signed heat: supermodular. -/
def F (x : B.amb.L) : ℝ :=
  ∑ l, s.v l * B.D l x

/-- Total cost. -/
def cost : ℝ :=
  ∑ l, s.v l * (B.μ l ⊤ / s.a l ^ 2)

/-- Normalizer, root mass. -/
def d := B.μ none ⊤

lemma D_eq (x) : B.D l x = B.μ l x / s.a l := FiniteLaw.eval_div ..

@[simp] lemma μ_bot : B.μ l ⊥ = 0 := by simp [μ]
@[simp] lemma D_bot : B.D l ⊥ = 0 := by simp [D]
@[simp] lemma F_bot : B.F ⊥ = 0 := by simp [F]

lemma μ_mono : Monotone (B.μ l) :=
  localLaw_mono _ B.amb.full.vol (fun _ _ => (s.φ_pos l _).le)

lemma μ_nonneg (x) : 0 ≤ B.μ l x :=
  (B.μ_bot l).ge.trans (B.μ_mono l bot_le)

lemma μ_top : B.μ l ⊤ = (B.X l).law B.amb.vol (s.φ l) := by rw [μ, localLaw_top]

lemma μ_top_pos : 0 < B.μ l ⊤ := by
  rw [μ_top, law_eval _ _ (B.X l).grid_grid]
  have h0 : ∀ a, 0 ≤ (B.X l).jump B.amb.vol a :=
    fun a => sub_nonneg.mpr (B.amb.full.vol.mono ((B.X l).strict_le_level a))
  refine Finset.sum_pos' (fun a _ => mul_nonneg (h0 a) (s.φ_pos l a).le) ?_
  have h : 0 < ∑ a ∈ (B.X l).grid, (B.X l).jump B.amb.vol a := by
    rw [sum_jump _ _ (B.X l).grid_grid, B.amb.unit, B.amb.full.vol.bot]
    norm_num
  obtain ⟨a, ha, ha'⟩ : ∃ a ∈ (B.X l).grid, 0 < (B.X l).jump B.amb.vol a := by
    by_contra! hn
    exact h.not_ge (Finset.sum_nonpos hn)
  exact ⟨a, ha, mul_pos ha' (s.φ_pos l a)⟩

lemma d_pos : 0 < B.d := B.μ_top_pos none

lemma D_super : IsSuper (B.D l) := localLaw_super _ B.amb.full.vol (s.ψ_mono l)

lemma F_super : IsSuper B.F := by
  intro x y
  unfold F
  rw [←Finset.sum_add_distrib, ←Finset.sum_add_distrib]
  simp_rw [←mul_add]
  exact Finset.sum_le_sum fun l _ =>
    mul_le_mul_of_nonneg_left (B.D_super l x y) (s.v_pos l).le

lemma F_eq (x) :
    B.F x = s.r*s.θ*((∑ i, B.μ (some i) x) - B.μ none x) := by
  simp_rw [F, s.mix, D_eq, a]
  rw [←Finset.sum_div]
  simp only [div_div_eq_mul_div]
  ring

lemma cost_eq :
    B.cost = s.r*s.θ*(s.r*B.d + s.θ*(∑ i, B.μ (some i) ⊤)) := by
  rw [cost, s.mix, d]
  simp_rw [a, div_pow, ←Finset.sum_div, div_div_eq_mul_div]
  ring

/-- Interval monotonicity in score (stated for a board and plain
replacement on the same ambient). -/
lemma F_le_of_le {X : Option s.I → SimpleScore B.amb.L} {b}
    (hle : ∀ l, B.X l ≤ X l) {x y} (h : x ≤ y) :
    let B' : s.Board := ⟨B.amb, X, b⟩
    B.F y - B.F x ≤ B'.F y - B'.F x := by
  intro B'
  unfold F
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  simp_rw [←mul_sub]
  exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
    (localLaw_incr_le B.amb.full.vol (hle l) (s.ψ_mono l) h) (s.v_pos l).le

abbrev shift (z : ℝ) : s.Board :=
  ⟨B.amb, fun l => (B.X l).shift z, B.b⟩

@[simp] lemma X_shift (z) : (B.shift z).X l = (B.X l).shift z := rfl

lemma μ_shift (z x) :
    (B.shift z).μ l x = Real.exp (s.a l*z) * B.μ l x := by
  rw [μ, X_shift, localLaw_shift, FiniteLaw.map_apply, μ, ←FiniteLaw.eval_const_mul]
  exact FiniteLaw.eval_congr _ (fun _ => s.φ_add l _ z)

lemma D_shift (z x) :
    (B.shift z).D l x = Real.exp (s.a l*z) * B.D l x := by
  rw [D_eq, μ_shift, mul_div_assoc, D_eq]

lemma F_le_shift {z x y} (hz : 0 ≤ z) (h : x ≤ y) :
    B.F y - B.F x ≤ (B.shift z).F y - (B.shift z).F x :=
  B.F_le_of_le (X := (B.shift z).X)
    (fun l => by
      simpa only [X_shift, shift_zero] using (shift_mono (le_refl (B.X l)) hz)) h

lemma shift_shift (x y) : (B.shift x).shift y = B.shift (x+y) := by
  unfold shift
  congr 1
  funext l
  ext a
  change (B.X l).level (a-y-x) = (B.X l).level (a-(x+y))
  ring_nf

@[simp] lemma shift_zero' : B.shift 0 = B := by simp [shift]

lemma F_shift_shift (z z' x) :
    ((B.shift z).shift z').F x = (B.shift (z+z')).F x := by
  unfold F
  simp_rw [D_shift, mul_add, Real.exp_add]
  exact Finset.sum_congr rfl fun _ _ => by ring

@[simp] lemma F_shift_zero (x) : (B.shift 0).F x = B.F x := by simp [F, D_shift]

/-! ### Projection and padding -/

private def price (f : B.amb.L → ℝ) : ℝ :=
  ∑ l, s.v l * (B.X l).law f (s.ψ l)

private lemma price_add (f g) : B.price (f+g) = B.price f + B.price g := by
  simp_rw [price, Pi.add_def, law_add_fn, FiniteLaw.add_apply, mul_add, Finset.sum_add_distrib]

private lemma price_sub (f g) :
    B.price (fun x => f x - g x) = B.price f - B.price g := by
  simp_rw [price, law_sub_fn, FiniteLaw.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma price_cont : Continuous B.price := by
  unfold price
  refine continuous_finsetSum _ fun l _ => continuous_const.mul ?_
  simp_rw [law_eval _ _ (B.X l).grid_grid, jump]
  have h (x) : Continuous (fun f : B.amb.L → ℝ => f x) := continuous_apply _
  exact continuous_finsetSum _ fun _ _ =>
    ((h _).sub (h _)).mul continuous_const

private lemma price_max :
    ∃ x, ∀ f, Fractional B.amb.vol f → B.price f ≤ B.F x := by
  apply Fractional.optimum B.amb.full B.price B.price_cont B.price_add
  intro f g h hb ht
  exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left
    (law_compare (by rw [ht, hb]) (fun _ => sub_le_sub (h _) hb.ge) (s.ψ_mono l))
    (s.v_pos l).le

lemma F_max : ∃ x, ∀ y, B.F y ≤ B.F x := by
  obtain ⟨x, h⟩ := B.price_max
  exact ⟨x, fun y => h _ (Fractional.exactCut B.amb.full.vol y)⟩

variable {U : Arena.{uL}} (R : Rect B.amb.vol s.probe.vol U.vol)

lemma left_vol (x) : U.vol (R.left x) = B.amb.vol x := by
  rw [R.left_volume, s.probe.unit, mul_one]

private lemma F_pad (x) :
    (B.pad U R).F x = B.price (fun y => U.vol (R.left y ⊓ x)) := by
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [D]
  congr 1
  change ((B.X l).pushL R.left).law (fun y => U.vol (y ⊓ x)) (s.ψ l) = _
  rw [law_pushL]

lemma F_pad_bound {z} (h : ∀ x, B.F x ≤ z) (x) : (B.pad U R).F x ≤ z := by
  obtain ⟨y, hy⟩ := B.price_max
  rw [F_pad]
  exact (hy _ ((Fractional.exactCut U.full.vol x).comp R.left (B.left_vol R))).trans (h y)

lemma F_pad_diff_bound {z} (h : ∀ x, B.F x ≤ z) {a x} (hle : R.right a ≤ x) :
    (B.pad U R).F x - (B.pad U R).F (R.right a) ≤ z := by
  obtain ⟨y, hy⟩ := B.price_max
  rw [F_pad, F_pad, ←price_sub]
  refine (hy _ (Fractional.diff U.full.vol R.left (B.left_vol R) ?_ hle)).trans (h y)
  intro i j
  simp only [R.volume, ← add_mul, B.amb.full.vol.modular i j]

lemma μ_pad_rect (x a) :
    (B.pad U R).μ l (R.left x ⊓ R.right a) = B.μ l x * s.probe.vol a := by
  change ((B.X l).pushL R.left).law (fun y => U.vol (y ⊓ (R.left x ⊓ R.right a))) _ = _
  have h : (fun y => U.vol (R.left y ⊓ (R.left x ⊓ R.right a))) =
      fun y => s.probe.vol a * B.amb.vol (y ⊓ x) := by
    funext y
    rw [←inf_assoc, ←map_inf, R.volume, mul_comm]
  rw [law_pushL, h, law_mul_fn, mul_comm (B.μ l x)]
  rfl

lemma F_pad_rect (x a) :
    (B.pad U R).F (R.left x ⊓ R.right a) = B.F x * s.probe.vol a := by
  rw [F, F, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [D_eq, D_eq, μ_pad_rect]
  ring

lemma μ_pad_left (x) :
    (B.pad U R).μ l (R.left x) = B.μ l x := by
  simpa [s.probe.unit] using B.μ_pad_rect l R x ⊤

lemma F_pad_left (x) :
    (B.pad U R).F (R.left x) = B.F x := by
  simpa [s.probe.unit] using B.F_pad_rect R x ⊤

lemma F_pad_right (a) :
    (B.pad U R).F (R.right a) = B.F ⊤ * s.probe.vol a := by
  simpa using B.F_pad_rect R ⊤ a

lemma μ_pad_top :
    (B.pad U R).μ l ⊤ = B.μ l ⊤ := by
  simpa using B.μ_pad_left l R ⊤

lemma F_pad_top : (B.pad U R).F ⊤ = B.F ⊤ := by
  simpa using B.F_pad_left R ⊤

lemma d_pad : (B.pad U R).d = B.d := B.μ_pad_top none R

lemma cost_pad : (B.pad U R).cost = B.cost := by
  exact Finset.sum_congr rfl fun l _ => by rw [μ_pad_top]

lemma pad_shift (z) :
    (B.pad U R).shift z = (B.shift z).pad U R := rfl

/-! ### Stability -/

structure Stable (t : ℝ) : Prop where
  base (x) : B.F x ≤ 0
  tip (x) : (B.shift (s.κ*t)).F x ≤ (B.shift (s.κ*t)).F ⊤

variable {B} {t : ℝ}

lemma Stable.pad (h : B.Stable t) : (B.pad U R).Stable t :=
  ⟨B.F_pad_bound R h.base,
    fun x => ((B.shift _).F_pad_bound R h.tip x).trans ((B.shift _).F_pad_top R).ge⟩

lemma Stable.sum_le (h : B.Stable t) (x) :
    ∑ i, B.μ (some i) x ≤ B.μ none x := by
  apply sub_nonpos.mp
  apply nonpos_of_mul_nonpos_right _ s.rθ_pos
  rw [←F_eq]
  exact h.base x

lemma Stable.single_le (h : B.Stable t) (x) : B.μ l x ≤ B.d := by
  refine (B.μ_mono l le_top).trans ?_
  cases l with
  | none => exact le_refl _
  | some i => exact (Finset.single_le_sum (f := fun i => B.μ (some i) ⊤)
      (fun _ _ => B.μ_nonneg _ _) (Finset.mem_univ i)).trans (h.sum_le ⊤)

lemma Stable.cost_le (h : B.Stable t) : B.cost ≤ s.r*s.θ*B.d := by
  rw [cost_eq]
  refine mul_le_mul_of_nonneg_left ?_ s.rθ_pos.le
  have hc : ∑ i, B.μ (some i) ⊤ ≤ B.d := h.sum_le ⊤
  have := s.θ_pos
  linear_combination s.θ * hc + B.d * s.rθ

lemma Stable.sum_ge (h : B.Stable t) :
    Real.exp (-(s.κ*t)/(s.r*s.θ))*B.d ≤ ∑ i, B.μ (some i) ⊤ := by
  have ht := h.tip ⊥
  rw [F_bot, F_eq] at ht
  have ht := sub_nonneg.mp (nonneg_of_mul_nonneg_right ht s.rθ_pos)
  simp_rw [μ_shift, a, ← Finset.mul_sum] at ht
  apply le_of_mul_le_mul_left _ (Real.exp_pos (1/s.θ*(s.κ*t)))
  have harg : 1/s.θ*(s.κ*t) + -(s.κ*t)/(s.r*s.θ) = -1/s.r*(s.κ*t) := by
    have := s.r_pos
    have := s.θ_pos
    field_simp
    unfold r
    ring
  rw [←mul_assoc, ←Real.exp_add, harg]
  exact ht

lemma Stable.top (h : B.Stable t) : -B.F ⊤ ≤ s.κ*t*B.d := by
  have hl := (mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (-(s.κ*t)/(s.r*s.θ))) B.d_pos.le).trans h.sum_ge
  rw [F_eq, ← show B.d = B.μ none ⊤ from rfl]
  have := s.rθ_pos
  linear_combination
    (s.r*s.θ) * hl - B.d * div_mul_cancel₀ (-(s.κ*t)) s.rθ_pos.ne'

end Board

open Board

variable (U : Arena.{uL})

lemma zero_μ (l x) : (s.zero U).μ l x = s.w l * U.vol x := by
  change (const 0).law (fun y => U.vol (y ⊓ x)) (s.φ l) = _
  rw [law_const, mul_comm]
  simp [U.full.vol.bot, φ]

lemma zero_sum (x) :
    ∑ i, (s.zero U).μ (some i) x = (s.zero U).μ none x := by
  simp_rw [zero_μ, ← Finset.sum_mul, s.w_sum]

lemma zero_d : (s.zero U).d = 1 := by
  rw [d, zero_μ, U.unit, w, mul_one]

lemma zero_cost : (s.zero U).cost = s.r*s.θ := by
  rw [cost_eq, zero_sum, ← d, zero_d, mul_one, mul_one, s.rθ, mul_one]

lemma zero_F (x) : (s.zero U).F x = 0 := by
  rw [F_eq, zero_sum, sub_self, mul_zero]

lemma zero_stable {t} (ht : 0 ≤ t) : (s.zero U).Stable t := by
  refine ⟨fun x => (s.zero_F U x).le, fun x => ?_⟩
  have h := (s.zero U).F_le_shift (mul_nonneg s.κ_pos.le ht) (le_top (a := x))
  rw [zero_F, zero_F, sub_self] at h
  exact sub_nonneg.mp h

end Setup
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.FullSha.Thermal
