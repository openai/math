module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Sine.Step
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window.Abel
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Cut.Spike

/-!
# Rectangle truncation at every cutoff

Combine spectral and time sides via the sine-kernel probe. Use it
to deduce individual-cutoff estimates and corresponding criteria.
-/

set_option autoImplicit false

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window

open BSDSpec Abelian BSDSpec.Sonar Windows Cut Sine
open Real MeasureTheory Filter Set Asymptotics
open scoped Topology

variable {m : ℂ → ℝ} {δ : ℝ}

@[expose] def Cutting (m : ℂ → ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ y in atTop, ∀ H : ℝ, bandwidth y ≤ H →
    ∃ W, HasSum (levelCut m y H) W ∧ ‖(F y : ℂ) - W‖ ≤ C / y

theorem cutting {ι : Type} {q : ι → ℕ} {t : ι → ℕ → ℂ}
    (h : Carrier q t) (S : Shoal m δ) (hi : δ ≤ 2) (r b d : ℝ) :
    let F := fun y => front (time q) (fun i => (atom q t i).re) y - r*y + b
    let Y := fun y => F y - d * log (1-exp (-y))
    Render S Y → Cutting m F := by
  intro F Y hf
  obtain ⟨C,c⟩ := temporal h r b d
  obtain ⟨D,hD,g⟩ := spectral S hf
  refine ⟨C+D*48, ?_⟩
  filter_upwards [c, g, eventually_ge_atTop 2] with y cy gy hy H hH
  obtain ⟨W,series,cost⟩ := gy H hH
  have pay : (log H + 1)^δ / H ≤ 48 / y := by
    have hp : 1 ≤ H :=
      (one_le_exp (by positivity)).trans ((bandwidth_ge (by linarith)).trans hH)
    refine le_trans ?_ (price_band hy hH)
    rw [← Real.rpow_two]
    gcongr
    linarith [log_nonneg hp]
  refine ⟨W,series,?_⟩
  rw [add_div,mul_div_assoc]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add ?_ (cost.trans (mul_le_mul_of_nonneg_left pay hD)))
  rw [← Complex.ofReal_sub, Complex.norm_real]
  exact cy H hH

variable {F G : ℝ → ℝ} {K : Type} [Field K] [NumberField K] {A : Points K}

theorem Cutting.transfer (hc : Cutting m F) (he : (G - F) =O[atTop] (fun y : ℝ => y⁻¹)) :
    Cutting m G := by
  obtain ⟨D,d⟩ := isBigO_iff.mp he
  obtain ⟨C,c⟩ := hc
  refine ⟨D+C, ?_⟩
  filter_upwards [c, d, eventually_gt_atTop 0] with y cy dy yp
  intro H hH
  obtain ⟨W,r,w⟩ := cy H hH
  refine ⟨W,r,?_⟩
  rw [add_div]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ w)
  rw [← Complex.ofReal_sub, Complex.norm_real]
  rwa [norm_of_nonneg (by positivity : 0 ≤ y⁻¹), ← div_eq_mul_inv] at dy

theorem Cutting.strip (hc : Cutting m (error A)) (S : Shoal m δ)
    (k : Taut m δ) (h : Reading A m) :
    ((fun y => (error A y : ℂ) - stripSum m y) =O[atTop] (fun y : ℝ => 1/y)) ∧
    (Historical A ↔ stripSum m =o[atTop] (fun y : ℝ => y)) := by
  have he : (fun y => (error A y : ℂ) - stripSum m y) =O[atTop] (fun y : ℝ => 1/y) := by
    obtain ⟨C,c⟩ := hc
    obtain ⟨D,d⟩ := shedding S k
    refine isBigO_iff.mpr ⟨C+D,?_⟩
    filter_upwards [c, d, eventually_gt_atTop 0] with y cy dy yp
    obtain ⟨W,r,w⟩ := cy _ le_rfl
    rw [norm_of_nonneg (by positivity), mul_one_div, add_div]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add w (dy W r))
  exact ⟨he, h.historical_iff_small (he.trans_tendsto (tendsto_const_nhds.div_atTop tendsto_id))⟩

open Classical in
/-- Off-axis marks just at negative integers. -/
@[expose] def Plain (m : ℂ → ℝ) (d : ℝ) : Prop :=
  ∀ z : ℂ, z.re ≠ 0 → m z = if ∃ n : ℕ, z = -(n+1 : ℂ) then d else 0

@[expose] def bows (m : ℂ → ℝ) (z : ℂ) : ℝ :=
  if z.re = 0 then m z else 0

theorem Cutting.axis (hc : Cutting (bows m) F) (S : Shoal m δ) :
    ∃ C : ℝ, ∀ᶠ y in atTop, ∀ H : ℝ, bandwidth y ≤ H →
      ‖(F y : ℂ) - rectangle m y 0 H‖ ≤ C / y := by
  obtain ⟨C,c⟩ := hc
  refine ⟨C,?_⟩
  filter_upwards [c] with y cy H hH
  obtain ⟨W,r,w⟩ := cy H hH
  have : levelCut (bows m) y H = depthCut m y 0 H := by
    funext z
    by_cases e : z.re = 0
    · simp [levelCut,depthCut,slice,bows,e]
    · have : ¬(0 ≤ z.re ∧ z.re ≤ 0) := fun h => e (le_antisymm h.2 h.1)
      simp [levelCut,depthCut,slice,bows,e,← and_assoc,this]
  rw [this] at r
  rwa [← r.unique (depthCut_sum S y 0 H)]

theorem Cutting.criteria (hc : Cutting (bows m) F) (S : Shoal m δ)
    (he : Tendsto (error A - F) atTop (𝓝 0)) (h : Reading A m) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ y in atTop, ∀ H : ℝ, bandwidth y ≤ H →
      ‖(error A y : ℂ) - rectangle m y 0 H‖ < ε) ∧
    (Historical A ↔ (fun y => rectangle m y 0 (bandwidth y)) =o[atTop] (fun y : ℝ => y)) := by
  obtain ⟨C,c⟩ := hc.axis S
  have e : Tendsto (fun y => ‖error A y - F y‖ + C/y) atTop (𝓝 0) := by
    simpa using! he.norm.add ((tendsto_const_nhds (x := C)).div_atTop tendsto_id)
  constructor
  · intro ε hε
    filter_upwards [c, e.eventually (gt_mem_nhds hε)] with y cy ey
    intro H hH
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F y : ℂ) _).trans_lt
      ((add_le_add ?_ (cy H hH)).trans_lt ey)
    rw [← Complex.ofReal_sub, Complex.norm_real]
  · apply h.historical_iff_small
    apply squeeze_zero_norm' _ e
    filter_upwards [c] with y cy
    refine (norm_sub_le_norm_sub_add_norm_sub _ (F y : ℂ) _).trans
      (add_le_add ?_ (cy _ le_rfl))
    rw [← Complex.ofReal_sub, Complex.norm_real]

theorem cutting_axis {ι : Type} {q : ι → ℕ} {t : ι → ℕ → ℂ}
    (h : Carrier q t) (S : Shoal m δ) (hi : δ ≤ 2) (r b d : ℝ) (p : Plain m d) :
    let F := fun y => front (time q) (fun i => (atom q t i).re) y - r*y + b
    Render S F → Cutting (bows m) F := by
  intro F hf
  have S' : Shoal (bows m) δ :=
    { finite := fun L hL => (S.finite L hL).subset (fun z hz =>
        ⟨hz.1, fun he => hz.2 (by simp [bows, show m z = 0 from he])⟩)
      left := fun z hz => by
        by_contra! e
        exact hz (_root_.ite_eq_right e.ne')
      symm := by simp [bows,S.symm]
      nonneg := S.nonneg
      bay := by
        obtain ⟨C,hC,e⟩ := S.bay
        refine ⟨C,hC,fun N hN j s a b => le_trans ?_ (e N hN j s a b)⟩
        apply Finset.sum_le_sum
        intros; unfold bows; split <;> simp [abs_nonneg] }
  apply cutting h S' hi r b d
  have off : Off m d := fun z hz => p z hz.ne
  have off' : Off (bows m) 0 := fun z hz => by simp [bows,hz.ne]
  have Z_eq : Z (bows m) = Z m := by funext; simp [Z,lineTerm,bows]
  filter_upwards [hf,off_ocean S off,off_ocean S' off'] with y he hy hy' pos
  change S'.ocean y = F y - logRay d y
  rw [hy' pos,Z_eq,← he pos,hy pos]
  simp [logRay]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Window
