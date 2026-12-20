module

public import OAI.NumberTheory.HeckeWeil.Window.Angle

/-!
# Momentum coordinates and energy

The cone for folded apertures is `0 ≤ y ≤ x`; use sup norm so the radius r
(first coordinate) is also the norm.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Win

open Set

open Real

@[simp] theorem mem_region {x : ℝ × ℝ} : x ∈ region ↔ x.2 ∈ cell := by simp [region]

theorem measurableSet_region : MeasurableSet region :=
  MeasurableSet.univ.prod measurableSet_cell

theorem isClosed_region : IsClosed region :=
  isClosed_univ.prod isClosed_Icc

variable {S T : Set ℝ} {x y z : ℝ × ℝ} {r c θ : ℝ}

@[simp] theorem zero_mem_cone (S : Set ℝ) : (0 : ℝ × ℝ) ∈ cone S := .inl rfl

theorem cone_mono (h : S ⊆ T) : cone S ⊆ cone T := by
  rintro x (rfl | ⟨hx, hx'⟩)
  · exact zero_mem_cone _
  · exact .inr ⟨hx, h hx'⟩

theorem fst_nonneg (hx : x ∈ cone S) : 0 ≤ x.1 := by
  rcases hx with rfl | ⟨hx, _⟩
  · exact le_rfl
  · exact hx.le

@[simp] theorem fst_mom (r θ : ℝ) : (mom r θ).1 = r := rfl

@[simp] theorem snd_mom (r θ : ℝ) : (mom r θ).2 = r * θ := rfl

@[simp] theorem mom_zero (θ : ℝ) : mom 0 θ = 0 := by simp [mom]

theorem mom_mem_cone (hr : 0 ≤ r) (h : θ ∈ S) : mom r θ ∈ cone S := by
  rcases hr.eq_or_lt with rfl | hr'
  · simp
  · exact .inr ⟨hr', by simpa [mul_div_cancel_left₀ _ hr'.ne']⟩

theorem smul_mem_cone (hc : 0 ≤ c) (hx : x ∈ cone S) : c • x ∈ cone S := by
  rcases hc.eq_or_lt with rfl | hc'
  · simp
  rcases hx with rfl | ⟨hx, h⟩
  · simp
  · exact .inr ⟨mul_pos hc' hx, by simpa [mul_div_mul_left _ _ hc'.ne']⟩

theorem add_mem_cone (hS : Convex ℝ S) (hx : x ∈ cone S) (hy : y ∈ cone S) :
    x + y ∈ cone S := by
  rcases hx with rfl | ⟨hx, h⟩
  · simpa
  rcases hy with rfl | ⟨hy, h'⟩
  · rw [add_zero]; exact .inr ⟨hx, h⟩
  refine .inr ⟨add_pos hx hy, ?_⟩
  convert hS h h' (a := x.1 / (x.1 + y.1)) (b := y.1 / (x.1 + y.1))
    (by positivity) (by positivity) (by field_simp) using 1
  simp only [Prod.fst_add, Prod.snd_add, smul_eq_mul]
  field_simp

theorem convex_cone (hS : Convex ℝ S) : Convex ℝ (cone S) :=
  fun _ hx _ hy _ _ ha hb _ => add_mem_cone hS (smul_mem_cone ha hx) (smul_mem_cone hb hy)

theorem convex_cone_cell : Convex ℝ (cone cell) := convex_cone (convex_Icc ..)

theorem add_mem_cone_cell (hx : x ∈ cone cell) (hy : y ∈ cone cell) : x + y ∈ cone cell :=
  add_mem_cone (convex_Icc ..) hx hy

theorem mem_cone_cell : x ∈ cone cell ↔ 0 ≤ x.2 ∧ x.2 ≤ x.1 := by
  constructor
  · rintro (rfl | ⟨hx, h, h'⟩)
    · simp
    · simpa [le_div_iff₀ hx, div_le_iff₀ hx] using And.intro h h'
  · rintro ⟨h, h'⟩
    rcases (h.trans h').eq_or_lt with he | he
    · exact .inl (Prod.ext he.symm (by simp; linarith))
    · exact .inr ⟨he, by simpa [cell, le_div_iff₀ he, div_le_iff₀ he] using And.intro h h'⟩

theorem norm_of_cone (hx : x ∈ cone cell) : ‖x‖ = x.1 := by
  obtain ⟨h, h'⟩ := mem_cone_cell.mp hx
  simp [Prod.norm_def, abs_of_nonneg h, abs_of_nonneg (h.trans h'), h']

theorem isClosed_cone_cell : IsClosed (cone cell) := by
  have : cone cell = {x | 0 ≤ x.2} ∩ {x | x.2 ≤ x.1} := Set.ext fun _ => mem_cone_cell
  rw [this]
  exact (isClosed_le continuous_const continuous_snd).inter
    (isClosed_le continuous_snd continuous_fst)

/-- Inverse polar map. -/
def radialPt (x : ℝ × ℝ) := mom (exp (-x.1)) x.2

@[simp] theorem fst_radialPt (x) : (radialPt x).1 = exp (-x.1) := rfl

theorem radialPt_mem (hx : x ∈ region) : radialPt x ∈ cone cell :=
  mom_mem_cone (exp_pos _).le (mem_region.mp hx)

@[fun_prop] theorem continuous_radialPt : Continuous radialPt := by
  unfold radialPt mom; fun_prop

theorem radialPt_smul {c : ℝ} (hc : 0 < c) (x : ℝ × ℝ) :
    radialPt (x.1 - log c, x.2) = c • radialPt x := by
  ext <;> simp [radialPt, neg_sub, exp_sub, exp_neg, exp_log hc] <;> ring

@[simp] theorem fst_polar (z) : (polar z).1 = -log z.1 := rfl

@[simp] theorem snd_polar (z) : (polar z).2 = z.2 / z.1 := rfl

theorem polar_mem (hz : z ∈ cone cell) : polar z ∈ region := by
  rcases hz with rfl | ⟨_, hz⟩
  · simp [cell]
  · simpa

theorem continuousAt_polar (hz : z.1 ≠ 0) : ContinuousAt polar z := by
  unfold polar; fun_prop (disch := assumption)

@[fun_prop] theorem measurable_polar : Measurable polar := by
  unfold polar; fun_prop

theorem polar_smul (hc : 0 < c) (hz : 0 < z.1) :
    polar (c • z) = ((polar z).1 - log c, (polar z).2) := by
  ext <;> simp [log_mul hc.ne' hz.ne', mul_div_mul_left _ _ hc.ne']
  ring

@[simp] theorem polar_radialPt (x : ℝ × ℝ) : polar (radialPt x) = x := by
  ext <;> simp [radialPt]

theorem radialPt_polar (hz : 0 < z.1) : radialPt (polar z) = z := by
  ext <;> simp [radialPt, exp_log hz]
  field_simp

theorem cone_cases (hz : z ∈ cone cell) :
    z = 0 ∨ ∃ x ∈ region, z = radialPt x := by
  rcases hz with h | h
  · exact Or.inl h
  · exact Or.inr ⟨_, polar_mem (.inr h), (radialPt_polar h.1).symm⟩

variable {f g : Heat}

@[simp] theorem energy_zero (f : Heat) : energy f 0 = 0 := by simp [energy]

@[simp] theorem energy_radialPt (f : Heat) (x : ℝ × ℝ) :
    energy f (radialPt x) = exp (-x.1) * f x := by simp [energy]

theorem heat_def (e : Heat) (x : ℝ × ℝ) : heat e x = exp x.1 * e (radialPt x) := rfl

@[simp] theorem heat_energy (f : Heat) : heat (energy f) = f := by
  ext x; simp [heat_def, exp_neg]

theorem energy_heat {e : Heat} (h0 : e 0 = 0) (hz : z ∈ cone cell) : energy (heat e) z = e z := by
  rcases cone_cases hz with rfl | ⟨x, _, rfl⟩ <;> simp [h0, heat_def, exp_neg]

theorem energy_smul (c : ℝ) (f : Heat) : energy (c • f) = c • energy f := by
  ext x; simp [energy]; ring

theorem energy_move (hc : 0 < c) (f : Heat) (hz : z ∈ cone cell) :
    c * energy (move (log c) f) z = energy f (c • z) := by
  rcases hz with rfl | h
  · simp
  simp only [energy, polar_smul hc h.1, Prod.smul_fst, smul_eq_mul, move]; ring

theorem energy_le (h : ∀ x ∈ region, f x ≤ g x) (hz : z ∈ cone cell) :
    energy f z ≤ energy g z :=
  mul_le_mul_of_nonneg_left (h _ (polar_mem hz)) (fst_nonneg hz)

theorem energy_le_iff :
    (∀ z ∈ cone cell, energy f z ≤ energy g z) ↔ (∀ x ∈ region, f x ≤ g x) := by
  refine ⟨fun h x hx => ?_, fun h _ => energy_le h⟩
  simpa only [energy_radialPt, mul_le_mul_iff_right₀ (exp_pos _)] using h _ (radialPt_mem hx)

theorem Profile.energy_nonneg (hf : Profile f) (hz : z ∈ cone cell) : 0 ≤ energy f z :=
  mul_nonneg (fst_nonneg hz) (hf.nonneg _ (polar_mem hz))

theorem energy_sup (f g : Heat) (hz : z ∈ cone cell) :
    energy (f ⊔ g) z = max (energy f z) (energy g z) :=
  mul_max_of_nonneg _ _ (fst_nonneg hz)

theorem energy_inf (f g : Heat) (hz : z ∈ cone cell) :
    energy (f ⊓ g) z = min (energy f z) (energy g z) :=
  mul_min_of_nonneg _ _ (fst_nonneg hz)

theorem energy_below (t : ℝ) (f : Heat) (hz : z ∈ cone cell) :
    energy (below t f) z = min (energy f z) (z.1 * t) :=
  mul_min_of_nonneg _ _ (fst_nonneg hz)

theorem energy_above (t : ℝ) (f : Heat) (hz : z ∈ cone cell) :
    energy (above t f) z = max (energy f z - z.1 * t) 0 := by
  simp [energy, above, mul_max_of_nonneg _ _ (fst_nonneg hz), mul_sub]

theorem energy_lose {k} (hk : 0 ≤ k) (f : Heat) (hz : z ∈ cone cell) :
    energy (lose k f) z = max (energy f z - k) 0 := by
  rcases cone_cases hz with rfl | ⟨x, _, rfl⟩
  · simp [hk]
  · simp only [energy_radialPt, lose, mul_max_of_nonneg _ _ (exp_pos _).le, mul_zero, mul_sub]
    rw [show exp (-x.1) * (k * exp x.1) = k by rw [exp_neg]; field_simp]

theorem energy_angles (S : Set ℝ) (f : Heat) (hz : z ∈ cone cell) :
    energy (angles S f) z = (cone S).indicator (energy f) z := by
  rcases hz with rfl | hz
  · simp
  · have hz0 : z ≠ 0 := by rintro rfl; exact lt_irrefl 0 hz.1
    classical
    simp [cone, hz0, hz.1, energy, angles, indicator, mul_ite]

theorem Cap.energy_bound {t} (h : Cap f t) (hz : z ∈ cone cell) : energy f z ≤ z.1 * t :=
  mul_le_mul_of_nonneg_left (h _ (polar_mem hz)) (fst_nonneg hz)

end OAI.NumberTheory.HeckeWeil.Win
