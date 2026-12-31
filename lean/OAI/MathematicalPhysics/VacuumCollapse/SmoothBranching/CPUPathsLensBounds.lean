module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPUPathsLensLike
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar

/-!
# Coercivity estimates for lenses

Derive chordal upper and lower bounds for the change in transverse gradient,
then Hessian and radial bounds. The main application is a sublevel-set
estimate in tracking propagation through the lens.

YY constants can be extremely poor in D.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions

open Ultra Ultra.Budget Param
open scoped FastInstances FastInstances.Normed
open CPU

namespace LensBounds
open scoped RealArith

/-! ## Chord estimates for a sum of powers -/

lemma chord (a b : ℝ) (n : ℕ) (hn : Even n) :
    |a|^n * (a-b)^2 ≤ 2 * ((a^(n+1) - b^(n+1)) * (a-b)) := by
  have h : 0 ≤ (a^2 - b^2) * (a^n - b^n) := by
    rw [← sq_abs a, ← sq_abs b, ← hn.pow_abs a, ← hn.pow_abs b]
    rcases le_total |a| |b| with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg _) h _))
        (sub_nonpos.mpr (pow_le_pow_left₀ (abs_nonneg _) h _))
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) h _))
        (sub_nonneg.mpr (pow_le_pow_left₀ (abs_nonneg _) h _))
  rw [hn.pow_abs, pow_succ a n, pow_succ b n]
  rarith [h, hn.pow_nonneg b * sq_nonneg (a-b)]

def axis : Fin 4 → V 2 := ![![1, 0], ![0, 1], ![1/2, 1/2], ![1/2, -1/2]]

lemma axis_norm (i) : ‖axis i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro j
  fin_cases i <;> fin_cases j <;> norm_num [axis, Real.norm_eq_abs]

lemma norm_V2 (x : V 2) : ‖x‖ = max |x 0| |x 1| := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact le_max_left ..
    · exact le_max_right ..
  · exact max_le (norm_le_pi_norm x 0) (norm_le_pi_norm x 1)

lemma dot_le (x y : V 2) : |x ⬝ᵥ y| ≤ 2 * ‖x‖ * ‖y‖ := by
  rw [dotProduct, Fin.sum_univ_two, mul_assoc, two_mul]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul (norm_le_pi_norm x 0) (norm_le_pi_norm y 0)
    (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul (norm_le_pi_norm x 1) (norm_le_pi_norm y 1)
      (abs_nonneg _) (norm_nonneg _))

lemma norm_sq_le (x : V 2) : ‖x‖^2 ≤ x ⬝ᵥ x := by
  rw [norm_V2, dotProduct, Fin.sum_univ_two]
  rcases le_total |x 0| |x 1| with h|h
  · rw [max_eq_right h, sq_abs]
    rarith [sq_nonneg (x 0)]
  · rw [max_eq_left h, sq_abs]
    rarith [sq_nonneg (x 1)]

lemma axis_dot (i) (x : V 2) : |axis i ⬝ᵥ x| ≤ 2 * ‖x‖ := by
  apply (dot_le ..).trans
  rarith [axis_norm i * norm_nonneg x]

lemma exists_axis (x y : V 2) :
    ∃ i, ‖x‖ ≤ 4 * |axis i ⬝ᵥ x| ∧ ‖y‖ ≤ 4 * |axis i ⬝ᵥ y| := by
  let P (i : Fin 4) (z : V 2) := ‖z‖ ≤ 4 * |axis i ⬝ᵥ z|
  have many (z : V 2) : P 0 z ∧ P 1 z ∨ (P 0 z ∨ P 1 z) ∧ P 2 z := by
    have h0 : P 0 z ↔ ‖z‖ ≤ 4 * |z 0| := by simp [P, axis, dotProduct, Fin.sum_univ_two]
    have h1 : P 1 z ↔ ‖z‖ ≤ 4 * |z 1| := by simp [P, axis, dotProduct, Fin.sum_univ_two]
    have h2 : axis 2 ⬝ᵥ z = (z 0 + z 1) / 2 := by
      rw [dotProduct, Fin.sum_univ_two]
      change 1/2 * _ + 1/2 * _ = _
      rarith
    rw [h0, h1]
    unfold P
    rw [h2, abs_div, abs_of_pos (by norm_num : (0:ℝ)<2), norm_V2]
    have big (a : ℝ) : |a| ≤ 4 * |a| := by rarith [abs_nonneg a]
    have diff (a b : ℝ) : |a| ≤ |a+b| + |b| := by
      simpa using abs_sub (a+b) b
    rcases le_total |z 0| |z 1| with g|g
    · rw [max_eq_right g]
      rcases le_total |z 1| (4 * |z 0|) with h|h
      · exact Or.inl ⟨h, big _⟩
      · refine Or.inr ⟨Or.inr (big _), ?_⟩
        rw [add_comm]
        rarith [h, diff (z 1) (z 0), abs_nonneg (z 1)]
    · rw [max_eq_left g]
      rcases le_total |z 0| (4 * |z 1|) with h|h
      · exact Or.inl ⟨big _, h⟩
      · refine Or.inr ⟨Or.inl (big _), ?_⟩
        rarith [h, diff (z 0) (z 1), abs_nonneg (z 0)]
  rcases many x with ⟨a, b⟩|⟨p, c⟩ <;> rcases many y with ⟨a', b'⟩|⟨p', c'⟩
  · exact ⟨_, a, a'⟩
  · exact p'.elim (fun h => ⟨_, a, h⟩) (fun h => ⟨_, b, h⟩)
  · exact p.elim (fun h => ⟨_, h, a'⟩) (fun h => ⟨_, h, b'⟩)
  · exact ⟨_, c, c'⟩

def baseGrad (d : ℕ) (y : V 2) :=
  ∑ i, (d * (axis i ⬝ᵥ y)^(d-1)) • axis i

lemma baseGrad_lower {d : ℕ} (hd : 2 ≤ d) (even : Even d) (x y : V 2) :
    ‖x‖^(d-2) * ‖x-y‖^2 ≤
      (32 * 4^(d-2)) * ((baseGrad d x - baseGrad d y) ⬝ᵥ (x-y)) := by
  let k := d-2
  have de : (1:ℝ) ≤ d := by exact_mod_cast show 1 ≤ d from Nat.le_trans (by decide) hd
  let S (i) := (d * (axis i ⬝ᵥ x)^(d-1) - d * (axis i ⬝ᵥ y)^(d-1)) *
    (axis i ⬝ᵥ (x-y))
  have term (i) : |axis i ⬝ᵥ x|^k * |axis i ⬝ᵥ (x-y)|^2 ≤ 2 * S i := by
    have hk : Even k := by
      rcases even with ⟨r, e⟩
      exact ⟨r-1, by dsimp [k]; omega⟩
    dsimp only [S]
    rw [sq_abs, dotProduct_sub, show d-1=k+1 by dsimp [k]; omega, ← mul_sub]
    have t := chord (axis i ⬝ᵥ x) (axis i ⬝ᵥ y) k hk
    have z := le_trans (a:=0) (by positivity) t
    rarith [t, de * z]
  have sum : (baseGrad d x - baseGrad d y) ⬝ᵥ (x-y) = ∑ i, S i := by
    simp only [baseGrad, ← Finset.sum_sub_distrib, ← sub_smul, sum_dotProduct,
      smul_dotProduct, smul_eq_mul, S]
  rw [sum]
  obtain ⟨i, hx, hz⟩ := exists_axis x (x-y)
  calc
    _ ≤ (4 * |axis i ⬝ᵥ x|)^k * (4 * |axis i ⬝ᵥ (x-y)|)^2 :=
      mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx k)
        (pow_le_pow_left₀ (norm_nonneg _) hz 2) (sq_nonneg _) (by positivity)
    _ ≤ (32 * 4^(d-2)) * S i := by
      rw [mul_pow]
      change _ ≤ (32 * 4^k) * S i
      rarith [(show (0:ℝ) ≤ 4^k by positivity) * term i]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.single_le_sum (f := S) _ (Finset.mem_univ i)
      intro j _
      have z : 0 ≤ 2 * S j := le_trans (by positivity) (term j)
      rarith [z]

lemma baseGrad_upper (d : ℕ) {x y : V 2} {R : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖baseGrad d x - baseGrad d y‖ ≤
      (8 * d * (↑d:ℝ) * 2^(d-2)) * (R^(d-2) * ‖x-y‖) := by
  have : 0 ≤ R := le_trans (norm_nonneg _) hx
  unfold baseGrad
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  have h (i) : |(axis i ⬝ᵥ x)^(d-1) - (axis i ⬝ᵥ y)^(d-1)| ≤
      2 * ‖x-y‖ * d * (2 * R)^(d-2) := by
    apply (abs_pow_sub_pow_le ..).trans
    rw [← dotProduct_sub, Nat.sub_sub]
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · exact mul_le_mul (axis_dot ..) (by exact_mod_cast Nat.sub_le d 1)
        (by positivity) (by positivity)
    · apply pow_le_pow_left₀ (by positivity)
      exact max_le ((axis_dot ..).trans (by rarith [hx]))
        ((axis_dot ..).trans (by rarith [hy]))
  calc
    _ ≤ ∑ _i : Fin 4, (↑d:ℝ) * (2 * ‖x-y‖ * d * (2 * R)^(d-2)) * 1 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sub_smul, ← mul_sub, norm_smul, Real.norm_eq_abs, abs_mul,
        Nat.abs_cast]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _))
        (axis_norm i) (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_pow]
      norm_num only [Nat.cast_ofNat]
      rarith

/-! ## Gradient formula -/

lemma base_sum (d : ℕ) (y : V 2) :
    focusBase d y = ∑ i, (axis i ⬝ᵥ y)^d := by
  simp [focusBase, axis, dotProduct, Fin.sum_univ_four, Fin.sum_univ_two]
  congr 2 <;> first | rarith | (congr 1; rarith)

lemma pd_pow (n : ℕ) (i : Fin 3) {p : Fin 3 → ℝ} {f : (Fin 3 → ℝ) → ℝ}
    (hf : DifferentiableAt ℝ f p) :
    pd i (fun q => f q ^ n) p = n * f p^(n-1) * pd i f p := by
  rw [pd, pd, fderiv_fun_pow n hf, smul_apply, nsmul_eq_mul,
    smul_eq_mul]

lemma pd_axis (a : V 2) (i : Fin 2) (p : V 3) :
    pd i.succ (fun p : V 3 => a ⬝ᵥ sp p) p = a i := by
  change pd _ (fun p => ∑ j : Fin 2, a j * p j.succ) p = _
  rw [pd_fun_sum (by intro; intros; fun_prop)]
  simp (disch := fun_prop) only [pd_fun_mul, pd_proj, pd_const, zero_mul, zero_add,
    Fin.succ_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma pd_base (d : ℕ) (i : Fin 2) (p : V 3) :
    pd i.succ (fun p : V 3 => focusBase d (sp p)) p = baseGrad d (sp p) i := by
  have ha (a : V 2) : DifferentiableAt ℝ (fun p : V 3 => a ⬝ᵥ sp p) p := by
    unfold dotProduct sp
    fun_prop
  simp only [base_sum, baseGrad, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [pd_fun_sum (by intro i _; exact (ha _).pow _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [pd_pow _ _ (ha _), pd_axis]

def spring (f : Focus) (u : ℝ) := u ^ (2*f.m) + f.defocus

lemma grad_poly (f : Focus) (p : V 3) :
    gradY f.poly p = baseGrad f.D (sp p) +
      (2 * (spring f (p 0) + f.quad)) • sp p + Pi.single 0 f.lin := by
  funext i
  change pd i.succ (fun p : V 3 =>
    focusBase f.D (sp p) + ((p 0 ^ (2*f.m) + f.defocus + f.quad) *
      (p (Fin.succ 0)^2 + p (Fin.succ 1)^2) + f.lin * p (Fin.succ 0)) +
      (f.shift + f.dil * p 0)) p = _
  have hb : DifferentiableAt ℝ (fun p : V 3 => focusBase f.D (sp p)) p := by
    dsimp only [focusBase, sp]
    fun_prop
  have hp (j : Fin 3) (n : ℕ) :
      pd i.succ (fun q => q j ^ n) p = n * p j^(n-1) * (if j=i.succ then 1 else 0) := by
    rw [pd_pow _ _ (f := fun q => q j) (by fun_prop), pd_proj]
  simp (disch := fun_prop) only [pd_fun_add, pd_fun_mul, pd_base, hp,
    pd_proj, pd_const, Pi.add_apply, Pi.single_apply, Pi.smul_apply, smul_eq_mul,
    spring]
  fin_cases i <;> simp +decide [sp] <;> rarith

/-! ## High-order remainder -/

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Flat (j : ℕ) (r M : ℝ) (g : E → F) : Prop where
  zero : jnorm j g 0 ≤ 0
  at_pt : ∀ x, ‖x‖ ≤ r → ContDiffAt ℝ j g x ∧ jnorm j g x ≤ M

namespace Flat

variable {j : ℕ} {r M : ℝ} {g : E → F}

protected lemma fderiv (h : Flat (j+1) r M g) : Flat j r M (fderiv ℝ g) :=
  ⟨le_trans jnorm_fderiv_le h.zero, fun x hx =>
    ⟨(h.at_pt x hx).1.fderiv_right (Nat.cast_succ _).ge,
      le_trans jnorm_fderiv_le (h.at_pt x hx).2⟩⟩

lemma diff (h : Flat (j+1) r M g) {x} (hx : ‖x‖ ≤ r) :
    DifferentiableAt ℝ g x :=
  (h.at_pt x hx).1.differentiableAt (by exact_mod_cast Nat.succ_ne_zero j)

lemma lip {t C : ℝ} (h : Flat (j+1) r M g) (ht : t ≤ r)
    (hder : ∀ z, ‖z‖ ≤ t → ‖fderiv ℝ g z‖ ≤ C)
    {x y} (hx : ‖x‖ ≤ t) (hy : ‖y‖ ≤ t) :
    ‖g x - g y‖ ≤ C * ‖x-y‖ := by
  have cv : Convex ℝ {x : E | ‖x‖ ≤ t} := by simpa [Metric.closedBall] using
    (convex_closedBall (0:E) t)
  exact cv.norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => h.diff (le_trans hz ht)) hder hy hx

lemma bound (h : Flat j r M g) {t : ℝ} (ht : t ≤ r)
    (x) (hx : ‖x‖ ≤ t) : ‖g x‖ ≤ M * t^j := by
  have tn := (norm_nonneg _).trans hx
  have mn := (jnorm_nonneg ..).trans (h.at_pt x (hx.trans ht)).2
  induction j generalizing x F with
  | zero =>
      rw [pow_zero, mul_one]
      exact (norm_le_jnorm ..).trans (h.at_pt x (hx.trans ht)).2
  | succ j ih =>
      have gz : g 0 = 0 := norm_le_zero_iff.mp ((norm_le_jnorm ..).trans h.zero)
      have b := h.lip ht (ih h.fderiv) hx (show ‖(0:E)‖ ≤ t by simpa)
      rw [gz, sub_zero, sub_zero] at b
      rw [pow_succ, ← mul_assoc]
      exact b.trans (mul_le_mul_of_nonneg_left hx (by positivity))

lemma lip_D (h : Flat (j+1+1) r M g) {t : ℝ} (ht : t ≤ r)
    {x y} (hx : ‖x‖ ≤ t) (hy : ‖y‖ ≤ t) :
    ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ M * t^j * ‖x-y‖ :=
  h.fderiv.lip ht (h.fderiv.fderiv.bound ht) hx hy

end Flat

lemma grad_le (Ψ : V 3 → ℝ) (p : V 3) :
    ‖gradY Ψ p‖ ≤ ‖fderiv ℝ Ψ p‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  apply ((fderiv ℝ Ψ p).le_opNorm _).trans
  rw [Pi.norm_single, norm_one, mul_one]

lemma grad_sub_le (Ψ : V 3 → ℝ) (p q : V 3) :
    ‖gradY Ψ p - gradY Ψ q‖ ≤ ‖fderiv ℝ Ψ p - fderiv ℝ Ψ q‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro i
  let L := fderiv ℝ Ψ p - fderiv ℝ Ψ q
  apply (L.le_opNorm (Pi.single i.succ 1)).trans
  rw [Pi.norm_single, norm_one, mul_one]

/-! ## Combining the errors -/

def poor (d : ℕ) : ℝ := 32 * 4^(d-2) + 8 * d * d * 2^(d-2) + 1

lemma poor_lo (d : ℕ) : 32 * 4^(d-2) ≤ poor d :=
  (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right zero_le_one)
lemma poor_hi (d : ℕ) : (8:ℝ) * d * d * 2^(d-2) ≤ poor d :=
  (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right zero_le_one)
lemma poor_one (d : ℕ) : 1 ≤ poor d :=
  le_add_of_nonneg_left (by positivity)

/-- Shifted gradient polynomial, omitting small tilt terms. -/
def core (f : Focus) (u : ℝ) (x : V 2) :=
  baseGrad f.D x + (2 * spring f u) • x

variable {f : Focus}

lemma hard_tx (f : Focus) (u : ℝ) (x : V 2) :
    f.hard (tx u x) = ‖x‖^(f.D-2) + spring f u := by
  unfold Focus.hard spring
  rw [tx_zero, sp_tx, add_assoc, (even_two_mul f.m).pow_abs]

lemma hard_nonneg (h : 0 ≤ f.defocus) (p) : 0 ≤ f.hard p := by
  unfold Focus.hard
  positivity

lemma hard_mono {u : ℝ} {x y : V 2} (hxy : ‖x‖ ≤ ‖y‖) :
    f.hard (tx u x) ≤ f.hard (tx u y) := by
  rw [hard_tx, hard_tx]
  gcongr

lemma spring_nonneg (h : 0 ≤ f.defocus) (u) : 0 ≤ spring f u :=
  add_nonneg ((even_two_mul f.m).pow_nonneg _) h

lemma core_lower (hd : 2 ≤ f.D) (even : Even f.D) (h : 0 ≤ f.defocus)
    (u : ℝ) (x y : V 2) :
    f.hard (tx u x) * ‖x-y‖ ≤
      2 * poor f.D * ‖core f u x - core f u y‖ := by
  rcases eq_or_ne x y with rfl|hxy
  · simp
  have s := spring_nonneg h u
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  let c : ℝ := 32 * 4^(f.D-2)
  have c₁ : 1 ≤ c := one_le_mul_of_one_le_of_one_le (by norm_num)
    (one_le_pow₀ (by norm_num))
  have c₀ := zero_le_one.trans c₁
  calc
    _ ≤ c * ((core f u x - core f u y) ⬝ᵥ (x-y)) := by
      rw [hard_tx, core, core, add_sub_add_comm, ← smul_sub, add_dotProduct,
        smul_dotProduct, smul_eq_mul]
      have b : _ ≤ c * _ := baseGrad_lower hd even x y
      rarith [b, c₀ * s * norm_sq_le (x-y), c₁ * s * sq_nonneg ‖x-y‖,
        s * sq_nonneg ‖x-y‖]
    _ ≤ c * (2 * ‖core f u x - core f u y‖ * ‖x-y‖) :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (dot_le ..)) c₀
    _ ≤ _ := by
      have c₂ : c ≤ poor f.D := poor_lo _
      rarith [c₂ * norm_nonneg (core f u x - core f u y) * norm_nonneg (x-y)]

lemma core_upper (h : 0 ≤ f.defocus) (u : ℝ) {x y : V 2} (hy : ‖y‖ ≤ ‖x‖) :
    ‖core f u x - core f u y‖ ≤
      2 * poor f.D * (f.hard (tx u x) * ‖x-y‖) := by
  have p₁ := poor_one f.D
  have p₀ := zero_le_one.trans p₁
  have s := spring_nonneg h u
  rw [core, core, add_sub_add_comm, ← smul_sub]
  apply (norm_add_le ..).trans
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), hard_tx]
  have m := pow_nonneg (norm_nonneg x) (f.D - 2)
  have n := norm_nonneg (x-y)
  rarith [baseGrad_upper f.D le_rfl hy, poor_hi f.D * m * n, p₀ * m * n, p₁ * s * n]

structure Ready (f : Focus) (Ψ : V 3 → ℝ) (r M : ℝ) (j : ℕ) : Prop where
  degree : 2 ≤ f.D
  even : Even f.D
  gap : f.D + 1 ≤ j
  gap' : 2 * f.m + 3 ≤ j
  good : 0 ≤ f.defocus
  cd : ∀ p, ‖p‖ ≤ r → ContDiffAt ℝ j Ψ p
  flat : Flat j r M (Ψ - f.poly)
  radius : r ≤ 1
  nonneg : 0 ≤ M
  small : 4 * poor f.D * M * r ≤ 1

variable {Ψ : V 3 → ℝ} {r M : ℝ} {j : ℕ}

lemma Ready.norm_pow_le (h : Ready f Ψ r M j) {u : ℝ} {x : V 2}
    (hx : ‖tx u x‖ ≤ r) :
    ‖tx u x‖^(j-2) ≤ r * f.hard (tx u x) := by
  have hd := h.degree
  have hj := h.gap
  have hm := h.gap'
  rw [show j-2 = 1 + (j-3) by omega, pow_add, pow_one]
  refine mul_le_mul hx ?_ (by positivity) ((norm_nonneg _).trans hx)
  unfold Focus.hard
  rw [sp_tx, tx_zero]
  refine le_trans ?_ (le_add_of_nonneg_right h.good)
  have le := hx.trans h.radius
  rw [norm_tx, Real.norm_eq_abs] at le ⊢
  rcases le_total |u| ‖x‖ with e|e
  · rw [max_eq_right e] at le ⊢
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact pow_le_pow_of_le_one (by positivity) le (by omega)
  · rw [max_eq_left e] at le ⊢
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    exact pow_le_pow_of_le_one (by positivity) le (by omega)

lemma poly_diff (f : Focus) : Differentiable ℝ f.poly := by
  unfold Focus.poly focusBase rad2
  fun_prop

lemma Ready.grad_tx (h : Ready f Ψ r M j)
    {u} {x : V 2} (hx : ‖tx u x‖ ≤ r) :
    gradY Ψ (tx u x) =
      core f u x + (2*f.quad) • x + Pi.single 0 f.lin + gradY (Ψ - f.poly) (tx u x) := by
  let p := tx u x
  have hj : j ≠ 0 := by have := h.gap; omega
  have e : gradY Ψ p = gradY f.poly p + gradY (Ψ - f.poly) p := by
    funext i
    change pd i.succ Ψ p = pd i.succ f.poly p + pd i.succ (Ψ - f.poly) p
    rw [pd_sub ((h.cd p hx).differentiableAt (by exact_mod_cast hj)) (poly_diff _ p)]
    rarith
  rw [e, grad_poly]
  dsimp only [p]
  rw [tx_zero, sp_tx, mul_add, add_smul, ← add_assoc]
  rfl

/-- Two-sided estimate; additive error small Hessian. -/
def Tight (K H Q z g : ℝ) : Prop :=
  g ≤ K * ((H + Q) * z) ∧ H * z ≤ K * (g + Q * z)

lemma tight_of_main {P H Q z w g E : ℝ} (hp : 1 ≤ P) (hh : 0 ≤ H)
    (hq : 0 ≤ Q) (hz : 0 ≤ z) (hg : 0 ≤ g)
    (heu : 0 ≤ E) (hsmall : 4 * P * E ≤ 1)
    (hwu : w ≤ 2 * P * (H * z)) (hwl : H * z ≤ 2 * P * w)
    (err : |g-w| ≤ 2 * Q * z + E * (H * z)) :
    Tight (8*P) H Q z g := by
  obtain ⟨l, u⟩ := abs_le.mp err
  have p₀ := zero_le_one.trans hp
  have e : E ≤ P := by rarith [hp, hp * heu, hsmall]
  constructor
  · rarith [hwu, u, hp * hq * hz, e * hh * hz, p₀ * hh * hz, p₀ * hq * hz]
  · rarith [hwl, p₀ * l, hsmall * hh * hz, p₀ * hg]

lemma Ready.tight_core (h : Ready f Ψ r M j)
    {u} {x y : V 2} (hx : ‖tx u x‖ ≤ r) (hy : ‖y‖ ≤ ‖x‖) :
    Tight (8 * poor f.D) (f.hard (tx u x)) |f.quad| ‖x-y‖
      ‖gradY Ψ (tx u x) - gradY Ψ (tx u y)‖ := by
  have lxy : ‖tx u y‖ ≤ ‖tx u x‖ := by
    rw [norm_tx, norm_tx]
    gcongr
  have hs := h.small
  rw [mul_assoc _ M] at hs
  refine tight_of_main (poor_one _) (hard_nonneg h.good _) (abs_nonneg _)
    (norm_nonneg _) (norm_nonneg _)
    (mul_nonneg h.nonneg ((norm_nonneg _).trans hx)) hs
    (core_upper h.good u hy) (core_lower h.degree h.even h.good u x y) ?_
  apply (abs_norm_sub_norm_le ..).trans
  rw [h.grad_tx hx, h.grad_tx (lxy.trans hx), add_sub_add_comm,
    add_sub_add_right_eq_sub, add_sub_add_comm, ← smul_sub, add_assoc,
    add_sub_cancel_left]
  apply (norm_add_le ..).trans
  apply add_le_add
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  · apply (grad_sub_le ..).trans
    have hf : Flat (j-2+1+1) r M (Ψ - f.poly) := by
      have := h.gap'
      rw [show j-2+1+1=j by omega]
      exact h.flat
    apply (hf.lip_D hx le_rfl lxy).trans
    rw [← tx_sub, sub_self, norm_tx 0, norm_zero, max_eq_right (norm_nonneg _)]
    rarith [h.nonneg * h.norm_pow_le hx * norm_nonneg (x-y)]

lemma Ready.tight (h : Ready f Ψ r M j)
    {u} {x y : V 2} (hx : ‖tx u x‖ ≤ r) (hy : ‖tx u y‖ ≤ r) :
    Tight (8 * poor f.D) (max (f.hard (tx u x)) (f.hard (tx u y)))
      |f.quad| ‖x-y‖ ‖gradY Ψ (tx u x) - gradY Ψ (tx u y)‖ := by
  rcases le_total ‖y‖ ‖x‖ with e|e
  · rw [max_eq_left (hard_mono e)]
    exact h.tight_core hx e
  · rw [max_eq_right (hard_mono e), norm_sub_rev x, norm_sub_rev (gradY Ψ (tx u x))]
    exact h.tight_core hy e

open _root_.Filter Topology

lemma Tight.scale {K H Q z g t} (h : Tight K H Q z g) (ht : 0 ≤ t) :
    Tight K H Q (t*z) (t*g) := by
  constructor
  · rarith [ht * h.1]
  · rarith [ht * h.2]

lemma tight_limit {K H Q z g} {a b : ℝ → ℝ} {l : Filter ℝ} [l.NeBot]
    (ha : Tendsto a l (𝓝 H)) (hb : Tendsto b l (𝓝 g))
    (h : ∀ᶠ t in l, Tight K (a t) Q z (b t)) :
    Tight K H Q z g :=
  ⟨le_of_tendsto_of_tendsto hb (((ha.add_const Q).mul_const z).const_mul K) (h.mono fun _ e => e.1),
    le_of_tendsto_of_tendsto (ha.mul_const z) ((hb.add_const _).const_mul K) (h.mono fun _ e => e.2)⟩

lemma Ready.tight_deriv (h : Ready f Ψ r M j)
    {u} {x : V 2} (hx : ‖tx u x‖ < r) (v : V 2) :
    Tight (8 * poor f.D) (f.hard (tx u x)) |f.quad| ‖v‖
      ‖fderiv ℝ (gradY Ψ) (tx u x) (tx 0 v)‖ := by
  let p := tx u x
  let q (t : ℝ) := p + t⁻¹ • tx 0 v
  have hj : (1 + 1 : WithTop ℕ∞) ≤ j := by
    have := h.gap'
    exact_mod_cast show 1+1 ≤ j by omega
  have hd : DifferentiableAt ℝ (gradY Ψ) p := differentiableAt_pi.mpr fun i =>
    ((h.cd _ hx.le).pd i.succ hj).differentiableAt one_ne_zero
  have hq : Tendsto q atTop (𝓝 p) := by
    simpa using ((tendsto_inv_atTop_zero (𝕜 := ℝ)).smul_const (tx 0 v)).const_add p
  have ch : Continuous (f.hard) := by
    unfold Focus.hard sp
    fun_prop
  have ha := ((ch.tendsto p).comp hq).max
    (tendsto_const_nhds (x := f.hard p) (f := atTop (α := ℝ)))
  rw [max_self] at ha
  have hb := (hd.hasFDerivAt.lim (tx 0 v) (c := fun t => t)
    (show Tendsto _ atTop atTop from tendsto_atTop_mono
      (fun t : ℝ => le_abs_self t) tendsto_id)).norm
  apply tight_limit ha hb
  filter_upwards [eventually_gt_atTop 0, hq.norm.eventually (gt_mem_nhds hx)]
    with t ht hqt
  have eq : q t = tx u (x + t⁻¹ • v) := by
    unfold q p
    rw [← tx_smul, ← tx_add, mul_zero, add_zero]
  change Tight _ (max (f.hard (q t)) (f.hard p)) _ _
    ‖t • (gradY Ψ (q t) - gradY Ψ p)‖
  rw [eq] at hqt ⊢
  have htight := (h.tight hqt.le hx.le).scale ht.le
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht,
    mul_inv_cancel_left₀ ht.ne'] at htight
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  exact htight

lemma baseGrad_zero {d : ℕ} (hd : 2 ≤ d) : baseGrad d 0 = 0 := by
  simp [baseGrad, show d-1 ≠ 0 by omega]

lemma Ready.grad_zero (h : Ready f Ψ r M j) {u} (hu : |u| ≤ r) :
    ‖gradY Ψ (tx u 0)‖ ≤ |f.lin| + M * |u|^(j-1) := by
  have ex : ‖tx u (0 : V 2)‖ = |u| := by
    rw [norm_tx, norm_zero, Real.norm_eq_abs, max_eq_left (abs_nonneg _)]
  rw [h.grad_tx (by rwa [ex]), core, baseGrad_zero h.degree]
  simp only [smul_zero, add_zero, zero_add]
  apply (norm_add_le ..).trans
  rw [Pi.norm_single, Real.norm_eq_abs]
  apply add_le_add le_rfl
  have hf : Flat (j-1+1) r M (Ψ - f.poly) := by
    have := h.gap'
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j)]
    exact h.flat
  exact (grad_le ..).trans (hf.fderiv.bound hu _ ex.le)

end LensBounds

namespace CPU
open scoped Ultra.UPar

/-! ## Estimates at level YY -/

open LensBounds

variable {f : Hy Focus}

private lemma compactJet {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} {n : Hy ℕ} {g : Hy (E → F)} {x : Hy E}
    (hn : Std k n) (hs : Std k g) (hg : Ev (ContDiff ℝ n g))
    (hx : ‖x‖ ≲[level k] 1) :
    JetAt (level k) n 1 g x := by
  obtain ⟨r, hr, hxr⟩ := (bound_one _).mp hx
  have hm : Std k (fun (M : ℝ) => ∀ y ∈ Metric.closedBall 0 r, jnorm n g y ≤ M) := by
    ustd [hr, hn, hs]
  obtain ⟨M, hM, h⟩ := hm.ev_exists.mp (hg.mono fun hi => by
    obtain ⟨M, hm⟩ := (isCompact_closedBall (0:E) r).bddAbove_image
      hi.continuous_jnorm.continuousOn
    exact ⟨M, fun y hy => hm ⟨y, hy, rfl⟩⟩)
  apply JetAt.of_bound hM.level_bound
  filter_upwards [hg, h, hxr] with i hi h hx
  rw [abs_of_nonneg (norm_nonneg _)] at hx
  exact ⟨hi.contDiffAt, h _ (by simpa)⟩

private lemma degreeStd : Std YY D :=
  ((std_giant (k:=1130) (by decide)).mono (show 1130 ≤ YY by decide)).map (2 * ·)

private lemma jetStd : Std YY J :=
  (std_giant (k:=1800) (by decide)).mono (by decide)

variable [Scale]

namespace ShapeOK

variable (h : ShapeOK f)
include h

lemma stdD : Std YY f.D :=
  degreeStd.congr (h.degree.mono fun e => e.symm)

lemma stdM : Std YY f.m :=
  degreeStd.of_le (h.two_mul_le.mono fun e => le_trans (Nat.le_mul_of_pos_left _ (by decide)) e)

lemma hard_nonneg (p : Hy (V 3)) :
    Ev (0 ≤ f.hard p) :=
  h.defocus_nonneg.mono fun e => LensBounds.hard_nonneg e _

lemma poly (ok : Scale.Ok) {p : Hy (V 3)} (hp : ‖p‖ ≲[level YY] 1) :
    JetAt (level YY) J 1 f.poly p := by
  have hpow (a : Hy ℝ) (ha : Ev (0 ≤ a)) : hh ^ a ≲[level YY] 1 := by
    apply Budget.Bound.of_le ((ok.rpow_pos a).mono fun e => e.le)
    filter_upwards [ha, ok.pos, ok.lt_one] with i ha h0 h1
    exact Real.rpow_le_one h0.le h1.le ha
  let v : Hy (V 5) := ![f.shift, f.dil, f.defocus, f.lin, f.quad]
  have hv : JetAt (level YY) J 1 (fun _ : V 3 => v) p := by
    apply JetAt.pi
    intro i
    apply JetAt.const
    simp only [Real.norm_eq_abs]
    apply Budget.Bound.abs
    fin_cases i
    · exact h.shift.bound
    · exact h.dil.bound
    · exact h.defocus.bound
    · exact h.lin.trans (hpow _ (by upar))
    · exact h.quad.trans (hpow _ (by upar))
  let g : Hy ((V 5 × V 3) → ℝ) := fun z =>
    Focus.poly ⟨f.D, f.m, z.1 0, z.1 1, z.1 2, z.1 3, z.1 4⟩ z.2
  have gs : Std YY g := by
    unfold g
    ustd [h.stdD, h.stdM]
  have hin := hv.prodMk (JetAt.id hp)
  have gc : Ev (ContDiff ℝ J g) := .of_forall (by
    dsimp only [g, Focus.poly, focusBase, rad2]
    fun_prop)
  exact hin.comp_left (compactJet jetStd gs gc hin.val) (level_pow jetStd)

end ShapeOK

/-- A patch (any sufficiently small fixed radius) for all coordinate estimates. -/
structure LensPatch (f : Hy Focus) (Ψ : Hy (V 3 → ℝ)) (r : Hy ℝ) : Prop where
  ok : Scale.Ok
  shape : ShapeOK f
  jets : ∀ p : Hy (V 3), Ev (‖p‖ < r) → JetAt (level YY) J 1 Ψ p
  ready : ∃ M : Hy ℝ, Std YY M ∧ Ev (Ready f Ψ r M J)

variable {Ψ : Hy (V 3 → ℝ)} {r : Hy ℝ}

lemma LensLike.patch (h : LensLike f Ψ) (s : ShapeOK f) (ok : Scale.Ok) :
    ∃ r : Hy ℝ, Std YY r ∧ Ev (0 < r) ∧ LensPatch f Ψ r := by
  obtain ⟨a, sa, pa, ha⟩ := h.near
  have he (p : Hy (V 3)) (hp : Ev (‖p‖ ≤ a)) :
      JetAt (level YY) J 1 (Ψ - f.poly) p :=
    (ha p hp).sub (s.poly ok (.trans (.of_le (.of_forall (norm_nonneg _)) hp) sa.level_bound))
  obtain ⟨C, hC, pC, e⟩ := jetAt_uniform (level YY) (‖·‖ ≤ a) (fun _ => J) (fun _ => 1)
    (fun _ => Ψ - f.poly) id he
  obtain ⟨M, sm, hm⟩ := (bound_one _).mp hC
  have m : Ev (0 < M ∧ C ≤ M) := by
    filter_upwards [hm, pC] with i hm pc
    rw [abs_of_pos pc] at hm
    exact ⟨pc.trans_le hm, hm⟩
  let K : Hy ℝ := 4 * poor f.D * M
  have sk : Std YY K := by unfold K; ustd [s.stdD, sm]
  have pk : Ev (0 < K) := by
    filter_upwards [m] with i h
    exact mul_pos (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (poor_one _))) h.1
  let r : Hy ℝ := min (min a 1) K⁻¹
  have le : Ev (r ≤ a) := .of_forall (le_trans (min_le_left ..) (min_le_left ..))
  refine ⟨r, by unfold r; ustd [sa, sk], ?_, ok, s, ?_, M, sm, ?_⟩
  · filter_upwards [pa, pk] with i pa pk using lt_min (lt_min pa one_pos) (inv_pos.mpr pk)
  · intro p hp
    apply ha
    filter_upwards [hp, le] with i hp le using hp.le.trans le
  have dj : Ev (2 ≤ D ∧ D + 3 ≤ J) := by
    apply ev_and.mpr
    constructor <;> upar
  have hcd : Ev (∀ p, ‖p‖ ≤ a → ContDiffAt ℝ J Ψ p) :=
    ev_forall.mpr fun p => ev_imp.mpr fun hp => (ha p hp).cd
  filter_upwards [s.degree, s.two_mul_le, s.defocus_nonneg, dj, hcd,
    h.at_zero, e, m, pk, le] with i d mh good dj cd z e m pk le
  rw [← d] at mh dj
  constructor
  · exact dj.1
  · rw [d]; exact even_two_mul _
  · exact le_trans (Nat.add_le_add_left (by decide) _) dj.2
  · exact le_trans (Nat.add_le_add_right mh _) dj.2
  · exact good
  · exact fun p hp => cd p (hp.trans le)
  · refine ⟨z.le, fun p hp => ?_⟩
    obtain ⟨g, b⟩ := e p (hp.trans le)
    rw [abs_one, mul_one] at b
    exact ⟨g, b.trans m.2⟩
  · exact le_trans (min_le_left ..) (min_le_right ..)
  · exact m.1.le
  · change K * r ≤ 1
    rw [← le_inv_mul_iff₀ pk, mul_one]
    exact min_le_right ..

namespace LensPatch
open scoped Ultra.Grow

variable (h : LensPatch f Ψ r)
include h

lemma mismatch {p : Hy (V 3)} (hp : Ev (‖p‖ < r)) :
    Ψ p - f.poly p ≲[level YY] ‖p‖ ^ J := by
  obtain ⟨M, sm, hm⟩ := h.ready
  have b : Ev (|Ψ p - f.poly p| ≤ M * ‖p‖^J) := by
    filter_upwards [hp, hm] with i hp hm
    exact hm.flat.bound hp.le p le_rfl
  ugrow [b, sm.level_bound]

lemma mismatch_deriv {p : Hy (V 3)} (hp : Ev (‖p‖ < r)) :
    ‖fderiv ℝ Ψ p - fderiv ℝ f.poly p‖ ≲[level YY] ‖p‖ ^ (J-1) := by
  obtain ⟨M, sm, hm⟩ := h.ready
  have b : Ev (‖fderiv ℝ Ψ p - fderiv ℝ f.poly p‖ ≤ M * ‖p‖^(J-1)) := by
    filter_upwards [hp, hm] with i hp hm
    have j1 : 1 ≤ J := le_trans (by exact Nat.succ_pos _) hm.gap
    have hj : J ≠ 0 := Nat.ne_of_gt j1
    have flat : Flat (J-1+1) r M (Ψ - f.poly) := by
      rw [Nat.sub_add_cancel j1]
      exact hm.flat
    rw [← fderiv_sub ((hm.cd _ hp.le).differentiableAt (by exact_mod_cast hj)) (poly_diff f p)]
    exact flat.fderiv.bound hp.le p le_rfl
  ugrow [b, sm.level_bound]

lemma grad_axis {u : Hy ℝ} (hu : Ev (|u| < r)) :
    ‖gradY Ψ (tx u 0)‖ ≲[level YY] hh ^ (1 - ι) + |u| ^ (J-1) := by
  obtain ⟨M, sm, hm⟩ := h.ready
  have b : Ev (‖gradY Ψ (tx u 0)‖ ≤ |f.lin| + M * |u|^(J-1)) := by
    filter_upwards [hu, hm] with i hu hm using hm.grad_zero hu.le
  have w : Ev (0 ≤ |u|^(J-1)) := .of_forall (pow_nonneg (abs_nonneg _) _)
  ugrow [b, sm.level_bound, h.shape.lin, h.ok.rpow_pos (1-ι), w]

private lemma both {H z g : Hy ℝ}
    (hn : Ev (0 ≤ H ∧ 0 ≤ z ∧ 0 ≤ g))
    (ht : Ev (Tight (8 * poor f.D) H |f.quad| z g)) :
    g ≲[level YY] (H + hh ^ (1 - 2 * ι)) * z ∧
      H * z ≲[level YY] g + hh ^ (1 - 2 * ι) * z := by
  have c : Std YY (8 * poor f.D) := by ustd [h.shape.stdD]
  unfold Tight at ht
  obtain ⟨u, l⟩ := ev_and.mp ht
  obtain ⟨p, q⟩ := ev_and.mp hn
  obtain ⟨v, w⟩ := ev_and.mp q
  constructor
  · ugrow [u, w, p, c.level_bound, h.shape.quad, h.ok.rpow_pos (1-2*ι)]
  · ugrow [l, p, v, w, c.level_bound, h.shape.quad, h.ok.rpow_pos (1-2*ι)]

variable {u : Hy ℝ} {x y : Hy (V 2)}

/-- Both chord estimates. When the hardness dominates the threshold,
the last term can be absorbed. -/
lemma pair (hx : Ev (‖tx u x‖ < r)) (hy : Ev (‖tx u y‖ < r)) :
    ‖gradY Ψ (tx u x) - gradY Ψ (tx u y)‖ ≲[level YY]
        (max (f.hard (tx u x)) (f.hard (tx u y)) + hh ^ (1 - 2 * ι)) * ‖x-y‖ ∧
      max (f.hard (tx u x)) (f.hard (tx u y)) * ‖x-y‖ ≲[level YY]
        ‖gradY Ψ (tx u x) - gradY Ψ (tx u y)‖ + hh ^ (1 - 2 * ι) * ‖x-y‖ := by
  apply both h
  · filter_upwards [h.shape.hard_nonneg (tx u x)] with i hi
    exact ⟨hi.trans (le_max_left ..), norm_nonneg _, norm_nonneg _⟩
  obtain ⟨_,_, hm⟩ := h.ready
  filter_upwards [hm, hx, hy] with i hm hx hy using hm.tight hx.le hy.le

lemma hessian {p : Hy (V 3)} (hp : Ev (‖p‖ < r)) (v : Hy (V 2)) :
    ‖fderiv ℝ (gradY Ψ) p (tx 0 v)‖ ≲[level YY]
        (f.hard p + hh ^ (1 - 2 * ι)) * ‖v‖ ∧
      f.hard p * ‖v‖ ≲[level YY]
        ‖fderiv ℝ (gradY Ψ) p (tx 0 v)‖ + hh ^ (1 - 2 * ι) * ‖v‖ := by
  apply both h
  · exact (h.shape.hard_nonneg p).mono fun hi => ⟨hi, norm_nonneg _, norm_nonneg _⟩
  obtain ⟨_,_, hm⟩ := h.ready
  filter_upwards [hm, hp] with i hm hp
  rw [← tx_sp p] at hp ⊢
  exact hm.tight_deriv hp v

lemma radial (hx : Ev (‖tx u x‖ < r)) :
    f.hard (tx u x) * ‖x‖ ≲[level YY]
      ‖gradY Ψ (tx u x)‖ + (hh ^ (1 - ι) + |u| ^ (J-1)) +
        hh ^ (1 - 2 * ι) * ‖x‖ := by
  have hu : Ev (|u| < r) := by
    filter_upwards [hx] with i hx
    rw [norm_tx, Real.norm_eq_abs, max_lt_iff] at hx
    exact hx.1
  have h0 : Ev (‖tx u (0 : V 2)‖ < r) := by
    filter_upwards [hu] with i hu
    rwa [norm_tx, Real.norm_eq_abs, norm_zero, max_eq_left (abs_nonneg _)]
  have em : Ev (max (f.hard (tx u x)) (f.hard (tx u 0)) = f.hard (tx u x)) :=
    .of_forall (max_eq_left (hard_mono (by simp)))
  have l := (h.pair hx h0).2
  simp only [sub_zero] at l
  have d : Ev (‖gradY Ψ (tx u x) - gradY Ψ (tx u 0)‖ ≤
      ‖gradY Ψ (tx u x)‖ + ‖gradY Ψ (tx u 0)‖) :=
    .of_forall (norm_sub_le ..)
  have w : Ev (0 ≤ |u|^(J-1)) := .of_forall (pow_nonneg (abs_nonneg _) _)
  ugrow [l, d, em, w, h.ok.pos, h.grad_axis hu]

end LensPatch
end CPU

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
