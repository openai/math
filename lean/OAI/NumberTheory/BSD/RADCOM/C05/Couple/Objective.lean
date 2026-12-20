module
public import OAI.NumberTheory.BSD.RADCOM.C05.Couple.Profile

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Couple.Round

variable (r : Round)

/-- Weight on linear part, slightly larger than number of tests. -/
def weight : ℝ := r.tests.card + 1

theorem weight_pos : 0 < r.weight := by unfold weight; positivity

/-- Objective at score J and profile h. S is the fixed score weight. -/
def obj (S J : ℝ) (h : ℚ → ℝ) : ℝ :=
  r.weight * (S*J - gap h r.stress - 2) + ∑ t ∈ r.tests, (h t)^2

variable {S J : ℝ} {h : ℚ → ℝ}

/-- Sufficient condition for nonnegative objective. -/
theorem obj_nonneg (h₀ : gap h r.stress + 2 ≤ S*J) : 0 ≤ r.obj S J h :=
  add_nonneg
    (mul_nonneg r.weight_pos.le (by linarith only [h₀]))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem obj_le (hp : Profile h) :
    r.obj S J h ≤ r.weight * (S*J - gap h r.stress - 1) := by
  have hf : ∑ t ∈ r.tests, (h t)^2 ≤ r.weight := calc
    _ ≤ ∑ _t ∈ r.tests, (1 : ℝ)^2 := Finset.sum_le_sum fun _ ht =>
      pow_le_pow_left₀ (hp.nonneg (r.pos ht)) (hp.le_one (r.pos ht)) _
    _ ≤ _ := by simp [weight]
  unfold obj
  linarith only [hf]

/-- Uniform upper bound. -/
theorem obj_bdd (hp : Profile h) (hS : 0 ≤ S) {M : ℝ} (hJ : J ≤ M) :
    r.obj S J h ≤ r.weight * (S*M) := by
  apply (r.obj_le hp).trans
  apply mul_le_mul_of_nonneg_left _ r.weight_pos.le
  linarith only [hp.gap_nonneg r.stress_pos, mul_le_mul_of_nonneg_left hJ hS]

/-- Consequences of nonnegative objective. -/
theorem of_obj_nonneg (hp : Profile h) (hS : 0 < S) {M : ℝ} (hJ : J ≤ M)
    (h₀ : 0 ≤ r.obj S J h) :
    gap h r.stress ≤ S*M ∧ 1/S ≤ J := by
  have hh := nonneg_of_mul_nonneg_right (h₀.trans (r.obj_le hp)) r.weight_pos
  constructor
  · linarith only [hh, mul_le_mul_of_nonneg_left hJ hS.le]
  · rw [div_le_iff₀ hS]
    linarith only [hh, hp.gap_nonneg r.stress_pos]

private theorem sq_mix {x y z a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (h : x ≤ a*y + b*z) :
    (a*(y-x))^2 ≤ a*y^2 + b*z^2 - x^2 := by
  have ha₁ : a ≤ 1 := hab ▸ le_add_of_nonneg_right hb
  calc
    _ = a^2 * (y-x)^2 := mul_pow ..
    _ ≤ a * (y-x)^2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [sq]
      exact mul_le_of_le_one_right ha ha₁
    _ ≤ a * (y-x)^2 + b * (z-x)^2 := le_add_of_nonneg_right (by positivity)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left h hx, congrArg (· * x^2) hab]

/-- Concentration: if filtration factors cannot improve the objective by
more than the tolerance, the first factor's profile, weighted by its
mass fraction, is close to the corresponding fraction of the original. -/
theorem concentrate {h₁ h₂ : ℚ → ℝ} {a b J₁ J₂ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b = 1) (hS : 0 ≤ S)
    (hp : Profile h)
    (hv : ∀ t : ℚ, 0 < t → h t ≤ a*h₁ t + b*h₂ t)
    (hj : J ≤ a*J₁ + b*J₂)
    (ha' : 0 < a → r.obj S J₁ h₁ ≤ r.obj S J h + r.err^2)
    (hb' : 0 < b → r.obj S J₂ h₂ ≤ r.obj S J h + r.err^2)
    {t} (ht : t ∈ r.tests) :
    |a*h₁ t - a*h t| ≤ r.err := by
  have sq_bound i (hi : i ∈ r.tests) :=
    sq_mix (hp.nonneg (r.pos hi)) ha hb hab (hv i (r.pos hi))
  have lin_bound :
      S*J - gap h r.stress - 2 ≤
      a*(S*J₁ - gap h₁ r.stress - 2) + b*(S*J₂ - gap h₂ r.stress - 2) := by
    have hstress : (0 : ℝ) ≤ r.stress := by exact_mod_cast r.stress_pos.le
    unfold gap height
    linarith only [
      mul_le_mul_of_nonneg_left hj hS,
      mul_le_mul_of_nonneg_left (hv _ r.stress_pos) hstress,
      congrArg (· * ((r.stress : ℝ) + 2)) hab]
  apply le_of_sq_le_sq _ r.err_pos.le
  rw [sq_abs, ← mul_sub]
  calc
    _ ≤ ∑ i ∈ r.tests, (a*(h₁ i - h i))^2 :=
      Finset.single_le_sum (f := fun i => (a*(h₁ i - h i))^2) (fun _ _ => sq_nonneg _) ht
    _ ≤ ∑ i ∈ r.tests, (a*(h₁ i)^2 + b*(h₂ i)^2 - (h i)^2) :=
      Finset.sum_le_sum sq_bound
    _ ≤ a*r.obj S J₁ h₁ + b*r.obj S J₂ h₂ - r.obj S J h := by
      unfold obj
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      linarith only [mul_le_mul_of_nonneg_left lin_bound r.weight_pos.le]
    _ ≤ r.err ^ 2 := by
      have mix (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 < x → y ≤ z) : x*y ≤ x*z := by
        rcases hx.eq_or_lt with rfl|hx'
        · simp
        · exact mul_le_mul_of_nonneg_left (hy hx') hx
      have g := add_le_add (mix _ _ _ ha ha') (mix _ _ _ hb hb')
      rw [← add_mul, hab, one_mul] at g
      exact sub_le_iff_le_add'.mpr g

/-- Finite descent: if objectives bounded above, with nonnegative examples
at arbitrarily late stages, there is such an example whose objective is hard
to improve even some number of stages earlier. -/
theorem exists_reliable {α : Type*} (P : ℕ → α → Prop) (f : ℕ → α → ℝ)
    (h : ∀ m, ∃ n ≥ m, ∃ a, P n a ∧ 0 ≤ f n a)
    (B : ℝ) (hB : ∀ n a, P n a → f n a ≤ B)
    (m₀ d : ℕ) :
    ∃ n ≥ m₀, ∃ a, P (n+d) a ∧ 0 ≤ f (n+d) a ∧
        ∀ b, P n b → f n b ≤ f (n+d) a + r.err^2 := by
  by_contra! g
  have hp := pow_pos r.err_pos 2
  obtain ⟨k,hk⟩ := exists_nat_gt (B/r.err^2)
  rw [div_lt_iff₀ hp] at hk
  suffices ∀ i : ℕ, ∀ m ≥ m₀, ∃ n ≥ m, ∃ a, P n a ∧ i*r.err^2 ≤ f n a by
    obtain ⟨n, _, a, ha, hl⟩ := this k m₀ le_rfl
    exact hk.not_ge (hl.trans (hB n a ha))
  intro i
  induction i with
  | zero =>
    intro m _
    simpa using h m
  | succ i ih =>
    intro m hm
    obtain ⟨n,hn,a,ha,hl⟩ := ih (m+d) (hm.trans (Nat.le_add_right ..))
    obtain ⟨n,rfl⟩ : ∃ n', n = n' + d := ⟨n-d, by omega⟩
    replace hn := Nat.add_le_add_iff_right.mp hn
    obtain ⟨b,hb,hb'⟩ := g n (hm.trans hn) a ha ((by positivity : 0 ≤ (i:ℝ)*r.err^2).trans hl)
    refine ⟨n,hn,b,hb,?_⟩
    rw [Nat.cast_succ, add_mul, one_mul]
    exact (add_le_add_left hl _).trans hb'.le

end OAI.NumberTheory.BSD.RADCOM.C05.Couple.Round
