module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Ledger
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Pivot


@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac


open Fisher Var

variable {I : Type*}

/-- Nonnegative rank family whose directional log derivative
doesn't care about the sector. Zeros are structural. -/
structure Breath (v : I → ℝ) (loc f : (I → ℝ) → ℝ) : Prop where
  c : Continuous f
  nonneg : ∀ x, 0 ≤ f x
  zero : ∀ x y, f x = 0 → f y = 0
  d : ∀ x, core x → Dir f x v (loc x * f x)

namespace Breath

variable {v : I → ℝ} {m l f g : (I → ℝ) → ℝ}

lemma alt (h : Breath v l f) :
    (∀ x, f x = 0) ∨ (∀ x, 0 < f x) := by
  apply or_iff_not_imp_left.mpr
  exact fun z x => (h.nonneg x).lt_of_ne (fun e => z (fun y => h.zero x y e.symm))

lemma vanish : Breath v l (fun _ => 0) :=
  ⟨continuous_const, fun _ => le_rfl, fun _ _ _ => rfl,
    fun _ _ => by rw [mul_zero]; exact hasDerivAt_const ..⟩

lemma const {r : ℝ} (hr : 0 ≤ r) : Breath v (fun _ => 0) (fun _ => r) :=
  ⟨continuous_const, fun _ => hr, fun _ _ e => e,
    fun _ _ => by rw [zero_mul]; exact hasDerivAt_const ..⟩

lemma add (h : Breath v l f) (k : Breath v l g) :
    Breath v l (fun x => f x + g x) where
  c := h.c.add k.c
  nonneg x := add_nonneg (h.nonneg _) (k.nonneg _)

  zero x y e := by
    obtain ⟨hf,hg⟩ := (add_eq_zero_iff_of_nonneg (h.nonneg _) (k.nonneg _)).mp e
    rw [h.zero x y hf, k.zero x y hg, zero_add]
  d x hx := by rw [mul_add]; exact (h.d x hx).fun_add (k.d x hx)

lemma mul (h : Breath v l f) (k : Breath v m g) :
    Breath v (fun x => l x + m x) (fun x => f x * g x) where
  c := h.c.mul k.c
  nonneg x := mul_nonneg (h.nonneg _) (k.nonneg _)
  zero x y e := mul_eq_zero.mpr ((mul_eq_zero.mp e).imp (h.zero x y) (k.zero x y))
  d x hx := by
    unfold Dir
    convert! (h.d x hx).fun_mul (k.d x hx) using 1
    simp only [zero_smul, add_zero]
    ring

lemma mul_const (h : Breath v l f) {r} (hr : 0 ≤ r) : Breath v l (fun x => f x * r) := by
  simpa using h.mul (const hr)

lemma const_mul (h : Breath v l f) {r} (hr : 0 ≤ r) : Breath v l (fun x => r * f x) := by
  simpa using (const hr).mul h

variable {J : Type*}

lemma sum {f : J → (I → ℝ) → ℝ} (h : ∀ j, Breath v l (f j)) (s : Finset J) :
    Breath v l (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using vanish
  | @insert _ _ hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (h _).add ih

lemma prod {f l : J → (I → ℝ) → ℝ} (h : ∀ j, Breath v (l j) (f j)) (s : Finset J) :
    Breath v (fun x => ∑ j ∈ s, l j x) (fun x => ∏ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (r := 1) zero_le_one
  | @insert _ _ hj ih =>
    simp_rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h _).mul ih

lemma target {f : J → (I → ℝ) → ℝ} (h : ∀ j, Breath v l (f j))
    (g : J → ℝ) (s : Finset J) :
    let t := fun x => ∑ j ∈ s, f j x * g j
    Continuous t ∧ ∀ x, core x → Dir t x v (l x * t x) := by
  dsimp
  constructor
  · exact continuous_finsetSum _ fun j _ => (h j).c.mul continuous_const
  intro x hx
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc]
  exact HasDerivAt.fun_sum fun j _ => ((h j).d x hx).mul_const _

end Breath

open scoped Classical

namespace Pivot

def wind (W : Finset I) (i : I) : ℝ := if i ∈ W then 1 else 0

lemma wind_sq (W : Finset I) (i : I) : wind W i ^ 2 ≤ 1 := by
  unfold wind; split <;> norm_num

namespace Drive

def echo (D : Drive) (x : I → ℝ) := fun i => D.time (x i)

def rate (M : ModeAlg) (D : Drive) := D.ρ * M.a

def particle (M : ModeAlg) (D : Drive) (x : I → ℝ) (i : I) :=
  -(D.rate M * (D.echo x i).val)

def loc (M : ModeAlg) (D : Drive) (W : Finset I) (x : I → ℝ) :=
  ∑ i ∈ W, D.particle M x i

variable {x : I → ℝ} {W : Finset I} {D : Drive}

lemma echo_still {i} (hi : i ∉ W) (t : ℝ) : D.echo (x + t • wind W) i = D.echo x i := by
  simp [echo, smul_eq_mul, wind, hi]

namespace Valid

lemma pos_rate (h : D.Valid) (M : ModeAlg) : 0 < D.rate M :=
  mul_pos h.pos M.a_pos

lemma cont (h : D.Valid) : Continuous (D.echo (I := I)) :=
  continuous_pi fun i => h.continuous.comp (continuous_apply i)

lemma speed (h : D.Valid) (hx : core x) {i} (hi : i ∈ W) :
    Dir (fun x => (D.echo x i).val) x (wind W) (-(D.ρ * d (D.echo x i))) := by
  have hb : |x i| < 1 := by
    have hb := hx i
    simp only [beta, lt_sup_iff, lt_self_iff_false, or_false] at hb
    exact abs_lt.mpr (by constructor <;> nlinarith)
  have hd := h.deriv ((x + (0:ℝ) • wind W) i) (by simpa using hb)
  have hf : HasDerivAt (fun t : ℝ => (x + t • wind W) i) 1 0 := by

    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, wind, ite_eq_left hi, mul_one]
    exact (hasDerivAt_id' _).const_add _
  simpa only [Dir, Function.comp_def, echo, zero_smul, add_zero, mul_one] using hd.comp 0 hf

variable (M : ModeAlg)

lemma cont_loc (h : D.Valid) : Continuous (D.loc M W) :=
  continuous_finsetSum _ fun i _ =>
    (continuous_const.mul (h.continuous.comp (continuous_apply i)).subtype_val).neg

lemma dir_loc (h : D.Valid) (hx : core x) : ∃ a : ℝ, 0 ≤ a ∧ Dir (D.loc M W) x (wind W) a := by
  refine ⟨_, ?_, HasDerivAt.fun_sum (fun i hi => ((h.speed hx hi).const_mul (D.rate M)).fun_neg)⟩
  apply Finset.sum_nonneg
  intro i _
  rw [mul_neg, neg_neg]
  exact (mul_pos (h.pos_rate M) (mul_pos h.pos (d_pos _))).le

lemma active {c : ℝ} (hc : 0 < c) (h : D.Valid) {i j} (hi : i ∈ W) (hj : j ∈ W) :
    Breath (wind W) (fun x => D.particle M x i + D.particle M x j)
      (fun x => chance M c (D.echo x i) (D.echo x j)) where
  c := cont_chance _ _ (h.continuous.comp (continuous_apply i))
    (h.continuous.comp (continuous_apply j))
  nonneg _ := (chance_pos M hc ..).le
  zero _ _ e := ((chance_pos M hc ..).ne' e).elim
  d x hx := by
    let f (k : I) (t : ℝ) := D.echo (x + t • wind W) k
    have hk (k : I) (hk : k ∈ W) :
        HasDerivAt (fun t => (f k t).val) (-(D.ρ * d (f k 0))) 0 := by
      simpa only [f, Dir, zero_smul, add_zero] using h.speed hx hk
    unfold Dir
    convert! chance_deriv M c D.ρ (f i) (f j) (hk _ hi) (hk _ hj) using 1
    simp only [f, zero_smul, add_zero, particle, rate]
    ring

lemma passive (h : D.Valid) (p : Noise → Noise → ℝ)
    (hc : Continuous fun a : Noise × Noise => p a.1 a.2)
    (hp : ∀ t s, 0 < p (D.time t) (D.time s))
    {i j} (hi : i ∉ W) (hj : j ∉ W) :
    Breath (wind W) (fun _ => 0) (fun x => p (D.echo x i) (D.echo x j)) where
  c := hc.comp ((h.continuous.comp (continuous_apply i)).prodMk
    (h.continuous.comp (continuous_apply j)))
  nonneg _ := (hp ..).le
  zero _ _ e := ((hp ..).ne' e).elim
  d _ _ := by
    simp only [Dir, zero_mul, echo_still hi, echo_still hj]
    exact hasDerivAt_const ..

end Valid

end Drive
end Pivot

end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
