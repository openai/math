module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleMore
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EvolutionDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveEvolutionState
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierAlgebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobFourierSobolev
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobIntTorusAlg
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsPara
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobProductsMul
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobProductsComm
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRCover
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Common tools for wave generator estimates

For the acceleration, we need bounds for various combinations
(differences, commutators, ...) all with the same term structure.
Flatten the sums into a single finite index; work termwise on scalar
fields, with a uniform summation cost.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Gen

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Torus PrincipalTerm

/-- Derivative terms contributing to a single component.
Mixed term counted twice. -/
abbrev Tag (ι : Type) :=
  PrincipalTerm.Tag ⊕ (Option (Fin 4) × ι)

variable {ι : Type}

def diff (i : ι) : Tag ι → State ι → D 3
  | .inl p, y => dp (index p) (y.jet (some (column p)) i)
  | .inr (k, j), y => y.jet k j

variable [Fintype ι]

open ContinuousLinearMap in
def weight (i : ι) : Tag ι → Coeff ι →L[ℝ] ℝ
  | .inl p => pick p ∘L fst ..
  | .inr (k, j) => proj j ∘L proj i ∘L proj k ∘L snd ..

theorem weight_le (i : ι) (p) (a : Coeff ι) : ‖weight i p a‖ ≤ ‖a‖ := by
  rcases p with p|⟨k, j⟩
  · exact (pick_le p a.1).trans (le_max_left ..)
  · exact (norm_le_pi_norm (a.2 k i) j).trans ((norm_le_pi_norm _ i).trans
      ((norm_le_pi_norm _ k).trans (le_max_right ..)))

theorem weight_norm (i : ι) (p) : ‖weight i p‖ ≤ 1 :=
  (weight i p).opNorm_le_bound zero_le_one fun a => (weight_le i p a).trans_eq (one_mul _).symm

local notation "Coef" => X 3 → Coeff ι

def freq (i : ι) (p : Tag ι) (a : Coef) : D 3 :=
  fcr (fun x => weight i p (a x))

theorem acc_sum (m : Mode) (a : Coef) (x : State ι) (i : ι) :
    m.acc a x i = ∑ p, m.mul (freq i p a) (diff i p x) := by
  simp only [Mode.acc, two_smul, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_bool, diff, index, column, State.jet, Fin.cases_zero, Fin.cases_succ]
  rfl

variable {a b : X 3 → Coeff ι} {m : Mode} {s t d M R : ℝ} {x y : State ι}

theorem bd_freq (h : Bd d a M) (i p) : (tor 3).Bd d (freq i p a) M :=
  h.proj_unit (weight_norm i p)

theorem has_freq (h : Has d a) (i p) : (tor 3).Has d (freq i p a) :=
  h.proj _

theorem diff_op (s : ℝ) (i : ι) (p) :
    (Y ι).Op s (tor 3) (s-2) (diff i p) 1 := by
  rw [show s-2 = s-1-1 by ring]
  rcases p with p | ⟨k, j⟩
  · exact ((op_dp _ (index p)).comp (Y.op_jet s (some (column p)) i)).mono (by simp)
  · exact (((tor 3).op_lower (sub_le_self _ zero_le_one)).comp (Y.op_jet s k j)).mono (by simp)

theorem bd_diff (hx : (Y ι).Bd s x R) (i p) :
    (tor 3).Bd (s-2) (diff i p x) R := by
  simpa only [one_mul] using (diff_op s i p).bd hx

omit [Fintype ι] in
theorem diff_rel (rel : D 3 → D 3 → Prop)
    (h : ∀ {u v}, rel u v → ∀ i, rel (dp i u) (dp i v))
    (h₁ : ∀ j, rel (x.1 j) (y.1 j)) (h₂ : ∀ j, rel (x.2 j) (y.2 j)) (i p) :
    rel (diff i p x) (diff i p y) := by
  have jet (k j) : rel (x.jet k j) (y.jet k j) := by
    cases k with
    | none => exact h₁ j
    | some k =>
      cases k using Fin.cases with
      | zero => exact h₂ j
      | succ l => exact h (h₁ j) l
  rcases p with p | ⟨k, j⟩
  · exact h (jet _ i) (index p)
  · exact jet k j

omit [Fintype ι] in
theorem diff_map (f : D 3 → D 3) (h : ∀ i u, dp i (f u) = f (dp i u))
    (x : State ι) (i p) : diff i p (x.map f) = f (diff i p x) :=
  diff_rel (fun u v => u = f v) (by rintro _ v rfl j; exact h j v) (fun _ => rfl) (fun _ => rfl) i p

/-! ## Bilinearity where raw convolution has summable coefficients -/

theorem add_acc (ha : Has d a) (hb : Has d b) (hx : (Y ι).Has s x)
    (h : m = .raw → 0 ≤ d + (s-2)) :
    m.acc (a+b) x = m.acc a x + m.acc b x := by
  funext i
  rw [acc_sum, Pi.add_apply, acc_sum, acc_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : freq i p (a+b) = freq i p a + freq i p b := by
    simp only [freq, Pi.add_apply, map_add]
    exact fcr_add_cont ((weight i p).continuous.comp ha.cont) ((weight i p).continuous.comp hb.cont)
  rw [e]
  have h₁ := has_freq ha i p
  have h₂ := has_freq hb i p
  have h₃ := (diff_op _ i p).has hx
  cases m with
  | raw => exact add_mulD_sob h₁ h₃ (h rfl) h₂
  | para => exact para_add_left _ _ h₁.slow h₂.slow h₃.slow

theorem sub_acc (ha : Has d a) (hb : Has d b) (hx : (Y ι).Has s x)
    (h : m = .raw → 0 ≤ d + (s-2)) :
    m.acc (a-b) x = m.acc a x - m.acc b x := by
  rw [eq_sub_iff_add_eq, ← add_acc (ha.sub hb) hb hx h, sub_add_cancel]

theorem smul_acc (c : ℝ) (m : Mode) (a : Coef) (x : State ι) :
    m.acc (c • a) x = (c : ℂ) • m.acc a x := by
  funext i
  rw [acc_sum, Pi.smul_apply, acc_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : freq i p (c • a) = (c : ℂ) • freq i p a := by
    simp only [freq, Pi.smul_apply, map_smul]
    exact fcr_smul_real ..
  rw [e]
  cases m with
  | raw => exact smul_mulD ..
  | para => exact para_smul_left ..

theorem acc_smul (c : ℂ) (m : Mode) (a : Coef) (x : State ι) :
    m.acc a (c • x) = c • m.acc a x := by
  funext i
  rw [acc_sum, Pi.smul_apply, acc_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : diff i p (c • x) = c • diff i p x :=
    diff_map (c • ·) (fun _ _ => dp_smul ..) x i p
  rw [e]
  cases m with
  | raw => exact mulD_smul ..
  | para => exact para_smul_right ..

/-- Linearity for operators built out of accelerations. -/
structure Hom {E : Type} [AddCommGroup E] [Module ℂ E]
    (s : ℝ) (f : State ι → E) : Prop where
  add : ∀ {x y}, (Y ι).Has s x → (Y ι).Has s y → f (x+y) = f x + f y
  smul : ∀ c : ℂ, ∀ x, (Y ι).Has s x → f (c • x) = c • f x

theorem hom_acc (ha : Has d a) (h : m = .raw → 0 ≤ d + (s-2)) :
    Hom s (m.acc a) := by
  constructor
  · intro x y hx hy
    funext i
    rw [acc_sum, Pi.add_apply, acc_sum, acc_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hf := diff_op s i p
    have hv := has_freq ha i p
    rw [hf.add hx hy]
    cases m with
    | raw => exact mulD_add_sob hv (hf.has hx) (h rfl) (hf.has hy)
    | para => exact para_add_right _ _ hv.slow (hf.has hx).slow (hf.has hy).slow
  · exact fun c x _ => acc_smul c m a x

theorem hom_gen {a : LinearEq ι} (ha : Has d (slice a t))
    (h : m = .raw → 0 ≤ d + (s-2)) : Hom s (a.gen m t) :=
  ⟨fun hx hy => Prod.ext rfl ((hom_acc ha h).add hx hy),
   fun c x hx => Prod.ext rfl ((hom_acc ha h).smul c x hx)⟩

section
variable {E : Type} [AddCommGroup E] [Module ℂ E]
variable {f g : State ι → E}

theorem Hom.sub (hf : Hom s f) (hg : Hom s g) : Hom s (fun x => f x - g x) :=
  ⟨fun hx hy => by rw [hf.add hx hy, hg.add hx hy, add_sub_add_comm],
   fun c x hx => by rw [hf.smul c x hx, hg.smul c x hx, smul_sub]⟩

theorem Hom.op {T : HScale E} {K : ℝ} (hf : Hom s f)
    (hb : ∀ {x R}, (Y ι).Bd s x R → T.Bd t (f x) (K*R)) :
    (Y ι).Op s T t f K :=
  ⟨hf.add, hf.smul, hb⟩
end

/-! ## From scalar to vector estimates -/

def factor (ι : Type) [Fintype ι] : ℝ := 1 + Fintype.card ι * (Fintype.card (Tag ι) : ℝ)
theorem factor_pos (ι : Type) [Fintype ι] : 0 < factor ι :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Summation cost over the acceleration terms. -/
theorem collect {f : ι → D 3} (r : ℝ) (hr : 0 ≤ r)
    {v : ι → Tag ι → D 3} (e : ∀ i, f i = ∑ p, v i p)
    (h : ∀ i p, (tor 3).Bd s (v i p) r) :
    ((tor 3).pi ι).Bd s f (factor ι * r) := by
  rw [funext e]
  refine (HScale.bd_pi_sum (fun i => HScale.bd_sum (fun p _ => h i p))).mono ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, factor, add_mul, mul_assoc, one_mul]
  exact le_add_of_nonneg_left hr

/-- For generator estimates where first row cancels. -/
theorem vel (h₁ : x.1 = 0) (h₂ : ((tor 3).pi ι).Bd (s-1) x.2 R) : (Y ι).Bd s x R := by
  have e : x = (0, x.2) := Prod.ext h₁ rfl
  rw [e, ← zero_add R]
  exact (((tor 3).pi ι).bd_zero _).prod ((HScale.shift_bd (c := -1)).mpr h₂)

theorem via {f : ι → D 3} {k : ℝ} {g : D 3 → D 3 → D 3}
    (ha : Bd d a M) (hx : (Y ι).Bd s x R)
    (e : ∀ i, f i = ∑ p, g (freq i p a) (diff i p x))
    (h : ∀ {u v}, (tor 3).Bd d u M → (tor 3).Bd (s-2) v R → (tor 3).Bd t (g u v) k) :
    ((tor 3).pi ι).Bd t f (factor ι * k) :=
  collect _ (h (((tor 3).bd_zero _).mono ha.nonneg) (((tor 3).bd_zero _).mono hx.nonneg)).nonneg e
    (fun i p => h (bd_freq ha i p) (bd_diff hx i p))

theorem cost_one (m : Mode) (n : ℕ) : 1 ≤ m.cost n := by
  cases m with
  | raw => exact le_rfl
  | para c b => exact one_le_mul_of_one_le_of_one_le (c.one_le_cost n) (one_le_pow₀ (by norm_num))

private theorem mul_bound (s d : ℝ) (hd : 1.5 < d) :
    ∃ n : ℕ, ∃ C > (0 : ℝ), ∀ m : Mode, (m = .raw → |s| ≤ d) →
      ∀ {u v M R}, (tor 3).Bd d u M → (tor 3).Bd s v R →
        (tor 3).Bd s (m.mul u v) (C * m.cost n ^ n * M * R) := by
  have hd' : (3 : ℕ) / (2 : ℝ) < d := by norm_num; linarith
  obtain ⟨n, C, hC, h⟩ := bd_para_sob 3 d s hd'
  have hlo : -s ≤ max d |s| := (neg_le_abs s).trans (le_max_right ..)
  obtain ⟨K, _, k⟩ := bd_mulD 3 (max d |s|) s s
    ((le_abs_self s).trans (le_max_right ..)) le_rfl (by linarith only [hlo])
    (by rw [add_sub_cancel_right]; exact hd'.trans_le (le_max_left ..))
  refine ⟨n, max C K, lt_max_of_lt_left hC, ?_⟩
  intro m hm u v M R hu hv
  have := hu.nonneg
  have := hv.nonneg
  cases m with
  | raw =>
    rw [max_eq_left (hm rfl)] at k
    simp only [Mode.cost, one_pow, mul_one]
    exact (k hu hv).mono (by gcongr; exact le_max_right ..)
  | para c b =>
    have := zero_le_one.trans (c.one_le_cost n)
    simp only [Mode.cost]
    exact (h c b hu hv).mono (by gcongr; exact le_max_left ..)

variable (ι)

theorem op_acc (s d : ℝ) (hd : 1.5 < d) :
    ∃ n : ℕ, ∃ C > (0 : ℝ), ∀ m : Mode, (m = .raw → |s-2| ≤ d) →
      ∀ {a : Coef} {M}, Bd d a M →
        (Y ι).Op s ((tor 3).pi ι) (s-2) (m.acc a) (C * m.cost n ^ n * M) := by
  obtain ⟨n, C, hC, h⟩ := mul_bound (s-2) d hd
  refine ⟨n, factor ι * C, mul_pos (factor_pos ι) hC, ?_⟩
  intro m hm a M ha
  refine (hom_acc ha.has fun e => by linarith [(abs_le.mp (hm e)).1]).op ?_
  intro x R hx
  simp only [mul_assoc (factor ι)]
  exact via ha hx (acc_sum m a x) (fun hu hv => h m hm hu hv)

variable {ι} in
/-- Pointwise difference rewrite under the finite sum. -/
theorem acc_diff_sum (m m' : Mode) (a : Coef) (x : State ι) (i : ι) :
    (m.acc a x - m'.acc a x) i =
      ∑ p, (m.mul (freq i p a) (diff i p x) - m'.mul (freq i p a) (diff i p x)) := by
  rw [Pi.sub_apply, acc_sum, acc_sum, Finset.sum_sub_distrib]

theorem bd_acc_rem (s t d : ℝ) (hd : 1.5 < d) (ht : t ≤ d)
    (hs : t - (s-2) < 0.8 * (d-1.5)) (h : 0 ≤ d + (s-2)) :
    ∃ n : ℕ, ∃ C > (0 : ℝ), ∀ (c : ConeCover 3) (b : ℕ) {a : Coef} {M}, Bd d a M →
      ∀ {x R}, (Y ι).Bd s x R →
      ((tor 3).pi ι).Bd t (Mode.raw.acc a x - (Mode.para c b).acc a x)
        (C * c.cost n ^ n * M * R) := by
  obtain ⟨n, C, hC, H⟩ := bd_mulD_sub_para 3 d (s-2) t
    (by norm_num; linarith) (by norm_num; linarith) ht h
  refine ⟨n, factor ι * C, mul_pos (factor_pos ι) hC, ?_⟩
  intro c b a M ha x R hx
  simp only [mul_assoc (factor ι)]
  exact via ha hx (acc_diff_sum .raw (.para c b) a x) (fun hu hv => H c b hu hv)

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.Gen
