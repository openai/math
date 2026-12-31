module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis.Tensor

/-!
# Exponential rates of Taylor matrices

We deduct no height for the origin, even in the short matrix (which
is just the coordinate selector at that site).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis
open Real Filter Topology _root_.NumberField LinearAlgebra.Langlands.BinaryJet

variable {g : ℕ} {F : LField}

def Rate {α β : ℕ → Type} (r : ℝ)
    (A : ∀ n, Matrix (α n) (β n) (𝓞 F)) : Prop :=
  ∃ t : ℕ → ℝ, Tendsto (fun n => t n / n.factorial) U.f (𝓝 r) ∧
    ∀ᶠ n in U.f, ∀ (f : 𝓞 F →+* ℂ) x y, ‖f (A n x y)‖ ≤ exp (t n)

open Classical in
def omitOrigin (P : Apple) (x : ℝ) := if P = .origin then 0 else x

def entropy (a b : ℝ) := b * (1 + log (a/b))

/-- Rate for rows. -/
def flux (P : Apple) (a b) := omitOrigin P (a * P.height + entropy a b)

/-- Rate for short jets. -/
def toll (P : Apple) (a b) := omitOrigin P ((a-b) * P.height + entropy a b)

def total (f : Apple → ℝ → ℝ → ℝ) (P : Mark g) (a b : Vec g) :=
  ∑ i, f (P i) (a i) (b i)

def overhead (P : Mark g) (a : Vec g) := total flux P a a

@[simp] lemma flux_origin (a b) : flux .origin a b = 0 := ite_eq_left rfl
@[simp] lemma toll_origin (a b) : toll .origin a b = 0 := ite_eq_left rfl
@[simp] lemma overhead_zeroMark (a : Vec g) : overhead zeroMark a = 0 := by
  simp [overhead, total, zeroMark]

variable {a b : ℝ}

lemma entropy_nonneg (hb : 0 ≤ b) (h : b ≤ a) : 0 ≤ entropy a b := by
  rcases hb.eq_or_lt with rfl | hb
  · simp [entropy]
  exact mul_nonneg hb.le (add_nonneg zero_le_one (log_nonneg ((one_le_div hb).mpr h)))

lemma entropy_le (hb : 0 ≤ b) (ha : 0 < a) : entropy a b ≤ a := by
  rcases hb.eq_or_lt with rfl | hb
  · simpa [entropy] using ha.le
  have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos ha hb)) hb.le
  rw [mul_sub, mul_div_cancel₀ _ hb.ne'] at this
  unfold entropy
  linarith

lemma toll_nonneg (P) (hb : 0 ≤ b) (h : b ≤ a) : 0 ≤ toll P a b := by
  unfold toll omitOrigin
  split
  · exact le_rfl
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr h) P.height_nonneg) (entropy_nonneg hb h)

lemma toll_le_flux (P) (hb : 0 ≤ b) (a) : toll P a b ≤ flux P a b := by
  unfold toll flux omitOrigin
  split
  · exact le_rfl
  · linarith [mul_nonneg hb P.height_nonneg]

lemma flux_nonneg (P) (hb : 0 ≤ b) (h : b ≤ a) : 0 ≤ flux P a b :=
  (toll_nonneg P hb h).trans (toll_le_flux P hb a)

@[simp] lemma entropy_self (a) : entropy a a = a := by simp [entropy]

lemma flux_le (P) (hb : 0 ≤ b) (ha : 0 < a) : flux P a b ≤ flux P a a := by
  unfold flux omitOrigin
  rw [entropy_self]
  split; exact le_rfl
  exact add_le_add_right (entropy_le hb ha) _

lemma overhead_nonneg (P : Mark g) {a} (ha : 0 ≤ a) : 0 ≤ overhead P a := by
  unfold overhead total
  exact Finset.sum_nonneg (fun i _ => flux_nonneg _ (ha i) le_rfl)

lemma overhead_mono (P : Mark g) {a b} (h : a ≤ b) : overhead P a ≤ overhead P b := by
  unfold overhead total
  refine Finset.sum_le_sum (fun i _ => ?_)
  simp only [flux, omitOrigin, entropy_self]
  split; exact le_rfl
  exact add_le_add (mul_le_mul_of_nonneg_right (h i) (P i).height_nonneg) (h i)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis
end
end

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis
open Real Filter Topology _root_.NumberField LinearAlgebra.Langlands.BinaryJet

variable {g : ℕ} {F : LField}

public lemma Rate.one {α β : ℕ → Type} {A : ∀ n, Matrix (α n) (β n) (𝓞 F)}
    (h : ∀ n i j, A n i j = 0 ∨ A n i j = 1) : Rate 0 A := by
  refine ⟨fun _ => 0, by simp, Eventually.of_forall (fun n f i j => ?_)⟩
  rcases h n i j with h|h <;> simp [h]

public lemma ins_rate (a b l : Vec g) : Rate 0 (ins (𝓞 F) a b l) :=
  Rate.one fun _ _ _ => or_iff_not_imp_left.mpr fun h => ins_one (ins_nonzero h)

public lemma Rate.kron {α β : Fin g → ℕ → Type} {r : Fin g → ℝ}
    {A : ∀ i n, Matrix (α i n) (β i n) (𝓞 F)}
    (h : ∀ i, Rate (r i) (A i)) :
    Rate (∑ i, r i) (fun n => kron fun i => A i n) := by
  choose t ht b using h
  refine ⟨fun n => ∑ i, t i n, ?_, ?_⟩
  · simp only [Finset.sum_div]
    exact tendsto_finsetSum _ (fun i _ => ht i)
  · filter_upwards [eventually_all.mpr b] with n hn
    intro f x y
    rw [kron_apply, map_prod, norm_prod, exp_sum]
    exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hn i ..)

section
variable {P : Apple} (hp : P.Over F) {a b : ℝ}

private lemma entropy_limit (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n => (deg n a * exp (-log (a/b)) + deg n b * log (a/b)) / n.factorial)
      U.f (𝓝 (entropy a b)) := by
  have e : entropy a b = a * exp (-log (a/b)) + b * log (a/b) := by
    rw [entropy, exp_neg, exp_log (by positivity), inv_div, mul_div_cancel₀ _ ha.ne']
    ring
  rw [e]
  simp only [add_div, mul_div_right_comm _ _ (↑(Nat.factorial _) : ℝ)]
  exact ((deg_limit ha.le).mul_const _).add ((deg_limit hb.le).mul_const _)

include hp

private lemma row_rate (hb : 0 < b) (h : b ≤ a) :
    Rate (flux P a b) (fun n => row F P (deg n b) (deg n a)) := by
  unfold flux omitOrigin
  split
  · subst P
    apply Rate.one
    intros; rw [row_origin, pad, Matrix.of_apply]
    split <;> simp
  let t := log (a/b)
  have ht : 0 ≤ t := log_nonneg ((one_le_div hb).mpr h)
  have ha := hb.trans_le h
  refine ⟨(fun n => deg n a * P.height + (deg n a * exp (-t) + deg n b * t)), ?_, ?_⟩
  · refine (((deg_limit ha.le).mul_const P.height).add (entropy_limit ha hb)).congr ?_
    intro n; dsimp only [t]; ring
  · filter_upwards [deg_le hb.le h] with n hn
    intro f i j
    have he : 0 + deg n b ≤ deg n a := by simpa
    have hi : ((shift he i).val : ℝ) ≤ deg n b := by
      exact_mod_cast (show (shift he i).val ≤ _ by dsimp [shift]; omega)
    rw [row, pad_mul he]
    exact (mat_bound f hp _ _ t).trans (exp_le_exp.mpr (by
      linarith [mul_le_mul_of_nonneg_right hi ht]))

private lemma short_rate (hb : 0 < b) (h : b ≤ a) :
    Rate (toll P a b) (fun n => short F P (deg n b) (deg n a)) := by
  unfold toll omitOrigin
  split
  · subst P
    simpa [short] using row_rate hp hb h
  rename_i ne
  simp only [short, ite_eq_right ne]
  let t := log (a/b)
  have ha := hb.trans_le h
  refine ⟨fun n => (deg n a - deg n b : ℝ) * P.height +
    (deg n a * exp (-t) + deg n b * t), ?_, ?_⟩
  · refine ((((deg_limit ha.le).sub (deg_limit hb.le)).mul_const P.height).add
      (entropy_limit ha hb)).congr ?_
    intro n; dsimp only [t]; ring
  · filter_upwards [deg_le hb.le h] with n hn
    exact fun f i j => grad_bound f hp hn i j t

private lemma back_rate (ha : 0 < a) :
    Rate (flux P a a) (fun n => back F P (deg n a)) := by
  unfold flux omitOrigin
  split
  · subst P
    apply Rate.one
    intro n i j
    have := back_mat hp (deg n a)
    rw [mat_origin, Matrix.mul_one] at this
    rw [this, Matrix.one_apply]
    split <;> simp
  refine ⟨fun n => deg n a * (P.height+1), ?_,
    Eventually.of_forall fun _ f i j => back_bound f hp i j⟩
  rw [entropy_self, show a * P.height + a = a * (P.height + 1) by ring]
  refine ((deg_limit ha.le).mul_const (P.height+1)).congr ?_
  intro n; dsimp; ring

end

variable {a b : Vec g} {P : Mark g}

public lemma rows_rate (hp : Over F P) (hb : Pos b) (h : b ≤ a) :
    Rate (total flux P a b) (rows F P a b) := by
  eta_expand
  simp only [rows_eq]
  exact Rate.kron (fun i => row_rate (hp i) (hb i) (h i))

public lemma jets_rate (hp : Over F P) (hb : Pos b) (h : b ≤ a) :
    Rate (total toll P a b) (jets F P a b) :=
  Rate.kron (fun i => short_rate (hp i) (hb i) (h i))

public lemma T_rate (hp : Over F P) (ha : Pos a) :
    Rate (overhead P a) (T F P a) := by
  rw [← show rows F P a a = T F P a from funext fun _ => rows_full]
  exact rows_rate hp ha le_rfl

public lemma D_rate (hp : Over F P) (ha : Pos a) :
    Rate (overhead P a) (D F P a) :=
  Rate.kron (fun i => back_rate (hp i) (ha i))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.Axis
