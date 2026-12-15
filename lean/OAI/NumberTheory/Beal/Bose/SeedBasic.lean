module
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Prime.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal
open Filter Real
open scoped Topology

namespace Seed

/-- Field size in one slot (`n+1` is extension degree). -/
def q (p : Nat.Primes) (n : ℕ) : ℕ := p.val ^ (n + 1)

variable (p : Nat.Primes) (n : ℕ)

theorem one_lt_q : 1 < q p n :=
  one_lt_pow₀ p.property.one_lt (Nat.succ_ne_zero _)

instance : NeZero (q p n) := ⟨(lt_trans zero_lt_one (one_lt_q p n)).ne'⟩

section Labels
variable (A : Type) [Field A] [CharZero A] [IsAlgClosed A]
variable {p n}

/-- Primitive root of order `q p n - 1`. -/
def root (p : Nat.Primes) (n : ℕ) : A :=
  haveI : NeZero (q p n - 1) := ⟨(Nat.sub_pos_of_lt (one_lt_q p n)).ne'⟩
  (HasEnoughRootsOfUnity.exists_primitiveRoot A (q p n - 1)).choose

theorem root_isPrimitiveRoot (p : Nat.Primes) (n : ℕ) :
    IsPrimitiveRoot (root A p n) (q p n - 1) :=
  haveI : NeZero (q p n - 1) := ⟨(Nat.sub_pos_of_lt (one_lt_q p n)).ne'⟩
  (HasEnoughRootsOfUnity.exists_primitiveRoot A (q p n - 1)).choose_spec

/-- Single slot value, with label `0` duplicating label `1`. -/
def slot (x : Fin (q p n)) : A :=
  root A p n ^ (x.val - 1)

/-- Teich list; restore zero. -/
def teich (x : Fin (q p n)) : A :=
  if x = 0 then 0 else slot A x

theorem slot_pow (x : Fin (q p n)) : slot A x ^ (q p n - 1) = 1 := by
  rw [slot, pow_right_comm, (root_isPrimitiveRoot A p n).pow_eq_one, one_pow]

theorem slot_finOrder (x : Fin (q p n)) : IsOfFinOrder (slot A x) :=
  isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, Nat.sub_pos_of_lt (one_lt_q p n), slot_pow A x⟩

theorem slot_ne_zero (x : Fin (q p n)) : slot A x ≠ 0 := by
  intro h
  have := slot_pow A x
  rw [h, zero_pow (Nat.sub_pos_of_lt (one_lt_q p n)).ne'] at this
  exact zero_ne_one this

theorem slot_integral (x : Fin (q p n)) : IsIntegral ℤ (slot A x) :=
  IsIntegral.of_pow (Nat.sub_pos_of_lt (one_lt_q p n)) (by
    rw [slot_pow]
    exact isIntegral_one)

@[simp] theorem teich_zero : teich A (0 : Fin (q p n)) = 0 := ite_eq_left rfl

theorem teich_pow (x : Fin (q p n)) : teich A x ^ q p n = teich A x := by
  unfold teich
  split
  · exact zero_pow (NeZero.ne _)
  · calc
      slot A x ^ q p n = slot A x ^ (q p n - 1 + 1) := by
        rw [Nat.sub_add_cancel (one_lt_q p n).le]
      _ = slot A x := by rw [pow_succ, slot_pow, one_mul]

theorem teich_integral (x : Fin (q p n)) : IsIntegral ℤ (teich A x) := by
  unfold teich
  split
  · exact isIntegral_zero
  · exact slot_integral A x

theorem teich_injective : Function.Injective (teich A (p := p) (n := n)) := by
  intro x y h
  unfold teich at h
  split_ifs at h with hx hy hy
  · exact hx.trans hy.symm
  · exact False.elim (slot_ne_zero A y h.symm)
  · exact False.elim (slot_ne_zero A x h)
  have hx' : x.val ≠ 0 := by simpa using hx
  have hy' : y.val ≠ 0 := by simpa using hy
  have hxy : x.val - 1 = y.val - 1 :=
    (root_isPrimitiveRoot A p n).pow_inj (by omega) (by omega) h
  exact Fin.ext (by omega)

end Labels

/-- Prime cutoff. -/
def cutoff (b : ℝ) : ℕ := ⌊√(√b)⌋₊

abbrev Index (b : ℝ) := {p : Nat.Primes // p.val < cutoff b}

scoped instance (b : ℝ) : Finite (Index b) :=
  Finite.of_injective (fun x => (⟨x.val.val, x.property⟩ : Fin (cutoff b)))
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg Fin.val h))

end Seed

/-- Common seed alphabet for zoom index b. -/
def Seed (b : ℝ) := ∀ p : Seed.Index b, Fin (Seed.q p.val (Seed.cutoff b))

namespace Seed
variable {b : ℝ}

instance : Finite (Seed b) := by unfold Seed; infer_instance
instance : Nonempty (Seed b) := by unfold Seed; infer_instance

local instance (b : ℝ) : Fintype (Index b) := Fintype.ofFinite _

section Value

variable (A : Type) [Field A] [CharZero A] [IsAlgClosed A]

/-- Seed value, a root of unity. -/
def value (x : Seed b) : A := ∏ p, slot A (x p)

theorem value_eq (x : Seed b) [Fintype (Index b)] : value A x = ∏ p, slot A (x p) := by
  unfold value
  congr
  exact Subsingleton.elim ..

theorem value_finOrder (x : Seed b) : IsOfFinOrder (value A x) :=
  Finset.prod_induction _ IsOfFinOrder (fun _ _ => IsOfFinOrder.mul)
    (by simp) (fun _ _ => slot_finOrder A _)

theorem value_integral (x : Seed b) : IsIntegral ℤ (value A x) :=
  Finset.prod_induction _ (IsIntegral ℤ) (fun _ _ => IsIntegral.mul)
    isIntegral_one (fun _ _ => slot_integral A _)

@[simp] theorem norm_embedding_value (σ : A →+* ℂ) (x : Seed b) :
    ‖σ (value A x)‖ = 1 := by
  apply IsOfFinOrder.norm_eq_one
  obtain ⟨n, hn, h⟩ := (value_finOrder A x).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, h, map_one]⟩

end Value

theorem tends_cutoff : Tendsto cutoff atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_sqrt_atTop.comp tendsto_sqrt_atTop)

private theorem sqrt_sqrt_pow (hb : 0 ≤ b) : √(√b) ^ 4 = b := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_sqrt (sqrt_nonneg _), sq_sqrt hb]

private theorem log_card_le (hb : 1 ≤ cutoff b) :
    log (Nat.card (Seed b)) ≤ 2 * (cutoff b : ℝ) ^ 3 := by
  let d : ℝ := cutoff b
  have hd : 1 ≤ d := by unfold d; exact_mod_cast hb
  have hpos : 0 ≤ d := zero_le_one.trans hd
  have hc : (Fintype.card (Index b) : ℝ) ≤ d := by
    have h : Fintype.card (Index b) ≤ Fintype.card (Fin (cutoff b)) :=
      Fintype.card_le_of_injective (fun x => ⟨x.val.val, x.property⟩)
        (fun _ _ h => Subtype.ext (Subtype.ext (congrArg Fin.val h)))
    rw [Fintype.card_fin] at h
    unfold d; exact_mod_cast h
  unfold Seed
  rw [Nat.card_pi, Nat.cast_prod, log_prod (fun _ _ => Nat.cast_ne_zero.mpr Nat.card_pos.ne')]
  refine le_trans (b := ∑ _ : Index b, 2 * d * d) (Finset.sum_le_sum fun i _ => ?_) ?_
  · rw [Nat.card_fin, q, Nat.cast_pow, log_pow, Nat.cast_add, Nat.cast_one]
    change (d + 1) * log _ ≤ _
    exact mul_le_mul_of_nonneg_right (by linarith : d + 1 ≤ 2 * d) hpos |>.trans' <|
      mul_le_mul_of_nonneg_left
        ((log_le_self (Nat.cast_nonneg _)).trans (by unfold d; exact_mod_cast i.property.le))
        (add_nonneg hpos zero_le_one)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*d*d)).trans_eq
      (by change _ = 2 * d ^ 3; ring)

theorem tends_log_card : Tendsto (fun b => log (Nat.card (Seed b)) / b) atTop (𝓝 0) := by
  have hu : Tendsto (fun b => 2 / (cutoff b : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tends_cutoff)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    have hc : 1 ≤ Nat.card (Seed b) := Nat.card_pos
    exact div_nonneg (log_nonneg (by exact_mod_cast hc)) hb
  · filter_upwards [eventually_gt_atTop (0 : ℝ),
      tends_cutoff.eventually (eventually_ge_atTop 1)] with b hb hd
    have hd' : 0 < (cutoff b : ℝ) := by exact_mod_cast hd
    rw [div_le_div_iff₀ hb hd']
    calc
      _ ≤ (2 * (cutoff b : ℝ) ^ 3) * cutoff b :=
        mul_le_mul_of_nonneg_right (log_card_le hd) hd'.le
      _ = 2 * (cutoff b : ℝ) ^ 4 := by ring
      _ ≤ 2 * b :=
        mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ hd'.le (Nat.floor_le (sqrt_nonneg _)) 4).trans_eq
            (sqrt_sqrt_pow hb.le)) (by norm_num)

theorem tends_q (p : Nat.Primes) :
    Tendsto (q p) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt p.property.one_lt).comp
    (tendsto_atTop_mono (f := id) (g := fun n => n+1) (fun _ => Nat.le_succ _) tendsto_id)

theorem tends_div_q (p : Nat.Primes) :
    Tendsto (fun b : ℝ => b / (q p (cutoff b) : ℝ)) atTop (𝓝 0) := by
  have hn : Tendsto (fun b => cutoff b + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_succ _) tends_cutoff
  have hu := (tendsto_pow_const_div_const_pow_of_one_lt 4
    (by exact_mod_cast p.property.one_lt : 1 < (p.val : ℝ))).comp hn
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    exact div_nonneg hb (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    simp only [Function.comp_apply, q, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
    exact div_le_div_of_nonneg_right
      ((sqrt_sqrt_pow hb).symm.le.trans <|
        pow_le_pow_left₀ (sqrt_nonneg _) (Nat.lt_floor_add_one _).le _)
      (by positivity)

end Seed
end OAI.NumberTheory.Beal
