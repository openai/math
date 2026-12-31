module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobRCone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierScale
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleOps
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SobRExtend -- internal
import Mathlib.Data.Set.Finite.List

-- internal

/-!
# Intrinsic derivative criterion and recovery operator

Recursive recovery: write u as low u plus primitives of dp u.
Thus we recursively need to recover u and each dp u, with one fewer
derivative. Use narrower cones to iterate within a patch. For locality
and assembly, we use the gluing infrastructure from `Sob.R.Extend`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.ConeCover

set_option autoImplicit false

open scoped Price

open RUniversal -- internal

variable {d : ℕ}

/-- Word of length at most n. -/
public abbrev Word (d n : ℕ) := { w : List (Fin d) // w.length ≤ n }

public instance (d n : ℕ) : Finite (Word d n) := /-impl-/
  List.finite_length_le (Fin d) n

-- begin internal

section
variable {k : ℕ} {u : D d} {s : Set (X d)}

section Recursive

variable (a : Stub d) {n : ℕ}

def shorter (w : Word d n) : Word d (n+1) := ⟨w.val, Nat.le_succ_of_le w.property⟩
def longer (i : Fin d) (w : Word d n) : Word d (n+1) := ⟨w.val ++ [i], by simpa using w.property⟩

def restore : (m : ℕ) → (Word d m → D d) → D d
  | 0, f => f ⟨[], le_rfl⟩
  | m+1, f =>
      a.low 0 (restore m (f ∘ shorter)) +
      ∑ i, a.prim i (restore m (f ∘ longer i))

theorem conj_restore (f : Word d n → D d) :
    conjD (restore a n f) = restore a n (fun w => conjD (f w)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [restore, conjD_add, conj_sum, Stub.conjD_low, Stub.conjD_prim, ih]
    rfl

theorem decompose (v : D d) :
    a.low 0 v + ∑ i, a.prim i (dp i v) = v := by
  simp_rw [← Stub.dp_prim]
  rw [a.prim_div, add_sub_cancel]

theorem restore_match {c : ConeCover d} (hc : c.Valid s) (i : Fin c.N)
    (ha : a.shifts ⊆ (c.stub i).shifts)
    {r : ℝ} (hr : r + n * a.size ≤ 8 * (c.stub i).size)
    {f : Word d n → D d}
    (h : ∀ w, Match s (f w) (w.val.foldr dp u)) :
    Match (zone c i s r) (restore a n f) u := by
  induction n generalizing r u with
  | zero => exact to_zone c i (h ⟨[], le_rfl⟩) _
  | succ n ih =>
    have hp := a.size_pos
    have hr' : r + a.size + n * a.size ≤ 8 * (c.stub i).size := by price only [hr]
    have step := reads_zone c i hc ha le_rfl
      (le_trans (le_add_of_nonneg_right (by positivity)) hr')
    rw [restore, ← decompose a u]
    refine ((ih hr' (fun w => h (shorter w))).low step 0).add
      (.sum (fun j => (ih hr' ?_).prim step j))
    intro w
    simpa only [Function.comp_apply, longer, List.foldr_append, List.foldr_cons, List.foldr_nil]
      using h (longer j w)

structure Gain (d : ℕ) where
  C : ℝ
  one : 1 ≤ C
  low : ∀ (a : Stub d) (j : ℝ), (tor d).Op j (tor d) (j+1) (a.low 0) (C * a.r⁻¹)
  prim : ∀ (a : Stub d) (j : ℝ) (i), (tor d).Op j (tor d) (j+1) (a.prim i) (C * a.r⁻¹)

theorem gain_exists (d : ℕ) : Nonempty (Gain d) := by
  obtain ⟨A, hA, b⟩ := Stub.sym_decay d 0 1
  obtain ⟨B, hB, p⟩ := Stub.primSym_decay d 0
  refine ⟨1+A+B, by price only [hA, hB], fun a j => ?_, fun a j i => ?_⟩
  · refine op_multiplier (u := fun k => a.sym 0 (lat k)) (fun k => ?_)
    have h := b a 0 [] le_rfl (lat k)
    simp only [pow_one, pow_zero, inv_one, List.length_nil, mul_one, one_smul] at h
    rw [show j - (j+1) = -1 by ring, Real.rpow_neg_one, wt]
    refine h.trans ?_
    price only [hB, a.pos, br_pos (lat k)]
  · refine op_multiplier (u := fun k => a.primSym i (lat k)) (fun k => ?_)
    have h := p a i [] le_rfl (lat k)
    simp only [List.length_nil, zero_add, pow_one] at h
    rw [show j - (j+1) = -1 by ring, Real.rpow_neg_one, wt]
    refine h.trans ?_
    price only [hA, hB, a.pos, br_pos (lat k), show a.size ≤ 1 from a.small]

variable (g : Gain d)

theorem restore_op {E : Type} [AddCommGroup E] [Module ℂ E] {S : HScale E}
    {j : ℝ} {f : E → Word d n → D d}
    (hf : ∀ w, S.Op j (tor d) j (fun x => f x w) 1) :
    S.Op j (tor d) (j+n) (fun x => restore a n (f x))
      (((1+d)*(g.C * a.r⁻¹)) ^ n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, add_zero, pow_zero]
    exact hf ⟨[], le_rfl⟩
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, pow_succ', mul_assoc, add_mul, one_mul]
    exact plus
      ((g.low a _).comp (ih (f := fun x => f x ∘ shorter) (fun w => hf (shorter w))))
      (plus_all (fun i => (g.prim a _ i).comp
        (ih (f := fun x => f x ∘ longer i) (fun w => hf (longer i w)))))

end Recursive

section Shrinking
open scoped VPrice

variable (a : Stub d) (n : ℕ)

def factor (m : ℕ) : ℝ := (1+m)⁻¹
theorem factor_pos : 0 < factor n := by unfold factor; positivity
theorem factor_le_one : factor n ≤ 1 := inv_le_one_of_one_le₀ (by simp)

def narrow : Stub d where
  v := factor n • a.v
  r := factor n * a.r
  pos := mul_pos (factor_pos n) a.pos
  small := by
    rw [norm_smul, Real.norm_of_nonneg (factor_pos n).le, ← mul_add]
    exact (mul_le_of_le_one_left a.size_pos.le (factor_le_one _)).trans a.small

theorem narrow_size : (narrow a n).size = factor n * a.size := by
  simp [narrow, Stub.size, norm_smul, abs_of_pos (factor_pos n), mul_add]

theorem narrow_shifts : (narrow a n).shifts ⊆ a.shifts := by
  rintro _ ⟨t, ht, w, hw, rfl⟩
  refine ⟨t * factor n, ⟨mul_pos ht.1 (factor_pos n),
    (mul_le_of_le_one_left (factor_pos n).le ht.2).trans (factor_le_one n)⟩, (factor n)⁻¹ • w, ?_, ?_⟩
  · change dist w (factor n • a.v) ≤ factor n * a.r at hw
    vprice only [hw, factor_pos n]
  · rw [mul_smul, smul_inv_smul₀ (factor_pos n).ne']

variable (g : Gain d)

def toll (k : ℕ) : ℝ := ((1+d) * g.C * (1+k)) ^ k

theorem one_le_base (k : ℕ) : 1 ≤ (1+d) * g.C * (1+k) :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by simp) g.one) (by simp)

theorem toll_pos (k : ℕ) : 0 < toll g k :=
  pow_pos (zero_lt_one.trans_le (one_le_base g k)) _

theorem narrow_price (h : n ≤ k) :
    ((1+d)*(g.C * (narrow a n).r⁻¹)) ^ n ≤ toll g k * penalty a k := by
  have hr := (one_le_inv₀ a.pos).mpr (a.r_le_size.trans a.small)
  rw [show (narrow a n).r⁻¹ = (1+n)*a.r⁻¹ by simp [narrow, factor, mul_comm],
    ← mul_assoc, ← mul_assoc, mul_pow]
  have hc := zero_lt_one.trans_le g.one
  have hp := a.pos
  refine mul_le_mul ?_ (pow_le_pow_right₀ hr (by omega)) (by positivity) (toll_pos g k).le
  refine (pow_le_pow_right₀ (one_le_base g n) h).trans ?_
  unfold toll
  gcongr

end Shrinking

def base (d k : ℕ) := labor d k * toll (Classical.choice (gain_exists d)) k

variable (n : ℕ) in
theorem words_bd {j B} {f : Word d n → D d} (hn : n ≤ k) (hb : 0 ≤ B)
    (h : ∀ w, (tor d).Bd j (f w) B) :
    ((tor d).pi (Word d n)).Bd j f (Real.sqrt (Nat.card (Word d k)) * B) := by
  have card : Nat.card (Word d n) ≤ Nat.card (Word d k) :=
    Nat.card_le_card_of_injective (fun w => ⟨w.val, w.property.trans hn⟩)
      (fun _ _ he => Subtype.ext (congrArg (fun w : Word d k => w.val) he))
  let := Fintype.ofFinite (Word d n)
  refine (HScale.bd_pi_finite h).mono ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hb]
  gcongr

end

-- end internal

/-- Recover a distribution in a domain from arbitrary extensions of its derivatives.
Depends only on cover (not domain). -/
public def recover (c : ConeCover d) (n : ℕ) : (Word d n → D d) → D d := /-impl-/
  fun f => glue c fun a => restore (narrow a n) n f

-- begin internal

variable {k : ℕ} (c : ConeCover d) (n : ℕ) in
theorem recover_est {j : ℝ} (hj : |j| + n ≤ k) :
    ((tor d).pi (Word d n)).Op j (tor d) (j + n)
      (recover c n) (base d k * c.loss k) := by
  refine glue_op c (by price only [hj]) (toll_pos ..)
    (fun a => (restore_op (narrow a n) _ (f := id) (fun w => ?_)).mono
      (narrow_price _ _ _ (by price only [hj])))
  exact {
    add := fun _ _ => rfl
    smul := fun _ _ _ => rfl
    bd := fun hx => by rw [one_mul]; exact hx.eval w
  }

-- end internal

public section

/-- A constant depending only on dimension and order bound. -/
def recConst (d k : ℕ) : ℝ := /-impl-/
  max (max 1 (base d k))
    (extConst d k * base d k * Real.sqrt (Nat.card (Word d k)))

theorem one_le_recConst (d k : ℕ) : 1 ≤ recConst d k := /-impl-/
  (le_max_left ..).trans (le_max_left ..)

theorem recover_op (c : ConeCover d) (n k : ℕ) {j : ℝ} (hj : |j| + n ≤ k) :
    ((tor d).pi (Word d n)).Op j (tor d) (j + n)
      (c.recover n) (recConst d k * c.loss k) := /-impl-/
  (recover_est c n hj).mono
    (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_left ..))
      (zero_le_one.trans (c.one_le_loss _)))

-- State all guarantees on slow input for consistency.

theorem conjD_recover (c : ConeCover d) (n : ℕ) {f : Word d n → D d} (_hf : ∀ w, Slow (f w)) :
    conjD (c.recover n f) = c.recover n (fun w => conjD (f w)) := /-impl-/
  conj_glue c fun a => conj_restore (narrow a n) f

namespace Valid

variable {c : ConeCover d} {s : Set (X d)} {u : D d}

theorem eqIn_recover (h : c.Valid s) (hu : Slow u) (n : ℕ)
    {f : Word d n → D d} (hf : ∀ w, Slow (f w))
    (he : ∀ w, EqIn (f w) (w.val.foldr dp u) s) :
    EqIn (c.recover n f) u s := /-impl-/ by
  refine glue_id c hu (fun i => restore_match _ h i (narrow_shifts _ _) ?_
    (fun w => ⟨hf w, hu.dps w.val, he w⟩))
  rw [narrow_size, factor]
  price only [(c.stub i).size_pos]

/-- Domain Sobolev estimate from interior information: it suffices to bound
all derivatives up to `n` (including zeroth order), each by its own extension. -/
theorem intrinsic (h : c.Valid s) (hu : Slow u)
    (n k : ℕ) (j : ℝ) (hj : |j| + n ≤ k) (B : ℝ)
    (hd : ∀ w : List (Fin d), w.length ≤ n →
      ∃ v, (tor d).Bd j v B ∧ EqIn v (w.foldr dp u) s) :
    (tor d).Bd (j+n) (c.extend s u) (recConst d k * c.loss k ^2 * B) := /-impl-/ by
  choose f bd eq using fun w : Word d n => hd w.val w.property
  have hr := h.eqIn_recover hu n (fun w => (bd w).has.slow) eq
  have hb := (bd ⟨[], Nat.zero_le _⟩).nonneg
  have hrec := (recover_est c n hj).bd (words_bd n (by price only [hj] : n ≤ k) hb bd)
  rw [← extend_congr h hrec.has.slow hu hr]
  refine ((extend_op c s k (by price only [hj])).bd hrec).mono ?_
  calc _ = (extConst d k * base d k * Real.sqrt (Nat.card (Word d k))) * c.loss k ^ 2 * B := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right
         (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)) hb

theorem intrinsic_int (h : c.Valid s) (hu : Slow u) (n : ℕ) (B : ℝ)
    (hd : ∀ w : List (Fin d), w.length ≤ n →
      ∃ v, (tor d).Bd 0 v B ∧ EqIn v (w.foldr dp u) s) :
    (tor d).Bd n (c.extend s u) (recConst d n * c.loss n ^2 * B) := by
  simpa only [zero_add] using h.intrinsic hu n n 0 (by simp) B hd

end Valid
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.ConeCover
