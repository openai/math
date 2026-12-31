module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Space.Gauge.Soft
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ApartMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutZone
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutNominal
public import OAI.NumberTheory.Langlands.RawPP.Height.CutHeight

/-!
# Positive finite-height inner cut from overlap optimization

Suppose `I` has finite height. Suppose `C` maximizes
`|I ∩ C| - l|C|` among cuts of a flat ambient B fresh for a
given parameter (B and C themselves fresh, competitors inside B
and fresh, l nonnegative), and this score is positive.
Then some nonzero subobject of `C` has finite height.

Use insertion sorting of fresh copies as in the manuscript,
testing against a third cut `C`. Rather than approximate the
whole flag of optimizers we bound the excesses over `C` on the
tail (a quadratic LLN bound). A penalty limit then suffices.
"Fresh copies" means relocating so as to test optimality against
the required cuts from the previous stage (via freshness for that
parameter), not that the copies have pairwise disjoint supports.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open _root_.Filter
open scoped ENNReal Topology

namespace Space.Gauge

variable {S : Space} {h : S.Gauge} {B C I : Cut S} {n j : ℕ}
  {a b l : ℝ}

lemma tendsto_soft_left (h : S.Gauge) (C : Cut S) (hb : 0 ≤ b) :
    Tendsto (fun a => ENNReal.ofReal (h.soft a b C)) atTop
      (𝓝 (⨅ Y, ⨅ _ : Y ≤ C, h.penalty 0 b C Y)) := by
  -- dual to tendsto_soft_bid in SoftLimit
  have bound := Cut.le_axis.mpr C.in_keys
  have e := MinObjective.tendsto_penalty_trunc _
    (h.penalty_objective le_rfl hb C) (drift_objective zero_le_one le_rfl C)
    (h.penalty_inf le_rfl hb (h.flat_axis _) bound)
    (fun W => ENNReal.ofReal_le_ofReal (drift_inf zero_le_one le_rfl bound W))
  simp only [drift, zero_mul, one_mul, add_zero, ENNReal.ofReal_eq_zero, Cut.gap_nonpos] at e
  apply e.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [ofReal_soft]
  refine iInf_congr fun Y => ?_
  rw [penalty, zero_mul, zero_add, add_assoc, ← ENNReal.ofReal_mul ht,
    penalty, ENNReal.ofReal_add (mul_nonneg ht (Y.gap_nonneg C)) (mul_nonneg hb (C.gap_nonneg Y)),
    add_comm (ENNReal.ofReal (b * C.gap Y))]

variable {A : ℕ → Cut S}

private def insertCopy (A : ℕ → Cut S) (J : Cut S) : ℕ → Cut S
  | 0 => A 0
  | i+1 => A (i+1) ⊔ (A i ⊓ J)

section
variable {M : Type} [AddCommMonoid M] (f : Cut S → M)

/-- Tail sum on a finite flag. -/
private def rest (A : ℕ → Cut S) (n j : ℕ) :=
  ∑ i ∈ Finset.Ioc j n, f (A i)

private lemma rest_self (A : ℕ → Cut S) (n : ℕ) : rest f A n n = 0 := by
  simp [rest]

private lemma rest_unroll (hj : j < n) :
    rest f A n j = f (A (j+1)) + rest f A n (j+1) := by
  rw [rest, rest, ← Finset.insert_Ioc_add_one_left_eq_Ioc hj, Finset.sum_insert (by simp)]

/-- Insertion inequality by a sequence of join/meet comparisons. -/
private lemma rest_insert [PartialOrder M] [IsOrderedAddMonoid M]
    (hsub : ∀ X Y, f (X ⊔ Y) + f (X ⊓ Y) ≤ f X + f Y)
    (dec : Antitone A) (last : A (n+1) = ⊥) (J : Cut S) (hj : j ≤ n) :
    rest f (insertCopy A J) (n+1) j ≤ rest f A n j + f (A j ⊓ J) := by
  induction hj using Nat.decreasingInduction with
  | self =>
    rw [rest_unroll f (Nat.lt_succ_self n), rest_self, rest_self,
      insertCopy, last, bot_sup_eq, zero_add, add_zero]
  | of_succ j hj ih =>
    rw [rest_unroll f (Nat.lt_succ_of_lt hj), insertCopy]
    refine le_trans (add_le_add_right ih _) ?_
    have e := hsub (A (j+1)) (A j ⊓ J)
    rw [←inf_assoc, inf_of_le_left (dec (Nat.le_succ j))] at e
    rw [add_comm (rest ..), ← add_assoc, rest_unroll f hj, add_right_comm (f (A (j+1)))]
    exact add_le_add_left e _

end

/-- LLN upper barrier for a tail `t` at cut after index `j`. -/
private def bound (q k l n j t : ℝ) : Prop :=
  k * t ≤ ((n*l-j+k)^2+n)*q

section
variable {q k n' j' t u v : ℝ}

private lemma bound_zero (hq : 0 ≤ q) (hn : 0 ≤ n') :
    bound q k l n' j' 0 := by
  rw [bound, mul_zero]; positivity

private lemma bound_boundary (hq : 0 ≤ q) (hn : 0 ≤ n') (hk : 0 ≤ k) (hl : 0 ≤ l)
    (p : bound q k l n' 0 t) (e : v ≤ t + l*q) :
    bound q k l (n'+1) 0 v := by
  unfold bound at *
  have hx : 0 ≤ 2*n'*l^2 + k*l + l^2 + 1 := by positivity
  linarith only [p, mul_le_mul_of_nonneg_left e hk, mul_nonneg hx hq]

private lemma bound_neighbor (hq : 0 ≤ q) (hk : 0 ≤ k) (hl : 0 ≤ l) (hl' : l ≤ 1)
    (pt : bound q k l n' j' t) (pu : bound q k l n' (j'+1) u)
    (e : v ≤ u + l*(t-u)) :
    bound q k l (n'+1) (j'+1) v := by
  unfold bound at *
  have hx : 0 ≤ 1 - l + l^2 := add_nonneg (sub_nonneg.mpr hl') (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left e hk,
    mul_le_mul_of_nonneg_left pt hl, mul_le_mul_of_nonneg_left pu (sub_nonneg.mpr hl'),
    mul_nonneg hx hq]

private lemma bound_center (hq : 0 ≤ q) (hk : 1 ≤ k)
    (hn : n' = k^2) (hj : j' ≤ n'*l) (hj' : n'*l ≤ j'+1)
    (p : bound q k l n' j' t) : t ≤ 5*k*q := by
  unfold bound at p
  have h : (n'*l-j'+k)^2 ≤ (2*k)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  apply le_of_mul_le_mul_left _ (show 0 < k by linarith)
  have e : (n'*l-j'+k)^2+n' ≤ 5*k^2 := by linarith
  linarith only [p, mul_le_mul_of_nonneg_right e hq]

end

variable {α : Type} [MulAction Sym α] {w : α} (flat : h.Flat B) (hc : C ≤ B)
  (sep : Apart w (B, C))
  (opt : ∀ Z, Z ≤ B → Apart w Z →
    (Z ⊓ I).rk - l * Z.rk ≤ (C ⊓ I).rk - l * C.rk)

include flat hc sep opt in
/-- Relocate so that optimality applies against `A i ⊔ C`. -/
private lemma copy_step (hb : 0 ≤ b) (inB : ∀ i, A i ≤ B) :
    ∃ J : Cut S, h.penalty 0 b C (B ⊓ J) ≤ h.penalty 0 b C I ∧
      ∀ i, (A i ⊓ J).gap C ≤ l * (A i).gap C := by
  let Z := fun i => A i ⊔ C
  have supp : Supported Z :=
    (supported_pi (Cardinal.mk_nat.le.trans Cardinal.aleph0_le_continuum)).mpr
      fun i => (Z i).supported
  obtain ⟨g, away, fixed⟩ := supp.relocate_fix sep
  have fb : g • B = B := congr_arg Prod.fst fixed
  have fc : g • C = C := congr_arg Prod.snd fixed
  let J := g⁻¹ • I
  have fj : g • J = I := smul_inv_smul _ _
  refine ⟨J, ?_, fun i => ?_⟩
  · rw [inf_comm]
    refine (h.penalty_inf le_rfl hb flat hc J).trans ?_
    rw [← h.penalty_smul g, fc, fj]
  have zi : g • Z i ≤ B := ((Cut.smul_le_smul g).mpr (sup_le (inB i) hc)).trans fb.le
  have high : (Z i ⊓ J).rk - l * (Z i).rk ≤ (C ⊓ J).rk - l * C.rk := by
    rw [← Cut.rk_smul g (Z i), ← Cut.rk_smul g (Z i ⊓ J), ← Cut.rk_smul g (C ⊓ J),
      Cut.smul_inf, Cut.smul_inf, fc, fj]
    exact opt _ zi (away.symm.apply i)
  calc
    _ ≤ (Z i ⊓ J).gap (C ⊓ J) :=
      Cut.gap_mono (inf_le_inf_right _ le_sup_left) inf_le_left
    _ ≤ _ := by
      rw [Cut.gap_of_ge (inf_le_inf_right _ le_sup_right), Cut.gap_eq]
      change (Z i ⊓ J).rk - (C ⊓ J).rk ≤ l * ((Z i).rk - C.rk)
      linarith only [high]

variable (hl : 0 ≤ l)
include flat hc sep opt hl in
/-- Sort `n` fresh copies. -/
private lemma sort_copies (hl' : l ≤ 1) (hb : 0 ≤ b) {k : ℝ} (hk : 0 ≤ k) (n : ℕ) :
    ∃ A : ℕ → Cut S, Antitone A ∧ A 0 = B ∧ A (n+1) = ⊥ ∧
      rest (h.penalty 0 b C) A n 0 ≤ n • h.penalty 0 b C I ∧
      ∀ j ≤ n, bound (B.gap C) k l n j (rest (·.gap C) A n j) := by
  have hq := B.gap_nonneg C
  induction n with
  | zero =>
    refine ⟨fun i => if i = 0 then B else ⊥, antitone_nat_of_succ_le ?_,
      rfl, rfl, by rw [rest_self, zero_smul], ?_⟩
    · intro i; simp
    rintro _ hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    rw [rest_self]; exact bound_zero hq (Nat.cast_nonneg _)
  | succ n ih =>
    obtain ⟨A, dec, first, last, total, good⟩ := ih
    obtain ⟨J, cost, excess⟩ := copy_step flat hc sep opt hb (A := A)
      fun i => (dec (Nat.zero_le i)).trans first.le
    refine ⟨insertCopy A J, antitone_nat_of_succ_le ?_, first, ?_, ?_, ?_⟩
    · rintro (_|i)
      · exact sup_le (dec (Nat.le_succ 0)) inf_le_left
      · exact sup_le_sup (dec (Nat.le_succ _)) (inf_le_inf_right _ (dec (Nat.le_succ _)))
    · exact le_bot_iff.mp (sup_le ((dec (Nat.le_succ _)).trans last.le)
        (inf_le_of_left_le last.le))
    · refine (rest_insert _ (h.penalty_objective le_rfl hb C).submod dec last J
        (Nat.zero_le n)).trans ?_
      rw [first, succ_nsmul]
      exact add_le_add total cost
    intro j hj
    rcases hj.eq_or_lt with (rfl|lt)
    · rw [rest_self]
      exact bound_zero hq (Nat.cast_nonneg _)
    have le : j ≤ n := Nat.lt_succ_iff.mp lt
    have sub (X Y : Cut S) :
        (X ⊔ Y).gap C + (X ⊓ Y).gap C ≤ X.gap C + Y.gap C := by
      simpa using X.gap_sup_add_gap_inf C Y C
    have step := (rest_insert (·.gap C) sub dec last J le).trans (add_le_add_right (excess j) _)
    have prev := good j le
    rw [Nat.cast_succ]
    cases j with
    | zero =>
      rw [Nat.cast_zero] at prev ⊢
      rw [first] at step
      exact bound_boundary hq (Nat.cast_nonneg n) hk hl prev step
    | succ j =>
      rw [Nat.cast_succ] at prev ⊢
      refine bound_neighbor hq hk hl hl' (good j (le_of_lt le)) prev ?_
      rw [rest_unroll _ le, add_sub_cancel_right]
      exact step

/-- Lower bound sum of costs by soft penalty over tail minus excess term. -/
private lemma soft_tail (ha : 0 ≤ a) (hb : 0 ≤ b) {c : ℝ} (hc' : 0 ≤ c)
    (total : rest (h.penalty 0 b C) A n 0 ≤ ENNReal.ofReal c) (hj : j ≤ n) :
    (n-j : ℝ) * h.soft a b C ≤ c + a * rest (·.gap C) A n j := by
  have tail : rest (h.penalty 0 b C) A n j ≤ ENNReal.ofReal c := by
    refine le_trans ?_ total
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ioc_subset_Ioc_left (Nat.zero_le j)) (fun _ _ _ => bot_le)
  rw [rest, Finset.mul_sum]
  have pos (i) : 0 ≤ a * (A i).gap C := mul_nonneg ha ((A i).gap_nonneg C)
  have nn : 0 ≤ ∑ i ∈ Finset.Ioc j n, a * (A i).gap C := Finset.sum_nonneg fun i _ => pos i
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hc' nn)).mp
  rw [ENNReal.ofReal_add hc' nn, ENNReal.ofReal_sum_of_nonneg (fun i _ => pos i)]
  refine le_trans ?_ (add_le_add_left tail _)
  rw [← Nat.cast_sub hj, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ← nsmul_eq_mul, ← Nat.card_Ioc, ← Finset.sum_const, rest, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => (h.soft_le_penalty a b C (A i)).trans ?_
  rw [penalty_def, penalty_def, drift, drift, zero_mul, zero_add,
    ENNReal.ofReal_add (pos i) (mul_nonneg hb (C.gap_nonneg _)), add_assoc,
    add_comm (ENNReal.ofReal (a * _))]

include flat hc sep opt hl

private lemma sorting_bound (hl' : l ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {c : ℝ} (pc : 0 ≤ c) (cost : h.penalty 0 b C I ≤ ENNReal.ofReal c) :
    h.soft a b C * (1-l) ≤ c := by
  have hq := B.gap_nonneg C
  by_contra! fail
  -- Choose a sufficiently large square.
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1
    (5*a*B.gap C / (h.soft a b C * (1-l) - c)))
  obtain ⟨pm, big⟩ := max_lt_iff.mp hm
  have m0 : 0 < (m : ℝ) := lt_trans zero_lt_one pm
  rw [div_lt_iff₀ (sub_pos.mpr fail)] at big
  let n := m^2
  have hn : (n : ℝ) = m^2 := Nat.cast_pow ..
  let j := ⌊(n:ℝ)*l⌋₊
  have hj : (j:ℝ) ≤ n*l := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hl)
  have le : j ≤ n := by
    exact_mod_cast hj.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hl')
  obtain ⟨A, _, _, _, total, good⟩ := sort_copies flat hc sep opt hl hl' hb m0.le n
  -- Copies force a small excess on the tail.
  have small := bound_center hq pm.le hn hj (Nat.lt_floor_add_one _).le (good j le)
  have total' : rest (h.penalty 0 b C) A n 0 ≤ ENNReal.ofReal (n*c) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul]
    exact total.trans (nsmul_le_nsmul_right cost n)
  have upper : ((n:ℝ) - n*l) * h.soft a b C ≤ n*c + a * (5*m*B.gap C) := by
    refine (mul_le_mul_of_nonneg_right (sub_le_sub_left hj _) h.soft_nonneg).trans ?_
    exact (soft_tail ha hb (mul_nonneg (Nat.cast_nonneg _) pc) total' le).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left small ha) _)
  rw [hn] at upper
  linarith only [upper, mul_lt_mul_of_pos_left big m0]

/-- Local finiteness from an overlap maximizer against fresh competitors. -/
theorem low_fee (hi : h.cut I ≠ ∞) (hpos : l * C.rk < (C ⊓ I).rk) :
    ∃ X ≤ C, 0 < X.rk ∧ h.cut X ≠ ∞ := by
  have lt : l < 1 := by
    by_contra! ge
    exact hpos.not_ge ((Cut.rk_mono inf_le_left).trans (le_mul_of_one_le_left C.rk_nonneg ge))
  have hp := sub_pos.mpr lt
  let c := (h.cut I).toReal
  have cp : 0 ≤ c := ENNReal.toReal_nonneg
  obtain ⟨b, hb⟩ := exists_gt (c / ((C ⊓ I).rk - l * C.rk))
  have bp := lt_of_le_of_lt (div_nonneg cp (sub_pos.mpr hpos).le) hb
  rw [div_lt_iff₀ (sub_pos.mpr hpos)] at hb
  let r := (c + b*C.gap I)/(1-l)
  have rp : 0 ≤ r := div_nonneg (add_nonneg cp (mul_nonneg bp.le (C.gap_nonneg I))) hp.le
  have rs : r < b*C.rk := by
    apply (div_lt_iff₀ hp).mpr
    rw [Cut.gap_def]
    linarith only [hb]
  have paid : h.penalty 0 b C I ≤ ENNReal.ofReal (c + b*C.gap I) := by
    rw [penalty_def, drift, zero_mul, zero_add,
      ENNReal.ofReal_add cp (mul_nonneg bp.le (C.gap_nonneg I))]
    rw [show c = (h.cut I).toReal from rfl, ENNReal.ofReal_toReal hi]
  have low : (⨅ Y, ⨅ _ : Y ≤ C, h.penalty 0 b C Y) < ENNReal.ofReal (b*C.rk) := by
    refine lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg rp).mpr rs)
    apply le_of_tendsto (h.tendsto_soft_left C bp.le)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hp).mpr
      (sorting_bound flat hc sep opt hl lt.le ha bp.le
        (add_nonneg cp (mul_nonneg bp.le (C.gap_nonneg I))) paid))
  simp only [iInf_lt_iff] at low
  obtain ⟨X, hX, v⟩ := low
  refine ⟨X, hX, ?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.cut_le_penalty.trans v.le)⟩
  by_contra! neg
  rw [penalty_def, drift, zero_mul, zero_add, Cut.gap_of_ge hX] at v
  exact v.not_ge (le_trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (by linarith) bp.le)) le_add_self)

end Space.Gauge

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
