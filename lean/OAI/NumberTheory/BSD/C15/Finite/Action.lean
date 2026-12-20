module

public import OAI.NumberTheory.BSD.C07.OK.Defs
public import OAI.NumberTheory.BSD.C15.Pencil.Section
public import OAI.NumberTheory.BSD.C15.Finite.Ladder
import OAI.NumberTheory.BSD.C15.Finite.Nonfixed
import OAI.NumberTheory.RankCircuits.EC.Extend
import OAI.NumberTheory.RankCircuits.EC.Metric

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C15.PK

open RankCircuits RankCircuits.EC Filter

-- Avoid speculative searches for ℂ-modules in Kalg-module problems.
attribute [-instance] IntermediateField.instSMulSubtypeMem IntermediateField.instMulActionSubtypeMem
  IntermediateField.instDistribMulActionSubtypeMem IntermediateField.instSMulWithZeroSubtypeMem
  IntermediateField.instMulActionWithZeroSubtypeMem IntermediateField.instModuleSubtypeMem
  IntermediateField.instAlgebraSubtypeMem

/-! ## Detecting an irrational coordinate -/

/-- Coordinate is finite and its residue nonfixed everywhere over q. -/
def Detect (o : Option Kalg) (q : Nat.Primes) : Prop :=
  ∃ α, o = some α ∧ PKInt (some q) α ∧ α ^ q.val - α ≠ 0 ∧ PKInt (some q) (α ^ q.val - α)⁻¹

theorem rational_of_not_detect {α : Kalg}
    (h : ∀ᶠ q in cofinite, ¬ Detect (some α) q) : ∃ r : ℚ, (r : Kalg) = α := by
  by_contra hirr
  obtain ⟨q, hq, hn⟩ := (frequently_detect (mem_algebraicClosure_iff.mp α.property) (by
    rintro ⟨r, hr⟩
    exact hirr ⟨r, Subtype.ext (by simpa using hr)⟩)).and_eventually h |>.exists
  have H (g : ℂ ≃+* Cp q) :
      (World.fin g).v α ≤ 1 ∧ (World.fin g).v ((α ^ q.val - α : Kalg) : ℂ) = 1 :=
    hq g.toRingHom
  refine hn ⟨α, rfl, ?_, ?_, ?_⟩
  · rintro _ (_|g) hw
    · cases hw
    cases hw
    exact (H g).1
  · obtain ⟨g⟩ := (inferInstance : Nonempty (ℂ ≃+* Cp q))
    intro h
    have he := (H g).2
    rw [h] at he
    simp at he
  · rintro _ (_|g) hw
    · cases hw
    cases hw
    change (World.fin g).v (_ : ℂ)⁻¹ ≤ 1
    rw [map_inv₀, (H g).2, inv_one]

section Detect
variable [SectionsAPI] {E : Geo} {J : Scope} {q : Nat.Primes} {o : Option Kalg}
  {p : Fin 2 → MarkVal} {a : Width}

theorem Detect.sec (h : Detect o q)
    (hp : (sectionsPK E J (some q)).Pair a p) :
    (sectionsPK E J (some q)).Sec a (evalPencil o p) := by
  obtain ⟨α, rfl, ha, _⟩ := h
  exact (hp 1).sub ((hp 0).smul ha)

theorem Detect.kill (h : Detect o q)
    {T : Test (sectionsPK E J (some q))} {u v : ℚ}
    (hp : (sectionsPK E J (some q)).Pair a p)
    (he : T.Kill (a + q.val • a) (fermat q p) u)
    (ht : T.Kill a (evalPencil o p) v)
    (i : Fin 2) :
    T.Kill a (p i) (v + ↑(q.val+1) * (u+v+v)) := by
  obtain ⟨α, rfl, ha, hne, hb⟩ := h
  rw [evalPencil_some, Algebra.smul_def] at ht
  exact kill_nonfixed (secPK_const ha) (secPK_const hb)
    (by rw [← map_pow, ← map_sub, ← map_mul, inv_mul_cancel₀ hne, map_one])
    hp he ht i

end Detect

/-! ## Budget for one shortening -/

namespace Net

open Real
variable (W : Net)

private theorem loss_le (E : Geo) (w : World) (n : ℕ) :
    w.loss (n+1) ≤ E.slack w ^ n := by
  cases w with
  | inf =>
    rw [World.loss_inf, E.slack_inf]
    refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) (le_max_left (2:ℝ) _) _)
    exact_mod_cast Nat.lt_two_pow_self (n := n)
  | fin => exact one_le_pow₀ (E.one_le_slack _)

private theorem coeff_le (E : Geo) (w : World) (i : ℕ) :
    w.v (W.f.coeff i : ℂ) ≤ E.slack w ^ (16 * W.h) := by
  cases w with
  | fin =>
    rw [World.v_int_fin]
    exact (Padic.norm_int_le_one _).trans (one_le_pow₀ (E.one_le_slack _))
  | inf =>
    rw [World.inf_int, E.slack_inf]
    refine (W.coeff i).trans (le_trans ?_ (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) _))
    rw [show 8 * (W.h : ℝ) = (((8 * W.h : ℕ) : ℝ)) * 1 by push_cast; ring, exp_nat_mul,
        show 16 * W.h = 2 * (8 * W.h) by omega, pow_mul (2:ℝ)]
    exact pow_le_pow_left₀ (exp_pos _).le (exp_one_lt_three.le.trans (by norm_num)) _

open Horiz Lit

/-- Depth of net-form test, as function of width spent. -/
def depth (r : ℚ) := r / (2 * W.h)

theorem depth_pos {r} (hr : 0 < r) : 0 < W.depth r :=
  div_pos hr (mul_pos (by norm_num) (by exact_mod_cast W.pos))

theorem depth_nonneg {r} (hr : 0 ≤ r) : 0 ≤ W.depth r :=
  div_nonneg hr (mul_nonneg (by norm_num) (by positivity))

@[simp] theorem depth_zero : W.depth 0 = 0 := zero_div _

theorem depth_add (r t) : W.depth (r+t) = W.depth r + W.depth t := add_div ..

theorem depth_smul (r : ℚ) (a : Width) :
    W.depth r • (W.h • ((2 : ℕ) • a)) = r • a := by
  rw [← mul_smul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  unfold depth
  rw [mul_comm W.h]
  push_cast
  exact div_mul_cancel₀ _ (mul_ne_zero (by norm_num) (by exact_mod_cast W.pos.ne'))

/-- Single-step budget. Independent of net, axis and width. -/
def budget (E : Geo) : Budget ⊤ := (11 : ℝ) • logSlack E

theorem budget_nonneg (E : Geo) : 0 ≤ budget E := by
  exact Budget.le_def.mpr fun w =>
    mul_nonneg (by norm_num) (Budget.le_def.mp (logSlack_nonneg E) w)

theorem ok_of_bound [OKAPI] [SectionsAPI] {E : Geo} {J : Scope} {a : Width} {s : MarkVal}
    (hs : (sectionsPK E J none).Sec a s)
    (hb : ∀ w, supOrd E a w s ≤ E.slack w ^ (22 * W.h)) :
    OK E (W.depth 1 • a) (power s (W.depth 1)) (budget E) := by
  have hb' : ∀ w, supOrd E a w s ≤ exp ((((22 * W.h : ℕ) : ℝ) • logSlack E) w) := by
    intro w
    rw [Budget.smul_apply, exp_nat_mul, exp_logSlack]
    exact hb w
  have h := ok_power hs.raw hs.mem (W.depth_nonneg (r := 1) zero_le_one) hb'
  rwa [smul_smul, show (W.depth 1 : ℝ) * ↑(22 * W.h) = 11 by
    unfold depth
    push_cast
    have hh : (W.h : ℝ) ≠ 0 := by exact_mod_cast W.pos.ne'
    field_simp
    ring] at h

variable {E : Geo} {J : Scope}

section
variable [SupOrdAPI] [SectionsAPI] {a : Width} {p : Fin 2 → MarkVal}

private theorem mono_bound (w : World) (hp : (sectionsPK E J none).Pair a p)
    (hb : ∀ j, supOrd E a w (p j) ≤ E.slack w ^ 5)
    (i k : ℕ) (hs : i + k = W.h) :
    supOrd E (W.h • a) w (p 1 ^ i * p 0 ^ k) ≤ E.slack w ^ (5 * W.h) := by
  have h1 := (hp 1).pow i
  have h0 := (hp 0).pow k
  rw [← hs, add_smul]
  refine (supOrd_mul_le h1.mem h0.mem w).trans ?_
  rw [supOrd_pow (hp 1).mem, supOrd_pow (hp 0).mem,
      pow_mul, pow_add]
  have ht := zero_le_one.trans (E.one_le_slack w)
  exact mul_le_mul (pow_le_pow_left₀ (supOrd_nonneg ..) (hb 1) i)
    (pow_le_pow_left₀ (supOrd_nonneg ..) (hb 0) k)
    (pow_nonneg (supOrd_nonneg ..) _) (by positivity)

theorem bval_bound (w : World) (hp : (sectionsPK E J none).Pair a p)
    (hb : ∀ j, supOrd E a w (p j) ≤ E.slack w ^ 5) :
    supOrd E (W.h • a) w (bval W.f W.h p) ≤ E.slack w ^ (22 * W.h) := by
  have ht := zero_le_one.trans (E.one_le_slack w)
  have hnn := pow_nonneg ht (16 * W.h + 5 * W.h)
  rw [bval_sum]
  refine (supOrd_sum_le_loss _ _ _ _ _ hnn ?_).trans ?_
  swap
  · rw [Finset.card_range, Nat.cast_add, Nat.cast_one,
      show 22 * W.h = W.h + (16 * W.h + 5 * W.h) by omega, pow_add _ W.h]
    exact mul_le_mul_of_nonneg_right (loss_le ..) hnn
  intro i hi
  rw [show algebraMap ℤ MarkVal (W.f.coeff i) = algebraMap Kalg MarkVal (W.f.coeff i) by
        rw [map_intCast]; exact map_intCast _ _,
      ← Algebra.smul_def, supOrd_smul, pow_add]
  refine mul_le_mul ?_ (W.mono_bound w hp hb i (W.h - i) ?_) (supOrd_nonneg ..) (by positivity)
  · exact W.coeff_le ..
  · rw [Finset.mem_range] at hi
    omega

end

/-! ## x-pencil net test -/

def weight (i : Axis) : Width := W.h • Weier.X.weight i

def form (E : Geo) (i : Axis) := bval W.f W.h (Weier.X.pencil E i)

theorem depth_weight (r : ℚ) (i : Axis) : W.depth r • W.weight i = r • i.sq :=
  W.depth_smul ..

variable [MarkAPI] {i : Axis}

theorem sec_gen (hi : i ∈ J) : (sectionsPK E J none).Sec (W.weight i) (W.form E i) :=
  (Weier.X.pairPK_none E hi).bval ..

variable [SupOrdAPI]

theorem sec (hi : i ∈ J) {q : Nat.Primes} (hq : E.Good q) :
    (sectionsPK E J (some q)).Sec (W.weight i) (W.form E i) :=
  (Weier.X.pairPK E hi (by rintro _ ⟨⟩; exact hq)).bval ..

theorem ok [OKAPI] [SectionsAPI] (hi : i.color = .E) :
    OK E (W.depth 1 • W.weight i) (power (W.form E i) (W.depth 1)) (budget E) := by
  have hj := Finset.mem_singleton_self i
  apply W.ok_of_bound (W.sec_gen hj)
  intro w
  apply W.bval_bound w (Weier.X.pairPK_none E hj)
  intro j
  simpa [hi] using Weier.X.supOrd_pencil E i w j

theorem kill_block (hi : i ∈ J)
    {q : Nat.Primes} (hq : q ∈ W.ps) (hg : E.Good q) {n : ℕ} (hn : 0 < n)
    {ρ : ℚ} (hρ : ρ < 0.0001)
    {T : Test (sectionsPK E J (some q))}
    (he : T.Kill (Weier.X.weight i + q.val • Weier.X.weight i)
      (fermat q (Weier.X.pencil E i)) (0.05 * n))
    (hv : T.Kill 0 (q : MarkVal) ρ) :
    T.Kill (W.weight i) (W.form E i) (W.depth (W.block n q)) := by
  apply W.kill hq (Weier.X.pairPK E hi (by rintro _ ⟨⟩; exact hg)) he hv
  rw [depth, W.block_depth n hq]
  have : (1 : ℚ) ≤ n := by exact_mod_cast hn
  linarith only [this, hρ]

end Net

theorem coordRat_of {E : Geo} {P : ShaFiniteness.Algebraic E}
    (h : ∀ᶠ q in cofinite, ∀ c : Weier, ¬ Detect (c.coord P) q) :
    (P : Pt) ∈ ShaFiniteness.Defined E ⊥ := by
  refine Weier.coordRat fun c α he => rational_of_not_detect ?_
  filter_upwards [h] with q hq
  rw [← he]
  exact hq c

end OAI.NumberTheory.BSD.C15.PK
