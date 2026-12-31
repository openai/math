module

public import OAI.NumberTheory.Langlands.ED.Division.UnaryLaw
public import OAI.NumberTheory.Langlands.ED.Code.Unary
import OAI.NumberTheory.Langlands.ED.Torsion.TorsionBasic

/-!
# Spelling the even unary ring

Proof of `Division.unaryLaw`, via finite theta code laws. We choose the
extra generator in degree two with zeros at the two-torsion (including
zero). Its square factors into four pencils.
-/

namespace OAI.NumberTheory.Langlands.ED.Division
namespace SpellProof

noncomputable section

open Torsion Code

section
variable [Division] [TorsionData]
variable {f g : P → K0} {y : TwoStep} {d e : ℤ}

abbrev oneEval {W V : Width Unit} (a : Arrow W V) (x : P) : K0 :=
  arEval a (fun _ => x)

/-- Functions whose shifted realizations all exist and admit spellings. -/
def Text (y : TwoStep) (d : ℤ) (f : P → K0) : Prop :=
  ∀ m n, m + d = n → ∃ a : Letter m n, Spell y a ∧ ∀ x, oneEval a x = f x

namespace Text

lemma zero : Text y d 0 := fun _ _ _ => ⟨0, .zero .., by simp [oneEval]⟩

lemma add (hf : Text y d f) (hg : Text y d g) : Text y d (f+g) := by
  intro m n h
  obtain ⟨a, ha, ea⟩ := hf m n h
  obtain ⟨b, hb, eb⟩ := hg m n h
  refine ⟨a+b, .add ha hb, fun x => ?_⟩
  rw [Pi.add_apply, ← ea, ← eb, oneEval, map_add]
  rfl

lemma smul (hf : Text y d f) (c : K0) : Text y d (c • f) := by
  intro m n h
  obtain ⟨a, ha, ea⟩ := hf m n h
  refine ⟨_, .smul c ha, fun x => ?_⟩
  rw [Pi.smul_apply, ← ea, oneEval, map_smul]
  rfl

lemma extra (hf : ∀ m x, oneEval (y m) x = f x) : Text y 2 f := by
  rintro m _ rfl
  exact ⟨_, .extra _, hf _⟩

variable [TorsionLaws]

lemma one : Text y 0 1 := by
  intro m n h
  rw [add_zero] at h
  subst n
  exact ⟨_, .id m, fun x => by rw [oneEval, TorsionLaws.eval_id]; rfl⟩

lemma mul (hf : Text y d f) (hg : Text y e g) : Text y (d+e) (f*g) := by
  intro m n h
  obtain ⟨a, ha, ea⟩ := hf m _ rfl
  obtain ⟨b, hb, eb⟩ := hg _ _ ((add_assoc ..).trans h)
  refine ⟨_, .comp ha hb, fun x => ?_⟩
  rw [Pi.mul_apply, ← ea, ← eb, oneEval, TorsionLaws.eval_comp]
  rfl

lemma s : Text y 1 (thetaFn * thetaFn) := by
  rintro m _ rfl
  exact ⟨_, .s _, by simp [oneEval, letterS, TorsionLaws.eval_s, pow_two]⟩

lemma t : Text y 1 thetaX := by
  rintro m _ rfl
  exact ⟨_, .t _, by simp [oneEval, letterT, TorsionLaws.eval_t]⟩

end Text
variable [TorsionLaws]

lemma Text.spell {m n} (a : Letter m n) (hf : Text y (n-m) (oneEval a)) : Spell y a := by
  obtain ⟨b, hb, eq⟩ := hf m n (by omega)
  have : b = a := TorsionLaws.injective _ _ (funext fun x => eq (x ()))
  exact this ▸ hb

lemma text_constant (hf : f ∈ sectionSpace 0) : Text y 0 f := by
  rw [TorsionLaws.zero, Submodule.mem_span_singleton] at hf
  obtain ⟨c, rfl⟩ := hf
  exact Text.one.smul c

lemma x_powers (y : TwoStep) (n : ℕ) :
    ∃ g ∈ sectionSpace (2*n), g 0 ≠ 0 ∧ Text y n g := by
  induction n with
  | zero =>
    refine ⟨1, ?_, one_ne_zero, Text.one⟩
    simp [TorsionLaws.zero]
  | succ n ih =>
    obtain ⟨g, hg, h0, ht⟩ := ih
    rw [Nat.cast_succ, mul_add, mul_one]
    refine ⟨g*thetaX, TorsionLaws.mul hg TorsionLaws.thetaX_mem, mul_ne_zero h0 ?_, ht.mul Text.t⟩
    exact (TorsionLaws.nonvanishing _).resolve_left
      (not_not.mpr ((TorsionLaws.zero_iff _).mpr period_zero))

variable [Phases] [UnaryLaws]

lemma one_zero (hf : f ∈ sectionSpace 1) : f 0 = 0 := by
  rw [← code_no_twist, show (1 : ℤ) = (Fintype.card Unit : ℤ) by simp, code_span] at hf
  induction hf using Submodule.span_induction with
  | mem f h =>
    obtain ⟨v, hv, e⟩ := h
    simp at hv
    simp [e, hv, TorsionLaws.zero_iff]
  | _ => simp_all

omit [TorsionLaws] in
lemma divide (hf : f ∈ sectionSpace d) (h0 : f 0 = 0) :
    ∃ q ∈ sectionSpace (d-1), f = thetaFn * q := by
  rw [← code_no_twist] at hf
  obtain ⟨q, ⟨hq, e⟩, -⟩ := code_div hf (t := fun _ : Unit => 0) (fun _ _ _ => rfl) (fun _ => h0)
  refine ⟨q, by simpa [code_no_twist] using hq, funext fun x => ?_⟩
  rw [e]
  simp [mul_comm]

omit [TorsionLaws] in
lemma split (hf : f ∈ sectionSpace d) (hg : g ∈ sectionSpace d) (h0 : g 0 ≠ 0) :
    ∃ (c : K0), ∃ q ∈ sectionSpace (d-1), f = c • g + thetaFn * q := by
  let c := f 0 / g 0
  obtain ⟨q, hq, e⟩ := divide (sub_mem hf (Submodule.smul_mem _ c hg))
    (sub_eq_zero.mpr (div_mul_cancel₀ _ h0).symm)
  exact ⟨c, q, hq, by rw [← e]; abel⟩

lemma text_pencil (hf : f ∈ sectionSpace 2) : Text y 1 f := by
  obtain ⟨g, hg, hg0, tg⟩ := x_powers y 1
  obtain ⟨c, q, hq, rfl⟩ := split hf hg hg0
  obtain ⟨u, hu, rfl⟩ := divide hq (one_zero hq)
  rw [← mul_assoc]
  exact (tg.smul c).add (Text.s.mul (text_constant hu))

lemma text_nat {w : P → K0} (hw : w ∈ sectionSpace 3) (h0 : w 0 ≠ 0)
    (hy : Text y 2 (thetaFn*w)) {n : ℕ} (hf : f ∈ sectionSpace (2*n)) :
    Text y n f := by
  induction n generalizing f with
  | zero =>
    rw [Nat.cast_zero, mul_zero] at hf
    exact text_constant hf
  | succ n ih =>
    cases n with
    | zero => exact text_pencil hf
    | succ n =>
      obtain ⟨g, hg, hg0, tg⟩ := x_powers y (n+2)
      obtain ⟨c, q, hq, rfl⟩ := split hf hg hg0
      apply (tg.smul c).add
      obtain ⟨p, hp, hp0, tp⟩ := x_powers y n
      rw [show (2:ℤ) * ↑(n.succ.succ) - 1 = 3 + 2*n by omega] at hq
      obtain ⟨b, u, hu, rfl⟩ := split hq (TorsionLaws.mul hw hp) (mul_ne_zero h0 hp0)
      rw [show (3:ℤ) + 2*n - 1 = 2*(n.succ : ℤ) by omega] at hu
      rw [mul_add, mul_smul_comm, ← mul_assoc, ← mul_assoc]
      apply Text.add
      · rw [show (n.succ.succ:ℤ) = 2 + n by omega]
        exact (hy.mul tp).smul b
      · rw [show (n.succ.succ:ℤ) = 1 + (n.succ : ℤ) by omega]
        exact Text.s.mul (ih hu)

lemma text_section {w : P → K0} (hw : w ∈ sectionSpace 3) (h0 : w 0 ≠ 0)
    (hy : Text y 2 (thetaFn*w)) (hf : f ∈ sectionSpace (2*d)) : Text y d f := by
  rcases lt_or_ge d 0 with hd|hd
  · rw [TorsionLaws.neg (by omega), Submodule.mem_bot] at hf
    exact hf.symm ▸ Text.zero
  · lift d to ℕ using hd
    exact text_nat hw h0 hy hf

def shift (a : P) (x : P) := thetaFn (x+a)

lemma half_factor (a : P) (h : Period (a+a)) :
    Text y 1 (shift a * shift a * phase (-(a+a))) := by
  have hm := code_phase (code_add_mul (theta_shift a) (theta_shift a)) h.neg
  rw [add_neg_cancel, code_no_twist] at hm
  exact text_pencil hm

variable [PhaseLaws]

lemma half_triple (a b c : P) (ha : Period (a+a)) (hb : Period (b+b))
    (hc : Period (c+c)) (e : a+b+c = 0) :
    Text y 3 ((shift a * shift b * shift c)^2) := by
  convert ((half_factor (y := y) a ha).mul (half_factor b hb)).mul (half_factor c hc) using 1
  · rfl
  funext x
  simp only [Pi.pow_apply, Pi.mul_apply]
  have h : phase (-(a+a)) x * phase (-(b+b)) x * phase (-(c+c)) x = 1 := by
    rw [← phase_add_left, ← phase_add_left, show -(a+a)+(-(b+b))+(-(c+c))=0 by
      linear_combination -2*e, phase_zero_left]
  linear_combination -(shift a x * shift b x * shift c x)^2 * h

omit [Division] [TorsionData] [TorsionLaws] [Phases] [UnaryLaws] [PhaseLaws] in
lemma triple_exists :
    ∃ a b c : P, Period (a+a) ∧ Period (b+b) ∧ Period (c+c) ∧ a+b+c=0 ∧
      ¬Period a ∧ ¬Period b ∧ ¬Period c := by
  have h : ¬∃ z : ℤ, (z:ℚ) = 1/2 := by
    rintro ⟨z, e⟩
    rw [eq_div_iff (by decide)] at e
    norm_cast at e
    omega
  let a : P := ⟨1/2, 0⟩
  let b : P := ⟨0, 1/2⟩
  have ha : Period (a+a) :=
    (period_iff _).mpr ⟨⟨1, by norm_num [a]⟩, ⟨0, by norm_num [a]⟩⟩
  have hb : Period (b+b) :=
    (period_iff _).mpr ⟨⟨0, by norm_num [b]⟩, ⟨1, by norm_num [b]⟩⟩
  refine ⟨a, b, -(a+b), ha, hb, ?_, add_neg_cancel _,
    fun hh => h ((period_iff _).mp hh).1,
    fun hh => h ((period_iff _).mp hh).2, ?_⟩
  · rw [show -(a+b)+-(a+b) = -(a+a+(b+b)) by abel]
    exact (ha.add hb).neg
  · rw [period_neg, period_iff]
    exact fun hh => h (by simpa [a, b] using hh.1)

lemma exists_w :
    ∃ w ∈ sectionSpace 3, w 0 ≠ 0 ∧ Text (fun _ => 0) 4 ((thetaFn*w)^2) := by
  obtain ⟨a, b, c, ha, hb, hc, e, na, nb, nc⟩ := triple_exists
  refine ⟨shift a * shift b * shift c, ?_, ?_, ?_⟩
  · have h := code_add_mul (code_add_mul (theta_shift a) (theta_shift b)) (theta_shift c)
    rw [e, code_no_twist] at h
    exact h
  · simp [shift, TorsionLaws.zero_iff, na, nb, nc]
  · rw [mul_pow, pow_two]
    exact Text.s.mul (half_triple a b c ha hb hc e)

end

/-! Unary widths -/

def coord (W : Width Unit) := (W.val () ()).re

lemma coord_sub (W V : Width Unit) : coord (W-V) = coord W - coord V := rfl

lemma coord_tw (m : ℤ) : coord (tw m) = 2 * m := by
  simp [coord, tw, axis, mul_comm]
  left
  rw [show (2:P) = 1+1 by ring]
  change (1:ℚ)+1 = 2
  norm_num

lemma coord_pull (n : ℕ) (W : Width Unit) :
    coord (W.pull (mulRow n)) = (n:ℚ)^2 * coord W := by
  simp [coord, Width.pull_val, mulRow, Matrix.mul_apply]
  ring

lemma of_coord (W : Width Unit) : coord W • (1 : Width Unit) = W := by
  have h := congrArg QuadraticAlgebra.im (W.hermitian.apply () ())
  simp at h
  apply Width.ext
  rintro ⟨⟩ ⟨⟩
  ext <;> simp [coord]
  linarith

variable [Division] [TorsionData] [TorsionLaws] {W V : Width Unit}

lemma lift_step {f} (hf : f ∈ sectionSpace 4) (m : ℤ) :
    ∃ a : Letter m (m+2), oneEval a = f := by
  have eq : coord (tw (m+2) - tw m) = ((4 : ℤ) : ℚ) := by
    rw [coord_sub, coord_tw, coord_tw]
    push_cast
    ring
  have h := TorsionLaws.tower _ hf
  rw [mem_unary, ← eq, of_coord, gamma_eq_range] at h
  obtain ⟨a, h⟩ := h
  exact ⟨a, funext fun x => congrFun h (fun _ => x)⟩

lemma multiple (a : Arrow W V) :
    ∃ d : ℕ, 0 < d ∧ ∀ n, d ∣ n → ∀ m l : ℤ,
      W.pull (mulRow n) = tw m → V.pull (mulRow n) = tw l →
        oneEval (pull (mulRow n) a) ∈ sectionSpace (2*(l-m)) := by
  have h : oneEval a ∈ unary (coord (V-W)) := by
    rw [mem_unary, of_coord]
    exact arEval_mem a
  obtain ⟨d, hd, j, hj, hf⟩ := unary_iff.mp h
  refine ⟨d, hd, ?_⟩
  rintro n ⟨k, rfl⟩ m l hm hl
  have eq : (k:ℤ)^2 * j = 2*(l-m) := by
    have em := (coord_pull (d*k) W)
    have el := (coord_pull (d*k) V)
    rw [hm, coord_tw] at em
    rw [hl, coord_tw] at el
    rw [← Int.cast_inj (α := ℚ)]
    push_cast
    rw [← hj, coord_sub, mul_sub 2, em, el, Nat.cast_mul]
    ring
  rw [← eq]
  convert TorsionLaws.scale hf k using 1
  funext x
  rw [oneEval, TorsionLaws.eval_pull]
  unfold oneEval
  apply congrArg (arEval a)
  funext
  simp [Matrix.mulVec, dotProduct, mulRow, mul_assoc]

lemma law [Phases] [UnaryLaws] [PhaseLaws] : UnaryLaw := by
  obtain ⟨w, hw, h0, hs⟩ := exists_w
  choose y hy using lift_step (TorsionLaws.mul TorsionLaws.theta_mem hw)
  refine ⟨y, ?_, ?_, ?_⟩
  · intro m n
    apply sec_ext
    · simp only [symbol, tw, Int.cast_add, add_smul]
      abel
    · rw [secEval_symbol, secEval_symbol]
      funext x
      change oneEval (y m) (x ()) = oneEval (y n) (x ())
      rw [hy, hy]
  · intro m
    apply Text.spell
    rw [show m+2+2-m = 4 by omega]
    convert hs using 1
    funext x
    rw [oneEval, TorsionLaws.eval_comp]
    change oneEval (y m) x * oneEval (y (m+2)) x = _
    rw [hy, hy, Pi.pow_apply, pow_two]
  · intro W V a
    obtain ⟨d, hd, h⟩ := multiple a
    refine ⟨d, hd.ne', fun n _ hn m l hm hl => Text.spell _ ?_⟩
    apply text_section hw h0 (Text.extra fun i => congrFun (hy i))
    unfold oneEval
    rw [arEval_castArrow]
    exact h n hn m l hm hl

end
end SpellProof

open Code

/-- Spelling law from torsion and unary code laws. -/
public theorem unaryLaw [Division] [TorsionData] [TorsionLaws] [Phases] [PhaseLaws] [UnaryLaws] :
    UnaryLaw := SpellProof.law

end OAI.NumberTheory.Langlands.ED.Division
