module

public import Mathlib.Data.Nat.Factorial.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Edifice
public import OAI.NumberTheory.Langlands.ED.Framed.Pull
public import OAI.NumberTheory.Langlands.ED.Division.UnaryLaw

/-!
# Walking on a unary point

The arithmetic input is only an edifice (lattice incidence for the action
on a bundle) and that the evaluated pencil steps have a common optimal degree
gain. We realize that gain with arbitrarily small slack by a sequence of
lattices responding to every base-curve arrow (and hence, after substitution
by sufficiently divisible multiplication, to any given arrow).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Framed

open FundamentalCurve Division Division.Laws

variable [Division] {k : Type} [Field k] [Algebra K0 k]
  {A : Type} [CommRing A] [Algebra k A] {L : Type} [Lattice L]
  (p : Framed k Unit A) (E : Edifice k A L)

abbrev first (i) := p.eval (letterS i)
abbrev second (i) := p.eval (letterT i)

/-- The point admits walks at cost m per step. -/
def Walks (m : ℝ) : Prop :=
  ∀ y : TwoStep, y.Good → ∀ ε : ℝ, 0 < ε →
    ∃ f : ℤ → L,
      (∀ {i j} (a : Letter i j), Spell y a → p.eval a ∈ E.reach (f i) (f j)) ∧
      (∀ i, |E.d (f i) - (E.d (f 0) + i * m)| ≤ |(i:ℝ)| * ε)

/-- Optimal degree gain input. -/
def Rate (m : ℝ) : Prop :=
  ∀ i, E.Charge (p.first i) (p.second i) m

private lemma zero (i j : ℤ) : p.eval (0 : Letter i j) = 0 := by
  apply add_left_cancel (a := p.eval (0 : Letter i j))
  rw [← p.eval_add, zero_add, add_zero]

private lemma spell {f : ℤ → L} {y : TwoStep}
    (hs : ∀ i, p.first i ∈ E.reach (f i) (f (i+1)))
    (ht : ∀ i, p.second i ∈ E.reach (f i) (f (i+1)))
    (hy : ∀ i, p.eval (y i) ∈ E.reach (f i) (f (i+2)))
    {i j} (a : Letter i j) (ha : Spell y a) :
    p.eval a ∈ E.reach (f i) (f j) := by
  induction ha with
  | id => rw [p.eval_id]; exact E.one.mpr le_rfl
  | comp _ _ h g => rw [p.eval_comp]; exact E.mul h g
  | zero => rw [zero]; exact (E.reach _ _).zero_mem
  | add _ _ h g => rw [p.eval_add]; exact (E.reach _ _).add_mem h g
  | smul _ _ h => rw [p.eval_smul]; exact (E.reach _ _).smul_mem _ h
  | s => exact hs _
  | t => exact ht _
  | extra => exact hy _

variable [Laws]

omit [Algebra K0 k] in
private lemma symS (i j) : symbol (letterS i) = symbol (letterS j) := by
  rw [letterS, letterS, symbol_castArrow, symbol_castArrow, symbol_s, symbol_s (tw j)]

omit [Algebra K0 k] in
private lemma symT (i j) : symbol (letterT i) = symbol (letterT j) := by
  rw [letterT, letterT, symbol_castArrow, symbol_castArrow, symbol_t, symbol_t (tw j)]

private lemma slide {i j k l m}
    {a : Letter i j} {b : Letter j k}
    {b' : Letter i l} {a' : Letter l m}
    (ha : symbol a = symbol a') (hb : symbol b = symbol b') (e : k = m) :
    p.eval a * p.eval b = p.eval b' * p.eval a' := by
  subst e
  rw [← p.eval_comp, ← p.eval_comp]
  exact congrArg _ (symbol_injective (by rw [symbol_comp, symbol_comp, ha,hb,mul_comm]))

private def combo (c : k) (i : ℤ) := p.first i + c • p.second i

private lemma step (c : k) (a : ∀ i, Letter i (i+1))
    (ha : ∀ i j, symbol (a i) = symbol (a j)) (i) :
    p.combo c i * p.eval (a (i+1)) = p.eval (a i) * p.combo c (i+1) := by
  rw [combo, combo, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  exact congrArg₂ (· + ·) (slide p (symS ..) (ha ..) rfl)
    (congrArg _ (slide p (symT ..) (ha ..) rfl))

private lemma two (y : TwoStep) (hy : y.Good) (c d : k)
    (a : ∀ i, Letter i (i+1)) (ha : ∀ i j, symbol (a i) = symbol (a j)) (i) :
    (p.eval (y i) + d • (p.combo c i * p.combo c (i+1))) * p.eval (a (i+2)) =
      p.eval (a i) * (p.eval (y (i+1)) + d • (p.combo c (i+1) * p.combo c (i+1+1))) := by
  rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  refine congrArg₂ (· + ·) (slide p (hy.same ..) (ha ..) (by omega)) ?_
  rw [show i+2=i+1+1 by omega, mul_assoc, p.step c a ha, ← mul_assoc, p.step c a ha, mul_assoc]

private lemma cop (i) : IsCoprime (p.first i) (p.second i) := by
  simp only [first, second, letterS, letterT, eval_castArrow]
  exact p.coprime_axis ..

/-- Existence of walks. -/
theorem walks (hw : Edifice.Wide k A) {m : ℝ} (hr : p.Rate E m) : p.Walks E m := by
  intro y hy ε he
  obtain ⟨l,r,hne,hl,hr'⟩ := hw p.first p.second p.cop
  let t : E.Chain m := {
    a := p.first
    b := p.second
    charge := hr
    l i := (hl i).unit
    r i := (hr' i).unit
    switch i x y := Edifice.split _ _ _ hne
    commute i := by
      apply Units.ext
      change p.combo r i * (p.first _ + l • p.second _) =
        (p.first _ + l • p.second _) * p.combo r (i+1)
      rw [mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
      exact congrArg₂ (· + ·) (step p r _ symS i) (congrArg _ (step p r _ symT i))
  }
  let b i := p.combo l i * p.combo l (i+1)
  have hb i : IsCoprime (p.eval (y i)) (b i) := by
    obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp (show IsUnit (b i) from (hl i).mul (hl _))
    exact ⟨0,u,by rw [zero_mul, zero_add, mul_comm, hu]⟩
  obtain ⟨d,_,_,hz,_⟩ := hw _ b hb
  have hs g (hg : t.line.Path g) i : p.first i ∈ E.reach (g i) (g (i+1)) :=
    (t.up_le.mp (hg i)).1
  have ht g (hg : t.line.Path g) i : p.second i ∈ E.reach (g i) (g (i+1)) :=
    (t.up_le.mp (hg i)).2
  obtain ⟨f,hf,hfy⟩ := t.adjoin (fun i => p.eval (y i)) (fun i => (hz i).unit)
    (two p y hy l d _ symS) (two p y hy l d _ symT)
    (by
      intro g hg i
      have hc j : p.combo l j ∈ E.reach (g j) (g (j+1)) :=
        (E.reach _ _).add_mem (hs g hg j) ((E.reach _ _).smul_mem _ (ht g hg j))
      rw [IsUnit.unit_spec, add_sub_cancel_left]
      apply (E.reach _ _).smul_mem
      rw [show i+2=i+1+1 by omega]
      exact E.mul (hc i) (hc (i+1)))
    (by
      intro g hg i
      rw [← p.eval_comp]
      exact spell p E (hs g hg) (ht g hg) (fun _ => by
        rw [zero]; exact (E.reach _ _).zero_mem) _ (hy.square i))
    he
  refine ⟨f, spell p E (hs f hf.path) (ht f hf.path) hfy, fun i => ?_⟩
  simpa using hf.degree E.mono t.gain i

end OAI.NumberTheory.Langlands.ED.Framed

namespace OAI.NumberTheory.Langlands.ED

open Filter Division

/-- Unary diagonal entry. -/
def Width.unary (W : Width Unit) : ℚ := (W.val () ()).re

namespace Width

@[simp] lemma unary_zero : unary 0 = 0 := rfl

lemma unary_add (W V) : unary (W+V) = unary W + unary V := rfl

lemma unary_injective : Function.Injective unary := by
  have im (W : Width Unit) : (W.val () ()).im = 0 := by
    have h := congrArg QuadraticAlgebra.im (W.hermitian.apply () ())
    simp at h
    linarith
  intro W V h
  ext _ _
  · exact h
  · exact (im _).trans (im _).symm

lemma unary_tw (i) : unary (tw i) = 2 * i := by
  have e : (2 : GaussRat).re = 2 := rfl
  simp [e, unary, tw, axis, Width.sq, Rat.smul_def]
  ring

lemma unary_pull (W n) : unary (W.pull (mulRow n)) = n^2 * unary W := by
  simp [unary, pull_val, Matrix.mul_apply, mulRow]
  ring

/-- Index walked to, for factorial-amplified width. -/
def rung (W : Width Unit) (n : ℕ) : ℤ := (n.factorial ^ 2 * (W.unary / 2)).num

lemma rung_zero (n) : rung 0 n = 0 := by simp [rung]

lemma eventually_rung (W) : ∀ᶠ n in atTop,
    (rung W n : ℚ) = n.factorial ^ 2 * (W.unary / 2) := by
  let q := W.unary / 2
  filter_upwards [eventually_ge_atTop q.den] with n hn
  obtain ⟨k,hk⟩ : q.den ∣ n.factorial ^ 2 := by
    rw [pow_two]
    exact dvd_mul_of_dvd_left (Nat.dvd_factorial q.den_pos hn) _
  have e : (n.factorial : ℚ)^2 * q = ↑(k * q.num : ℤ) := by
    rw [← Nat.cast_pow, hk]
    push_cast
    rw [← q.den_mul_eq_num]
    ring
  change (((n.factorial : ℚ)^2 * q).num : ℚ) = _ * q
  rw [e, Rat.num_intCast]

lemma eventually_rung_tw (W : Width Unit) : ∀ᶠ (n : ℕ) in atTop,
    W.pull (mulRow n.factorial) = tw (W.rung n) := by
  filter_upwards [eventually_rung W] with n hn
  apply unary_injective
  rw [unary_pull, unary_tw, hn]
  ring

end Width

namespace Framed

open FundamentalCurve

variable [Division] [Laws] {k : Type} [Field k] [Algebra K0 k]
  {A : Type} [CommRing A] [Algebra k A] {L : Type} [Lattice L]
  (p : Framed k Unit A) (E : Edifice k A L)

abbrev amp (n : ℕ) := p.pull (mulRow n.factorial)

/-- A walk responding to factorial-amplified widths and arrows, with slack ε. -/
structure Trail (m ε : ℝ) (f : ℕ → Width Unit → L) : Prop where
  base (n) : f n 0 = f 0 0
  degree (W) : ∀ᶠ n in atTop,
    |E.d (f n W) - (E.d (f n 0) + ((n.factorial:ℝ)^2 * (W.unary / 2 : ℝ)) * m)| ≤
      |(n.factorial:ℝ)^2 * (W.unary / 2 : ℝ)| * ε
  integral {W V} (a : Arrow W V) : ∀ᶠ n in atTop,
    (p.amp n).eval a ∈ E.reach (f n W) (f n V)

theorem trail [UnaryLaw] (hw : Edifice.Wide k A) {m ε : ℝ} (hr : p.Rate E m)
    (he : 0 < ε) : ∃ f, p.Trail E m ε f := by
  obtain ⟨y,hy⟩ := UnaryLaw.two
  obtain ⟨g,hg,hd⟩ := p.walks E hw hr y hy ε he
  refine ⟨fun n W => g (W.rung n), ?_, ?_, ?_⟩
  · intro n; rw [Width.rung_zero, Width.rung_zero]
  · intro W
    filter_upwards [W.eventually_rung] with n hn
    rw [Width.rung_zero, ← show (W.rung n : ℝ) = _ * (_ / 2) by exact_mod_cast hn]
    exact hd _
  · intro W V a
    obtain ⟨d,hne,h⟩ := hy.multiple a
    filter_upwards [eventually_ge_atTop d, W.eventually_rung_tw, V.eventually_rung_tw]
      with n hn hW hV
    have ha := hg _ (h n.factorial n.factorial_pos.ne' (Nat.dvd_factorial (by omega) hn)
      _ _ hW hV)
    rw [p.eval_castArrow] at ha
    exact ha
