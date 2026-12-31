module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Dominance.Lens

/-!
# Symbolic magnitudes for the dominance tactic

We mark expressions with a formula for nonvanishing and, in case they are
nonzero, a formula for log-magnitude at each resolution. For example, a
constant has log-magnitude zero; a scale (when used as anchor) has
log-magnitude 1 (or 0 in the deep lens). For a product in a normed
field we add log-magnitudes. Other terms just get a fresh variable (really, the reading of
their actual log-magnitude under that lens). All formulas may mention an
auxiliary Reader index. Clauses such as "x is bounded by y" assert a
constraint on the formulas; we prove clauses for almost every Reader
(`Often`), so each finite system of such clauses really holds together
for some Reader.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Dominance

set_option autoImplicit false
noncomputable section
@[expose] public section

/-- Symbolic magnitude. -/
structure Ink (anchor : ℋ ℝ) where
  nz : Prop
  log : Lens anchor → Reader → ℝ

variable {r : ℋ ℝ}

/-- Correct formula for x: correct nonzeroness and, in case nonzero,
correct formula for all calibrated readings. -/
structure Fits (a : Ink r) (x : ℋ ℝ) : Prop where
  nz : a.nz ↔ NZ x
  log : a.nz → ∀ (l : Lens r) (i : Reader), l.Good i → a.log l i = l.L i x

/-- Correct formula for norm of x. -/
def Mark {E : ℋ (Type*)} [∀ [Cur], Norm E] (x : ℋ E) (a : Ink r) : Prop :=
  Fits a ‖x‖

def Plus (x : ℋ ℝ) : Prop := Ev (0 ≤ x)

namespace Fits
variable {a b : Ink r} {x y : ℋ ℝ}

theorem congr (h : Fits a x) (e : Ev (|x| = |y|)) : Fits a y where
  nz := h.nz.trans (Ev.iff_iff.mp (e.mono fun hv => by rw [← abs_ne_zero, ← abs_ne_zero (a := y), hv]))
  log hn l i hi := (h.log hn l i hi).trans
    (l.read_congr _ (e.mono fun hv => by
      change Real.log x = Real.log y
      rw [← Real.log_abs x, ← Real.log_abs y, hv]))

private theorem ofEq (h : Fits a x) (e : ∀ [Cur], y = x) : Fits a y :=
  h.congr (Ev.all (congrArg abs e.symm))

theorem mark (h : Fits a x) : Mark x a :=
  h.congr (Ev.all (abs_abs x).symm)

theorem of_mark (h : Mark x a) : Fits a x :=
  Fits.congr h (Ev.all (abs_abs x))

theorem changeNZ (h : Fits a x) {p : Prop} (hp : p ↔ a.nz) : Fits ⟨p, a.log⟩ x where
  nz := hp.trans h.nz
  log hn := h.log (hp.mp hn)

def times (a b : Ink r) : Ink r :=
  ⟨a.nz ∧ b.nz, fun l i => a.log l i + b.log l i⟩

def recip (a : Ink r) : Ink r :=
  ⟨a.nz, fun l i => -a.log l i⟩

def power (a : Ink r) (p : ℝ) : Ink r :=
  ⟨a.nz ∨ p = 0, fun l i => p * a.log l i⟩

def powerPos (a : Ink r) (p : ℝ) : Ink r :=
  ⟨a.nz, fun l i => p * a.log l i⟩

theorem mul (hx : Fits a x) (hy : Fits b y) : Fits (times a b) (x*y) where
  nz := (and_congr hx.nz hy.nz).trans <| Ev.and_iff.symm.trans <|
    Ev.iff_iff.mp (Ev.all mul_ne_zero_iff.symm)
  log hn l i hi := by
    change a.log l i + b.log l i = _
    rw [hx.log hn.1 l i hi, hy.log hn.2 l i hi]
    unfold Lens.L
    rw [← map_add]
    apply l.read_congr
    evt [hx.nz.mp hn.1, hy.nz.mp hn.2] with hx hy
    exact (Real.log_mul hx hy).symm

theorem inv (hx : Fits a x) : Fits (recip a) x⁻¹ where
  nz := hx.nz.trans (Ev.iff_iff.mp (Ev.all (not_congr inv_eq_zero).symm))
  log hn l i hi := by
    change -a.log l i = _
    rw [hx.log hn l i hi]
    unfold Lens.L
    rw [← map_neg]
    exact l.read_congr _ (Ev.all (Real.log_inv _).symm)

theorem rpow (hx : Fits a x) (hq : Plus x) (p : ℝ) : Fits (power a p) (x ^ p) := by
  by_cases hp : p = 0
  · subst p
    have hz : NZ (x ^ (0 : ℝ)) := by
      simp only [NZ, Real.rpow_zero]
      exact nz_one
    refine ⟨iff_of_true (Or.inr rfl) hz, ?_⟩
    intro _ l i _
    change 0 * a.log l i = l.read i _
    rw [zero_mul]
    have e : Log (x ^ (0 : ℝ)) = 0 := by
      ext; simp only [Log, Real.rpow_zero, Real.log_one, Pi.zero_apply]
    rw [e, map_zero]
  refine ⟨(or_iff_left hp).trans (hx.nz.trans ?_), ?_⟩
  · exact Ev.iff_iff.mp <| Ev.mono hq fun h => (Real.rpow_ne_zero h hp).symm
  · intro hn l i hi
    have h := (or_iff_left hp).mp hn
    change p * a.log l i = _
    rw [hx.log h l i hi]
    unfold Lens.L
    rw [← smul_eq_mul, ← map_smul]
    apply l.read_congr
    evt [hq, hx.nz.mp h] with hq hn
    exact (Real.log_rpow (lt_of_le_of_ne hq (Ne.symm hn)) _).symm

end Fits

namespace Mark

section

variable (r)

theorem atom {E : ℋ (Type*)} [∀ [Cur], Norm E] (x : ℋ E) :
    Mark x (r := r) ⟨NZ ‖x‖, fun l i => l.L i ‖x‖⟩ :=
  ⟨Iff.rfl, fun _ _ _ _ => rfl⟩

theorem fixed {E : Type*} [Norm E] (x : E) :
    Mark x (r := r) ⟨‖x‖ ≠ 0, fun _ _ => 0⟩ :=
  ⟨Ev.const_iff.symm, fun _ l i _ => (l.read_const i (Real.log ‖x‖)).symm⟩

theorem fixedReal (x : ℝ) :
    Mark x (r := r) ⟨x ≠ 0, fun _ _ => 0⟩ :=
  Fits.changeNZ (fixed r x) abs_ne_zero.symm

theorem zero (E : ℋ (Type*)) [∀ [Cur], SeminormedAddCommGroup E] :
    Mark (0 : ℋ E) (r := r) ⟨False, fun _ _ => 0⟩ := by
  refine ⟨⟨False.elim, fun h => ?_⟩, fun h => False.elim h⟩
  exact Ev.const_iff.mp (Ev.mono h (fun h0 => h0 norm_zero))

end

theorem one (r : ℋ ℝ) :
    Mark (1 : ℋ ℝ) (r := r) ⟨True, fun _ _ => 0⟩ :=
  Fits.changeNZ (fixedReal r 1) (iff_of_true trivial one_ne_zero)

theorem anchor (K : Scale) :
    Mark K.val (r := K.val) ⟨True, fun l _ => l.unit⟩ :=
  Fits.mark ⟨iff_of_true trivial (Ev.all K.pos.ne'), fun _ _ _ hi => hi.symm⟩

variable {a b : Ink r} {E F : ℋ (Type*)}

theorem norm [∀ [Cur], Norm E] {x : ℋ E} (hx : Mark x a) :
    Mark ‖x‖ a := Fits.mark hx

-- absolute value defeq norm on ℝ

theorem neg [∀ [Cur], SeminormedAddCommGroup E] {x : ℋ E} (hx : Mark x a) :
    Mark (-x) a :=
  Fits.ofEq hx (norm_neg _)

section
variable [∀ [Cur], NormedDivisionRing E] {x y : ℋ E}

theorem mul (hx : Mark x a) (hy : Mark y b) :
    Mark (x*y) (Fits.times a b) :=
  (Fits.mul hx hy).ofEq (norm_mul _ _)

theorem inv (hx : Mark x a) :
    Mark x⁻¹ (Fits.recip a) :=
  (Fits.inv hx).ofEq (norm_inv _)

theorem div (hx : Mark x a) (hy : Mark y b) :
    Mark (x/y) (Fits.times a (Fits.recip b)) :=
  Fits.ofEq (mul hx (inv hy)) (congrArg (‖·‖) (div_eq_mul_inv ..))

theorem pow (hx : Mark x a) (p : ℕ) :
    Mark (x ^ p) (Fits.power a p) :=
  (Fits.rpow hx (Ev.all (norm_nonneg _)) p).ofEq
    ((norm_pow _ _).trans (Real.rpow_natCast _ _).symm)

theorem powSucc (hx : Mark x a) (p : ℕ) :
    Mark (x ^ p.succ) (Fits.powerPos a p.succ) :=
  Fits.changeNZ (pow hx p.succ)
    (or_iff_left (show (p.succ : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr p.succ_ne_zero)).symm

theorem zpow (hx : Mark x a) (p : ℤ) :
    Mark (x ^ p) (Fits.power a p) :=
  (Fits.rpow hx (Ev.all (norm_nonneg _)) p).ofEq
    ((norm_zpow _ _).trans (Real.rpow_intCast _ _).symm)

end

theorem smul [∀ [Cur], NormedField E] [∀ [Cur], SeminormedAddCommGroup F]
    [∀ [Cur], NormedSpace E F] {x : ℋ E} {y : ℋ F} (hx : Mark x a) (hy : Mark y b) :
    Mark (x • y) (Fits.times a b) :=
  (Fits.mul hx hy).ofEq (norm_smul _ _)

theorem rpow {x : ℋ ℝ} (hx : Mark x a) (hp : Plus x) (p : ℝ) :
    Mark (x ^ p) (Fits.power a p) :=
  ((Fits.of_mark hx).rpow hp p).mark

theorem sqrt {x : ℋ ℝ} (hx : Mark x a) (hp : Plus x) :
    Mark (Real.sqrt x) (Fits.powerPos a (1/2)) := by
  refine Fits.ofEq (Fits.changeNZ (rpow hx hp (1/2)) ?_) ?_
  · exact (or_iff_left (show (1/2 : ℝ) ≠ 0 by norm_num)).symm
  · exact fun [_] => congrArg (‖·‖) (Real.sqrt_eq_rpow _)

theorem ofReal {x : ℋ ℝ} (hx : Mark x a) :
    Mark (Complex.ofReal x) a :=
  Fits.ofEq hx (Complex.norm_real _)

theorem I (r : ℋ ℝ) :
    Mark Complex.I (r := r) ⟨True, fun _ _ => 0⟩ :=
  Fits.changeNZ (fixed r Complex.I)
    (iff_of_true trivial (by rw [Complex.norm_I]; exact one_ne_zero))

open scoped ComplexConjugate in
theorem conjComplex {x : ℋ ℂ} (hx : Mark x a) :
    Mark (conj x) a :=
  Fits.ofEq hx (Complex.norm_conj _)

end Mark

namespace Plus

variable {x y : ℋ ℝ}

theorem le (hx : Plus x) (h : Ev (x ≤ y)) : Plus y :=
  (Ev.and hx h).mono fun h => h.1.trans h.2

theorem lt (hx : Plus x) (h : Ev (x < y)) : Plus y :=
  le hx (h.mono fun h => h.le)

theorem eq (hx : Plus x) (h : Ev (x = y)) : Plus y :=
  le hx (h.mono fun h => h.le)

theorem eq_rev (hy : Plus y) (h : Ev (x = y)) : Plus x :=
  le hy (h.mono fun h => h.ge)

theorem of_fixed (x : ℝ) (h : 0 ≤ x) : Plus x := Ev.all h

theorem zero : Plus 0 := Ev.all le_rfl

theorem one : Plus 1 := Ev.all zero_le_one

theorem of_nat (n : ℕ) : Plus n := Ev.all (Nat.cast_nonneg n)

theorem scale (K : Scale) : Plus K.val := Ev.all K.pos.le

theorem norm {E : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup E] (x : ℋ E) :
    Plus ‖x‖ := Ev.all (norm_nonneg _)

theorem sqrt (x : ℋ ℝ) : Plus (Real.sqrt x) := Ev.all (Real.sqrt_nonneg _)

theorem exp (x : ℋ ℝ) : Plus (Real.exp x) := Ev.all (Real.exp_pos _).le

theorem add (hx : Plus x) (hy : Plus y) : Plus (x+y) :=
  (Ev.and hx hy).mono fun h => add_nonneg h.1 h.2

theorem mul (hx : Plus x) (hy : Plus y) : Plus (x*y) :=
  (Ev.and hx hy).mono fun h => mul_nonneg h.1 h.2

theorem div (hx : Plus x) (hy : Plus y) : Plus (x/y) :=
  (Ev.and hx hy).mono fun h => div_nonneg h.1 h.2

theorem inv (hx : Plus x) : Plus x⁻¹ :=
  Ev.mono hx (fun h => inv_nonneg.mpr h)

theorem pow (hx : Plus x) (n : ℕ) : Plus (x ^ n) :=
  Ev.mono hx (fun h => pow_nonneg h n)

theorem powEven (x : ℋ ℝ) (n : ℕ) : Plus (x ^ (n+n)) :=
  Ev.all ((show Even (n+n) from ⟨n, rfl⟩).pow_nonneg _)

theorem zpow (hx : Plus x) (n : ℤ) : Plus (x ^ n) :=
  Ev.mono hx (fun h => zpow_nonneg h n)

theorem rpow (hx : Plus x) (n : ℝ) : Plus (x ^ n) :=
  Ev.mono hx (fun h => Real.rpow_nonneg h n)

theorem max_left (hx : Plus x) (y : ℋ ℝ) : Plus (max x y) :=
  le hx (Ev.all (le_max_left _ _))

theorem max_right (hy : Plus y) (x : ℋ ℝ) : Plus (max x y) :=
  le hy (Ev.all (le_max_right _ _))

theorem min (hx : Plus x) (hy : Plus y) : Plus (min x y) :=
  (Ev.and hx hy).mono fun h => le_min h.1 h.2

end Plus

/-! ## Clauses

The tactic reads lemmas producing `Often`-clauses on ink expressions.
We parametrize over a finite batch of lenses; clauses for a max
must preserve the same choice at all resolutions. -/

/-- Conjunction over a finite batch of lenses (encoded directly as an
operation so the resulting formula reduces to syntax). -/
structure Batch (ok : Lens r → Prop) where
  all : (Lens r → Prop) → Prop
  intro {p : Reader → Lens r → Prop} :
    (∀ l, ok l → Often fun i => p i l) → Often fun i => all (p i)

namespace Batch

variable (ok : Lens r → Prop)

def none : Batch ok where
  all _ := True
  intro _ := Often.pure fun _ => trivial

def single (l : Lens r) (h : ok l) : Batch ok where
  all p := p l
  intro t := t _ h

def both (b c : Batch ok) : Batch ok where
  all p := b.all p ∧ c.all p
  intro t := (b.intro t).pair (c.intro t)

end Batch

def Coarser (r : ℋ ℝ) (c : Cone) (l : Lens r) : Prop := Below c l.cone
def Finer (r : ℋ ℝ) (c : Cone) (l : Lens r) : Prop := Below l.cone c

namespace Clause

variable {a b t : Ink r} {c : Cone} {x y : ℋ ℝ}

def Big {ok} (w : Batch (r := r) ok) (i : Reader) (a b : Ink r) :=
  b.nz ∧ w.all fun l => a.log l i ≤ b.log l i

/-- a bounded by b: if nonzero, then b too is nonzero, and
the log formulas compare at each lens (of the batch). -/
def Bound {ok} (w : Batch (r := r) ok) (i : Reader) (a b : Ink r) :=
  a.nz → Big w i a b

private theorem boundLemma (w : Batch (Coarser r c)) (hx : Fits a x) (hy : Fits b y)
    (h : Rel c x y) :
    Often (fun i => Bound w i a b) := by
  apply Often.imp
  intro ha
  obtain ⟨ny, h⟩ := h (hx.nz.mp ha)
  have hb := hy.nz.mpr ny
  refine (Often.pure (fun _ => hb)).pair ?_
  apply w.intro
  intro l hl
  refine (l.calib.pair (l.le (hl _ h))).mono ?_
  intro i hi
  rw [hx.log ha l i hi.1, hy.log hb l i hi.1]
  exact hi.2

theorem bound (w : Batch (Coarser r c)) (hx : Mark x a) (hy : Mark y b)
    (h : Rel c x y) :
    Often (fun i => Bound w i a b) :=
  boundLemma w (Fits.of_mark hx) (Fits.of_mark hy) h

section
variable (w : Batch (Coarser r c)) (s : Batch (Finer r c))

/-- a strictly bigger than b: a is nonzero. If b too is nonzero, we
have a strict log comparison at finer resolutions (and at least weak
at coarser ones). -/
def Strict (i : Reader) (a b : Ink r) :=
  a.nz ∧ (b.nz →
    (w.all fun l => b.log l i ≤ a.log l i) ∧
    (s.all fun l => b.log l i < a.log l i))

theorem strict (hx : Mark x a) (hy : Mark y b) (h : ¬ Rel c x y) :
    Often (fun i => Strict w s i a b) := by
  have nx : NZ x := by
    by_contra hx
    exact h (fun hn => (hx hn).elim)
  have fx := Fits.of_mark hx
  have fy := Fits.of_mark hy
  have ha := fx.nz.mpr nx
  refine (Often.pure (fun _ => ha)).pair (Often.imp ?_)
  intro hb
  have hxy : ¬ c.small (Log x - Log y) := fun e => h (fun _ => ⟨fy.nz.mp hb, e⟩)
  apply Often.pair
  · have hh := c.neg_small hxy
    rw [neg_sub] at hh
    have weak : Rel c y x := fun _ => ⟨nx, hh⟩
    exact (bound w hy hx weak).mono fun _ hi => (hi hb).2
  · apply s.intro
    intro l hl
    refine (l.calib.pair (l.lt (fun e => hxy (hl _ e)))).mono ?_
    intro i hi
    rw [fx.log ha l i hi.1, fy.log hb l i hi.1]
    exact hi.2

theorem strictOne (hx : Mark x a) (hy : Mark y b) (h : ¬ (Rel c x y ∧ Rel c y x)) :
    Often (fun i => Strict w s i a b ∨ Strict w s i b a) := by
  by_cases hxy : Rel c x y
  · exact (strict w s hy hx (fun e => h ⟨hxy, e⟩)).mono fun _ => Or.inr
  · exact (strict w s hx hy hxy).mono fun _ => Or.inl

end

variable (w : Batch (Coarser r fine))

theorem order (hx : Mark x a) (hy : Mark y b) (hp : Plus x) (h : Ev (x ≤ y)) :
    Often (fun i => Bound w i a b) := by
  apply bound _ hx hy
  apply (dom_real ordinary).mp
  apply Gauge.Dom.of_le
  evt [hp, h] with hp h
  rw [Real.norm_eq_abs, abs_of_nonneg hp]
  exact h.trans (le_abs_self _)

theorem orderLt (hx : Mark x a) (hy : Mark y b) (hp : Plus x) (h : Ev (x < y)) :
    Often (fun i => b.nz ∧ Bound w i a b) := by
  have hb : NZ y := (Ev.and hp h).mono fun p => (p.left.trans_lt p.right).ne'
  exact (Often.pure (fun _ => (Fits.of_mark hy).nz.mpr hb)).pair
    (order w hx hy hp (h.mono fun h => h.le))

section
variable {E : ℋ (Type*)} [∀ [Cur], Norm E] {x y : ℋ E}

theorem eq (hx : Mark x a) (hy : Mark y b) (h : Ev (x = y)) :
    Often (fun i => Bound w i a b ∧ Bound w i b a) := by
  have hy' : Fits b ‖x‖ :=
    Fits.congr hy (h.mono fun e => congrArg (fun z => |‖z‖|) e.symm)
  have refl := (dom_real (x := ‖x‖) ordinary).mp Gauge.Dom.refl
  exact (boundLemma w hx hy' refl).pair (boundLemma w hy' hx refl)

end

theorem ne {E : ℋ (Type*)} [∀ [Cur], NormedAddCommGroup E]
    {x y : ℋ E} (hx : Mark x a) (hy : Mark y b) (h : Ev (x ≠ y)) :
    Often (fun _ => a.nz ∨ b.nz) := by
  apply Often.pure
  intro
  rw [Fits.nz hx, Fits.nz hy]
  apply Ev.or_iff.mp
  evt [h]
  by_cases h0 : x = 0
  · exact Or.inr (norm_ne_zero_iff.mpr (fun e => h (h0.trans e.symm)))
  · exact Or.inl (norm_ne_zero_iff.mpr h0)

/-- t bounded by a or b (common choice at all resolutions).
This encodes e.g. the non-Archimedean triangle inequality. -/
def Either (i : Reader) (t a b : Ink r) :=
  t.nz → Big w i t a ∨ Big w i t b

private theorem either (hx : Fits a x) (hy : Fits b y)
    {z : ℋ ℝ} (hz : Fits t z) (h : ∀ [Cur], |z| ≤ |x| + |y|) :
    Often (fun i => Either w i t a b) := by
  have h' : ordinary.Dom z (|x| + |y|) :=
    .of_le (Ev.all (h.trans (le_abs_self _)))
  have hc : ordinary.Dom z x ∨ ordinary.Dom z y := by
    rcases Gauge.Dom.total (G := ordinary) x y with hxy | hyx
    · exact Or.inr (h'.trans (hxy.norm.add Gauge.Dom.refl.norm))
    · exact Or.inl (h'.trans (Gauge.Dom.refl.norm.add hyx.norm))
  rcases hc with hc | hc
  · exact (boundLemma w hz hx ((dom_real _).mp hc)).mono fun _ hi hn => Or.inl (hi hn)
  · exact (boundLemma w hz hy ((dom_real _).mp hc)).mono fun _ hi hn => Or.inr (hi hn)

def Sum (i : Reader) (t a b : Ink r) :=
  Either w i t a b ∧ Either w i a t b ∧ Either w i b t a

section
variable {E : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup E] {x y : ℋ E}

private theorem tri {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    |‖x+y‖| ≤ |‖x‖| + |‖y‖| := by
  simpa only [abs_norm] using norm_add_le x y

theorem add (hx : Mark x a) (hy : Mark y b) (hz : Mark (x+y) t) :
    Often (fun i => Sum w i t a b) := by
  refine (either w hx hy hz (tri ..)).pair
    ((either w hz hy hx ?_).pair (either w hz hx hy ?_))
  · intro
    simpa only [add_neg_cancel_right, norm_neg] using tri (x+y) (-y)
  · intro
    change |‖y‖| ≤ |‖x+y‖| + |‖x‖|
    rw [add_comm x y]
    simpa only [add_neg_cancel_right, norm_neg] using tri (y+x) (-x)

theorem sub (hx : Mark x a) (hy : Mark y b) (hz : Mark (x-y) t) :
    Often (fun i => Sum w i t a b) :=
  add w hx (Mark.neg hy)
    (Fits.ofEq hz (congrArg (‖·‖) (sub_eq_add_neg ..).symm))

end

def Join (i : Reader) (t a b : Ink r) :=
  Either w i t a b ∧ Bound w i a t ∧ Bound w i b t

theorem addPlus (hx : Mark x a) (hy : Mark y b) (hz : Mark (x+y) t)
    (px : Plus x) (py : Plus y) :
    Often (fun i => Join w i t a b) :=
  (either w hx hy hz (tri ..)).pair <|
    (order w hx hz px (Ev.mono py fun h => le_add_of_nonneg_right h)).pair
    (order w hy hz py (Ev.mono px fun h => le_add_of_nonneg_left h))

private theorem abs_max_le (x y : ℝ) : |max x y| ≤ |x| + |y| := by
  rcases max_choice x y with h | h
  · rw [h]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · rw [h]
    exact le_add_of_nonneg_left (abs_nonneg _)

theorem maxUpper (hx : Mark x a) (hy : Mark y b) (hz : Mark (max x y) t) :
    Often (fun i => Either w i t a b) :=
  either w (Fits.of_mark hx) (Fits.of_mark hy) (Fits.of_mark hz)
    (abs_max_le ..)

theorem maxLowerLeft (hx : Mark x a) (y : ℋ ℝ) (hz : Mark (max x y) t) (px : Plus x) :
    Often (fun i => Bound w i a t) :=
  order w hx hz px (Ev.all (le_max_left _ _))

theorem maxLowerRight (x : ℋ ℝ) (hy : Mark y b) (hz : Mark (max x y) t) (py : Plus y) :
    Often (fun i => Bound w i b t) :=
  order w hy hz py (Ev.all (le_max_right _ _))

def Meet (i : Reader) (t a b : Ink r) :=
  Bound w i t a ∧ Bound w i t b ∧ (a.nz → b.nz → Big w i a t ∨ Big w i b t)

theorem minPlus (hx : Mark x a) (hy : Mark y b) (hz : Mark (min x y) t) (hp : Plus (min x y)) :
    Often (fun i => Meet w i t a b) := by
  refine (order w hz hx hp (Ev.all (min_le_left _ _))).pair
    ((order w hz hy hp (Ev.all (min_le_right _ _))).pair ?_)
  have hc : Ev (min x y = x ∨ min x y = y) := Ev.all (min_choice ..)
  rcases Ev.or_iff.mp hc with h | h
  · exact (eq w hz hx h).mono fun _ hi ha _ => Or.inl (hi.right ha)
  · exact (eq w hz hy h).mono fun _ hi _ hb => Or.inr (hi.right hb)

section
variable {E F : ℋ (Type*)} [∀ [Cur], SeminormedAddCommGroup E] [∀ [Cur], SeminormedAddCommGroup F]

private theorem mono {x : ℋ E} {y : ℋ F} (hx : Mark x a) (hy : Mark y b)
    (h : Ev (‖x‖ ≤ ‖y‖)) : Often (fun i => Bound w i a b) :=
  order w (Mark.norm hx) (Mark.norm hy) (Plus.norm _) h

theorem fst {x : ℋ (E × F)} (hx : Mark x a) (hy : Mark x.1 b) :
    Often (fun i => Bound w i b a) :=
  mono w hy hx (Ev.all (norm_fst_le _))

theorem snd {x : ℋ (E × F)} (hx : Mark x a) (hy : Mark x.2 b) :
    Often (fun i => Bound w i b a) :=
  mono w hy hx (Ev.all (norm_snd_le _))

theorem prod {x : ℋ E} {y : ℋ F} (hx : Mark x a) (hy : Mark y b) (hz : Mark (x, y) t) :
    Often (fun i => Join w i t a b) :=
  (either w hx hy hz (abs_max_le ‖x‖ ‖y‖)).pair
    ((fst w hz hx).pair (snd w hz hy))

end

theorem mul {E : ℋ (Type*)} [∀ [Cur], NonUnitalSeminormedRing E] {x y : ℋ E}
    (hx : Mark x a) (hy : Mark y b) (hz : Mark (x*y) t) :
    Often (fun i => Bound w i t (Fits.times a b)) :=
  order w (Mark.norm hz) (Fits.mul hx hy).mark (Plus.norm _) (Ev.all (norm_mul_le ..))

theorem scale (K : Scale) (hx : Mark K.val a) :
    Often (fun i => a.nz ∧ w.all fun l => 0 ≤ a.log l i) :=
  order w (Mark.one r) hx Plus.one (Ev.all K.one_lt.le)
    |>.mono fun _ h => h trivial

theorem exp (x : ℋ ℝ) (hx : Mark (Real.exp x) a) :
    Often (fun _ => a.nz) :=
  Often.pure fun _ => (Fits.of_mark hx).nz.mpr (Ev.all (Real.exp_pos _).ne')

end Clause

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Dominance
