module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VPrice
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance

-- shared internals; see below

/-!
# Vector dominance via soft logs

`vdom` blends dominance arithmetic with pointwise (VPrice) arithmetic.

The tactic

* uses the lenses of `Dominance` (reading soft logs of expressions),
* generates pointwise inequalities from strict inequalities between
  soft logs (directed bridges),
* then lets `VPrice` do its linear / triangle reasoning on the pointwise
  side. In fact all constraints, including those on the logs themselves,
  stay within the same arithmetic problem.

Soft logs are additive for products even with zeros: instead of −∞,
at zero take an artificial value falling off to −∞ in an auxiliary
limit, allowing any choice there as long as it does fall off.
This is simple and avoids some case splits.

`Usually` combines both limits (reader, then auxiliary).
For example, if $s_x, s_y$ express the norms and $L_x, L_y$ their
soft logs at some lens, and $G$ is a large constant, we have,
usually, the bridge

  $L_x < L_y \implies G s_x \le s_y$.

Indeed if instead $G s_x > s_y$ eventually, then $s_x$
is nonzero and dominates $s_y$. So $L_x$ is the exact lens reading
and is at least $L_y$.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom

set_option autoImplicit false
noncomputable section

open Dominance Filter

@[expose] public section

/-! ## Soft logs -/

structure Trial where
  r : Reader
  floor : ℝ

def Usually (p : Trial → Prop) : Prop :=
  Often fun r => ∀ᶠ t in atBot, p ⟨r, t⟩

variable {p q : Trial → Prop}

theorem Usually.pure (h : ∀ t, p t) : Usually p :=
  Often.pure fun _ => Eventually.of_forall fun _ => h _

theorem Usually.pair (hp : Usually p) (hq : Usually q) : Usually fun t => p t ∧ q t :=
  (Often.pair hp hq).mono fun _ h => h.1.and h.2

theorem Usually.mono (hp : Usually p) (h : ∀ t, p t → q t) : Usually q :=
  Often.mono hp fun _ hp => hp.mono fun _ => h _

theorem Usually.reject (hp : Usually p) (h : ∀ t, p t → False) : False :=
  Often.reject hp fun _ hp => hp.exists.elim fun _ => h _

abbrev Trial.i (t : Trial) : Cur := t.r.i

theorem ofEv (q : ℋ Prop) (h : Ev q) : Usually fun t => @q t.i :=
  Ev.mono h fun h => Eventually.of_forall fun _ => h

/-- Annotation of a magnitude. -/
structure Ink (a : ℋ ℝ) where
  size : ℋ ℝ
  read : Lens a → Trial → ℝ

abbrev Ink.mag {a : ℋ ℝ} (ink : Ink a) (t : Trial) := @ink.size t.i

variable {a : ℋ ℝ}

/-- Certify a soft log. -/
structure Fits (k : Ink a) : Prop where
  nn : Plus k.size
  exact : NZ k.size → ∀ l, Usually fun t => k.read l t = l.L t.r k.size
  /-- When zero, softened log trends to -∞. -/
  falls : ¬ NZ k.size → ∀ l (b : Reader → ℝ), Usually fun t => k.read l t < b t.r

namespace Fits

variable {k m : Ink a}

theorem ceiling (hk : Fits k) (l : Lens a) : Usually fun t => k.read l t ≤ l.L t.r k.size := by
  by_cases nz : NZ k.size
  · exact (hk.exact nz l).mono fun _ e => e.le
  · exact (hk.falls nz l (fun r => l.L r k.size)).mono fun _ e => e.le

theorem lit (hk : Fits k) (nz : NZ k.size) :
    Usually fun t => 0 < k.mag t :=
  ofEv (0 < k.size) ((Ev.and hk.nn nz).mono fun h => lt_of_le_of_ne h.1 (Ne.symm h.2))

theorem dead (hk : ¬ NZ k.size) : Usually fun t => k.mag t ≤ 0 :=
  ofEv (k.size ≤ 0) ((not_nz hk).mono fun h => h.le)

open Classical in
def soft (a x : ℋ ℝ) : Ink a :=
  ⟨x, fun l t => if NZ x then l.L t.r x else t.floor⟩

-- Keep its log atom opaque to Price via this alias.

def level (x : ℋ ℝ) (l : Lens a) (t : Trial) := (soft a x).read l t

theorem softOK (x : ℋ ℝ) (h : Plus x) :
    Fits (a := a) ⟨x, level x⟩ where
  nn := h
  exact nz _ := .pure fun _ => ite_eq_left nz
  falls nz _ b := Often.pure fun r =>
    (eventually_lt_atBot (b r)).mono fun _ h => (ite_eq_right nz).trans_lt h

theorem replace (hk : Fits k) (x : ℋ ℝ) (e : ∀ [Cur], k.size = x) :
    Fits { k with size := x } := by
  have := funext (@e)
  subst x
  exact hk

def times (k m : Ink a) : Ink a :=
  ⟨k.size * m.size, fun l t => k.read l t + m.read l t⟩

/-- Soft logs add. -/
theorem mul (hk : Fits k) (hm : Fits m) : Fits (times k m) := by
  have nz : NZ (times k m).size ↔ NZ k.size ∧ NZ m.size :=
    (Ev.iff_iff.mp (Ev.all mul_ne_zero_iff)).trans Ev.and_iff
  refine ⟨Plus.mul hk.nn hm.nn, ?_, ?_⟩
  · intro h l
    obtain ⟨hk', hm'⟩ := nz.mp h
    refine ((hk.exact hk' l).pair (hm.exact hm' l)).mono fun t h => ?_
    simp only [times, h.1, h.2]
    unfold Lens.L
    rw [← map_add]
    exact l.read_congr _ ((Ev.and hk' hm').mono fun h => (Real.log_mul h.1 h.2).symm)
  · intro h l b
    rcases not_and_or.mp (mt nz.mpr h) with h | h
    · exact ((hk.falls h l (fun r => b r - l.L r m.size)).pair (hm.ceiling l)).mono
        fun _ hy => (add_le_add le_rfl hy.2).trans_lt (lt_sub_iff_add_lt.mp hy.1)
    · exact ((hm.falls h l (fun r => b r - l.L r k.size)).pair (hk.ceiling l)).mono
        fun _ hy => (add_le_add hy.2 le_rfl).trans_lt (lt_sub_iff_add_lt'.mp hy.1)

theorem fromInk {x : ℋ ℝ} {i : Dominance.Ink a} (nn : Plus x)
    (h : Dominance.Fits i x) (nz : NZ x) :
    Fits ⟨x, fun l t => i.log l t.r⟩ where
  nn := nn
  exact _ l := l.calib.mono fun r e =>
    Eventually.of_forall fun _ => h.log (h.nz.mpr nz) l r e
  falls n := False.elim (n nz)

end Fits

/-! ## Constructing marks -/

/-- Expression marked with symbolic size (an expression for its norm) and soft logs. -/
structure Mark {E : ℋ (Type*)} [∀ [Cur], Norm E] (x : ℋ E) (k : Ink a) : Prop extends Fits k where
  eq : ∀ [Cur], k.size = ‖x‖

variable {k m : Ink a}

namespace Mark

variable {E F : ℋ (Type*)}

theorem atom (a) [∀ [Cur], SeminormedAddCommGroup E] (x : ℋ E) :
    Mark x (a := a) ⟨‖x‖, Fits.level ‖x‖⟩ :=
  ⟨Fits.softOK _ (Plus.norm _), rfl⟩

theorem norm [∀ [Cur], SeminormedAddCommGroup E] {x : ℋ E}
    (h : Mark x k) : Mark ‖x‖ k := by
  obtain ⟨f, e⟩ := h
  exact ⟨f, e.trans (norm_norm _).symm⟩

theorem neg [∀ [Cur], SeminormedAddCommGroup E] {x : ℋ E}
    (h : Mark x k) : Mark (-x) k := by
  obtain ⟨f, e⟩ := h
  exact ⟨f, e.trans (norm_neg _).symm⟩

theorem dist [∀ [Cur], SeminormedAddCommGroup E] (a) (x y : ℋ E) :
    Mark (dist x y) (a := a) ⟨dist x y, Fits.level (dist x y)⟩ :=
  ⟨Fits.softOK _ (Ev.all dist_nonneg), (abs_of_nonneg dist_nonneg).symm⟩

/-- Multiplicativity; size is the norm of product (not product of norms),
so pointwise estimates can refer to it without nonlinear reasoning. -/
def times (k m : Ink a) (z : ℋ ℝ) : Ink a :=
  { Fits.times k m with size := z }

theorem prod [∀ [Cur], Norm E] [∀ [Cur], Norm F] {G : ℋ (Type*)} [∀ [Cur], Norm G]
    {x : ℋ E} {y : ℋ F} (hx : Mark x k) (hy : Mark y m)
    (z : ℋ G) (e : ∀ [Cur], ‖z‖ = ‖x‖ * ‖y‖) : Mark z (times k m ‖z‖) := by
  obtain ⟨fx, ex⟩ := hx
  obtain ⟨fy, ey⟩ := hy
  refine ⟨(fx.mul fy).replace _ ?_, rfl⟩
  intro
  simp only [Fits.times, ex, ey, e]

theorem mul [∀ [Cur], NormedDivisionRing E] {x y : ℋ E}
    (hx : Mark x k) (hy : Mark y m) : Mark (x*y) (times k m ‖x*y‖) :=
  prod hx hy _ (norm_mul ..)

theorem smul [∀ [Cur], NormedField E] [∀ [Cur], SeminormedAddCommGroup F]
    [∀ [Cur], NormedSpace E F] {x : ℋ E} {y : ℋ F}
    (hx : Mark x k) (hy : Mark y m) : Mark (x • y) (times k m ‖x • y‖) :=
  prod hx hy _ (norm_smul ..)

theorem div {x y : ℋ ℝ} (hx : Mark x k) (hy : Mark y⁻¹ m) :
    Mark (x / y) (times k m ‖x / y‖) :=
  prod hx hy _ (by intro; rw [div_eq_mul_inv, norm_mul])

theorem power [∀ [Cur], NormedDivisionRing E] {x : ℋ E} (hx : Mark x k)
    (n : ℕ) (hn : 0 < n) :
    Mark (x^n) ⟨‖x^n‖, fun l t => (n : ℝ) * k.read l t⟩ := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [pow_one, Nat.cast_one, one_mul]
    obtain ⟨f, e⟩ := hx
    exact ⟨f.replace _ e, rfl⟩
  | succ n hn ih =>
    simp only [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

theorem powerSign [∀ [Cur], NormedDivisionRing E] {x : ℋ E} (hx : Mark x k)
    (n : ℕ) (hn : 0 < n) :
    Usually fun t =>
      (k.mag t ≤ 0 ∧ ‖@x t.i ^ n‖ ≤ 0) ∨
      (0 < k.mag t ∧ 0 < ‖@x t.i ^ n‖) := by
  refine .pure fun t => ?_
  rw [norm_pow, ← @hx.eq t.i]
  have nn : 0 ≤ k.mag t := le_trans (norm_nonneg _) (@hx.eq t.i).ge
  rcases nn.eq_or_lt with e | p
  · left
    change k.mag t ≤ 0 ∧ (k.mag t)^n ≤ 0
    rw [← e, zero_pow hn.ne']
    exact ⟨le_rfl, le_rfl⟩
  · exact .inr ⟨p, pow_pos p _⟩

end Mark

namespace Fits

theorem sync (hk : Fits k) (hm : Fits m) (l : Lens a)
    (e : k.read l = m.read l) : NZ k.size → NZ m.size := by
  intro h
  by_contra n
  exact ((hk.exact h l).pair (hm.falls n l (fun r => l.L r k.size))).reject
    fun _ p => p.2.ne (by rw [← e]; exact p.1)

/-- Even if only given a product decomposition of the soft logs, we can
infer the zero pattern. (In applications we already know that `z` is
the product, but we don't need to pass that information through the
compiler.) -/
theorem productNZ (l : Lens a) (hk : Fits k) (hm : Fits m) {z : ℋ ℝ}
    (h : Fits (Mark.times k m z)) :
    NZ z ↔ NZ k.size ∧ NZ m.size := by
  have p := hk.mul hm
  exact Iff.trans ⟨h.sync p l rfl, p.sync h l rfl⟩
    ((Ev.iff_iff.mp (Ev.all mul_ne_zero_iff)).trans Ev.and_iff)

end Fits

/-- For syntactically positive real terms (scale powers). -/
structure Lit (k : Ink a) : Prop extends Fits k where
  pos : ∀ [Cur], 0 < k.size

namespace Lit

theorem mark (h : Lit k) : Mark k.size k := ⟨h.toFits, (abs_of_pos h.pos).symm⟩

theorem nz (h : Lit k) : NZ k.size := Ev.all h.pos.ne'

theorem anchor (K : Scale) :
    Lit (a := K.val) ⟨K.val, fun l _ => l.unit⟩ :=
  ⟨Fits.fromInk (Plus.scale K) (Dominance.Fits.of_mark (Dominance.Mark.anchor K))
    (Ev.all K.pos.ne'), K.pos⟩

theorem other (a) (K : Scale) :
    Lit (a := a) ⟨K.val, Fits.level K.val⟩ :=
  ⟨Fits.softOK _ (Plus.scale K), K.pos⟩

theorem fixed (a) (x : ℝ) (h : 0 < x) :
    Lit (a := a) ⟨x, fun _ _ => 0⟩ :=
  ⟨Fits.fromInk (Ev.all h.le) (Dominance.Fits.of_mark (Dominance.Mark.fixedReal a x))
    (Ev.all h.ne'), h⟩

theorem posOne : 0 < (1 : ℝ) := one_pos

theorem posNumeral (n : ℕ) : 0 < (n.succ : ℝ) := Nat.cast_pos.mpr n.succ_pos

theorem power (h : Lit k) (b : ℝ) :
    Lit ⟨k.size ^ b, fun l t => b * k.read l t⟩ := by
  have p : ∀ [Cur], 0 < k.size ^ b := Real.rpow_pos_of_pos h.pos _
  refine ⟨⟨Ev.all p.le, ?_, fun n => (n (Ev.all p.ne')).elim⟩, p⟩
  intro _ l
  refine (h.exact h.nz l).mono fun t ht => ?_
  change b * k.read l t = _
  rw [ht]
  unfold Lens.L
  rw [← smul_eq_mul, ← map_smul]
  exact l.read_congr _ (Ev.all (Real.log_rpow h.pos b).symm)

theorem epoch [Epoch] :
    Lit (a := Ep.K.val) ⟨Ep.H.val, fun l _ => Ep.a * l.unit⟩ :=
  power (anchor Ep.K) Ep.a

theorem inv (h : Lit k) : Lit ⟨k.size⁻¹, fun l t => -k.read l t⟩ := by
  simpa only [Real.rpow_neg_one, neg_one_mul] using h.power (-1)

end Lit

/-! ## Emitting clauses

We derive log and pointwise constraints in a form ready to hand to
the arithmetic solver at a common trial, e.g., we know the size of
a product vanishes if and only if the size of at least one factor
vanishes, and we generate a pair of clauses for the solver to
propagate that.

The reader setups in Dominance give a way to read order at multiple
resolutions simultaneously. Each lens `l` turns the order at its
resolution into real order in a precise sense; here we transfer this
to soft logs. E.g., `Below c l.cone` means weak dominance at `c`
implies the same at `l` (so think: using a coarser or equally fine
lens; for strict dominance, use a finer or equally fine lens). -/

namespace Clause

variable {x y : ℋ ℝ} {c : Cone}

theorem rel (hx : Mark x k) (hy : Mark y m) :
    Dominance.Rel c x y ↔ Dominance.Rel c k.size m.size := by
  have absFacts (z : ℋ ℝ) (j : Ink a) (h : Mark z j) :
      (NZ j.size ↔ NZ z) ∧ Log j.size = Log z := by
    constructor
    · refine Ev.iff_iff.mp (Ev.all ?_)
      intro
      change j.size ≠ 0 ↔ _
      rw [h.eq]
      exact abs_ne_zero
    · funext i
      let := i
      change Real.log j.size = _
      rw [h.eq]
      exact Real.log_abs _
  unfold Dominance.Rel
  rw [(absFacts x k hx).1, (absFacts x k hx).2, (absFacts y m hy).1, (absFacts y m hy).2]

/-- Weak dominance translates to log order, provided the upper bound is nonzero. -/
private theorem weakRead (l : Lens a) (hl : Below c l.cone)
    (hk : Fits k) (hm : Fits m) (h : Dominance.Rel c k.size m.size)
    (ny : NZ m.size) :
    Usually fun t => k.read l t ≤ m.read l t := by
  by_cases nx : NZ k.size
  · have often : Often fun r => l.L r k.size ≤ l.L r m.size :=
      l.le (hl _ (h nx).2)
    have ok : Usually fun t => l.L t.r k.size ≤ l.L t.r m.size :=
      often.mono fun _ h => Eventually.of_forall fun _ => h
    exact (ok.pair ((hk.exact nx l).pair (hm.exact ny l))).mono fun _ p =>
      p.2.1.trans_le (p.1.trans_eq p.2.2.symm)
  · exact ((hk.falls nx l fun r => l.L r m.size).pair (hm.exact ny l)).mono
      fun _ p => p.1.le.trans_eq p.2.symm

theorem weak (l : Lens a) (hl : Below c l.cone)
    (hx : Mark x k) (hy : Mark y m) (h : Dominance.Rel c x y) :
    Usually fun t => (k.read l t ≤ m.read l t ∧ 0 < m.mag t) ∨ k.mag t ≤ 0 := by
  have h := (rel hx hy).mp h
  by_cases nx : NZ k.size
  · exact ((weakRead l hl hx.toFits hy.toFits h (h nx).1).pair (hy.lit (h nx).1)).mono
      fun _ => Or.inl
  · exact (Fits.dead nx).mono fun _ => Or.inr

theorem upper (l : Lens a) (hl : Below c l.cone)
    (hx : Mark x k) (hy : Lit m) (h : Dominance.Rel c x m.size) :
    Usually fun t => k.read l t ≤ m.read l t :=
  weakRead l hl hx.toFits hy.toFits ((rel hx hy.mark).mp h) hy.nz

theorem lower (l : Lens a) (hl : Below c l.cone)
    (hx : Lit k) (hy : Mark y m) (h : Dominance.Rel c k.size y) :
    Usually fun t => k.read l t ≤ m.read l t ∧ 0 < m.mag t := by
  have h := (rel hx.mark hy).mp h
  exact (weakRead l hl hx.toFits hy.toFits h (h hx.nz).1).pair (hy.lit (h hx.nz).1)

theorem swap {c : Cone} {x y : ℋ ℝ} (h : ¬ Dominance.Rel c x y) : Dominance.Rel c y x := by
  intro ny
  have s := c.neg_small (fun e => h (fun _ => ⟨ny, e⟩))
  rw [neg_sub] at s
  exact ⟨by_contra fun n => h (fun nx => False.elim (n nx)), s⟩

theorem strict (l : Lens a) (hl : Below l.cone c)
    (hx : Mark x k) (hy : Mark y m) (h : ¬ Dominance.Rel c x y) :
    Usually fun t => m.read l t < k.read l t ∧ 0 < k.mag t := by
  have h := mt (rel hx hy).mpr h
  have nx : NZ k.size := by
    by_contra n
    exact h fun nx => False.elim (n nx)
  refine Usually.pair ?_ (hx.lit nx)
  by_cases ny : NZ m.size
  · have ok : Usually fun t => l.L t.r m.size < l.L t.r k.size :=
      (l.lt (fun e => h fun _ => ⟨ny, hl _ e⟩)).mono fun _ h => Eventually.of_forall fun _ => h
    exact (ok.pair ((hx.exact nx l).pair (hy.exact ny l))).mono fun _ p =>
      p.2.2.trans_lt (p.1.trans_eq p.2.1.symm)
  · exact ((hy.falls ny l fun r => l.L r k.size).pair (hx.exact nx l)).mono
      fun _ p => p.1.trans_eq p.2.symm

theorem strictRead (l : Lens a) (hl : Below l.cone c)
    (hx : Mark x k) (hy : Mark y m) (h : ¬ Dominance.Rel c x y) :
    Usually fun t => m.read l t < k.read l t :=
  (strict l hl hx hy h).mono fun _ => And.left

theorem strictOr (l : Lens a) (hl : Below l.cone c)
    (hx : Mark x k) (hy : Mark y m) (h : ¬ (Dominance.Rel c x y ∧ Dominance.Rel c y x)) :
    Usually fun t => (m.read l t < k.read l t ∧ 0 < k.mag t) ∨
      (k.read l t < m.read l t ∧ 0 < m.mag t) := by
  rcases not_and_or.mp h with h | h
  · exact (strict l hl hx hy h).mono fun _ => Or.inl
  · exact (strict l hl hy hx h).mono fun _ => Or.inr

/-- Bridge from soft log order to pointwise comparison. -/
theorem bridge (g : ℝ) (l : Lens a)
    (hk : Fits k) (hm : Fits m) :
    Usually fun t => m.read l t ≤ k.read l t ∨ g * k.mag t ≤ m.mag t := by
  by_cases p : Ev (g * k.size ≤ m.size)
  · exact (ofEv _ p).mono fun _ => Or.inr
  have n := (Ev.not_iff.mpr p).mono fun e => lt_of_not_ge e
  have nx : NZ k.size :=
    (Ev.and n hm.nn).mono fun h e => by
      change k.size = 0 at e
      have := h.2.trans_lt h.1
      rw [e, mul_zero] at this
      exact lt_irrefl _ this
  refine (weakRead l (fine_below _) hm hk ?_ nx).mono fun _ => Or.inl
  refine (dom_real ordinary).mp ⟨g, ?_⟩
  evt [n, hk.nn, hm.nn] with h hx hy
  rw [Real.norm_eq_abs, abs_of_nonneg hx, abs_of_nonneg hy]
  exact h.le

theorem fixed (l : Lens a) (hk : Fits k) (z : ℝ) (e : (@k.size : Cur → ℝ) = fun _ => z) :
    Usually fun t => k.read l t ≤ 0 ∧ (0 ≤ k.read l t ∨ k.mag t ≤ 0) := by
  have hz (r) : l.L r k.size = 0 := by rw [e]; exact l.read_const r (Real.log z)
  refine Usually.pair ((hk.ceiling l).mono fun t h => h.trans_eq (hz _)) ?_
  by_cases nz : NZ k.size
  · exact (hk.exact nz l).mono fun _ h => Or.inl (h.trans (hz _)).ge
  · exact (Fits.dead nz).mono fun _ => Or.inr

theorem positive (h : Lit k) : Usually fun t => 0 < k.mag t :=
  h.lit h.nz

/-- Product nonzero forces both factors nonzero. -/
theorem factors (l : Lens a) (hk : Fits k) (hm : Fits m) {z : ℋ ℝ}
    (h : Fits (Mark.times k m z)) :
    Usually fun t => (0 < k.mag t ∧ 0 < m.mag t) ∨ @z t.i ≤ 0 := by
  by_cases nz : NZ z
  · obtain ⟨nx, ny⟩ := (Fits.productNZ l hk hm h).mp nz
    exact ((hk.lit nx).pair (hm.lit ny)).mono fun _ => Or.inl
  · exact (ofEv (z ≤ 0) ((not_nz nz).mono fun h => h.le)).mono fun _ => Or.inr

theorem product (l : Lens a) (hk : Fits k) (hm : Fits m) {z : ℋ ℝ}
    (h : Fits (Mark.times k m z)) :
    Usually fun t => 0 < @z t.i ∨ (k.mag t ≤ 0 ∨ m.mag t ≤ 0) := by
  by_cases nz : NZ z
  · exact (h.lit nz).mono fun _ => Or.inl
  rcases not_and_or.mp (mt (Fits.productNZ l hk hm h).mpr nz) with n | n
  · exact (Fits.dead n).mono fun _ e => Or.inr (Or.inl e)
  · exact (Fits.dead n).mono fun _ e => Or.inr (Or.inr e)

end Clause
end

/-! ## Parser and compiler

This uses shared internals of the Dominance tactic (so, keep the
two in sync). In particular:

* Helpers to work with `ℋ` expressions and normalize them for the
  arithmetic solver. E.g., `bodyOf` takes a sequence to an
  expression with bvar 0 standing for the cursor.
* Parsing of the input dominance comparisons into `Rel` facts.
* Choosing which lenses to use (`makePlan`).

It doesn't pass through Dominance's solver. We have our own
marking calculation, tailored to generate facts useful for
combining with pointwise arithmetic.

We make raw expressions applying the lemmas above, e.g.
`Clause.upper`. Keep in sync (including binder order, universe
parameters, the shape of theorem conclusions, etc.). As with the
neighboring tactics, assumes canonical inputs; we rely on the kernel
to actually check generated proof terms.
-/

meta section
open Lean Meta Dominance

initialize registerTraceClass `OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom

public structure Config extends toV : VPrice.Config where
  factor := false
  gap : Nat := 100_000_000
  products : Bool := true
  fractions : Bool := false
  dense : Bool := false
  npow : Bool := false

/-! ### Reading formulas

Use Dominance's parser for the valuation relations.
-/

/-- Three classes of input facts. -/
structure Reading where
  rel : Array (Input Expr) := #[]           -- valuation relations
  pts : Array (Expr × Expr) := #[]          -- pointwise: formula (bvar 0), Ev proof
  plain : Array Expr := #[] -- standalone (e.g. on exponents)

abbrev ReadM := StateRefT Reading MetaM

partial def scan (cfg : Price.Config) (neg : Bool) (t h : Expr) : ReadM Unit := withIncRecDepth do
  Core.checkSystem "vdom"
  let q ← expose cfg t
  match_expr q with
  | Not p =>
    if neg then scan cfg false p (elimNotNot p h) else scan cfg true p h
  | And a b =>
    unless neg do
      scan cfg false a (.proj ``And 0 h)
      scan cfg false b (.proj ``And 1 h)
  | Ev p =>
    let body := bodyOf p
    let (body, h) ← if neg then do
      let f ← mkAppM ``Iff.mpr #[mkApp (mkConst ``Ev.not_iff) p]
      pure (mkNot body, mkApp f h)
    else pure (body, h)
    modify fun s => { s with pts := s.pts.push (body, h) }
  | _ =>
    if let some n := q.getAppFn.constName? then
      let heads := [``Gauge.Dom, ``Scale.Bd, ``Scale.Lo, ``Scale.Mag, ``Scale.Modt, ``Scale.Negl]
      if heads.contains n then
        let (_, g) ← (gather cfg neg q h).run {}
        modify fun s => { s with rel := s.rel ++ g.inputs }
        return
      if ← pure (n == `OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.Fine) <||> isReducible n then
        if let some q ← Delta? q then
          return ← scan cfg neg q h
    let h := mkApp2 (mkConst ``id [.zero]) (if neg then mkNot q else q) h
    modify fun s => { s with plain := s.plain.push h }

def read (cfg : Price.Config) (facts : Array Expr) : MetaM Reading := do
  let act : ReadM Unit := do
    for h in facts do
      let q ← instantiateMVars (← inferType h)
      if ← isProp q then scan cfg false q h
  let (_, s) ← act.run {}
  let clean : NormM Reading := do
    let g ← Gather.clean { inputs := s.rel, arith := s.plain } cfg
    let pts ← s.pts.mapM fun (b, h) => return (← tidy cfg b, h)
    return ⟨g.inputs, pts, g.arith⟩
  clean.run' {}

/-! ### Interning terms of interest -/

inductive Shape where
  | raw (kids : List Nat)
  | dist (x y : Nat)
  | pass (lemmaName : Name) (x : Nat)
  | numeral (n : Nat)
  | scale (k : Expr)
  | pow (x : Nat) (b : Expr)
  | npow (x : Nat) (n : Expr)
  | inv (x : Nat)
  | mul (lemmaName : Name) (x y : Nat)
  deriving Inhabited

/-- We keep a Dominance-style `Dag` for `makePlan`; there we only report
the scale nodes. Our syntactic analysis for marking is different
(`shapes`, parallel to the DAG nodes; e.g. we don't attempt general
inverses because negating a soft log at zero wouldn't work). -/
structure Graph where
  d : Dag := {}
  shapes : Array Shape := #[]
  probes : Array Nat := #[]

abbrev GraphM := StateRefT Graph MetaM

def small (cfg : Config) (x : Expr) : Bool :=
  !cfg.fractions && x.isAppOfArity ``OfNat.ofNat 3

open Qq in
private def rinv (y : Q(ℝ)) : Expr := q($y⁻¹)

partial def intern (cfg : Config) (e : Expr) : GraphM Nat := withIncRecDepth do
  if let some i := (← get).d.memo[e]? then return i
  Core.checkSystem "vdom"
  let go := intern cfg
  let unary := fun x => do return Shape.raw [← go x]
  let binary := fun x y => do return Shape.raw [← go x, ← go y]
  let leaf := pure (Shape.raw [])
  let shape ← match_expr e with
    | Norm.norm _ _ x => pure (.pass ``Mark.norm (← go x))
    | abs _ _ _ x => pure (.pass ``Mark.norm (← go x))
    | Neg.neg _ _ x => pure (.pass ``Mark.neg (← go x))
    | Dist.dist _ _ x y => pure (.dist (← go x) (← go y))
    | Scale.val k i => if i.isBVar && !k.hasLooseBVars then pure (.scale k) else leaf
    | OfNat.ofNat _ n _ => if let some n := n.rawNatLit? then pure (.numeral n) else leaf
    | Inv.inv _ _ x => pure (.inv (← go x))
    | HPow.hPow a b _ _ x y =>
      if a == real && b == real && !y.hasLooseBVars then pure (.pow (← go x) y)
      else if cfg.npow && b.isConstOf ``Nat && !y.hasLooseBVars then pure (.npow (← go x) y)
      else unary x
    | HMul.hMul _ _ _ _ x y =>
      if small cfg x then unary y
      else if small cfg y then unary x
      else if cfg.products then pure (.mul ``Mark.mul (← go x) (← go y)) else binary x y
    | HSMul.hSMul _ _ _ _ x y =>
      if small cfg x then unary y
      else if cfg.products then pure (.mul ``Mark.smul (← go x) (← go y)) else binary x y
    | HDiv.hDiv a b _ _ x y =>
      if small cfg y then unary x
      else if cfg.products && a == real && b == real then
        pure (.mul ``Mark.div (← go x) (← go (rinv y)))
      else binary x y
    | HAdd.hAdd _ _ _ _ x y => binary x y
    | HSub.hSub _ _ _ _ x y => binary x y
    | Max.max _ _ x y => binary x y
    | Min.min _ _ x y => binary x y
    | Prod.mk _ _ x y => binary x y
    | Prod.fst _ _ x => unary x
    | Prod.snd _ _ x => unary x
    | Complex.ofReal x => unary x
    | Complex.re x => unary x
    | Complex.im x => unary x
    | _ => leaf
  let g ← get
  -- Only scale operations needed in the Dag for plan selection.
  let seq := hyper e
  let op := if let .scale k := shape then Op.scale k else Op.atom .anonymous
  let ty ← inferType seq
  let space := ty.bindingBody!
  let node := ⟨seq, space, op, space == real⟩
  set { g with d := g.d.insert e node, shapes := g.shapes.push shape }
  return g.shapes.size

/-- Terms in pointwise constraints: look for products/constants here too. -/
partial def probe (cfg : Config) (q : Expr) : GraphM Unit := withIncRecDepth do
  Core.checkSystem "vdom"
  let add := fun x => do
    let i ← intern cfg x
    modify fun g => { g with probes := g.probes.push i }
  let pair := fun x y => do add x; add y
  let rec₂ := fun x y => do probe cfg x; probe cfg y
  match_expr q with
  | Not x => probe cfg x
  | And x y => rec₂ x y
  | Or x y => rec₂ x y
  | Iff x y => rec₂ x y
  | Eq _ x y => pair x y
  | Ne _ x y => pair x y
  | LE.le _ _ x y => pair x y
  | LT.lt _ _ x y => pair x y
  | GE.ge _ _ x y => pair x y
  | GT.gt _ _ x y => pair x y
  | Membership.mem _ _ _ s x =>
    add x
    if [``Metric.ball, ``Metric.closedBall, ``Set.Icc, ``Set.Ico,
        ``Set.Ioc, ``Set.Ioo].any (fun n => s.isAppOfArity n 4) then
      pair s.appFn!.appArg! s.appArg!
  | _ =>
    if let .forallE _ x y _ := q then
      unless y.hasLooseBVar 0 do rec₂ x (y.lowerLooseBVars 1 1)

def graph (cfg : Config) (s : Reading) : MetaM (Array (Input Nat) × Graph) :=
  StateRefT'.run (do
    let rel ← s.rel.mapM fun h => do
      return ⟨h.kind, ← intern cfg (bodyOf h.x), ← intern cfg (bodyOf h.y), h.pf⟩
    for (b, _) in s.pts do probe cfg b
    return rel) {}

/-! ### Marking -/

/-- What to do with the certified mark (cf. `Shape`, syntactic input). -/
inductive Rule where
  | pass (x : Nat)
  | lit (proof : Expr)
  | fixed
  | mul (x y : Nat)
  | npow (x : Nat) (sign : Expr)
  | raw (kids : List Nat)
  deriving Inhabited

/-- Result for one term: `mark` proves `Mark seq ink`. -/
structure Code where
  rule : Rule
  ink : Expr
  mark : Expr
  deriving Inhabited

def Code.lit (c : Code) : Option Expr :=
  match c.rule with
  | .lit h => some h
  | _ => none

def Code.fit (c : Code) : Expr := .proj ``Mark 0 c.mark

abbrev Codes := Array (Option Code)

def children : Shape → List Nat
  | .raw xs => xs
  | .dist x y | .mul _ x y => [x, y]
  | .pass _ x | .pow x _ | .npow x _ | .inv x => [x]
  | _ => []

/-- Align conclusion's sequence with input syntax, for ensuing arithmetic. -/
def certify (seq : Expr) (rule : Rule) (pf : Expr) : MetaM Code := do
  let ty ← inferType pf
  let ink := ty.appArg!
  let x := ty.appFn!.appArg!
  let pf ← if x == seq then pure pf else do
    -- In the lit case, x is the (already aligned) size projected from the ink
    unless rule matches .lit _ do
      unless ← withTransparency .default <| isDefEq x seq do failure
    let ty := mkApp2 ty.appFn!.appFn! seq ink
    pure (mkApp2 (mkConst ``id [.zero]) ty pf)
  return ⟨rule, ink, pf⟩

/-- For `Lit`, first align the ink's size (= same sequence). -/
def certifyLit (seq pf : Expr) : MetaM Code := do
  let ty ← inferType pf
  let ink := ty.appArg!
  unless ink.isAppOfArity ``Ink.mk 3 do failure
  let sz := ink.appFn!.appArg!
  let pf ← if sz == seq then pure pf else do
    unless ← withTransparency .default <| isDefEq sz seq do failure
    let ink := mkApp2 ink.appFn!.appFn! seq ink.appArg!
    let ty := mkApp ty.appFn! ink
    pure (mkApp2 (mkConst ``id [.zero]) ty pf)
  certify seq (.lit pf) (← mkAppM ``Lit.mark #[pf])

/-- Bottom-up over the interned terms: try the rule suggested by syntax,
falling back to `Mark.atom` (or no mark if that fails too).

For positive expressions like powers of the anchor, try to obtain
a certificate also that the magnitude is `Lit`. This avoids some
case splits in the arithmetic problem. -/
def mark (g : Graph) (p : Plan) : MetaM Codes := do
  let mut out := #[]
  for n in g.d.nodes, shape in g.shapes do
    let seq := n.seq
    let b := seq.bindingBody!
    let fixed := !b.hasLooseBVars
    let raw := if fixed then .fixed else Rule.raw (children shape)
    let done := certify seq
    let lit := certifyLit seq
    let cs : Codes := out
    let h := fun (i : Nat) => if let some c := cs[i]! then pure c.mark else failure
    let f := fun (i : Nat) => if let some l := cs[i]!.bind Code.lit then pure l else failure
    let someExact ← observing? do
      match shape with
      | .pass lem i => done (.pass i) (← mkAppM lem #[← h i])
      | .mul lem i j =>
        if fixed then failure else done (.mul i j) (← mkAppM lem #[← h i, ← h j])
      | .npow i n =>
        if fixed then failure
        let some (m+1) := n.nat? | failure
        let args := #[← h i, n, mkApp (mkConst ``Nat.succ_pos) (mkRawNatLit m)]
        done (.npow i (← mkAppM ``Mark.powerSign args)) (← mkAppM ``Mark.power args)
      | .scale k =>
        if p.base == some k then lit (mkApp (mkConst ``Lit.anchor) k)
        else if p.base == some K && k.isAppOfArity ``Ep.H 1 then
          lit (mkApp (mkConst ``Lit.epoch) k.appArg!)
        else lit (mkApp2 (mkConst ``Lit.other) p.anchor k)
      | .pow i y => lit (← mkAppM ``Lit.power #[← f i, y])
      | .inv i => lit (← mkAppM ``Lit.inv #[← f i])
      | .numeral (k+1) =>
        unless n.real && fixed do failure
        let pos := if k == 0 then mkConst ``Lit.posOne
          else mkApp (mkConst ``Lit.posNumeral) (mkRawNatLit k)
        lit (← mkAppM ``Lit.fixed #[p.anchor, b, pos])
      | .dist i j =>
        done raw (← mkAppM ``Mark.dist #[p.anchor, g.d.seq i, g.d.seq j])
      | _ => failure
    let c ← if someExact.isSome then pure someExact else observing? do
      done raw (← mkAppM ``Mark.atom #[p.anchor, seq])
    out := out.push c
  return out

/-! ### Choosing bridge endpoints

Send upper/lower requests into exact log products. They emerge at leaves.
Where the pointwise side sees a product, bridge its output too.

A probe is an occurrence visible in pointwise arithmetic. An upper (lower)
request means we would like to link an upper (lower) bound on a soft log to
pointwise arithmetic. E.g., an upper bound for log |x+y| is useful together
with a lower bound for log |x|: a directed bridge gives a pointwise gap if
the bounds are strictly ordered. So we bridge from upper to lower endpoints.
-/

structure Need where
  upper : Bool := false
  lower : Bool := false
  probe : Bool := false
  /-- Wants size visible (nonzero propagation); true if `probe`. -/
  view : Bool := false
  deriving Inhabited

def Need.merge (x y : Need) : Need :=
  ⟨x.upper || y.upper, x.lower || y.lower, x.probe || y.probe, x.view || y.view⟩

def Need.logs (x : Need) := x.upper || x.lower

def both : Need := { upper := true, lower := true }
def visible : Need := { probe := true, view := true }

/-- Multiplicative propagation step. -/
def Need.factor (d : Need) : Need :=
  let child := if d.probe then both else d
  { child with view := true }

def demand (g : Graph) (inputs : Array (Input Nat)) (cs : Codes) : Array Need := Id.run do
  let add := fun (v : Array Need) i need => v.modify i (Need.merge need)
  let mut v := Array.replicate cs.size {}
  for h in inputs do
    let .relation _ s := h.kind | continue
    v := add v h.x { upper := s != .no, lower := s != .yes }
    v := add v h.y { upper := s != .yes, lower := s != .no }
  for i in g.probes do v := add v i visible
  for i in (List.range cs.size).reverse do
    let d := v[i]!
    if !(d.logs || d.probe) then continue
    let rule := (cs[i]!.map Code.rule).getD (.raw (children g.shapes[i]!))
    match rule with
    | .pass j => v := add v j d
    | .mul j k =>
      v := add v j d.factor
      v := add v k d.factor
    | .npow j _ => v := add v j d.factor
    | .raw js => for j in js do v := add v j visible
    | _ => pure ()
  return v

/-- Endpoint indices based on demand. Example: if a term was marked
as a product, don't bridge there if not probed pointwise; use the log
product structure and bridge at factors instead. -/
def ends (cfg : Config) (g : Graph) (cs : Codes) (v : Array Need) :
    Array Nat × Array Nat := Id.run do
  let mut uppers := #[]
  let mut lowers := #[]
  for i in [:cs.size] do
    let some c := cs[i]! | continue
    if let .numeral 0 := g.shapes[i]! then continue
    let d := v[i]!
    let need : Need := match c.rule with
      | .pass _ => {}
      | .raw _ => if cfg.dense && d.probe then both else d
      | _ => if d.probe || (cfg.dense && d.logs) then both else {}
    if need.upper then uppers := uppers.push i
    if need.lower then lowers := lowers.push i
  return (uppers, lowers)

/-! ### Generating clauses -/

def weak (a cone l hl x y : Expr) (u v : Code) (pf : Expr) : Expr :=
  if let some h := v.lit then
    mkAppN (mkConst ``Clause.upper) #[a, u.ink, v.ink, x, cone, l, hl, u.mark, h, pf]
  else if let some h := u.lit then
    mkAppN (mkConst ``Clause.lower) #[a, u.ink, v.ink, y, cone, l, hl, h, v.mark, pf]
  else mkAppN (mkConst ``Clause.weak) #[a, u.ink, v.ink, x, y, cone, l, hl, u.mark, v.mark, pf]

def relations (inputs : Array (Input Nat)) (g : Graph) (p : Plan) (cs : Codes) :
    Array Expr := Id.run do
  let a := p.anchor
  let mut out := #[]
  for h in inputs do
    let .relation c s := h.kind | continue
    let some u := cs[h.x]! | continue
    let some v := cs[h.y]! | continue
    let x := g.d.seq h.x
    let y := g.d.seq h.y
    let w := weak a c.cone
    for (d, l) in p.layers do
      if s == .yes then
        if let some hl := below? c d then out := out.push (w l hl x y u v h.pf)
      else if let some hl := below? d c then
        let n := if s == .notBoth then ``Clause.strictOr
          else if u.lit.isSome then ``Clause.strictRead else ``Clause.strict
        out := out.push (mkAppN (mkConst n)
          #[a, u.ink, v.ink, x, y, c.cone, l, hl, u.mark, v.mark, h.pf])
      else if s == .no then
        if let some hl := below? c d then
          let pf := mkApp4 (mkConst ``Clause.swap) c.cone x y h.pf
          out := out.push (w l hl y x v u pf)
  return out

/-- Expose the arithmetic, reducing also under arithmetic atoms for
consistent syntax (β). -/
partial def exposeClause (e : Expr) : NormM Expr := withIncRecDepth do
  if let some x := (← get)[e]? then return x
  let x ← visit e.headBeta.consumeMData
  modify (·.insert e x)
  return x
where
  visit e := do
    if e.headBeta != e then return ← exposeClause e.headBeta
    let f := e.getAppFn
    if let .proj n .. := f then
      if !f.hasLooseBVars && (n == ``Ink || n == ``Lens) then
        if let some v ← withTransparency .all (reduceProj? f) then
          return ← exposeClause (mkAppN v e.getAppArgs)
    if let some n := f.constName? then
      if [``Ink.size, ``Ink.read, ``Ink.mag, ``Lens.unit].contains n then
        if let some v ← Delta? e then return ← exposeClause v
    match e with
    | .app .. =>
      -- Do not delta partial uses except the specified heads
      return mkAppN (← exposeClause f) (← e.getAppArgs.mapM exposeClause)
    | .lam n d b i => return .lam n (← exposeClause d) (← exposeClause b) i
    | .forallE n d b i => return .forallE n (← exposeClause d) (← exposeClause b) i
    | .proj n i v => return .proj n i (← exposeClause v)
    | _ => return e

def extras (p : Plan) (cs : Codes) (v : Array Need) : NormM (Array Expr) := do
  let (_, lens) :: _ := p.layers | return #[]
  let mut out := #[]
  let a := p.anchor
  for (c?, d) in cs.zip v do
    let some c := c? | continue
    if !d.logs && !d.probe then continue
    match c.rule with
    | .fixed =>
      let size := mkApp2 (mkConst ``Ink.size) a c.ink
      let x ← exposeClause (bodyOf size)
      if !x.hasLooseBVars then
        let e ← mkEqRefl size
        for (_, l) in p.layers do
          out := out.push (mkApp6 (mkConst ``Clause.fixed) a c.ink l c.fit x e)
    | .lit h =>
      if d.view then
        out := out.push (mkApp3 (mkConst ``Clause.positive) a c.ink h)
    | .mul i j =>
      let some u := cs[i]! | continue
      let some w := cs[j]! | continue
      let size := mkApp2 (mkConst ``Ink.size) a c.ink
      let rule := fun n => mkApp8 (mkConst n)
        a u.ink w.ink lens u.fit w.fit size c.fit
      out := out.push (rule ``Clause.product)
      out := out.push (rule ``Clause.factors)
    | .npow _ sign => out := out.push sign
    | _ => pure ()
  return out

def bridges (p : Plan) (cs : Codes) (gap : Expr) (uppers lowers : Array Nat) :
    Array Expr := Id.run do
  let mut out := #[]
  for i in uppers do
    let some u := cs[i]! | continue
    for j in lowers do
      if i == j then continue
      let some v := cs[j]! | continue
      for (_, l) in p.layers do
        out := out.push (mkApp7 (mkConst ``Clause.bridge)
          p.anchor u.ink v.ink gap l u.fit v.fit)
  return out

def clauses (s : Reading) (cfg : Config) : MetaM (Array Expr × Array Expr) := do
  let pts := s.pts.map fun (b, h) => mkApp2 (mkConst ``ofEv) (hyper b) h
  let (inputs, g) ← graph cfg s
  let p ← makePlan inputs g.d
  let cs ← mark g p
  let v := demand g inputs cs
  let (uppers, lowers) := ends cfg g cs v
  if uppers.size * lowers.size * p.layers.length > 1024 then
    throwError "vdom: too many bridges"
  let rel := relations inputs g p cs
  let gap ← mkNumeral real cfg.gap
  let aux ← (extras p cs v).run' {}
  return (rel ++ bridges p cs gap uppers lowers ++ aux ++ pts, s.plain ++ p.extra)

/-! ### Refute the arithmetic problem -/

def bind (t b : Expr) : Expr :=
  mkLambda `t .default (mkConst ``Trial) (b.abstract #[t])

structure TrialFact where
  ty : Expr -- clause on free variable t : Trial
  pf : Expr -- proof that Usually the clause holds

/-- A (balanced) conjunction and how to read out its facts. -/
structure Bundle extends TrialFact where
  unpack : Expr → Array Expr

instance : Nonempty Bundle := ⟨⟨⟨default, default⟩, default⟩⟩

partial def bundle (t : Expr) (fs : Array TrialFact) : Bundle :=
  if fs.size < 2 then
    if let some f := fs[0]? then ⟨f, fun x => #[x]⟩
    else
      let p := mkConst ``True
      let pf := mkApp2 (mkConst ``Usually.pure) (bind t p) (bind t (mkConst ``True.intro))
      ⟨⟨p, pf⟩, fun _ => #[]⟩
  else
    let k := fs.size / 2
    let l := bundle t (fs.extract 0 k)
    let r := bundle t (fs.extract k fs.size)
    let ty := mkApp2 (mkConst ``And) l.ty r.ty
    let pf := mkApp4 (mkConst ``Usually.pair) (bind t l.ty) (bind t r.ty) l.pf r.pf
    ⟨⟨ty, pf⟩, fun x => l.unpack (.proj ``And 0 x) ++ r.unpack (.proj ``And 1 x)⟩

/-- Turn an arithmetic proof of `False` on a trial into an actual proof
of `False`. Bundle up just the facts needed. -/
def reject (t : Expr) (facts : Array TrialFact) (xs : Array Expr) (pf : Expr) : MetaM Expr := do
  let pf ← instantiateMVars pf
  let fvs := collectFVars {} pf
  let used := (xs.zip facts).filter fun (x, _) => fvs.fvarSet.contains x.fvarId!
  let b := bundle t (used.map Prod.snd)
  let k := mkLambda `h .default b.ty (pf.replaceFVars (used.map Prod.fst) (b.unpack (.bvar 0)))
  return mkApp3 (mkConst ``Usually.reject) (bind t b.ty) b.pf (bind t k)

def refute (facts : Array Expr) (cfg : Config) : MetaM Expr := do
  let (raw, plain) ← withImplicit do
    clauses (← read cfg.toConfig facts) cfg
  if raw.size > 1024 then throwError "vdom: too many clauses"
  withLocalDeclD `t (mkConst ``Trial) fun t => do
    let front : NormM (Array TrialFact) := raw.mapM fun pf => do
      let p := (← inferType pf).appArg!
      let ty ← exposeClause (mkApp p t)
      trace[OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom] "{ty}"
      return ⟨ty, pf⟩
    let fs ← withImplicit (front.run' {})
    withLocalDeclsD (fs.map fun f => (`h, fun _ => pure f.ty)) fun xs => do
      let c := { cfg.toV with only := true }
      let pf ← VPrice.prove (mkConst ``False) (xs ++ plain) c
      reject t fs xs pf

public section

/-- Prove a proposition by generating vector dominance clauses on a common
trial and refuting by VPrice. Assumes canonical notation and instances.
Intended for regular, metavariable-free, mathematical inputs. -/
def prove (goal : Expr) (facts : Array Expr := #[]) (cfg : Config := {}) : MetaM Expr :=
  withNewMCtxDepth do
    let p ← instantiateMVars goal
    unless ← isProp p do throwError "vdom: expected proposition"
    let facts ← facts.mapM instantiateMVars
    if p.hasExprMVar || facts.any (·.hasExprMVar) then throwError "vdom: metavariables"
    let pf ← withLocalDeclD `h (mkNot p) fun h => do
      let pf ← refute (#[h] ++ facts) cfg
      return elimNotNot p (← mkLambdaFVars #[h] pf)
    let pf := ShareCommon.shareCommon (← instantiateMVars pf)
    if ← hasAssignableMVar pf then throwError "vdom: new metavariable"
    if cfg.check then check pf
    return pf

open Elab Tactic

declare_config_elab elabConfig Config

syntax vdomTk := (&"vdom" <|> &"vdom!")

/-- Vector dominance. Use `vdom [facts]` (like `dominance only [facts]`).
No implicit context. Combines lens arithmetic with pointwise `vprice`, so e.g.
can automatically use triangle inequalities with rearrangements.

Assumes canonical notation and instances when constructing proof terms. -/
scoped syntax vdomTk optConfig (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| $token:vdomTk $cfg:optConfig $[[$hs,*]]?) => withMainContext do
    let g ← getMainGoal
    let mut c ← elabConfig cfg
    if token matches `(vdomTk| vdom!) then c := { c with zeta := true, defeq := true }
    let mut facts := #[]
    if let some hs := hs then
      for h in hs.getElems do facts := facts.push (← elabTerm h none)
    unless g == (← getMainGoal) do throwError "vdom: goal changed"
    g.checkNotAssigned `vdom
    let pf ← prove (← g.getType) facts c
    g.checkNotAssigned `vdom
    unless ← g.checkedAssign pf do throwError "vdom: assignment failed"
    replaceMainGoal []

end
end

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
