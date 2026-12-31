module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Crew.Lease

/-!
# Permit to compress

Cubic tile for compression to a single pole. It computes both a
projected forcing and an action (with marks); the equality is exact,
including when boosts track both leaf normalization and its
variation. This comes from opening any one leaf of a leaf-only
action.

We also justify symmetries, linearity, liftability and crude prices,
including those in the license of the quartic core interface.
Finally we put these calculations together for the quartic core
and prove `CoreTheory`.

ADS jfabric and jbelt; cf. F E.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Crew

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc
open scoped ComplexConjugate

variable [Zoom]

/-! ## Marked linearity -/

section

variable {A : Type} [AddCommGroup A] [Module KC A]

/-- Inputs agree in unmarked degrees (`k=0` marks) and mix
linearly at one mark. -/
structure Mix (c d : KC) (k : ℕ) (x y z : A) : Prop where
  base : k = 0 → y = x ∧ z = x
  line : k = 1 → z = c • x + d • y

namespace Mix

variable {c d : KC} {k m : ℕ} {x y z : A}

theorem same : Mix c d 0 x x x :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun e => by cases e⟩

theorem one (e : z = c • x + d • y) : Mix c d 1 x y z :=
  ⟨fun h => (by cases h), fun _ => e⟩

theorem zero : Mix c d k (0 : A) 0 0 :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => by simp⟩

theorem neg (a : Mix c d k x y z) : Mix c d k (-x) (-y) (-z) where
  base h := by rw [(a.base h).1, (a.base h).2]; exact ⟨rfl, rfl⟩
  line h := by rw [a.line h, smul_neg, smul_neg, neg_add]

theorem add (a : Mix c d k x y z) {x' y' z' : A} (b : Mix c d k x' y' z') :
    Mix c d k (x+x') (y+y') (z+z') where
  base h := by
    rw [(a.base h).1, (a.base h).2, (b.base h).1, (b.base h).2]
    exact ⟨rfl, rfl⟩
  line h := by rw [a.line h, b.line h, smul_add, smul_add, add_add_add_comm]

theorem mul {x y z u v w : KC}
    (a : Mix c d k x y z) (b : Mix c d m u v w) :
    Mix c d (k+m) (x*u) (y*v) (z*w) where
  base h := by
    obtain ⟨rfl, rfl⟩ := a.base (by omega)
    obtain ⟨rfl, rfl⟩ := b.base (by omega)
    exact ⟨rfl, rfl⟩
  line h := by
    by_cases e : k = 0
    · rw [(a.base e).1, (a.base e).2, b.line (by omega)]
      simp only [smul_eq_mul]; ring
    · have l := b.base (by omega)
      rw [l.1, l.2, a.line (by omega)]
      simp only [smul_eq_mul]; ring

end Mix

variable {ι : Type} [Finite ι] {c d : KC} {U V W : Duel ι}

def Mixing (c d : KC) (U V W : Duel ι) : Prop :=
  ∀ n, Mix c d (n none) (U n) (V n) (W n)

open Invoice (Recipe File)

theorem Mixing.recipes [ArcTheory] (m : Mixing c d U V W)
    (p : ∀ n, Reg (U n)) (q : ∀ n, Reg (V n))
    (G : Rest) (X : K4) {n e k} {x : File (Option ι) KC → KC}
    (r : Recipe n e k x) :
    Mix c d (n none) (x (G.post G.rate U X))
      (x (G.post G.rate V X)) (x (G.post G.rate W X)) := by
  induction r with
  | atom n a =>
    constructor
    · intro h
      have e := (m n).base h
      exact ⟨G.post_congr rfl e.1 X a, G.post_congr rfl e.2 X a⟩
    · intro h
      have ne : n ≠ 0 := by rintro rfl; cases h
      dsimp only
      rw [G.post_pos _ _ ne, G.post_pos _ _ ne, G.post_pos _ _ ne, (m n).line h,
        jet4_add (((p n).const_smul c).holAt X) (((q n).const_smul d).holAt X),
        jet4_smul ((p n).holAt X), jet4_smul ((q n).holAt X)]
      cases a
      · rfl
      all_goals simp [Invoice.base]
  | zero => exact .zero
  | one => exact .same
  | half => exact .same
  | neg _ a => exact a.neg
  | add _ _ a b => exact a.add b
  | mono _ _ a => exact a
  | mul _ _ a b => exact a.mul b

theorem Mixing.bout [ArcTheory] (m : Mixing c d U V W)
    (p : ∀ n, Reg (U n)) (q : ∀ n, Reg (V n)) (G : Rest) :
    pave (G.bill W bout) = c * pave (G.bill U bout) + d * pave (G.bill V bout) := by
  rw [← pave_const_mul, ← pave_const_mul, ← pave_add]
  exact congrArg pave (funext fun X =>
    (m.recipes p q G X (Invoice.lagr _)).line (Code.bout_apply _))

omit [Finite ι] in
theorem mixing_flush {H J : MF} (head : MF) {P Q R : ι → Slip}
    (f : ∀ i, (Q i).1 = (P i).1) (g : ∀ i, (R i).1 = (P i).1)
    (s : ∀ i, (R i).2 = c • (P i).2 + d • (Q i).2)
    {L} (eqn : L = c • H + d • J) :
    Mixing c d (flush head H P) (flush head J Q) (flush head L R) := by
  classical
  intro n
  by_cases a : n = 0
  · simp only [a, flush_zero]; exact .same
  by_cases b : n = mark
  · rw [b, flush_mark, flush_mark, flush_mark, mark, MI.basis_self]
    exact .one eqn
  by_cases e : ∃ i, n = leg i
  · obtain ⟨i, rfl⟩ := e
    rw [flush_leg, flush_leg, flush_leg, f, g, Code.none_eq_zero (Code.leg_le_war i)]
    exact .same
  by_cases k : ∃ i, n = leg i + mark
  · obtain ⟨i, rfl⟩ := k
    have one : (leg i + mark : Code ι) none = 1 := by simp [leg, mark, MI.basis_apply]
    rw [flush_marked, flush_marked, flush_marked, one]
    exact .one (s i)
  simp [flush, a, b, e, k]
  exact .zero

end

/-! ## Drum: hard trio with variation -/

local notation "Three" => Fin 3

def chart (l : Three → Label) : Option Three → Label :=
  Option.elim' 0 l

/-- Packed cubic action. -/
def toll (G : Rest) (H : MF) (P : Three → Slip) : Dot :=
  action G (flush G.gc H P) war

omit [Zoom] in
theorem war_ne {ι : Type} [Nonempty ι] : (war : Code ι) ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro e
  cases congrFun e (some i)

theorem flush_map (G : Rest) (H : MF) (f : MF → MF) (hz : f 0 = 0)
    (hg : f G.gc = G.gc) {P Q : Three → Slip}
    (a : ∀ i, (Q i).1 = f (P i).1)
    (b : ∀ i, (Q i).2 = f (P i).2) :
    flush G.gc (f H) Q = ⟨fun n => f (flush G.gc H P n)⟩ := by
  ext n : 1
  dsimp only [flush]
  split
  · rw [hg]
  split
  · rfl
  split
  · exact a _
  split
  · exact b _
  rw [hz]

variable [Request] [Design] [Forecast]
  {s : Stage} {G : Rest} {H : MF} {l : Three → Label} {P Q : Three → Slip}

structure Drum (s : Stage) (G : Rest) (H : MF) (l : Three → Label)
    (P : Three → Slip) : Prop where
  stage : s.Valid
  valid : G.Valid
  test : Scion s 0 H
  tone (i) : s.Audible (l i)
  sum : l 0 + l 1 + l 2 = 0
  players (i) : Crewman s (l i) (P i)

namespace Drum

variable (d : Drum s G H l P)
include d

theorem war_chart : MI.weight (chart l) war = 0 := by
  rw [← Third.sum_leg, MI.weight_add, MI.weight_add, MI.weight_basis, MI.weight_basis,
    MI.weight_basis]
  exact d.sum

theorem bout_chart : MI.weight (chart l) bout = 0 := by
  rw [bout, MI.weight_add, d.war_chart, MI.weight_basis, zero_add]
  rfl

theorem first (i) : Wear (chart l (some i)) (P i).1 :=
  (d.players i).first.wear

theorem second (i) : Wear (chart l (some i) + chart l none) (P i).2 := by
  change Wear (l i + 0) _
  rw [add_zero]
  exact (d.players i).second.wear

theorem bound (i) : Bound (some i) (flush G.gc H P) G.rate := by
  classical
  intro n p
  have nz : n ≠ 0 := by rintro rfl; exact lt_irrefl _ p
  have nm : n ≠ mark := by rintro rfl; simp [mark, MI.basis_apply] at p
  refine ⟨?_, by simp [Rest.rate, Series.C_apply, nz]⟩
  by_cases h : flush G.gc H P n = 0
  · rw [h]; exact .zero
  rcases ((flush_support _ _ _ h).resolve_left nz).resolve_left nm with ⟨j, rfl⟩|⟨j, rfl⟩
  · rw [flush_leg]; exact (d.players j).first.hard.short
  · rw [flush_marked]; exact (d.players j).second.hard.short

section

variable [ProfileTheory]

theorem tidy (i) : Tidy s (P i) :=
  (d.players i).tidy d.stage (d.tone i)

theorem stowed : Stowed s G H (flush G.gc H P) :=
  stowed_flush _ _ d.tidy

theorem reg (n) : Reg (flush G.gc H P n) :=
  d.stowed.reg d.valid d.test.reg n

theorem pages : Pages G (chart l) (flush G.gc H P) G.rate where
  head := flush_zero ..
  wears n := by
    by_cases z : n = 0
    · have v := d.valid.field
      rw [z, flush_zero, MI.weight_zero]
      exact ⟨v.reg_gc, v.still_gc.flo, v.sym_gc⟩
    by_cases h : flush G.gc H P n = 0
    · rw [h]; exact .zero
    exact flush_wear _ H P (l := chart l) (worn d.test) d.first d.second n z h
  params n h := by
    classical
    by_cases z : n = 0
    · rw [z, MI.weight_zero]; exact ⟨rfl, .zero⟩
    simp [Rest.rate, Series.C_apply, z] at h

theorem toll_bar
    (a : ∀ i, (Q i).1 = bar (P i).1) (b : ∀ i, (Q i).2 = bar (P i).2) :
    toll G (bar H) Q = (conj (toll G H P).1, conj (toll G H P).2) := by
  have gc : bar G.gc = G.gc := by
    ext X i j : 2
    simp [bar, Rest.gc]
  have rate : (⟨fun i => conj (G.rate i)⟩ : Series (Option Three) KC) = G.rate := by
    classical
    ext i : 1
    by_cases z : i = 0 <;> simp [Rest.rate, Series.C_apply, z]
  have e n : pave (G.bill (flush G.gc (bar H) Q) n) = conj (pave (G.bill (flush G.gc H P) n)) := by
    have v := d.valid.fieldRecord.bar_paper d.reg G.rate n
    rw [rate] at v
    rw [flush_map G H bar bar_zero gc a b, Rest.bill, v, pave_conj]
  simp only [toll, action, e]

theorem toll_rev [GenericTheory] [IntegrationTheory] [LedgerTheory]
    (r : G.Reversible)
    (a : ∀ i, (Q i).1 = revF (P i).1) (b : ∀ i, (Q i).2 = revF (P i).2) :
    toll G (revF H) Q = toll G H P := by
  have p := d.pages
  have c := LedgerTheory.content d.valid p
  have e n (w : MI.weight (chart l) n = 0) (hn : 0 < n (some 0)) :
      pave (G.bill (flush G.gc (revF H) Q) n) = pave (G.bill (flush G.gc H P) n) := by
    have f := c.flo n
    rw [w] at f
    rw [flush_map G H revF revF_zero (d.valid.field.rev_gc r) a b, Rest.bill,
      d.valid.fieldRecord.rev_paper r p.head d.reg (fun k => (p.wears k).sym)]
    exact pave_rev (c.reg n).lifts (c.short (d.bound 0) hn).2 f.still
  rw [toll, toll, action, action, ← bout, e _ d.war_chart Nat.one_pos,
    e bout d.bout_chart (by rw [Code.bout_apply]; decide)]

end

section

variable [LedgerTheory]

/-- Open any leaf to read the marked action by pairing against
the complementary force. -/
theorem crack (i : Three) :
    toll G H P = pair (P i) (pack (G.hit (flush G.gc H P)) (war - leg i)) := by
  have e := flush_open (LedgerTheory.action d.valid) pairRules (l := chart l)
    (H := H) (worn d.test) d.first d.second
    ⟨i, (d.players i).first.hard.short, (d.players i).second.hard.short⟩ i
  have h : Neutral 0 := ⟨rfl, .zero⟩
  dsimp only at e
  rw [toll, action, ← bout, e.1 (by rwa [d.war_chart]), e.2 (by rwa [d.bout_chart]), pair, pack]

theorem change_player (d' : Drum s G H l Q) (i : Three) (v : Dot)
    (a : Q i = boost v (P i)) (b : ∀ j, j ≠ i → Q j = P j) :
    toll G H Q = boost v (toll G H P) := by
  have e : pack (G.hit (flush G.gc H Q)) (war-leg i) =
      pack (G.hit (flush G.gc H P)) (war-leg i) := by
    apply pack_hit_congr G tsub_le_self
    intro J hj
    by_cases z : J = 0
    · simp [z, pack]
    by_cases k : ∃ j, J = leg j
    · obtain ⟨j, rfl⟩ := k
      rw [pack_flush, pack_flush]
      apply b
      rintro rfl
      simpa [leg, war] using hj (some j)
    push Not at k
    have le : J ≤ war := hj.trans tsub_le_self
    rw [pack_flush_zero _ _ _ le z k, pack_flush_zero _ _ _ le z k]
  rw [d'.crack i, d.crack i, e, a, pair_boost]

end

theorem change_all {Q : Three → Slip}
    (m : ∀ i, Crewman s (l i) (Q i)) : Drum s G H l Q :=
  { d with players := m }

end Drum

/-! ## Standard drum -/

def list (h : Hand) : Three → Note := ![h.a, h.b, h.d.opp]

def voices (t : Keyboard) (H : MF) (h : Hand) (i : Three) : Slip :=
  shoot t H (list h i)

section
omit [Request] [Design] [Forecast]

theorem voices_vec (t H h) :
    voices t H h = ![shoot t H h.a, shoot t H h.b, shoot t H h.d.opp] := by
  funext i; fin_cases i <;> rfl

theorem list_opp (h : Hand) (i) : list h.opp i = (list h i).opp := by
  fin_cases i <;> rfl

/-- Marked cubic. -/
def fare (t : Keyboard) (H : MF) (h : Hand) : Dot :=
  (h.c t, h.cVar t H)

end

variable {t : Keyboard} {h : Hand}

namespace Workshop

variable (w : Workshop s t) (g : h.Sound s)
include w g

theorem tuned (i) : s.Tuned (list h i) := by
  fin_cases i
  · exact g.a
  · exact g.b
  · exact (w.playing g.d).opp

theorem opposite : h.opp.Sound s where
  a := (w.playing g.a).opp
  b := (w.playing g.b).opp
  d := (w.playing g.d).opp
  key := by
    change -h.a.lab + -h.b.lab = -h.d.lab
    rw [← neg_add, g.key]

theorem drum (j : Scion s 0 H) :
    Drum s t.G H (fun i => (list h i).lab) (voices t H h) where
  stage := w.stage
  valid := w.valid
  test := j
  tone i := (w.tuned g i).audible
  sum := by
    change h.a.lab + h.b.lab + -h.d.lab = 0
    rw [g.key, add_neg_cancel]
  players i := w.man (w.tuned g i) j

section

variable [LedgerTheory]

omit w g [LedgerTheory] [Request] [Design] [Forecast] in
theorem cvar_e (t : Keyboard) (h : Hand) (H : MF) :
    h.cVar t H = pave (t.G.bill (flush t.G.gc H (voices t H h)) bout) := by
  rw [Hand.cVar, trioVar, voices_vec]

theorem c_e (H : MF) :
    pave (t.G.bill (flush t.G.gc H (voices t H h)) war) = h.c t := by
  have a := w.X g.a
  have b := w.X g.b
  have c := w.X (w.playing g.d).opp
  have n : Neutral (h.a.lab + h.b.lab + h.d.opp.lab) := by
    change Neutral (_ + _ + -h.d.lab)
    rw [g.key, add_neg_cancel]; exact ⟨rfl, .zero⟩
  have e := (Third.flush_trio (u := shoot t H h.a) (v := shoot t H h.b)
    (w := shoot t H h.d.opp) w.valid H a.wear b.wear c.wear (.inl a.hard.short) n).1
  rw [voices_vec, e, Hand.c]
  rfl

theorem due (H : MF) : toll t.G H (voices t H h) = fare t H h := by
  rw [toll, fare, cvar_e, action, ← bout, w.c_e g]

variable [ProfileTheory]

theorem fare_bar (j : Scion s 0 H) :
    fare t (bar H) h.opp = (conj (fare t H h).1, conj (fare t H h).2) := by
  rw [← w.due g, ← w.due (w.opposite g)]
  apply (w.drum g j).toll_bar
  · intro i
    rw [voices, list_opp]
    exact (w.playing (w.tuned g i)).X_opp
  · intro i
    rw [voices, list_opp]
    exact w.XVar_bar (w.tuned g i) j

theorem fare_rev [GenericTheory] [IntegrationTheory]
    (r : t.G.Reversible) (j : Scion s 0 H) :
    fare t (revF H) h.opp = fare t H h := by
  rw [← w.due g, ← w.due (w.opposite g)]
  apply (w.drum g j).toll_rev r
  · intro i
    simp only [voices, list_opp, shoot]
    have n := w.playing (w.tuned g i)
    rw [n.X_opp, n.rev_X r]
  · intro i
    rw [voices, list_opp]
    exact w.XVar_rev r (w.tuned g i) j

end

section

variable [ProfileTheory] [ArcTheory] {J : MF}

private theorem vary (u : Scion s 0 H) (v : Scion s 0 J)
    {c d : KC} {L : MF} (eqn : L = c • H + d • J)
    (rule : ∀ n, s.Tuned n → t.XVar L n = c • t.XVar H n + d • t.XVar J n) :
    h.cVar t L = c * h.cVar t H + d * h.cVar t J := by
  have m := mixing_flush (P := voices t H h) (Q := voices t J h) (R := voices t L h)
    t.G.gc (fun _ => rfl) (fun _ => rfl) (fun i => rule _ (w.tuned g i)) eqn
  rw [cvar_e, cvar_e, cvar_e]
  exact m.bout (w.drum g u).reg (w.drum g v).reg t.G

theorem cVar_add (u : Scion s 0 H) (v : Scion s 0 J) :
    h.cVar t (H + J) = h.cVar t H + h.cVar t J := by
  have e := w.vary g u v (show H+J = (1 : KC) • H + (1 : KC) • J by simp)
    (fun n a => by rw [w.XVar_add a u v, one_smul, one_smul])
  rwa [one_mul, one_mul] at e

theorem cVar_smul (u : Scion s 0 H) (c : KC) :
    h.cVar t (c • H) = c * h.cVar t H := by
  have e := w.vary g u u (show c • H = c • H + (0 : KC) • H by simp)
    (fun n a => by rw [w.XVar_smul a u, zero_smul, add_zero])
  rwa [zero_mul, add_zero] at e

end

end Workshop

/-! ## Fare at a pole -/

/-- Coefficient when the cubic interaction between the two parents
opens a pole in the daughter profile. -/
def claim (t : Keyboard) (H : MF) (h : Hand) : Dot :=
  (-1 / (t.d h.d : KC)) • fare t H h

section
omit [Request] [Design] [Forecast]

theorem claim_exact (hd : (t.d h.d : KC) ≠ 0) (H : MF) :
    fare t H h + (t.d h.d : KC) • claim t H h = 0 := by
  rw [claim, smul_smul, mul_div_cancel₀ _ hd, neg_one_smul, add_neg_cancel]

theorem claim_swap (t H h) :
    boost (claim t H h) (fare t H h.opp) = (h.m t, h.mVar t H) := by
  apply Prod.ext <;> simp [claim, boost, fare, Hand.m, Hand.mVar] <;> ring

omit [Zoom] in
theorem price_components {A : Type} [Prices A] {x y : A} {p} (h : Price p (x, y)) :
    Price p x ∧ Price p y := h

end

namespace Workshop

variable [ProfileTheory] [CombatTheory] [LedgerTheory]
    [ArcTheory] [GenericTheory] [IntegrationTheory] [FilterTheory] [TransferTheory]
    (w : Workshop s t) (g : h.Sound s)
include w g

theorem fare_price (j : Medic s H) :
    Price (-fee s 230.45006) (fare t H h) := by
  have d := w.drum g j.toScion
  have e := (w.sheet j).flush_action (length_fin s (by decide)) le_rfl war_ne d.tidy
    (fun i => w.shoot_price (w.tuned g i) j)
  rw [Code.size_war, Nat.card_fin] at e
  rw [← w.due g, toll]
  exact e.mono (by norm_num; eprice [s.weight_pos])

theorem claim_price {E} (d : Detuning s t E h.d) (j : Medic s H) :
    Price (-E - fee s 230.45007) (claim t H h) :=
  ((Price.one.neg.div d.low).smul (w.fare_price g j)).mono (by eprice [s.weight_pos])

theorem license [PlaneTheory] {R : Prop} (hr : R → t.G.Reversible) : License s t R h where
  d_opp := (w.playing g.d).d_opp
  c_opp := by
    have e := w.fare_bar g (zero_medic s).toScion
    simp only [fare, Prod.mk.injEq] at e
    exact e.1
  c_rev r := by
    have e := w.fare_rev g (hr r) (zero_medic s).toScion
    simp only [fare, Prod.mk.injEq] at e
    exact e.1
  cVar_bar j := by
    have e := w.fare_bar g j
    have f := w.fare_bar (w.opposite g) j
    rw [Hand.opp_opp] at f
    simp only [fare, Prod.mk.injEq] at e f
    exact ⟨e.2, f.2⟩
  cVar_rev j r := by
    have e := w.fare_rev g (hr r) j
    have f := w.fare_rev (w.opposite g) (hr r) j
    rw [Hand.opp_opp] at f
    simp only [fare, Prod.mk.injEq] at e f
    exact ⟨e.2, f.2⟩
  cVar_add u v := ⟨w.cVar_add g u v, w.cVar_add (w.opposite g) u v⟩
  cVar_smul u z := ⟨w.cVar_smul g u z, w.cVar_smul (w.opposite g) u z⟩
  mVar_price r k j := by
    have e := price_boost (w.claim_price g (w.detuning g.d r k) j)
      (w.fare_price (w.opposite g) j)
    rw [claim_swap] at e
    exact (price_components e).2.mono (by eprice [s.weight_pos])

end Workshop

/-! ## Lifting -/

section

variable {A R : Type} [Reps A R] {S : Set A} {f : A → Hand} {L : A → MF}

section
omit [Request] [Design] [Forecast]

theorem lifts_note_opp {n : A → Note} (j : LiftsOn n S) :
    LiftsOn (fun a => (n a).opp) S :=
  j.fst.neg.pair (j.snd.fst.neg.pair (j.snd.snd.fst.pair j.snd.snd.snd.neg))

theorem lifts_opp (j : LiftsOn f S) : LiftsOn (fun a => (f a).opp) S :=
  (lifts_note_opp j.fst).pair ((lifts_note_opp j.snd.fst).pair (lifts_note_opp j.snd.snd))

theorem lifts_list (j : LiftsOn f S) (i) : LiftsOn (fun a => list (f a) i) S := by
  fin_cases i
  · exact j.fst
  · exact j.snd.fst
  · exact lifts_note_opp j.snd.snd

theorem lifts_components {x y : A → KC} (h : LiftsOn (fun a => (x a, y a)) S) :
    LiftsOn x S ∧ LiftsOn y S := ⟨h.fst, h.snd⟩

end

namespace Workshop

variable [ProfileTheory] [LedgerTheory]
  [GenericTheory] [IntegrationTheory] [FilterTheory] [TransferTheory]
  (w : Workshop s t)
include w

theorem lifts_c
    (g : ∀ a ∈ S, (f a).Sound s) (j : ∀ a ∈ S, Scion s 0 (L a))
    (jf : LiftsOn f S) (jl : JJet S L) :
    LiftsOn (fun a => (f a).c t) S ∧ LiftsOn (fun a => (f a).cVar t (L a)) S := by
  have m i := w.joint jl j (lifts_list jf i) fun a e => w.tuned (g a e) i
  have v : Joint S L (fun a => voices t (L a) (f a)) := by
    unfold voices shoot
    exact ⟨jl, fun i => (m i).1, fun i => (m i).2⟩
  have l : LiftsOn (fun a => fare t (L a) (f a)) S := by
    refine (v.lifts_action w.valid (fun a e => (w.drum (g a e) (j a e)).tidy)
      le_rfl war_ne).congr (fun a e => ?_)
    dsimp only
    rw [← w.due (g a e), toll]
  unfold fare at l
  exact lifts_components l

theorem lifts_kappa
    (g : ∀ a ∈ S, (f a).Sound s) (j : ∀ a ∈ S, Scion s 0 (L a))
    (ne : ∀ a ∈ S, (f a).m t ≠ 0)
    (jf : LiftsOn f S) (jl : JJet S L) :
    LiftsOn (fun a => (f a).kappa t (L a)) S := by
  have x := w.lifts_c g j jf jl
  have y := w.lifts_c (fun a e => w.opposite (g a e)) j (lifts_opp jf) jl
  have c a e : (f a).c t ≠ 0 ∧ (f a).opp.c t ≠ 0 :=
    mul_ne_zero_iff.mp (fun h => ne a e (by simp [Hand.m, h]))
  exact ((x.2.div x.1 fun a e => (c a e).1).add (y.2.div y.1 fun a e => (c a e).2)).congr
    (fun a e => ((f a).kappa_eq t _ (ne a e)).symm)

theorem lifts_m
    (g : ∀ a ∈ S, (f a).Sound s) (ne : ∀ a ∈ S, t.d (f a).d ≠ 0)
    (jf : LiftsOn f S) :
    LiftsOn (fun a => (f a).m t) S := by
  have j : ∀ _ ∈ S, Scion s 0 0 := fun _ _ => (zero_medic s).toScion
  have x := (w.lifts_c g j jf jjet_zero).1
  have y := (w.lifts_c (fun a e => w.opposite (g a e)) j (lifts_opp jf) jjet_zero).1
  have z : LiftsOn (fun a => t.d (f a).d) S :=
    w.liftable.d.comp jf.snd.snd fun a e => (g a e).d
  unfold Hand.m
  exact (x.mul y).neg.div z.ofK (fun a e => by simpa using ne a e)

end Workshop

end

/-! ## Fitting a partition into the action -/

variable {ι κ : Type}

structure Fit (b : Blocks (Option κ) (Option ι)) : Prop where
  top : b war = war
  test : b mark = mark

namespace Fit

section
omit [Request] [Design] [Forecast]

variable {b : Blocks (Option κ) (Option ι)}
  (f : Fit b) {I : Code κ}
include f

omit [Zoom] in
theorem le_war : b I ≤ war ↔ I ≤ war := by
  rw [← f.top, b.le_iff]

omit [Zoom] in
theorem marked (I) : b (I+mark) = b I + mark := by rw [b.map_add, f.test]

omit [Zoom] in
theorem complement (hi : I ≤ war) : b (war-I) = war-b I := by
  rw [b.map_sub hi, f.top]

theorem on (U : Duel κ) (I) :
    pack (b.inflate U) (b I) = pack U I := by
  rw [pack, ← f.marked, b.inflate_on, b.inflate_on, pack]

theorem off (U : Duel κ) {J} (hj : J ∉ Set.range b) :
    pack (b.inflate U) J = 0 := by
  refine Prod.ext (b.inflate_off U hj) (b.inflate_off _ ?_)
  rintro ⟨I, e⟩
  apply hj
  have hi : mark ≤ I := b.le_iff.mp (by rw [e, f.test]; exact le_add_self)
  exact ⟨I-mark, by rw [b.map_sub hi, e, f.test, add_tsub_cancel_right]⟩

theorem erase_map (U : Duel κ) (I) :
    erase (b.inflate U) (b I) = b.inflate (erase U I) := by
  classical
  refine b.eq_inflate ?_ ?_
  · intro K
    dsimp only [erase]
    simp only [← f.marked I, b.injective.eq_iff, b.inflate_on]
  · intro J hj
    simp [erase, b.inflate_off _ hj]

variable [Finite ι] [Finite κ] [Cal.ZoomTheory]

theorem action_map (G : Rest) (U : Duel κ) :
    action G (b.inflate U) war = action G U war := by
  rw [action, action, ← f.top, ← f.marked, G.bill_inflate, G.bill_inflate]

theorem force_map (G : Rest) (U : Duel κ) (I) :
    force G (b.inflate U) (b I) = force G U I := by
  rw [force, force, f.erase_map, pack, pack, ← f.marked, G.hit_inflate, G.hit_inflate]

end

theorem stowed {b : Blocks (Option κ) (Option ι)}
    (f : Fit b) {U : Duel κ} (d : Stowed s G H U) :
    Stowed s G H (b.inflate U) where
  head := by rw [b.inflate_head, d.head]
  test := by rw [← f.test, b.inflate_on, d.test]
  stored n nz nm := by
    by_cases h : n ∈ Set.range b
    · obtain ⟨m, rfl⟩ := h
      rw [b.inflate_on]
      exact d.stored m (by rintro rfl; exact nz b.map_zero)
        (by rintro rfl; exact nm f.test)
    · rw [b.inflate_off _ h]; exact .zero

end Fit

section
omit [Request] [Design] [Forecast] [Zoom]

theorem partition [Finite κ] (w : Option κ → Code ι)
    (ne : ∀ i, w i ≠ 0) (test : w none = mark)
    (top : MI.weight w war = war) :
    ∃ b : Blocks (Option κ) (Option ι), Fit b ∧ ∀ i, b (MI.basis i) = w i := by
  have he : MI.weight w bout = bout := by
    rw [bout, MI.weight_add, top, MI.weight_basis, test, bout]
  have hp : Blocks.Private w := by
    classical
    intro i
    obtain ⟨j, e⟩ := MI.exists_basis_le (ne i)
    have pos := MI.basis_le_iff.mp e
    refine ⟨j, pos, ?_⟩
    intro k h
    have l : MI.basis i + MI.basis k ≤ bout := by
      intro n
      by_cases p : n = i
      · simp [p, Code.bout_apply, MI.basis_apply, h.symm]
      · simp [Code.bout_apply, MI.basis_apply, p]; split <;> simp
    have a := congrArg (MI.weight w) (add_tsub_cancel_of_le l)
    rw [he, MI.weight_add, MI.weight_add, MI.weight_basis, MI.weight_basis] at a
    have hj := congrFun a j
    rw [Code.bout_apply, Pi.add_apply, Pi.add_apply] at hj
    omega
  exact ⟨Blocks.make hp, ⟨top, (Blocks.make_basis hp none).trans test⟩, Blocks.make_basis hp⟩

/-- No positive common subcode at a split. -/
theorem separate {A B J : Code ι} (h : A+B ≤ war) (k : J ≤ A)
    (ne : J ≠ 0) : ¬ J ≤ B := by
  intro l
  obtain ⟨i, e⟩ := MI.exists_basis_le ne
  have s := ((add_le_add (e.trans k) (e.trans l)).trans
    (h.trans Code.war_le_bout)) i
  simp [Code.bout_apply] at s

theorem partition_three {A B C : Code ι}
    (a : A ≠ 0) (g : B ≠ 0) (c : C ≠ 0) (top : A+B+C = war) :
    ∃ b : Blocks (Option Three) (Option ι),
      Fit b ∧ b (leg 0) = A ∧ b (leg 1) = B ∧ b (leg 2) = C := by
  let w : Option Three → Code ι := Option.elim' mark ![A, B, C]
  have n : ∀ i, w i ≠ 0 := by
    rintro (_|i)
    · exact MI.basis_ne_zero _
    fin_cases i
    · exact a
    · exact g
    · exact c
  have t : MI.weight w war = war := by
    rw [← Third.sum_leg, MI.weight_add, MI.weight_add, MI.weight_basis, MI.weight_basis,
      MI.weight_basis]
    exact top
  obtain ⟨b, f, e⟩ := partition w n rfl t
  exact ⟨b, f, e _, e _, e _⟩

end

/-! ## Cubic tile -/

/-- Three-slot profile series. -/
structure Tile (s : Stage) (G : Rest) (H : MF) (A B C : Code ι) (P : Three → Slip)
    (V : Duel ι) : Prop extends Stowed s G H V where
  first : pack V A = P 0
  second : pack V B = P 1
  third : pack V C = P 2
  off {J} : J ≤ war → J ≠ 0 → J ≠ A → J ≠ B → J ≠ C → pack V J = 0

variable {A B C : Code ι}

section

omit [Request] [Design] [Forecast] in
theorem first_pair (G : Rest) (H : MF) (P : Three → Slip) :
    force G (flush G.gc H P) (leg 0+leg 1) =
      pack (G.hit (flush G.gc H P)) (war-leg 2) := by
  rw [← Third.sum_leg, add_tsub_cancel_right]
  apply force_empty
  refine pack_flush_zero G H P (by rw [← Third.sum_leg]; exact le_self_add)
    (by simp [leg]) ?_
  intro i e
  have := congrArg MI.size e
  simp [leg] at this

variable [Finite ι] [Cal.ZoomTheory] [LedgerTheory] [ProfileTheory]

theorem Drum.tile (d : Drum s G H l P)
    (a : A ≠ 0) (g : B ≠ 0) (c : C ≠ 0) (top : A+B+C = war) :
    ∃ V, Tile s G H A B C P V ∧
      action G V war = toll G H P ∧
      pair (P 2) (force G V (A+B)) = toll G H P := by
  obtain ⟨b, f, rfl, rfl, rfl⟩ := partition_three a g c top
  have e (i) := (f.on (flush G.gc H P) (leg i)).trans (pack_flush ..)
  refine ⟨_, ⟨f.stowed d.stowed, e 0, e 1, e 2, ?_⟩, ?_, ?_⟩
  · intro J hj ne p q r
    by_cases h : J ∈ Set.range b
    · obtain ⟨I, rfl⟩ := h
      rw [f.on]
      refine pack_flush_zero _ _ _ (f.le_war.mp hj) (mt b.map_eq_zero.mpr ne) ?_
      rintro i rfl
      fin_cases i
      · exact p rfl
      · exact q rfl
      · exact r rfl
    · exact f.off _ h
  · rw [f.action_map, toll]
  · rw [← b.map_add, f.force_map, first_pair, d.crack 2]

end

structure InTile (s : Stage) (t : Keyboard) (H : MF) (h : Hand)
    (A B : Code ι) (x y : Dot) (V : Duel ι) : Prop
    extends Stowed s t.G H V where
  left : pack V A = boost x (shoot t H h.a)
  right : pack V B = boost y (shoot t H h.b)
  off {J} : J ≤ A+B → J ≠ 0 → J ≠ A → J ≠ B → pack V J = 0

structure OutTile (s : Stage) (t : Keyboard) (H : MF) (h : Hand)
    (A B C : Code ι) (z : Dot) (V : Duel ι) : Prop
    extends Stowed s t.G H V where
  left : pack V A = shoot t H h.a
  right : pack V B = shoot t H h.b
  last : pack V C = boost z (shoot t H h.d.opp)
  off {J} : J ≤ war → J ≠ 0 → J ≠ A → J ≠ B → J ≠ C → pack V J = 0

/-- Change one player by a boost. -/
theorem Drum.retune [LedgerTheory] (d : Drum s G H l P) (i : Three) (v : Dot) :
    ∃ Q, Drum s G H l Q ∧
      Q i = boost v (P i) ∧ (∀ j, j ≠ i → Q j = P j) ∧
      toll G H Q = boost v (toll G H P) := by
  let Q := Function.update P i (boost v (P i))
  have a : Q i = boost v (P i) := Function.update_self ..
  have b (j) (h : j ≠ i) : Q j = P j := Function.update_of_ne h ..
  have d' : Drum s G H l Q := by
    apply d.change_all
    intro j
    by_cases h : j = i
    · rw [h, a]; exact (d.players i).boosted _
    · rw [b j h]; exact d.players j
  exact ⟨Q, d', a, b, d.change_player d' i v a b⟩

namespace Workshop

variable [Finite ι] [Cal.ZoomTheory] [LedgerTheory] [ProfileTheory]
  (w : Workshop s t) (g : h.Sound s) (j : Scion s 0 H)
  (a : A ≠ 0) (b : B ≠ 0)
include w g j a b

/-- For projecting the force at a resonant split. -/
theorem input_tile (lt : A+B < war) (x y : Dot) :
    ∃ V, InTile s t H h A B x y V ∧
      project t H h.d (force t.G V (A+B)) =
        boost x (boost y (fare t H h)) := by
  obtain ⟨P, d, l, m, p⟩ := (w.drum g j).retune 1 y
  obtain ⟨Q, e, u, v, q⟩ := d.retune 0 x
  rw [p, w.due g] at q
  rw [m 0 (by decide)] at u
  have z : Q 2 = shoot t H h.d.opp :=
    (v 2 (by decide)).trans (m 2 (by decide))
  have hz := (tsub_pos_of_lt lt).ne'
  have top := add_tsub_cancel_of_le lt.le
  obtain ⟨V, k, _, fee⟩ := e.tile a b hz top
  refine ⟨V, ⟨k.toStowed, k.first.trans u,
    k.second.trans ((v 1 (by decide)).trans l), ?_⟩, ?_⟩
  · intro J hj ne h₁ h₂
    exact k.off (hj.trans lt.le) ne h₁ h₂ (fun r => separate top.le hj ne r.le)
  · rw [project, ← z, fee, q]

/-- For reading off the cubic that remains after compression. -/
theorem output_tile (c : C ≠ 0) (top : A+B+C = war) (z : Dot) :
    ∃ V, OutTile s t H h A B C z V ∧
      action t.G V war = boost z (fare t H h) := by
  obtain ⟨P, d, l, m, p⟩ := (w.drum g j).retune 2 z
  obtain ⟨V, k, e, _⟩ := d.tile a b c top
  refine ⟨V, ⟨k.toStowed, k.first.trans (m 0 (by decide)),
    k.second.trans (m 1 (by decide)), k.third.trans l, k.off⟩, ?_⟩
  rw [e, p, w.due g]

end Workshop

end
end

/-!
# Quartic core proof

ADS jfabric (“Bond interaction”). Cut on the side of leaf zero.
We need to treat only
two pair slots. One is cheap by the gap. The other has a pole,
and we replace its solution by a shot times the cubic residue
divided by (minus) impedance. We know its forcing projected onto
the opposite shot, including marks, from the cubic tile.

The replacement error is small under the tested daughter response
bound. Now compare on the action with a compressed tile, with this
pair as one leaf. Invoice estimates directly at the action allow
discrepancies that are cheap after completing to the full leaf set.
The compressed tile gives the product of two cubics over (minus)
impedance, also in the marked readout with frozen denominator.

This gives `CoreTheory`, including lifting and licenses from the cubic calculation above.
-/

noncomputable section

open ZoomCalc

local notation "Four" => Fin 4

/-! ## Codes and charges -/

def polePair : Code Four := leg 0 + leg 1
def sidePair : Code Four := leg 0 + leg 3

theorem active : Active polePair := Hand.active_pair (by decide)
theorem active_side : Active sidePair := Hand.active_pair (by decide)

theorem size : polePair.size = 2 := by simp [polePair, leg]
theorem size_side : sidePair.size = 2 := by simp [sidePair, leg]

theorem apart : sidePair ≠ polePair := by simp [sidePair, polePair, leg]

variable {I J : Code Four}

theorem leg_size (i : Four) : (leg i).size = 1 := MI.size_basis _
theorem leg_ne (i : Four) : leg i ≠ 0 := MI.basis_ne_zero _

theorem small_cases (h : J ≤ war) (n : J ≠ 0) :
    (∃ i, J = leg i) ∨ 2 ≤ J.size := by
  have p := MI.size_pos.mpr n
  rcases le_or_gt 2 J.size with l|l
  · exact .inr l
  · exact .inl (Code.eq_leg h (by omega))

theorem below_pair (h : I ≤ war) (s : I.size = 2)
    (l : J < I) (n : J ≠ 0) : ∃ i, J = leg i :=
  (small_cases (l.le.trans h) n).resolve_right
    (not_le_of_gt (s ▸ MI.size_lt_size l))

theorem below_pole (l : J < polePair) (n : J ≠ 0) :
    J = leg 0 ∨ J = leg 1 := by
  obtain ⟨i, rfl⟩ := below_pair active.le size l n
  by_cases a : i = 0
  · exact .inl (by rw [a])
  by_cases b : i = 1
  · exact .inr (by rw [b])
  have := l.le (some i)
  simp [polePair, leg, MI.basis_apply, a, b] at this

theorem fill : leg 2 + leg 3 + polePair = war := by
  rw [← Hand.pair_compl, polePair]
  abel

variable [Zoom] [Request] [Design] [Forecast]

open Classical in
def surcharge (E : ℝ) (I : Code Four) : ℝ := if polePair ≤ I then E else 0

def rate (s : Stage) (E : ℝ) (I : Code Four) : ℝ :=
  -(I.size * fee s 230.466) - surcharge E I

variable {s : Stage} {t : Keyboard} {E : ℝ}

theorem rate_ok (s : Stage) (h : 0 ≤ E) : Rate (rate s E) where
  zero := by simp [rate, surcharge, active.1]
  split {J K} l := by
    have e : surcharge E J + surcharge E K ≤ surcharge E (J+K) := by
      by_cases j : polePair ≤ J
      · simp [surcharge, j, separate l j active.1, j.trans (le_self_add (b := K))]
      by_cases k : polePair ≤ K
      · have u : polePair ≤ J+K := k.trans le_add_self
        simp [surcharge, j, k, u]
      · simp [surcharge, j, k]
        split <;> simp [h]
    unfold rate
    rw [MI.size_add, Nat.cast_add]
    linarith only [e]

theorem ordinary (s : Stage) (h : 0 ≤ E) (z : J ≠ 0) :
    rate s E J ≤ -fee s 230.466 := by
  have l : (1 : ℝ) ≤ J.size := by exact_mod_cast (show 1 ≤ J.size from MI.size_pos.mpr z)
  have q : 0 ≤ surcharge E J := by unfold surcharge; split <;> simp [h]
  unfold rate
  linarith only [mul_le_mul_of_nonneg_right l (by eprice [s.weight_pos] :
    0 ≤ fee s 230.466), q]

def target (s : Stage) : ℝ := -fee s 230.4665

theorem blocks (s : Stage) (E : ℝ) (l : J ≤ war)
    (i : Four) (p : leg i ≤ J) (q : leg i ≤ polePair) :
    target s - rate s E (war-J) ≤ -fee s 230.466 := by
  have e : ¬ polePair ≤ war-J :=
    fun b => separate (add_tsub_cancel_of_le l).le p (leg_ne i) (q.trans b)
  have h : (war-J).size ≤ 4 :=
    (MI.size_mono tsub_le_self).trans (by simp [Code.size_war])
  have h' : ((war-J).size : ℝ) ≤ 4 := by exact_mod_cast h
  rw [rate, surcharge, ite_eq_right e]
  linarith only [mul_le_mul_of_nonneg_right h' (by eprice [s.weight_pos] :
    0 ≤ fee s 230.466),
    show target s ≤ -(6 * fee s 230.466) by unfold target; eprice [s.weight_pos],
    show 0 ≤ fee s 230.466 by eprice [s.weight_pos]]

/-! ## The two pairs -/

structure Quarter (s : Stage) (t : Keyboard) (E : ℝ) (h : Hand)
    (H : MF) (Y : Duel Four) : Prop where
  w : Workshop s t
  hand : h.Sound s
  ready : (h.ring t).Ready s
  mark : Medic s H
  nonneg : 0 ≤ E
  strike : Strike s t E H h.d
  gap : s.Gap (h.a.lab - h.b.lab) (fee s 230.465)
  run : Run s t (h.ring t) Hand.early H Y
  leaf (i) : pack Y (leg i) = shoot t H (h.four i)

variable {h : Hand} {H : MF} {Y V : Duel Four}

omit [Request] [Design] [Forecast] in
theorem kept (t : Keyboard) (h : Hand) :
    (h.ring t).kept Hand.early polePair :=
  ⟨active, Hand.alive_pair (by decide), Hand.early_pair _⟩

omit [Request] [Design] [Forecast] in
theorem kept_side (t : Keyboard) (h : Hand) :
    (h.ring t).kept Hand.early sidePair :=
  ⟨active_side, Hand.alive_pair (by decide), Hand.early_pair _⟩

omit [Request] [Design] [Forecast] in
theorem twice (n : Note) : n.opp.opp = n :=
  congrArg Prod.fst (Hand.opp_opp (n, n, n))

namespace Quarter

variable (q : Quarter s t E h H Y)
include q

theorem project_exact [LedgerTheory] [ProfileTheory] [Cal.ZoomTheory] :
    project t H h.d (force t.G Y polePair) = fare t H h := by
  obtain ⟨U, k, e⟩ := q.w.input_tile q.hand q.mark.toScion
    (leg_ne 0) (leg_ne 1) active.2 (scalar 1) (scalar 1)
  rw [boost_one, boost_one] at e
  have low : ∀ J, J < polePair → pack Y J = pack U J := by
    intro J l
    by_cases z : J = 0
    · simp [z, pack, q.run.stowed.head, q.run.stowed.test, k.head, k.test]
    rcases below_pole l z with rfl|rfl
    · rw [q.leaf, k.left, boost_one]; rfl
    · rw [q.leaf, k.right, boost_one]; rfl
  rw [force_congr _ active.le low, polePair, e]

theorem skip_other (l : J ≤ war) (n : J ≠ 0) (m : 2 ≤ J.size)
    (a : J ≠ polePair) (b : J ≠ sidePair) :
    pack Y J = 0 := by
  apply q.run.skip l n
  rintro ⟨u, v, w⟩
  exact (Hand.alive_early u v w m).elim a b

variable [ProfileTheory] [CombatTheory] [ArcTheory]

theorem leaf_price (i) : Price (-fee s 230.45003) (pack Y (leg i)) := by
  rw [q.leaf]
  exact q.w.shoot_price (q.ready.tuned i) q.mark

theorem firing (a : Active I) (n : I.size = 2) :
    Price (-fee s 230.45008) (force t.G Y I) := by
  have r := rate_flat (ι := Four) (-fee s 230.45003)
  have e := (q.w.sheet q.mark).force_bound (length_fin s (by decide))
    r q.run.stowed a.le a.1 (p := I.size * -fee s 230.45003) ?_ ?_
  · rw [n] at e
    exact e.mono (by norm_num; eprice [s.weight_pos])
  · intro J j l
    obtain ⟨i, rfl⟩ := below_pair a.le n l j
    rw [leg_size, Nat.cast_one, one_mul]
    exact q.leaf_price i
  · intro J _ l
    simpa only [add_tsub_cancel_of_le l.le] using
      r.split ((add_tsub_cancel_of_le l.le).le.trans a.le)

theorem side : Price (-fee s 230.4655) (pack Y sidePair) := by
  have k := kept_side t h
  have gap : s.Gap ((h.ring t).label sidePair) (fee s 230.465) := by
    have g := q.gap
    rw [sub_eq_add_neg] at g
    rw [sidePair, Battle.label_add, Battle.label_leg, Battle.label_leg]
    exact g
  exact (q.w.vacant_price (q.ready.audible _ k.1 k.2.1) q.mark
    (by eprice [s.weight_pos]) (by eprice [s.weight_pos]) gap
    (q.run.manned k) (q.run.solves k size_side.ge)
    (q.firing active_side size_side)).mono (by eprice [s.weight_pos])

variable [GenericTheory] [IntegrationTheory] [FilterTheory] [TransferTheory] [LedgerTheory]

theorem claim_bound :
    Price (-fee s 230.45008 - E) (claim t H h) :=
  (q.w.claim_price q.hand q.strike.toDetuning q.mark).mono (by eprice [s.weight_pos])

variable [Cal.ZoomTheory]

/-- Replacement at the pole, with no pole loss in the
discrepancy price. -/
theorem pole :
    Price (-fee s 230.451) (pack Y polePair - boost (claim t H h) (shoot t H h.d)) := by
  have k := kept t h
  have crew := q.run.manned k
  have e : (h.ring t).label polePair = h.d.lab := by
    rw [polePair, Battle.label_add, Battle.label_leg, Battle.label_leg]
    exact q.hand.key
  rw [e] at crew
  exact (q.w.pole q.hand.d q.mark q.strike crew (q.run.solves k size.ge)
    (q.firing active size) q.claim_bound
    (by rw [q.project_exact, claim_exact q.strike.low.ne_zero]; exact Price.zero)).mono
      (by eprice [s.weight_pos])

/-! ## Compression -/

theorem clauses
    (k : OutTile s t H h.opp (leg 2) (leg 3) polePair (claim t H h) V)
    (n : J ≠ 0) (l : J ≤ war) :
    Clause (rate s E) (target s) Y V war J := by
  unfold Clause
  have r := ordinary s q.nonneg n
  by_cases a : J = polePair
  · subst J
    rw [k.last, (show h.opp.d.opp = h.d from twice _)]
    have d := q.pole
    have p := price_boost q.claim_bound (q.w.shoot_price q.hand.d q.mark)
    have r' : rate s E polePair = -(2 * fee s 230.466) - E := by simp [rate, surcharge, size]
    have h₀ : Price (rate s E polePair) (boost (claim t H h) (shoot t H h.d)) :=
      p.mono (by rw [r']; eprice [s.weight_pos])
    have p₀ : leg (0 : Four) ≤ polePair := le_self_add
    have w := blocks s E l 0 p₀ p₀
    refine ⟨?_, h₀, d.mono (w.trans (by eprice [s.weight_pos]))⟩
    simpa only [sub_add_cancel] using (d.mono (r.trans (by eprice [s.weight_pos]))).add h₀
  by_cases u : J = leg 2
  · subst J
    rw [k.left, show h.opp.a = h.four 2 from rfl, ← q.leaf]
    exact .same ((q.leaf_price _).mono (r.trans (by eprice [s.weight_pos])))
  by_cases v : J = leg 3
  · subst J
    rw [k.right, show h.opp.b = h.four 3 from rfl, ← q.leaf]
    exact .same ((q.leaf_price _).mono (r.trans (by eprice [s.weight_pos])))
  rw [k.off l n u v a]
  by_cases b : J = sidePair
  · subst J
    have p : Price (-fee s 230.466) _ := q.side.mono (by eprice [s.weight_pos])
    exact .left_only (p.mono r) (p.mono (blocks s E l 0 le_self_add le_self_add))
  rcases small_cases l n with ⟨i, rfl⟩|m
  · have e : leg i ≤ polePair := by
      fin_cases i
      · exact le_self_add
      · exact le_add_self
      · exact (u rfl).elim
      · exact (v rfl).elim
    have p : Price (-fee s 230.466) _ := (q.leaf_price i).mono (by eprice [s.weight_pos])
    exact .left_only (p.mono r) (p.mono (blocks s E l i le_rfl e))
  · rw [q.skip_other l n m a b]; exact .zero

theorem compressed :
    Price (s.ny (-s.v 230.467)) (action t.G Y war - (h.m t, h.mVar t H)) := by
  obtain ⟨V, k, e⟩ := q.w.output_tile (q.w.opposite q.hand) q.mark.toScion
    (leg_ne 2) (leg_ne 3) active.1 fill (claim t H h)
  have c : Comparison s t.G H (rate s E) (target s) Y V war :=
    ⟨q.run.stowed, k.toStowed, le_rfl, war_ne, rate_ok s q.nonneg, q.clauses k⟩
  rw [← claim_swap, ← e]
  exact (c.action_diff (q.w.sheet q.mark) (length_fin s (by decide))).mono
    (by unfold target; eprice [s.weight_pos])

end Quarter

/-! ## Cut and read both -/

section

omit [Request] [Design] [Forecast] in
theorem components {a b c d : KC} {p}
    (u : Price p ((a, b) - (c, d))) : Price p (a-c) ∧ Price p (b-d) := u

variable [ProfileTheory] [CombatTheory] [ArcTheory] [LedgerTheory]
    [GenericTheory] [IntegrationTheory] [FilterTheory] [TransferTheory]
    [Cal.ZoomTheory] [MajorityTheory] [PlaneTheory]

theorem Workshop.quartic (w : Workshop s t)
    {y} {g : Duel Four}
    (hand : h.Sound s) (r : Bond.Range s E) (price : ExactPrice E (s.Λ h.d))
    (ready : (h.ring t).Ready s) (near : (h.ring t).Near y)
    (gap : s.Gap (h.a.lab - h.b.lab) (fee s 230.465))
    (hg : HardCombat s (h.ring t) g) :
    Quartic s t h E g := by
  have both (H) (j : Medic s H) (pl : Price (2*E) (t.P H (t.reed h.d))) :
      Price (s.ny (-s.v 230.467)) (((h.ring t).signal g, (h.ring t).test g H) -
        (h.m t, h.mVar t H)) := by
    obtain ⟨Y, run, l, e⟩ := w.cut rfl Hand.minority_early ready (h.ring_still t)
      near hg j.toScion (fun _ => 1) (fun _ => 0)
    simp only [scale_zero, boost_one] at l
    have q : Quarter s t E h H Y :=
      ⟨w, hand, ready, j, by eprice [s.weight_pos, r.1],
        w.strike hand.d r price j pl, gap, run, l⟩
    simp only [Finset.prod_const_one, Finset.sum_const_zero, zero_mul, add_zero, one_smul] at e
    rw [← e]
    exact q.compressed
  have z : Price (2*E) (t.P 0 (t.reed h.d)) := by
    rw [Keyboard.P, Keyboard.direct, Rest.trio, couple_zero_left]
    exact .zero
  exact ⟨(components (both _ (zero_medic s) z)).1, fun j p => (components (both _ j p)).2⟩

theorem Workshop.coreRules (w : Workshop s t) {R : Prop} (hr : R → t.G.Reversible) :
    CoreRules s t R where
  license g := w.license g hr
  m_lifts := w.lifts_m (fun _ e => e.1) (fun _ e => e.2) LiftsOn.id
  kappa_lifts j := w.lifts_kappa (fun _ e => e.1) (fun _ _ => j) (fun _ e => e.2)
    LiftsOn.id (jjet_const j.reg)
  joint jf jl k :=
    w.lifts_kappa (fun a e => (k a e).1) (fun a e => (k a e).2.2.1)
      (fun a e => (k a e).2.1) jf (jjet jl fun a e => (k a e).2.2.2)
  quartic := w.quartic

omit [Request] [Design] [Forecast] [Zoom] in
public theorem makeCore [ModeTheory] [WF.HardTheory] [RelayTheory] [DyeTheory] :
    CoreTheory where
  rules hs hg := (Workshop.keys hs hg).coreRules (fun r => r.pen _)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.Det.Crew.makeCore

end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Det.Crew
