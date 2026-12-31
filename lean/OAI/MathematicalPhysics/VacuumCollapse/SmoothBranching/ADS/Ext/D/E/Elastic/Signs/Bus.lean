module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Signs.Bits

/-!
# Signing protocol on uniform wires

This is the §D6 private-query mechanism. Informally:

* The `Bus` is all the wires. We work over Z/N with N a power of two. There are
  private wires (a profile number and a ticket per part); all others are
  shared. They are all sums of independent shares over the appropriate tags.
* A valid active ticket specifies a selector (four residues, probing the sign
  table from Bits), an edge code, and a list of profile numbers. Dummy ticket
  zero. Parts light their `Panel.lamp` (±1) based only on this ticket and any
  digits they see. Three zones can each compute the same table value times a
  Walsh sign if all their parts receive a correct query.
* We use the four-branch device (`branch`, `protocol`). Send active queries
  to one whole zone, or send to all three zones with an overall negative.
  `Lights` implements the choice. Guess all tickets and check against this
  prescription via a quadratic constraint `residual` and fresh multiplier
  wires (`dot_av`). Thus exponent `phase` is cubic when the edge code is
  fixed, and its edge-dependent term has an especially simple form (`phase_sep`).
  The degree count matters because monomials on ≤3 tags can each be assigned
  to some leg.
* `Stamp.omit_law` now combines the signed averaging on digits from Bits
  with the protocol. `Stamp.trace_law` allows closing. Actual leg-local
  coefficients implementing all this are built in the last section.
* `Raw.realize` is the conclusion to be applied at each ultrapower index.
  `Geometry` is purely finite and won't change between indices.
  We state the synthesis equations summed over profiles, in `Raw.Solves`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Signs

set_option autoImplicit false
@[expose] public section
noncomputable section
open Finset Function
open scoped Classical

namespace Raw

variable (I : Type) (N : ℕ)

/-- One field for an active flag, one for an edge code, four for a selector,
and one for the profile number in each part. -/
abbrev Key (I : Type) := Fin 6 ⊕ I
abbrev Ticket := Key I → ZMod N
abbrev Orders := I → Ticket I N
abbrev ListID := I → ZMod N

abbrev Lights (N : ℕ) := Fin 3 → ZMod N

/-- Scalars to test: identity, three lights, and all ticket fields. -/
abbrev Check (I : Type) := Option (Fin 3 ⊕ (I × Key I))

abbrev Guess := ListID I N × Selector N × ZMod N × Lights N × Orders I N
abbrev Test := Check I → ZMod N

abbrev Bus := Guess I N × Test I N
abbrev Mine := ZMod N × Ticket I N

variable {I N}

def request (c : ZMod N) (j : ListID I N) (s : Selector N) : Ticket I N :=
  Sum.elim ![1, c, s.1, s.2.1, s.2.2.1, s.2.2.2] j

def flag (q : Ticket I N) := q (.inl 0)
def code (q : Ticket I N) := q (.inl 1)
def ids (q : Ticket I N) (i : I) := q (.inr i)
def sel (q : Ticket I N) : Selector N := (q (.inl 2), q (.inl 3), q (.inl 4), q (.inl 5))

def lightTest (b : Lights N) : Lights N :=
  ![b 0 * b 0 - b 0, b 1 * b 1 - b 1, b 2 - (1 - b 0 - b 1 + 2 * b 0 * b 1)]

def red (b : Lights N) : ZMod N := (↑(N / 2 : ℕ) : ZMod N) * (b 0 * b 1)

def single (N : ℕ) (p : Fin 3) : Lights N := fun t => if p = t then 1 else 0

def triple (N : ℕ) : Lights N := fun _ => 1

variable [NeZero N]

structure Good (N : ℕ) : Prop where
  four : 4 ∣ N
  dyadic : ∃ k : ℕ, N = 2 ^ k

lemma Good.one (g : Good N) : (1 : ZMod N) ≠ 0 := by
  have : Fact (1 < N) := ⟨lt_of_lt_of_le (by decide) (Nat.le_of_dvd (NeZero.pos _) g.four)⟩
  exact one_ne_zero

lemma Good.bit (g : Good N) (x : ZMod N) (hx : x * x = x) : x = 0 ∨ x = 1 := by
  have odd (m : ℕ) (h : Odd m) : IsUnit (m : ZMod N) := by
    rw [ZMod.isUnit_iff_coprime]
    obtain ⟨k, rfl⟩ := g.dyadic
    exact (Nat.coprime_two_right.mpr h).pow_right k
  by_cases h : Odd (-x).val
  · have u := odd _ h
    rw [ZMod.natCast_zmod_val] at u
    exact .inr (u.mul_left_cancel (by rw [mul_one, neg_mul, hx]))
  · have u := odd _ (Nat.odd_add_one.mpr h)
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one] at u
    exact .inl (u.mul_left_cancel (by rw [mul_zero, add_mul, neg_mul, hx, one_mul, neg_add_cancel]))

lemma Good.red_triple (g : Good N) : root (red (triple N)) = -1 := by
  unfold red triple
  have : N / 2 = N / 4 + N / 4 := by have := g.four; omega
  rw [one_mul, mul_one, this, Nat.cast_add, root_add, quarter g.four, Complex.I_mul_I]

lemma red_single (p : Fin 3) : root (red (single N p)) = 1 := by
  fin_cases p <;> simp [red, single, root_zero]

private def plan (N : ℕ) : Option (Fin 3) → Lights N
  | none => triple N
  | some p => single N p

omit [NeZero N] in
private lemma light_iff (b : Lights N) : lightTest b = 0 ↔
    b 0 * b 0 = b 0 ∧ b 1 * b 1 = b 1 ∧ b 2 = 1 - b 0 - b 1 + 2 * b 0 * b 1 := by
  simp [funext_iff, Fin.forall_fin_succ, lightTest, sub_eq_zero]

omit [NeZero N] in
private lemma plan_valid (o : Option (Fin 3)) : lightTest (plan N o) = 0 := by
  rw [light_iff]
  cases o with
  | none =>
    simp only [plan, triple]
    exact ⟨one_mul _, one_mul _, by ring⟩
  | some p => fin_cases p <;> simp [plan, single]

private lemma plan_inj (g : Good N) : Injective (plan N) := by
  have no (p) : plan N none ≠ plan N (some p) := by
    obtain ⟨t, ht⟩ := exists_ne p
    intro h
    have := congrFun h t
    simp only [plan, triple, single, ite_eq_right (Ne.symm ht)] at this
    exact g.one this
  rintro (_|p) (_|q) h
  · rfl
  · exact (no _ h).elim
  · exact (no _ h.symm).elim
  · congr
    by_contra hn
    have := congrFun h p
    simp only [plan, single, ite_eq_left, ite_eq_right (Ne.symm hn)] at this
    exact g.one this

private lemma plan_surj (g : Good N) (b : Lights N) (hb : lightTest b = 0) :
    b ∈ Set.range (plan N) := by
  obtain ⟨h, k, l⟩ := (light_iff _).mp hb
  have by2 o (h : plan N o 0 = b 0) (k : plan N o 1 = b 1) :
      b ∈ Set.range (plan N) := by
    refine ⟨o, funext (?_)⟩
    intro p
    fin_cases p
    · exact h
    · exact k
    · change plan N o 2 = b 2
      rw [((light_iff _).mp (plan_valid o)).2.2, l, h, k]
  rcases g.bit _ h with h|h <;> rcases g.bit _ k with k|k
  · exact by2 (some 2) h.symm k.symm
  · exact by2 (some 1) h.symm k.symm
  · exact by2 (some 0) h.symm k.symm
  · exact by2 none h.symm k.symm

/-- Four-branch cancellation after testing against the active flag at just
one of the three regions. -/
lemma branch (g : Good N) (p : Fin 3) (u : ℂ)
    (r : Lights N → ℂ)
    (hs : ∀ q, r (single N q) = u)
    (ht : r (triple N) = u)
    (F : ZMod N → ℂ) :
    ∑ b, ind (lightTest b = 0) * (root (red b) * (r b * F (b p))) =
      2 * (u * F 0) := by
  let G b := root (red b) * (r b * F (b p))
  have one q : G (plan N (some q)) = u * F (if q = p then 1 else 0) := by
    unfold G
    rw [plan, hs, red_single, one_mul]
    rfl
  have three : G (plan N none) = -(u * F 1) := by
    unfold G
    rw [plan, ht, g.red_triple, neg_one_mul]
    rfl
  calc
    _ = ∑ o, G (plan N o) := by
      symm
      refine Fintype.sum_of_injective _ (plan_inj g) _ _ (fun b hb => ?_) (fun o => ?_)
      · rw [no (fun h => hb (plan_surj g b h)), zero_mul]
      · rw [yes (plan_valid _), one_mul]
    _ = _ := by
      rw [Fintype.sum_option, three, ← add_sum_erase _ _ (mem_univ p), one, ite_eq_left rfl,
        ← add_assoc, neg_add_cancel, zero_add]
      have h : (univ.erase p).card = 2 := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      rw [sum_congr rfl (g := fun _ => u * F 0) (fun q h => by
        rw [one, ite_eq_right (mem_erase.mp h).1]), sum_const, h]
      simp

def send (z : I → Fin 3) (q : Ticket I N) (b : Lights N) : Orders I N :=
  fun i k => b (z i) * q k

def residual (z : I → Fin 3) (e : ZMod N) (y : Guess I N) : Test I N :=
  let (j, s, c, b, w) := y
  fun
    | none => c - e
    | some (.inl p) => lightTest b p
    | some (.inr (i, k)) => w i k - send z (request c j s) b i k

omit [NeZero N] in
lemma residual_zero (z : I → Fin 3) (e c : ZMod N) (j s b w) :
    residual z e (j, s, c, b, w) = 0 ↔
    c = e ∧ lightTest b = 0 ∧ w = send z (request c j s) b := by
  constructor
  · intro h
    exact ⟨sub_eq_zero.mp (congrFun h none),
      funext (fun p => congrFun h (some (.inl p))),
      funext (fun i => funext (fun k => sub_eq_zero.mp (congrFun h (some (.inr (i, k))))))⟩
  · rintro ⟨rfl, h, rfl⟩
    funext k
    rcases k with _|(p|⟨i, l⟩)
    · exact sub_self _
    · exact congrFun h p
    · exact sub_self _

variable [Fintype I] [DecidableEq I]

def dot (v u : Test I N) : ZMod N := ∑ k, v k * u k

lemma dot_av (v : Test I N) :
    av (fun u => root (dot v u)) = ind (v = 0) := by
  by_cases h : v = 0
  · subst v
    simp [dot, root_zero, av_const, ind]
  rw [no h]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp h
  let a : Test I N := fun i => if i = k then 1 else 0
  have hd : dot v a = v k := by simp [dot, a, mul_ite]
  have ha : root (v k) ≠ 1 := fun h => hk (ZMod.injective_stdAddChar (h.trans root_zero.symm))
  apply (mul_eq_zero.mp (show av _ * (root (v k) - 1) = 0 from ?_)).resolve_right
    (sub_ne_zero.mpr ha)
  rw [mul_sub, mul_one, sub_eq_zero, ← av_mul]
  refine Eq.trans (av_congr fun u => ?_) (av_shift a _)
  rw [← hd, ← root_add]
  simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]

def base (y : Guess I N) : ZMod N := y.2.1.2.1 + red y.2.2.2.1

def phase (z : I → Fin 3) (e : ZMod N) (x : Bus I N) : ZMod N :=
  dot (residual z e x.1) x.2 + base x.1

def profiles (x : Bus I N) : ListID I N := x.1.1
def orders (x : Bus I N) : Orders I N := x.1.2.2.2.2
def mine (i : I) (x : Bus I N) : Mine I N := (profiles x i, orders x i)

lemma phase_av (z : I → Fin 3) (e : ZMod N) (F : Guess I N → ℂ) :
    av (fun x => root (phase z e x) * F x.1) =
      mass (Guess I N) *
        ∑ j, ∑ s : Selector N, root s.2.1 *
          ∑ b, ind (lightTest b = 0) *
            (root (red b) * F (j, s, e, b, send z (request e j s) b)) := by
  rw [av_prod, av]
  congr 1
  have test y :
      av (fun u => root (phase z e (y, u)) * F y) =
      ind (residual z e y = 0) * (root (base y) * F y) := by
    simp only [phase, root_add, mul_assoc, av_mul, dot_av]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, test, residual_zero, ind_and, mul_assoc, ← mul_sum, sum_ind]
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [base, root_add, mul_assoc, mul_left_comm]

lemma protocol (g : Good N) (z : I → Fin 3) (e : ZMod N) (i : I)
    (r : Orders I N → ℂ)
    (u : ListID I N → Selector N → ℂ)
    (hs : ∀ j s p, r (send z (request e j s) (single N p)) = u j s)
    (ht : ∀ j s, r (send z (request e j s) (triple N)) = u j s)
    (F : ListID I N → Ticket I N → ℂ) :
    av (fun x => root (phase z e x) * (r (orders x) * F (profiles x) (orders x i))) =
      (mass (Guess I N) * 2) * ∑ j, (∑ s : Selector N, root s.2.1 * u j s) * F j 0 := by
  let H : Guess I N → ℂ := fun y => r y.2.2.2.2 * F y.1 (y.2.2.2.2 i)
  refine (phase_av z e H).trans ?_
  rw [mul_assoc (mass _)]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  let Q (a : ZMod N) : Ticket I N := fun k => a * request e j s k
  have h := branch g (z i) (u j s) (fun b => r (send z (request e j s) b))
    (hs j s) (ht j s) (fun a => F j (Q a))
  refine (congrArg (root s.2.1 * ·) h).trans ?_
  rw [show Q 0 = 0 from funext fun _ => zero_mul _]
  ring

omit [NeZero N] [DecidableEq I] in
lemma phase_sep (z : I → Fin 3) (e : ZMod N) (x : Bus I N) :
    phase z e x = phase z 0 x - e * x.2 none := by
  rcases x with ⟨⟨j, s, c, b, w⟩, t⟩
  simp only [phase, dot, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type, residual]
  rw [sub_zero, sub_mul]
  rw [sub_add_eq_add_sub, sub_add_eq_add_sub]

/-! ## Cubic dependence -/

section Degree

variable {T X : Type}

def Depends {R : Type} (P : T → Prop) (f : (T → X) → R) : Prop :=
  ∀ x y, (∀ t, P t → x t = y t) → f x = f y

variable {R : Type} [Ring R]

inductive Deg (k : ℕ) : ((T → X) → R) → Prop where
  | atom (s : Finset T) (hs : s.card ≤ k) {f} (h : Depends (· ∈ s) f) : Deg k f
  | add {f g} (h : Deg k f) (i : Deg k g) : Deg k (fun x => f x + g x)

namespace Deg

variable {k l : ℕ} {f g : (T → X) → R}

lemma congr (h : Deg k f) (e : ∀ x, f x = g x) : Deg k g := funext e ▸ h

lemma up (h : Deg k f) (kl : k ≤ l) : Deg l f := by
  induction h with
  | atom s hs d => exact .atom s (hs.trans kl) d
  | add _ _ i j => exact .add i j

lemma const (r : R) : Deg k (fun _ : T → X => r) :=
  .atom ∅ (by simp) (fun _ _ _ => rfl)

lemma mul (h : Deg k f) (i : Deg l g) : Deg (k + l) (fun x => f x * g x) := by
  induction h with
  | add _ _ i j => exact (add i j).congr (fun _ => (add_mul ..).symm)
  | atom s hs d =>
    induction i with
    | add _ _ i j => exact (add i j).congr (fun _ => (mul_add ..).symm)
    | atom t ht e =>
      refine .atom (s ∪ t) ((card_union_le ..).trans (Nat.add_le_add hs ht)) (fun x y h => ?_)
      rw [d x y (fun j hj => h _ (mem_union_left _ hj)),
        e x y (fun j hj => h _ (mem_union_right _ hj))]

lemma scale (r : R) (h : Deg k f) : Deg k (fun x => r * f x) := by
  simpa only [zero_add] using mul (const (k := 0) r) h

lemma sub (h : Deg k f) (i : Deg k g) : Deg k (fun x => f x - g x) :=
  (add h (scale (-1) i)).congr (fun _ => by rw [neg_one_mul, sub_eq_add_neg])

lemma sum {J : Type} {f : J → (T → X) → R} (h : ∀ j, Deg k (f j)) (s : Finset J) :
    Deg k (fun x => ∑ j ∈ s, f j x) := by
  induction s using Finset.induction with
  | empty => simp only [sum_empty]; exact const _
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact add (h _) ih

lemma linear [Fintype T] [AddCommGroup X] (h : ∀ x y, f (x + y) = f x + f y) : Deg 1 f := by
  let F : (T → X) →+ R := AddMonoidHom.mk' f h
  let p t (x : T → X) := F (Pi.single t (x t))
  have hp t : Deg 1 (p t) :=
    .atom {t} (by simp) (fun x y h => congrArg (fun a => F (Pi.single t a))
      (h _ (mem_singleton_self _)))
  refine (sum hp univ).congr fun x => ?_
  simp only [p, ← map_sum]
  rw [Finset.univ_sum_single]
  rfl

omit [DecidableEq I] in
lemma share (h : Deg k f) (P : I → T → Prop)
    (cover : ∀ s : Finset T, s.card ≤ k → ∃ i, ∀ t ∈ s, P i t) :
    ∃ a : I → (T → X) → R, (∀ i, Depends (P i) (a i)) ∧ (∀ x, ∑ i, a i x = f x) := by
  induction h with
  | @atom s hs g d =>
    obtain ⟨i, h⟩ := cover s hs
    refine ⟨fun j x => if j = i then g x else 0, fun j x y he => ?_, fun x => by simp⟩
    dsimp only
    split
    · subst j
      exact d _ _ (fun t ht => he _ (h t ht))
    · rfl
  | add _ _ i j =>
    obtain ⟨a, ha, ea⟩ := i
    obtain ⟨b, hb, eb⟩ := j
    exact ⟨fun i x => a i x + b i x, fun i x y h =>
      congrArg₂ (·+·) (ha _ _ _ h) (hb _ _ _ h),
      fun x => by rw [sum_add_distrib, ea, eb]⟩

end Deg

omit [NeZero N] [DecidableEq I] in
lemma cubic [Fintype T] [AddCommGroup X] (z : I → Fin 3)
    (A : (T → X) → Bus I N) (ha : ∀ x y, A (x + y) = A x + A y) :
    Deg 3 (fun x => phase z 0 (A x)) := by
  let b x := (A x).1.2.2.2.1
  let c x := (A x).1.2.2.1
  let q x := request (c x) (A x).1.1 (A x).1.2.1
  have hb p : Deg 1 (fun x => b x p) :=
    .linear (fun x y => by unfold b; rw [ha]; rfl)
  have bs p := (hb p).up (show 1 ≤ 2 by decide)
  have hc : Deg 1 c := .linear (fun x y => by unfold c; rw [ha]; rfl)
  have hq k : Deg 1 (fun x => q x k) := by
    rcases k with p|i
    · fin_cases p
      · exact Deg.const _
      all_goals exact .linear (fun x y => by unfold q c; rw [ha]; rfl)
    · exact .linear (fun x y => by unfold q c; rw [ha]; rfl)

  have res k : Deg 2 (fun x => residual z 0 (A x).1 k) := by
    rcases k with _|(p|⟨i, j⟩)
    · exact Deg.sub (hc.up (by decide)) (Deg.const 0)
    · fin_cases p
      · exact ((hb 0).mul (hb 0)).sub (bs 0)
      · exact ((hb 1).mul (hb 1)).sub (bs 1)
      · exact (bs 2).sub ((((Deg.const 1).sub (bs 0)).sub (bs 1)).add
          (((hb 0).scale 2).mul (hb 1)))
    · have h : Deg 1 (fun x => (A x).1.2.2.2.2 i j) :=
        .linear (fun x y => by rw [ha]; rfl)
      exact (h.up (by decide)).sub ((hb (z i)).mul (hq j))
  unfold phase dot base red
  refine Deg.add ?_ (Deg.add ?_ ?_)
  · have h k : Deg 1 (fun x => (A x).2 k) := .linear (fun x y => by rw [ha]; rfl)
    exact Deg.sum (fun k => (res k).mul (h k)) univ
  · exact (Deg.linear (fun x y => by rw [ha]; rfl)).up (by decide)
  · exact (((hb 0).mul (hb 1)).scale _).up (by decide)

end Degree

/-! ## Additive shares -/

/-- If saving part of a finite output becomes constant, and we have symmetry
under all shifts of the remaining part, then we have the uniform conditioned
law. -/
lemma av_condition {X Y G : Type} [Fintype X] [Fintype Y] [Fintype G]
    [AddCommGroup X] [AddCommGroup Y] [AddCommGroup G]
    (p : Y → G) (hp : Surjective p) (ha : ∀ a b, p (a + b) = p a + p b)
    (c : G) (π : X → Y) (hc : ∀ x, p (π x) = c)
    (hl : ∀ y, p y = 0 → ∃ a, ∀ x, π (x + a) = π x + y)
    (f : Y → ℂ) :
    av (fun x => f (π x)) =
      Fintype.card G * av (fun y => f y * ind (p y = c)) := by
  suffices av (fun y => f y * ind (p y = c)) = mass G * av (fun x => f (π x)) by
    rw [this, ← mul_assoc, card_mass, one_mul]
  let C := av (fun x => f (π x))
  calc
    _ = av (fun x => av (fun y => ind (p y = 0) * f (π x + y))) := by
      symm
      refine Eq.trans (av_congr (fun x => ?_)) (av_const _)
      refine av_equiv (Equiv.addLeft (π x)) _ _ (fun y => ?_)
      change _ = _ * ind (p (π x + y) = c)
      rw [ha, hc, add_eq_left, mul_comm]

      rfl
    _ = av (fun y => ind (p y = 0) * C) := by
      rw [av_comm]
      refine av_congr (fun y => ?_)
      rw [mul_av]
      refine ind_congr (fun h => ?_)
      obtain ⟨a, ha⟩ := hl y h
      refine Eq.trans (av_congr fun x => ?_) (av_shift a (fun x => f (π x)))
      rw [ha]
    _ = av (fun g : G => ind (g = 0) * C) := by
      refine av_factor p (fun g => ?_) (fun g => ind (g = 0) * C)
      obtain ⟨a, rfl⟩ := hp g
      exact ⟨a, fun y => ha y a⟩
    _ = _ := av_ind _ (fun _ => C)

abbrev Shared (I : Type) (N : ℕ) := Selector N × ZMod N × Lights N × Test I N
abbrev StampType (I : Type) (N : ℕ) := Shared I N × (I → Mine I N)

def shared (x : Bus I N) : Shared I N :=
  (x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.2)

def assemble (s : Shared I N) (v : I → Mine I N) : Bus I N :=
  ((fun i => (v i).1, s.1, s.2.1, s.2.2.1, fun i => (v i).2), s.2.2.2)

variable {T : Type} [Fintype T]

def agg (P : I → T → Prop) (x : T → StampType I N) : Bus I N :=
  assemble (∑ t, (x t).1) (fun i => ∑ t ∈ univ.filter (P i), (x t).2 i)

variable (P : I → T → Prop)

section
omit [Fintype I] [DecidableEq I] [NeZero N]

lemma agg_add (x y : T → StampType I N) :
    agg P (x + y) = agg P x + agg P y := by
  simp only [agg, Pi.add_apply, Prod.fst_add, Prod.snd_add, sum_add_distrib]
  rfl

lemma mine_agg (i : I) :
    Depends (P i) (fun x : T → StampType I N => mine i (agg P x)) :=
  fun x y h =>
    show (∑ t ∈ univ.filter (P i), (x t).2 i) = ∑ t ∈ univ.filter (P i), (y t).2 i from
      sum_congr rfl fun _ ht => congrArg (fun z => z.2 i) (h _ (mem_filter.mp ht).2)

lemma test_agg (x : T → StampType I N) (k) :
    (agg P x).2 k = ∑ t, (x t).1.2.2.2 k := by
  let u : Shared I N →+ ZMod N :=
    AddMonoidHom.mk' (fun y => y.2.2.2 k) (fun _ _ => rfl)
  exact map_sum u (fun t => (x t).1) _

/-- Lifting shifts that don't alter a fixed private part. -/
lemma agg_lift (i : I) (proper : ∃ t, ¬P i t)
    (sep : ∀ j, j ≠ i → ∃ t, P j t ∧ ¬P i t)
    (y : Bus I N) (hy : mine i y = 0) :
    ∃ x, agg P x = y ∧ (∀ t, P i t → x t = 0) := by
  obtain ⟨r, hr⟩ := proper
  have ex (j) : ∃ t, ¬P i t ∧ (j ≠ i → P j t) := by
    by_cases h : j = i
    · exact ⟨r, hr, fun he => (he h).elim⟩
    obtain ⟨t, h, k⟩ := sep j h
    exact ⟨t, k, fun _ => h⟩
  choose u hu gu using ex
  let x (t) : StampType I N :=
    (if t = r then shared y else 0, fun j => if t = u j then mine j y else 0)
  have m j : ∑ t ∈ univ.filter (P j), (x t).2 j = mine j y := by
    by_cases h : j = i
    · simp [h, x, hy]
    simp [x, gu j h]
  refine ⟨x, ?_, ?_⟩
  · have s : ∑ t, (x t).1 = shared y := by simp [x]
    rw [agg, s, funext m]

    rfl
  · intro t h
    exact Prod.ext (ite_eq_right (fun (e : t = r) => hr (e ▸ h))) (funext fun j =>
      ite_eq_right (fun (e : t = u j) => hu j (e ▸ h)))

end

variable [DecidableEq T]
set_option synthInstance.maxSize 512 -- Fintype across nested finite products

lemma hidden_law (i : I) (proper : ∃ t, ¬P i t)
    (sep : ∀ j, j ≠ i → ∃ t, P j t ∧ ¬P i t)
    (x : T → StampType I N) (f : Bus I N → ℂ) :
    av (fun u => f (agg P (mix (P i) x u))) =
      Fintype.card (Mine I N) * av (fun y => f y * ind (mine i y = mine i (agg P x))) := by
  refine av_condition (mine i) ?_ (fun _ _ => rfl) _ (fun u => agg P (mix (P i) x u))
    (fun u => mine_agg P i _ _ (fun _ h => ite_eq_left h)) ?_ f
  · exact fun w => ⟨assemble 0 (fun _ => w), rfl⟩
  · intro y hy
    obtain ⟨v, rfl, hv⟩ := agg_lift P i proper sep y hy
    refine ⟨v, fun u => ?_⟩
    rw [← agg_add]
    apply congrArg
    funext t
    simp only [mix, Pi.add_apply]
    split
    · rw [hv t (by assumption), add_zero]
    · rfl

lemma visible_law (i : I) (sees : ∃ t, P i t) (x : T → StampType I N)
    (f : Mine I N → ℂ) :
    av (fun u => f (mine i (agg P (mix (fun t => ¬P i t) x u)))) = av f := by
  have drop u : mine i (agg P (mix (fun t => ¬P i t) x u)) = mine i (agg P u) :=
    mine_agg P i _ _ (fun t h => ite_eq_right (not_not.mpr h))
  simp only [drop]
  refine av_factor (fun u => mine i (agg P u)) (fun b => ?_) f
  obtain ⟨t, h⟩ := sees
  let y (s) : StampType I N := (0, fun _ => if s = t then b else 0)
  have p : mine i (agg P y) = b := by
    change (∑ s ∈ univ.filter (P i), if s = t then b else 0) = _
    simp [h]
  exact ⟨y, fun u => by rw [agg_add, ← p]; rfl⟩

def wires (n : ℕ) := 8 + (3 + n * (6 + n) + 1) + (1 + (6 + n)) * n

lemma card_mine : Fintype.card (Mine I N) = N ^ (1 + (6 + Fintype.card I)) := by
  rw [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_sum, Fintype.card_fin, pow_add _ 1, pow_one]

lemma card_sel : Fintype.card (Selector N) = N ^ 4 := by
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card]
  ring

lemma card_stamp : Fintype.card (StampType I N) = N ^ wires (Fintype.card I) := by
  rw [Fintype.card_prod, Fintype.card_fun, card_mine,
    Fintype.card_prod, card_sel, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, ZMod.card,
    Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_fin, Fintype.card_fin]
  rw [wires, pow_add _ (8 + _), pow_add _ 8, ← pow_mul]
  congr 1
  rw [← mul_assoc N, ← mul_assoc (N ^ 4)]
  congr 1
  ring

lemma card_guess_le : Fintype.card (Guess I N) ≤ N ^ wires (Fintype.card I) := by
  let f : StampType I N → Guess I N := fun x => (assemble x.1 x.2).1
  rw [← card_stamp]
  exact Fintype.card_le_of_surjective f (fun y =>
    ⟨(shared (y, 0), fun i => mine i (y, 0)), rfl⟩)

lemma card_mine_le (i : I) : Fintype.card (Mine I N) ≤ N ^ wires (Fintype.card I) := by
  rw [← card_stamp]
  exact Fintype.card_le_of_surjective (fun x : StampType I N => x.2 i)
    (fun y => ⟨(0, fun _ => y), rfl⟩)

/-! ## Distributing table lookups -/

structure Zone (P : I → T → Prop) where
  z : I → Fin 3
  captain : Fin 3 → I
  keeper : Fin 3 → T → I
  capt (p) : z (captain p) = p
  keep (p t) : z (keeper p t) = p
  sees (p t) : P (keeper p t) t

variable {P} {D : Type} [Zero D] {m k : ℕ}

structure Panel (P : I → T → Prop) (m k N : ℕ) extends Zone P where
  table : ZMod N → ListID I N → Sheet T m k N

namespace Panel
variable (p : Panel P m k N) (c : Code m D)

def stamp (q : Ticket I N) :=
  (p.table (code q) (ids q)).mark (sel q)

def row (q : Ticket I N) :=
  (p.table (code q) (ids q)).row (sel q)

def piece (r : Fin 3) (i : I) (q : Ticket I N) (d : T → D) :=
  (if p.captain r = i then p.stamp q else 1) *
    ∏ t, if p.keeper r t = i then c.sign (p.row q t) (d t) else 1

def lamp (i : I) (q : Ticket I N) (d : T → D) : ℂ :=
  if flag q = 0 then 1 else p.piece c (p.z i) i q d

def showAll (w : Orders I N) (d : T → D) :=
  ∏ i, p.lamp c i (w i) d

section
omit [NeZero N] [DecidableEq T]

omit [Fintype I] in
lemma lamp_zero (i : I) (d : T → D) : p.lamp c i 0 d = 1 :=
  ite_eq_left rfl

omit [Fintype I] in
lemma lamp_dep (i : I) (q : Ticket I N) : Depends (P i) (p.lamp c i q) := by
  intro d d' h
  unfold lamp
  split
  · rfl
  · unfold piece
    congr 1
    refine prod_congr rfl fun t _ => ?_
    split
    next e =>
      have hi : P i t := by rw [← e]; exact p.sees ..
      rw [h t hi]
    rfl

omit [Fintype I] in
lemma lamp_sq (i : I) (q : Ticket I N) (d) : (p.lamp c i q d) ^ 2 = 1 := by
  unfold lamp
  split
  · exact one_pow _
  rw [piece, mul_pow, ← prod_pow]
  refine (congrArg₂ (·*·) ?_ ?_).trans (mul_one 1)
  · split
    · unfold stamp
      rcases (p.table (code q) (ids q)).sign (sel q) with h|h <;> rw [h] <;> norm_num
    · exact one_pow _
  refine prod_eq_one fun t _ => ?_
  split
  · unfold Code.sign
    rcases wh_unit (p.row q t) (c.enc (d t)) with h|h <;> rw [h] <;> norm_num
  · exact one_pow _

omit [Fintype I] in
lemma lamp_norm (i : I) (q : Ticket I N) (d) : ‖p.lamp c i q d‖ = 1 := by
  have h := congrArg norm (p.lamp_sq c i q d)
  rw [norm_pow, norm_one] at h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (h.trans (one_pow _).symm)

omit [Fintype I] in
lemma lamp_low (i : I) (q : Ticket I N) : Low c k (p.lamp c i q) := by
  by_cases h : flag q = 0
  · exact (Low.const 1).congr fun _ => (ite_eq_left h).symm
  let r := p.z i
  let a (t) := if p.keeper r t = i then p.row q t else 0
  have ha t : a t ∈ small _ k := by
    unfold a
    split
    · exact (p.table (code q) _).low _ _
    · exact small_zero _
  refine ((Low.atom a ha).scale (if p.captain r = i then p.stamp q else 1)).congr fun d => ?_
  rw [lamp, ite_eq_right h, piece]
  congr 1
  refine prod_congr rfl fun t _ => ?_
  unfold a r
  split
  · rfl
  · exact wh_zero _

lemma show_low (w : Orders I N) :
    Low c (Fintype.card I * k) (p.showAll c w) :=
  Low.prod univ (fun _ => p.lamp_low c ..)
end

def readWhole (e j s) (d : T → D) :=
  (p.table e j).mark s * W ((p.table e j).row s) (c.enc ∘ d)

omit [DecidableEq T] [Fintype I] [NeZero N] in
lemma one_lamp (q : Ticket I N) (i r) (d : T → D) :
    p.lamp c i (send p.z q (single N r) i) d =
      if p.z i = r then p.lamp c i q d else 1 := by
  split
  next h =>
    rw [show send p.z q (single N r) i = q from funext fun _ => by simp [send, h, single]]
  next h =>
    rw [show send p.z q (single N r) i = 0 from funext fun _ => by simp [send, single, Ne.symm h],
      lamp_zero]

omit [DecidableEq T] in
lemma read_single (g : Good N) (e j s) (r) (d) :
    p.showAll c (send p.z (request e j s) (single N r)) d = p.readWhole c e j s d := by
  let q := request e j s
  have part i : p.lamp c i (send p.z q (single N r) i) d = p.piece c r i q d := by
    rw [one_lamp]
    split
    next h => rw [lamp, h, ite_eq_right (show flag q ≠ 0 from g.one)]
    next h =>
      have no : p.captain r ≠ i := fun e => h (e ▸ p.capt _)
      rw [piece, ite_eq_right no, one_mul]
      exact (prod_eq_one fun t _ => ite_eq_right (fun (e : p.keeper r t = i) => h (e ▸ p.keep ..))).symm
  rw [showAll, prod_congr rfl (fun i _ => part i)]
  unfold piece
  rw [prod_mul_distrib, prod_comm (f := fun i t => if p.keeper r t = i then c.sign (p.row q t) (d t) else 1)]
  simp
  rfl

omit [DecidableEq T] in
lemma read_triple (g : Good N) (e j s) (d) :
    p.showAll c (send p.z (request e j s) (triple N)) d = p.readWhole c e j s d := by
  have hsq : p.readWhole c e j s d ^2 = 1 := by
    rw [← p.read_single c g e j s 0, showAll, ← prod_pow]
    exact prod_eq_one (fun _ _ => p.lamp_sq c ..)
  calc
    _ = ∏ r, p.showAll c (send p.z (request e j s) (single N r)) d := by
      unfold showAll
      rw [prod_comm]
      refine prod_congr rfl fun i _ => ?_
      simp only [one_lamp]
      rw [show send p.z (request e j s) (triple N) i = request e j s from funext fun _ => one_mul _]
      simp
    _ = _ := by
      simp only [read_single _ _ g, prod_const, card_univ, Fintype.card_fin]
      rw [pow_succ, hsq, one_mul]

def gain (I : Type) [Fintype I] [DecidableEq I] (N : ℕ) [NeZero N] : ℂ :=
  Fintype.card (Guess I N) / 2

/-- Edge readout, **without** any digit weights. -/
def tx (e : ZMod N) (x : Bus I N) (d : T → D) : ℂ :=
  gain I N * (root (phase p.z e x) * p.showAll c (orders x) d)

omit [DecidableEq T] in
lemma tx_low (e) (x) : Low c (Fintype.card I * k) (p.tx c e x) :=
  .scale _ (.scale _ (p.show_low c _))

omit [DecidableEq T] in
lemma tx_av (g : Good N) (i : I) (e : ZMod N) (d)
    (F : ListID I N → Ticket I N → ℂ) :
    av (fun x => p.tx c e x d * F (profiles x) (orders x i)) =
      ∑ j, (p.table e j).eval c d * F j 0 := by
  simp only [tx, mul_assoc]
  rw [mul_av, protocol g p.z e i (fun w => p.showAll c w d)
    (fun j s => p.readWhole c e j s d)
    (fun _ _ _ => p.read_single c g ..) (fun _ _ => p.read_triple c g ..) F]
  have : gain I N * (mass (Guess I N) * 2) = 1 := by
    rw [gain, mul_comm (mass _), ← mul_assoc, div_mul_cancel₀ _ two_ne_zero, card_mass]
  rw [← mul_assoc, this, one_mul]
  rfl
end Panel

variable [Fintype D] {c : Code m D} {k' : ℕ}

namespace Stamp

variable (s : Stamp c k' (StampType I N))

def post (P : I → T → Prop) (d : T → D) := agg P (s.read ∘ d)
def pin (P : I → T → Prop) (i : I) (d : T → D) := mine i (s.post P d)

omit [DecidableEq T] in
lemma pin_dep (i : I) : Depends (P i) (s.pin P i) :=
  fun _ _ h => mine_agg P i _ _ (fun t ht => congrArg _ (h t ht))

lemma omit_law (p : Panel P m k N) (g : Good N)
    (size : Fintype.card I * k + k ≤ k')
    (i : I) (proper : ∃ t, ¬P i t) (sep : ∀ j, j ≠ i → ∃ t, P j t ∧ ¬P i t)
    (e : ZMod N) (y : T → D)
    (f : ListID I N → (T → D) → ℂ) (hf : ∀ j, Low c k (f j)) :
    ∑ d : T → D, ind (∀ t, P i t → d t = y t) *
      (∏ t ∈ univ.filter (fun t => ¬ P i t), s.μ (d t)) *
      (p.tx c e (s.post P d) d * f (profiles (s.post P d)) d) =
      Fintype.card (Mine I N) *
      ∑ j, ((p.table e j).eval c (mix (P i) y 0) *
        (f j (mix (P i) y 0) * ind ((j i, 0) = s.pin P i y))) := by

  let F x d := p.tx c e x d * f (profiles x) d
  refine (s.interpolate (P i) y (fun u => F (agg P u)) (fun _ =>
    ((p.tx_low c _ _).mul (hf _)).mono size)).trans ?_
  let d := mix (P i) y (0 : T → D)
  refine (hidden_law P i proper sep (s.read ∘ y) (fun x => F x d)).trans ?_
  congr 1
  exact Eq.trans (av_congr fun _ => mul_assoc ..)
    (p.tx_av c g i e d (fun j q => f j d * ind ((j i, q) = s.pin P i y)))

lemma trace_law (i : I) (sees : ∃ t, P i t) (a : Mine I N)
    (f : (T → D) → ℂ) (hf : Low c k' f) :
    ∑ d : T → D, ind (∀ t, ¬P i t → d t = 0) *
      (∏ t ∈ univ.filter (P i), s.μ (d t)) *
      ((Fintype.card (Mine I N) : ℂ) * ind (a = s.pin P i d) * f d)
    = f 0 := by
  let F x d := (Fintype.card (Mine I N) : ℂ) * ind (a = x) * f d
  have h := s.interpolate (fun t => ¬ P i t) 0 (fun u => F (mine i (agg P u)))
    (fun _ => .scale _ hf)
  rw [show mix (fun t => ¬ P i t) (0 : T → D) 0 = 0 by funext t; simp [mix]] at h
  simp only [not_not] at h
  refine h.trans ((visible_law P i sees _ (fun x => F x 0)).trans ?_)
  simp only [av, F, mul_assoc]
  rw [← mul_sum, sum_ind', ← mul_assoc, mul_comm (mass _), card_mass, one_mul]

end Stamp

end Raw

/-!
## Finite sign synthesis on the legs themselves

`legs` expresses tx as a product of nonvanishing local factors C. Modulate
them by stamp weights: a takes the factors this leg owns; b (exit coefficient)
uses inverse C and takes the other weights in view. This lets us sum over all
digits, even ones with zero weight. b tests for a dummy ticket and a genuine
(not padded) profile. On genuine profiles the panel will approximate the target;
on padded ones we make the selector sum vanish exactly.
-/

variable {I T E L : Type} [Fintype I]

structure Geometry (P : I → T → Prop) (part : L → I) (hit : E → I → L) where
  belongs : ∀ e i, part (hit e i) = i
  sep : ∀ i j, j ≠ i → ∃ t, P j t ∧ ¬P i t
  proper : ∀ i, ∃ t, ¬P i t
  trio : ∀ s : Finset T, s.card ≤ 3 → ∃ i, ∀ t ∈ s, P i t
  zoning : ∃ z : I → Fin 3, ∀ q t, ∃ i, z i = q ∧ P i t
  addr : E → ℤ
  mark : T → L → ℤ
  injective : Injective addr
  hide : ∀ t l, ¬P (part l) t → mark t l = 0
  label : ∀ t e, ∑ i, mark t (hit e i) = addr e

/-- Equality on all tags visible to a given part. -/
def Agree {T D : Type} (P : T → Prop) (d y : T → D) := ∀ t, P t → d t = y t

/-- Extend a visible assignment by zero. -/
def Visible {T D : Type} [Zero D] (P : T → Prop) (y : T → D) := ∀ t, ¬P t → y t = 0

variable {P : I → T → Prop} {part : L → I} {hit : E → I → L}

open Raw

namespace Geometry
variable (g : Geometry P part hit)
include g

lemma inhabited : Nonempty I := ⟨(g.trio ∅ (by simp)).choose⟩

lemma zone : Nonempty (Zone P) := by
  obtain ⟨t0, _⟩ := g.proper g.inhabited.some
  obtain ⟨z, h⟩ := g.zoning
  choose k a b using h
  exact ⟨⟨z, (k · t0), k, (a · t0), a, b⟩⟩

lemma sees (i : I) : ∃ t, P i t := by
  obtain ⟨t, hi⟩ := g.proper i
  obtain ⟨j, hj⟩ := g.trio {t} (by simp)
  obtain ⟨x, h, _⟩ := g.sep j i (by rintro rfl; exact hi (hj t (by simp)))
  exact ⟨x, h⟩

end Geometry

namespace Raw

variable [Fintype T] {N m k : ℕ} [NeZero N]

set_option synthInstance.maxSize 512

omit [NeZero N] in
lemma phase_legs (g : Geometry P part hit) (z : I → Fin 3) :
    ∃ u : L → (T → StampType I N) → ZMod N,
      (∀ l, Depends (P (part l)) (u l)) ∧
      ∀ e x, ∑ i, u (hit e i) x = phase z (g.addr e) (agg P x) := by
  obtain ⟨a, ha, hx⟩ := (cubic z (agg (N := N) P) (agg_add P)).share P g.trio
  refine ⟨fun l x => a (part l) x - ∑ t, g.mark t l * (x t).1.2.2.2 none, ?_, ?_⟩
  · intro l x y h
    beta_reduce
    rw [ha _ x y h]
    congr 1
    apply sum_congr rfl
    intro t _
    by_cases k : P (part l) t
    · rw [h t k]
    · simp [g.hide t l k]
  · intro e x
    rw [phase_sep, sum_sub_distrib, sum_comm (s := univ (α := I)) (t := univ (α := T)),
      test_agg, mul_sum]
    simp only [g.belongs, hx, ← sum_mul, ← Int.cast_sum, g.label]

variable [DecidableEq I] {D : Type} [Fintype D] [Zero D] {c : Code m D} {k' : ℕ}
variable (g : Geometry P part hit) (p : Panel P m k N) (s : Stamp c k' (StampType I N))

lemma legs :
    ∃ C : L → (T → D) → ℂ,
      (∀ l, Depends (P (part l)) (C l)) ∧
      (∀ e d, ∏ i, C (hit e i) d = p.tx c (g.addr e) (s.post P d) d) ∧
      (∀ l d, 1 / 2 ≤ ‖C l d‖) ∧
      (∀ l d, ‖C l d‖ ≤ (N : ℝ) ^ wires (Fintype.card I)) := by
  obtain ⟨u, ud, sum⟩ := phase_legs (N := N) g p.z
  let i0 := g.inhabited.some
  let r := fun (i : I) => if i = i0 then Panel.gain I N else 1
  let C := fun l d => r (part l) *
    (root (u l (s.read ∘ d)) * p.lamp c (part l) (s.pin P (part l) d).2 d)
  have nm (l) (d) : ‖C l d‖ = ‖r (part l)‖ := by simp [C, norm_root, p.lamp_norm]
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · intro l x y h
    have hu : u l (s.read ∘ x) = u l (s.read ∘ y) :=
      ud l _ _ fun t ht => congrArg s.read (h t ht)
    unfold C
    rw [hu, s.pin_dep _ x y h, p.lamp_dep _ _ _ x y h]
  · intro e d
    have rt (f : I → ZMod N) : ∏ i, root (f i) = root (∑ i, f i) := by
      generalize (univ : Finset I) = v
      induction v using Finset.induction_on with
      | empty => simp [root_zero]
      | @insert i v h ih => rw [prod_insert h, sum_insert h, ih, root_add]
    have gain : ∏ i, r i = Panel.gain I N := by simp [r]
    simp only [C, g.belongs]
    rw [prod_mul_distrib, prod_mul_distrib, rt, sum, gain]
    rfl
  · intro l d
    rw [nm]
    unfold r
    split
    · simp only [Panel.gain, norm_div, Complex.norm_natCast, Complex.norm_ofNat]
      gcongr
      exact_mod_cast Fintype.card_pos
    · norm_num
  · intro l d
    rw [nm]
    unfold r
    split
    · simp only [Panel.gain, norm_div, Complex.norm_natCast, Complex.norm_ofNat]
      refine (half_le_self (by positivity)).trans ?_
      exact_mod_cast card_guess_le
    · rw [norm_one]
      exact one_le_pow₀ (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))

structure Rig {J : Type} (g : Geometry P part hit) (c : Code m D) (k k' N : ℕ) [NeZero N]
    (w : E → (I → J) → (T → D) → ℂ) where
  p : Panel P m k N
  s : Stamp c k' (StampType I N)
  C : L → (T → D) → ℂ
  up : J → ZMod N
  dn : ZMod N → J
  good : Good N
  size : Fintype.card I * k + k ≤ k'
  dep : ∀ l, Depends (P (part l)) (C l)
  prod : ∀ e d, ∏ i, C (hit e i) d = p.tx c (g.addr e) (s.post P d) d
  lo : ∀ l d, 1 / 2 ≤ ‖C l d‖
  hi : ∀ l d, ‖C l d‖ ≤ (N : ℝ) ^ wires (Fintype.card I)
  du : LeftInverse dn up
  valid : ∀ e j, (p.table (g.addr e) (up ∘ j)).eval c = w e j
  invalid : ∀ e j, up ∘ dn ∘ j ≠ j → ∀ d, (p.table (g.addr e) j).eval c d = 0

namespace Rig
variable {g} {J : Type} {w : E → (I → J) → (T → D) → ℂ}
  (r : Rig g c k k' N w)

def σ (d : T → D) (i : I) : J := r.dn (r.s.pin P i d).1

def yesPin (i : I) (d : T → D) := (r.up (r.σ d i), 0) = r.s.pin P i d

def own (i : I) (d : T → D) := ∏ t, if r.p.keeper 0 t = i then r.s.μ (d t) else 1

def rest (i : I) (d : T → D) := ∏ t, if P i t ∧ r.p.keeper 0 t ≠ i then r.s.μ (d t) else 1

def a (l : L) (d : T → D) := r.C l d * r.own (part l) d

def b (l : L) (d : T → D) := ((r.C l d)⁻¹ * r.rest (part l) d) *
  ((Fintype.card (Mine I N) : ℂ) * ind (r.yesPin (part l) d))

lemma pin_test (i : I) (d : T → D) (j : J) :
    ind (r.yesPin i d) * ind (j = r.σ d i) =
    ind ((r.up j, 0) = r.s.pin P i d) := by
  rw [← ind_and]
  congr 1
  refine propext ⟨?_, ?_⟩
  · rintro ⟨h, rfl⟩; exact h
  · intro e
    have h : r.σ d i = j := by unfold σ; rw [← e]; exact r.du j
    exact ⟨by unfold yesPin; rw [h, e], h.symm⟩

lemma keeper (t : T) (i : I) (h : r.p.keeper 0 t = i) : P i t := h ▸ r.p.sees 0 t

lemma σ_dep (i : I) : Depends (P i) (r.σ · i) := by
  intro x y h
  simp only [σ, r.s.pin_dep i x y h]

lemma a_dep (l : L) : Depends (P (part l)) (r.a l) := by
  intro x y h
  unfold a own
  rw [r.dep l x y h]
  congr 1
  apply prod_congr rfl
  intro t _
  split
  · rename_i k; rw [h t (r.keeper _ _ k)]
  · rfl

lemma rest_dep (i : I) : Depends (P i) (r.rest i) := by
  intro x y h
  apply prod_congr rfl
  intro t _
  split
  · rename_i k; rw [h t k.1]
  · rfl

lemma b_dep (l : L) : Depends (P (part l)) (r.b l) := by
  intro x y h
  simp only [b, yesPin, σ, r.dep l x y h, r.rest_dep _ x y h, r.s.pin_dep _ x y h]

lemma bound_a (l : L) (d) : ‖r.a l d‖ ≤ 2 * (N : ℝ) ^ wires (Fintype.card I) := by
  rw [a, norm_mul]
  have ho : ‖r.own (part l) d‖ ≤ 1 := by
    rw [own, norm_prod]
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) ?_
    intro t _
    split <;> [exact r.s.bound _; simp]
  rw [mul_comm 2]
  exact mul_le_mul (r.hi _ _) (ho.trans (by norm_num)) (norm_nonneg _) (by positivity)

lemma pos (l : L) (d) : 0 < ‖r.C l d‖ := lt_of_lt_of_le (by norm_num) (r.lo _ _)

lemma bound_b (l : L) (d) : ‖r.b l d‖ ≤ 2 * (N : ℝ) ^ wires (Fintype.card I) := by
  have ho : ‖r.rest (part l) d‖ ≤ 1 := by
    rw [rest, norm_prod]
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) ?_
    intro t _
    split <;> [exact r.s.bound _; simp]
  simp only [b, norm_mul, norm_inv, Complex.norm_natCast]
  apply mul_le_mul
  · refine (mul_le_of_le_one_right (by positivity) ho).trans ?_
    simpa using one_div_le_one_div_of_le (by norm_num) (r.lo l d)
  · refine (mul_le_of_le_one_right (by positivity) (by unfold ind; split <;> simp)).trans ?_
    exact_mod_cast card_mine_le (part l)
  · positivity
  · norm_num

lemma visible (i : I) (d) :
    r.own i d * r.rest i d = ∏ t ∈ univ.filter (P i), r.s.μ (d t) := by
  rw [own, rest, ← prod_mul_distrib, prod_filter]
  apply prod_congr rfl
  intro t _
  by_cases h : r.p.keeper 0 t = i
  · simp [h, r.keeper _ _ h]
  · simp [h]

lemma others (i : I) (d) :
    ∏ j ∈ univ.erase i, r.own j d =
    r.rest i d * ∏ t ∈ univ.filter (fun t => ¬P i t), r.s.μ (d t) := by
  unfold own
  rw [prod_comm, rest, prod_filter, ← prod_mul_distrib]
  apply prod_congr rfl
  intro t _
  rw [prod_ite_eq]
  by_cases h : r.p.keeper 0 t = i
  · simp [h, r.keeper _ _ h]
  · by_cases k : P i t <;> simp [h, k]

variable [DecidableEq T]

lemma trace₁ (l : L) (j : J) (f : (T → D) → ℂ) (hf : Low c k' f) :
    ∑ d, ind (Visible (P (part l)) d) *
      (r.a l d * r.b l d * (ind (j = r.σ d (part l)) * f d))
    = f 0 := by
  refine Eq.trans ?_ (r.s.trace_law _ (g.sees (part l)) (r.up j, 0) _ hf)
  apply sum_congr rfl
  intro d _
  rw [a, b, ← r.visible, ← r.pin_test]
  rw [← mul_assoc (r.C l d * _), mul_mul_mul_comm (r.C l d),
    mul_inv_cancel₀ (norm_pos_iff.mp (r.pos l d)), one_mul]
  simp only [mul_assoc, Visible]

omit [DecidableEq T] in
lemma factor (e : E) (i : I) (d) :
    ∏ j ∈ univ.erase i, r.a (hit e j) d =
    ((r.C (hit e i) d)⁻¹ * r.rest i d) *
      ((∏ t ∈ univ.filter (fun t => ¬P i t), r.s.μ (d t)) *
      r.p.tx c (g.addr e) (r.s.post P d) d) := by
  simp only [a, g.belongs]
  have h : ∏ j ∈ univ.erase i, r.C (hit e j) d =
      (r.C (hit e i) d)⁻¹ * r.p.tx c (g.addr e) (r.s.post P d) d := by
    rw [← r.prod, ← mul_prod_erase univ _ (mem_univ i)]
    rw [inv_mul_cancel_left₀ (norm_pos_iff.mp (r.pos _ _))]
  rw [prod_mul_distrib, r.others, h]
  ac_rfl

lemma missing₁ (e : E) (i : I) (y : T → D) (hy : Visible (P i) y) (j : I → J)
    (f : (T → D) → ℂ) (hf : Low c k f) :
    ∑ d, ind (Agree (P i) d y) *
      ((∏ i' ∈ univ.erase i, r.a (hit e i') d) * (ind (j = r.σ d) * f d)) =
    r.b (hit e i) y * (ind (j i = r.σ y i) * (w e j y * f y)) := by
  have mix_eq : mix (P i) y 0 = y := by
    funext t
    rw [mix]
    split
    · rfl
    · exact (hy t ‹_›).symm
  let F := fun (z : ListID I N) d => ind (j = r.dn ∘ z) * f d
  have h := r.s.omit_law r.p r.good r.size i (g.proper i) (g.sep i) (g.addr e) y F
    (fun _ => hf.scale _)
  rw [mix_eq, sum_eq_single (r.up ∘ j)] at h
  · have du : j = r.dn ∘ r.up ∘ j := funext fun _ => (r.du _).symm
    have ev : F (r.up ∘ j) y = f y := by dsimp only [F]; rw [yes du, one_mul]
    rw [r.valid, ev, comp_apply, ← r.pin_test] at h
    refine Eq.trans ?_ ((congrArg (((r.C (hit e i) y)⁻¹ * r.rest i y) * ·) h).trans ?_)
    · rw [mul_sum]
      apply sum_congr rfl
      intro d _
      rw [mul_assoc (ind _) (∏ _ ∈ _, _) (r.p.tx _ _ _ _ * _),
        mul_left_comm (_ * r.rest i y) (ind _)]
      apply ind_congr
      intro hd
      have he := r.dep (hit e i) d y (by rw [g.belongs e i]; exact hd)
      rw [r.factor, he, r.rest_dep _ _ _ hd]
      simp only [mul_assoc]
      rfl
    · rw [b, g.belongs]
      ac_rfl
  · intro z _ hz
    by_cases v : j = r.dn ∘ z
    · rw [r.invalid, zero_mul]
      rwa [← v, ne_comm]
    · simp [F, no v]
  · simp

omit [Fintype I] [DecidableEq I] in
lemma split_sum (p : T → Prop) (f : (T → D) → ℂ) :
    ∑ d, f d = ∑ y, ind (Visible p y) * ∑ d, ind (Agree p d y) * f d := by
  simp only [mul_sum, ← mul_assoc, ← ind_and]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  have iff (y) : (Visible p y ∧ Agree p d y) ↔ mix p d 0 = y := by
    constructor
    · rintro ⟨h, g⟩
      funext t
      unfold mix
      split
      · exact g t ‹_›
      · exact (h t ‹_›).symm
    · rintro rfl
      exact ⟨fun t ht => ite_eq_right ht, fun t ht => (ite_eq_left ht).symm⟩
  simp_rw [iff]
  exact (sum_ind' _ (fun _ => f d)).symm

lemma full₁ (e : E) (j : I → J) (f : (T → D) → ℂ) (hf : Low c k f) :
    ∑ d, (∏ i, r.a (hit e i) d) * (ind (j = r.σ d) * f d) = w e j 0 * f 0 := by
  let i := g.inhabited.some
  have hw : Low c k (w e j) := r.valid e j ▸ Sheet.spectrum _ c
  have hs : k + k ≤ k' :=
    (Nat.add_le_add_right (Nat.le_mul_of_pos_left k (Fintype.card_pos_iff.mpr ⟨i⟩)) _).trans r.size
  have h := r.trace₁ (hit e i) (j i) _ ((hw.mul hf).mono hs)
  simp only [g.belongs] at h
  rw [← h, split_sum (P i)]
  refine sum_congr rfl fun y _ => ind_congr fun hy => ?_
  rw [mul_assoc (r.a _ _), ← r.missing₁ e i y hy j f hf, mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_left_comm (r.a _ _)]
  apply ind_congr
  intro hd
  rw [← mul_prod_erase univ _ (mem_univ i), mul_assoc]
  rw [r.a_dep (hit e i) d y (by rw [g.belongs e i]; exact hd)]

end Rig

variable {J : Type} [Fintype J] [DecidableEq T]

structure Attempt (I T E L J D : Type) where
  w : E → (I → J) → (T → D) → ℂ
  a : L → (T → D) → ℂ
  b : L → (T → D) → ℂ
  σ : (T → D) → I → J

structure Solves (P : I → T → Prop) (part : L → I) (hit : E → I → L)
    (c : Code m D) (k N : ℕ) (W : E → (I → J) → (T → D) → ℂ)
    (r : Attempt I T E L J D) : Prop where
  approx : ∀ e j d, ‖r.w e j d - c.proj k (W e j) d‖ ≤ loss N k
  bound_a : ∀ l d, ‖r.a l d‖ ≤ 2 * (N : ℝ) ^ wires (Fintype.card I)
  bound_b : ∀ l d, ‖r.b l d‖ ≤ 2 * (N : ℝ) ^ wires (Fintype.card I)
  a_dep : ∀ l, Depends (P (part l)) (r.a l)
  b_dep : ∀ l, Depends (P (part l)) (r.b l)
  σ_dep : ∀ i, Depends (P i) (r.σ · i)
  full (e) (f : (I → J) → (T → D) → ℂ) (hf : ∀ j, Low c k (f j)) :
    ∑ d, (∏ i, r.a (hit e i) d) * f (r.σ d) d = ∑ j, r.w e j 0 * f j 0
  missing (e i y) (hy : Visible (P i) y) (f : (I → J) → (T → D) → ℂ) (hf : ∀ j, Low c k (f j)) :
    ∑ d, ind (Agree (P i) d y) *
      ((∏ i' ∈ univ.erase i, r.a (hit e i') d) * f (r.σ d) d) =
    r.b (hit e i) y * ∑ j, ind (j i = r.σ y i) * (r.w e j y * f j y)
  trace (l) (f : J → (T → D) → ℂ) (hf : ∀ j, Low c k (f j)) :
    ∑ d, ind (Visible (P (part l)) d) *
      (r.a l d * r.b l d * f (r.σ d (part l)) d)
    = ∑ j, f j 0

lemma Rig.solves {g} {w W : E → (I → J) → (T → D) → ℂ}
    (r : Rig (P := P) (part := part) (hit := hit) g c k k' N w)
    (ha : ∀ e j d, ‖w e j d - c.proj k (W e j) d‖ ≤ loss N k) :
    ∃ u, Solves P part hit c k N W u := by
  refine ⟨⟨w, r.a, r.b, r.σ⟩, ha, r.bound_a, r.bound_b, r.a_dep, r.b_dep, r.σ_dep, ?_, ?_, ?_⟩
  · intro e f hf
    dsimp only
    simp_rw [← fun j => r.full₁ e j (f j) (hf j)]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← mul_sum, sum_ind _ (f · d)]
  · intro e i y hy f hf
    dsimp only
    rw [mul_sum]
    simp_rw [← fun j => r.missing₁ e i y hy j (f j) (hf j)]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← mul_sum, ← mul_sum, sum_ind _ (f · d)]
  · intro l f hf
    dsimp only
    have hs : k ≤ k' := (Nat.le_add_left _ _).trans r.size
    simp_rw [← fun j => r.trace₁ l j (f j) ((hf j).mono hs)]
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [← mul_sum, ← mul_sum, sum_ind _ (f · d)]

structure Capacity (g : Geometry P part hit) (m k N : ℕ) : Prop where
  eq : ∃ r : ℕ, N = 2 ^ r
  four : 4 ∣ N
  addr : Injective (fun e => (g.addr e : ZMod N))
  budget : 2 * 4 ^ k ≤ N
  rows : ((m + 3) ^ k) ^ Fintype.card T ≤ N
  room :
    let K := Fintype.card I * k + k
    N ^ wires (Fintype.card I) * (m + 3) ^ K * (m + 3) ^ K < 2 ^ m

omit [NeZero N] in
theorem realize [Nonempty J] (c : Code m D) (cap : Capacity g m k N)
    (size : Fintype.card J ≤ N)
    (W : E → (I → J) → (T → D) → ℂ) (hw : ∀ e j d, ‖W e j d‖ ≤ N) :
    ∃ r, Solves P part hit c k N W r := by
  obtain ⟨n, en⟩ := cap.eq
  have : NeZero N := ⟨by rw [en]; positivity⟩
  let k' := Fintype.card I * k + k
  obtain ⟨s⟩ := mkStamp c k' (StampType I N) (n * wires (Fintype.card I))
    (by rw [pow_mul, ← en, card_stamp]) (by rw [pow_mul, ← en]; exact cap.room)
  obtain ⟨u⟩ : Nonempty (J ↪ ZMod N) := Embedding.nonempty_of_card_le (by rwa [ZMod.card])
  let v := invFun u
  have vu : LeftInverse v u := leftInverse_invFun u.injective
  let addr := fun e => (g.addr e : ZMod N)
  let w := extend addr W (fun _ _ _ => 0)
  let F := fun z (j : ListID I N) => if u ∘ v ∘ j = j then w z (v ∘ j) else fun _ => 0
  have bound (z j d) : ‖F z j d‖ ≤ N := by
    unfold F w extend
    split
    · split
      · exact hw _ _ _
      · simp
    · simp
  choose q approx invalid using fun z j =>
    table c cap.four cap.budget cap.rows (F z j) (bound z j)
  let p : Panel P m k N := ⟨g.zone.some, q⟩
  obtain ⟨C, dC, prod, lo, hi⟩ := legs g p s
  let w' := fun e j => (q (addr e) (u ∘ j)).eval c
  have inv (e j) (h : u ∘ v ∘ j ≠ j) := invalid (addr e) j (by simp [F, h])
  let r : Rig g c k k' N w' :=
    ⟨p, s, C, u, v, ⟨cap.four, cap.eq⟩, le_rfl, dC, prod, lo, hi, vu, fun _ _ => rfl, inv⟩
  apply r.solves
  intro e j d
  have he : F (addr e) (u ∘ j) = W e j := by
    have hj : v ∘ u ∘ j = j := funext fun _ => vu _
    unfold F
    rw [hj, ite_eq_left rfl]
    exact congrFun (cap.addr.extend_apply W _ e) j
  rw [← he]
  exact approx _ _ _

instance {I T E L J D : Type} [Nonempty J] : Nonempty (Attempt I T E L J D) :=
  ⟨⟨0, 0, 0, fun _ _ => Classical.ofNonempty⟩⟩

end Raw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Signs
