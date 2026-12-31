module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Multiset.OrderedMonoid

/-!
# The danger lemma, certificate version (Ck6)

This file is the *combinatorial* part of the proof. We work in coarse
exponents, multiplied by 1000 throughout:

* frequencies: `1000 log |k| / L`
* costs: `1000 ν / S`

Both taken to standard part. All the dangerous tests, even with their
fine slacks, are closed inequalities on this scale, and every nontrivial
leaf of an interaction has strictly positive cost.

We don't need explicit trees. At each high-frequency output of a local
operation we maintain a certificate: a multiset of *atoms* accounting
for the covector and at most the cost. Atoms are leaves or outputs of
propagations. A certificate is thus a single event in Ck6.3. Crucially,
the conclusions we'll want when following a branch through a propagation
are encoded in the atom invariant. This allows an induction using just
events and costs. The invariant has:

* two price ranges forcing a forward pin license, one with higher
  accuracy for the cheapest atoms;
* an exclusion: an atom alone targeting horizon or pin can't underpay.

Colors on certificates track possible contributions from the reserved
quartic interactions; see `Tracks`. `Rules` collects the geometric inputs,
including the passage-to-limiting-planes step of Ck6.4.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Event

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped RealArith

open Multiset

inductive Bank
  | logic
  | write

def Bank.price : Bank → ℝ
  | .logic => 244
  | .write => 250

abbrev Slot := Multiset (Fin 4)
abbrev Color := Bool → Slot
def full : Slot := Finset.univ.val
lemma full_card : full.card = 4 := Fintype.card_fin 4

/-- Data at a spacetime point. K models covectors through frequency exponent
1000, modulo errors through exponent 430. Fast / Slow are forward pin licenses
at given pin voltage, with kicks of cost .30/.20 respectively. A target v
means backward license at pin voltage v, or horizon target with v = 1000.
We use targets on characteristic covectors of frequency exponent ≥ 488 only.
`marked` means we're well within a terminal clamp plateau of the indicated
bank (and signed pattern, `true` for ++--), with arm given by `arm`.
Similarly `output` is for the final logic clamp;
`ell` is for the localized elliptic inverse plateau. -/
structure Scene (K : Type*) where
  freq : K → ℝ
  char : K → Prop
  fast : K → ℝ → Prop
  slow : K → ℝ → Prop
  target : K → ℝ → Prop
  marked : Bank → Bool → K → Prop
  arm : Bank → K → Fin 4
  output : Bool → K → Prop
  ell : K → Prop

variable {K : Type*} [AddCommGroup K]

structure Lined (s : Scene K) (b : Bank) (u : Bool) (X : Multiset K) : Prop where
  marked : ∀ p ∈ X, s.marked b u p
  labels : X.map (s.arm b) ≤ full
  ell : ∀ Y ≤ X, 2 ≤ Y.card → Y.card ≤ 3 → s.ell Y.sum

/-- A direction with an accurate enough forward license from a pin cheaper
than the target (giving graph separation). -/
def Qualified (s : Scene K) (p : K) (r v : ℝ) : Prop :=
  ∃ a, a < v ∧ a ≤ 512 ∧ s.slow p a ∧ (r < 976 → s.fast p a)

structure Rules (s : Scene K) : Prop where
  upper (k) : s.freq k ≤ 1000
  lower {k} : k ≠ 0 → 430 < s.freq k
  at_zero : s.freq 0 = 430
  triangle (k p) : s.freq (k + p) ≤ max (s.freq k) (s.freq p)
  targeting {k v} : s.target k v → 488 ≤ s.freq k
  ordered {p a v} : s.freq p = 1000 → s.fast p a → s.target p v → v ≤ a
  slow {p a} : s.freq p = 1000 → s.fast p a → s.slow p a
  -- Squared-difference estimates Ck6.3; attach a small kick
  aim {k p q v} : s.target k v → s.char p → (s.char q ∨ q = 0) →
    s.freq k ≤ s.freq p → s.freq (k - (p + q)) ≤ s.freq k - 20 → s.target p v
  align {p q a} : s.char (p + q) → s.char p → s.char q →
    948 ≤ s.freq (p + q) → s.freq p = 1000 → s.fast p a → s.slow (p + q) a
  -- Incidence exclusion Ck6.4
  incidence {X : Multiset K} {v} :
    s.target X.sum v → 732 ≤ s.freq X.sum → X.card ≤ 4 →
    (∀ p ∈ X, s.char p ∧ s.freq X.sum - 20 < s.freq p ∧ Qualified s p (s.freq X.sum) v) →
    X.card = 4 ∧ ∃ b : Bank, v ≤ 4 * b.price ∧
      (∀ p ∈ X, ∀ a, s.slow p a → b.price ≤ a) ∧
      (s.freq X.sum = 1000 → (∀ p ∈ X, s.freq p = 1000) →
        ∃ u, Lined s b u X ∧ (b = .logic → s.output u X.sum))

/-- Propagation from (s, k) to (t, p), at same degree (a G₀ string). -/
structure Shift (s t : Scene K) (k p : K) : Prop where
  start : s.char k
  stop : t.char p
  freq : t.freq p = s.freq k
  fast : s.freq k = 1000 → ∀ a, s.fast k a → t.fast p a
  slow : 948 ≤ s.freq k → ∀ a, s.slow k a → t.slow p a
  target : ∀ v, t.target p v → s.target k v

/-! ## Certificates -/

structure Atom (s : Scene K) where
  k : K
  w : ℝ
  pin : Bool
  high : k ≠ 0
  floor : 244 ≤ w
  sub : w < s.freq k → s.char k
  cheap : w < 488 → w < s.freq k →
    s.freq k = 1000 ∧ ∃ a ≤ w, s.fast k a ∧ (a = w → pin)
  medium : w ≤ 512 → 948 ≤ s.freq k → ∃ a ≤ w, s.slow k a
  fair : ∀ v, s.target k v → min (s.freq k) v ≤ w

variable {s t : Scene K} {k p : K} {w v : ℝ} {A B : Multiset (Atom s)} {b : Bank} {u : Bool}

def tones (A : Multiset (Atom s)) := A.map Atom.k
def tag (b : Bank) (A : Multiset (Atom s)) := (tones A).map (s.arm b)
def cost (A : Multiset (Atom s)) := (A.map Atom.w).sum
def Clean (b : Bank) (u : Bool) (A : Multiset (Atom s)) :=
  Lined s b u (tones A) ∧ (∀ x ∈ A, x.pin)

structure Cert (k : K) (w : ℝ) (src : Prop) (A : Multiset (Atom s)) : Prop where
  high : k ≠ 0
  sum : (tones A).sum = k
  pay : cost A ≤ w
  nontrivial : src → cost A = w → 2 ≤ A.card

/-- The certificate invariant for a packet in a term of color c.
There is no requirement to realize an interaction for each formal color!
The invariant is one-sided: there is a certificate accounting for the packet,
and *if* the certificate is tight-cost, altogether clean and of relevant size,
its arm labels must give the color for its sign.

For nonlinear source terms (src), we track through size 4 and require
nontrivial certificates. For fields, we track through size 3 only:
that's sufficient as they must enter another product. -/
def Tracks (s : Scene K) (b : Bank) (src : Prop) (c : Color) (k : K) (w : ℝ) : Prop :=
  ∃ A : Multiset (Atom s), Cert k w src A ∧
    (∀ {u}, cost A = w → Clean b u A → (src ∨ A.card ≤ 3) → tag b A = c u)

@[simp] lemma tones_card : (tones A).card = A.card := card_map _ _
lemma tones_add : tones (A + B) = tones A + tones B := Multiset.map_add _ _ _
lemma tag_card : (tag b A).card = A.card := (card_map _ _).trans tones_card
lemma tag_add : tag b (A + B) = tag b A + tag b B := by
  rw [tag, tones_add]; exact Multiset.map_add _ _ _
lemma cost_add : cost (A + B) = cost A + cost B := by rw [cost, Multiset.map_add, sum_add]; rfl

variable {src : Prop}

lemma Cert.pos (h : Cert k w src A) : 0 < A.card := card_pos.mpr fun he => h.high (by
  rw [← h.sum, he]; simp [tones])

lemma cost_reserve (r : ℝ) (h : ∀ x ∈ A, r ≤ x.w) {x : Atom s} (hx : x ∈ A) :
    r * A.card + x.w - r ≤ cost A := by
  obtain ⟨Y, rfl⟩ := exists_cons_of_mem hx
  have u : (Y.map Atom.w).card • r ≤ (Y.map Atom.w).sum := card_nsmul_le_sum (by
    intro _ hm
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hm
    exact h z (mem_cons_of_mem hz))
  rw [card_map, nsmul_eq_mul] at u
  rw [card_cons, Nat.cast_add, Nat.cast_one, cost, map_cons, sum_cons]
  rarith [u]

lemma Cert.reserve (h : Cert k w src A) {x} (hx : x ∈ A) :
    244 * A.card + x.w - 244 ≤ w := (cost_reserve _ (fun z _ => z.floor) hx).trans h.pay

lemma Cert.floor (h : Cert k w src A) : 244 * (A.card : ℝ) ≤ w := by
  obtain ⟨x, hx⟩ := exists_mem_of_ne_zero (card_pos.mp h.pos)
  rarith [h.reserve hx, x.floor]

lemma Cert.single (h : Cert k w True A) (hc : A.card ≤ 1) :
    ∃ x : Atom s, x.k = k ∧ x.w < w := by
  obtain ⟨x, rfl⟩ := card_eq_one.mp (hc.antisymm h.pos)
  refine ⟨x, by simpa [tones] using h.sum, ?_⟩
  simpa [cost] using h.pay.lt_of_ne (fun he => by simpa using h.nontrivial trivial he)

lemma Clean.sub (h : Clean b u A) (hBA : B ≤ A) : Clean b u B :=
  let ht : tones B ≤ tones A := map_le_map hBA
  ⟨⟨fun p hp => h.1.marked p (mem_of_le ht hp),
    (map_le_map ht).trans h.1.labels, fun Y hY => h.1.ell Y (hY.trans ht)⟩,
    fun x hx => h.2 x (mem_of_le hBA hx)⟩

lemma Clean.card (h : Clean b u A) : A.card ≤ 4 := by
  rw [← tag_card (b := b)]
  exact (card_mono h.1.labels).trans full_card.le

/-! ## The branch event -/

/-- An atom evidently costs at least 244. If its cost is small enough it must
come from a pin. -/
lemma Atom.fromPin (x : Atom s) (r : Rules s) (l : x.w ≤ 430) :
    s.char x.k ∧ s.freq x.k = 1000 ∧ ∃ a ≤ x.w, s.fast x.k a ∧ (a = x.w → x.pin) :=
  let e := l.trans_lt (r.lower x.high)
  ⟨x.sub e, x.cheap (by rarith [l]) e⟩

lemma Cert.branch (r : Rules s) (h : Cert k w True A) (tgt : s.target k v)
    (wr : w ≤ s.freq k) (wv : w ≤ v) :
    3 ≤ A.card ∧ ∀ x ∈ A, s.freq k - 20 < s.freq x.k := by
  have many : 2 ≤ A.card := by
    by_contra! one
    obtain ⟨x, rfl, sm⟩ := h.single (by omega)
    exact sm.not_ge ((le_min wr wv).trans (x.fair v tgt))
  have pay (x) (hx : x ∈ A) : x.w ≤ w - 244 := by
    rarith [h.reserve hx, show (2 : ℝ) ≤ A.card by exact_mod_cast many]
  -- Exclude two (or two plus a soft error): attach target to the larger.
  have no_pair {e} {X : Multiset (Atom s)} (he : s.freq e ≤ s.freq k - 20)
      (sub : X ≤ A) (two : X.card = 2) (eq : e + (tones X).sum = k) : False := by
    have big : s.freq k ≤ s.freq (tones X).sum := by
      rcases le_max_iff.mp (r.triangle e (tones X).sum) with bad | ok
      · rw [eq] at bad
        rarith [he, bad]
      simpa only [eq] using ok
    obtain ⟨x, y, rep, bigX⟩ : ∃ x y, X = {x, y} ∧ s.freq k ≤ s.freq x.k := by
      obtain ⟨x, y, rfl⟩ := card_eq_two.mp two
      simp [tones] at big
      rcases le_max_iff.mp (big.trans (r.triangle ..)) with g | g
      · exact ⟨_, _, rfl, g⟩
      · exact ⟨_, _, pair_comm x y, g⟩
    subst X
    simp [tones] at eq
    have px := pay x (mem_of_le sub (by simp))
    have py := pay y (mem_of_le sub (by simp))
    have cx := x.sub (by rarith [px, wr, bigX])
    have hit : s.target x.k v := by
      rcases lt_or_ge (s.freq k - 20) (s.freq y.k) with hard | soft
      · refine r.aim tgt cx (.inl (y.sub (by rarith [py, wr, hard]))) bigX ?_
        rwa [show k - (x.k + y.k) = e from sub_eq_iff_eq_add.mpr eq.symm]
      · refine r.aim tgt cx (.inr rfl) bigX ?_
        have id : k - (x.k + 0) = e + y.k := by
          rw [add_zero, ← eq, add_comm x.k, ← add_assoc, add_sub_cancel_right]
        rw [id]
        exact (r.triangle ..).trans (max_le he soft)
    rarith [px, (le_min (wr.trans bigX) wv).trans (x.fair _ hit)]
  have three : 3 ≤ A.card := by
    by_contra! few
    exact no_pair (e := 0) (by rarith [r.at_zero, r.targeting tgt]) le_rfl (by omega)
      (by rw [zero_add, h.sum])
  refine ⟨three, ?_⟩
  intro x hx
  rcases three.eq_or_lt with few | four
  · by_contra! soft
    obtain ⟨Y, rfl⟩ := exists_cons_of_mem hx
    rw [card_cons] at few
    exact no_pair soft (le_cons_self ..) (by omega) (by simpa [tones] using h.sum)
  have cnt : (4 : ℝ) ≤ A.card := by exact_mod_cast (show 4 ≤ A.card from four)
  have low : x.w ≤ 430 := by rarith [h.reserve hx, cnt, wr, r.upper k]
  rarith [(x.fromPin r low).2.1, r.upper k]

lemma Cert.danger (r : Rules s) (h : Cert k w True A) (tgt : s.target k v)
    (wr : w ≤ s.freq k) (wv : w ≤ v) :
    w = v ∧ cost A = w ∧ A.card = 4 ∧
    ∃ b : Bank, v = 4 * b.price ∧
      (s.freq k = 1000 → ∃ u, Clean b u A ∧ (b = .logic → s.output u k)) := by
  obtain ⟨three, hard⟩ := h.branch r tgt wr wv
  have cnt : (3 : ℝ) ≤ A.card := by exact_mod_cast three
  have lower : 732 ≤ s.freq k := by rarith [wr, h.floor, cnt]
  have upper := r.upper k
  have top : A.card ≤ 4 := by
    have : A.card < 5 := by
      exact_mod_cast (show (A.card : ℝ) < 5 by rarith [h.floor, wr, upper])
    omega
  -- Cheap if r < .976; otherwise the medium (slower) license suffices
  have inputs : ∀ p ∈ tones A,
      s.char p ∧ s.freq k - 20 < s.freq p ∧ Qualified s p (s.freq k) v := by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hp
    have hi := hard x hx
    have sm : x.w ≤ w - 488 := by rarith [h.reserve hx, cnt]
    have gap : x.w < s.freq x.k := by rarith [sm, hi, wr]
    have budget : x.w ≤ 512 := by rarith [sm, wr, upper]
    have separated : x.w < v := by rarith [sm, wv]
    refine ⟨x.sub gap, hi, ?_⟩
    rcases lt_or_ge (s.freq k) 976 with fast | high
    · obtain ⟨hz, a, ax, fast', _⟩ := x.cheap (by rarith [sm, fast, wr]) gap
      exact ⟨a, ax.trans_lt separated, ax.trans budget, r.slow hz fast', fun _ => fast'⟩
    obtain ⟨a, ax, lic⟩ := x.medium budget (by rarith [hi, high])
    exact ⟨a, ax.trans_lt separated, ax.trans budget, lic, fun g => False.elim (high.not_gt g)⟩
  have inc := r.incidence (X := tones A) (v := v)
  rw [h.sum, tones_card] at inc
  obtain ⟨four, b, ex, license, res⟩ := inc tgt lower top inputs
  have n : (A.card : ℝ) = 4 := by exact_mod_cast four
  -- With four inputs the budget is tight. Each atom pays a terminal price;
  -- equality forces the atom to be a pin (not a propagation).
  have atoms (x) (hx : x ∈ A) :
      b.price ≤ x.w ∧ s.freq x.k = 1000 ∧ (x.w ≤ b.price → x.pin) := by
    obtain ⟨_, hz, a, ax, fast, pin⟩ := x.fromPin r (by rarith [h.reserve hx, n, wr, upper])
    have base := license x.k (mem_map.mpr ⟨_, hx, rfl⟩) a (r.slow hz fast)
    exact ⟨base.trans ax, hz, fun eq => pin (ax.antisymm (eq.trans base))⟩
  have paid (x) (hx : x ∈ A) : 4 * b.price ≤ cost A ∧ x.pin := by
    have m := cost_reserve _ (fun y hy => (atoms y hy).1) hx
    rw [n] at m
    obtain ⟨base, _, pin⟩ := atoms x hx
    exact ⟨by rarith [m, base], pin (by rarith [m, h.pay, wv, ex])⟩
  obtain ⟨x, hx⟩ := exists_mem_of_ne_zero (card_pos.mp h.pos)
  have bound := (paid x hx).1
  have vd := ex.trans bound
  refine ⟨wv.antisymm (vd.trans h.pay), h.pay.antisymm (wv.trans vd), four, b,
    ex.antisymm ((bound.trans h.pay).trans wv), fun hi => ?_⟩
  obtain ⟨u, line, out⟩ := res hi (by
    rintro p hp
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hp
    exact (atoms z hz).2.1)
  exact ⟨u, ⟨line, fun z hz => (paid z hz).2⟩, out⟩

lemma Cert.cheap (h : Cert k w True A) (lo : w < 488) (gap : w < s.freq k) :
    s.freq k = 1000 ∧ ∃ a < w, s.fast k a := by
  have : A.card < 2 := by exact_mod_cast (show (A.card : ℝ) < 2 by rarith [lo, h.floor])
  obtain ⟨x, rfl, lt⟩ := h.single (by omega)
  obtain ⟨hz, a, ax, fast, _⟩ := x.cheap (lt.trans lo) (lt.trans gap)
  exact ⟨hz, a, ax.trans_lt lt, fast⟩

lemma Cert.medium (r : Rules s) (h : Cert k w True A) (ch : s.char k)
    (sm : w ≤ 512) (hi : 948 ≤ s.freq k) :
    ∃ a ≤ w, s.slow k a := by
  by_cases one : A.card ≤ 1
  · obtain ⟨x, rfl, lt⟩ := h.single one
    obtain ⟨a, ax, lic⟩ := x.medium (lt.le.trans sm) hi
    exact ⟨a, ax.trans lt.le, lic⟩
  have : A.card < 3 := by exact_mod_cast (show (A.card : ℝ) < 3 by rarith [sm, h.floor])
  obtain ⟨x, y, rfl⟩ := card_eq_two.mp (by omega : A.card = 2)
  have sum := h.sum
  have pay := h.pay
  simp [tones, cost] at sum pay
  subst k
  obtain ⟨cx, hx, a, ax, fast, _⟩ := x.fromPin r (by rarith [pay, sm, y.floor])
  have cy := (y.fromPin r (by rarith [pay, sm, x.floor])).1
  exact ⟨a, by rarith [ax, pay, y.floor], r.align ch cx cy hi hx fast⟩

lemma Cert.fair (r : Rules s) (h : Cert k w True A) (tgt : s.target k v) :
    min (s.freq k) v ≤ w := by
  by_contra! lt
  obtain ⟨wr, wv⟩ := lt_min_iff.mp lt
  exact wv.ne (h.danger r tgt wr.le wv.le).1

/-! ## Tracking calculus -/

namespace Tracks

variable {c d : Color} {dst : Prop}

lemma red (r : Rules s) (h : Tracks s .write True c k w) (tgt : s.target k 1000)
    (miss : ∀ u, c u ≠ full) : s.freq k < w := by
  by_contra! wr
  obtain ⟨A, f, g⟩ := h
  obtain ⟨wt, cash, four, bank, eq, res⟩ := f.danger r tgt wr (wr.trans (r.upper k))
  cases bank with
  | logic =>
    change (1000 : ℝ) = 4 * 244 at eq
    rarith [eq]
  | write =>
    obtain ⟨u, clean, _⟩ := res (by rarith [wr, wt, r.upper k])
    apply miss u
    rw [← g cash clean (.inl trivial)]
    exact eq_of_le_of_card_le clean.1.labels (by rw [tag_card, full_card, four])

lemma amplified (r : Rules s) (h : Tracks s .logic True c k w) (tgt : s.target k v)
    (top : v ≤ 976) (hi : s.freq k = 1000) (miss : ∀ u, s.output u k → c u ≠ full) : v < w := by
  by_contra! wv
  obtain ⟨A, f, g⟩ := h
  obtain ⟨_, cash, four, bank, eq, res⟩ := f.danger r tgt (by rarith [wv, top, hi]) wv
  cases bank with
  | write =>
    change v = 4 * 250 at eq
    rarith [eq, top]
  | logic =>
    obtain ⟨u, clean, out⟩ := res hi
    apply miss u (out rfl)
    rw [← g cash clean (.inl trivial)]
    exact eq_of_le_of_card_le clean.1.labels (by rw [tag_card, full_card, four])

lemma reframe (h : Tracks s b src c k w) (mode : dst → src)
    (test : ∀ u, c u ≤ full → (dst ∨ (c u).card ≤ 3) → (src → 2 ≤ (c u).card) →
      (2 ≤ (c u).card → (c u).card ≤ 3 → s.ell k) → c u = d u) :
    Tracks s b dst d k w := by
  obtain ⟨A, f, g⟩ := h
  refine ⟨A, ⟨f.high, f.sum, f.pay, fun hd => f.nontrivial (mode hd)⟩, ?_⟩
  intro u cash clean few
  specialize test u
  rw [← g cash clean (few.imp_left mode), tag_card] at test
  refine test clean.1.labels few (fun hs => f.nontrivial hs cash) ?_
  rw [← f.sum, ← tones_card]
  exact clean.1.ell _ le_rfl

lemma weaken (h : Tracks s b src c k w) : Tracks s b False c k w :=
  h.reframe False.elim (by intros; rfl)

lemma slack (h : Tracks s b src c k w) (gap : w < v) : Tracks s b dst d k v := by
  obtain ⟨A, f, _⟩ := h
  have m := f.pay.trans_lt gap
  exact ⟨A, ⟨f.high, f.sum, m.le, fun _ e => False.elim (m.ne e)⟩, fun e => False.elim (m.ne e)⟩

lemma mono (h : Tracks s b src c k w) (gap : w ≤ v) : Tracks s b src c k v := by
  rcases gap.eq_or_lt with rfl | lt
  · exact h
  · exact h.slack lt

lemma add (h : Tracks s b src c k w) (h' : Tracks s b dst d p v) (hi : k + p ≠ 0) :
    Tracks s b True (c + d) (k + p) (w + v) := by
  obtain ⟨A, f, g⟩ := h
  obtain ⟨B, f', g'⟩ := h'
  have := f.pos
  have := f'.pos
  refine ⟨A + B, ⟨hi, ?_, ?_, ?_⟩, fun cash clean _ => ?_⟩
  · rw [tones_add, sum_add, f.sum, f'.sum]
  · rw [cost_add]
    exact add_le_add f.pay f'.pay
  · rw [card_add]; omega
  · have cnt := clean.card
    rw [card_add] at cnt
    rw [cost_add] at cash
    rw [Pi.add_apply, tag_add,
        g (by rarith [cash, f.pay, f'.pay]) (clean.sub le_self_add) (.inr (by omega)),
        g' (by rarith [cash, f.pay, f'.pay]) (clean.sub le_add_self) (.inr (by omega))]

lemma leaf (x : Atom s) (test : x.pin → ∀ u, s.marked b u x.k → {s.arm b x.k} = c u) :
    Tracks s b False c x.k x.w := by
  refine ⟨{x}, ⟨x.high, by simp [tones], by simp [cost], False.elim⟩, fun _ clean _ => ?_⟩
  simpa [tag, tones] using test (clean.2 x (by simp)) _ (clean.1.marked _ (by simp [tones]))

lemma natural (r : Rules s) (hi : k ≠ 0) (pay : s.freq k ≤ w) :
    Tracks s b False c k w := by
  refine leaf ⟨k, w, false, hi, ?_, ?_, ?_, ?_, ?_⟩ (by simp)
  · rarith [pay, r.lower hi]
  · exact fun lt => False.elim (pay.not_gt lt)
  · exact fun _ lt => False.elim (pay.not_gt lt)
  · intro lo freq
    exfalso
    rarith [pay, lo, freq]
  · exact fun _ _ => (min_le_left ..).trans pay

lemma pin (r : Rules s) (hi : k ≠ 0) (hz : s.freq k = 1000)
    (char : s.char k) (fast : s.fast k v)
    (base : 244 ≤ v) (pay : v ≤ w) (test : ∀ u, s.marked b u k → {s.arm b k} = c u) :
    Tracks s b False c k w :=
  leaf ⟨k, w, true, hi, base.trans pay,
    fun _ => char, fun _ _ => ⟨hz, v, pay, fast, fun _ => rfl⟩,
    fun _ _ => ⟨v, pay, r.slow hz fast⟩,
    fun _ tgt => (min_le_right ..).trans ((r.ordered hz fast tgt).trans pay)⟩
    (fun _ => test)

/-- Collapse a whole source event to one (non-pin) atom after a propagation. -/
lemma shift (r : Rules s) (h : Tracks s b True c k w) (hi : p ≠ 0)
    (e : Shift s t k p) : Tracks t b False d p w := by
  obtain ⟨A, f, _⟩ := h
  refine leaf ⟨p, w, false, hi, ?_, fun _ => e.stop, ?_, ?_, ?_⟩ (by simp)
  · have step : (1 : ℝ) ≤ A.card := by exact_mod_cast (show 1 ≤ A.card from f.pos)
    rarith [step, f.floor]
  · rw [e.freq]
    intro lo gap
    obtain ⟨hz, a, lt, lic⟩ := f.cheap lo gap
    exact ⟨hz, a, lt.le, e.fast hz a lic, fun eq => False.elim (lt.ne eq)⟩
  · rw [e.freq]
    intro lo hz
    obtain ⟨a, le, lic⟩ := f.medium r e.start lo hz
    exact ⟨a, le, e.slow hz a lic⟩
  · rw [e.freq]
    exact fun v tgt => f.fair r (e.target v tgt)

end Tracks

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Event
