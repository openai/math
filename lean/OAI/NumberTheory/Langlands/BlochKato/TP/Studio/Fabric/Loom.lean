module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bed
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Route

/-!
# Frame axioms for the forest mechanism

P9 Frame API. Implements strict versions of the hypotheses for SI's
forest restriction theorem. Work on infinitely many axes with inertia tests
counting finite and cofinite sets; explicit criteria for arbitrary bounds.

* `Aligned` gives unary CRT and inertia for the base complexes at each twist;
* `Relay` encodes an incidence used for transfer of poles;
* `Debit` is the scalar effect of a pair of relays (typically a payout on a child
  and an upper bound on cost on its parent);
* `Loom` includes alignment, access to debits with arbitrarily large payouts, and
  regularity of forests.
* The forest theorem takes a Loom and bounds cohomology for forests.
* Regularity can itself be deduced, using the extra structure of our construction.

Additional predicate `Boost` gives boosted inertia beside the axes touched by a forest;
not needed to apply the forest theorem.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric

variable {R : Type} [Ring R]

section

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]

/-- Propagation data. Modulo cut `c` we can divide the shift by `g` through
the shift by `p`, uniquely. -/
structure Relay (F : Fabric R D) (c p g : D) : Prop where
  monic : F.Monic {c} p
  guard : F.Guard {p, c} g

/-- Transfer shifts: criteria using a pair of relays whose guards satisfy CRT. -/
def Shuttle (F : Fabric R D) (c a b : D) : Prop :=
  ∃ p g q h, F.Relay c p g ∧ F.Relay c q h ∧ F.CRT g h ∧ a = g-p ∧ b = h-q

end

variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
  (F : Fabric R (Twist P S)) (t : Bed P S B)

/-- Unary CRT, same-axis disjoint pairs. -/
def Covered : Prop :=
  ∀ (i : ℕ) ⦃p q : P⦄, p ⊓ q = 0 → F.CRT (mark i p) (mark i q)

/-- Alignment with widths. Inertia on finite cold and cofinite hot sets. -/
structure Aligned : Prop where
  ok : t.OK
  pos : F.Pos
  covered : F.Covered
  lower {d} (I : Finset ℕ) : t.Cold I d → (F.w d).cx.AtLeast I.card
  upper {d} (I : Finset ℕ) : t.Hot (I : Set ℕ)ᶜ d → (F.w d).cx.AtMost I.card

/-- Enhanced inertia beside a forest. Ignore paid axes and their interaction
with counted spectators (no cross-allowance needed). -/
structure Boost (a : Roads S) : Prop where
  lower {l : Route P S} (hl : l.Legal a) {d} (I : Finset ℕ) (hI : Disjoint I l.used) :
    t.Cold I d → (F.slot l.cuts d).AtLeast I.card
  upper {l : Route P S} (hl : l.Legal a) {d}
    (I : Finset ℕ) (hI : l.used ⊆ I ∪ l.pay) :
    t.Hot ((I : Set ℕ) ∪ l.pay)ᶜ d → (F.slot l.cuts d).AtMost I.card

/-- A vector bounding the width shifts (three possibilities for this move). -/
def Debit (c : Twist P S) (v : ℕ →₀ B) : Prop :=
  ∃ a b, F.Shuttle c a b ∧ a.2 = 0 ∧ b.2 = 0 ∧
    t.shift a ≤ v ∧ t.shift b ≤ v ∧ t.shift (a+b) ≤ v

/-- Access to arbitrarily large payouts for a seam cut from payer `i` to `j`. -/
def Pass (i j : ℕ) (x : S) : Prop :=
  ∀ b : B, 0 ≤ b → ∃ g : B,
    F.Debit t (seam i j x) (Finsupp.single i (-b) + Finsupp.single j g)

/-- All permitted seams have access to payouts. -/
def Passes (a : Roads S) : Prop :=
  ∀ ⦃i j x⦄, i ≠ j → 0 ≤ x → a i j x → F.Pass t i j x

structure Loom (a : Roads S) : Prop extends Aligned F t where
  passes : F.Passes t a
  reg {K} : Forest a K → F.Reg K

/-- Total debit for a forest. -/
def Deploy : Route P S → (ℕ →₀ B) → Prop
  | .nil, v => v = 0
  | .cons c l, v => ∃ u w, F.Debit t c.val u ∧ Deploy l w ∧ v = u+w

/-- Inertia tests for the slot. The fee `r` applies only to unpaid roots;
independent of bills, once we fix `M` bounding width plus due on payers
(with the appropriate sign of width). -/
structure Threshold (l : Route P S) (s : Pair →₀ S) (M r : ℕ → B) : Prop where
  nonneg : 0 ≤ r
  support : ∀ i ∉ l.used, r i = 0
  lower {d : Twist P S} (he : d.2 = s)
    (I : Finset ℕ) (hI : Disjoint I l.pay) {σ}
    (hp : t.Pays ((I : Set ℕ) ∪ l.pay) d.2 σ)
    (hm : ∀ i ∈ l.pay, t.due σ i + t.w d i ≤ M i)
    (hc : ∀ i ∈ I, t.w d i ≤ - (t.due σ i + r i)) :
    (F.slot l.cuts d).AtLeast I.card
  upper {d : Twist P S} (he : d.2 = s)
    (I : Finset ℕ) {σ} (hp : t.Pays (I : Set ℕ)ᶜ d.2 σ)
    (hm : ∀ i ∈ l.pay, t.due σ i - t.w d i ≤ M i)
    (hc : ∀ i ∉ I, i ∉ l.pay → t.due σ i + r i ≤ t.w d i) :
    (F.slot l.cuts d).AtMost I.card

/--
Forest bounds. These are packaged here as a statement to decouple the
proof module from consumers.
-/
structure Bounds (a : Roads S) : Prop where
  lower {l : Route P S} (hl : l.Legal a) {v} (move : F.Deploy t l v)
    {d} (n : ℤ) (test : ∀ e ∈ corners l.cuts d,
      ∃ (I : Finset ℕ) (σ : Bills B), n + l.pay.card ≤ I.card ∧
        t.Pays I e.2 σ ∧ ∀ i ∈ I, t.w e i + v i ≤ - t.due σ i) :
    (F.slot l.cuts d).AtLeast n
  upper {l : Route P S} (hl : l.Legal a) {v} (move : F.Deploy t l v)
    {d} (n : ℤ) (test : ∀ e ∈ corners l.cuts d,
      ∃ (I : Finset ℕ) (σ : Bills B), (I.card : ℤ) ≤ n ∧
        t.Pays (I : Set ℕ)ᶜ e.2 σ ∧ ∀ i ∉ I, t.due σ i ≤ t.w e i - v i) :
    (F.slot l.cuts d).AtMost n
  beside_lower {l : Route P S} (hl : l.Legal a) {d : Twist P S}
    (I : Finset ℕ) (hI : Disjoint I l.used) {σ}
    (hp : t.Pays ((I : Set ℕ) ∪ l.pay) d.2 σ)
    (hc : ∀ i ∈ I, t.w d i ≤ - t.due σ i) :
    (F.slot l.cuts d).AtLeast I.card
  beside_upper {l : Route P S} (hl : l.Legal a) {d : Twist P S}
    (I : Finset ℕ) (hI : l.used ⊆ I ∪ l.pay) {σ}
    (hp : t.Pays (I : Set ℕ)ᶜ d.2 σ)
    (hc : ∀ i ∉ I, i ∉ l.pay → t.due σ i ≤ t.w d i) :
    (F.slot l.cuts d).AtMost I.card
  threshold {l : Route P S} (hl : l.Legal a) (s : Pair →₀ S) (M : ℕ → B) :
    ∃ r, F.Threshold t l s M r

/-- The forest theorem, as a class to isolate this block of proofs. -/
class ForestTheorem : Prop where
  go {R P S B : Type} [Ring R]
    [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
    [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
    [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
    {F : Fabric R (Twist P S)} {t : Bed P S B} {a : Roads S} :
    F.Loom t a → F.Bounds t a

theorem Loom.bounds [ForestTheorem] {F : Fabric R (Twist P S)} {t : Bed P S B} {a : Roads S}
    (h : F.Loom t a) : F.Bounds t a :=
  ForestTheorem.go h

/-! ### Constructing moves -/

variable {F t}

omit [IsOrderedAddMonoid B] in
theorem Deploy.nil : F.Deploy t .nil 0 := rfl

omit [IsOrderedAddMonoid B] in
theorem Deploy.cons {c : Job P S} {l : Route P S} {u v : ℕ →₀ B}
    (hu : F.Debit t c.val u) (hv : F.Deploy t l v) :
    F.Deploy t (.cons c l) (u+v) :=
  ⟨_,_,hu,hv,rfl⟩

omit [IsOrderedAddMonoid B] in
theorem Debit.mono {c : Twist P S} {u v : ℕ →₀ B}
    (h : F.Debit t c u) (hu : u ≤ v) : F.Debit t c v := by
  obtain ⟨a,b,h,ha,hb,ha',hb',hab⟩ := h
  exact ⟨a,b,h,ha,hb,ha'.trans hu,hb'.trans hu,hab.trans hu⟩

theorem Debit.tag (cov : F.Covered) (ok : t.OK) (i : ℕ) {p : P} (hp : 0 ≤ p)
    {b : B} (hb : 0 ≤ b) :
    F.Debit t (mark i p) (Finsupp.single i (-b)) := by
  obtain ⟨q, _, hpq, hq⟩ := ok.fresh p b hp hb
  have crt := cov i hpq
  have relay : F.Relay (mark i p) (mark i q) 0 := ⟨crt.monic, crt.guard⟩
  refine ⟨0 - mark i q, 0 - mark i q,
    ⟨_,_,_,_,relay,relay,crt_zero_left le_rfl,rfl,rfl⟩, ?_⟩
  simp [hq, hb]

/-- Cost of a step: the smaller of the two payouts and the sum of the two guard costs. -/
theorem Debit.step (cov : F.Covered) (ok : t.OK)
    {i j : ℕ} {p q g h : P} {c : Twist P S}
    (left : F.Relay c (mark i p) (mark j g))
    (right : F.Relay c (mark i q) (mark j h))
    (hg : g ⊓ h = 0) {b : B} (hp : b ≤ t.pole p) (hq : b ≤ t.pole q) :
    F.Debit t c (Finsupp.single i (-b) + Finsupp.single j (t.pole g + t.pole h)) := by
  have hg0 := mark_nonneg.mp left.guard.nonneg
  have hh0 := mark_nonneg.mp right.guard.nonneg
  have hq0 := mark_nonneg.mp right.monic.nonneg
  have m0 {p : P} (hp : 0 ≤ p) : 0 ≤ t.pole p := by simpa using ok.pole_mono hp
  have aux {g₁ p₁ : P} (hp₁ : b ≤ t.pole p₁) (hg₁ : t.pole g₁ ≤ t.pole g + t.pole h) :
      t.shift (mark j g₁ - mark i p₁) ≤
        Finsupp.single i (-b) + Finsupp.single j (t.pole g + t.pole h) := by
    rw [map_sub, Bed.shift_mark, Bed.shift_mark, sub_eq_add_neg, add_comm,
      ← Finsupp.single_neg]
    exact add_le_add (Finsupp.single_le_single.mpr (neg_le_neg hp₁))
      (Finsupp.single_le_single.mpr hg₁)
  refine ⟨_, _, ⟨_,_,_,_,left,right,cov j hg,rfl,rfl⟩, by simp, by simp, ?_, ?_, ?_⟩
  · exact aux hp (le_add_of_nonneg_right (m0 hh0))
  · exact aux hq (le_add_of_nonneg_left (m0 hg0))
  · rw [sub_add_sub_comm, ← map_add, ← map_add]
    exact aux (by rw [map_add]; exact hp.trans (le_add_of_nonneg_right (m0 hq0))) (by simp)

/-! ### Marked version -/

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] [IsOrderedAddMonoid B]
namespace Boost

variable {a : Roads S} {T : Finset ℕ} {p : ℕ → P} {d : Twist P S}

theorem lower_marks (h : F.Boost t a)
    (hn : ∀ i ∈ T, 0 ≤ p i) (I : Finset ℕ) (hI : Disjoint I T) (hc : t.Cold I d) :
    (F.slot (marks T p) d).AtLeast I.card := by
  obtain ⟨l,hl,-,hu,hm⟩ := exists_tags a T p hn
  simpa only [hm] using h.lower hl I (by rwa [hu]) hc

theorem upper_marks (h : F.Boost t a)
    (hn : ∀ i ∈ T, 0 ≤ p i) (I : Finset ℕ) (hc : t.Hot ((I : Set ℕ) ∪ T)ᶜ d) :
    (F.slot (marks T p) d).AtMost I.card := by
  obtain ⟨l,hl,hp,hu,hm⟩ := exists_tags a T p hn
  rw [← hm]
  exact h.upper hl I (by simp [hu,hp]) (by rwa [hp])

end Boost

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
