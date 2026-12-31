module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Sat
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Bar

open Filter

variable {P S B : Type}
  [AddCommGroup P] [Lattice P] [IsOrderedAddMonoid P]
  [AddCommGroup S] [PartialOrder S] [IsOrderedAddMonoid S] [Turn S]
  [AddCommGroup B] [Lattice B] [IsOrderedAddMonoid B]
variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V]
variable {E : Type} [AddCommGroup E] [Module R E]
variable (t : Bar P S B) (g : t.Wind)
variable (X : Twist P S → Submodule R E) (M : Twist P S → Submodule R V)

local notation "D" => Twist P S

/-- Elementwise high test transfer and meet transfer from saturated sections
to the DC submodules. No differentials needed here. -/
structure Lift : Prop where
  rise : Monotone M
  meet : ∀ a b, Meet (t.sat X) a b → Meet M a b
  test (d) (x : V) : x ∈ M d →
    ∀ v : ℕ →₀ B, 0 ≤ v → ∃ s : Finset (ℕ →₀ P),
      (∀ p ∈ s, ∀ i, v i ≤ t.bed.pole (p i)) ∧
      ∀ e f, (∀ p ∈ s, t.sat X (d + rect p) ≤
        t.sat X (e + rect p) ⊔ t.sat X (f + rect p)) → x ∈ M e ⊔ M f

variable {t X M}

/-- Bundle supplying fuel. -/
structure Start (X : Twist P S → Submodule R E) (M : Twist P S → Submodule R V) : Prop
    extends Fueled t X g, Lift t X M

variable {g}

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] in
/-- Test a member at shifts making a chosen twist high with extra width. -/
lemma Lift.test_high (h : t.Lift X M) (ok : t.OK) {d : D} {x}
    (hx : x ∈ M d) (e : D) (ne : t.Null e) (u : ℕ →₀ B) (hu : 0 ≤ u) :
    ∃ s : Finset (ℕ →₀ P),
      (∀ p ∈ s, t.High (e + rect p) ∧ ∀ i, u i ≤ t.bed.w (e + rect p) i) ∧
      ∀ e f, (∀ p ∈ s, t.sat X (d + rect p) ≤
        t.sat X (e + rect p) ⊔ t.sat X (f + rect p)) → x ∈ M e ⊔ M f := by
  obtain ⟨v,v0,ev⟩ := ok.bed.supplement e 0
  obtain ⟨s,vs,hs⟩ := h.test d x hx (v+u) (add_nonneg v0 hu)
  refine ⟨s, ?_, hs⟩
  intro p hp
  have w (i) : u i ≤ t.bed.w (e + rect p) i := by
    rw [Bed.w_add, Bed.shift_rect_apply]
    exact calc
      _ ≤ (t.bed.w e i + v i) + u i :=
        le_add_of_nonneg_left (by simpa [ok.rug] using ev i)
      _ ≤ _ := by rw [add_assoc]; exact add_le_add le_rfl (vs p hp i)
  exact ⟨⟨ne.add (t.null_rect _), fun i => (hu i).trans (w i)⟩, w⟩

lemma balance {A : Type} [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A]
    {x y a b : A} (h : a ≤ b) (e : y - x = b - a) : x ≤ y := by
  rwa [← sub_nonneg, e, sub_nonneg]

/-- Denominator pair. -/
def two (M : D → Submodule R V) (d a b : D) : Submodule R V :=
  M (d-a) ⊔ M (d-b)

omit [Turn S] in
lemma two_mono (m : Monotone M) {d e : D} (de : d ≤ e) (a b : D) :
    two M d a b ≤ two M e a b :=
  sup_le_sup (m (sub_le_sub_right de _)) (m (sub_le_sub_right de _))

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid S] in
lemma Lift.hit_pair (h : t.Lift X M) (ok : t.OK)
    {a b c : D} (high : ∀ z, t.High z →
      t.sat X (z+a+b) ≤ two (t.sat X) (z+a+b+c) a b)
    (d : D) (nd : t.Null (d-a-b)) : M d ≤ two M (d+c) a b := by
  intro x hx
  obtain ⟨s,hs,go⟩ := h.test_high ok hx _ nd 0 le_rfl
  refine go _ _ (fun p hp => ?_)
  have k := high _ (hs p hp).1
  rw [show d-a-b+rect p+a+b=d+rect p by abel, two,
    show d+rect p+c-a=d+c-a+rect p by abel,
    show d+rect p+c-b=d+c-b+rect p by abel] at k
  exact k

lemma Seed.pair (s : t.Seed X) {z a b c : D} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (na : t.Null a) (nb : t.Null b) (nc : t.Null c) (hz : t.High z)
    (hit : X (z+a+b) ≤ X (z+a+c) ⊔ X (z+b+c)) :
    t.sat X (z+a+b) ≤ two (t.sat X) (z+a+b+c) a b := by
  have ya := hz.add s.ok ha na
  have yb := hz.add s.ok hb nb
  rw [s.sat_eq (ya.add s.ok hb nb), two,
    show z+a+b+c-a=z+b+c by abel, show z+a+b+c-b=z+a+c by abel,
    s.sat_eq (ya.add s.ok hc nc), s.sat_eq (yb.add s.ok hc nc), sup_comm]
  exact hit

lemma Lift.cover_null (h : t.Lift X M) (s : t.Source X) (i : ℕ) {a b : P}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ⊓ b = 0) (d : D) (nd : t.Null d) :
    M d ≤ two M d (mark i a) (mark i b) := by
  conv_rhs => rw [← add_zero d]
  refine h.hit_pair s.ok (fun z hz => ?_) d
    ((nd.sub (t.null_mark _ _)).sub (t.null_mark _ _))
  refine s.toSeed.pair (mark_nonneg.mpr ha) (mark_nonneg.mpr hb) le_rfl
    (t.null_mark _ _) (t.null_mark _ _) t.null_zero hz ?_
  rw [add_zero, add_zero]
  exact s.crt i ha hb hab z hz

variable (g)

abbrev Wind.Pin := {a // g.pin a}

omit [PartialOrder S] [IsOrderedAddMonoid S] [Turn S] [IsOrderedAddMonoid B] in
lemma Wind.pins : (atTop : Filter g.Pin).NeBot := by
  have : Nonempty g.Pin := ⟨⟨0,g.zero⟩⟩
  have : IsDirectedOrder g.Pin :=
    ⟨fun a b => ⟨⟨a.1 + b.1,g.add a.2 b.2⟩,
      le_add_of_nonneg_right (g.positive b.2),
      le_add_of_nonneg_left (g.positive a.2)⟩⟩
  infer_instance

variable {g}

/-- Contact killed after increasing by a sufficiently large pin. -/
def Dies (g : t.Wind) (M : D → Submodule R V) (d : D) : Prop :=
  ∀ r p q, t.Arms p q → ∀ i ∈ r.ends, ∀ x, x ∈ M d →
    ∀ᶠ a : g.Pin in atTop, x ∈ two M (d + mark i a.1) (stitch r p) (stitch r q)

/-- Tiny vertical cost gives decomposition at a fixed pin. -/
def Divides (g : t.Wind) (M : D → Submodule R V) (d : D) : Prop :=
  ∀ r : Pair, ∀ a : g.Pin, ∀ x, x ∈ M d →
    ∀ᶠ ε in g.tiny, ε ≤ g.cap → ∀ p, 0 ≤ p → p ∈ t.null → t.bed.mass (turn p) ≤ ε →
      x ∈ two M d (mark r.i a.1) (stitch r p)

end Bar
end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
