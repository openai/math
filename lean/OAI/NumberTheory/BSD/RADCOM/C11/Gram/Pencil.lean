module
public import OAI.NumberTheory.BSD.RADCOM.C11.Gram.Differences
public import OAI.NumberTheory.BSD.RADCOM.C11.Spectrum.ThetaWord
public import OAI.NumberTheory.BSD.RADCOM.C11.Tree.Separate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The pencil argument for the Gram rank bound

The input is a realization of doubled theta words satisfying
`Pencils`, together with a lower bound on tree budgets. We output
a quadratic form on words with certain identities and inequalities.

We apply tree separation to get a potential χ.
It is convex along every letter. Along pure letters the cost
makes this an equality. With a mixed letter we use a reverse move
coming from a lift diagram with two pure letters. Thus we get
equality everywhere and use the constant-second-difference lemma.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.Gram

open Function
open Multiset (map_singleton sum_add sum_singleton)

variable {I : Type}

abbrev letter (u v : Channel I) : ThetaWord I := FreeAbelianGroup.of (u,v)

def mixed (u v : Channel I) : ThetaWord I :=
  letter u v - letter u 0 - letter 0 v

/-! ### Inputs -/

variable {S : Type*} [AddCommMonoid S] [SplitRel S]

/-- Move from lifting the composite epi (with steps J, K) through a pencil epi. -/
def ReverseMove (f : ThetaWord I → S) (L X J K : ThetaWord I) : Prop :=
  let D := (L+X)-K
  let B := D-J
  GradesTo
    (f (L-X) + (f B + f B + (f B + f B)))
    (({f (B-J)} + {f (B-J)} + {f (D-K)}) + ({f L} + {f L}))

/-- The pencil system. `f L` is a state (frame-class family)
attached to the evaluation of the **doubled** word 2L. -/
structure Pencils (f : ThetaWord I → S) : Prop where
  pencil (L u v) : Splits (f L + f L) (f (L - letter u v)) (f (L + letter u v))
  reverse_move (L u v) : ∃ n : ℕ,
    ReverseMove f L (letter u v) (n • letter u 0) (n • letter 0 v)
  cube_left (u w v) : Periodic f (mixed (u+w) v - (mixed u v + mixed w v))
  cube_right (u v w) : Periodic f (mixed u (v+w) - (mixed u v + mixed u w))
  twist (u v) : Periodic f (mixed (gi • u) v + mixed u (gi • v))

variable (p : Channel I → ℝ)

/-- Left score. -/
def l : ThetaWord I →+ ℝ := FreeAbelianGroup.lift (fun c => p c.1)

/-- Right score. -/
def r : ThetaWord I →+ ℝ := FreeAbelianGroup.lift (fun c => p c.2)

/-- Cross score. -/
def b : ThetaWord I →+ ℝ := FreeAbelianGroup.lift (fun c => polar p c.1 c.2)

@[simp] theorem l_letter (u v) : l p (letter u v) = p u := by simp [l, letter]

@[simp] theorem r_letter (u v) : r p (letter u v) = p v := by simp [r, letter]

@[simp] theorem b_letter (u v) : b p (letter u v) = polar p u v := by simp [b, letter]

/-- Cost scaled by 1/4: these are single-word scores, half of those
for the doubled word. -/
def cost (β : ℝ) (L : ThetaWord I) := l p L * r p L - β * b p L ^ 2

/-! ### Output -/

/-- A quadratic form on words certifying the rank bound. -/
structure Ticket (β : ℝ) (q : ThetaWord I → ℝ) : Prop where
  para : Para q
  lower (L) : β * b p L ^ 2 ≤ q L
  norm_mixed (u v) : q (mixed u v) = p u * p v
  add_left (u w v L) :
    polar q (mixed (u+w) v) L = polar q (mixed u v) L + polar q (mixed w v) L
  add_right (u v w L) :
    polar q (mixed u (v+w)) L = polar q (mixed u v) L + polar q (mixed u w) L
  twist (u v L) : polar q (mixed (gi • u) v) L = -polar q (mixed u (gi • v)) L

/-! ### Proof -/

variable {p}
variable {f : ThetaWord I → S}

theorem Pencils.reaches (h : Pencils f) (L) :
    GradesTo.Reaches (f 0) f L := by
  have step (X : ThetaWord I) :
      ∀ L, GradesTo.Reaches (f 0) f L → GradesTo.Reaches (f 0) f (L+X) := by
    induction X using FreeAbelianGroup.induction_on with
    | zero => simp
    | of c =>
      intro L hL
      exact (hL.pencil (h.pencil L c.1 c.2)).2
    | neg c _ =>
      intro L hL
      rw [← sub_eq_add_neg]
      exact (hL.pencil (h.pencil L c.1 c.2)).1
    | add X Y hx hy =>
      intro L hL
      rw [← add_assoc]
      exact hy _ (hx _ hL)
  simpa using step L 0 (GradesTo.reaches_root _ _ _ rfl)

variable {χ : ThetaWord I → ℝ}

private def t (p : Channel I → ℝ) (χ : ThetaWord I → ℝ) (L : ThetaWord I) :=
  l p L * r p L - χ L

private theorem d2_t (L X : ThetaWord I) :
    d2 (t p χ) X L = 2 * (l p X * r p X) - d2 χ X L := by
  simp only [d2, t, map_add, map_sub]
  ring

private theorem d2_letter_nonneg (h : Pencils f) (hχ : GradesTo.Monotone f χ)
    (u v L) : 0 ≤ d2 χ (letter u v) L := by
  have := hχ.pencil (h.pencil L u v)
  unfold d2
  linarith

/-- Along pure directions χ is affine. Indeed t is concave and
nonnegative, so constant there. -/
private theorem t_pure (h : Pencils f) (hχ : GradesTo.Monotone f χ)
    (ht : ∀ L, 0 ≤ t p χ L)
    {u v} (hp : p u * p v = 0) : Periodic (t p χ) (letter u v) := by
  apply periodic_of_concave ht
  intro L
  rw [d2_t, l_letter, r_letter, hp]
  linarith [d2_letter_nonneg h hχ u v L]

private theorem d2_pure (h : Pencils f) (hχ : GradesTo.Monotone f χ)
    (ht : ∀ L, 0 ≤ t p χ L)
    {u v} (hp : p u * p v = 0) (n : ℕ) (L) :
    d2 χ (n • letter u v) L = 0 := by
  have hp' := (t_pure h hχ ht hp).nsmul n
  have hz : d2 (t p χ) (n • letter u v) L = 0 := by
    rw [d2, hp', hp'.sub_eq]
    ring
  rw [d2_t, map_nsmul, map_nsmul, l_letter, r_letter] at hz
  rcases mul_eq_zero.mp hp with hp | hp <;> simpa [hp] using hz

/-- Reverse inequality via lift move. -/
private theorem d2_of_reverse (hχ : GradesTo.Monotone f χ) {L X J K}
    (h : ReverseMove f L X J K) (hj : ∀ L, d2 χ J L = 0) (hk : ∀ L, d2 χ K L = 0) :
    d2 χ X L ≤ 0 := by
  let D := (L+X)-K
  let B := D-J
  have hb := hχ ({L-X} + ({B} + {B} + ({B} + {B})))
    (({B-J} + {B-J} + {D-K}) + ({L} + {L}))
    (by simp only [Multiset.map_add, map_singleton, sum_add, sum_singleton]; exact h)
  simp only [Multiset.map_add, map_singleton, sum_add, sum_singleton] at hb
  have hj' := hj B
  have hk' := hk D
  rw [d2, show B+J = D from sub_add_cancel ..] at hj'
  rw [d2, show D+K = L+X from sub_add_cancel ..] at hk'
  unfold d2
  linarith

private theorem d2_letter (h : Pencils f) (hχ : GradesTo.Monotone f χ)
    (ht : ∀ L, 0 ≤ t p χ L) (hp : p 0 = 0) (u v L) :
    d2 (t p χ) (letter u v) L = 2 * (p u * p v) := by
  obtain ⟨n,hn⟩ := h.reverse_move L u v
  have hle := d2_of_reverse hχ hn (d2_pure h hχ ht (by simp [hp]) _)
    (d2_pure h hχ ht (by simp [hp]) _)
  rw [d2_t, le_antisymm hle (d2_letter_nonneg h hχ u v L), sub_zero, l_letter, r_letter]

theorem l_mixed (hp : p 0 = 0) (u v) : l p (mixed u v) = 0 := by simp [mixed, hp]

theorem r_mixed (hp : p 0 = 0) (u v) : r p (mixed u v) = 0 := by simp [mixed, hp]

theorem b_mixed (hp : Para p) (u v) : b p (mixed u v) = polar p u v := by
  simp [mixed, hp.polar_zero_left, hp.polar_zero_right]

private theorem ticket_of_core (h : Pencils f) (hp : p 0 = 0) {β : ℝ} (hβ : 0 ≤ β)
    {q : ThetaWord I → ℝ} (hq : Para q)
    (hlower : ∀ L, β * b p L ^ 2 ≤ q L)
    (hnorm : ∀ u v, q (letter u v) = p u * p v)
    (hnull : ∀ X, Periodic f X → l p X = 0 → q X = 0) :
    Ticket p β q := by
  have hnn (L) : 0 ≤ q L := le_trans (mul_nonneg hβ (sq_nonneg _)) (hlower L)
  have vanish (X L) (hx : Periodic f X) (hl : l p X = 0) :
      polar q X L = 0 := by
    rw [polar_comm]
    exact hq.polar_zero hnn (hnull X hx hl) L
  refine ⟨hq, hlower, ?_, ?_, ?_, ?_⟩
  · intro u v
    rw [mixed, sub_eq_add_neg, hq.add_null hnn _ (hy := ?_),
      sub_eq_add_neg, hq.add_null hnn _ (hy := ?_), hnorm]
    all_goals simp [hq.neg, hnorm, hp]
  · intro u w v L
    have hz := vanish _ L (h.cube_left u w v) (by simp [l_mixed hp])
    rwa [hq.polar_sub_left, sub_eq_zero, hq.polar_add_left] at hz
  · intro u v w L
    have hz := vanish _ L (h.cube_right u v w) (by simp [l_mixed hp])
    rwa [hq.polar_sub_left, sub_eq_zero, hq.polar_add_left] at hz
  · intro u v L
    have hz := vanish _ L (h.twist u v) (by simp [l_mixed hp])
    rw [hq.polar_add_left] at hz
    exact eq_neg_of_add_eq_zero_left hz

theorem ticket (h : Pencils f) (hp : p 0 = 0) {β : ℝ} (hβ : 0 ≤ β)
    (hc : GradesTo.Feasible (f 0) f (cost p β)) :
    ∃ q, Ticket p β q := by
  obtain ⟨χ,hle,hz,hχ⟩ := GradesTo.separation h.reaches (by simp [cost]) hc
  have ht0 : t p χ 0 = 0 := by simp [t, hz]
  have hl (L) : β * b p L ^ 2 ≤ t p χ L := by
    have hk := hle L
    unfold cost at hk
    unfold t
    linarith
  have ht (L) : 0 ≤ t p χ L := le_trans (mul_nonneg hβ (sq_nonneg _)) (hl L)
  have hd := d2_letter h hχ ht hp
  refine ⟨fun L => d2 (t p χ) L 0 / 2, ticket_of_core h hp hβ ?_ ?_ ?_ ?_⟩
  · apply para_second ht
    rintro ⟨u,v⟩ L M
    exact (hd u v L).trans (hd u v M).symm
  · intro L
    rw [d2, ht0, zero_add, zero_sub]
    have hn := hl (-L)
    rw [map_neg, neg_sq] at hn
    linarith [hl L]
  · intro u v
    rw [hd]
    ring
  · intro X hx hk
    rw [d2, ht0]
    unfold t
    rw [hχ.eq_of_eq (hx 0), hχ.eq_of_eq (hx.sub_eq 0), hz]
    simp [hk]

end OAI.NumberTheory.BSD.RADCOM.C11.Gram
