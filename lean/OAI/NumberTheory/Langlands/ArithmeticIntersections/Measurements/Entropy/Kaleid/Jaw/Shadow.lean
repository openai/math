module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Kaleid.Ray

/-!
# The exclusion invariant

Companion of sharpness: a table marked σ must be *zero* sufficiently
far out in the σ direction, measured by `Lift`, on a suitable
face depending on the direction towards each slot.

Here "sufficiently far" may be seen from any nearby reference slope u.
Conveniently the condition works for **any** radius r (above a lower
bound), with reference slope allowed to range about the focus up to
that radius. The face prescribes the signs `turn σ (X_i-u)`; but we
can relax it at slots within radius with small deviation of fraction.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Kaleid

open Zoom Film Filter
open scoped Topology RealInnerProductSpace

set_option autoImplicit false

open Air

namespace Jaw

variable (J : Jaw)

def face (σ : Bool) (f : ℕ → ℝ) (u τ r : ℝ) (i : ℕ) (b : Bool) :=
  b = turn σ (J.X i-u) ∨ |J.X i-u| ≤ r ∧ |f i-J.b i| ≤ τ

/-- Local quality at one tuple. -/
structure Quality (s : Finset ℕ) (σ : Bool) (g : Cube) (C : ℝ)
    (f : ℕ → ℝ) (c : Pixel) (x : ℕ → Air c.D) (z : Air c.D) : Prop where
  sharp : Sharp s g (C*J.θ) J.b f c x z
  shadow {τ r u : ℝ} : J.θ ≤ τ → J.ρ ≤ r → |J.focus s - u| ≤ r →
    J.Lift s c σ u (C*τ*r) z →
    ∀ {ε : Signs}, (∀ i ∈ s, J.face σ f u τ r i (ε i)) →
      c.eval (g ε) x z = 0

variable {J} {s : Finset ℕ} {σ : Bool} {g : Cube} {C : ℝ}
    {f : ℕ → ℝ} {c : Pixel} {x : ℕ → Air c.D} {z : Air c.D}

lemma Quality.mono (h : J.Quality s σ g C f c x z) {B} (l : C ≤ B) :
    J.Quality s σ g B f c x z where
  sharp := h.sharp.mono (mul_le_mul_of_nonneg_right l J.θ_pos.le)
  shadow t r u w := h.shadow t r u (w.mono (by
    gcongr
    · exact J.ρ_pos.le.trans r
    · exact J.θ_pos.le.trans t))

variable (J)

lemma pay {τ r} (ht : J.θ ≤ τ) (hr : J.ρ ≤ r) : J.μ ≤ τ*r :=
  J.scale.trans (mul_le_mul ht hr J.ρ_pos.le (J.θ_pos.le.trans ht))

variable {J} {e : ℝ} {m : ℕ → Cube}

/-- Sharpness of a response on its active side, using quality of all
single-slot margins. The response is zero at the pivot by prescription. -/
theorem active_sharp
    (fine : J.Fine s) (row : Row c.v s f e x z) (bins : J.Slots s x)
    (edge : Edge s g m)
    (qual : ∀ i ∈ s, J.Quality (s.erase i) σ (m i) C f c x (x i*z))
    (active : Shift c J.aisle σ (J.focus s) (-J.μ) z)
    (anchor : c.eval (g (J.pivot s σ)) x z = 0) :
    Sharp s g ((C+2)*J.θ) J.b f c x z := by
  refine edge.sharp (p := J.pivot s σ) (fun i hi =>
    (qual i hi).sharp.mono (by linarith [J.θ_pos])) ?_
  intro i hi b d
  rw [anchor]
  split
  · next he =>
      -- If this separated slot agrees with the pivot,
      -- deleting it advances the last argument very far.
      subst b
      have gap := fine.sep i hi
      refine Eq.symm ((qual i hi).shadow le_rfl gap
        (fine.close hi (by simp) le_rfl)
        (((fine.at_focus.mpr active).next row bins hi).mono ?_)
        (fun _ _ => .inl rfl))
      rw [turn_law σ]
      unfold Must pivot at d
      linarith [J.pay le_rfl gap, mul_le_mul_of_nonneg_left d.le
        (show 0 ≤ |J.X i - J.focus s| from abs_nonneg _)]
  · rfl

/-- Price enough for any of the cases in the shadow induction. -/
def boost (N : ℕ) (C : ℝ) := (C + N + 4)*(C+2)

structure Price (J : Jaw) (n : ℕ) (C τ r L : ℝ) : Prop where
  near : n*((C+2)*τ)*r + 2*J.μ ≤ L
  edge : C*((C+2)*τ)*r + ((C+2)*τ)*r + J.μ ≤ L
  large : C*τ*r + J.μ ≤ L

lemma boost_ge (N) (hC : 0 ≤ C) : C+2 ≤ boost N C :=
  le_mul_of_one_le_left (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) N])

variable {N : ℕ} {τ r u L : ℝ}

lemma boost_price (hC : 0 ≤ C) {n : ℕ} (hn : n ≤ N)
    (ht : J.θ ≤ τ) (hr : J.ρ ≤ r) :
    Price J n C τ r (boost N C * τ*r) := by
  have k := J.pay ht hr
  have p : 0 ≤ τ*r := J.μ_pos.le.trans k
  have x : τ*r ≤ (C+2)*(τ*r) := le_mul_of_one_le_left p (by linarith)
  have y := mul_le_mul_of_nonneg_left x hC
  have a : 0 ≤ (N:ℝ)*((C+2)*(τ*r)) := mul_nonneg (by positivity) (p.trans x)
  have b := mul_nonneg hC p
  have d := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hn) (p.trans x)
  unfold boost
  constructor <;> linarith

/-- All deviations small: seen from the focus, still far out. -/
lemma near
    (fine : J.Fine s) (row : Row c.v s f e x z)
    (price : Price J s.card C τ r L)
    (hu : |J.focus s-u| ≤ r) (high : J.Lift s c σ u L z)
    (sm : ∀ i ∈ s, |f i-J.b i| ≤ (C+2)*τ) :
    Shift c J.aisle σ (J.focus s) (2*J.μ) z := by
  have d : |e - J.m s| ≤ s.card*((C+2)*τ) := by
    rw [abs_sub_comm]
    rw [show J.m s - e = ∑ i ∈ s, (f i - J.b i) by
      rw [m,← row.total,Finset.sum_sub_distrib]; ring]
    exact (Finset.abs_sum_le_sum_abs ..).trans
      ((Finset.sum_le_sum sm).trans (by simp))
  have drift : |sg σ * (u-J.focus s)*(e-J.m s)| ≤ r * (s.card*((C+2)*τ)) := by
    rw [abs_mul,abs_mul,abs_sg,one_mul,abs_sub_comm u]
    exact mul_le_mul hu d (abs_nonneg _) ((abs_nonneg _).trans hu)
  apply fine.at_focus.mp
  exact (high.turn row.right _).mono (by linarith only [price.near,(abs_le.mp drift).1])

/-- One large deviation: dropping that slot i. -/
lemma large
    (fine : J.Fine s) (row : Row c.v s f e x z) (bins : J.Slots s x)
    (hC : 0 ≤ C) (edge : Edge s g m)
    (sharp : Sharp s g ((C+2)*J.θ) J.b f c x z)
    (price : Price J s.card C τ r L) (ht : J.θ ≤ τ) (hr : J.ρ ≤ r)
    (hu : |J.focus s-u| ≤ r) (high : J.Lift s c σ u L z)
    {i} (hi : i ∈ s)
    (qual : J.Quality (s.erase i) σ (m i) C f c x (x i*z))
    (big : (C+2)*τ < |f i-J.b i|)
    {ε : Signs} (he : ∀ i ∈ s, J.face σ f u τ r i (ε i)) :
    c.eval (g ε) x z = 0 := by
  obtain ⟨b,d⟩ := must_some big
  have small : Must ((C+2)*J.θ) J.b f i b :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht (by linarith)) d
  rw [sharp.taut edge ε hi small]
  split
  · next eq =>
      subst b
      have t := J.θ_pos.le.trans ht
      have bigger : τ ≤ (C+2)*τ := le_mul_of_one_le_left t (by linarith)
      have sign : ε i = turn σ (J.X i-u) :=
        Or.resolve_right (he i hi) (fun h => big.not_ge (h.2.trans bigger))
      -- Enlarge the radius. The huge favorable displacement pays for this!
      refine qual.shadow ht (hr.trans (le_add_of_nonneg_right (abs_nonneg (J.X i-u))))
        (fine.close hi (hu.trans (by simp)) (le_add_of_nonneg_left (J.ρ_pos.le.trans hr)))
        ((high.next row bins hi).mono ?_) ?_
      · rw [turn_law σ, ← sign]
        have lo : C*τ ≤ sg (ε i)*(f i-J.b i) :=
          le_trans (mul_le_mul_of_nonneg_right (by linarith) t) d.le
        linarith only [price.large, mul_le_mul_of_nonneg_left lo (abs_nonneg (J.X i-u))]
      · intro j hj
        exact Or.imp_right (fun h => ⟨h.1.trans (by simp),h.2⟩)
          (he j (Finset.mem_of_mem_erase hj))
  · rfl

/-- Recover the whole invariant from that of the margins, sharpness, and a
single vanishing condition. -/
theorem establish
    (fine : J.Fine s) (row : Row c.v s f e x z) (bins : J.Slots s x)
    (hn : s.card ≤ N) (hC : 0 ≤ C) (edge : Edge s g m)
    (qual : ∀ i ∈ s, J.Quality (s.erase i) σ (m i) C f c x (x i*z))
    (sharp : Sharp s g ((C+2)*J.θ) J.b f c x z)
    (anchor : Shift c J.aisle σ (J.focus s) (2*J.μ) z →
      c.eval (g (J.pivot s σ)) x z = 0) :
    J.Quality s σ g (boost N C) f c x z where
  sharp := sharp.mono (mul_le_mul_of_nonneg_right (boost_ge N hC) J.θ_pos.le)
  shadow {τ r u} ht hr hu high {ε} he := by
    have price := boost_price hC hn ht hr
    by_cases sm : ∀ i ∈ s, |f i-J.b i| ≤ (C+2)*τ
    swap
    · push Not at sm
      obtain ⟨i,hi,big⟩ := sm
      exact large fine row bins hC edge sharp price ht hr hu high hi (qual i hi) big he
    -- All small. Anchor zero propagates through face allowing every shallow sign.
    have steep (i) (hi : r < |J.X i-u|) :
        turn σ (J.X i-u) = J.pivot s σ i :=
      turn_same σ (by
        rw [show J.X i-u - (J.X i-J.focus s) = J.focus s-u by ring]
        exact hu.trans_lt hi)
    refine edge.face (fun i b => r < |J.X i-u| → b = J.pivot s σ i)
      (fun _ _ _ => rfl) (anchor (near fine row price hu high sm)) ?_ ?_
    · intro η hh i hi d
      -- Crossing a shallow edge. Keep radius, enlarge tolerance.
      have k := le_of_not_gt (mt (hh i hi) d)
      have bigger : τ ≤ (C+2)*τ :=
        le_mul_of_one_le_left (J.θ_pos.le.trans ht) (by linarith)
      refine (qual i hi).shadow (ht.trans bigger) hr (fine.close hi hu k)
        ((high.next row bins hi).mono ?_) ?_
      · have loss : |sg σ * (J.X i-u)*(f i-J.b i)| ≤ r*((C+2)*τ) := by
          rw [abs_mul,abs_mul,abs_sg,one_mul]
          exact mul_le_mul k (sm i hi) (abs_nonneg _) (J.ρ_pos.le.trans hr)
        linarith only [price.edge,(abs_le.mp loss).1]
      · intro j hj
        have jm := Finset.mem_of_mem_erase hj
        rcases le_or_gt |J.X j-u| r with l|l
        · exact .inr ⟨l,sm j jm⟩
        · exact .inl ((hh j jm l).trans (steep _ l).symm)
    · intro i hi t
      exact (Or.resolve_right (he i hi) (fun h => t.not_ge h.1)).trans (steep i t)

end Jaw

end Kaleid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
