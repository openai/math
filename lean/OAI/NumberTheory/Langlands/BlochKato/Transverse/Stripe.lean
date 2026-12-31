module

public import OAI.NumberTheory.Langlands.BlochKato.Monomial
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Vertical stripes

All required polygon area formulas follow from rectangular losses,
without passing through staircase kernels or using gap continuity.
Consider vertical stripes in the loss of x modulo y. If we know y
lies along an affine facet, we know stripe losses there exactly.
Indeed any sub-stripe loss is between rectangle areas with the two
endpoint widths, by monotonicity and rectangular losses.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section Filter
open scoped ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}

variable {g : Gap F} {p : Nat.Primes} {x : F} {r : ℝ}

/-- Rectangular loss hypothesis. -/
structure Film (g : Gap F) (p : Nat.Primes) (x : F) (r : ℝ) : Prop where
  cut (a b u v) : g (F.monoCut p a b u) (F.monoCut p a b v) = g u v
  nonneg : 0 ≤ r
  rect {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    g x (F.rect p a b x) = ENNReal.ofReal (r * a * b)

variable (g p x)

/-- Stripe loss modulo y between heights a and b. -/
def stripe (y : F) (a b : ℝ) :=
  g (F.monoCut p 0 a x) (F.monoCut p 0 b x ⊔ y)

variable {a b c : ℝ}

lemma stripe_add (y) (hab : a ≤ b) (hbc : b ≤ c) :
    stripe g p x y a c = stripe g p x y a b + stripe g p x y b c := by
  rw [stripe, g.split' (F.monoCut_anti p le_rfl hab x), ← sup_assoc,
    sup_eq_left.mpr (F.monoCut_anti p le_rfl hbc x)]
  rfl

lemma stripe_self (y) (a) : stripe g p x y a a = 0 := g.zero le_sup_left

lemma stripe_tail (y) (ha : 0 ≤ a) :
    g x y = stripe g p x y 0 a + g (F.monoCut p 0 a x) y := by
  rw [stripe,F.monoCut_zero]
  exact g.split' (F.monoCut_le p le_rfl ha x) y

variable {g p x}

namespace Film

variable {u : ℝ} {y : F}

/-- Upper bound: one contained monomial at stripe start. -/
lemma stripe_upper (f : Film g p x r) (hab : a ≤ b) (hu : 0 ≤ u)
    (h : g (F.monoCut p u a x) y = 0) :
    stripe g p x y a b ≤ ENNReal.ofReal (r * u * (b-a)) := by
  rw [← f.rect hu (sub_nonneg.mpr hab), ← f.cut 0 a]
  rw [Fam.rect, OrderIso.map_sup, ← F.monoCut_add, ← F.monoCut_add,
    zero_add, add_zero, zero_add, add_sub_cancel]
  exact g.anti_right_zero (g.sup_zero.mpr
    ⟨g.zero_trans h (g.zero le_sup_right), g.zero le_sup_left⟩)

/-- Lower bound: contained in one rectangle at stripe end. -/
lemma stripe_lower (f : Film g p x r) (ha : 0 ≤ a) (hab : a ≤ b) (hu : 0 ≤ u)
    (h : g y (F.rect p u b x) = 0) :
    ENNReal.ofReal (r * u * (b-a)) ≤ stripe g p x y a b := by
  have loss := f.rect hu (ha.trans hab)
  have e :
      F.monoCut p 0 a x ⊔ F.rect p u b x = F.rect p u a x := by
    rw [Fam.rect, sup_left_comm, sup_eq_left.mpr (F.monoCut_anti p le_rfl hab x)]
    rfl
  rw [g.split' (F.monoCut_le p le_rfl ha x), e, f.rect hu ha] at loss
  refine le_trans ?_ (g.anti_right_zero (g.sup_zero.mpr
    ⟨g.zero (show F.monoCut p 0 b x ≤ F.rect p u b x from le_sup_right),h⟩))
  refine (ENNReal.add_le_add_iff_left (a := ENNReal.ofReal (r*u*a)) ENNReal.ofReal_ne_top).mp ?_
  have n := f.nonneg
  rw [loss, ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add, add_sub_cancel]

/-! ### Trapezoids -/

open Topology

private lemma rigid (q : ℝ → ℝ → ℝ) (K : ℝ) (hab : a ≤ b)
    (add : ∀ i j k, a ≤ i → i ≤ j → j ≤ k → k ≤ b → q i k = q i j + q j k)
    (small : ∀ i j, a ≤ i → i ≤ j → j ≤ b → |q i j| ≤ K * (j-i)^2) :
    q a b = 0 := by
  have bound (n : ℕ) (i j) (hi : a ≤ i) (hij : i ≤ j) (hj : j ≤ b) :
      |q i j| ≤ (1/2)^n * K * (j-i)^2 := by
    induction n generalizing i j with
    | zero => simpa using small i j hi hij hj
    | succ n ih =>
      have l : i ≤ (i+j)/2 := by linarith only [hij]
      have r : (i+j)/2 ≤ j := by linarith only [hij]
      rw [add _ _ _ hi l r hj]
      exact (abs_add_le ..).trans ((add_le_add (ih _ _ hi l (r.trans hj))
        (ih _ _ (hi.trans l) r hj)).trans_eq (by rw [pow_succ]; ring))
  have lim : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have := ge_of_tendsto' ((lim.mul_const K).mul_const ((b-a)^2))
    (fun n => bound n _ _ le_rfl hab le_rfl)
  simpa using this

/-- Affine stripe area along a facet: sandwich y pointwise
between monomials and rectangles at these heights. -/
lemma trapezoid (f : Film g p x r)
    (s t : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (edge : ∀ v, a ≤ v → v ≤ b →
      0 ≤ t-s*v ∧
      g (F.monoCut p (t-s*v) v x) y = 0 ∧
      g y (F.rect p (t-s*v) v x) = 0) :
    stripe g p x y a b = ENNReal.ofReal (r * (b-a) * (t - s*(a+b)/2)) := by
  let m := stripe g p x y
  change m a b = _
  have hi (i j) (u : a ≤ i) (v : i ≤ j) (w : j ≤ b) :
      m i j ≤ ENNReal.ofReal (r * (t-s*i) * (j-i)) :=
    f.stripe_upper v (edge i u (v.trans w)).1 (edge i u (v.trans w)).2.1
  have fin (i j) (u : a ≤ i) (v : i ≤ j) (w : j ≤ b) : m i j ≠ ⊤ :=
    ((hi i j u v w).trans_lt ENNReal.ofReal_lt_top).ne
  rw [← ENNReal.ofReal_toReal (fin a b le_rfl hab le_rfl)]
  apply congrArg
  let e (i j) := (m i j).toReal - r * (j-i) * (t - s*(i+j)/2)
  refine sub_eq_zero.mp (rigid e (r*s/2) hab ?_ ?_)
  · intro i j k u v v' w
    unfold e
    rw [show m i k = _ from stripe_add _ _ _ _ v v',
      ENNReal.toReal_add (fin i j u v (v'.trans w)) (fin j k (u.trans v) v' w)]
    ring
  · intro i j u v w
    have lo : ENNReal.ofReal (r * (t-s*j) * (j-i)) ≤ m i j :=
      f.stripe_lower (ha.trans u) v (edge j (u.trans v) w).1 (edge j (u.trans v) w).2.2
    have n := f.nonneg
    unfold e
    rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
    constructor
    · exact Eq.trans_le (by ring) ((ENNReal.ofReal_le_iff_le_toReal (fin i j u v w)).mp lo)
    · have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hi i j u v w)
      have k := (edge i u (v.trans w)).1
      rw [ENNReal.toReal_ofReal (by positivity)] at h
      exact h.trans_eq (by ring)

end Film
end OAI.NumberTheory.Langlands.BlochKato.Transverse
