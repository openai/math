module

public import OAI.NumberTheory.Langlands.BlochKato.SW.StrikeTilt
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Curvature bids

Post vector-valued bids on a mesh. The payoff depends on the vector
response net of the ordinary pullback. Charges are Dirichlet energy
of the bid over two. We use a superposition on two vertices in
perspective (a wager); orthogonality can be achieved either on vector
coordinates or between a relay and the stop.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open scoped RealInnerProductSpace

abbrev Bid (m : Mesh) (V : Type) := m.Index → V

variable {m : Mesh} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

namespace Bid

def pair (u v : Bid m V) : ℝ :=
  ∑ i, ∑ j, min i.val j.val * ⟪u i, v j⟫

def read (u : Bid m V) (r : m.Index → V) : ℝ :=
  ∑ i, ⟪u i, r i⟫

def payoff (u : Bid m V) (r : m.Index → V) : ℝ :=
  u.read r - u.pair u / 2

def listen (u : Bid m V) (b : V) : Curve m :=
  ⟨fun i => ⟪u i, b⟫⟩

lemma pair_comm (u v : Bid m V) : u.pair v = v.pair u := by
  unfold pair
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [min_comm, real_inner_comm]

lemma pair_add (u v w : Bid m V) :
    (u + v).pair w = u.pair w + v.pair w := by
  simp [pair, inner_add_left, mul_add, Finset.sum_add_distrib]

lemma pair_sub (u v w : Bid m V) :
    (u - v).pair w = u.pair w - v.pair w := by
  simp [pair, inner_sub_left, mul_sub, Finset.sum_sub_distrib]

lemma pair_zero (u : Bid m V) : pair 0 u = 0 := by simp [pair]

lemma read_add (u v : Bid m V) (r) : (u + v).read r = u.read r + v.read r := by
  simp [read, inner_add_left, Finset.sum_add_distrib]

lemma read_sub (u v : Bid m V) (r) : (u - v).read r = u.read r - v.read r := by
  simp [read, inner_sub_left, Finset.sum_sub_distrib]

lemma payoff_add (u v : Bid m V) (r) (h : u.pair v = 0) :
    (u + v).payoff r = u.payoff r + v.payoff r := by
  rw [payoff, payoff, payoff, read_add, pair_add, pair_comm u, pair_comm v (u+v),
      pair_add, pair_add, pair_comm v u, h]
  ring

lemma payoff_zero (r : m.Index → V) : payoff 0 r = 0 := by
  simp [payoff, pair_zero, read]

section

variable {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ V)

private lemma inner (u v : V) :
    ⟪u, v⟫ = ∑ k, ⟪u, b k⟫ * ⟪v, b k⟫ := by
  simp_rw [real_inner_comm _ v]
  exact (b.sum_inner_mul_inner u v).symm

lemma listen_read (u : Bid m V) (r) :
    u.read r = ∑ k, ∑ i, (u.listen (b k)).curv i * ⟪r i, b k⟫ := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => inner b _ _

lemma listen_pair (u v : Bid m V) :
    u.pair v = ∑ k, (u.listen (b k)).pair (v.listen (b k)) := by
  simp only [Curve.pair, Curve.eval, Finset.mul_sum, listen]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [min_comm]
  ring

end

/-- Put a single vector at one vertex. -/
def single (i : m.Index) (x : V) : Bid m V := fun j => if j = i then x else 0

lemma single_pair (i j : m.Index) (x y : V) :
    (single i x).pair (single j y) = min i.val j.val * ⟪x, y⟫ := by
  rw [pair, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [single]
    · intro _ _ h; simp [single, h]
  · intro _ _ h; simp [single, h]

lemma single_read (i : m.Index) (x : V) (r) :
    (single i x).read r = ⟪x, r i⟫ := by
  rw [read, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [single]
  · intro _ _ h; simp [single, h]

lemma pair_sum {ι : Type} (s : Finset ι) (u : ι → Bid m V) (v) :
    pair (∑ i ∈ s, u i) v = ∑ i ∈ s, (u i).pair v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pair_zero]
  | @insert i s h ih => rw [Finset.sum_insert h, pair_add, ih, Finset.sum_insert h]

lemma payoff_sum {ι : Type} (s : Finset ι) (u : ι → Bid m V) (r)
    (h : ∀ i j, i ≠ j → (u i).pair (u j) = 0) :
    payoff (∑ i ∈ s, u i) r = ∑ i ∈ s, (u i).payoff r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [payoff_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, payoff_add, ih, Finset.sum_insert hi]
    rw [pair_comm, pair_sum]
    exact Finset.sum_eq_zero (fun _ hj => h _ _ (by rintro rfl; exact hi hj))

end Bid

namespace Fork

def fee (f : Fork) (i : Bool) (x : V) (r : Bool → V) :=
  (⟪x, r i⟫ - ⟪x, x⟫ / 2) / f.z i

/-- Relay payoff is difference-of-fees. -/
def dual (f : Fork) (x : V) (r : Bool → V) :=
  f.fee false x r - f.fee true x r

namespace Both

variable {f : Fork} (h : f.Both m)

def move (i : Bool) (x : V) :=
  Bid.single (h.idx i) ((f.mul (f.z i) / f.z i) • x)

def amount (r : m.Index → V) (i : Bool) := f.mul (f.z i) • r (h.idx i)

lemma move_pair (i j : Bool) (x y : V) :
    (h.move i x).pair (h.move j y) =
      min (f.z i) (f.z j) * ⟪x, y⟫ / (f.z i * f.z j) := by
  rw [move, move, Bid.single_pair, real_inner_smul_left, real_inner_smul_right,
    ← f.min_flip (f.z_pos i) (f.z_pos j)]
  simp only [idx, ray]
  ring

lemma move_payoff (i : Bool) (x : V) (r) :
    (h.move i x).payoff r = f.fee i x (h.amount r) := by
  rw [Bid.payoff, move_pair, min_self, move, Bid.single_read, fee, amount,
      real_inner_smul_left, real_inner_smul_right]
  have := f.z_pos i
  field_simp

def duo (x : V) : Bid m V := h.move false x - h.move true x

lemma duo_orth (i : Bool) (x y : V) (e : i = true ∨ ⟪x,y⟫ = 0) :
    (h.duo x).pair (h.move i y) = 0 := by
  rw [duo, Bid.pair_sub, move_pair, move_pair]
  rcases e with rfl|e
  · have := f.spos
    have := f.ypos
    simp [z, min_eq_left f.ylarger.le]
    field_simp
    ring
  · simp [e]

lemma duo_payoff (x : V) (r) :
    (h.duo x).payoff r = f.dual x (h.amount r) := by
  rw [dual, ← move_payoff, ← move_payoff, eq_sub_iff_add_eq, ← Bid.payoff_add]
  · rw [duo, sub_add_cancel]
  · exact h.duo_orth _ _ _ (.inl rfl)

end Both
end Fork

variable {P : Type}

/-- A wager: vector bid for each player plus probe and relay. -/
structure Wager (h : Hammer P) (V : Type) where
  main : P → V
  duo : V
  probe : V
  atProbe : Bool

namespace Wager

variable {h : Hammer P} (w : Wager h V)

structure Valid : Prop where
  separate (i j) (hne : i ≠ j) : ⟪w.main i, w.main j⟫ = 0
  probe_main (i) : ⟪w.probe, w.main i⟫ = 0
  duo_main (i) : h.hit i = true ∨ ⟪w.duo, w.main i⟫ = 0
  duo_probe : w.atProbe = true ∨ ⟪w.duo, w.probe⟫ = 0

variable [Fintype P]

def pay (r : Bool → V) :=
  (∑ i, h.f.fee (h.hit i) (w.main i) r) + h.f.dual w.duo r + h.f.fee w.atProbe w.probe r

lemma continuous_pay : Continuous w.pay := by
  unfold pay Fork.dual Fork.fee
  fun_prop

def bid (b : h.f.Both m) : Bid m V :=
  (∑ i, b.move (h.hit i) (w.main i)) + b.duo w.duo + b.move w.atProbe w.probe

lemma Valid.bid_payoff {w : Wager h V} (v : w.Valid) (b : h.f.Both m) (r) :
    (w.bid b).payoff r = w.pay (b.amount r) := by
  rw [bid, pay, Bid.payoff_add, Bid.payoff_add, Bid.payoff_sum]
  · simp only [b.move_payoff, b.duo_payoff]
  · intro i j e
    simp [b.move_pair, v.separate i j e]
  · rw [Bid.pair_sum]
    exact Finset.sum_eq_zero (fun i _ => (Bid.pair_comm ..).trans
      (b.duo_orth _ _ _ (v.duo_main i)))
  · rw [Bid.pair_add, b.duo_orth _ _ _ v.duo_probe, add_zero, Bid.pair_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Bid.pair_comm, b.move_pair, v.probe_main, mul_zero, zero_div]

end Wager

end OAI.NumberTheory.Langlands.BlochKato.SW
