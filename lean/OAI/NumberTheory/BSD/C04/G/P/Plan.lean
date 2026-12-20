module
public import OAI.NumberTheory.BSD.C04.G.P.Grid
public import OAI.NumberTheory.BSD.C04.G.P.Bin
public import OAI.NumberTheory.HeckeWeil.M.Gauss.Reader

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C04.G.Round

variable {b : GRW} (r : Round b) (j : r.J)

/-- Information budget of one probe. -/
def info (M : Finset r.Cells) : ℝ :=
  (r.T:ℝ)^2 / (2 * r.sd j ^ 2) * ∑ m ∈ M, (r.raw j m)^2 * r.vol m

/-- Plan data. On axis zero the bin parameter is ignored.
On later axes data may depend on the selected bin. -/
structure Plan where
  mask : Fin r.n → Fin b.D → r.Pos → Finset r.Cells
  cap : Fin r.n → Fin b.D → r.Pos → ℕ
  mask_zero (bin bin') : mask bin 0 = mask bin' 0
  cap_zero (bin bin') : cap bin 0 = cap bin' 0
  band {bin i p m} (h : m ∈ mask bin i p) (g) : m 0 ∈ r.band j bin g 0
  initial {bin i p m} (h : m ∈ mask bin i p) : m i ∈ r.initial j i
  earlier {bin i p m} (h : m ∈ mask bin i p) {a} (ha : a < i) : m a ∉ r.initial j a
  limit {bin i p} (h : 0 < cap bin i p) :
    r.N ≤ r.info j (mask bin i p) ∧
    cap bin i p * r.eps ≤ (1 - r.eps) * r.info j (mask bin i p)

/-- Latent observation indices. Tags `none` (target) and `some (i,p)` (extra). -/
abbrev Atom := Fin r.copies × Option (Fin b.D × r.Pos) × r.Cells

namespace Plan

variable {r j} (P : r.Plan j)

/-- Successful candidate, slot and bin choices. -/
@[ext]
structure Choice where
  bin : Fin r.n
  pos : Fin b.D → r.Pos
  who : Fin b.D → ℕ
  who_lt (i) : who i < P.cap bin i (pos i)

/-- Complete leaf identity (event may of course be empty). The selected
token is the winning candidate on its axis; query token records the one
candidate (or spare) queried in each factor. Slots after selection are
not queried; their traces are number-conventional. -/
@[ext]
structure Leaf where
  choice : P.Choice
  hit : r.Grid
  tok : Fin b.D → r.Pos → Fin r.copies → ℕ
  tok_le (i p f) : tok i p f ≤ P.cap choice.bin i p
  tok_after {i p} (h : choice.pos i < p) (f) : tok i p f = P.cap choice.bin i p

def choiceEquiv :
    P.Choice ≃ Σ bin : Fin r.n, ((i : Fin b.D) → Σ p : r.Pos, Fin (P.cap bin i p)) where
  toFun c := ⟨c.bin, fun i ↦ ⟨c.pos i, c.who i, c.who_lt i⟩⟩
  invFun c :=
    { bin := c.1
      pos := fun i ↦ (c.2 i).1
      who := fun i ↦ (c.2 i).2.val
      who_lt := fun i ↦ (c.2 i).2.isLt }
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype P.Choice := .ofEquiv _ P.choiceEquiv.symm

instance : DecidableEq P.Choice := Classical.typeDecidableEq _

instance : Fintype P.Leaf := by
  let X := Σ c : P.Choice, r.Grid ×
    ((i : Fin b.D) → (p : r.Pos) → Fin r.copies → Fin (P.cap c.bin i p + 1))
  let e (l : P.Leaf) : X :=
    ⟨l.choice, l.hit, fun i p f ↦ ⟨l.tok i p f, Nat.lt_succ_of_le (l.tok_le i p f)⟩⟩
  refine Fintype.ofInjective e ?_
  intro l l' h
  apply Leaf.ext
  · exact congrArg (fun z : X ↦ z.1) h
  · exact congrArg (fun z : X ↦ z.2.1) h
  · exact congrArg (fun z : X ↦ fun i p f ↦ (z.2.2 i p f).val) h

namespace Leaf

variable {P} (l l' : P.Leaf)

/-- Is this query on the winning token? -/
def win (i : Fin b.D) (p : r.Pos) (f : Fin r.copies) : Prop :=
  p = l.choice.pos i ∧ l.tok i p f = l.choice.who i

instance (i p f) : Decidable (l.win i p f) := inferInstanceAs (Decidable (_ ∧ _))

/-- Observed atoms. -/
def active : Set r.Atom
  | (_, none, _) => True
  | (f, some (i,p), m) =>
    p ≤ l.choice.pos i ∧ m ∈ P.mask l.choice.bin i p ∧ ¬ l.win i p f

/-- Atom tapped for a query. -/
def tap (i : Fin b.D) (p : r.Pos) (f : Fin r.copies) (m : r.Cells) : r.Atom :=
  (f, if l.win i p f then none else some (i,p), m)

lemma tap_active {i p m} (hp : p ≤ l.choice.pos i) (hm : m ∈ P.mask l.choice.bin i p) (f) :
    l.tap i p f m ∈ l.active := by
  unfold tap
  split
  · trivial
  · exact ⟨hp, hm, ‹_›⟩

/-- Two leaves agree on all decisions on one axis (not including bin choice). -/
structure Match (i : Fin b.D) : Prop where
  pos : l.choice.pos i = l'.choice.pos i
  who : l.choice.who i = l'.choice.who i
  tok : l.tok i = l'.tok i

end Leaf

/-- Key consistency through the decision tree.

* At slot `p`, factor `f`, the keys for querying the trial token can
  depend on decisions on earlier axes (and bin already selected), tokens
  used at previous slots, and tokens in the present slot through `f`;
  *not* on whether it's the winner.
* Keys for target cells through the initial part on axis zero may only
  depend on decisions there (not bin).
* All target keys must be determined before the hit band is specified.
-/
structure Causal {K : Type} (key : P.Leaf → r.Atom → K) : Prop where
  tap (l l' : P.Leaf) i p f
    (h : p ≤ l.choice.pos i) (h' : p ≤ l'.choice.pos i)
    (bin : i ≠ 0 → l.choice.bin = l'.choice.bin)
    (axes : ∀ a < i, l.Match l' a)
    (slots : ∀ q < p, l.tok i q = l'.tok i q)
    (here : ∀ t ≤ f, l.tok i p t = l'.tok i p t)
    (m : r.Cells) (hm : m ∈ P.mask l.choice.bin i p) :
    key l (l.tap i p f m) = key l' (l'.tap i p f m)
  ruler (l l' : P.Leaf) (h : l.Match l' 0)
    f (m : r.Cells) (hm : m 0 ∈ r.initial j 0) :
    key l (f, none, m) = key l' (f, none, m)
  target (l l' : P.Leaf) (choice : l.choice = l'.choice) (tok : l.tok = l'.tok)
    f (m : r.Cells) :
    key l (f, none, m) = key l' (f, none, m)

open HeckeWeil.M.Gauss MeasureTheory

/-- Probabilistic conclusion for a plan. -/
structure Result (z : ℝ) where
  S : Model r.Atom
  cov (a a') : S.c (coord a) (coord a') =
    if a = a' then r.vol a.2.2 / r.copies else 0
  event : P.Leaf → Set (Sample r.Atom)
  meas (l : P.Leaf) : MeasurableSet[fields l.active] (event l)
  hit (l : P.Leaf) (ω) (h : ω ∈ event l) :
    r.sd j * r.thresh z ≤
    ∑ f, ∑ m, r.score j l.choice.bin l.hit m * ω (f, none, m)
  mass (c : P.Choice) :
    r.pz z * r.eps ^ b.D * (1 - 1 / r.k) ≤
    ∑ l : P.Leaf with l.choice = c, S.P.real (event l)
  sep {K : Type} (key : P.Leaf → r.Atom → K) (h : P.Causal key)
      (s : Set P.Leaf) (hs : s.Nontrivial) :
    ∃ B : Set P.Leaf, (s ∩ B).Nonempty ∧ (s \ B).Nonempty ∧
    ∀ l ∈ s ∩ B, ∀ l' ∈ s \ B, ∀ ω ∈ event l, ∀ ω' ∈ event l',
    ∃ q : P.Leaf → r.Atom, (∀ x ∈ s, q x ∈ x.active) ∧
      (∀ x ∈ s, ∀ y ∈ s, key x (q x) = key y (q y)) ∧ ω (q l) ≠ ω' (q l')

/-- Thin success weights down to any prescribed masses by choice. -/
lemma Result.thin {P : r.Plan j} {z : ℝ} (R : P.Result z) (d : P.Choice → ℝ)
    (d0 : ∀ c, 0 ≤ d c)
    (dle : ∀ c, d c ≤ r.pz z * r.eps ^ b.D * (1 - 1 / r.k)) :
    ∃ w : P.Leaf → ℝ, (∀ l, 0 ≤ w l) ∧ (∀ l, w l ≤ R.S.P.real (R.event l)) ∧
    (∀ c, ∑ l with l.choice = c, w l = d c) := by
  let p (l : P.Leaf) := R.S.P.real (R.event l)
  let m (c) := ∑ l with l.choice = c, p l
  have pm (c) : d c ≤ m c := (dle c).trans (R.mass c)
  have pm0 (c) : 0 ≤ m c := (d0 c).trans (pm c)
  refine ⟨fun l ↦ d l.choice / m l.choice * p l,
    fun l ↦ mul_nonneg (div_nonneg (d0 _) (pm0 _)) measureReal_nonneg,
    fun l ↦ mul_le_of_le_one_left measureReal_nonneg (div_le_one_of_le₀ (pm _) (pm0 _)), ?_⟩
  intro c
  calc
    _ = d c / m c * m c := by
      conv => rhs; arg 2; unfold m
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      simp only [(Finset.mem_filter.mp hl).2]
    _ = d c := by
      by_cases h : m c = 0
      · rw [h, mul_zero]
        exact le_antisymm (d0 c) ((pm c).trans h.le)
      exact div_mul_cancel₀ _ h

end Plan

/-- The adaptive search lemma. -/
class Adaptive : Prop where
  result {b : GRW} {r : Round b} {j : r.J} (P : r.Plan j)
    (h : r.Moments j) {z : ℝ} (hz : Real.exp |z| ≤ r.k) : Nonempty (P.Result z)

end OAI.NumberTheory.BSD.C04.G.Round
