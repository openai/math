module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAnalysisDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Wide
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter

/-- Two-level computation context. The parameter indexing type is `κ`.
The type of instances is `α`. We use a single domain for the fibers so
computation predicates can be accompanied by estimates on the same functions
(with the total filter, or fiberwise). -/
structure Late (κ α : Type) where
  outer : Filter κ
  n : α → ℕ
  inp : α → ℕ
  fiber : κ → Filter α
  /-- Which parameter, at each instance? -/
  proj : α → κ
  small : ∀ k, IsPoly (fiber k) n (fun a => (inp a).size)
  big : ∀ k, Tendsto n (fiber k) atTop
  proj_ok : ∀ k, ∀ᶠ a in fiber k, proj a = k
  /-- Allows diagonalization. Typically we use an outer filter which sends
  some (or all) parameter(s) to infinity. -/
  diag : ∃ g : κ → ℕ, Tendsto g outer atTop
  /-- Rate unit (may be arbitrarily small for the applications in Paper I). -/
  rate : κ → ℝ := fun _ => 1
  rate_pos : ∀ k, 0 < rate k := by intros; exact zero_lt_one
  rate_le_one : ∀ k, rate k ≤ 1 := by intros; exact le_rfl

variable {κ α β A B E F : Type}

namespace Late

/-- Universal quantification over nonempty data under the outer filter.
Suffices to succeed eventually for any choice per outer index. -/
theorem eventually_all_of_choice {l : Filter κ} {X : κ → Type*}
    [∀ k, Nonempty (X k)] {P : (k : κ) → X k → Prop}
    (h : ∀ x : (k : κ) → X k, ∀ᶠ k in l, P k (x k)) : ∀ᶠ k in l, ∀ x, P k x := by
  refine (h fun k => Classical.epsilon (fun x => ¬P k x)).mono fun k hk x => ?_
  by_contra he
  exact Classical.epsilon_spec (show ∃ x, ¬P k x from ⟨x, he⟩) hk

variable (S : Late κ α)

/-- The computation context in one fiber. -/
def ctx (k : κ) : Ctx α where
  n := S.n
  l := S.fiber k
  inp := S.inp
  small := S.small k

/-- The total filter. -/
def l : Filter α := S.outer.bind S.fiber

/-- The large scale. -/
def L (a : α) : ℝ := 2 ^ S.n a

theorem eventually_l {P : α → Prop} :
    (∀ᶠ a in S.l, P a) ↔ ∀ᶠ k in S.outer, ∀ᶠ a in S.fiber k, P a := Iff.rfl

theorem tendsto_proj : Tendsto S.proj S.l S.outer := by
  intro s hs
  apply (S.eventually_l).mpr
  exact (show ∀ᶠ k in S.outer, k ∈ s from hs).mono fun k hk =>
    (S.proj_ok k).mono fun _ he => he ▸ hk

theorem tendsto_n : Tendsto S.n S.l atTop := by
  intro s hs
  apply S.eventually_l.mpr
  exact Eventually.of_forall fun k => S.big k hs

theorem one_le_L (a : α) : 1 ≤ S.L a := one_le_pow₀ one_le_two

theorem L_pos (a : α) : 0 < S.L a := zero_lt_one.trans_le (S.one_le_L a)

theorem tendsto_L : Tendsto S.L S.l atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp S.tendsto_n

/-- Size at most a fixed power of L. (Not to be confused with `OAI.MathematicalPhysics.NewtonianGravity.NC.Moderate`.) -/
def Moderate [Norm E] (x : α → E) : Prop :=
  ∃ d : ℝ, ∀ᶠ a in S.l, ‖x a‖ ≤ S.L a ^ d

/-- Close to every fixed power precision. -/
def Near [Dist E] (x y : α → E) : Prop :=
  ∀ p : ℝ, ∀ᶠ a in S.l, dist (x a) (y a) ≤ S.L a ^ (-p)

/-- Length which is cheap to traverse e.g. when summing many values. -/
def Short (m : α → ℕ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᶠ a in S.l, m a ≤ S.L a ^ (r * S.rate (S.proj a))

/-! ## Change of domain and operand -/

def pull (p : β → α) : Late κ β where
  outer := S.outer
  n b := S.n (p b)
  inp b := S.inp (p b)
  fiber k := comap p (S.fiber k)
  proj b := S.proj (p b)
  small k := (S.small k).pull tendsto_comap
  big k := (S.big k).comp tendsto_comap
  proj_ok k := tendsto_comap.eventually (S.proj_ok k)
  diag := S.diag
  rate := S.rate
  rate_pos := S.rate_pos
  rate_le_one := S.rate_le_one

def on (s : Set α) : Late κ α :=
  { S with
    fiber := fun k => S.fiber k ⊓ 𝓟 s
    small := fun k => (S.small k).filter_mono inf_le_left
    big := fun k => (S.big k).mono_left inf_le_left
    proj_ok := fun k => (S.proj_ok k).filter_mono inf_le_left }

def more [Encode A] (x : α → A) (h : ∀ k, (S.ctx k).Small x) : Late κ α :=
  { S with
    inp := fun a => weave (S.inp a) (code (x a))
    small := fun k => ((S.ctx k).more x (h k)).small }

/-- Add a supplied index `i < m a`. For use when `m` is moderate; to make
the context well-behaved unconditionally, we clip the index operand. -/
def index (m : α → ℕ) : Late κ (α × ℕ) :=
  let T := (S.pull (β := α × ℕ) Prod.fst).on {z | z.2 < m z.1}
  T.more (fun z => min z.2 (2 ^ ((T.n z) ^ 2))) fun _ =>
    ((IsPoly.self.pow 2).add (IsPoly.const 1)).mono <|
      Eventually.of_forall fun _ =>
        (Nat.size_le_size (min_le_right ..)).trans Nat.size_pow.le

theorem l_pull (p : β → α) : (S.pull p).l = comap p S.l := by
  apply Filter.ext
  intro s
  change (∀ᶠ k in S.outer, ∀ᶠ b in comap p (S.fiber k), b ∈ s) ↔ (∀ᶠ b in _, b ∈ s)
  simp only [eventually_comap]
  rfl

theorem l_on (s : Set α) : (S.on s).l = S.l ⊓ 𝓟 s := by
  apply Filter.ext
  intro t
  change (∀ᶠ k in S.outer, ∀ᶠ a in S.fiber k ⊓ 𝓟 s, a ∈ t) ↔ (∀ᶠ a in _, a ∈ t)
  simp only [eventually_inf_principal]
  rfl

theorem l_index (m : α → ℕ) : (S.index m).l = wide S.l (fun a => Set.Iio (m a)) := by
  change ((S.pull Prod.fst).on _).l = _
  rw [l_on, l_pull]
  rfl

theorem eventually_index {m : α → ℕ} {P : α × ℕ → Prop} :
    (∀ᶠ z in (S.index m).l, P z) ↔ ∀ᶠ a in S.l, ∀ i < m a, P (a, i) := by
  rw [l_index]
  exact eventually_wide

end Late

/-! ## Computation -/

/-- Discrete computation at arbitrarily small rate. -/
def Free (S : Late κ α) [Encode A] (x : α → A) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᶠ k in S.outer, Runs (.rate (r * S.rate k)) (S.ctx k) x

/-- Extension with (possibly) additional operands and restricted instances;
allows lifting computation predicates. -/
structure Late.Ext (S : Late κ α) (T : Late κ β) (p : β → α) : Prop where
  outer : T.outer ≤ S.outer
  n : ∀ b, S.n (p b) = T.n b
  rate : S.rate = T.rate
  fiber : ∀ᶠ k in T.outer, Tendsto p (T.fiber k) (S.fiber k)
  inp : Free T (fun b => S.inp (p b))

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]

/-- Numerical computation with a specific power accuracy. The output
word (rational vector) is required to be consistent across bit queries,
as usual. -/
def Approx (m : Mode) (C : Ctx α) (p : ℝ) (x : α → E) : Prop :=
  ∃ w : α → RWord, Runs m C w ∧
    ∀ᶠ a in C.l, dist (x a) (unword E (w a)) ≤ (2 ^ C.n a : ℝ) ^ (-p)

/-- Approximation at arbitrarily small rate. -/
structure Cheap (S : Late κ α) (x : α → E) : Prop where
  moderate : S.Moderate x
  approx : ∀ r : ℝ, 0 < r → ∀ p : ℝ,
    ∀ᶠ k in S.outer, Approx (.rate (r * S.rate k)) (S.ctx k) p x

/-! ## Predictor specifications

These are all at **fixed parameters**, i.e. the rate and precision are explicit.
A relation encodes which instances are valid; it specifies the desired output
from n and input data (e.g. by giving the graph of a function on some domain).
The spec is quantified over all computation contexts (n → ∞) such that the inputs
are available in NC and the relation holds eventually.

`Predict` is the workhorse. It accepts discrete and numerical inputs. We can ask
for any power accuracy up to a bound. For accuracy q, the numerical input has
to be supplied to accuracy q+d, where d is a fixed exponent (also used for an
output size bound). `PredictExact` asks for less: we can assume that the numerical
input is available in NC to any polynomial bit accuracy. We can often deduce
the former by Lipschitz bounds on the desired map.
-/

variable [Encode A] [Encode B]

structure Predict (r p d : ℝ) (R : ℕ → A → E → F → Prop) : Prop where
  bound : ∀ᶠ n in atTop, ∀ w x y, R n w x y → ‖y‖ ≤ (2 ^ n : ℝ) ^ d
  approx : ∀ q, 0 ≤ q → q ≤ p →
    ∀ ⦃β : Type⦄ ⦃C : Ctx β⦄ ⦃w : β → A⦄ ⦃x : β → E⦄ ⦃y : β → F⦄,
    Tendsto C.n C.l atTop → Runs .nc C w → Approx .nc C (q + d) x →
    (∀ᶠ a in C.l, R (C.n a) (w a) (x a) (y a)) →
    Approx (.rate r) C q y

def PredictExact (r p : ℝ) (R : ℕ → A → E → F → Prop) : Prop :=
  ∀ ⦃β : Type⦄ ⦃C : Ctx β⦄ ⦃w : β → A⦄ ⦃x : β → E⦄ ⦃y : β → F⦄,
    Tendsto C.n C.l atTop → Runs .nc C w → RunsR .nc C x →
    (∀ᶠ a in C.l, R (C.n a) (w a) (x a) (y a)) →
    Approx (.rate r) C p y

/-- Discrete to discrete. -/
def PredictD (r : ℝ) (R : ℕ → A → B → Prop) : Prop :=
  ∀ ⦃β : Type⦄ ⦃C : Ctx β⦄ ⦃w : β → A⦄ ⦃v : β → B⦄,
    Tendsto C.n C.l atTop → Runs .nc C w →
    (∀ᶠ a in C.l, R (C.n a) (w a) (v a)) →
    Runs (.rate r) C v

/-- Discrete to approximate. -/
def PredictA (r p : ℝ) (R : ℕ → A → F → Prop) : Prop :=
  ∀ ⦃β : Type⦄ ⦃C : Ctx β⦄ ⦃w : β → A⦄ ⦃y : β → F⦄,
    Tendsto C.n C.l atTop → Runs .nc C w →
    (∀ᶠ a in C.l, R (C.n a) (w a) (y a)) →
    Approx (.rate r) C p y

end OAI.MathematicalPhysics.NewtonianGravity.NC
