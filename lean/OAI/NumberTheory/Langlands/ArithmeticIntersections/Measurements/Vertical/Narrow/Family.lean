module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Layer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.FixedScene
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World

/-!
# Narrow worlds across a family

We consider price systems separately at each component, allowing
even the family to be different along the outer sequence.
What matters is the syntax for transactions/price queries shared
across the family members in a component: in particular the same
inner-limit scale and frame.

To specialize to one scene, use singleton families. The change
compared with broad worlds remains significant: test for freedom
using prices in a specified class of contexts.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

/-- Family of price systems + specifications of robustness. -/
structure Family (p : ℕ) [Fact p.Prime] (N : Type) {L : Type} {Ω : Type} {Ls : Ω → Type}
    (κ : Casting Ls L) [Finite L] [∀ n, Finite (Ls n)] where
  U : Ultrafilter Ω
  rank : Ω → ℕ
  tail : Tendsto rank U atTop
  s : Ω → Scale
  frame : ∀ n, Frame (s n)
  group : ∀ n, Set (FixedScene (frame n) p N)
  nonempty : ∀ n, (group n).Nonempty
  policy : ∀ n (i : group n), Policy i.val.toLocalScene (Ls n)
  /-- Pinned oscillator names. Flexible world extensions protect these.
  May be empty; for literal tests around an old kit it is convenient
  instead to pin all that kit's names. -/
  pins : Ω → Set Var

namespace Family

variable (A : Family p N κ)

/-- Member scene. -/
abbrev scene (n) (i : A.group n) : LocalScene p N := i.val.toLocalScene

abbrev Route := ∀ n, A.group n

instance : Nonempty A.Route := ⟨fun n => ⟨_, (A.nonempty n).some_mem⟩⟩

/-- Section. -/
def stage (r : A.Route) : Stage p N κ where
  U := A.U
  rank := A.rank
  tail := A.tail
  c n := A.scene n (r n)
  bg _ := 1

abbrev Basket := ∀ n, Set (Offer (A.s n) p N (Ls n))

/-- Passive purchases. These can be different in each member. -/
abbrev Cargo := ∀ n i, State (A.scene n i).D.data (Ls n)

@[ext] structure World where
  k : ∀ n, Kit (A.s n) p N (Ls n)
  good : ∀ᶠ n in A.U, (k n).Good
  safe : ∀ᶠ n in A.U, A.pins n ⊆ (k n).osc.dom

variable {A}

instance : Preorder A.World where
  le u v := ∀ᶠ n in A.U, (u.k n).Sub (v.k n)
  le_refl _ := Eventually.of_forall fun _ => .refl _
  le_trans _ _ _ h k := (h.and k).mono fun _ b => b.1.trans b.2

namespace World

variable (w : A.World)

/-- Associated broad world on a section. -/
abbrev via (r : A.Route) : Vertical.World (A.stage r) := ⟨w.k, w.good⟩

/-- Cost with a normalizer uniform in context and scene (narrow sense),
which may depend even on the relaxation threshold. -/
def Cost (v : A.World) (b : ℝ) : Prop :=
  ∀ z, b < z → ∀ᶠ n in A.U, ∃ a, ∀ i,
    Band (A.policy n i) (A.pins n) (w.k n) (v.k n) a (a+z)

abbrev Free (v : A.World) : Prop := w.Cost v 0

def Afford (S : A.Basket) (b : ℝ) : Prop :=
  ∀ z, b < z → ∀ᶠ n in A.U, ∀ i,
    Buy (A.policy n i) (A.pins n) (w.k n) (S n) z

abbrev Has (S : A.Basket) := w.Afford S 0

def Permit (x : A.Cargo) (b : ℝ) : Prop :=
  ∀ z, b < z → ∀ᶠ n in A.U, ∀ i,
    Fund (A.policy n i) (A.pins n) (w.k n) (x n i).val z

abbrev Allows (x : A.Cargo) := w.Permit x 0

def Open (X : Raw p Ls) : Prop := ∀ᶠ n in A.U, (w.k n).Open (X n)

def LiveAt (t : ℝ) (X : Raw p Ls) : Prop := ∀ᶠ n in A.U, (w.k n).Live t (X n)

def Fixes (e : Perms Ω) : Prop := ∀ᶠ n in A.U, (w.k n).Fixes (e n)

/-- Nondegeneracy: a genuine finite price in some allowed context,
for some member (on a large set of components). -/
def Active : Prop :=
  ∀ᶠ n in A.U, ∃ i, ∃ d : Desk (A.scene n i) (Ls n),
    d.Tests (A.policy n i) (A.pins n) (w.k n) ∧
      d.base.price ≠ ⊥ ∧ d.base.price ≠ ⊤

end World

variable (A)

/-- Renamings must fix the pins. Only eventual constraints are used. -/
abbrev Renaming := {e : Perms Ω // ∀ᶠ n in A.U, Pins (A.pins n) (e n)}

def step (x : Book N) (X : Raw p Ls) (b : ℝ) (q : ℚ≥0) : A.Basket :=
  fun n => {Offer.step (A.frame n) x (X n) b q}

def full (x : Book N) (X : Raw p Ls) (b : ℝ) : A.Basket :=
  fun n => Vertical.full (A.frame n) x (X n) b

def record (x : Book N) (u : Set L) : A.Basket :=
  fun n => {Offer.record x ((κ n) ⁻¹' u)}

variable {A}

namespace World

variable (w : A.World)

/-- Weak (individual steps) and full resolution requests, as for
broad worlds. Recall they require every strictly lower intercept for
free. We use these only on signals open on the old world, ensuring that
additions are legitimate. -/
def Read (x : Book N) (X : Raw p Ls) (b : ℝ) : Prop :=
  ∀ a, a < b → ∀ q, w.Has (A.step x X a q)

def Full (x : Book N) (X : Raw p Ls) (b : ℝ) : Prop :=
  ∀ a, a < b → w.Has (A.full x X a)

def Live (t : ℝ) (X : Raw p Ls) : Prop :=
  w.LiveAt t X ∧ ∃ b, w.Full (0, t) X b

def Holds (x : Book N) (u : Set L) : Prop := w.Has (A.record x u)

end World

end Family

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
