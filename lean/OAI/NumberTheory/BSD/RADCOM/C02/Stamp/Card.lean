module
public import OAI.NumberTheory.BSD.RADCOM.C02.Layout
public import OAI.NumberTheory.HeckeWeil.T.Compare

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open scoped Classical
open OAI.NumberTheory.BSD.RADCOM.Layout


namespace OAI.NumberTheory.HeckeWeil.T.Gen

variable {K : Type} [Field K] {R A : Type}

/-- Contraction, after translating left generator. Separation is `J`. -/
def contract (dir : Plane) (J : ℝ) [Fintype R] (x : Gen K R) (y : Gen K (R × A)) :
    Gen K A :=
  { ((x.move (· - J • dir)).prod y) with
    T := Matrix.of fun a p => ∑ r, x.T r p.1 * y.T (r, a) p.2 }


/-- Quote in a pairing with an arbitrary context. -/
def pin [Finite A] {C : Tariff K} (P : Price Site C) (z g : Gen K A) : WithBot ℝ :=
  P.score ((z.view.prod g.view).map (cloud 1)) (fun p => z.s p.1 + g.s p.2)
    (fun p => ∑ᶠ a, z.T a p.1 * g.T a p.2)

/-- `g` is no more expensive than the average cost of `h` and `k`, plus `cost/2`,
in every context. The formulation with two copies allows cutting powers
one at a time; a single inequality implies the cone inequality. -/
def Mid [Finite A] (C : Tariff K) (g h k : Gen K A) (cost : ℝ) : Prop :=
  ∀ (P : Price Site C) (z : Gen K A),
    pin P z g + pin P z g ≤ pin P z h + pin P z k + ↑cost

/-- `g` is no more expensive than `h` plus the cost, in every context. -/
def Cheaper [Finite A] (C : Tariff K) (g h : Gen K A) (cost : ℝ) : Prop :=
  ∀ (P : Price Site C) (z : Gen K A), pin P z g ≤ pin P z h + ↑cost

/-- All ordinary sites at zero. -/
def Centered (g : Gen K R) : Prop := g.In ∅


structure PushMatrix (C : Tariff K) (g h : Gen K R) (b : ℝ)
    (M : Matrix h.X g.X K) : Prop where
  cost (y x) : C.scalar (M y x) ≤ ↑(b - h.s y + g.s x)
  acts (r y) : ∑ᶠ x, M y x * g.T r x = h.T r y

/-- Both centered, and `g` can be converted to `h`. -/
structure Pushes (C : Tariff K) (g h : Gen K R) (b : ℝ) : Prop where
  left : g.Centered
  right : h.Centered
  exists_matrix : ∃ M, PushMatrix C g h b M

structure Close (C : Tariff K) (g h : Gen K R) (b : ℝ) : Prop where
  fwd : Pushes C g h b
  rev : Pushes C h g b

/-- Column price is counted on `sites`; all columns of the two summands are
disjoint on *every* such site. Can equivalently compare the supports in the
dense tensors. -/
structure Split (g : Gen K R) (sites : Finset Plane)
    (A B : Matrix R g.X K) : Prop where
  supp : g.supp ⊆ sites
  disjoint (p) (hp : p ∈ sites) (u v x y) :
    A u x ≠ 0 → B v y ≠ 0 → ¬ g.view.rel p x y
  total : g.T = A + B

end OAI.NumberTheory.HeckeWeil.T.Gen

namespace OAI.NumberTheory.BSD.RADCOM

/-- Concatenate the layouts in a list from left to right. Empty terminator. -/
def Layout.fold {τ : Type*} {E : Type*} (L : E → Layout τ) : List E → Layout τ
  | [] => empty
  | e :: l => L e ++ₗ Layout.fold L l

namespace Stamp

/-- Parameters for marking. `dir` points from left to right. -/
structure Decor (τ : Type) where
  alpha : τ → Type
  [finite : ∀ t, Fintype (alpha t)]
  [nonempty : ∀ t, Nonempty (alpha t)]
  site : τ → Plane
  dir : Plane
  unit : ‖dir‖ = 1

attribute [instance] Decor.finite Decor.nonempty

variable {τ : Type} {L M : Layout τ} {K : Type}

abbrev Decor.Let (D : Decor τ) (L : Layout τ) := L.Letters D.alpha

/-- `Gen` whose row index consists of layout letters. -/
abbrev Card (K : Type) (D : Decor τ) (L : Layout τ) :=
  Gen K (D.Let L)

namespace Decor

variable (D : Decor τ)

/-- Place layout letters. -/
def view (L : Layout τ) : View Plane (D.Let L) :=
  View.pi fun i => View.atom (D.site (L.tag i)) _

def spot (a : ℝ) : Plane := -(a • D.dir)

/-- Permutation sends letter `x` to letter `e.relabel x`. -/
def rename (e : Hom L M) (g : Card K D L) : Card K D M :=
  g.rows (e.relabel D.alpha).symm

variable [Field K]


/-- Unmodified quote: interpret layout legs as ordinary. -/
def quote {C : Tariff K} (P : Price Site C) (g : Card K D L) : WithBot ℝ :=
  P.score (((D.view L).prod g.view).map (cloud 1)) (g.s ∘ Prod.snd) g.tensor

def prod (g : Card K D L) (h : Card K D M) : Card K D (L ++ₗ M) :=
  (g.prod h).rows (pack L M D.alpha).symm

/-- Identity for layout `L` (layout letters exposed at zero). -/
def idCard (K : Type) [Field K] (L : Layout τ) : Card K D L :=
  Gen.wire K _ 0

/-- Tensor product over a list of layouts. -/
def prodList {E : Type*} (leg : E → Layout τ) (g : ∀ e, Card K D (leg e)) :
    (l : List E) → Card K D (Layout.fold leg l)
  | [] => D.idCard K empty
  | e :: l => D.prod (g e) (prodList leg g l)

/-- Sum over within-type permutations, recording the permutation at each mark. -/
def mark (a : ℝ) (g : Card K D L) : Card K D L :=
  let X := Hom L L
  { g.prod ((Gen.wire K X 0).prod (Gen.wire K X (D.spot a))) with
    T := Matrix.of fun u p =>
      if p.2.1 = p.2.2 then (D.rename p.2.1 g).T u p.1 else 0 }

/-- Rental for permutation marks. -/
def _root_.OAI.NumberTheory.BSD.RADCOM.Stamp.rent (a : ℝ) (L : Layout τ) : ℝ :=
  a * Real.log (Nat.card (Hom L L))

end Decor


/-! ## World-indexed cards -/

/-- Nonarchimedean tariffs, with rational scalars asymptotically free.
Asymptotic upper cost zero on all rationals implies asymptotic lower cost
zero on nonzero rationals by applying to the inverses. -/
structure Setup (K : Type) [Field K] [CharZero K] (I : Type 1) where
  u : Ultrafilter I
  C : I → Tariff K
  na : ∀ i, ¬ (C i).arch
  rat (q : ℚ) (ε : ℝ) (h : 0 < ε) : ∀ᶠ i in u, (C i).scalar q ≤ ↑ε

variable [Field K] {I : Type 1} {R : I → Type}

/-- Sites stay bounded. -/
def Caged (u : Ultrafilter I) (g : ∀ i, Gen K (R i)) : Prop :=
  ∃ B, ∀ᶠ i in u, ∀ p ∈ (g i).supp, ‖p‖ ≤ B

/-- Nonzero. -/
def Live (u : Ultrafilter I) (g : ∀ i, Gen K (R i)) : Prop :=
  ∀ᶠ i in u, (g i).T ≠ 0

variable [CharZero K]

def SeqClose (S : Setup K I) (g h : ∀ i, Gen K (R i)) (b : ℝ) : Prop :=
  ∀ c : ℝ, b < c → ∀ᶠ i in S.u, Gen.Close (S.C i) (g i) (h i) c

abbrev Setup.Pair (S : Setup K I) := Σ i, Price Site (S.C i)

/-- A sample, i.e., a joint ultrafilter on (index, price). -/
structure Spec (S : Setup K I) where
  u : Ultrafilter S.Pair
  map : u.map Sigma.fst = S.u

end Stamp
end OAI.NumberTheory.BSD.RADCOM
