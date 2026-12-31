module

public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Price
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Divisor
public import OAI.NumberTheory.Langlands.MPZoom
public import OAI.NumberTheory.Langlands.FreshChart
public import OAI.Analysis.Langlands.AgeBasic

/-!
# Convolution of packet prices

Main interface for our version of FC9 sw-prices:D8. Slots have
the orientation of constraints; rank and price use **total** units.
Inequality in centered units (`ConvolutionBound`), for a comparatively
general class of tracks (to handle the D3 arguments in the same
framework, even with horizontal catalyst expressions).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Convolution

open Analysis.Langlands Langlands

open Langlands.ArithmeticIntersections.Packet Langlands.TimeGroup Set Filter _root_.MeasureTheory
open scoped Pointwise Topology NNReal ENNReal

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G] [CompactSpace G]
variable {S : Space}

section
variable {ι : Type} (A : Slots G ι S)

/-- Same recipe on two charts, with marker support in u.
Each atom is a unary divisor (slots included) conditioned by a
marker cut. Binary meets and arbitrary joins are allowed. We represent
all subobjects of charts by cuts containing their base denominations. -/
inductive Generated (u : Set Wire) (P Q : Chart G ι) : Cut S → Cut S → Prop where
  | atom (D : A.Divisor) (E : Cut S) (he : E ≤ Cut.unit) (heu : Supports u E) :
      Generated u P Q
        (D P ⊗ᵤ E ⊔ (A.obj P).lo)
        (D Q ⊗ᵤ E ⊔ (A.obj Q).lo)
  | slot (f : MP G ι) (E : Cut S) (he : E ≤ Cut.unit) (heu : Supports u E) :
      Generated u P Q
        (A.slot P f ⊗ᵤ E ⊔ (A.obj P).lo)
        (A.slot Q f ⊗ᵤ E ⊔ (A.obj Q).lo)
  | bot : Generated u P Q (A.obj P).lo (A.obj Q).lo
  | sup {x x' y y'} (hx : Generated u P Q x x') (hy : Generated u P Q y y') :
      Generated u P Q (x ⊔ y) (x' ⊔ y')
  | inf {x x' y y'} (hx : Generated u P Q x x') (hy : Generated u P Q y y') :
      Generated u P Q (x ⊓ y) (x' ⊓ y')
  | span {α : Type} {x y : α → Cut S} (h : ∀ i, Generated u P Q (x i) (y i)) :
      Generated u P Q
        (Cut.span x ⊔ (A.obj P).lo)
        (Cut.span y ⊔ (A.obj Q).lo)

/-- Lower witness condition for a merged constraint Z.
It must be covered by the X prescription itself (now at larger width) plus
mixed atoms: wherever their marker cut asks separately for two slots,
we may demand the slot at summed age (transporting the second across
the specified center k). The impredicative cover means simply "≤ span". -/
def Covered (u : Set Wire) (k : TimeGroup G) (P Q R : Chart G ι)
    (X Y X' Z : Cut S) : Prop :=
  ∀ B : Cut S, X' ≤ B →
    (∀ E : Cut S, E ≤ Cut.unit → Supports u E →
      ∀ f g : MP G ι, f.mass < P.width → g.mass < Q.width →
        A.slot P f ⊗ᵤ E ≤ X →
        A.slot Q g ⊗ᵤ E ≤ Y →
        A.slot R (f + g.zoom k⁻¹) ⊗ᵤ E ≤ B) → Z ≤ B

end

/-- Charts at which track data will be inspected. For convenience we use
only base gauges on a single fresh epoch i. Also keep packet wires outside
a local set banned (including marker supports). -/
structure Good (i : ℝ) (banned : Set Wire) (P : Chart G ℝ) : Prop where
  fresh : P.Fresh 0
  epoch : ∀ a ∈ P.base.support, a = i
  away : P.wire ∉ banned

/-- A track gives constraints across packet widths. Data:
local marker support; constraints (in slot convention); separate
price function; threshold width d₀; measurement width d.
Three claimed numbers: size t, centered price b, width slope μ. -/
structure Track (G : Type) [TopologicalSpace G] [MeasurableSpace G] (S : Space) where
  u : Set Wire
  X : Chart G ℝ → Cut S
  p : Cut S → EReal
  d₀ : ℝ
  d : ℝ
  t : ℝ
  b : ℝ
  μ : ℝ

def Track.pay (L : Track G S) (w : ℝ) : ℝ := L.b + (w - L.t) * L.μ

variable (A : Slots G ℝ S)

/-- Track hypotheses. The cap prevents the constraint from containing
horizontal bulk; its degree fits even when width is decreased slightly.
Pricing is affine in width here. -/
structure Track.Valid (L : Track G S) (i : ℝ) (banned : Set Wire) : Prop where
  support : L.u ⊆ banned
  nonneg : 0 ≤ L.d₀
  wide : L.d₀ < L.d
  gen {P Q} : Good i banned P → Good i banned Q → L.d₀ < P.width → L.d₀ < Q.width →
    Generated A L.u P Q (L.X P) (L.X Q)
  cap {P} : Good i banned P → P.width = L.d →
    ∃ D : A.Divisor, D.deg ≤ L.d₀ ∧ L.X P ≤ D P
  size {P} : Good i banned P → P.width ∈ Ioc L.d₀ L.d →
    (A.obj P).size (L.X P) = L.t
  price {P} : Good i banned P → P.width ∈ Ioc L.d₀ L.d →
    L.p (L.X P) = L.pay P.width

/-- Problem combining two tracks at one placement of right references.
Here p is the price for the combined references (both in the merged
track and in the product packets). -/
structure Mix (G : Type) [TopologicalSpace G] [MeasurableSpace G] (S : Space) where
  banned : Set Wire
  i : ℝ
  L : Track G S
  R : Track G S
  p : Cut S → EReal
  C : ℝ

namespace Mix

def u (M : Mix G S) : Set Wire := M.L.u ∪ M.R.u
def width (M : Mix G S) (k : TimeGroup G) : ℝ := M.L.d + Age.u k * M.R.d
def size (M : Mix G S) (k : TimeGroup G) : ℝ := M.L.t + Age.u k * M.R.t
def pay (M : Mix G S) (k : TimeGroup G) : ℝ :=
  (M.width k - M.size k) * (M.L.μ + M.R.μ)

structure Valid (M : Mix G S) (h : S.Gauge) : Prop where
  epoch : M.i < 0
  local_exclusions : Local M.banned
  left : Track.Valid A M.L M.i M.banned
  right : Track.Valid A M.R M.i M.banned
  disjoint : Disjoint M.L.u M.R.u
  price : Price.Sound M.p h M.u M.C
  sum : Price.SumLaw M.p M.L.p M.R.p M.L.u M.R.u
  reset : ∃ passive, Price.Reset M.p h M.u passive ∧
    ∀ P : Chart G ℝ, P.Fresh 0 → 0 < P.width → passive (A.obj P)

/-- Pointwise merged price lower bound with coverage witness. -/
def Wins (M : Mix G S) (k : TimeGroup G) (a : ℝ) : Prop :=
  ∀ P Q R, Good M.i M.banned P → Good M.i M.banned Q → Good M.i M.banned R →
    P.width = M.L.d → Q.width = M.R.d → R.width = M.width k →
      ∃ Z : Cut S, (A.obj R).Has Z ∧ (A.obj R).size Z = M.size k ∧
        Supports (insert R.wire M.banned) Z ∧
        Covered A M.banned k P Q R (M.L.X P) (M.R.X Q) (M.L.X R) Z ∧
        ((a + M.pay k : ℝ) : EReal) ≤ M.p Z

end Mix

/-- The price convolution principle used in descent.
Proved for positive null U. The center k places track R with the age
factor u(k) (see `Covered` for the precise lower witness used). -/
def ConvolutionBound (h : S.Gauge) (U : Age G) : Prop :=
  ∀ M : Mix G S, M.Valid A h → ∀ f : TimeGroup G → ℝ,
    (∀ k, M.Wins A k (f k)) → Integrable (fun k => U k * f k) (kappa G) →
      ∫ k, U k * f k ∂kappa G ≤ Age.H U * M.L.b + Age.V U * M.R.b

end OAI.NumberTheory.Langlands.BlochKato.Convolution
