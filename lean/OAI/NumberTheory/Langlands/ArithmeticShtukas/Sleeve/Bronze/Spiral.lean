module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.ReactorLaw
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve.Auric.Inertial.Bimetal

/-! # The spiral setting

One state collects all the data requested from the station at this
tick. We reserve the right to work sufficiently far in negative ticks,
then sufficiently small tolerance δ after all requests (including
neighboring tick s), then get an arbitrary station reply.
-/
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Sleeve

open LatticeModifications Emission Reservoir _root_.CategoryTheory
open scoped Water CloudYears
variable [WaterLaw] {K : Ac.{0}} [Tensor K] {ι : Type} {S : Theme ι}
  {A : ι → Cloud} [∀ i, QLinear (A i).C] {U : UFrame ι}

open UpperHalfPlane (I)
open Sweep Cache Mountain
variable [MintLaw] [DG.RoofLaw] [Probe.PricingAPI]
variable {M : Type} [GeneralizedBooleanAlgebra M] [U.CI]
variable {b : Bronze K S A U M}

namespace Bronze

open Filter Topology

variable (b)

structure Socket where
  live : b.Active
  X : b.X.Inertial
  Y : b.Y.Inertial
  payX : X.fee = b.feeX
  payY : Y.fee = b.feeY
  spinX : X.Spun
  spinY : Y.Spun

/-- Challenge parameters, after tick but before request. -/
structure Ask where
  w : Width
  cost : ℝ
  s : ℚ
  η : ℝ
  ε : ℝ
  k : ℕ
  big : 16 ≤ cost
  eta : 0 < η
  eps : 0 < ε
  nat : 0 < k

/-- State after station reply. -/
structure Spiral extends Ask where
  δ : ℝ
  τ : Mountain.Task M
  y : ℚ
  ξ : ℝ
  pos : 0 < δ
  gap : s ≤ τ.label - 1
  gas : b.Fueled w τ.label δ cost k τ y ξ

variable {b}
namespace Spiral

abbrev t (a : b.Spiral) := a.τ.label

/-- Filter of late ticks and cheap replies. -/
def field (b : Bronze K S A U M) : Filter b.Spiral where
  sets := {S | ∀ᶠ t in atBot, ∀ c : Ask, ∀ᶠ δ in 𝓝[>] 0,
    ∀ a : b.Spiral, a.t = t → a.toAsk = c → a.δ = δ → a ∈ S}
  univ_sets := Eventually.of_forall fun _ _ => Eventually.of_forall fun _ _ _ _ _ => trivial
  sets_of_superset h sub := Eventually.mono h fun _ ht c =>
    (ht c).mono fun _ f a i j k => sub (f a i j k)
  inter_sets h k := (Eventually.and h k).mono fun _ ⟨m,n⟩ c =>
    ((m c).and (n c)).mono fun _ ⟨f,g⟩ a t d e => ⟨f a t d e, g a t d e⟩

omit [U.CI] [DG.RoofLaw] [Probe.PricingAPI] in
theorem enter {P : b.Spiral → Prop} :
    (∀ᶠ a in field b, P a) ↔ ∀ᶠ t in atBot, ∀ c : Ask, ∀ᶠ δ in 𝓝[>] 0,
      ∀ a : b.Spiral, a.t = t → a.toAsk = c → a.δ = δ → P a := Iff.rfl

abbrev Glows (a : b.Spiral) (p : b.Socket) : Prop :=
  p.X.Kindle p.Y b.o.d b.r a.w a.t a.s a.cost a.η a.ε a.k

end Spiral

theorem run (live : b.Active)
    (step : ∀ p : b.Socket, ∀ᶠ a in Spiral.field b, a.Glows p) : b.Reactor := by
  intro X Y payX payY spinX spinY
  let p : b.Socket := ⟨live, X, Y, payX, payY, spinX, spinY⟩
  obtain ⟨T, found⟩ := eventually_atBot.1 (Spiral.enter.1 (step p))
  use T
  intro t ht w
  obtain ⟨cost, big, reply⟩ := live.fuel w t
  refine Auric.Inertial.leads ?_ ?_ big ?_
  · rw [payY]; exact live.side
  · rw [payY]; exact live.quiet
  intro s gap η ε eta eps k nat
  let c : Ask := ⟨w,cost,s,η,ε,k,big,eta,eps,nat⟩
  obtain ⟨δ, make, pos⟩ := ((found t ht c).and self_mem_nhdsWithin).exists
  obtain ⟨τ,y,ξ,gas⟩ := reply δ pos k nat
  have tick := gas.tick
  subst t
  exact make ⟨c, δ, τ, y, ξ, pos, gap, gas⟩ rfl rfl rfl
