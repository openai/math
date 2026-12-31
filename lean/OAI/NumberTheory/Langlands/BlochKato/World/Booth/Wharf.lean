module

public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.Payout

/-!
# Horizontal inputs and their nuisance wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open scoped Pointwise
open Descent Section Fam

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}

local notation "G" => C.G k
local notation "J" => Chart G Early

open _root_.Filter _root_.Topology

variable [LMS.CompletionTheory.{0}] [BasicAPI]
variable {b : W.Booth T} {i : Bool}

local notation "Gₜ" => TimeGroup G
local notation "Cash" => W.Basket T

open Convolution

open Lab EN
variable {h : Heat W.Ext} {A Y : Lab finiteKit}

local notation "Δ" => b.kit h

variable [Fintype T.Bad]

/-- We only need the support of the horizontal *approximating* keels;
it may be larger than the original support. -/
structure Wharf (b : W.Booth T) (h : Heat W.Ext) (i : Bool)
    (u : Set Wire) (w : Shelf b.F (!i)) : Prop where
  path : ∃ (H : ℕ → b.Keel (!i)) (m : ℕ → Shelf b.F (!i)),
    Tendsto m atTop (𝓝 w) ∧ ∀ n, (H n).u ⊆ u ∧ b.Tender h i (H n) (m n)

namespace Wharf

variable {u : Set Wire} {w : Shelf b.F (!i)} (a : b.Wharf h i u w)
include a

theorem mono {v} (s : u ⊆ v) : b.Wharf h i v w :=
  let ⟨H,m,t,l⟩ := a.path
  ⟨H,m,t,fun n => ⟨(l n).1.trans s,(l n).2⟩⟩

theorem full : Full w :=
  let ⟨_,_,t,l⟩ := a.path
  full_limit t (Eventually.of_forall fun n => (l n).2.full)

end Wharf
theorem Exchange.wharf [Kit.SiteAPI] [b.F.Sound] [AxisAPI]
    (e : b.Exchange h) (i) (p : Mark.Place A) (z : (Δ).remote.Refs A) :
    ∃ u, Local u ∧ b.Wharf h i u (b.chestPay h (!i) p z) := by
  obtain ⟨H,m,t,l⟩ := e.liquid (e.orchard.paired (!i) p z)
  exact ⟨_, Local.iUnion_countable (fun n => (H n).path.near),
    ⟨H,m,t,fun n => ⟨Set.subset_iUnion (fun n => (H n).u) n,l n⟩⟩⟩

end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
