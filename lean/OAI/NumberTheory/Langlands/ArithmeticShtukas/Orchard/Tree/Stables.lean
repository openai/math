module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Orchard.Tree.Basket
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.Stay
import OAI.NumberTheory.Langlands.LatticeModifications.Bounce

/-!
Harvest in a mild county.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Supply Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Orchard.Tree

open Tender

variable [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {W : WireSys B.N} (t : Tree g K B W)

variable {t} {c : County g K I} {x : _root_.OAI.NumberTheory.Langlands.LatticeModifications.Ramp g.clock I}

omit [VelocityKit] in
lemma Located.matches_port (h : t.Located) (hs : c.Stable U) (x) : t.Matches U c x where
  good := hs.good
  same w := hs.bank_port _ w (h.prime _) (h.theta _) x

variable (t)

/-- The actual terrain family at one port. -/
abbrev lands (w : c.Port) (k : w.d.p ∉ g.S₀) (x) :=
  w.terrains (t.scope ⟨w.d,k⟩) x

variable {t}

omit [VelocityKit] in
lemma Located.fitting (h : t.Located) (hs : c.Mild U x) (w : c.Port) :
    Terrain.Fitting U x.shape (t.lands w (hs.stable.good w) x) :=
  hs.fitting _ w (h.prime _)

lemma Located.feeds (h : t.Located) (hs : c.Stable U) (b : U.Branch V)
    (w : c.Port) (k : w.d.p ∉ g.S₀) (x) :
    Feeds (fun i => WireSys.Junction.along (b.over i) (fun _ => t.turn ⟨w.d,k⟩)) b x.shape
      (t.purse c x) (actual (t.o ⟨w.d,k⟩) (t.lands w k x ∘ b.base)) :=
  fun _ _ _ _ _ p q => p.actual_along (fun _ => t.turn ⟨w.d,k⟩)
    ((h.matches_port hs x).pass.mp q w)

end Orchard.Tree
end OAI.NumberTheory.Langlands.ArithmeticShtukas
