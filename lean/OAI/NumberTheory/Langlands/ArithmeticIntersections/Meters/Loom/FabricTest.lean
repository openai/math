module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.BoltWidth
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Etch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.Fabric.FabricRecord

/-!
# Loom: idle-padded tests
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter Patchwork _root_.MeasureTheory Conservatory
open scoped Ac PF.PrimeCentral _root_.Topology Classical

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {c : Conservatory B} {p : Nat.Primes} {s : ℕ}
variable {X Y K J : Type} [Finite X] [Finite Y]

abbrev Textile (c : Conservatory B) (p : Nat.Primes) (s : ℕ) (X K : Type) [Finite X] :=
  Fabric ((c.X s).localD p) X K

structure Snug (s : ℕ) (w : Plane → ℝ) : Prop where
  depth : IsDepth w
  zero : w 0 ≤ 0
  lip : ∀ q q', w q ≤ w q' + reach s * |q.re - q'.re|

variable [VerticalSystem] (y : c.space p s → Measurements.Reading p (Option X)) (w : Plane → ℝ)

def stamp (f : Y → Option X) : Web ((c.X s).localD p) Y :=
  fun u => ((cell c s u).c s).test c.ap 0 ((y u).pull f) w

@[implicit_reducible] def eyelet : Textile c p s X Unit where
  tag _ := ()
  raw := stamp y w some
  pad := stamp y w

variable [TestAPI] (ok : ∀ u, (y u).Valid) (h : Snug s w)
include h ok

lemma stamp_back {I : Type} [Finite I] (f : Y → Option X) (g : I → Y) (u) :
    back _ ((stamp y w f u).pull g) = stamp y w (f ∘ g) u := by
  erw [back,sup_comm]
  unfold stamp
  rw [← Measurements.Reading.pull_pull]
  exact ((cell c s u).c s).test_pull _ _ _ ((ok u).pull _) h.depth |>.symm


lemma eyelet_tight : (eyelet y w).Tight (c.ceiling s) where
  idle {L I _ _ f g} e u := by
    simp only [eyelet, stamp_back y w ok h]
    rw [show f ∘ g = id ∘ fun _ => none from funext e, ← stamp_back y w ok h]
    simp [State.pull_const,back]
  run {L I _ _ f g} a _ e _ u := by
    simp only [eyelet, stamp_back y w ok h]
    rw [show f ∘ g = some ∘ a from funext e]
  guard f u := by
    let e := cell c s u
    change Mosaic ((e.c s).D.records (e.fence s) id) (stamp y w f u)
    rw [e.fence_records]
    exact e.mosaic_test s ((ok u).pull _) h.depth h.zero h.lip

end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
