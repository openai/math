module

public import OAI.NumberTheory.Langlands.BlochKato.Kit.Flywheel
public import OAI.NumberTheory.Langlands.BlochKato.World.Wheel
public import OAI.NumberTheory.Langlands.BlochKato.World.Booth.LampsAPI
public import OAI.NumberTheory.Langlands.BlochKato.World.Fires
public import OAI.NumberTheory.Langlands.BlochKato.Slim

/-!
# Sparking a D9 cloth

Represent the fire test by the slim activation of a pair of cloths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace World.Booth

open ArithmeticIntersections Packet Mark Section

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} {W : World C k B E r s} [HaveMarker]
  {T : Surface (C.G k)}

open Lab EN Descent

variable [LMS.CompletionTheory.{0}] [Fam.BasicAPI]
    (b : W.Booth T) (h : Heat W.Ext)
    (F : W.Fleet h) (i : Bool)
    {Y Z : ALab finiteKit}
    (p : Pulse (C.G k) (C.A k) Y Z) (d : Kit.Dais Y Z)

structure Spark (q : Dial W.Ext) (x y : W.Pattern (C.A k)) (ε : ℝ) : Prop where
  trims : q.Trims ((b.kit h).hum d 1) ((b.kit h).hum d (-1))
  near : dist ((b.kit h).dubbed q) ((b.kit h).hum d 1) ≤ ε
  valid_x : x.Valid
  valid_y : y.Valid
  age_x : x.age = Kit.groove p
  age_y : y.age = Kit.groove p
  lift : y.lift = x.lift
  based_x : x.stitches.Based d.place.wires
  based_y : y.stitches.Based d.place.wires
  temp_x (j) : x.temp j = (b.kit h).dubbed q
  temp_y (j) : y.temp j = d.gate p j • (b.kit h).dubbed q
  win : ∃ c : ℝ, ∀ P : Pack, P.wire ∉ d.place.wires → c < P.size →
    W.WindPayment h F Y d.y P ε
      (y.stitches.slim W.fresh.emb (!i) W.stage 0 P)
      (x.stitches.slim W.fresh.emb (!i) W.stage 0 P)

class SparkAPI : Prop where
  sparks {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
      {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
      {s : Stock E.R} {W : World C k B E r s} [HaveMarker] [E.Valid]
      {T : Surface (C.G k)} [LMS.CompletionTheory.{0}] [Fam.BasicAPI]
      {b : W.Booth T} {h : Heat W.Ext} (l : b.Lit h) (v : (b.kit h).Valid)
      {ℓ : Nat.Primes} {D : ℕ → C.Encoder ℓ} {ρ : ℕ → ℝ}
      {L : ℝ} {F} (f : W.FiresAux h D ρ L F)
      {i : Bool} {Y Z : ALab finiteKit} (hy : WordFree ℓ.val k Y) (hz : 1 < Nat.card Z)
      {N} {p : Pulse (C.G k) (C.A k) Y Z} (hp : p.Eligible (D N) i (ρ N * L))
      (d : Kit.Dais Y Z) {ε : ℝ} (pos : 0 < ε) :
    ∃ q x y, Spark b h F i p d q x y ε

end World.Booth
end OAI.NumberTheory.Langlands.BlochKato
