module
public import OAI.NumberTheory.EllipticRank.Gate.Theater
public import OAI.NumberTheory.EllipticRank.ANG.SKU
public import OAI.NumberTheory.EllipticRank.Arrow.Lyric
public import OAI.NumberTheory.EllipticRank.Inv.Contract

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate
open OAI.NumberTheory.RankCircuits DeskTheory Gems ANG
open Arrow (Duo)

abbrev Stage.Pair (t : Stage) (r : Shard) := Duo (t.S r)

namespace Theater
variable (t : Theater)

/-- Entropy normalization for ingress SKU (alignment per lane group). -/
def base := (t.n : ℝ) * Nat.card t.D / t.ratio

/-- A selected SKU and benchmarks in register units. -/
structure Item where
  sku : SKU t.K (t.D ⊕ t.D)
  width (a) : sku.width a ≤ t.n * (t.width - (t.N : ℝ)⁻¹^100)
  band (c) (hc : c ∈ sku.stripes) : c.band.b ≤ 2 * c.band.a
  h : ℝ
  e : ℝ
  supply : sku.Supply t.P (h * (base t * t.n)) (e * base t)
  h_le : h ≤ (t.I.G : ℝ) ^ 4
  e_lo : 0 ≤ e
  e_le : e ≤ (t.I.G : ℝ) ^ 4

abbrev Packet (A : Type) := Flow.Packet t.P.flow A

/-- Packet entropy rate. -/
abbrev Pe {A : Type} (r : Shard) (p : t.Packet A) := t.P.flow.e p.desk / t.E r

/-- Packet height. -/
abbrev Ph {A : Type} (r : Shard) (p : t.Packet A) := t.P.flow.ht p.desk / t.Z r

/-- Any extra ordinary inputs. -/
structure Sidecar (r : Shard) where
  Aux : Type
  alphabet : Aux → Type
  [finite (a) : Finite (alphabet a)]
  [inh (a) : Nonempty (alphabet a)]
  packet : (a : Aux) → t.Packet (alphabet a)
  rate_le (a) : t.Pe r (packet a) ≤ (t.I.M : ℝ)^4
  cost_le (a) : t.Ph r (packet a) ≤ (t.I.M : ℝ)^4

attribute [instance] Sidecar.finite Sidecar.inh

end Theater

/-- Cash test lot. Use `Stage.adjust` to instantiate shapes at any shard count.
Noise keys may include `none` (fresh full register pair). -/
structure Demand (t : Stage) (U : Type) (roll : Inv.Roll) where
  src : Shape (t.g .one)
  dst : roll.Ω → Shape (t.g .one)
  noise : SlotList (Option U)
  test : (j : roll.Ω) →
    (src.prod (.pi fun _ : noise.I => t.Pair .one)).Hom (dst j)
  src_le : src.vol ≤ t.I.M
  dst_le (j) : (dst j).vol ≤ t.I.M
  noise_le : noise.size ≤ t.I.M

/-- Any finite list of desired markers and test lots, plus extra families. -/
structure Script extends Theater where
  U : Type
  [finiteItem : Finite U]
  item : U → toTheater.Item
  roll : Inv.Roll
  J : Type
  [finiteDemand : Finite J]
  demand : J → Demand toStage U roll
  side : (r : Shard) → toTheater.Sidecar r

attribute [instance] Script.finiteItem Script.finiteDemand

namespace Script

variable (t : Script)

/-- Keys addressed directly by register queries. Gate marker available
also on non-gates, without the gate guarantees of Voice. -/
inductive Mark (t : Script)
  | mask (u : Option t.U)
  | gate (G : t.stock.Table)

/-- Null key shapes. -/
abbrev Stub := { a : Shape.Code (t.g .one) // a.shape.vol ≤ t.I.M }

/-- Primitive tokens. -/
inductive Key (t : Script)
  | mark (m : t.Mark)
  | win (j : t.J)
  | nil (a : t.Stub)

abbrev source (r : Shard) (j : t.J) := t.adjust r (t.demand j).src

abbrev cat (r : Shard) : Catalog (t.g r) where
  Key := t.Key
  shape
    | .mark _ => t.Pair r
    | .win j => t.source r j
    | .nil a => t.adjust r a.val.shape
  Aux := (t.side r).Aux
  auxSym := (t.side r).alphabet

abbrev read (r : Shard) :
    Rename (Arrow.aln (t.S r) t.Mark) (t.cat r).tokens.Sym where
  slot m := .key (.seed (.mark m))
  alphabet _ := .refl _

/-- Coupon with requested tests. -/
abbrev request (r : Shard) (j : t.J) (S : ℝ) :
    Inv.Coupon (t.cat r) t.roll where
  src := t.source r j
  fog := .pi fun _ : (t.demand j).noise.I => t.Pair r
  noise := SlotList.wrap (t.cat r) ((t.demand j).noise.map fun u => Key.mark (.mask u))
  dst i := t.adjust r ((t.demand j).dst i)
  test := (t.demand j).test
  S := S
