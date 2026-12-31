module

public import OAI.NumberTheory.Langlands.BlochKato.Motif.Eval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Divisor
public import OAI.NumberTheory.Langlands.PacketSat

/-!
# Small crops and width asymptotics for motifs (D6)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Motif

open Analysis.Langlands Langlands

open Langlands.ArithmeticIntersections.Packet Filter
open scoped Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {J : Type} [LinearOrder J] {S : Space} (T : Stage G J S) (k : J)

structure Requests (M : Motif G (Cut S)) (s : Set Wire) : Prop where
  fits : M.Fits
  partition : M.Partition
  local_ : Local s
  based : M.Based s
  clear : M.Clear T k

/-- Widening along fresh vertical packets disjoint from background support. -/
def wide (s : Set Wire) (Q : Chart G J) : Filter Pack :=
  comap (fun p => (p.size : ℝ)) atTop ⊓ 𝓟 {p | p.wire ∉ insert Q.wire s}

def ClearOf {A : Slots G J S} (D : A.Divisor) (i : J) : Prop :=
  ∀ (P : Chart G J) (f : Profile G), D.deg + f.mass < P.width →
    D P ⊓ A.slot P (.single i f) = (A.obj P).lo

variable (M : Motif G (Cut S)) (s : Set Wire) (Q : Chart G J) (H : Cut S) (B : T.slots.Divisor)

structure Enclosure : Prop where
  fresh : Q.Fresh k
  apart : Q.wire ∉ s
  has : (T.slots.obj Q).Has H
  below : H ≤ B Q
  cap_clear : ClearOf B k
  fits : B.deg + M.cap.H < Q.width
  support : Supports (insert Q.wire s) H
  null : (T.gauge k).cut H = 0

/-- Active price. -/
def fee : ℝ := ((T.gauge k).cut (M.slot T.slots k Q ⊔ H)).toReal

/-- Wide square rank expansion. -/
structure Expansion : Prop where
  rank_slot :
    (T.slots.obj Q).size (M.slot T.slots k Q ⊔ H) =
      M.mean.H + (T.slots.obj Q).size H
  finite : (T.gauge k).cut (M.slot T.slots k Q ⊔ H) < ⊤
  tendsto :
    Tendsto (fun p : Pack =>
        (T.slots.box p.chart Q).size (M.square T.slots p.chart Q H) -
          p.size * (M.mean.H + (T.slots.obj Q).size H))
      (wide s Q) (𝓝 (M.fee T k Q H))

/-- Horizontal price drop and lossless double kernel. -/
structure Crops (ε : ℝ) (Z : MP G J) : Prop where
  price :
    |M.fee T k Q H - M.fee T k Q (H ⊔ T.slots.slot Q Z) - Z.mass * M.mean.V| ≤ ε * Z.mass
  lossless (Y : T.slots.Divisor) (hd : ∀ i ∈ Z.support, ClearOf Y i) :
    ∀ᶠ p in wide s Q,
      (T.slots.box p.chart Q).size
        (M.square T.slots p.chart Q H ⊓
          (T.slots.obj p.chart).rect (T.slots.obj Q) (Y p.chart) (T.slots.slot Q Z)) ≤ ε * Z.mass

/-- Scalar affine pricing input. -/
def ScalarLaw : Prop :=
  ∀ f : Age G, 0 ≤ f → f.Compact → ∃ c : ℝ, ∀ Q : Chart G J, Q.Fresh k → f.H < Q.width →
    (T.gauge k).cut (T.slots.slot Q (.single k f.toProfile)) < ⊤ ∧
    ((T.gauge k).cut (T.slots.slot Q (.single k f.toProfile))).toReal = Q.width * f.V + c

structure Law : Prop where
  expansion {M : Motif G (Cut S)} {s} (hm : M.Requests T k s) {Q H B}
      (hw : M.Enclosure T k s Q H B) :
    M.Expansion T k s Q H
  crop {M : Motif G (Cut S)} {s} (hm : M.Requests T k s) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c : ℝ in 𝓝[>] 0, ∃ z : Profile G, z.mass = c ∧
      ∀ Q H B, M.Enclosure T k s Q H B → B.deg + M.cap.H + c < Q.width →
      ∀ i, i < k → ClearOf B i → M.Crops T k s Q H ε (.single i z)

/-- Interface. Intended proof uses P1 Stabilization (including general
matched-cylinder pricing), arrow/divisor theory. -/
class Pricing : Prop where
  law {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [T2Space G] [SecondCountableTopology G]
    {J : Type} [LinearOrder J] [Uncountable J] [NoMinOrder J] [NoMaxOrder J]
    {S : Space} (T : Stage G J S) (k : J)
    (hT : T.Indisc) (hsat : Sat S) (hp : ScalarLaw T k) : Law T k

end OAI.NumberTheory.Langlands.BlochKato.Motif
