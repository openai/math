module
public import OAI.NumberTheory.BSD.RADCOM.C05.Realize.Reel
public import OAI.NumberTheory.BSD.RADCOM.C05.Sat.Service

/-!
# Raw film interface

For a single photo of the orchard, raw diagrams at each lane and
each interval. Lengths have not been rescaled: multiply by `μ`
(the stage multiplier) for the conceptual absolute masses.
At nodes the diagrams of intervals are ready to be saturated.
We supply left-exact sequences from interval concatenation (here
only required with leftmost term bottom), and identification of the
total interval with the sum of lane diagrams.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Realize

open Sheet OAI.NumberTheory.HeckeWeil.AR Law Energy Sat Filter Topology

variable {v : Dims kindBlocks} {O : Orchard v} {n : ℕ}

section

variable {T : Tower} {C : Sheet} [C.Length] [C.Linear KB] {k : Kinds}

/-- One padding level. -/
structure Raw (p : Photo O n) (μ : ℝ) (P : ProbeCoords (jointDims n))
    (d : Dial k) (r : Finset ℕ)
    (R : p.lane.α → Grid T C) (S : O.Term → O.Term → Grid T C) : Prop where
  reg (i) : (R i).Regular ((k.coord r).all true)
  cuts (i) : (R i).Cuts ((k.coord r).all true)
  rk (i) {F A} : (k.coord r).IsFace F → (k.coord r).Valid true A →
    μ * ((R i).X F A).rk = p.lane.w i * (k.coord r).cap F (A + P.lift (p.color i))
  ready {a b} : O.Interval p.stage a b → Ready d r (S a b)
  left {a b} : O.Interval p.stage a b →
    Left ((k.coord r).dom true) (S ⊥ a) (S ⊥ b) (S a b)
  total : ∃ f sh, (S ⊥ ⊤).Iso ((k.coord r).dom true) (Grid.stack sh R) f
  point {a b} : O.Interval p.stage a b →
    ∀ ⦃F A⦄, (k.coord r).Point F → (k.coord r).Valid true A →
      μ * ((S a b).X F A).rk =
        (O.r p.stage b - O.r p.stage a) * (k.coord r).cap F (k.coord r).I
  curve {a b} : O.Interval p.stage a b →
    ∀ ⦃F c x A⦄, Tangent k r F c x → (k.coord r).Valid true A →
      Tendsto (fun i => μ * len (spin (S a b) F A (d.v r F) i).ker)
        atTop (𝓝 ((k.coord r).cap F (k.coord r).I *
          O.call p.stage a b (p.Z.probe (sample P c x)) (A.quad x)))

/-- All levels. -/
structure Negative [C.Tensor] (Y : PadGrid T C)
    (p : Photo O n) (μ : ℝ) (P : ProbeCoords (jointDims n))
    (d : Dial k) (s pad : Finset ℕ)
    (R : p.lane.α → PadGrid T C) (S : O.Term → O.Term → PadGrid T C) : Prop where
  pos : 0 < μ
  raw {a} : a ⊆ pad → Raw p μ P d (s ∪ a)
    (fun i => (R i).grid a) (fun l u => (S l u).grid a)
  split {a b} : O.Interval p.stage a b → (S a b).Split (k.coord s) true pad Y

end

/-- Calls and diagram realization at raw levels on a grove. -/
class Exposure : Prop where
  get {T : Tower} [T.Laws]
      {C : Sheet} [C.Length] [C.Complete] [C.Ab] [C.Tensor] [C.Rectangle]
      [C.ProductLength] [C.Biexact] [C.Linear KB] [C.Compatible KB]
      {W : World T C} [W.Good]
      {v} {G : Post.Grove C v} (ok : G.OK W)
      (room : ∀ c, ∃ i ∈ W.pool \ G.work, W.k i = c) :
    (G.orchard W).Calls ∧
      ∀ ⦃s pad : Finset ℕ⦄, Disjoint s pad →
        (s : Set ℕ) ⊆ W.pool \ G.work → (pad : Set ℕ) ⊆ W.pool \ G.work →
        ∀ ⦃n⦄ ⦃P : ProbeCoords (jointDims n)⦄, P.Fits W.k → P.axes ⊆ s →
          ∀ p : Photo (G.orchard W) n, ∃ μ, ∃ d : Dial W.k, ∃ R S,
            Negative W.toPadGrid p μ P d s pad R S

end OAI.NumberTheory.BSD.RADCOM.C05.Realize
