module

public import OAI.NumberTheory.Langlands.BlochKato.World.Wheel
public import OAI.NumberTheory.Langlands.BlochKato.Descent.Wedge
public import OAI.NumberTheory.Langlands.BlochKato.Convolution.Track

/-!
# Merger of two cloths

Overlap a short-lane pattern with a translated pattern. At each group
point, choose an appropriate pattern on a common refinement of the
lanes. Scores combine on each resulting lane; activation slots vary
continuously. The new pattern realizes a covered slot in D8.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Descent

structure Load (ι κ : Type) where
  prev : κ → ι
  weight : κ → ℝ

def Load.take {ι κ : Type} (p : Load ι κ) (r : ι → ℝ) : κ → ℝ :=
  fun j => p.weight j * r (p.prev j)

end Descent

namespace World

open Analysis.Langlands

open Descent
open ArithmeticIntersections Packet

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
  {s : Stock E.R} (W : World C k B E r s)

structure Beam (ι : Type) where
  κ : Type
  [fintype : Fintype κ]
  z : W.Pattern κ
  l : Load ι κ
  r : Load ι κ

attribute [instance] Beam.fintype

variable {ι : Type} [Fintype ι]

structure Beam.Works (i : Bool) (x y : W.Pattern ι) (u : Set Wire)
    (g : TimeGroup (C.G k)) (S : W.Beam ι) : Prop where
  valid : S.z.Valid
  based : S.z.stitches.Based u
  l_pos (j) : 0 ≤ S.l.weight j
  r_pos (j) : 0 ≤ S.r.weight j
  span (a b : ι → ℝ) :
    S.z.span i (S.l.take a + S.r.take b) =
      mergeAge (x.span i a) (y.span i b) g
  lift : S.z.lift = S.l.take x.lift + S.r.take y.lift
  width : S.z.width = S.l.take x.width + S.r.take y.width
  temp (j) :
    S.z.temp j = (x.temp (S.l.prev j)).scale (S.l.weight j) +
      (y.temp (S.r.prev j)).scale (S.r.weight j)
  cover (P Q R : Chart (C.G k) ℝ) (hp : P.wire ∉ u) (hq : Q.wire ∉ u)
      (hr : R.wire ∉ u) (xp : Age.H (x.span i x.width) < P.width)
      (yq : Age.H (y.span i y.width) < Q.width) :
    Convolution.Covered W.stage.slots u g P Q R
      (W.activation i x P) (W.activation i y Q)
      (W.activation i x R) (W.activation i S.z R)

structure Ferry (i : Bool) (x y : W.Pattern ι) (u : Set Wire)
    (S : TimeGroup (C.G k) → W.Beam ι) : Prop where
  works (g) : Beam.Works W i x y u g (S g)
  continuous (Q : Chart (C.G k) ℝ) (hq : Q.wire ∉ u) :
    Continuous (fun g => W.activation i (S g).z Q)

class SalvageAPI : Prop where
  salvage {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
      {C : Reel K} {k : ℕ} {B E : Base} {r : Arith.Reversal B.R E.R}
      {s : Stock E.R} {W : World C k B E r s}
      {ι : Type} [Fintype ι] (i : Bool)
      {u v : Set Wire} (s : Local u) (t : Local v) (d : Disjoint u v)
      {x y : W.Pattern ι} (a : x.Valid) (b : y.Valid)
      (l : x.stitches.Based u) (r : y.stitches.Based v)
      (e : x.age = y.age)
      (fin : ∀ j, (Set.range (x.age j).sig).Finite) :
    ∃ S, W.Ferry i x y (u ∪ v) S

end World
end OAI.NumberTheory.Langlands.BlochKato
