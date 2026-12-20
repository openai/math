module
public import OAI.NumberTheory.BSD.RADCOM.C04.First.World
public import OAI.NumberTheory.BSD.RADCOM.C04.First.Rules

/-!
# Weak shifts

Allowance for an excess tending to zero, as needed in the first projection
of the diagram. Combined with a digit decreased width.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.First

open Filter Tape OAI.NumberTheory.HeckeWeil.AR C04 Topology

/-- Multiply matrix by digit scalar. -/
def IMat.thenDig {M : WeightPlan} {d e : Dim M} (A : IMat d e) (x : DI) :=
  A.mul (digitsMat e x)

variable {ι : Type} {U : Ultrafilter ι} {T : ι → First}
variable {d e : ∀ i, Dim (T i).M} {w u : ℝ}
variable (X : World U T d w) (Y : World U T e u)
variable (A : ∀ i, IMat (d i) (e i)) (x : DI) (s : ι → ℝ)

namespace World

/-- Projection. -/
abbrev proj := X.mat Y (fun i => (A i).thenDig x)

def dcut (x : DI) : X.L := X.cone.lim fun i => (T i).dcut (d i) x w

structure Projection : Prop where
  epi : (X.proj Y A x).Epi
  dcut (z : DI) (hz : 0 ≤ z) :
    (X.proj Y A x).map (X.dcut (x+z)) = Y.dcut z
  expand (S : ∀ i, (T i).L (d i) (w + s i)) :
    (X.proj Y A x).map (X.cone.lim (fun i => ((T i).drop (d i) (w+s i) w).map (S i))) =
      Y.cone.lim (fun i => ((T i).mat ((A i).thenDig x) (w+s i) u).map (S i))

end World

class ProjectionAPI : Prop where
  projection {ι : Type} {U : Ultrafilter ι} {T : ι → First} {d e} {w u}
    (X : World U T d w) (Y : World U T e u)
    {A : ∀ i, IMat (d i) (e i)} {x : DI} {s : ι → ℝ}
    (hu : 0 ≤ u) (hx : 0 ≤ x) (hw : u + DI.wt x = w)
    (hT : ∀ᶠ i in U, (T i).Valid)
    (hs : Tendsto s U (𝓝 0))
    (hn : ∀ᶠ i in U, 0 ≤ s i)
    (hA : ∀ᶠ i in U, (A i).Small (T i).K (s i))
    (hf : ∀ᶠ i in U, (A i).Full) :
    X.Projection Y A x s

  /-- Local preservation under projection by any epic matrix. -/
  delta_comap {ι : Type} {U : Ultrafilter ι} {T : ι → First} {d e} {w u}
    (X : World U T d w) (Y : World U T e u)
    {A : ∀ i, IMat (d i) (e i)} (he : (X.mat Y A).Epi)
    {F : NF} (hF : ∀ᶠ i in U, F ≤ (T i).big)
    {p} (v : Sector F (some p)) {t} (ht : 0 ≤ t) (y z : Y.L) :
    X.delta p F v t ((X.mat Y A).comap y) ((X.mat Y A).comap z) =
      t * len (X.mat Y A).ker + Y.delta p F v t y z

end OAI.NumberTheory.BSD.RADCOM.First
