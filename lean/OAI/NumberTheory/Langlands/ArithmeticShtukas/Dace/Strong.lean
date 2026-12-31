module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace.JointYear

/-!
# Chest earning in all mints
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace

set_option backward.isDefEq.lazyProjDelta false
open LatticeModifications Supply PIT Emission Cuisine Tide Stereo Cache
open Podium Galley DG _root_.CategoryTheory Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o}
variable {M : Type} [GeneralizedBooleanAlgebra M]

variable {t : Twin} {p : JointTest a t} {v : JointWord a t}

abbrev due (ρ : Jacquard a M) (Ω : M) (ℓ : Qty) (b : LotBatch a) :=
  Stand.due a.raw a.U a.recd ρ Ω ℓ b

structure Chest.Loaded (k : Chest M v) (σ : Strait t)
    (ρ : Jacquard a M) (Ω : M) : Prop where
  earn {p : JointTest a t} (hw : σ.Wide (price p (header v)))
      (D : MintHere a) (g : D.Good 1) (w : DrawHere a t D) :
    ∃ h, (k.row.map (view D p)).Visa
      ((due ρ Ω (price p (header v)) (lot (canon a t) p (header v))).map D.up)
      (see w h).hom

structure Chest.Strong (k : Chest M v) (σ : Strait t)
    (ρ : Jacquard a M) (Ω : M) : Prop extends Chest.Loaded k σ ρ Ω where
  taps : Pelican.Taps Ω k.row k.tap

/-- Canonical day packet support and drawing. -/
structure Flush (a : Room K r) (t : Twin) : Prop where
  buoy {p : JointTest a t} {u} :
    day p u → Buoyant t.face (price p u) (lot (canon a t) p u)
  draw (D : MintHere a) : D.Good 1 → Nonempty (DrawHere a t D)
  bounded (D : MintHere a) (g : D.Good 1) (p : JointTest a t) {z} :
    z ∈ (Lab.orthant t.face).tube →
      ((jointDock a t).price z).MapBounded D.metal.price (view D p)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dace
