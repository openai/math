module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Band.Rules
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Coordinates

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard

variable [M : World]

@[implicit_reducible] def Roll (a : ★ Arena) (t : Temp) (i : Ix) :=
  ★ (ComplexState a t i.α)

@[implicit_reducible] def Belt (a : ★ Arena) (t : Temp) (i : Ix) :=
  ★ C(Circle, ComplexState a t i.α)

@[implicit_reducible] def Files (a : ★ Arena) (t : Temp) (i : Ix) :=
  ★ (i.α → ComplexState a t Unit)

variable {a : ★ Arena} {t : Temp} {i j : Ix}

namespace Roll

@[implicit_reducible] def Viable (x : Roll a t i) : Prop := ☆(x.Localized ∧ x.Maxwell)
@[implicit_reducible] def length (x : Roll a t i) : ★ ℝ := ☆(x.length)
@[implicit_reducible] def D (x y : Roll a t i) : ★ ℝ := ☆((x.D y).toReal)
@[implicit_reducible] def rd (x y : Roll a t i) : ★ ℝ := ☆(dist x y)
@[implicit_reducible] def band (K : Band) (x : Roll a t i) :
    (K.wire i).Register a := ☆(x.restrict (K.all _))

def Near [Arith M] (ρ : ★ ℝ) (x y : Roll a t i) := Tiny (x.rd y / sSqrt ρ)

@[implicit_reducible] def low (x y : Roll a t i) : Roll a t i := ☆(x.normalizedLow y)
@[implicit_reducible] def high (x y : Roll a t i) : Roll a t i := ☆(x.normalizedHigh y)
@[implicit_reducible] def conj (x : Roll a t i) : Roll a t i := ☆(x.conj)

@[implicit_reducible] def tensor (x : Roll a t i) (y : Roll a t j) : Roll a t (i.sum j) :=
  ☆(x.ctensor y)

@[implicit_reducible] def play (g : Band.IMat i i ℂ) (x : Roll a t i) : Roll a t i :=
  ☆(x.wire g)

@[implicit_reducible] def scale (z : ★ ℂ) (x : Roll a t i) : Roll a t i :=
  ☆(x.wire (z • 1))

end Roll

namespace Belt

open OAI.NumberTheory.Transcendence.Schanuel.CAT

@[coe, implicit_reducible] def val (u : Belt a t i) (w : CircleFactor) : Roll a t i := ☆(u w)
instance : CoeFun (Belt a t i) (fun _ => CircleFactor → Roll a t i) := ⟨val⟩

@[implicit_reducible] def hub (u : Belt a t i) : Roll a t i := ☆(wCenter u)

@[implicit_reducible] def Tight (u : Belt a t i) : Prop :=
  ☆(∃ b S, ∀ w, (u w).Close b S)

end Belt

namespace Files

@[coe, implicit_reducible] def val (u : Files a t i) (r : i.E) : Roll a t .unit := ☆(u r)
instance : CoeFun (Files a t i) (fun _ => i.E → Roll a t .unit) := ⟨val⟩

@[implicit_reducible] def stack (u : Files a t i) : Roll a t i := ☆(StateSpace.cfamily u)

end Files

end OAI.AlgebraicGeometry.ZilberPink.Grid
