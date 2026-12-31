module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Graft
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Guide
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.ShiftAntenna

/-!
# Script lamp legs

Marker with no shift: use the preferred leg of the given antenna,
even though the small-domain script formally undoing inflation
would have evaluated on the smaller room.
With shift: actually deflate, then evaluate the inlet on small.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S' : Store} {r : S'.Routes}
variable {a o : Room K r} {e : Link a o} {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}

open Probe

variable [Db.Law]
variable {F V : Face} {σ : Type} [Fintype σ] {d : σ → ℕ}
    {A : Aperture a.bow F d} {O : Aperture o.bow F d}

namespace Marker

variable (m : Marker a o g F V) (t : Antenna u.flight A O) (wx : u.Crew F)

abbrev inlet :=
  m.graft.inlet wx.top t

abbrev tiny :=
  (m.inlet t wx).leg wx.low (squeeze r)

@[instance_reducible]
def G (k : wx.Key) : Hall.Leg wx.top.pier (g.inlet.raise (shape ℚ d)) :=
  match m.x with
  | none => t.leg wx.top (squeeze r)
  | some _ => (m.tiny t wx).comp k.k

abbrev S (k : wx.Key) (wy : u.Crew V) :=
  ((m.L wy).raise (shape ℚ d)).comp (m.G t wx k)

end Marker
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
