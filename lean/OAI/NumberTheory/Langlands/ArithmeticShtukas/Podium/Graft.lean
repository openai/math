module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Arc.Crew.Inflate
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Marker

/-!
# Two-stage T leg

The first contribution always starts by undoing the role enlargement.
The second just lays on a payload.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r} {e : Link a o} {g : SSP.Gate a.br.W o.br.W} {u : Arc e g}

variable {F G : Face}

/-- Use the R₂ roles as an oar. Spell room explicitly to avoid
inference through the word. -/
abbrev Room.oar (a : Room K r) (v : a.bow.Lad F Layout.R₂) :
    Oar a.bow F (small r) (big r) :=
  ⟨_, Layout.disjoint₁₂, Layout.sub₂, v⟩

namespace Marker

variable (m : Marker a o g F G)

@[instance_reducible]
def graft : Strap a.bow g F (small r) (big r) :=
  match m.x with
  | none => .boost (breeze r)
  | some v => .insert (breeze r) (a.oar v) m.v.bill

abbrev bunk : Strap a.bow g F (big r) (big r) :=
  .lay (Wind.id _) m.w.bill

variable (wx : u.Crew F)

abbrev little :=
  m.graft.leg wx.low wx.top

abbrev T₁ (τ : wx.Key) :=
  (m.little wx).comp τ.k

abbrev T₂ :=
  m.bunk.leg wx.top wx.top

abbrev T (τ : wx.Key) :=
  (m.T₂ wx).comp (m.T₁ wx τ)

end Marker
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
