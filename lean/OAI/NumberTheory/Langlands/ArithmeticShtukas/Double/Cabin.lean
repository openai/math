module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Double.Frame
public import OAI.NumberTheory.Langlands.Cutter

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Double
open Reservoir Depths
open scoped Ac
open LatticeModifications PIT Bench Thread Filter DG _root_.CategoryTheory

variable {I D : Type} [AddCommGroup D] (A : Cloud) [QLinear A.C]
  {b : (A.river I).Boat} {H : Hedge b.M} {eff : D → Prop}
  {v : Skiff I D} (x : v.Trim H) (k : H.Oar)
local notation "U" => H.st.U
local notation "G" => H.grove.seeds eff
local notation "[" X "]ₘ" => A.moored H.st.U X

variable {C : TriCat.{0}} (y : (H.grove.seeds eff).Rep C)

structure Cabin (t : ℝ) extends Frame A t C where
  seat (X) : toFrame.obj X ≅ x.beam y [X]ₘ
  mirror (X Y) (f : A.W.Mat X Y) :
    toFrame.act f ≫ (seat Y).hom = (seat X).hom ≫ floodLine A x k y X Y f
  fresh (X V) {Z} (g : x.beam y [X]ₘ ⟶ Z) :
    Squall A x k y X V g
      ((seat (X ⊗ₒ V)).inv ≫ toFrame.boost V ((seat X).hom ≫ g))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Double

end
end
