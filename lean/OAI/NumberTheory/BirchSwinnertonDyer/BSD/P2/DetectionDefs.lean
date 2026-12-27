module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.KernelDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ThinPulse
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Score
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Shifts


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open Filter Real _root_.CategoryTheory CategoryTheory
open scoped Topology

namespace BSD.P2
open H

variable {A : Arith}

def H.Depth.leak (d : Depth A) {X Y : A.C} (f : X ⟶ Y) (S : Cut X) : ℝ :=
  deg (((sat S).push (f ≫ d.π _)) : A.C)

/-- Detection on the tape -- the form needed for approximate place graphs. -/
class Tape.Detection [Shifts A] (T : Tape A) : Prop where
  sense (F : Level) (v : Place F) (g : F.G)
      {s w δ : ℝ} (hs : 0 < s) (hw : 0 < w)
      (hδ : 0 < δ ∨ δ = 0 ∧ ∃ z, v = Place.finite z)
      {x : ℝ} {B : ℕ → FreqBox} (thin : ThinBox x B) :
    Tendsto (fun n =>
      (A.shiftAt F (g⁻¹ • v) (exp x * s)).leak
        (T.eval w ((B n).pulse F g))
        (T.cut w (s • (Cell.place F v).pole + δ • Pole.H))
      / (B n).μ)
      atTop (𝓝 0)

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
