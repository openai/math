module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.RawModel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.KitGood

/-!
# Input data for assembly
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

namespace Family

def World.rename {A : Family p N κ} (w : A.World) (e : A.Renaming) : A.World where
  k n := (w.k n).rename (e.val n)
  good := w.good.mono fun _ h => h.rename _
  safe := by
    filter_upwards [w.safe, e.property] with n h hp
    intro v hv
    exact Finset.mem_map.mpr ⟨v, h hv, hp v hv⟩

abbrev data (A : Family p N κ) : Assembly.Data p N L where
  W := A.World
  Cost := World.Cost
  Z := Raw p Ls
  Live := World.Live
  Read := World.Read
  Holds := World.Holds
  bit := Raw.bit κ
  sc := Raw.sc A.rank
  Rename := A.Renaming
  renameW e w := w.rename e
  renameZ e := Raw.rename e.val
  Fixes e w := w.Fixes e.val

namespace World

variable {A : Family p N κ} (w : A.World)

abbrev Val := A.data.Val w
abbrev Secured := A.data.Secured w
abbrev Ray := A.data.Ray w
abbrev Null := A.data.Null w
abbrev Right := A.data.Right w
abbrev Left := A.data.Left w
abbrev Compact := A.data.Compact w

end World

end Family

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
