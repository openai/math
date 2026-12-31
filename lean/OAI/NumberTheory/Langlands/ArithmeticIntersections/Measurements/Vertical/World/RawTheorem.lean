module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.RawAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldRename
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.World.WorldDiagonal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.WorldRecord

/-!
Stage assembly law from the core and additional reading and splitting laws.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}

namespace World

variable [Finite L] [∀ n, Finite (Ls n)] [Process] [Helpers]

theorem law (D : Stage p N κ) [Assembly.CoreLaw D.rawData] [PlusLaw D] [SplitLaw D] :
    Assembly.Law D.rawData where
  toCoreLaw := inferInstance
  rename_le := rename_mono
  rename_cost e _ _ _ h := Cost.rename h e
  rename_live e _ _ _ h := Live.rename h e
  rename_read e _ _ _ _ _ _ h := Read.rename h e
  rename_bit := Raw.rename_bit
  fixes_le := Fixes.le
  fixes_mono h k := Fixes.mono k h
  fixes_old := Fixes.old
  replay := Cost.replay
  chain_free := chain_free
  diagonal := diagonal
  read_add := PlusLaw.read_add
  split := SplitLaw.split
  holds_ext h k := Holds.extend k h
  bit_empty := Raw.bit_empty
  bit_univ := Raw.bit_univ
  bit_compl := Raw.bit_compl
  bit_inter := Raw.bit_inter
  bit_realize := Holds.realize
  read_bit := Holds.read
  holds_empty := holds_empty
  holds_univ := holds_univ
  holds_compl := Holds.compl
  holds_inter := Holds.inter
  convex_holds := convex_holds
  conditional := PlusLaw.conditional
  copy := PlusLaw.copy

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
