module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Compare.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.HodgeWick
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Belt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.PaletteBase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Bout.ArchImpl


namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin

open _root_.CategoryTheory CategoryTheory P3.Vol in
public noncomputable abbrev vStar (B : Basin) := Ban.evalRaw (RingHom.id (End B.R.W.arch))

namespace Bout
open Compare OpenPort

variable {B : Basin} {Y : Primary} {s : Soundings} {S : Finset Nat.Primes}

/-- Archimedean presentation of the arithmetic vertical quotient as
extension of the residue reactor by a pair compared (with coherent returns)
to the analytic recurrence on the open profile specialized at the base point.
The shear yielding this presentation also computes marked Lie coordinates. -/
public theorem arch (h : B.Bout Y s S) :
    ∃ K : ArchKit ((B.song Y).motif.outlay h.stable) (belt B S h.guard ⟨Y,h.entry⟩),
      ∀ m : Marking Y,
        (K.letter (fun _ => le_refl _) (h.paint m)) () () = B.vStar.map (B.pool.wickCol m) := by
  exact h.arch_impl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Bout
