module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Tate
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Unit
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Local

/-!
Over an algebraically closed field one can trivialize a Tate twist.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ScalarTrace

open CategoryTheory Category Preadditive
open Land

variable {p : Nat.Primes} {X Y Z S : Land}

variable {K : Type} [Field K] [Countable K] [IsAlgClosed K]
open Plate

theorem trivialize (v : (spec K).Inv p) (n : ℤ) (x : (spec K).Pt) :
    ∃ r : (Tate v n).raw (U p (spec K)),
      r.Closed 0 ∧ r.Bij ∧ ∀ m, r x m = m := by
  obtain ⟨r, hr⟩ := (ac_germ (Tate v n) (U p _) x).2 (DG.iHom.id _)
  obtain ⟨s, hs⟩ := (ac_germ (U p _) (Tate v n) x).2 (DG.iHom.id _)
  have xr (m) : r x m = m := DFunLike.congr_fun hr m
  have xs (m) : s x m = m := DFunLike.congr_fun hs m
  have rs : r.comp s = rid _ := (ac_germ _ _ x).1 (DFunLike.ext _ _ fun m => (xr _).trans (xs m))
  have sr : s.comp r = rid _ := (ac_germ _ _ x).1 (DFunLike.ext _ _ fun m => (xs _).trans (xr m))
  refine ⟨r, ?_, RawMap.bij_of_inv _ rs sr, xr⟩
  constructor
  · apply (ac_germ _ _ x).1
    rw [← DG.Hom.part_apply₀, hr]
    exact DG.iHom.deg_id _
  · apply (ac_germ _ _ x).1
    rw [map_zero, ← DG.Hom.d_apply₀, hr]
    exact DG.iHom.cycle_id _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.ScalarTrace
