module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Ray
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim.Clean

/-!
# Reference parameters
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim

open Common
open Nat (Primes)

open scoped West

variable {p : Primes}

/-- A quarter-turn smoothing. -/
structure Quarter (p : Primes) (u : Gauss ℤ) : Prop where
  clean : Cleans p u
  rot : gCast (ZMod p) u = gI

theorem quarter_exists (hp : p.val ≠ 2) : ∃ u, Quarter p u := by
  obtain ⟨g,hg,he⟩ := ref_onto hp gIU
  let d := gConductor*6*p.val
  obtain ⟨u,hu⟩ := gCast_mod_surjective d (betaMod d g).val
  have h : MainAt d u := ⟨chip d g,hu⟩
  have hd : p.val ∣ d := dvd_mul_left ..
  have : NeZero d := inferInstanceAs (NeZero (gConductor*6*p.val))
  refine ⟨u,⟨h.coprime.of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left ..) _),
    h.of_dvd (dvd_mul_of_dvd_left (dvd_mul_right ..) _), h.coprime.of_dvd_right hd⟩,?_⟩
  rw [← gMod_cast hd,hu, ← val_dropLabel,dropLabel_betaMod _ (NeZero.ne d),he,val_gIU]

structure Anchors (p : Primes) (b : GLabel p) : Prop where
  ne : b ≠ 1
  norm : gN b = 1
  dec : ∀ w : FPlace gField, w.p = p → ∃ g ∈ w.decomp, ray p g = b
  hard : IsInert p → b = gIU

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Prim
