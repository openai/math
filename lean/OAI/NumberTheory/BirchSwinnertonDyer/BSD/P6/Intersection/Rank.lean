module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Key

/-!
Rank at a specialization from vanishing defect along its generic point.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Intersection

open Function Length

variable {R : Type} [CommRing R]

open Matrix Patch

variable {U S : Type} [CommRing S] {D : Screen R U}

lemma volume_full (h : Module.length R (D.Defect R) = 0) :
    D.volume = ⊤ := by
  classical
  have surj : Surjective (actL R D.D) := (idx_zero_iff _).mp h
  choose x hx using fun j => surj ((1 : Matrix D.Row D.Row R).col j)
  have eqn : D.D * (of x)ᵀ = 1 := Matrix.ext fun i j => congrFun (hx j) i
  refine (Ideal.eq_top_iff_one _).mpr (minorIdeal_mul D.Dᵀ ((of x)ᵀ)ᵀ ?_)
  rw [← transpose_mul, eqn, transpose_one]
  simpa using det_mem_minor (1 : Matrix D.Row D.Row R)

lemma volume_generic {q : Ideal R} [q.IsPrime] {f : R →+* S}
    (ker : q = RingHom.ker f)
    (h : gauge q.primeCompl (D.Defect R) = 0) :
    (D.map f).volume ≠ ⊥ := by
  rw [Screen.gauge_defect] at h
  have e := volume_full h
  rw [Screen.volume_map, Ne, Ideal.map_eq_bot_iff_le_ker, ← ker]
  intro bad
  have hle := Ideal.map_mono (f := algebraMap R (Localization.AtPrime q)) bad
  rw [← D.volume_map, e, IsLocalization.AtPrime.map_eq_maximalIdeal] at hle
  exact Ideal.IsPrime.ne_top inferInstance (top_unique hle)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Intersection
