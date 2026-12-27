module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Good.Prism
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Mixed
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.GalQP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cycl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Medal

/-!
# Volume line and Fermat Hodge class
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Good

open Plate Sing Filter
open scoped Common.Analytic

variable {d n : ℕ}

local notation "here" => RingHom.id ℂ

section

variable {p : Specimen d ℂ} (h : p.Good)

theorem volClass_ne : h.volClass ≠ 0 := by
  exact h.volClass_nz

theorem volClass_mem : h.volClass ∈ (h.Y.MH here).F d := by
  exact h.crown_mh.1

theorem span_volClass {x : Betti (h.Y.pt here) ℂ}
    (anti : bPull (h.deck.pt here).hom.continuous ℂ x = -x)
    (mem : x ∈ (h.Y.MH here).F d) : ∃ c : ℂ, x = c • h.volClass := by
  exact h.crown_mh.2 x mem anti

end

variable {K : Type} [Field K] {p : Specimen (2*n) K} (h : p.Good)

/-- The even-dimensional split Fermat member has a nonzero rational
anti-class in middle type, with dyadic realization
Galois-fixed after twist. -/
theorem fermat_class (hp : p = fermat (2*n) K) (b : K →+* Qbar) :
    ∃ x : h.Y.B (arch b) ℚ,
      x ≠ 0 ∧ h.deck.B (arch b) ℚ x = -x ∧
      bCoeff _ (algebraMap ℚ ℂ).toAddMonoidHom x ∈ (h.Y.MH (arch b)).F n ∧
      ∀ᶠ g in seat b,
        h.Y.gact b ℚ_[2] g (bCoeff _ (algebraMap ℚ ℚ_[2]).toAddMonoidHom x) =
          (cycl ℚ_[2] g ^ (-(n:ℤ))).val • bCoeff _ (algebraMap ℚ ℚ_[2]).toAddMonoidHom x := by
  revert p
  rw [two_mul]
  intro p h hp
  exact Planes.award h hp b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PoGeo.Specimen.Good
