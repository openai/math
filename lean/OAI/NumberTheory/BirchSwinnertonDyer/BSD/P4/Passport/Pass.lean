module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Desk.Manifest
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Cargo
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Voucher
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Desk.RouteAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport.Desk.Concatenate
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Columns.Wind
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coeff.Parcel.ParcelBridge

/-!
# From fares to flights

Integral labels on paths compatible with their sector gauges give
flying vectors with exact augmentations as read on the labels.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport

open Common TruncPath Columns P2
open scoped Analytic _root_.Matrix

variable (R : Realization) [R.World]

namespace Desk
variable (D : Desk)

theorem fare (p : D.Way) :
    Fly R (D.sectorRep p) (Pi.single D.height.base 1)
      (Set.range (Pi.single D.height.base)) := by
  exact (D.ticket_arc p).fare R

/-- Every path-label reading flies, with exact preservation for test readings
constant on path-labels (e.g., augmentation). -/
theorem flight (Q : SectorRep) (L : D.EndLabel Q.ι)
    (h : ∀ (ℓ : Nat.Primes) (n : ℕ) (γ : ArchSector) x,
      L.read _ (D.voyage (ℓ.val^n) γ x) = L.read _ x ᵥ* Q.G ℓ n γ)
    (p : D.Way) :
    Fly R Q (L.z (cls _ _ p))
      {b | ∀ q, L.z (cls _ _ q) ⬝ᵥ b = L.z (cls _ _ p) ⬝ᵥ b} := by
  nth_rw 1 [← D.receipt_base]
  apply (D.fare R p).map
  · intro ℓ n γ
    exact (D.receipt_gauge_iff ..).mpr (h ℓ n γ)
  · intro b hb
    exact ⟨_, (D.receipt_mulVec L p b _ hb).symm⟩

/-- Full integral path lattice, any seat basis. -/
theorem cargo (p : D.Way) : Cargo R (D.sectorRep p) := by
  intro v
  obtain ⟨x,rfl⟩ := D.manifest_surj p v
  rw [← mem_air]
  induction x with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | cls q =>
    rw [mem_air]
    exact (D.flight R (D.sectorRep p) (D.manifest p)
      (fun _ _ γ => D.manifest_voyage p _ γ) q).subset (Set.empty_subset _)
  | add _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

end Desk

section Parcel

variable {A : Coeff} (w : A.Parcel)

private abbrev point : Desk where
  k := ℚ
  toΩ := algebraMap _ _
  fixed _ := Subsingleton.elim _ _
  X := w.X
  a := w.a
  b := w.b
  d := w.d

lemma parcel_flight :
    Fly R A (w.value w.arc) {b | ∀ p, w.value p ⬝ᵥ b = w.value w.arc ⬝ᵥ b} := by
  refine (point w).flight R A w.label ?_ w.arc
  intro ℓ n γ x
  change _ = _ ᵥ* Matrix.transpose _
  rw [Matrix.vecMul_transpose]
  exact w.gal_per ℓ γ n x

lemma cargo_customs {V} (h : A.Customs V) : Cargo R A := by
  intro v
  obtain ⟨w,rfl,_⟩ := h v
  exact (parcel_flight R w).subset (Set.empty_subset _)

end Parcel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Passport
