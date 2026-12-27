module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Maritime
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Tilt.Currency
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Buoyancy
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Renewal.Delta

/-!
# Finite-place low-stage fare
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Subobject
open BSD.SharedCat

namespace BSD.P4.Tilt
open Probe Parity Landing Basin Graph Log Rec Filling Depth P3.Raw

variable {B : Basin} {Y : Primary} {ι : Type} [Fintype ι]
  {p : Nat.Primes} {s : Soundings} {S Ω : Finset Nat.Primes}
  {r : Radius p} {d : ℤ → ℝ} {g : B.Gravel}
  {H : B.Harbor Y s S Ω r d} (M : Maritime H g) (Q : Quorum B Y ι)

lemma treasury : Treasury M.wharf (Q.z p) where
  toCaution := M.bench.toCaution
  spun := Q.isSpun p
  ref_rapid {t} hs := by
    have a := (B.rapid Y t (p := p) (B.light_stack Y _))
    have c := (M.bench.close (M.wharf.al.trans hs)).symm
    exact Renewal.Near.right ⟨a, c⟩
  hilt := hilt Q p
  band f := by
    obtain ⟨k, h⟩ := (obeys B.R p).bound f
    exact ⟨k, (Adic.scale_nat_gc ..).mpr h⟩

def fare : ℝ := amount M.wharf (Q.z p) r₀.ell

lemma neighbors_fare :
    Neighbors p (pad _ (M.wharf.lat r₀.ell) (biproduct.desc (Q.w p)))
      (plate M.wharf.ref r₀.ell) :=
  (treasury M Q).neighbors le_rfl

end BSD.P4.Tilt

end OAI.NumberTheory.BirchSwinnertonDyer
