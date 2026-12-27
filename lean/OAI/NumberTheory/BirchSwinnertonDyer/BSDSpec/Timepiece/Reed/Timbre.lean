module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed.Reading
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Timepiece.Caliber
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Hodge.AInf.Theta

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.LocalResidue

/-!
# Our specific Witt ring
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed

open BSD BSD.P3
open CategoryTheory Limits Filter Topology

open Common.Hodge P3.Timepiece

open AInf in
abbrev timbre (p : Nat.Primes) : Witt (caliber p) where
  A := AInf p
  equivalence := toWitt
  bracket := teich
  phi := phi
  red := red
  theta := θ
  xi := xi p 0
  teich := toWitt_teich
  frob := toWitt_phi
  coeff := constantCoeff_toWitt
  section_red := red_teich
  reduction := red_eq_zero
  sharp b := congrArg Subtype.val (θ_teich b)
  onto := θ_surjective p
  kernel := θ_eq_zero

open IsLocalRing AInf in
theorem dissonant (p : Nat.Primes) : ∃ x : AInf p, ∀ c : ℤ, IsUnit (x - c) := by
  let r := residue (TiltInt p)
  let f : ZMod p →+* LocalRes (Tilt p) := r.comp (ZMod.castHom (dvd_refl (p : ℕ)) _)
  obtain ⟨a, ha⟩ := (Set.finite_range f).exists_notMem
  obtain ⟨b, rfl⟩ := residue_surjective a
  refine ⟨teich b, fun c ↦ isUnit_of_map_unit red _ ((residue_ne_zero_iff_isUnit _).mp ?_)⟩
  rw [map_sub, red_teich, map_intCast, map_sub, map_intCast, sub_ne_zero]
  exact fun h ↦ ha ⟨c, (map_intCast _ _).trans h.symm⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Timepiece.Reed
