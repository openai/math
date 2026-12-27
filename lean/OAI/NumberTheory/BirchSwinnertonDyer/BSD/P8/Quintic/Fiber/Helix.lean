module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Inertia
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Solitary
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gear
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Partition
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Chart
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ByPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Canonical

/-!
# Reciprocity obstruction on the helix of quintic twists

Take an integral continuous cocycle over ℚ for an elliptic
Tate module at 11 twisted by any character of the quintic extension.
After untwisting (over H), its local pairings against global points
must vanish.

Also a Fourier cancellation principle.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber

open Common CRep

public abbrev coil : Nat.Primes := ⟨11, by decide⟩

@[expose] public noncomputable def turn (g : GalAbs ℚ) : Five :=
  ind (cycMod ℚ 11 g)

public theorem turn_local {K : Type} [Field K] [CharZero K]
    (ι : AlgebraicClosure ℚ →+* AlgebraicClosure K)
    (i : H →+* AlgebraicClosure K) (g : GalAbs K) (x : H) :
    i (rot (turn (GalAbs.ratRest ι g)) x) = g (i x) := by
  rw [image_on_H, turn, GalAbs.ratRest, cycMod_galRestrict]

private theorem turn_H (ι : AlgebraicClosure ℚ →+* AlgebraicClosure H) (g : GalAbs H) :
    turn (GalAbs.ratRest ι g) = 0 := by
  apply rot.injective
  rw [rot_zero]
  ext x : 1
  apply (algebraMap H (AlgebraicClosure H)).injective
  rw [turn_local, g.commutes]
  rfl

section
attribute [local instance 2000] qAlg

public theorem solitary_H [NumberField H] [Places H] : Solitary H coil := by
  refine ⟨by decide, ?_⟩
  let p := ratPlace coil
  intro v w hv hw
  obtain ⟨i,rfl⟩ := p.exists_over (w := v) (by rw [FPlace.below_rat,hv])
  obtain ⟨j,rfl⟩ := p.exists_over (w := w) (by rw [FPlace.below_rat,hw])
  obtain ⟨τ,hτ⟩ := exists_gal_precomp i j
  obtain ⟨r,rfl⟩ := rot.surjective τ
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (11 : AlgebraicClosure ℚ_[coil])
    (show 0 < (2:ℕ) by decide)
  obtain ⟨g,-,-,hg⟩ := eleven_lift coil rfl (p.prolong.comp i).toRingHom u hu r
  refine p.over_eq_iff.mpr ⟨p.loc g, ⟨g,rfl⟩, fun x => ?_⟩
  apply p.prolong.injective
  rw [← hτ]
  exact (p.loc_apply g _).trans (hg x)

end

section
open P6.Patch

public theorem vanishing
    (E : EC ℚ) (χ : Γ →* ℤ_[coil])
    (hχ : ∀ g, turn g = 0 → χ g = 1)
    (t : Γ → E.cofShape → ℤ_[coil]) (ht : Continuous t)
    (law : Law (E.gear coil χ) t)
    {L : Type} [NontriviallyNormedField L] [LocalFld L] [Algebra H L]
    (ι : AlgebraicClosure ℚ →+* AlgebraicClosure L) :
    ∃ y : (E.cof.over coil ι).toCRep.Z1,
      (∀ g, y g = t (GalAbs.ratRest ι g)) ∧
      ∀ x : E.pts H, E.keelZ coil ι (H1.mk y) (E.extend H L x) = 0 := by
  let f : AlgebraicClosure H →ₐ[H] AlgebraicClosure L := IsAlgClosed.lift
  obtain ⟨i,hi⟩ := exists_embedding_factor ι.toRatAlgHom (f.restrictScalars ℚ)
  have e : ∀ a, f (i.toRingHom a) = ι a := hi
  let r := GalAbs.ratRest i.toRingHom
  obtain ⟨z₀,hz₀⟩ : ∃ z₀ : (E.cof.over coil i.toRingHom).toCRep.Z1,
      ∀ g, z₀ g = t (r g) := by
    refine ⟨.mk (fun g => t (r g)) (ht.comp r.continuous) ?_, fun _ => rfl⟩
    intro g h
    dsimp only
    rw [map_mul,law,act_eq,EC.gear_apply,hχ _ (turn_H _ g),one_smul]
    rfl
  refine ⟨E.cof.overResZZ1 coil f e z₀, fun g => ?_, fun x => ?_⟩
  · rw [P4.Coeff.overResZZ1_apply,hz₀]
    simp only [r,GalAbs.ratRest_restrict f e]
  · have : NumberField H := {}
    let : Places H := Places.canonical H
    rw [← P4.Coeff.overResZ_mk]
    exact keelZ_zero E _ _ _ x solitary_H _ _ _

end

/-! ## Fourier cancellation -/

private theorem orthog (r : Five) :
    ∑ j : Five, z (j * r) = if r = 0 then 5 else 0 := by
  split
  · subst r; simp [Five]
  · rename_i h
    suffices z r * (∑ j : Five, z (j * r)) = 1 * ∑ j : Five, z (j * r) from
      by_contra fun hn => z_ne_one h (mul_right_cancel₀ hn this)
    rw [one_mul,Finset.mul_sum]
    simp_rw [← z.map_add_eq_mul, ← one_add_mul]
    exact Equiv.sum_comp (Equiv.addLeft 1) (fun j => z (j * r))

private theorem inverse (f : Five → ℂ) (i : Five) :
    ∑ j : Five, z (j * i) * fft j f = 5 * f i := by
  simp_rw [fft, Finset.mul_sum, ← mul_assoc, ← z.map_add_eq_mul, neg_mul, ← sub_eq_add_neg,
    ← mul_sub]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, orthog]
  simp [sub_eq_zero]

public theorem fourier_cancel {G : Type*} [Fintype G] [Nonempty G]
    (d : G → Five) (f : Five → ℂ)
    (h : ∀ j : Five, j ≠ 0 → ∀ r, (∑ g, (z (j * d g))⁻¹ * f (d g + r)) = 0)
    (i : Five) : f i = f 0 := by
  have he (j : Five) (hj : j ≠ 0) : fft j f = 0 := by
    have hv (g) :
        (∑ r, z (-j * r) * ((z (j * d g))⁻¹ * f (d g + r))) = fft j f := by
      simp_rw [← mul_assoc, ← z.map_neg_eq_inv, ← z.map_add_eq_mul]
      simp_rw [show ∀ r, -j * r + -(j * d g) = -j * (d g + r) by intro; ring]
      exact Equiv.sum_comp (Equiv.addLeft (d g)) (fun r => z (-j * r) * f r)
    have u := Finset.sum_congr (show Finset.univ = Finset.univ from rfl) (fun g _ => hv g)
    rw [Finset.sum_comm] at u
    simp_rw [← Finset.mul_sum, h j hj] at u
    simpa [Fintype.card_ne_zero] using u.symm
  apply mul_left_cancel₀ (show (5:ℂ) ≠ 0 by norm_num)
  rw [← inverse, ← inverse]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases eq_or_ne j 0 with rfl|hj
  · simp
  · rw [he j hj,mul_zero,mul_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
