module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Ceiling
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Curves
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Nonzero
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber.Drain
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Portfolios
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Brand.Level
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Coeff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.PatchEll
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Three89.Mod

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
open Common P6 Brand Patch
open scoped PowerSeries.WithPiTopology

private lemma torsion (p : Nat.Primes) (u : Δ p →* ℤ_[p]ˣ) :
    ∃ τ : Branch p, ∀ x, u x = Brand.turn τ x := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Δ p)
  obtain ⟨n,hn⟩ := hg (reduce p (u g))
  refine ⟨n,fun x => ?_⟩
  obtain ⟨m,rfl⟩ := hg x
  rw [map_zpow, map_zpow]
  congr 1
  exact tors_unique p (period_pos p).ne'
    (by rw [turn_int,map_zpow,reduce_teich]; exact hn.symm)
    (by rw [← map_pow, ← map_pow, order_dvd,map_one,map_one])

private lemma lift
    (χ : Γ →* ℤ_[coil]) (u : Δ coil →* ℤ_[coil])
    (hu : ∀ g, χ g = u (cycMod ℚ (coil.val ^ rad coil) g)) :
    ∃ (τ : Branch coil) (f : Λ coil →ₐ[ℤ_[coil]] ℤ_[coil]),
      Continuous f ∧ χ = pushC f.toRingHom (wind τ) := by
  obtain ⟨τ,hτ⟩ := torsion coil (MonoidHom.toHomUnits u)
  refine ⟨τ,⟨PowerSeries.constantCoeff, fun _ => PowerSeries.constantCoeff_C _⟩,
    PowerSeries.WithPiTopology.continuous_constantCoeff _, ?_⟩
  ext g
  rw [hu, ← ρ_cyc]
  change _ = PowerSeries.constantCoeff (Brand.char τ (cyc ℚ coil g)).val
  rw [char_constant, ← hτ]
  rfl

private theorem source (E : EC ℚ) : Source E := by
  rintro χ - - ⟨u,hu⟩
  obtain ⟨τ,F,hf,rfl⟩ := lift χ u hu
  obtain ⟨y,hy⟩ := E.exists_vane (sign_cases τ)
  obtain ⟨h,hh⟩ := E.exists_comm_det coil
  obtain ⟨_,_,_,w⟩ := EC.exists_portfolio hy (h := h) hh
  have := RingHom.ker_isPrime F.toRingHom
  have v := w.liquid (RingHom.ker F.toRingHom) (by
    rw [RingHom.mem_ker, map_natCast]
    exact_mod_cast coil.prop.ne_zero)
  push Not at v
  obtain ⟨d,z,k,n⟩ := v
  refine ⟨y,{coil},F d,rinse F z,by simp, n,continuous_pi (fun i =>
    hf.comp ((continuous_apply i).comp k.continuous)),?_,?_⟩
  · rw [← EC.pushM_gear]
    exact k.law.map_ring _
  rw [← EC.verse_base]
  intro j g hg
  exact k.verse j _ (hg.pre F hf)

open P6.Three89

public theorem calmImpl : Calm F1.toAV :=
  drain F1 (source F1) twisted counts.2

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Quintic.Fiber
