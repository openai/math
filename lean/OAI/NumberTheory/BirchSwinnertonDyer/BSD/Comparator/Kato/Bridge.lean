module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Systems
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Cabinet.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Launch
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.MakeRig
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Rig.KummerPin
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Ratios
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Rig.Law

/-!
# Bridge from internal assertions
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

open Common BSDSpec.Kato
open Nat (Primes)

lemma models : HasModels := hasModels

/-- Set up the data to pass between branches and full systems. -/
lemma Rig.chart_impl {E : EC ℚ} {W : WeierstrassCurve ℤ} {p : Primes}
    (R : Rig E W p) : ∃ c : Chart E W p, c.R = R := by
  obtain ⟨pin⟩ := R.hasPin
  obtain ⟨T⟩ := Split.nonempty p
  obtain ⟨r⟩ := Cabinet.reading_nonempty p T.Ω
  obtain ⟨s⟩ := Cabinet.reading_nonempty p (Λ p)
  let h : Harbor E p := ⟨T,_,r,s⟩
  refine ⟨⟨h,R,pin,fun v b z => ?_⟩, rfl⟩
  have hz := ((h.base.mem_Z _).mp z.property).1
  exact R.periodLaw_iff R.ratios pin T v b hz.2 hz.1

lemma bridge (W : WeierstrassCurve ℤ) [(W.baseChange ℚ).IsElliptic] (m : IsMinimal W) :
    ∃ E : EC ℚ, ∀ p, (∀ (c : Chart E W p) Z, c.Claimant Z) → Assertion W p := by
  let E := Cubic.ec (W.baseChange ℚ)
  obtain ⟨r, hs, ht, -⟩ := many_rigs W m
  refine ⟨E,fun p hp => ?_⟩
  obtain ⟨c,h⟩ := (r p).chart_impl
  exact c.assertion (hp c) (c.R.kummerPin (h.symm ▸ hs p) (h.symm ▸ ht p) c.pin)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
