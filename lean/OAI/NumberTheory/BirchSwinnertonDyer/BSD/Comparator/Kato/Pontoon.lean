module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Needle
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.ExpMap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.PadicLog

/-!
# Changing reading coordinate

We may wish to frame a given elliptic curve in our arithmetic language,
merely isomorphic to the cubic group. Change the speed accordingly,
keeping track of both normalizations as in `Needle`.
-/

public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 35000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

open Common BSDSpec.Kato
open Nat (Primes)
open Cubic CategoryTheory Filter Topology
open scoped Classical

abbrev Pontoon (W : WeierstrassCurve ℚ) [W.IsElliptic] (E : EC ℚ) :=
  (ec W).toGS ≅ E.toGS

variable {W : WeierstrassCurve ℚ} [W.IsElliptic] {E : EC ℚ} (e : Pontoon W E)

section
variable {K L : Type} [Field K] [Field L] [CharZero K] [CharZero L]
variable [DecidableEq K] [DecidableEq L]

def π' : Points W K ≃+ E.pts K :=
  (π W).trans (GS.isoPt e (algebraMap ℚ K))

lemma π'_refl : π' (.refl _ : Pontoon W (ec W)) (K := K) = π W := by rfl

lemma natural' (f : K →+* L) (P : Points W K) :
    π' e (mapPoint f P) = E.mapPts f.toRatAlgHom (π' e P) := by
  change e.hom.onPts L (π W _) = _
  rw [natural]
  exact e.hom.onPts_mapPts f.toRatAlgHom _

end

private def δ : ℚ := (ec W).readingForm (e.inv.lie (E.readingBasis 0))

def adjust' : ℚ := adjust W * δ e

lemma adjust'_refl : adjust' (Iso.refl _ : Pontoon W (ec W)) = adjust W := by
  simp [adjust',δ,EC.readingForm]

private lemma change_gauge {K : Type} [Field K] [CharZero K] (v : E.LieOver K) :
    gauge (ec W) K (e.inv.lieOver K v) = δ e * gauge E K v := by
  let u := E.readingBasis 0
  have one : gauge E K (E.lieExtend K u) = 1 := by
    simp [gauge_extend,u,EC.readingForm]
  have h : (gauge E K v) • E.lieExtend K u = v := by
    apply (gauge E K).injective
    rw [map_smul,one,smul_eq_mul,mul_one]
  nth_rw 1 [← h]
  rw [map_smul,map_smul,smul_eq_mul,mul_comm,GS.NatHom.lieOver_lieExtend,gauge_extend]
  rfl

private lemma δ_ne : δ e ≠ 0 := by
  let x := (gauge (ec W) ℂ).symm 1
  have eq : e.inv.lieOver ℂ (e.hom.lieOver ℂ x) = x := by
    rw [← LinearMap.comp_apply,← GS.comp_lieOver]
    simp
  intro h
  have g := change_gauge e (e.hom.lieOver ℂ x)
  rw [eq,h,Rat.cast_zero,zero_mul] at g
  simp [x] at g

lemma adjust'_ne : adjust' e ≠ 0 :=
  mul_ne_zero (adjust_ne _) (δ_ne e)

def wave' : ℂ →+ Points W ℂ :=
  (wave W).comp (AddMonoidHom.mulLeft (δ e : ℂ))

lemma wave'_spec : IsExp (adjust' e) (wave' e) := by
  obtain ⟨surj,d⟩ := wave_spec W
  constructor
  · intro y
    obtain ⟨x,hx⟩ := surj y
    refine ⟨x / δ e, ?_⟩
    change wave W ((δ e : ℂ) * _) = _
    rw [mul_div_cancel₀ _ (by exact_mod_cast δ_ne e),hx]
  · intro a
    obtain ⟨u,v,hu,hv,h⟩ := d ((δ e : ℂ) * a)
    rw [adjust',Rat.cast_mul,mul_assoc]
    refine ⟨u,v,hu,hv,?_⟩
    filter_upwards [h] with t ht
    change chart (wave W ((δ e : ℂ) * (t • a))) = _
    rwa [mul_smul_comm]

lemma wave'_eq (x : ℂ) :
    π' e (wave' e x) = E.expOver ℂ ((gauge E ℂ).symm x) := by
  let c := GS.isoPt e (algebraMap ℚ ℂ)
  change c (π W (wave W _)) = _
  apply c.symm.injective
  rw [AddEquiv.symm_apply_apply,wave_eq]
  change _ = e.inv.onPts ℂ _
  rw [GS.NatHom.onPts_expOver]
  apply congrArg
  apply (gauge (ec W) ℂ).injective
  rw [change_gauge,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  rfl

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [DecidableEq K]

open scoped Analytic in
theorem log'_spec (p : Primes) (hp : ‖(p.val : K)‖ < 1) (P : E.boundedOver K) :
    ∃ m : ℕ, 0 < m ∧ ∃ u v : ℕ → K,
      Tendsto (fun n => u n / p.val^n) atTop
        (𝓝 (m * (adjust' e * E.readingOver K (E.padicLogOver K P)))) ∧
      Tendsto (fun n => v n / p.val^n) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, chart (p.val^n • m • (π' e).symm P.val) = some (u n,v n) := by
  let j := e.inv.bc (algebraMap ℚ K)
  let Q := j.bounded P
  obtain ⟨m,hm,u,v,hu,hv,h⟩ := log_spec W p hp Q
  refine ⟨m,hm,u,v,?_,hv,h⟩
  have eq : (ec W).padicLogOver K Q = e.inv.lieOver K (E.padicLogOver K P) :=
    j.padicLog_bounded P
  rw [eq,← gauge_apply,change_gauge,gauge_apply] at hu
  rwa [adjust',Rat.cast_mul,mul_assoc (adjust W : K)]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
