module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Braced
public import Mathlib.RingTheory.Ideal.Height
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Pay
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC.Critical
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Length.Ballast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Removal

/-!
# Denominator clearance

Compare all bonded systems in the generic line; the matrix denominator
can be divided out integrally. Result: a Kato cocycle, and, locally
at each height one prime, a way to fund it.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC

open P6 Patch
open Nat (Primes)
open Brand
open scoped PowerSeries.WithPiTopology

variable {E : EC ℚ} {p : Primes} {τ : Branch p} {y : E.cofShape → ℤ} {h : Γ}
variable {b : ℤ_[p]} {α : Λ p} {M : Γ → E.cofShape → Λ p}

namespace Portfolio

theorem vertical_principal (g : E.Portfolio τ y h b α M)
    {v : Ideal (Λ p)} [hv : v.IsPrime] (vp : v.IsPrincipal)
    (hp : (p.val : Λ p) ∈ v) : α ∉ v := by
  obtain ⟨⟨a, ha⟩⟩ := vp
  change v = Ideal.span {a} at ha
  subst v
  have h : a ∣ (p.val : Λ p) := Ideal.mem_span_singleton.mp hp
  have hu : ¬ IsUnit a := mt Ideal.span_singleton_eq_top.mpr hv.ne_top
  obtain ⟨b, hb⟩ := h
  have hd : (p.val : Λ p) ∣ a := by
    have hi := ((vertical_prime p).irreducible.isUnit_or_isUnit hb).resolve_left hu
    exact hi.dvd_mul_right.mp (hb ▸ dvd_rfl)
  exact fun hx => g.vertical (hd.trans (Ideal.mem_span_singleton.mp hx))

variable (g : E.Portfolio τ y h b α M) (hy : E.Vane (sign τ) y) (hh : E.axle p h ≠ 0)
include g hy hh

/-- Divide the matrix cocycle integrally by the indicated multiplier.
As we use normalized cocycles, we can clear denominators just in Λ. -/
theorem divide : ∃ z, α • z = M := by
  have div (x : Γ) (i : E.cofShape) : ∃ t, α * t = M x i := by
    suffices Pay ⊥ (fun _ : Unit => M x i) (fun _ => α) by
      obtain ⟨a, ha, t, h⟩ := this
      exact ⟨t, by simpa [show a = 1 from ha, mul_comm t] using (h ()).symm⟩
    apply Pay.of_primes
    intro v hv vp _
    by_cases hp : (p.val : Λ p) ∈ v
    · exact ⟨_, g.vertical_principal vp hp, _, fun _ => mul_comm _ _⟩
    by_contra fail
    apply g.liquid v hp
    intro d w hw
    -- Generic identity before localization
    have hm := g.matrix.toBraced.unique hy hh hw.toBraced
    have e : d * M x i = α * algebraMap _ _ b * w x i := congrFun (congrFun hm x) i
    by_contra hd
    apply fail
    exact ⟨d, hd, algebraMap _ _ b * w x i, fun _ =>
      e.trans ((mul_assoc ..).trans (mul_comm ..))⟩
  choose z hz using div
  exact ⟨z, funext fun _ => funext fun _ => hz _ _⟩

theorem refinance {S} (hs : E.Eligible p S) :
    ∃ z, α • z = M ∧ E.Kato S τ y b z ∧
      ∀ (v : Ideal (Λ p)) [v.IsPrime], v.height = 1 →
        ∃ c ∉ v, ∃ d : Λ p, ∃ w,
          c • z = d • w ∧ Nonempty (Patch.Euler S (E.cof.act p) τ w) := by
  obtain ⟨z, rfl⟩ := g.divide hy hh
  have := Brand.compact p
  have hr := IsRegular.of_ne_zero g.toBacker.alpha_ne
  refine ⟨z, rfl, ⟨hs, hy, g.ne,
    Removal.relative hr (g.matrix.toBraced.relative hh hs),
    verse_base.mp (g.matrix.verse.unsmul g.good)⟩, ?_⟩
  intro v hv hh'
  by_cases hp : (p.val : Λ p) ∈ v
  · have h : α ∉ v := by
      rw [Length.vertical_slot p v hh' hp, Ideal.mem_span_singleton]
      exact g.vertical
    exact ⟨α, h, 1, _, (one_smul _ _).symm, g.matrix.fund hs⟩
  have h := g.liquid v hp
  push Not at h
  obtain ⟨c, w, hw, hc⟩ := h
  refine ⟨c, hc, algebraMap _ _ b, w, ?_, hw.fund hs⟩
  have e := g.matrix.toBraced.unique hy hh hw.toBraced
  rw [smul_comm, mul_smul] at e
  exact Removal.cancel hr e

end Portfolio
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.EC
