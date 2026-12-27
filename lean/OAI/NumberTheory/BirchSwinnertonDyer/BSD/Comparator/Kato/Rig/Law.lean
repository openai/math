module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Rig
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Split.Tests
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Kato.Law
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Compass.LawLocal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Compass.LawLabels
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Pin

/-!
# Kato period law bridge

At each cyclotomic level, specialize the cocycle, restrict to the local
Galois group and take the coefficient of the identity in the group ring.
The period law reads the dual exponential of this local class in the pinned
basis. The L-value omits the Euler factor at p and uses the twist by χ,
so the multiplier at q ≠ p is χ(q) on arithmetic Frobenius.

Given the algebraic ratios and a split tower, `Rig.periodLaw_iff` identifies
this law with the cup-product criterion `Crit` on every branch. The forward
implication uses the character sums in the law. Conversely, Fourier
inversion on the finite cyclotomic Galois group recovers each coefficient.
-/

set_option autoImplicit false
set_option maxHeartbeats 30000

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato

open BSDSpec.Kato Common P6.Patch
open Nat (Primes)
open scoped LocalNorm PowerSeries.WithPiTopology

namespace Rig

open Compass P6
open Brand (sign sign_cases)

variable {E : EC ℚ} {W : WeierstrassCurve ℤ} {p : Primes} (R : Rig E W p)

private lemma fixture_R : Fixture E p R.F.v R.F.s :=
  ⟨R.F.nonzero, R.x, R.z, rfl, R.kummer.symm, rfl⟩

public lemma hasPin :
    Nonempty (Pin placesQ (κ p) R.F.ρ R.F.J R.F.ζ R.F.v R.F.s) :=
  R.fixture_R.pin

section
variable (pin : Pin placesQ (κ p) R.F.ρ R.F.J R.F.ζ R.F.v R.F.s)

/-- The Pin law tested at a given Ratio amounts exactly to reading the proposed value
at **all** labels via bkScalar. -/
public lemma ratio_iff {T : Tower p} {v : E.cofShape → ℤ} {z : BSDSpec.Kato.Γ → E.cofShape → T.Ω}
    (law : Law (E.gear p (twist T)) z) (b : ℤ_[p]) {n : ℕ}
    {w : Deck p n → E.wire (tide p n)} (c : Chart T z w)
    {d : Deck p n → Qbar} (h : Ratio R.F v n d) :
    pin.Read n (label placesQ T z n 1) (target b d 1) ↔
      readings w = target b d := by
  have step (a) : pin.Read n (label placesQ T z n a) (target b d a) ↔
      readings w a = target b d a := by
    let x : tide p n := ⟨_, target_mem h b a⟩
    exact (R.fixture_R.read_iff pin n _ (tide p n).cove
      (tide_range p n) (w a) (c.eq a) x).trans Subtype.val_injective.eq_iff.symm
  exact ⟨fun r => funext fun a => (step a).mp (all_labels law pin h r a),
    fun e => (step 1).mpr (congrFun e 1)⟩

end

section
variable (T : Split p) (v : E.cofShape → ℤ) (b : ℤ_[p]) {z : BSDSpec.Kato.Γ → E.cofShape → T.Ω}

/-- The critical prescription at a paired test amounts to the component Fourier
formulas; including conjugate readouts, as required in Pass. -/
private lemma test_iff {n : ℕ} {w : Deck p n → E.wire (tide p n)} (c : Chart T.toTower z w)
    {j : Warp p} {τ : Brand.Branch p} {f : Λ p →+* ℂ} {χ : Deck p n →* ℂ}
    (hp : T.Paired τ j f χ) :
    E.Pass (R.F.y (sign τ)) j (fun g => f (wind τ g)) (rinse f (rinse (T.cut τ) z))
      (j.base ((R.F.pair (R.F.y (sign τ)) v * b : ℤ_[p])) *
        E.twS {p} (fun q => f (wind τ (ratPlace q).arithFrob))) ↔
      Balanced R.F v b j χ (sign τ) (readings w) := by
  have hL : R.F.L n χ = E.twS {p} (fun q => f (wind τ (ratPlace q).arithFrob)) := by
    exact (R.L ..).trans (congrArg (E.twS {p}) (funext fun q => (hp.wind (ratPlace q).arithFrob).symm))
  rw [← hL]
  exact Chart.pass_iff R.F c j χ (fun x => f (T.cut τ x)) hp
    (f.toMonoidHom.comp (wind τ)) hp.wind R.period v b (sign τ)

end

/-- Bridge: the intrinsic Kato period law of the specification, for an individual input,
is precisely the collection of critical prescriptions on all branches (omitting only p).
This includes the homogeneous case (b = 0). -/
public theorem periodLaw_iff (ratios : Ratios R.F)
    (pin : Pin placesQ (κ p) R.F.ρ R.F.J R.F.ζ R.F.v R.F.s)
    (T : Split p) (v : E.cofShape → ℤ) (b : ℤ_[p]) {z : BSDSpec.Kato.Γ → E.cofShape → T.Ω}
    (law : Law (E.gear p ((Units.coeHom _).comp (T.ψ.comp (cyc ℚ p)))) z)
    (cont : Continuous z) :
    PeriodLaw R.F pin T.toTower v b z ↔
      ∀ τ, E.Crit (R.F.y (sign τ)) p (wind τ) {p}
        (R.F.pair (R.F.y (sign τ)) v * b) (rinse (T.cut τ) z) := by
  constructor
  · intro h τ j f hf
    obtain ⟨n,χ,hp⟩ := T.label_test hf
    obtain ⟨w,c⟩ := exists_chart T.toTower law cont n
    obtain ⟨d,hd,r⟩ := h n
    apply (R.test_iff T v b c hp).mpr
    rw [(R.ratio_iff pin law b c hd).mp r]
    exact balanced_target hd b j χ _ hp.sign
  · intro h n
    obtain ⟨d,hd⟩ := ratios v n
    obtain ⟨w,c⟩ := exists_chart T.toTower law cont n
    obtain ⟨j⟩ := (inferInstance : Nonempty (Warp p))
    refine ⟨d, hd, (R.ratio_iff pin law b c hd).mpr (eq_target hd b j _ ?_)⟩
    intro χ
    obtain ⟨τ,f,hf,hp⟩ := T.test_label j χ
    exact ⟨sign τ, sign_cases τ, hp.sign, (R.test_iff T v b c hp).mp (h τ j f hf)⟩

end Rig
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato
