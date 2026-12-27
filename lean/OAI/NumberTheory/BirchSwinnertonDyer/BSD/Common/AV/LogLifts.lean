module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RatNormPrescribe
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BlochLogDenom
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.BlochHeight
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Biext.RatLog

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common

namespace AV

variable (A : AV ℚ) {ι : Type} [Finite ι] (q : ι → A.dual.pts ℚ)

/-- At every finite place, every toric log is already realized by
an element of the torus. -/
private def IntegralLogs : Prop :=
  ∀ (p : Nat.Primes) (x : (A.bloch q).pts ℚ_[p]) (i : ι),
    ∃ u : ℚ_[p]ˣ, Real.log ‖(u : ℚ_[p])‖ = A.blochLog q (algebraMap ℚ ℚ_[p]) x i

private theorem exists_integralLogs :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, d ∣ n → IntegralLogs A (n • q) := by
  obtain ⟨d,hd,h⟩ := A.exists_blochLog_denom q
  refine ⟨d,hd,?_⟩
  intro n hn p x i
  let a := algebraMap ℚ ℚ_[p]
  obtain ⟨y,hy⟩ := A.poincare.blochProj_surjective q a x.base
  obtain ⟨t,ht⟩ := A.poincare.bloch_exists_incl_add (n • q)
    ((A.poincare.blochPower q n).app a y) x hy
  obtain ⟨u,hu⟩ := h p y i
  obtain ⟨k,hk⟩ := hn
  refine ⟨GS.Gm.unit (t i) * u ^ k, ?_⟩
  rw [← ht,map_add,Pi.add_apply]
  rw [Biext.blochLog_incl,Biext.blochLog_power]

  rw [Units.val_mul,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (Units.ne_zero _))
    (norm_ne_zero_iff.mpr (Units.ne_zero _)), Units.val_pow_eq_pow_val, norm_pow, Real.log_pow,
    hu, ← nsmul_eq_mul, ← mul_smul, mul_comm k d, ← hk]
  rfl

private theorem log_local_lifts (h : IntegralLogs A q) (p : Nat.Primes) (y : A.pts ℚ_[p]) :
    ∃ x : (A.bloch q).pts ℚ_[p], x.base = y ∧ A.blochLog q (algebraMap ℚ ℚ_[p]) x = 0 := by
  let a := algebraMap ℚ ℚ_[p]
  obtain ⟨x,hx⟩ := A.poincare.blochProj_surjective q a y
  choose u hu using h p x
  refine ⟨x - (A.blochIncl q).app a (fun i => GS.Gm.unit.symm (u i)), ?_, ?_⟩
  · change x.base = y at hx
    simp [sub_eq_add_neg,hx]
  · rw [map_sub,sub_eq_zero]
    funext i
    rw [Biext.blochLog_incl]
    exact (hu i).symm

private theorem log_correction (h : IntegralLogs A q) (x : (A.bloch q).pts ℚ) (i) :
    ∃ u : ℚˣ, ∀ p : Nat.Primes,
      Real.log ‖algebraMap ℚ ℚ_[p] u‖ =
        A.blochLog q (algebraMap ℚ ℚ_[p]) ((A.bloch q).extend ℚ ℚ_[p] x) i := by
  exact A.poincare.adicLog_correction (x.frame i)
    (fun p => h p ((A.bloch q).extend ℚ ℚ_[p] x) i)

private theorem log_global_lifts (h : IntegralLogs A q) (y : A.pts ℚ) :
    ∃ x : (A.bloch q).pts ℚ, x.base = y ∧ ∀ p : Nat.Primes,
      A.blochLog q (algebraMap ℚ ℚ_[p]) ((A.bloch q).extend ℚ ℚ_[p] x) = 0 := by
  obtain ⟨x,hx⟩ := A.poincare.blochProj_surjective q _ y
  choose u hu using A.log_correction q h x
  refine ⟨x - (A.blochIncl q).app (algebraMap ℚ ℚ) (fun i => GS.Gm.unit.symm (u i)), ?_, ?_⟩
  · change x.base = y at hx
    simp [sub_eq_add_neg,hx]
  · intro p
    rw [map_sub,map_sub,sub_eq_zero]

    funext i
    unfold GS.extend GS.mapPts
    rw [← (A.blochIncl q).naturality, Biext.blochLog_incl]
    exact (hu i p).symm

theorem log_lifts :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, d ∣ n →
      (∀ (p : Nat.Primes) (y : A.pts ℚ_[p]), ∃ x : (A.bloch (n • q)).pts ℚ_[p],
        x.base = y ∧ A.blochLog (n • q) (algebraMap ℚ ℚ_[p]) x = 0) ∧
      (∀ y : A.pts ℚ, ∃ x : (A.bloch (n • q)).pts ℚ, x.base = y ∧ ∀ p : Nat.Primes,
        A.blochLog (n • q) (algebraMap ℚ ℚ_[p]) ((A.bloch (n • q)).extend ℚ ℚ_[p] x) = 0) := by
  obtain ⟨d,hd,h⟩ := A.exists_integralLogs q
  exact ⟨d,hd,fun n hn => ⟨A.log_local_lifts _ (h n hn), A.log_global_lifts _ (h n hn)⟩⟩

end AV
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common
