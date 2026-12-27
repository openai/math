module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.TameAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Cyclo
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# A tame generator acts as generator on qth roots
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular


open BSD.Common

variable {q : Nat.Primes}

lemma norm_lt_one_iff_red {x : ℤ_[q]} : ‖x‖ < 1 ↔ PadicInt.toZMod x = 0 := by
  rw [← PadicInt.not_isUnit_iff,← IsLocalRing.notMem_maximalIdeal,
    ← PadicInt.ker_toZMod,not_not]
  rfl

lemma red_cont (q : Nat.Primes) : Continuous (PadicInt.toZMod (p := q)) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt,map_zero]
  apply tendsto_const_nhds.congr'
  filter_upwards [Metric.ball_mem_nhds (0 : ℤ_[q]) zero_lt_one] with x hx
  exact (norm_lt_one_iff_red.mp (by simpa using hx)).symm

/-- Reduction on units. -/
def redUnits (q : Nat.Primes) : ℤ_[q]ˣ →ₜ* (ZMod q)ˣ :=
  ⟨Units.map PadicInt.toZMod.toMonoidHom, Units.continuous_map (red_cont _)⟩

lemma redUnits_val (x : ℤ_[q]ˣ) : (redUnits q x).val = PadicInt.toZMod x.val := by rfl

lemma redUnits_surjective (q : Nat.Primes) : Function.Surjective (redUnits q) := by
  intro u
  obtain ⟨x,hx⟩ := ZMod.ringHom_surjective PadicInt.toZMod u.val
  have h : IsUnit x := by
    by_contra hn
    rw [PadicInt.not_isUnit_iff,norm_lt_one_iff_red,hx] at hn
    exact Units.ne_zero _ hn
  exact ⟨h.unit, Units.ext hx⟩

@[expose] def tameCyclo (q : Nat.Primes) : Gq q →ₜ* (ZMod q)ˣ :=
  (redUnits q).comp ⟨cyc _ _,cyc_continuous ..⟩

lemma tameCyclo_wild {w : Gq q} (hw : w ∈ Wq q) : tameCyclo q w = 1 := by
  obtain ⟨n,hn⟩ := Wq_pow_discrete (tameCyclo q) hw
  apply Units.ext
  rw [← hn,Units.val_pow_eq_pow_val,ZMod.pow_card_pow]

lemma IsTameGen.tameCyclo_gen {τ : Gq q} (ht : IsTameGen τ) (u : (ZMod q)ˣ) :
    ∃ n : ℕ, tameCyclo q τ ^ n = u := by
  obtain ⟨v,rfl⟩ := redUnits_surjective q u
  obtain ⟨σ,hσ,rfl⟩ := cyc_Iq_surjective q v
  change ∃ n : ℕ, tameCyclo q τ ^ n = tameCyclo q σ
  refine ht.induction (P := fun σ => ∃ n : ℕ, tameCyclo q τ ^ n = tameCyclo q σ) hσ ?_ ?_
  · exact (isClosed_discrete {y | ∃ n : ℕ, tameCyclo q τ ^ n = y}).preimage
      (tameCyclo q).continuous
  · intro n w hw
    exact ⟨n, by rw [map_mul,map_pow,tameCyclo_wild hw,mul_one]⟩

lemma quad_odd {q : Nat.Primes} (hq : q.1 ≠ 2) :
    ∃ d : ℤ_[q]ˣ →ₜ* ℤˣ,
      (∀ w ∈ Wq q, d (cyc ℚ_[q] q w) = 1) ∧
      ∀ τ, IsTameGen τ → d (cyc ℚ_[q] q τ) = -1 := by
  let c : (ZMod q)ˣ →ₜ* ℤˣ :=
    ⟨Units.map (quadraticChar (ZMod q)).toMonoidHom, continuous_of_discreteTopology⟩
  refine ⟨c.comp (redUnits q), fun w hw => ?_, fun τ ht => ?_⟩
  · change c (tameCyclo q w) = 1
    rw [tameCyclo_wild hw,map_one]
  · change c (tameCyclo q τ) = -1
    obtain ⟨a,ha⟩ := quadraticChar_exists_neg_one (F := ZMod q) (by
      rw [ringChar.eq (ZMod q) q.1]; exact hq)
    have ha0 : a ≠ 0 := by rintro rfl; simp at ha
    obtain ⟨n,hn⟩ := ht.tameCyclo_gen (Units.mk0 a ha0)
    refine (Int.units_eq_one_or _).resolve_left fun he => ?_
    have : c (Units.mk0 a ha0) = 1 := by rw [←hn,map_pow,he,one_pow]
    have : (1:ℤ) = -1 := (show quadraticChar _ a = (1:ℤ) from congrArg Units.val this).symm.trans ha
    contradiction

lemma red_unique (f : ℤ_[q] →+* ZMod q) (x : ℤ_[q]) :
    PadicInt.toZMod x = f x := by
  let n := (f x).val
  have h : ‖x - n‖ < 1 := by
    rw [← PadicInt.not_isUnit_iff]
    intro hu
    have hv := (hu.map f).ne_zero
    simp [n] at hv
  rw [norm_lt_one_iff_red, map_sub,map_natCast,ZMod.natCast_zmod_val] at h
  exact sub_eq_zero.mp h

lemma cyc_toZMod {K : Type*} [Field K] [CharZero K] (q : Nat.Primes) (g : GalAbs K) :
    PadicInt.toZMod (cyc K q g).val = (cycMod K q g).val := by
  have hd : q.1 ∣ q.1 ^ 1 := by simp
  rw [cycMod_cast g hd, ← cyc_toZModPow]
  exact red_unique ((ZMod.castHom hd _).comp (PadicInt.toZModPow 1)) _

lemma tameCyclo_eq (g : Gq q) : tameCyclo q g = cycMod ℚ_[q] q g := by
  apply Units.ext
  exact cyc_toZMod _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular
