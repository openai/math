module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Procurement
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Deck
import OAI.ArithmeticGeometry.Langlands.Word.Card

/-!
# Calibration mission
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open EN Lab _root_.Filter


/-- A fixed calibration mission (for all radii). -/
structure Mission where
  K : Type
  [group : Group K]
  [top : TopologicalSpace K]
  [gal : GalCompact K]
  C : Reel K
  D : Hub
  S : Roll K
  E : ∀ k, Engine (C.surface S k)
  P : Pattern C D
  d : ℕ
  r : ℝ
  quality : C.Quality D.ℓ
  budget : C.Budget S
  primed : ∀ k, Primed (E k)
  power : ∀ k, Pump.Power (E k)
  pos : 0 < r
  rate : ∀ k, 0 < k → (E k).X.rate (ofFinite (D.W k)) = r
  valid : P.Valid d
  thermal : Noise.Thermal

namespace Mission

open ArithmeticGeometry.Langlands

attribute [instance] group top gal

variable (m : Mission)

abbrev B := m.C.surface m.S

abbrev deck : Deck m.C := ⟨m.B,m.E,m.primed,fun _ => rfl⟩

abbrev g : Ground := m.deck.ground

def Plays (n : ℕ) := m.deck.Plays m.P m.r (Deck.window n)

theorem procure [Noise.Thermal] [LongPlane]
    (light : ∀ m : Mission, m.deck.Lighted) (play : ∀ (m : Mission) n, m.Plays n) :
    Procurement where
  acquire q b pr po pos rate P _ h :=
    let m : Mission := { C := _, D := _, S := _, E := _, r := _, d := _, P
                         quality := q, budget := b, primed := pr, power := po, pos, rate,
                         valid := h, thermal := inferInstance, K := _ }
    m.deck.acquire_deck m.valid (light m) (play m)


private lemma hem_den : ∀ᶠ k in atTop, Noise.Den k (hem k) := by
  have l := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 0.01)).bound zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually l, eventually_ge_atTop 1] with k h hk
  refine ⟨Nat.factorial_pos _, ?_⟩
  have tk : (1:ℝ) ≤ k := by exact_mod_cast hk
  have pk := zero_lt_one.trans_le tk
  let n := ⌊(k:ℝ) ^ (0.86:ℝ)⌋₊
  have hn : (n:ℝ) ≤ (k:ℝ) ^ (0.86:ℝ) := Nat.floor_le (by positivity)
  replace h : Real.log k ≤ (k:ℝ) ^ (0.01:ℝ) := by
    rw [one_mul,Real.norm_of_nonneg (Real.rpow_nonneg pk.le _),Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  calc
    (n.factorial:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
    _ ≤ (k:ℝ)^n := pow_le_pow_left₀ (by positivity)
      (hn.trans ((Real.rpow_le_rpow_of_exponent_le tk
        (by norm_num : (0.86:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))) _
    _ ≤ Noise.bound k := by
      rw [Noise.bound, ← Real.log_le_iff_le_exp (by positivity), Real.log_pow,
        show (0.87:ℝ) = 0.86 + 0.01 by norm_num, Real.rpow_add pk]
      exact mul_le_mul hn h (Real.log_nonneg tk) (by positivity)

lemma tune : Tune m.g m.D m.r := by
  have := m.thermal
  exact
    { exact' := fun _ => Noise.exact_palette ..
      good := fun n => UFrame.omega_le_atTop (((Noise.eventually_good _ n).and hem_den).mono
        fun _ ⟨g,d⟩ => g _ d)
      mass := by
        refine ⟨absDegree m.D.K * Real.log (resChar m.D.K).val,.of_forall fun k => ?_⟩
        change Noise.mass _ _ ≤ _ * k
        rw [Noise.mass,Nat.card_eq_fintype_card,Word.card,Nat.cast_pow,Real.log_pow,Nat.cast_mul]
        exact le_of_eq (by ring)
      physical := fun k => let p := m.primed k; ⟨p.cone, .inl p.split, p.physical⟩
      pos := m.pos
      rate := UFrame.omega_le_atTop ((eventually_gt_atTop 0).mono m.rate) }
end Mission

end OAI.NumberTheory.Langlands.BlochKato.Cal
