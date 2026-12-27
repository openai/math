module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Herbrand.Upper

/-!
# Basic properties of higher ramification groups
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory Filter Set
open NumberField
open BSD.Common.Herbrand

namespace BSD.Common.Herbrand

theorem isLower_inertia {R G : Type*} [CommRing R] [IsNoetherianRing R] [IsDomain R]
    [Group G] [Finite G] [MulAction G R] (I : Ideal R) (hI : I ≠ ⊤)
    (hf : ∀ g : G, (∀ x : R, g • x = x) → g = 1) :
    IsLower (fun i => (I ^ (i+1)).inertia G) := by
  let L (i : ℕ) := (I ^ (i+1)).inertia G
  have ha : Antitone L :=
    fun _ _ hij _ hx y => Ideal.pow_le_pow_right (Nat.succ_le_succ hij) (hx y)
  have hb : ∀ᶠ i in atTop, ∀ g ∈ L i, g = 1 := by
    rw [eventually_all]
    intro g
    by_cases h : ∀ i, g ∈ L i
    · suffices g = 1 from .of_forall fun _ _ => this
      apply hf
      intro x
      rw [← sub_eq_zero, ← Ideal.mem_bot, ← I.iInf_pow_eq_bot_of_isDomain hI]
      rw [Ideal.mem_iInf]
      exact fun i => Ideal.pow_le_pow_right (Nat.le_succ i) (h i x)
    · obtain ⟨i, hi⟩ := not_forall.mp h
      filter_upwards [eventually_ge_atTop i] with j hj hg
      exact False.elim (hi (ha hj hg))
  exact ⟨ha, hb.mono fun i hi => bot_unique (fun g hg => Subgroup.mem_bot.mpr (hi g hg))⟩

end BSD.Common.Herbrand

namespace BSD.FPlace

variable {F : Type} [Field F] [NumberField F] [Places F]
variable (K : Type) [Field K] [NumberField K] [Algebra K F]
variable (w : FPlace F)

theorem isLower : IsLower (w.lower K) := by
  apply isLower_inertia _ Ideal.IsPrime.ne_top'
  intro g hg
  suffices (g : F →+* F) = RingHom.id F by
    ext x
    exact congrArg (fun f : F →+* F => f x) this
  exact IsFractionRing.ringHom_ext (A := 𝓞 F) (fun x => congrArg ((↑) : 𝓞 F → F) (hg x))

theorem isUpper : IsUpper (w.upper K) :=
  (w.isLower K).isUpper

/-- Last positive break, or zero. -/
def breakBound : ℝ := Common.Herbrand.breakBound (w.upper K)

lemma breakBound_nonneg : 0 ≤ w.breakBound K :=
  (w.isUpper K).zero_le_breakBound

lemma upper_eq_bot {r : ℝ} (hr : w.breakBound K < r) :
    w.upper K r = ⊥ :=
  (w.isUpper K).eq_bot_of_lt hr

lemma antitone_lower : Antitone (w.lower K) :=
  (w.isLower K).anti

lemma antitone_upper : Antitone (w.upper K) :=
  (w.isUpper K).anti

omit [NumberField K] in
lemma mem_lower (g : Gal(F/K)) (i : ℕ) :
    g ∈ w.lower K i ↔ ∀ x : 𝓞 F, g • x - x ∈ w.asIdeal ^ (i+1) := Iff.rfl

omit [NumberField K] in
lemma lower_zero_eq : w.lower K 0 = w.asIdeal.inertia _ := by simp [lower]

lemma upper_nonpos_eq {r : ℝ} (hr : r ≤ 0) :
    w.upper K r = w.lower K 0 :=
  upper_nonpos _ hr

lemma upper_le_lower_zero (r : ℝ) : w.upper K r ≤ w.lower K 0 :=
  w.antitone_lower K (Nat.zero_le _)

lemma upper_phi (i : ℕ) : w.upper K (phi (w.lower K) i) = w.lower K i := by
  rw [upper, upper_eq, psi_phi]

end BSD.FPlace

end OAI.NumberTheory.BirchSwinnertonDyer
