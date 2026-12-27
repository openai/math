module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous.Frequencies
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.ThickDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Special

/-!
# From thick to conductors and their conditional densities
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous
open Common Filter BSDSpec.P8.Simultaneous
open Nat (Primes)
open BSDSpec BSDSpec.Conductor Function

def Secure (E : AV ℚ) (p : Primes) (L : Type) [Field L] [NumberField L] : Prop :=
  ∀ [Places L], Surjective (E.extend ℚ L) ∧
    ∀ x : (E.bc (algebraMap ℚ L)).Sha, p.val • x = 0 → x = 0

def Fortified (E : AV ℚ) (p q : Primes) : Prop :=
  ∀ n, (∃ k : ℕ, n = p.val ^ k) → n ∣ q.val - 1 → Secure E p (K q n)

def rate (E : AV ℚ) (p : Primes) (W : Subgroup Gal) : ℝ :=
  let Γ := W.map (E.ρₙ p.val)
  {g : Γ | ∀ x, g.val x = x → x = 0}.ncard / (Nat.card Γ : ℝ)

structure Calibration (E : AV ℚ) (p : Primes) (s : Set Primes) : Prop where
  prog : s ⊆ progression p
  cheb : IsChebotarev s
  safe : ∀ q ∈ s, Fortified E p q
  density : ∀ (U : Subgroup Gal), IsOpen (U : Set Gal) → U.Normal → ¬ p.val ∣ U.index →
    ∀ t, Reads ((U ⊓ cyclo p : Subgroup Gal) : Set Gal) t →
      ∃ d, HasConditionalDensity t s d ∧
        (1 - (E.rank : ℝ) / p.val) * rate E p (U ⊓ cyclo p) ≤ d ∧ d ≤ 1

theorem calibration {E : AV ℚ} {p : Primes} (h : E.Thick p) :
    ∃ s, Calibration E p s := by
  obtain ⟨S, hcl, hj, hc, hs, hd⟩ := h
  let s := {q | q ∈ progression p ∧ E.GoodAt (ratPlace q) ∧ (ratPlace q).arithFrob ∈ S}
  have hr : Reads S s := by
    refine ⟨hcl, hj, ?_⟩
    have he : ∀ᶠ q in cofinite, E.GoodAt (ratPlace q) := E.eventually_goodAt
    filter_upwards [he, (reads_progression p).oft] with q he' hp
    exact ⟨fun hq => ⟨hp.mp (hc _ hq), he', hq⟩, fun hq => hq.2.2⟩
  refine ⟨s, fun q hq => hq.1, hr.cheb, fun q hq => hs q hq.2.1 hq.1 hq.2.2, ?_⟩
  intro U ho hn hi t ht
  refine ht.estimate hr (OneMemClass.coe_nonempty _) ?_
  intro _ _ μ _ _
  unfold rate
  dsimp only
  rw [Set.ncard_def]
  exact hd μ U ho hi

namespace Calibration

variable {E : AV ℚ} {p : Primes} {s : Set Primes}

private theorem pos {r : ℕ} (h : r < p.val) : 0 < 1 - (r : ℝ) / p.val :=
  sub_pos.mpr ((div_lt_one (Nat.cast_pos.mpr p.prop.pos)).mpr (by exact_mod_cast h))

private theorem finiteGL (E : AV ℚ) (p : Primes) :
    Finite (E.Short p.val ≃ₗ[ZMod p.val] E.Short p.val) :=
  Finite.of_injective _ DFunLike.coe_injective

theorem plain (h : Calibration E p s) (hp : E.rank < p.val) {b : ℕ}
    (hb : let Γ := (cyclo p).map (E.ρₙ p.val)
          Nat.card Γ ≤ b * {g : Γ | ∀ x, g.val x = x → x = 0}.ncard) :
    ∃ d ∈ Set.Ioc (0 : ℝ) 1,
      HasConditionalDensity (progression p) s d ∧
      1 - (E.rank : ℝ) / p.val ≤ b * d := by
  have := finiteGL E p
  have hi : ¬ p.val ∣ (⊤ : Subgroup Gal).index := by
    rw [Subgroup.index_top]
    exact p.prop.not_dvd_one
  have hd := h.density ⊤ isOpen_univ inferInstance hi
  rw [top_inf_eq] at hd
  obtain ⟨d, hc, hd, hu⟩ := hd _ (reads_progression p)
  have hf : 1 ≤ b * rate E p (cyclo p) := by
    unfold rate
    dsimp only
    rw [← mul_div_assoc, one_le_div (Nat.cast_pos.mpr Nat.card_pos)]
    exact_mod_cast hb
  have hp' := pos hp
  have hy := (mul_le_mul_of_nonneg_left hf hp'.le)
  rw [mul_one, mul_left_comm] at hy
  have hy' := hy.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  exact ⟨d, ⟨pos_of_mul_pos_right (hp'.trans_le hy') (by positivity), hu⟩, hc, hy'⟩

private theorem few {α : Type} [Finite α] [Nonempty α] {C : ℕ} {D : Set α}
    (h : p.val * Dᶜ.ncard ≤ C * Nat.card α) :
    1 - (C : ℝ) / p.val ≤ (D.ncard : ℝ) / Nat.card α := by
  have hp : (0 : ℝ) < p.val := Nat.cast_pos.mpr p.prop.pos
  have ha : (0 : ℝ) < Nat.card α := Nat.cast_pos.mpr Nat.card_pos
  have e : (Nat.card α : ℝ) - D.ncard = Dᶜ.ncard := by
    rw [← Set.ncard_compl_add_ncard D, Nat.cast_add, add_sub_cancel_right]
  rw [sub_le_comm, one_sub_div ha.ne', e, div_le_div_iff₀ ha hp, mul_comm _ (p.val : ℝ)]
  exact_mod_cast h

theorem conditional (h : Calibration E p s) {C : ℕ}
    (U : Subgroup Gal) (ho : IsOpen (U : Set Gal)) (hn : U.Normal)
    {t : Set Primes} (ht : Reads U t)
    (hp : U.index + E.rank + C < p.val)
    (hb : let Γ := (U ⊓ cyclo p).map (E.ρₙ p.val)
          p.val * {g : Γ | ¬ ∀ x, g.val x = x → x = 0}.ncard ≤ C * Nat.card Γ) :
    ∃ d ∈ Set.Ioc (0 : ℝ) 1,
      HasConditionalDensity (progression p ∩ t) s d ∧
      1 - ((E.rank : ℝ) + C) / p.val ≤ d := by
  have := finiteGL E p
  have hi : ¬ p.val ∣ U.index := by
    have := U.quotient_finite_of_isOpen ho
    have : 0 < U.index := Nat.card_pos
    exact Nat.not_dvd_of_pos_of_lt this (by omega)
  rw [Set.inter_comm]
  obtain ⟨d, hc, hd, hu⟩ := h.density U ho hn hi _ (ht.inter (reads_progression p))
  have hp' := pos (show E.rank < p.val by omega)
  have hC := pos (show C < p.val by omega)
  have hf : 1 - (C : ℝ) / p.val ≤ rate E p (U ⊓ cyclo p) := few hb
  have hy := (mul_le_mul_of_nonneg_left hf hp'.le).trans hd
  refine ⟨d, ⟨(mul_pos hp' hC).trans_le hy, hu⟩, hc, le_trans ?_ hy⟩
  rw [add_div]
  nlinarith [show 0 ≤ ((E.rank : ℝ) / p.val) * ((C : ℝ) / p.val) by positivity]

end Calibration

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Simultaneous
