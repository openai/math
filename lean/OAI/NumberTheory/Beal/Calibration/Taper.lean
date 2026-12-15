module

public import OAI.NumberTheory.Beal.Calibration.TaperDefinitions
public import OAI.NumberTheory.Beal.WindowPrice.System
public import OAI.NumberTheory.Beal.Profile.Rules
public import OAI.NumberTheory.Beal.JetBounds.JetLaws
import OAI.NumberTheory.Beal.Calibration.TaperThermal
import OAI.NumberTheory.Beal.Calibration.Fee
import OAI.NumberTheory.Beal.Rate.Tactic

public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Calibration
open NumberField Filter OAI.NumberTheory.Transcendence.Arith Spectral WindowPrice
open scoped BigOperators

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K] [Profiles] [JetAPI K]
  (O : WindowPrice.System K)

namespace Taper

variable {s : Input K} {q : ℕ} {A : Type} [Fintype A] [Nonempty A]
    (S : State s q A)
    {v : FinPlace K} {y : Fin 2} {U t H : ℝ}

private theorem cold (h : 0 < H) (hq : 0 < q) (hm : 0 ≤ S.top) (hv : Aux s v y)
    (hδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ)
    {N : ℕ} [NeZero N] (hN : v.resPrime.val ^ 2 ∣ N)
    (hd : ∀ x i, S.d x + (Act.pure s U t).h i ∈ Set.Icc 0 H) :
    let a := Act.pure s U t
    O.C.cost (S.oldMarks + S.taps a + S.reserve a N H) / S.denom ≤
      O.C.cost (S.marks + S.taps a) / S.denom
      + (S.resCost a N H - gain S H t)
      + H / v.place.weight * (S.κ * S.oldMarks.fee / S.denom) := by
  intro a
  let W := O.W v (H * S.κ)
  have hk := mul_pos h S.κ_pos
  let R := S.oldMarks + S.taps a + S.reserve a N H
  let M := S.marks + S.taps a
  have hR : R.Pure := (Test.all_add ..).mpr
    ⟨(Test.all_add ..).mpr ⟨S.oldMarks_pure, (S.taps_taps a).pure⟩,
      (S.reserve_taps a N H).pure⟩
  have hM : M.Pure := (Test.all_add ..).mpr ⟨S.marks_pure, (S.taps_taps a).pure⟩
  have hf : R.fee = S.oldMarks.fee := by
    simp only [R, map_add, (S.taps_taps a).fee, (S.reserve_taps a N H).fee, add_zero]
  have hw : W.cost R ≤ W.cost M + S.denom * (S.resCost a N H - gain S H t) := by
    unfold W
    transfer_price (O.W_transfer v hk)
    intro L
    exact thermal S L h hq hm hv hδ hN hd
  have hp := O.pf_single v hk hR
  rw [hf] at hp
  have p := S.denom_pos hq
  rw [div_le_iff₀ p, add_mul, add_mul, div_mul_cancel₀ _ p.ne',
    mul_assoc (H / _), div_mul_cancel₀ _ p.ne']
  linear_combination hp + hw + O.dom v hk hM

end Taper

open Taper

theorem taper (s : Input K) : Taper s O.C.cost := by
  obtain ⟨v, y, hv⟩ := exists_aux s
  refine ⟨v.resPrime.val, v.resPrime.property.ne_zero, ?_⟩
  filter_upwards [State.eventually_old_fee s, Rate.small v.place.weight_pos,
    Rate.big_n (Module.finrank ℚ K), Rate.big_r s.band.len]
    with g hold hw he hlen D hD hp q A _ _ S ε U t hε hr hδ ht htU hU
  intro a H
  have : NeZero (D^2) := ⟨pow_ne_zero _ hD⟩
  have hpδ : (v.resPrime.val : 𝓞 K) ∣ S.P.stage.δ := by
    obtain ⟨n,hn⟩ := hδ
    exact hv.radical n _ ((Nat.cast_dvd_cast hp).trans hn)
  have hd (x : A) (i) : S.d x + a.h i ∈ Set.Icc 0 H := by
    have hi : a.h i ∈ Set.Icc 0 (g.r 12000) := by
      rcases i with (i|i)|i
      · exact ⟨ht.trans htU, hU⟩
      · exact ⟨ht, htU.trans hU⟩
      · exact ⟨le_rfl,(g.r_pos _).le⟩
    constructor <;> rates [hr.d_bounds x]
  have err : waste S.P.angle s.band (Module.finrank ℚ K) H S.top q
      + H / v.place.weight * (S.κ * S.oldMarks.fee / S.denom)
      ≤ g.r (-10000) := by
    unfold waste
    rates [hr.top, hr.q_lo, hr.eta, hold S hr hε]
  have est := cold O S (g.r_pos 500000) hr.q_pos hr.top_pos.le hv hpδ
    (pow_dvd_pow_of_dvd hp 2) hd
  dsimp only [gain] at est
  linear_combination est + err

end OAI.NumberTheory.Beal.Calibration
