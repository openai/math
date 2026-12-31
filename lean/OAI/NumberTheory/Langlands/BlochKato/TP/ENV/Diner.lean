module

public import OAI.NumberTheory.Langlands.BlochKato.TP.ENV.Mesa
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Stage.Primed.Brewery
import OAI.NumberTheory.Langlands.BlochKato.TP.Armor.Fee.Stamp

/-!
# Eventual mesa inputs from stage assumptions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP


namespace ENV

open Studio Local Armor Filter BKF
open Shader

variable {K R : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K] [Ring R]
  {p : ℕ} [Fact p.Prime] {X : Warp R (Paint K)}
  {I : Type} [Fintype I] [DecidableEq I]
  {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]}
  {S : Shader p I} {D : Finset (Place ℚ)} {g : Gleam p X (tack K)}

theorem timer_le_tariff (sf : Safe p D) (x) {b t c : ℝ}
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hi : t * Real.log p ≤ c) :
    timer p (tack K x) (t * b) ≤ tariff K D c x b := by
  have mem := sf.prime (rat p) (by erw [rat,FinPlace.p_ratEquiv_symm])
  rw [timer_apply,Spot.tick_apply,Spot.pin_top, mul_right_comm]
  apply tack_mono
  refine le_trans (smul_le_smul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hi hb) (Pin.base_nonneg _)) ?_
  exact Finset.single_le_sum (f := fun v => (c*b) • Pin.base v)
    (fun _ _ => smul_nonneg (mul_nonneg hc hb) (Pin.base_nonneg _)) mem

theorem Shader.Hops.table (hop : S.Hops g) (sf : Safe p D) :
    ∀ᶠ c in atTop, S.Table D c g := by
  obtain ⟨t,_,go⟩ := hop
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (t * Real.log p)] with c hc hi
  intro x y E l h b _ _ _ _ _ _ ne sash pos el le
  exact go ne sash pos el ((add_le_add le_rfl (timer_le_tariff sf x pos.le hc hi)).trans le)

theorem meter_of_mantle {c} (ma : Mantle ρ D c X.F) (sf : Safe p D) (nn : 0 ≤ c) :
    Meter X ρ D c := by
  intro m x y E l h b ne sash pos
  obtain ⟨u,hu,k⟩ := Fee.stamp_add (m := m) (e := E) sf (mul_nonneg nn pos.le) le_rfl
  let t := u / Real.log p
  have hp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)
  have ht := div_nonneg hu hp.le
  refine ⟨t,ht,?_⟩
  suffices ex : ∃ V : Matrix I I ((X.F m).Op (X.F m) {seam x y E}
      (tariff K D c x b + timer p (tack K x) t)), Tinted m ρ V by
    exact ex.imp fun _ hv => ⟨add_nonneg (tariff_nonneg nn pos.le) (map_nonneg _ ht),
      zero_add _,hv⟩
  rw [timer_apply,Spot.tick_apply,Spot.pin_top,show t * Real.log p = u from div_mul_cancel₀ u hp.ne',
    tariff,← map_add]
  exact ma m ne sash k

/-- Scalar conditions packaging also local hop existence. -/
structure Diner (g : Gleam p X (tack K)) (D : Finset (Place ℚ)) : Prop where
  house : ∃ t, House X p t
  vicinal : g.Vicinal
  table {I : Type} [Fintype I] [DecidableEq I] {S : Shader p I} :
    S.Good → ∀ᶠ c in atTop, S.Table D c g
  supply {I : Type} [Fintype I] [DecidableEq I] {ρ : AbsGal ℚ →* Matrix I I ℤ_[p]} :
    Sound ρ D → Orchestra X ρ D ∧ ∀ᶠ c in atTop, Meter X ρ D c

namespace Diner

theorem make {P : Stage K} {g : Gleam p (P.spools.warp p) (tack K)}
    (prim : P.Primed) (ch : ∀ U, (P.F U).Chord) (strong : Strong P)
    (sf : Safe p D) (vic : g.Vicinal)
    (hop : ∀ {I : Type} [Fintype I] [DecidableEq I] {S : Shader p I}, S.Good → S.Hops g) :
    Diner g D where
  house := ⟨_,prim.house p ch⟩
  vicinal := vic
  table good := (hop good).table sf
  supply s := by
    refine ⟨prim.orchestra strong sf s,?_⟩
    filter_upwards [strong.mantle sf s,eventually_ge_atTop 0] with c mc hn
    exact meter_of_mantle mc sf hn

theorem flat (k : Diner g D) : X.Flat p :=
  let ⟨_,h⟩ := k.house; h.flat

theorem counter (k : Diner g D) (good : S.Good) (s : Sound ρ D) :
    Counter S ρ g := ⟨good,s.cont,k.flat⟩

theorem mesas (k : Diner g D) (good : S.Good) (s : Sound ρ D)
    (res : ∀ v, ρ ((base p).galMap v) = S.ρ v) :
    ∀ᶠ c in atTop, Mesa S ρ D g c := by
  obtain ⟨o,m⟩ := k.supply s
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop S.budget,k.table good,m]
    with c pos budget table meter
  exact ⟨pos,budget,k.house,k.counter good s,res,o,k.vicinal,table,meter⟩

end Diner
end ENV
end OAI.NumberTheory.Langlands.BlochKato.TP
