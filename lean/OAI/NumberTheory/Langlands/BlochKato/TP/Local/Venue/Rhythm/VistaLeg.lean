module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue.Rhythm.VistaFlat
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Arcade.Band.Bank.BankComplete
import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Product

/-!
# Tightness for leg equations; completeness
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue

open Studio DC BKF

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {R₀ : Type} [Ring R₀]
  {p : ℕ} [Fact p.Prime] {W : Warp R₀ (Paint K)}
  {V : Venue p W}

namespace Rhythm

variable (g : V.Rhythm)


local notation "T" => WittVector.teichmuller p

lemma tight_x {a : TiltO p} (ha : a ≠ 0) :
    g.X.Tight (Duet.x p (T a)) :=
  g.X.tight_teich a ha

lemma tight_y {a : TiltO p} (ha : a ≠ 0) (i : ℤ) :
    g.Y.Tight (Duet.y p i (T a)) := by
  change g.Y.Tight (Duet.R (Light.const (phi p i (T a))))
  rw [R.phi_teich]
  exact g.Y.tight_teich _ ((map_ne_zero_iff _ (R.wind p i).injective).mpr ha)

lemma p_ne (p : ℕ) [Fact p.Prime] : Tilt.pFlat p ≠ 0 :=
  norm_pos_iff.mp (by
    rw [Tilt.norm_pFlat]
    have hp := (Fact.out : p.Prime).pos
    positivity)

variable (hw : W.Flat p)
include hw

variable {g} in
lemma Vista.tight_shift (v : g.Vista) {a : TiltO p} (ha : a ≠ 0) :
    v.Tight (v.copy (Light.teich a) - p) := by
  refine v.tight_of_teich fun n d => ⟨a ^ n, pow_ne_zero n ha, fun ht z hz => ?_⟩
  obtain ⟨q,hq⟩ := sub_dvd_pow_sub_pow (v.copy (Light.teich a)) (p : Duet p) n
  rw [mul_comm _ q, sub_eq_iff_eq_add] at hq
  rw [map_pow, map_pow, hq, map_add, map_mul, map_pow, map_natCast, pow_zero hw]
  simp only [add_zero,Hom.mul_f,LinearMap.comp_apply,hz,map_zero]

lemma tight_xi (j : ℤ) :
    g.X.Tight (Duet.x p (ξ p j)) := by
  rw [ξ, z, R.phi_teich, map_sub, map_natCast]
  exact g.X.tight_shift hw
    ((map_ne_zero_iff _ (R.wind p j).injective).mpr (p_ne p))

lemma tight_yxi (i j : ℤ) :
    g.Y.Tight (Duet.y p i (ξ p j)) := by
  rw [ξ, z, R.phi_teich, map_sub, map_natCast]
  change g.Y.Tight (Duet.R (Light.const (phi p i (T _))) - p)
  rw [R.phi_teich, ← R.wind_add]
  exact g.Y.tight_shift hw
    ((map_ne_zero_iff _ (R.wind p (i+j)).injective).mpr (p_ne p))

theorem complete (I J : Gap p) :
    IsAdicComplete (Ideal.span {(p : g.vault I J), g.deposit I J (Duet.x p (z p))}) (g.vault I J) := by
  apply R.Arcade.Band.Bank.complete_pair
  · intro i
    refine ⟨i.n,fun z => ?_⟩
    rw [← Nat.cast_pow,R.Arcade.Band.Bank.natCast_act]
    exact killed hw i _
  · intro i
    have hn : IsNilpotent (g.run i (Duet.x p (z p))) :=
      g.X.nil_teich (Tilt.pFlat p) (p_ne p) (by simp) i
    obtain ⟨n,hn⟩ := hn
    refine ⟨n,fun z => ?_⟩
    rw [← map_pow, g.deposit_act, map_mul, map_pow, hn, mul_zero]
    rfl

end Rhythm
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.Venue
