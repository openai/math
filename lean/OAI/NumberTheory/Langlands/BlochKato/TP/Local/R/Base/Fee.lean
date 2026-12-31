module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Base.Slices
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Tariff
import OAI.NumberTheory.Langlands.BlochKato.TP.Exchange

/-!
# Fee for color masks at finite contacts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open Studio DC Function

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]
  {p : ℕ} [Fact p.Prime]

namespace Base

variable (B : Base K p)

variable (a : Angle) {e f : Seam K} {n m : ℕ} {s t : ℝ} {d d' : Paint K}


variable {l h b u : ℝ}

lemma clear (n i) : Clear (B.F n) (tack K i) :=
  fun r s hn => (B.loom n).covered i (show Pole.pin K r ⊓ Pole.pin K s = 0 by rw [← Pole.pin_inf, hn,map_zero])

lemma waive {r : Pin} (hr : 0 ≤ r)
    (hr' : ∀ x : PinPoint, x.rational = (rat p).toPlace → r x = 0)
    (n e) (ht : 0 ≤ t) :
    (B.F n).Waive (B.cuts a e t) (tack K a.x r) := by
  have hp : r ⊓ (⊤ : Spot p).tick t = 0 := by
    ext x
    rw [Voice.inf_apply, Voice.zero_apply]
    by_cases hx : x ∈ (⊤ : Spot p).zone
    · rw [hr' x (Spot.zone_top.mp hx)]
      exact inf_eq_left.mpr (map_nonneg (⊤ : Spot p).tick ht x)
    · rw [Spot.tick_off hx]
      exact inf_eq_right.mpr (hr x)
  exact (B.clear n a.x _ _ hp).waive.cut (Set.singleton_subset_iff.mpr (Set.mem_insert ..))

/-- Cost in valuation units. -/
structure Fee (e : Seam K) (F : GField) (u : ℝ) : Prop where
  nn : 0 ≤ u
  tariff (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (B.F n).Tariff (B.cuts a e t) (fun σ => B.cuts a (e.piece F σ) t) (B.tick a.x u)

lemma fee (F : GField) (hu : 0 ≤ u)
    (fee : ∀ n, ∃ g : Pin,
      (∀ x : PinPoint, x.rational = (rat p).toPlace → g x ≤ u * Real.log p) ∧
      (B.F n).Split (a.cut e) (fun σ => a.cut (e.piece F σ)) (tack K a.x g)) :
    B.Fee a e F u where
  nn := hu
  tariff n t ht := by
    obtain ⟨g,hg,sp⟩ := fee n
    let v := (⊤ : Spot p).tick u
    let r := (g - v) ⊔ 0
    have hr x (hx : x.rational = (rat p).toPlace) : r x = 0 := by
      rw [Voice.sup_apply, Voice.sub_apply, Spot.tick_on (Spot.zone_top.mpr hx)]
      exact sup_eq_right.mpr (sub_nonpos.mpr (hg x hx))
    have tr : (B.F n).Tariff (B.cuts a e t) (fun σ => B.cuts a (e.piece F σ) t)
        (tack K a.x g) := by
      have eq f : B.cuts a f t = {a.cut f, B.tick a.x t} := Set.pair_comm ..
      simp only [eq]
      exact sp.tariff _
    refine tr.discount (B.waive a le_sup_right hr n e ht) (map_nonneg _ hu) ?_
    rw [tick, timer_apply, ← map_add]
    exact (tack K a.x).monotone' (sub_le_iff_le_add'.mp le_sup_left)

private lemma rat_p : (rat p).p = ⟨p,Fact.out⟩ := by erw [rat, FinPlace.p_ratEquiv_symm]

lemma coarse_fee (he : e.Sash l h b) (F : GField) :
    B.Fee a e F (4*b * F.toll ⟨p,Fact.out⟩) := by
  apply B.fee a F (mul_nonneg (mul_nonneg (by norm_num) he.thick) (F.toll_nonneg _))
  intro n
  refine ⟨_, fun x hx => ?_,
    (B.chrom n).split a.ne he F (maskCost_maskPin _ _ he.thick)⟩
  rw [maskPin_finite _ _ hx, rat_p]
  exact le_of_eq (by unfold logPrime; dsimp; ring)

lemma mesh_fee (he : e.Sash l h b) (F : GField) {r : ℕ} (hr : 0 < r)
    (hu : 0 ≤ u) (h : meshFee F b r ⟨p,Fact.out⟩ ≤ u * Real.log p) :
    B.Fee a e F u := by
  refine B.fee a F hu (fun n => ?_)
  obtain ⟨g,_,hg,sp⟩ := (B.chrom n).mesh (B.guard n) a.ne he F hr
  refine ⟨g, fun x hx => ?_, sp⟩
  rwa [hg hx, rat_p]

lemma plus (d : Paint K) (hu : 0 ≤ u) : d ≤ d + B.tick a.x u :=
  le_add_of_nonneg_right (map_nonneg _ hu)

/-- If adding the fee kills a class, shortening kills it too. -/
lemma thin_zero (he : Fray e) (hs : 0 ≤ s) (hu : 0 ≤ u)
    {z : B.slot a e n (s+u) d}
    (hz : ((B.F n).up _ (B.plus a d hu)).f z = 0) :
    (B.thin a n e d hs (le_add_of_nonneg_right hu)).map.f z = 0 := by
  have aux := Fabric.splice_window (map_nonneg (B.tick a.x) hs)
    ((B.tick_reg a he n a.x).monic hu) (map_add (B.tick a.x) s u)
    (d + B.tick a.x u)
  rw [add_sub_cancel_right] at aux
  obtain ⟨i,_,ses⟩ := aux
  apply ses.inj
  rw [Fabric.To.map_trans, map_zero]
  exact hz

namespace Fee

variable {B a} {F : GField} (fee : B.Fee a e F u)

lemma joint (he : Fray e) (hs : 0 ≤ s)
    {z : B.slot a e n (s+u) d}
    (hz : ∀ σ, (((fee.tariff n (add_nonneg hs fee.nn)).cover σ).map d).f z = 0) :
    (B.thin a n e d hs (le_add_of_nonneg_right fee.nn)).map.f z = 0 :=
  B.thin_zero a he hs fee.nn ((fee.tariff n (add_nonneg hs fee.nn)).detect le_rfl _ hz)

end Fee

end Base
end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
