module

public import OAI.NumberTheory.Langlands.FiniteRS.InterimOps
public import OAI.NumberTheory.Langlands.FiniteRS.Tate
import OAI.NumberTheory.Langlands.FiniteRS.UscPole
import OAI.NumberTheory.Langlands.FiniteRS.Entries

/-! # Identification and assembly -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FiniteRS

open Filter _root_.MeasureTheory BZ

section
variable [CrossingInput] {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [instM : MeasurableSpace K] [instB : BorelSpace K]
  {ψ : AddCharacter K} {x y : Irr K} (hc : ψ ≠ 1)

include hc

lemma ratio_interim_rep (gx : x.Generic) (gy : y.Generic) {m d : ℕ}
    (hm : 0 < m) (hx : x.rank = m+d) (hy : y.rank = m) :
    ratio ψ (x.repAt hx) (y.repAt hy) = (correction x y * interim ψ x y).val := by
  rw [ratio_interim hm (generic_rep gx hc hx) (generic_rep gy (inv_ne_one.mpr hc) hy),
    Irr.ofRep_repAt,Irr.ofRep_repAt]

lemma interim_fe (gx : x.Generic) (gy : y.Generic) : HasPivotFE ψ x y (interim ψ x y) := by
  intro m' b'
  have : m' = instM := b'.measurable_eq.trans instB.measurable_eq.symm
  subst m'
  intro m d hm hx hy μ hμ W hw W' hw' Φ hΦ
  rw [(good_rep hc gx gy hm hx hy hμ).fe ⟨hw,hw',hΦ⟩, ratio_interim_rep hc gx gy hm hx hy]
  rfl


include instM instB in
lemma HasPivotFE.unique {γ γ' : MerUnits} (gx : x.Generic) (gy : y.Generic)
    (hy : 0 < y.rank) (h : y.rank ≤ x.rank)
    (f : HasPivotFE ψ x y γ) (g : HasPivotFE ψ x y γ') :
    γ = γ' := by
  obtain ⟨d,hx⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨_,_,_,t,e⟩ := (good_rep hc gx gy hy hx rfl (dQ_measure ψ)).test
  have q := f hy hx rfl (dQ_measure ψ) t.hw t.hw' t.sb
  rw [g hy hx rfl (dQ_measure ψ) t.hw t.hw' t.sb,e,mul_one,mul_one] at q
  exact mul_left_cancel (MerUnits.val_injective q.symm)

variable [FourierScale K]

lemma genericGamma_eq (gx : x.Generic) (gy : y.Generic) :
    genericGamma ψ x y = interim ψ x y := by
  rw [genericGamma]
  split
  · next h =>
      rcases mul_eq_zero.mp h with hx|hy
      · rw [Irr.eq_one_of_rank_zero hx, (interim_bichar hc).one]
      · rw [interim_symm hc,Irr.eq_one_of_rank_zero hy,(interim_bichar hc).one]
  · next h =>
      have hx : 0 < x.rank := Nat.pos_of_mul_pos_right (Nat.pos_of_ne_zero h)
      have hy : 0 < y.rank := Nat.pos_of_mul_pos_left (Nat.pos_of_ne_zero h)
      have a : HasPivotFE ψ x y (interim ψ x y) := @interim_fe _ _ _ _ _ instM instB _ _ _ hc gx gy
      have b : HasPivotFE ψ y x (interim ψ y x) := @interim_fe _ _ _ _ _ instM instB _ _ _ hc gy gx
      rw [interim_symm hc] at b
      have e := Classical.epsilon_spec (show ∃ γ, HasPivotFE ψ x y γ ∧ HasPivotFE ψ y x γ from
        ⟨_,a,b⟩)
      rcases le_total y.rank x.rank with h|h

      · exact HasPivotFE.unique hc gx gy hy h e.1 a
      · exact HasPivotFE.unique hc gy gx hx h e.2 b

lemma gamma_interim (x y : Irr K) : pairGamma ψ x y = interim ψ x y := by
  rw [pairGamma_def,genericGamma_eq hc (Irr.generic_ofSupport _) (Irr.generic_ofSupport _)]
  exact (interim_bichar hc).congr (support_regen _) (support_regen _)

omit hc in
lemma ratio_gamma : RatioGamma K := by
  intro _ hc _ _ gx gy _ _ hm hx hy
  rw [ratio_interim_rep hc gx gy hm hx hy,signedGamma,gamma_interim hc]
  rfl

omit [FourierScale K] in
private lemma rat_ge (gx : x.Generic) (gy : y.Generic) (h : y.rank ≤ x.rank) :
    (interim ψ x y).val ∈ rational (resCard K) := by
  rcases Nat.eq_zero_or_pos y.rank with z|p
  · rw [Irr.eq_one_of_rank_zero z, show interim ψ x 1 = 1 from
      (interim_bichar hc).swap.one x, map_one]
    exact one_mem _
  obtain ⟨_,h⟩ := Nat.exists_eq_add_of_le h
  have e := (good_rep hc gx gy p h rfl (dQ_measure ψ)).ratio_rat
  rw [ratio_interim_rep hc gx gy p h rfl,map_mul] at e
  rw [← inv_mul_cancel_left₀ (MerUnits.val_ne_zero (correction x y)) (interim ψ x y).val]
  exact mul_mem ((rational _).inv_mem (const_mem_rational _ _)) e

lemma interim_rat (x y : Irr K) :
    (interim ψ x y).val ∈ rational (resCard K) := by
  rw [← (interim_bichar hc).congr (support_regen x) (support_regen y)]
  rcases le_total (regen y).rank (regen x).rank with h|h
  · exact rat_ge hc (Irr.generic_ofSupport _) (Irr.generic_ofSupport _) h
  · rw [interim_symm hc]
    exact rat_ge hc (Irr.generic_ofSupport _) (Irr.generic_ofSupport _) h

omit [FourierScale K] in
private lemma ord_ge (x y : UPCusp K) (h : y.rank ≤ x.rank) (s : ℂ) :
    wind x.toIrr y.toIrr s ≤ (interim ψ x.toIrr y.toIrr).ord s := by

  obtain ⟨_,h⟩ := Nat.exists_eq_add_of_le h
  have e := (good_rep hc x.generic y.generic y.pos h rfl (dQ_measure ψ)).ord_lower
    (x:=x) (Irr.ofRep_repAt ..) (ratio_interim_rep hc x.generic y.generic y.pos h rfl) s
  rwa [Irr.ofRep_repAt,Irr.ofRep_repAt,MerUnits.ord_mul,correction,MerUnits.ord_const,zero_add] at e

private lemma ord_lower (x y : UPCusp K) (s : ℂ) :
    wind x.toIrr y.toIrr s ≤ (interim ψ x.toIrr y.toIrr).ord s := by
  rcases le_total y.rank x.rank with h|h
  · exact ord_ge hc x y h s
  · rw [wind_symm,interim_symm hc]
    exact ord_ge hc y x h s

private lemma usc_ord (x y : UPCusp K) : UscOrd x y (interim ψ x.toIrr y.toIrr) := by
  intro s
  apply le_antisymm _ (ord_lower hc x y s)
  have e := ord_lower (inv_ne_one.mpr hc) x.dual y.dual (1-s)
  rwa [x.toIrr_dual,y.toIrr_dual,wind_dual, ← MerUnits.ord_reflect,interim_reflect hc,
    MerUnits.ord_inv, neg_le_neg_iff] at e

omit [FourierScale K] in
lemma interim_nu (x y : Irr K) (s : ℂ) :
    interim ψ (x.nu s) y = (interim ψ x y).translate s := by
  simpa [Irr.nu] using interim_twists hc (mul_one _) x y (z:=s)

omit hc


theorem factors : Factors K where
  symm h x y := by rw [gamma_interim h,gamma_interim h,interim_symm h]
  reflect h x y := by rw [gamma_interim h,gamma_interim (inv_ne_one.mpr h),interim_reflect h]
  conjugate h x y := by rw [gamma_interim h,gamma_interim (inv_ne_one.mpr h),interim_conjugate h]
  nu h x y s := by rw [gamma_interim h,gamma_interim h,interim_nu h]
  twist h x y χ := by
    rw [gamma_interim h,gamma_interim h]
    have e : χ * χ⁻¹ = LocalChar.normPow K 0 := by simp
    simpa [Irr.twist_twist] using interim_twists h e x (y.twist χ)
  scale h x y a := by
    rw [gamma_interim h,gamma_interim (mt (AddCharacter.scale_unit_eq_one a).mp h),
      interim_scale h,centralPower,centralPower,map_mul]
  support h x y := by
    simpa only [gamma_interim h] using (interim_bichar h).support x y
  rational_mem h x y := by
    rw [gamma_interim h]
    exact interim_rat h x y
  ord_usc h x y s := by
    rw [gamma_interim h]
    exact usc_ord h x y s
  ord_count h x y s := by
    rw [gamma_interim h]
    exact count_of_usc _ (usc_ord h) ((interim_bichar h).support) (interim_nu h) x y s
  degree h x y := by
    rw [gamma_interim h]
    exact (usc_ord h x y).degree (interim_rat h _ _)


end

theorem theory_core [CrossingInput]
    [s : ∀ (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
      [MeasurableSpace K] [BorelSpace K], FourierScale K]
    [t : ∀ (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K],
      LocalTateAt K] :
    Theory where
  roots _ := rootsTheory
  factors K _ _ _ := by borelize K; exact factors
  balanced b _ h _ _ gx gy _ hm hx hy _ hμ :=
    balanced_of_ratio ratio_gamma b h gx gy hm hx hy hμ
  pivot h _ _ gx gy _ _ hm hx hy _ hμ := pivot_of_ratio h gx gy hm hx hy hμ ratio_gamma
  ofChar {K} _ _ _ _ h χ χ' := by
    borelize K
    exact tate_of_ratio ratio_gamma h χ χ'
end OAI.NumberTheory.Langlands.FiniteRS
