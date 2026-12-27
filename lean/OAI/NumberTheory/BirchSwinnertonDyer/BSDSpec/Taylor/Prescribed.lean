module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor.Records
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Cubic.Change.Change
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Prescribe


set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor

open Complex Filter Set Topology
open scoped ComplexOrder

open BSD.Common Cubic WeierstrassCurve
set_option backward.isDefEq.respectTransparency false
open scoped Classical

local notation "Ω" => AlgebraicClosure ℚ
private abbrev rat := algebraMap ℚ Ω

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

private lemma gal (g : BSD.GalAbs ℚ) (x y : Ω) (k : (E.map rat).toAffine.Equation x y) :
    ∃ w, g • (show (grp E).pts Ω from aff E rat x y k) = aff E rat (g x) (g y) w :=
  ⟨_, map_aff E g.toRingHom (Subsingleton.elim _ _) x y k⟩

private lemma disc_twist (d : ℤ) (hd : d ≠ 0) :
    ∃ _ : (twist E d).IsElliptic, (ec E).DiscTwist (ec (twist E d)) d := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (d : Ω) (by norm_num : 0 < 2)
  have un : u ≠ 0 := by
    rintro rfl
    simp [eq_comm,hd] at hu
  let T := twist E d
  let c : VariableChange Ω := ⟨Units.mk0 u un,0,u*E.a₁/2,u^3*E.a₃/2⟩
  have h : c • T.map rat = E.map rat := by
    ext <;> simp [variableChange_def,c,T,twist,rat,←hu] <;> field_simp <;> ring
  have : T.IsElliptic := by
    have n := (E.map rat).isUnit_Δ
    rw [←h, variableChange_Δ, map_Δ, isUnit_iff_ne_zero] at n
    exact ⟨isUnit_iff_ne_zero.mpr (fun h => n (by rw [h,map_zero,mul_zero]))⟩
  refine ⟨this,Change.iso c h,?_⟩
  let e : (grp E).pts Ω ≃+ (grp T).pts Ω := GS.isoPt (Change.iso c h) (.id Ω)
  have eq {x y : Ω} (k : (E.map rat).toAffine.Equation x y) :
      e (aff E rat x y k) = aff T rat _ _ (Change.affine c h k) :=
    Change.act_affine c h k
  intro z hz g P
  change g • e P = _ • e (g • P)
  rcases aff_or_zero E rat P with ⟨x,y,k,rfl⟩|rfl
  case inr => simp
  rw [eq,(gal T _ _ _ _).choose_spec,(gal E _ _ _ _).choose_spec,eq]
  have hz' : g z = z ↔ g u = u := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hz.trans hu.symm) with rfl|rfl <;> simp
  simp only [hz']
  have sq : (g u)^2 = u^2 := by rw [← map_pow,hu,map_intCast]
  split_ifs with pos
  · simp [Change.xNew,Change.yNew,c,pos,map_ofNat]
  have neg := (sq_eq_sq_iff_eq_or_eq_neg.mp sq).resolve_left pos
  rw [neg_smul, one_smul]
  apply (ofPt T rat).symm.injective
  rw [map_neg,ofPt_symm_aff,ofPt_symm_aff]
  simp [Affine.Point.mk,Affine.negY,Change.xNew,Change.yNew,
    c,neg,map_ofNat,toAffine,T,twist]
  ring

theorem Records.prescribed {E : WeierstrassCurve ℚ} {P : Page} (h : Records E P) :
    Prescribed E P := by
  let _ := h.elliptic
  rw [h.page]
  intro M hM he hl j hj
  refine ((ec E).prescribed M hM he hl j (by omega)).mono ?_
  rintro d ⟨hd,hq,hm,hs,-,ht⟩
  obtain ⟨_,hw⟩ := disc_twist E d (by omega)
  obtain ⟨hr,hc,_⟩ := ht _ hw
  refine ⟨hq,hd,?_,hs.trans (mul_comm ..), _, records _, ?_, hc⟩
  · simp [← ZMod.intCast_zmod_eq_zero_iff_dvd,hm]
  · rw [EC.analyticOrderAt_one] at hr
    exact_mod_cast hr

theorem competitor {P : Page} (h : P ∈ Pages) : ∃ Q ∈ Pages, P ≠ Q := by
  obtain ⟨E,h⟩ := h
  obtain ⟨d,-,hd,-,-,Q,hQ,-,hN⟩ :=
    (h.prescribed (8*P.N) (Nat.mul_pos (by decide) h.positive)
      (dvd_mul_right ..) (dvd_mul_left ..) 0 (by decide)).nonempty
  have hn : P.N < Q.N := by
    rw [hN]
    exact lt_mul_of_one_lt_right h.positive (one_lt_pow₀ hd (by decide))
  exact ⟨Q,⟨_,hQ⟩,fun he => hn.ne (congrArg Page.N he)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Taylor
