module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Vault
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Character.Bridge
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Waterline.DryDock
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Backlot

import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage.Root
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.RegImage.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.BacklotAccess

/-!
# The regulator and its compatibility with K transfer
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage

open Common Plate

open PathMark Thom BSDSpec.RegImage Slat Waterline
open Character

variable {E : EC ℚ} {n : ℕ}

private lemma inj (E : EC ℚ) (m : ℕ) : Function.Injective (localize E.sap m) :=
  Cord.Hom.push_injective ((sapOver E).twist m) ((sapOver E).symm.twist m)
    (fun _ => LinearMap.ext (sapEq E).symm_apply_apply)

private lemma res {m : ℕ} {p : E.qp.Pool} (h : p ≤ E.sap) (x : Target E m) :
    (((Dia.ofHom (QP.Pool.homOfLE h)).cordBQPiece 1 1 (add_zero _)).twist m).push
      (localize E.sap m x) = localize p m x := by
  rw [localize, Cord.Hom.push_push, localize]
  refine LinearMap.congr_fun (Cord.Hom.push_congr _ _ (fun _ => LinearMap.ext fun z => ?_)) _
  refine Subtype.ext ?_
  change (QP.Pool.homOfLE h).BQ (E.sap.ι.BQ z.val) = p.ι.BQ z.val
  rw [← DG.Hom.comp_apply,← QP.Hom.BQ_comp,QP.Pool.commute]

namespace Issue
variable {K : SourceK E n} {pr : Projection.{0} K (n+1)}
  (J : Joint E.sap.a E.sap.smooth pr)

private def reg : Ensemble K →ₗ[ℚ] Target E (n+1) :=
  (-(((-1)^n)/2 : ℚ)) •
    (((sapOver E).symm.twist (n+1:ℕ)).push ∘ₗ
      M.sparkL _ 1 (n+1:ℕ) ∘ₗ J.mark ∘ₗ (K.motivic _).subtype)

private lemma sap (x : Ensemble K) :
    localize E.sap (n+1) (reg J x) =
      (-(((-1)^n)/2 : ℚ)) • (J.mark x.val).spark 1 (n+1:ℕ) := by
  rw [reg, LinearMap.smul_apply, map_smul]
  simp only [LinearMap.comp_apply,M.sparkL_apply, Submodule.coe_subtype]
  congr 1
  refine (Cord.Hom.push_push ((sapOver E).twist (n+1:ℕ))
    ((sapOver E).symm.twist (n+1:ℕ)) ((J.mark x.val).spark 1 (n+1:ℕ))).trans ?_
  refine Eq.trans ?_ (Cord.Hom.push_id _)
  exact LinearMap.congr_fun (Cord.Hom.push_congr _ _ (fun _ =>
    LinearMap.ext (sapEq E).apply_symm_apply)) _

private lemma calc_cost {X : M.Obj} {a b : M X M.point}
    (h : (n.factorial : ℚ) • a = -b) (i m) :
    (-(((-1)^n)/2 : ℚ)) • a.spark i m = factor n • b.spark i m := by
  rw [← neg_neg b,← h,M.spark_neg,M.spark_smul,smul_neg,smul_smul,factor,mul_comm (2:ℚ),
    div_mul_eq_mul_div,neg_smul]
  have : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  rw [mul_comm ((-1 : ℚ)^n),mul_div_mul_left _ _ this]

private def new : Ledger E n where
  K := K
  reg := reg J
  projection := pr
  compute {p} h r β B z hz x hx := by
    refine (res h (reg J x)).symm.trans ?_
    rw [sap J x, map_smul]
    let m := n+1
    have pu : (J.mark x.val).Pure 2 (m:ℤ) := by
      rw [show (2:ℤ) = 2*(m:ℤ)-((2*n:ℕ):ℤ) by dsimp [m]; omega]
      exact J.pure x.val
    have gh := pu.ghost (sap_le E (by omega))
    refine (congrArg ((-(((-1)^n)/2 : ℚ)) • ·)
      (pu.spark_m gh (Dia.ofHom (QP.Pool.homOfLE h)) 1 rfl).symm).trans ?_
    rw [← hx]
    have t := J.port p.a p.smooth (QP.Pool.res h) (QP.Pool.res_a h) r β B z hz
    let y := flag (down h r) (B.port β z hz)
    let f := routeTip (down h r) B
    rw [capture,(y.atObj _).pure_m.weight.wt_comp₀,(f.coda.pure_outro _).weight.wt_pre₀]
    exact calc_cost t _ _

end Issue

theorem underwrite (E : EC ℚ) (n : ℕ) (hn : 1 ≤ n) :
    Nonempty (Ledger E n) := by
  have d : 0 < 2*n := by omega
  obtain ⟨K,⟨pr⟩⟩ := RationalK.model.{0} (SymPair E.sap.S) d (n+1)
  have := pool_connected E E.sap
  exact ⟨Issue.new (joint _ _ pr d (by omega))⟩

namespace Ledger

variable (L : Ledger E n)

private lemma issue_eq {pr : Projection.{0} L.K (n+1)}
    (J : Joint E.sap.a E.sap.smooth pr) (x : Ensemble L.K) :
    L.reg x = Issue.reg J x := by
  obtain ⟨r,-,β,B,z,_,hz,q,hq,hβ⟩ := cover L.K x
  apply smul_right_injective _ hq
  beta_reduce
  rw [← map_smul, ← map_smul]
  apply inj
  rw [L.compute (le_refl E.sap) r β B z hz (q • x) hβ]
  exact ((Issue.new J).compute (le_refl E.sap) r β B z hz (q • x) hβ).symm

private lemma hook_two_n (n : ℕ) : hook (2*n) = (-1)^n := by
  induction n with
  | zero => simp [hook_zero]
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one,hook_add,ih,pow_succ,
      two_mul ((2:ℤ)*n), Dia.sg_add, Dia.sg_mul_self, one_mul]
    have : hook 2 = -1 := by
      unfold hook; norm_num
    rw [this]

/-- Any transfer along the K bridge gives an explicit lift through
the regulator source. The regulator, in puncture coordinates, is
minus the character spark. -/
theorem bridge (hn : 1 ≤ n)
    {pr : Projection.{0} L.K (n+1)} {y} {x : Ensemble L.K}
    (h : Bridge E.sap.a E.sap.smooth pr y x) :
    localize E.sap (n+1) (L.reg x) =
      -((VB.ch y).wt (n+1:ℕ)).spark 1 (n+1:ℕ) := by
  have := pool_connected E E.sap
  let J := joint E.sap.a E.sap.smooth pr (by omega) (by omega)
  rw [L.issue_eq J,Issue.sap,J.bridge y x h,
    M.spark_smul, smul_smul,neg_mul,neg_smul]
  have d : (-1:ℚ)^n/2 * (2 * ((hook ((2*n:ℕ):ℤ)) : ℚ)) = 1 := by
    rw [←mul_assoc,div_mul_cancel₀ _ (by norm_num)]
    exact_mod_cast show (-1:ℤ)^n * hook (2*n) = 1 from by
      rw [← hook_two_n, hook_self]
  rw [d, one_smul]

theorem bridge_covers {pr : Projection.{0} L.K (n+1)}
    (y : VB.K E.sap.obj ((2*n:ℕ):ℤ)) : ∃ x, Bridge E.sap.a E.sap.smooth pr y x :=
  bridge_total _ _ pr (transfers_sap E) y

theorem has_K (hn : 1 ≤ n) : backlot E (n+1) ≤ L.reg.range := by
  rw [backlot_eq]
  intro ξ hξ
  obtain ⟨y,hy⟩ := mem_backyard_succ.mp hξ
  obtain ⟨x,h⟩ := L.bridge_covers (pr := L.projection) y
  refine ⟨-x, inj E _ ?_⟩
  rw [map_neg,map_neg,L.bridge hn h,neg_neg]; exact hy.symm

end Ledger
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.RegImage
