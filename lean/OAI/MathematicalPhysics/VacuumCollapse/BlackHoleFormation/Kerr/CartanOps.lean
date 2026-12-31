module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Lin
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing

/-!
# Operations in the Cartan system

Lemmas on two-forms, the Weyl representation, and the physical
projection from stabilizer variables.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr

open scoped Extensions.Matrix

set_option autoImplicit false

open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped Matrix Matrix.Norms.Elementwise ContDiff
sb_fix_matrix

noncomputable section

open SmoothBranching.CEFE Lin

public section
open SmoothBranching
open scoped SmoothBranching.PolyFamily SmoothBranching.VRing

/-! ## Two-forms on vector arguments -/

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

lemma on₂_e4 (r : Two E) (i j : Fin 4) :
    on₂ r (e4 i) (e4 j) = r.get i j := by
  simp [on₂, e4, Pi.single_apply, sum4_eq]

lemma on₂_flip (r : Two E) (u v : V 4) :
    on₂ r u v = - on₂ r v u := by
  simp only [on₂, sum4_eq, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Two.get_flip, smul_neg, smul_neg, smul_comm]

lemma on₂_diag (r : Two E) (u : V 4) : on₂ r u u = 0 := by
  have : (2:ℝ) • on₂ r u u = 0 := by
    rw [two_smul, add_eq_zero_iff_eq_neg]
    exact on₂_flip ..
  exact (smul_eq_zero.mp this).resolve_left (by norm_num)

lemma sum_e4 (v : V 4) : ∑ i, v i • e4 i = v := by
  ext
  simp [e4, Pi.single_apply]

lemma eq_of_e4 {f g : V 4 → E}
    (hf : IsLinearMap ℝ f) (hg : IsLinearMap ℝ g)
    (h : ∀ i, f (e4 i) = g (e4 i)) (v : V 4) : f v = g v := by
  change hf.mk' _ v = hg.mk' _ v
  rw [← sum_e4 v]
  simp only [map_sum, map_smul, IsLinearMap.mk'_apply, h]

lemma on₂_pull (r : Two E) (P : Mat 4 4) (u v : V 4) :
    on₂ (pull₂ P r) u v = on₂ r (P *ᵥ u) (P *ᵥ v) := by
  revert u
  refine eq_of_e4 (by poly_fam) (by poly_fam) fun i => ?_
  revert v
  refine eq_of_e4 (by poly_fam) (by poly_fam) fun j => ?_
  rw [on₂_e4, pull₂_get]
  simp only [e4, Matrix.mulVec_single_one]
  rfl

lemma on₂_col (r : Two E) (P : Mat 4 4) (i j : Fin 4) :
    on₂ r (P.col i) (P.col j) = (pull₂ P r).get i j :=
  (pull₂_get ..).symm

lemma pull₁_e4 (P : Mat 4 4) (i : Fin 4) :
    pull₁ P e4 i = P.col i :=
  (sum4_eq _).trans (sum_e4 (P.col i))

lemma pull₁_legs (e : Frm (V 4)) (h : (legsMat e).det ≠ 0) :
    pull₁ (legsMat e)⁻¹ e = e4 := by
  have eq : pull₁ (legsMat e) e4 = e := funext fun i => pull₁_e4 _ i
  conv_lhs => arg 2; rw [← eq]
  rw [← pull₁_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), pull₁_one]

lemma on₂_weyl {r : Raw} (h : r.cof.det ≠ 0) (i j : Fin 4) :
    on₂ (weyl r) (r.A i).e (r.A j).e = r.r.get i j := by
  change on₂ (weyl r) (r.cof.col i) (r.cof.col j) = _
  rw [on₂_col, weyl, ← pull₂_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
    pull₂_one]

end

lemma on₂_infrot (m : LorAlg) (w : Two LorAlg) (u v : V 4) :
    on₂ (infrot m w) u v =
      m.br (on₂ w u v) - on₂ w (m.act u) v - on₂ w u (m.act v) := by
  revert u
  refine eq_of_e4 (by poly_fam) (by poly_fam) fun i => ?_
  revert v
  refine eq_of_e4 (by poly_fam) (by poly_fam) fun j => ?_
  rw [on₂_e4, on₂_e4]
  apply get_two
  intro i j
  rw [Two.get_flip, lBr₂_neg, on₂_flip, on₂_flip w (e4 i)]
  abel

/-! ## Basic Lorentz identities -/

lemma mdot_flip (u v : V 4) : mdot u v = mdot v u := by vring

lemma mdot_act_flip (m : LorAlg) (u v : V 4) :
    mdot (m.act u) v = -mdot (m.act v) u := by vring

lemma mdot_act_self (m : LorAlg) (u : V 4) :
    mdot (m.act u) u = 0 := by vring

lemma skew_act (u v w : V 4) :
    (skew u v).act w = mdot v w • u - mdot u w • v := by vring

lemma skew_flip (u v : V 4) :
    skew u v = -skew v u := by vring

lemma lbr_flip (m n : LorAlg) : m.br n = -n.br m := by vring

lemma lbr_skew (m : LorAlg) (u v : V 4) :
    m.br (skew u v) = skew (m.act u) v + skew u (m.act v) := by vring

lemma tbr_flip (a b : TAlg) : a.br b = -b.br a := by vring

lemma tbr_act (a b : TAlg) (I : Tcr) :
    (a.br b).act I = a.act (b.act I) - b.act (a.act I) := by vring

lemma tdot_act_self (a : TAlg) (I : Tcr) : (a.act I).dot I = 0 := by vring

lemma insertJ_act (I : Tcr) (m : LorAlg) : (insertJ I m).act I = 0 := by vring

/-! ## Algebraic Weyl curvature -/

namespace IsWeyl
variable {w w' : Two LorAlg}

lemma zero : IsWeyl 0 := (plin% (hWedge e4)).map_zero

lemma add (h : IsWeyl w) (h' : IsWeyl w') : IsWeyl (w + w') := by
  unfold IsWeyl
  rw [(plin% (hWedge e4)).map_add, h, h', add_zero]

lemma smul (h : IsWeyl w) (c : ℝ) : IsWeyl (c • w) := by
  unfold IsWeyl
  rw [(plin% (hWedge e4)).map_smul, h, smul_zero]

lemma sub (h : IsWeyl w) (h' : IsWeyl w') : IsWeyl (w - w') := by
  unfold IsWeyl
  rw [(plin% (hWedge e4)).map_sub, h, h', sub_zero]

lemma trace (h : IsWeyl w) (b d : V 4) :
    sum4 (fun i => ((on₂ w (e4 i) b).act d) i) = 0 := by
  vring_mod [h]

lemma hWedge_legs (h : IsWeyl w) (e : Frm (V 4)) :
    hWedge e (pull₂ (legsMat e) w) = 0 := by
  have hp : pull₁ (legsMat e) e4 = e := funext fun i => pull₁_e4 _ i
  have q := hWedge_pull (legsMat e) e4 w
  rw [hp, h, (plin% (pull₃ (E := HP) (legsMat e))).map_zero] at q
  exact q

private lemma cyc_zero {E : Type} [AddCommGroup E] {f : Fin 4 → Fin 4 → Fin 4 → E}
    (h : CEFE.cyc f = 0) : f 1 2 3 + f 2 3 1 + f 3 1 2 = 0 :=
  congrFun h 0

private lemma cyc_pair (h : IsWeyl w) (a b c : V 4) :
    (on₂ w a b).act c + (on₂ w b c).act a + (on₂ w c a).act b = 0 ∧
    (on₂ w a b).dual.act c + (on₂ w b c).dual.act a + (on₂ w c a).dual.act b = 0 := by
  let e := row4 0 a b c
  have eq (i j) : (pull₂ (legsMat e) w).get i j = on₂ w (e i) (e j) :=
    (on₂_col w (legsMat e) i j).symm
  have q := cyc_zero (h.hWedge_legs e)
  simp only [eq, show e 1 = a from rfl, show e 2 = b from rfl, show e 3 = c from rfl,
    Prod.mk_add_mk, Prod.mk_eq_zero] at q
  exact q

lemma cyc (h : IsWeyl w) (a b c : V 4) :
    (on₂ w a b).act c + (on₂ w b c).act a + (on₂ w c a).act b = 0 := by
  exact (h.cyc_pair a b c).1

lemma cyc_dual (h : IsWeyl w) (a b c : V 4) :
    (on₂ w a b).dual.act c + (on₂ w b c).dual.act a + (on₂ w c a).dual.act b = 0 := by
  exact (h.cyc_pair a b c).2

lemma pair (h : IsWeyl w) (a b c d : V 4) :
    mdot ((on₂ w a b).act c) d = mdot ((on₂ w c d).act a) b := by
  vring_mod [h]

lemma infrot (h : IsWeyl w) (m : LorAlg) : IsWeyl (infrot m w) := by
  unfold IsWeyl
  vring_mod [h]

lemma twist (h : IsWeyl w) (a : TAlg) : IsWeyl (twist a w) :=
  (h.infrot a.γ).sub (h.smul _)

end IsWeyl

/-! ## Stabilizer -/

lemma pproj_insertJ (I : Tcr) (m : LorAlg) :
    pproj I (insertJ I m) = (0, I.Ω • m) := by vring

lemma pproj_plift {I : Tcr} (h : I.Ω ≠ 0) (q : PA) :
    pproj I (plift I q) = q := by vring_mod [inv_mul_cancel₀ h]

lemma plift_act {I : Tcr} (h : I.Ω ≠ 0) (q : PA) :
    (plift I q).act I = 0 := by vring_mod [inv_mul_cancel₀ h]

lemma plift_pproj {I : Tcr} (h : I.Ω ≠ 0) {a : TAlg} (ha : a.act I = 0) :
    plift I (pproj I a) = a := by
  have hΩ : I.Ω⁻¹ * (a.act I).Ω = 0 := by rw [ha, Ω₁_zero, mul_zero]
  have hn : I.Ω⁻¹ • (a.act I).n = 0 := by rw [ha, n₁_zero, smul_zero]
  show plift I (pproj I a) = a
  vring_mod [inv_mul_cancel₀ h, hΩ, hn]

end -- public

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr
