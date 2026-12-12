module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Pure
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.JacobiWeights

/-!
# Three seats

With the geometry furnished by `Needs`, our three seats are:
* small pure: `S.pure`, adjoint of GSp
* big pure: `S.big.pure`, adjoint of larger GSp
* Jacobi: `S.jac`, reduced orbit seat for J

This file also names the maps `p` and `i` to the small and big pure groups.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)
open Tri

lemma jacH_real : S.jacH.Real := by
  intro s
  change S.J.gal cc (S.L (S.hG s)) = S.L _
  rw [← S.L.gal,S.hG_real]

lemma proj_jacH : S.jacH.map S.P = S.hG :=
  Hodge.ext (MonoidHom.ext fun _ => S.P_L _)

lemma seeds : Seeds S.jacH S.U S.P where
  conn := S.J_conn
  closedU := S.U_closed
  ratU := S.U_rat
  normalU := S.U_normal
  leU := S.U_le_W
  real := S.jacH_real
  types := S.types_jac
  quot := S.quotient
  diag_gal σ t := S.w_gal σ t
  center := by
    simp_rw [jacH_diag,P_w]
    exact Set.ext fun g => (S.center_iff g).symm
  nice := by rw [S.proj_jacH]; exact S.nice

variable [Needs]

lemma input : Orbit.Input S.jacH S.U := Needs.jac S.P S.seeds

/-- Jacobi seat. -/
abbrev jac : PointedDomain := S.input.seat

lemma jac_inj : Function.Injective S.jac.D.h := S.input.inj

lemma jac_base : S.jac.h S.jac.pt = S.jacH := rfl

/-- Projection onto the small adjoint. -/
def p : S.J.Hom S.pure.P := S.q.comp S.P

lemma p_eq (j) : S.p j = S.q (S.P j) := rfl

lemma p_surj : Function.Surjective S.p := S.adj.1.comp S.P_surj

lemma p_L (g) : S.p (S.L g) = S.q g := by rw [S.p_eq,S.P_L]

lemma p_w (t) : S.p (S.w t) = 1 := by rw [S.p_eq,S.P_w,S.q_scal S.adj]

lemma p_lev (j) : S.p (S.lev j) = S.p j := S.p_L _

/-- Inclusion into the big adjoint group. -/
def i : S.J.Hom S.big.pure.P := S.big.q.comp S.emb

lemma i_eq (j) : S.i j = S.big.q (S.emb j) := rfl

lemma q_one (g : S.G) : S.q g = 1 ↔ g ∈ range S.scal :=
  (S.adj.2 _).trans (S.center_iff _)

lemma q_eq {g g' : S.G} (h : S.q g = S.q g') : ∃ t, g = S.scal t * g' := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, S.q_one] at h
  obtain ⟨t,ht⟩ := h
  exact ⟨t,by rw [ht, inv_mul_cancel_right]⟩

lemma i_inj : Function.Injective S.i := by
  rw [injective_iff_map_eq_one]
  intro j hj
  obtain ⟨t,ht⟩ := (S.big.q_one _).mp hj
  have hz : t = 1 := by
    have e := S.top_run j (tri 1 0 0)
    rw [← S.emb_val, ← ht, S.big.run_scal, map_smul, top_tri, smul_eq_mul, mul_one] at e
    exact Units.ext e
  rw [hz, map_one] at ht
  exact Subtype.ext (congrArg (fun g : S.big.G => g.val) ht.symm)

/-- The image in big adjoint contains the normalizer of the line. It
already contains any element conjugating even a single nontrivial
element of the line back in. -/
lemma i_normalizer {b} {x y : ℂ} (hy : y ≠ 0)
    (h : b * S.i (S.u x) * b⁻¹ = S.i (S.u y)) : b ∈ range S.i := by
  obtain ⟨g,rfl⟩ := S.big.adj.1 b
  rw [mul_inv_eq_iff_eq_mul, S.i_eq, S.i_eq, ← map_mul, ← map_mul] at h
  obtain ⟨t,ht⟩ := S.big.q_eq h
  let f := topC.comp (run g.val)

  have hf (v z) : f (tri 0 v z) = 0 := by
    have hv := congrArg (fun a => run a.val (tri 0 v z)) ht
    simp only [Subgroup.coe_mul, S.emb_val, run_mul, S.big.run_scal, S.run_u,
      mul_zero,zero_add] at hv
    change topC (run g.val _) = 0
    generalize run g.val (tri 0 v z) = w at hv ⊢
    induction w using casesTri with | _ a d e =>
    rw [S.run_u, tri_smul, tri_eq] at hv
    rw [top_tri]
    by_contra ha
    have he : (t:ℂ) = 1 := mul_right_cancel₀ ha (hv.1.symm.trans (one_mul _).symm)
    exact mul_ne_zero hy ha (by simpa [he] using hv.2.2.symm)

  let c := f (tri 1 0 0)
  have scale (w) : f w = topC w * c := by
    induction w using casesTri with | _ a v z =>
    rw [top_tri, show tri a v z = a • tri 1 0 0 + tri 0 v z by simp,
      map_add, hf, add_zero, map_smul]
    rfl
  have hc : c ≠ 0 := by
    intro e
    obtain ⟨w,hw⟩ := (run_bij g.val).2 (tri 1 0 0)
    have : 1 = f w := congrArg topC hw.symm
    rw [scale,e,mul_zero] at this
    exact one_ne_zero this

  let s := Units.mk0 c⁻¹ (inv_ne_zero hc)
  have hj : (S.big.scal s * g).val ∈ S.J.sub := by
    refine ⟨(S.big.scal s * g).property, fun w => ?_⟩
    rw [Subgroup.coe_mul, run_mul, S.big.run_scal, map_smul]
    change c⁻¹ * f w = _
    rw [scale,mul_comm _ c,inv_mul_cancel_left₀ hc]
  refine ⟨⟨_,hj⟩, ?_⟩
  change S.big.q (S.big.scal s * g) = _
  rw [map_mul,S.big.q_scal S.big.adj,one_mul]

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
