module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.FourierJacobi.Coefficients

/-!
# Fourier-Jacobi coefficients: automorphy and homogeneity
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Table
open OAI.NumberTheory.Transcendence Analytic Groups
open Jacobi Pink PurePeriod AG
open Set Filter _root_.Topology Matrix
open scoped Matrix.Norms.Operator Plot PointedDomain

variable {s : System} {J S B : PointedDomain} {KJ : J.Level} {KS : S.Level} {KB : B.Level}
  (c : Table s J S B KJ KS KB)

variable [DomainLaws] [PureDomainLaws] [QForm (B.Base s KB)] (F : Forms c.venue)

omit [DomainLaws] [PureDomainLaws] [QForm (B.Base s KB)] in
lemma n_conj (z) (g) :
    (c.n (c.m g * z))⁻¹ * g = g * (c.n z)⁻¹ := by
  rw [← c.grp.conj_n]
  group

lemma ball_gamma (i) {g} (hg : g ∈ J.Gamma KJ) (x) :
    ∀ᶠ q in 𝓝[≠] 0,
      c.ball F i (J.act g x) q = c.A F g *ᵥ c.ball F i x q := by
  rw [← map_high,eventually_map]
  filter_upwards [c.tube_high x] with z h
  obtain ⟨ht,he⟩ := c.arc_gamma hg h
  rw [c.ball_e F i ht,c.ball_e F i h,loose,loose,he,c.form_act F i hg,
    mulVec_mulVec,mulVec_mulVec,← map_mul,← map_mul,← c.n_conj,
    c.level.m_eq hg, Units.val_one,one_mul]

lemma ball_n (i) (u) {x z} (h : (x,z+u) ∈ c.tube) :
    c.ball F i (J.act (c.n u) x) (e z) =
      c.A F (c.n u) *ᵥ c.ball F i x (e (z+u)) := by
  obtain ⟨ht,he⟩ := c.dom.shift u h
  rw [c.ball_e F i ht,c.ball_e F i h,loose,loose,he,mulVec_mulVec,← map_mul,
    c.grp.n_add,_root_.mul_inv_rev,mul_inv_cancel_left]

lemma C_gamma (i n) {g} (hg : g ∈ J.Gamma KJ) (x) :
    c.C F i n (J.act g x) = c.A F g *ᵥ c.C F i n x := by
  obtain ⟨v,b⟩ := c.exists_basisVec F x
  rw [b.C_eq,mulVec_smul]
  apply c.C_read F i n _ (c.solo_an ..)
  filter_upwards [c.ball_gamma F i hg x,b.ball_eq i] with z a b
  rw [a,b,mulVec_smul]

lemma C_n (i n x u) :
    c.C F i n (J.act (c.n u) x) = e u ^ n • (c.A F (c.n u) *ᵥ c.C F i n x) := by
  obtain ⟨v,b⟩ := c.exists_basisVec F x
  let f (q : ℂ) := e u * q
  have a : AnalyticAt ℂ f 0 := analyticAt_const.mul analyticAt_id
  rw [b.C_eq,mulVec_smul,smul_smul,c.C_read F i n _ (v:=c.A F (c.n u) *ᵥ v)
    ((c.solo_an F x v i).comp_of_eq a (mul_zero _)) ?_,
    taylorSeries_comp_zero (c.solo_an ..) a (mul_zero _),
    ← PowerSeries.coeff_rescale,PowerSeries.rescale_eq_subst]
  · unfold f
    rw [taylorSeries_fun_mul analyticAt_const (show AnalyticAt ℂ (fun z : ℂ => z) 0 from analyticAt_id)]
    simp [PowerSeries.smul_eq_C_mul]
  · rw [← map_high,eventually_map]
    filter_upwards [(high_add u).eventually (c.tube_high x),
      (high_e.comp (high_add u)).eventually (b.ball_eq i)] with z h b
    simp only [Function.comp_apply] at b
    rw [c.ball_n F i u h,b,mulVec_smul,e_add,mul_comm]
    rfl

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Table
