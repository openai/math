module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Coinvariant.Coinvariants
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Dyadic.Cocharacters

/-!
# Test vectors

An element conjugating the central stream to its double supplies
a trace test on the coinvariant. This gives faithfulness and (with a
positive-spectrum such element) survival of the unit.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Groups Matrix Set Filter _root_.Topology
open scoped Matrix.Norms.Operator

open Pink

variable {J S B : PointedDomain} (d : Score J S B)
namespace Score

def doubles (a : J.P) : Prop := a * d.n 1 * a⁻¹ = d.n 2

lemma doubles_N {a} (h : d.doubles a) :
    (d.I.rep a).val * d.E.N = (2:ℂ) • d.E.N * (d.I.rep a).val := by
  have g := congrArg d.I.rep h
  rw [map_mul,map_mul,map_inv] at g
  rw [← d.E.conj g,mul_assoc,Units.inv_mul,mul_one]

lemma doubles_easy (h : d.n = 1) (a) : d.doubles a := by
  simp [doubles,h]

def root : ℂˣ := Units.mk0 (Real.sqrt 2 : ℝ) (by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0:ℝ)<2))

lemma doubles_w : d.doubles (d.w root) := by
  by_cases h : d.n = 1
  · exact d.doubles_easy h _
  obtain ⟨x,hx⟩ := d.realize
  rw [doubles,d.conj_n,mul_one,hx,d.m_h h,Units.val_mul]
  congr 1
  change (Real.sqrt 2 : ℝ) * (Real.sqrt 2 : ℂ) = (2:ℂ)
  exact_mod_cast Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)

lemma diagonalize_w {G : QGrp} (r : J.P.Hom G) :
    ∃ μ : OAI.NumberTheory.Transcendence.MumfordTate.J.Cochar G.n ℚ, ∀ t, r.rep (d.w t) = (μ.base ℂ).hom t :=
  diagonalize ℚ (r.rep.comp d.w) (r.regular_rep.comp d.w_reg) (by
    intro σ _ t
    change twist σ (r.rep (d.w t)) = r.rep (d.w (twist σ t))
    rw [d.w_gal,twisted])

lemma trace_ne [Nonempty B.P.n] : (d.I.rep (d.w root)).val.trace ≠ 0 := by
  obtain ⟨μ,h⟩ := d.diagonalize_w d.I
  rw [h,OAI.NumberTheory.Transcendence.MumfordTate.J.Cochar.hom,weightedBasisHom_apply,Units.val_mul,Units.val_mul,
    trace_units_conj,weightDiag_val,trace_diagonal]
  simp_rw [Units.val_zpow_eq_zpow_val,root,Units.val_mk0,← Complex.ofReal_zpow,
    ← Complex.ofReal_sum, Ne, Complex.ofReal_eq_zero]
  exact ne_of_gt (Finset.sum_pos (fun _ _ => zpow_pos (by positivity) _) Finset.univ_nonempty)

end Score

namespace RateQuotient

variable {d} (c : RateQuotient d)

lemma test {a} (ha : d.doubles a) {x} (hx : c.β *ᵥ x.vec = 0) :
    ((d.I.rep a).val * x).trace = 0 := by
  obtain ⟨y,hy⟩ := c.ker.le hx
  obtain ⟨y,rfl⟩ := vec_bijective.2 y
  rw [d.U_N,mulVecLin_apply,paddle_vec,vec_inj] at hy
  rw [← hy,mul_sub,trace_sub,← mul_assoc,← mul_assoc,d.doubles_N ha]
  rw [trace_mul_cycle (d.I.rep a).val,sub_self]

lemma unit_ne [Nonempty B.P.n] : c.unit ≠ 0 := by
  intro h
  exact d.trace_ne (by simpa only [mul_one] using c.test d.doubles_w h)

lemma central {g} (h : c.T.rep g = 1) {a} (ha : d.doubles a) : a*g = g*a := by
  apply d.inj
  apply Subtype.ext
  change d.I.rep _ = d.I.rep _
  rw [map_mul,map_mul]
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,ext_iff_trace_mul_right]
  intro y
  let p := y * (d.I.rep g).val
  have e := c.test ha (x:=(d.I.rep g).val * y - p) (by
    rw [vec_sub,mulVec_sub]
    have q : (d.diag.rep g).val *ᵥ p.vec = ((d.I.rep g).val * y).vec := by
      rw [d.diag_eq,boat_vec]
      unfold p
      rw [mul_assoc,mul_assoc,Units.mul_inv,mul_one]
    rw [← q,mulVec_mulVec,c.act,h,Units.val_one,Matrix.one_mul,sub_self])
  rw [mul_sub,trace_sub,← mul_assoc] at e
  unfold p at e
  rwa [← mul_assoc (d.I.rep a).val y,trace_mul_cycle (d.I.rep a).val y,sub_eq_zero] at e

lemma faithful : Function.Injective c.T.rep := by
  rw [← MonoidHom.ker_eq_bot_iff]
  by_cases e : d.n = 1
  · refine le_bot_iff.mp (fun g h => ?_)
    rw [← d.centerless]
    exact Subgroup.mem_center_iff.mpr (fun a => c.central h (d.doubles_easy e a))
  by_contra ne
  have ker := d.normal _ (by infer_instance) ne 1
  have dbl := d.doubles_w
  rw [Score.doubles,c.central ker dbl,mul_assoc,mul_inv_cancel,mul_one] at dbl
  exact (by norm_num : (1:ℂ) ≠ 2) (d.n_inj e dbl)

lemma N_ne (e : d.n ≠ 1) : c.N ≠ 0 := by
  intro h
  apply e
  funext z
  apply c.faithful
  rw [Pi.one_apply,map_one]
  change (d.flow c.T).f z = 1
  unfold N at h
  rw [← Stream.nil_exp,h,smul_zero,nilExp_zero]

end RateQuotient
end OAI.AlgebraicGeometry.ZilberPink.Jacobi
