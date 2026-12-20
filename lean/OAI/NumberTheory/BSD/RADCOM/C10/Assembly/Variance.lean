module
public import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Mixture
public import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Moment2
import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Stamp
import OAI.NumberTheory.BSD.RADCOM.C10.Assembly.Profile
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.GoodSplit
import OAI.NumberTheory.BSD.RADCOM.HMat.Basic

/-!
# Means and variances

A joint interval is a tile of the pair intervals, so its slope law
is a convolution. This reduces all mean and error calculations to
the single pair. In particular we identify the blend driver at zero.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Gallery
open Sheet OAI.NumberTheory.HeckeWeil.AR
attribute [local instance_reducible] Scale.raw

variable {s : Kit} {G : Sheet} {Φ : s.N.Map G}
  [G.Tensor] [G.Rectangle] [G.Length] [Φ.Sym] [Φ.PP]
variable (g : Gallery Φ)

open Ends C11.Word

variable [s.Law] [s.CostLimit]

theorem varGood_pair (x : QCol Bool) :
    (g.pairSlope x).VarGood (g.d.P.err * ‖x‖ ^ 4) (g.d.P.q.quad x) := by
  refine SLaw.varGood_of_call (g.pairSlope_lower x) (g.pairSlope_upper x)
    (by rw [g.pairSlope_moment, g.pairSlope_mass]) ?_
  rw [sub_zero, g.pairSlope_mass]
  refine (mul_le_mul_of_nonneg_left (g.pairSlope_call x) (by positivity)).trans ?_
  have ha : (0 : ℝ) < s.a := by exact_mod_cast s.pos
  have hm := g.laws.m_pos
  have he := g.laws.laws.err_nonneg
  apply le_trans (b := g.d.m * (g.d.P.err * ‖x‖ ^ 4) / 2)
  · apply le_of_eq
    rw [Site.slack]
    field_simp
    ring
  · exact half_le_self (by positivity)

omit [s.Law] [s.CostLimit] in
private theorem refl {C : Type} [Fintype C] (x : QCol C) (y : Φ.Link) :
    (g.S.read (.refl C) y).h x = g.S.h C y x := by
  change g.S.h C y ((1 : QMat C C).adj * x) = _
  simp

variable [G.Ranked]

private theorem slope_unique {I : Type} [Fintype I] [Unique I] (x : QCol (I × Bool)) :
    g.jointSlope x = g.pairSlope (QMat.slot Bool (default : I) * x) := by
  classical
  let p : Bool ≃ I × Bool := (Equiv.uniqueProd Bool I).symm
  have eq : g.joint I = g.pair.rename g.S.M p 1 := by
    rw [g.joint_eq_tile, tile, Bag.center, Finset.univ_unique, Finset.image_singleton,
      fold_singleton (g.valid_token _)]
    change (g.step 1).map (g.S.M.bloat p.toEmbedding 1) = _
    rw [step, layer_one]
    exact Ends.ext (Sheet.Ob.bloat_equiv ..) (Sheet.Ob.bloat_equiv ..)
  rw [jointSlope, slope, eq, pairSlope, slope, g.refl, g.refl]
  have reg : g.pair.Regular (g.S.h Bool 1 (QMat.select p * x)) := by
    rw [← g.refl]; exact g.regular_ends _ _ g.hinge_pair.le _
  exact g.split.rename p x reg

variable [G.PureRects]

private theorem slope_split {I J K : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [Fintype K] [Nonempty K] (q : J ⊕ K ≃ I) (x : QCol (I × Bool)) :
    g.jointSlope x =
      g.jointSlope (QMat.select (fun i => splitCoord q Bool (.inl i)) * x) *
      g.jointSlope (QMat.select (fun i => splitCoord q Bool (.inr i)) * x) := by
  let e := splitCoord q Bool
  have eq : g.joint I = (g.joint J).peel (g.joint K) g.S.M e 1 1 := by
    rw [g.joint_eq_tile, Bag.center_join q e (fun _ _ => rfl) (fun _ _ => rfl),
      g.tile_join, g.joint_eq_tile, g.joint_eq_tile]
  simp only [jointSlope, slope, eq, g.refl]
  have reg (L : Type) [Fintype L] [Nonempty L] (x) :
      (g.joint L).Regular (g.S.h (L × Bool) 1 x) := by
    rw [← g.refl]
    exact g.regular_ends _ _ (g.hinge_joint L).le _
  simpa only [one_mul] using! g.split.peel e x (reg J _) (reg K _)

theorem jointSlope_prod (R : Type) [Fintype R] [Nonempty R] (x : QCol (R × Bool)) :
    g.jointSlope x = ∏ i : R, g.pairSlope (QMat.slot Bool i * x) := by
  revert x
  refine GoodSplit.induction (fun I => ∀ x : QCol (I × Bool),
    g.jointSlope x = ∏ i : I, g.pairSlope (QMat.slot Bool i * x)) ?_ ?_ R
  · intro I _ _ x; rw [Fintype.prod_unique, g.slope_unique]
  · intro I J K _ _ _ _ _ _ hj hk q _ x
    rw [g.slope_split q x, hj, hk, ← q.prod_comp, Fintype.prod_sum_type]
    congr 1 <;> refine Finset.prod_congr rfl fun i _ => ?_
    all_goals congr 1; ext1 j k; simp [QMat.slot]; rfl

variable {R : Type} [Fintype R] [Nonempty R]

theorem varGood_joint (x : QCol (R × Bool)) :
    (g.jointSlope x).VarGood (∑ i : R, g.d.P.err * ‖QMat.slot Bool i * x‖ ^ 4)
      ((g.d.P.diag R).quad x) := by
  rw [g.jointSlope_prod, Variation.PairData.diag, HMat.quad_blockDiag]
  exact SLaw.VarGood.prod fun _ _ => g.varGood_pair _

theorem joint_zero : (g.d.joint R).M 0 = ((g.d.joint R).mass 0) • g.d.P.diag R :=
  HMat.eq_of_quad fun x => by
    rw [← g.jointSlope_moment, (g.varGood_joint x).mean, g.jointSlope_mass, HMat.smul_quad]

variable {C D Λ : Type} [Fintype C] [Fintype D] [Fintype Λ]

omit [Fintype D] in
theorem driver_zero (p : Λ → R × Bool ≃ D) (w : Λ → ℝ) :
    g.d.driver p w 0 = g.d.mac p w := by
  refine HMat.eq_of_quad fun x => ?_
  rw [g.quad_driver_zero, Site.mac, Assembly.sum_quad]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(g.varGood_joint _).mean, g.jointSlope_mass, ← mul_assoc, g.laws.ratio_mul,
    HMat.smul_quad, Site.shade, HMat.pull_quad]

variable [Nonempty C] [Nonempty D]
  {a : D ↪ C} {y : Φ.Link} {p : Λ → R × Bool ≃ D} {w : Λ → ℝ}

/-- Vertical degree contribution of one lane. -/
theorem tag {v : Λ → Ends (g.Tpl C y)}
    (hv : g.d.Blend a p w v) (i) :
    let A := (g.ends y (mix v)).lo
    (g.S.read a y).q (A ⊔ (g.ends y (v i)).hi) - (g.S.read a y).q A =
      w i • g.d.shade (p i) := by
  dsimp only
  refine HMat.eq_of_quad fun x => ?_
  rw [ends_lo, ends_hi, ← g.eval_sup, HMat.sub_quad, g.q_eval, g.q_eval,
    hv.h_tag g.laws (Site.Blend.contact_zero g.laws a p),
    HMat.zero_select, g.joint_zero, HMat.smul_quad, ← mul_assoc, g.laws.ratio_mul,
    HMat.smul_quad, Site.shade, HMat.pull_quad]

namespace Paint
variable [s.EndpointLaw]
variable {g} {e} (h : g.Paint a y p w e)
include h

theorem q_lo :
    (g.S.read a y).q e.lo = -g.d.mac p w := by
  rw [h.q_lo_eq, g.driver_zero]

theorem moment (x) : (g.slope a y e x).moment = (g.d.mac p w).quad x := by
  rw [h.moment_eq, g.driver_zero]

/-- Letter width and variance in a probe where all lane means coincide. -/
theorem varGood (x) {δ m}
    (hm : ∀ i, (g.d.shade (p i)).quad x = m)
    (hv : ∀ i, (∑ r : R, g.d.P.err * ‖QMat.slot Bool r * (QMat.select (p i) * x)‖ ^ 4) ≤ δ) :
    (g.slope a y e x).VarGood δ m := by
  rw [h.slope_eq]
  refine SLaw.VarGood.sum fun i _ => SLaw.VarGood.scale ?_ _
  rw [← hm i, Site.shade, HMat.pull_quad]
  exact (g.varGood_joint _).mono (hv i)

end Paint

end OAI.NumberTheory.BSD.RADCOM.C10.Gallery
