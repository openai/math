module

public import OAI.NumberTheory.Langlands.BlochKato.Corner
public import OAI.NumberTheory.Langlands.BlochKato.Spectral
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.AxisAPI
import OAI.NumberTheory.Langlands.BlochKato.Patch
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Polar
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Stamp

/-!
# Scalar model

Sharp intercepts for negative compact relative twists; lower bound everywhere.
-/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.ScalarExact

open Analysis.Langlands

open Filter Topology Section Section.Fam Transverse

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [F.Sound] [AxisAPI]

private lemma line_limit (d : B.D) :
    Tendsto (fun t : ℝ =>
      vol ((fun _ => t) - B.D.deg d) - (F.ell (fun _ => t) (F.scalar d) ⊥).toReal)
      atTop (𝓝 (quad (B.D.deg d) - (F.line (-d)).chi.toReal)) := by
  refine ((stamp_all (F.ax.finiteChi_line (-d))).limit 0).const_sub _
    |>.congr' ?_
  filter_upwards [(path_atTop 0).eventually (eventually_ge_atTop (B.D.deg d))] with t ht
  rw [path_zero] at ht
  rw [F.ax.charges_line, path_zero, F.val_line, neg_neg,
    vol_eq_quad (sub_nonneg.mpr ht), quad_sub, polar_comm _ (B.D.deg d), map_neg, neg_polar]
  ring

variable (hx : ScalarExact B F.scalar F.ell)
include hx

lemma line_rel {f : Age G} (hf : 0 ≤ f) (hc : f.Compact) :
    (F.line (-B.rel f)).chi.toReal = B.form (B.rel f) := by
  have h := hx.sharp hf hc
  rw [← B.deg_rel f] at h
  rw [Surface.form_eq, Surface.cls_rel, ← Age.Score.Q,
    tendsto_nhds_unique h (line_limit _), sub_sub_cancel]

lemma line_rel_lower {f} (hf : 0 ≤ f) :
    (B.form (-B.rel f) : EReal) ≤ (F.line (-B.rel f)).chi := by
  rw [← EReal.coe_toReal (F.ax.chi_ne_top _) (F.ax.finiteChi_line _),
    EReal.coe_le_coe_iff, B.form_neg, Surface.form_eq, B.cls_rel, ← Age.Score.Q,
    sub_le_comm]
  refine le_of_tendsto' (line_limit _) (fun t => ?_)
  rw [B.deg_rel, sub_le_comm, ← ENNReal.ofReal_le_iff_le_toReal
    ((F.small_scalar _).finite _ _).ne]
  exact hx.lower _ hf

variable [BasicAPI]

lemma line_lower (d) : (B.form d : EReal) ≤ (F.line d).chi := by
  obtain ⟨f,hf,p,rfl⟩ := B.neg_rel_pr d
  rw [← F.basic.twist_line, F.ax.chi_twist_pr, F.ax.charges_line, B.form_add,
    Surface.cross_eq_polar, Surface.form_eq, B.cls_pr, inner_zero_left, sub_zero,
    norm_zero, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero,
    add_comm (quad _), add_assoc, EReal.coe_add]
  exact add_le_add (hx.line_rel_lower hf) le_rfl

lemma free : F.free.Admissible := by
  intro r
  refine ⟨0 - r^2/2, fun d hd hd' => ?_⟩
  rw [← F.line_zero, F.basic.twist_line, add_zero]
  refine le_trans ?_ (hx.line_lower d)
  rw [EReal.coe_le_coe_iff, Surface.form_eq, hd, quad_zero]
  exact sub_le_sub le_rfl (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) ((B.norm_cls_le d).trans hd') _) (by norm_num))

end OAI.NumberTheory.Langlands.BlochKato.ScalarExact
