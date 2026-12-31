module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Band
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Generic

/-!
# Generic normalization and properties
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open Filter Topology
open scoped ENNReal
open ENNReal (ofReal)

theorem width_atTop (i : Bool) : Tendsto (fun w : Width => w i) atTop atTop :=
  tendsto_atTop.2 fun b => (eventually_ge_atTop (fun _ => b)).mono fun _ h => h i

namespace Fam

variable {D : DivSys} (F : Fam D)

theorem rawGen_mean (i) : F.rawGen i = mean (F.band i) := by rw [rawGen_def]; rfl

theorem width_rank_limit (i : Bool) {p : D.pr} {x} (hx : x ≤ F.scalar p) :
    Gap.HasLimit atTop (fun w => ofReal (1 / vol w) • F.ell w) (mean (F.band i)) x ⊥ := by
  let s := D.deg p i
  let t := D.deg p (!i)
  let u (w : Width) a := ofReal (1 / w (!i)) * F.ell (wp i a (w (!i))) x ⊥
  have pack (w) : Packs s (u w) := by
    apply Packs.mul
    simpa only [wp_flip, Bool.not_not] using (F.unary_ell (!i) (w (!i))).packs hx
  let r := mean (F.band i) x ⊥
  let v (w : Width) := ofReal (1 / w (!i)) * (ofReal (w (!i) - t) * r)
  have up (w : Width) : u w (w i) ≤ ofReal (w i - s) * v w := by
    unfold u v
    rw [wp_eta, mul_left_comm (ofReal (_ - s)), mul_left_comm (ofReal (_ - s))]
    apply mul_le_mul_right
    exact (F.ell_upper i w hx).trans (mul_le_mul_right ((F.unary_band i).upper hx _) _)
  refine ⟨((F.unary_band i).rank_limit hx).fin, ?_⟩
  suffices h : Tendsto (fun w : Width => ofReal (1 / w i) * u w (w i)) atTop (𝓝 r) by
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : Width)] with w hw
    unfold u
    change ∀ j, 0 ≤ w j at hw
    rw [Gap.smul_apply, vol_eq i, max_eq_left (hw i), max_eq_left (hw (!i)),
      wp_eta, ← mul_assoc, ← ENNReal.ofReal_mul (one_div_nonneg.mpr (hw i))]
    simp [mul_comm]
  rw [show r = _ from (F.unary_band i).mean_eq hx]
  refine Packs.diagonal (width_atTop i) pack (fun a => ?_) ?_ up
  · exact (F.band_limit i a ⟨p,hx⟩ _).lim.comp (width_atTop (!i))
  · rw [← (F.unary_band i).mean_eq hx]
    exact Packs.ratio_mul (width_atTop (!i)) t tendsto_const_nhds

theorem width_limit (i) {x} (hx : F.Small x) (y) :
    Gap.HasLimit atTop (fun w => ofReal (1 / vol w) • F.ell w) (mean (F.band i)) x y := by
  obtain ⟨p,hp⟩ := hx
  exact .gap bot_le (F.width_rank_limit i hp) (F.width_rank_limit i (inf_le_left.trans hp))

theorem mean_band_scalar (i d) : mean (F.band i) (F.scalar d) ⊥ = 1 := by
  refine tendsto_nhds_unique ((F.unary_band i).limit (F.small_scalar d) ⊥).lim ?_
  simp only [scaled, Gap.smul_apply, band_scalar]
  exact Packs.ratio tendsto_id _

theorem mean_band_top (i) : mean (F.band i) ⊤ ⊥ = 1 := by
  rw [← F.exhaust, lower_mean _ F.pr_dir]
  simp_rw [mean_band_scalar, iSup_const]

theorem genGap_eq (i : Bool) : F.genGap = mean (F.band i) := by
  rw [F.genGap_of (by rw [rawGen_mean, mean_band_top]), rawGen_mean]
  ext x y
  rw [← F.exhaust_inf x, lower_mean _ (F.inf_pr_dir x), lower_mean _ (F.inf_pr_dir x)]
  refine iSup_congr fun p => ?_
  have sm : F.Small (x ⊓ F.scalar p) := ⟨p,inf_le_right⟩
  exact tendsto_nhds_unique (F.width_limit _ sm y).lim (F.width_limit i sm y).lim

theorem rk_top : rk (⊤ : F.Generic) = 1 := by
  rw [← gen_top, rk_gen, F.genGap_eq false, mean_band_top, ENNReal.toReal_one]

theorem gen_scalar (d) : F.gen (F.scalar d) = ⊤ := by
  refine eq_of_le_of_rk_ge le_top ?_
  rw [rk_top, rk_gen, F.genGap_eq false, mean_band_scalar, ENNReal.toReal_one]

theorem gen_large {x} (hx : F.Large x) : F.gen x = ⊤ := by
  obtain ⟨p,hp⟩ := hx
  exact top_unique ((F.gen_scalar p).symm.trans_le (F.gen_mono hp))

theorem genGap_cut (p x y) : F.genGap (F.cut p x) (F.cut p y) = F.genGap x y := by
  rw [F.genGap_eq false]
  exact (F.unary_band _).mean_cut (F.unary_band _) p (D.deg p false)
    (fun _ _ _ => F.band_cut ..) x y

theorem rk_cut (p x) : rk (F.gen (F.cut p x)) = rk (F.gen x) := by
  rw [rk_gen, rk_gen, ← genGap_cut F p x, OrderIso.map_bot]

theorem gen_cut (p x) : F.gen (F.cut p x) = F.gen x := by
  obtain ⟨q,a,b⟩ := exists_ge_ge p 0
  have e : F.gen (F.cut q x) = F.gen (F.cut p x) :=
    eq_of_le_of_rk_ge (F.gen_mono (F.cut_anti a x)) (by rw [rk_cut, rk_cut])
  rw [← e]
  exact eq_of_le_of_rk_ge (F.gen_mono (F.cut_le b x)) (by rw [rk_cut])

theorem cut_rep (p x) : F.cut p (F.rep x) = F.rep x := by
  apply eq_of_forall_le_iff
  intro y
  rw [le_cut_iff, ← F.gen_gc, ← F.gen_gc, gen_cut]

theorem tendsto_gen (i) {x} (hx : F.Small x) (y) :
    Tendsto (fun a => (F.band i a x y).toReal / a)
      atTop (𝓝 (gap (F.gen x) (F.gen y))) := by
  rw [gap_gen, F.genGap_eq i]
  have h := (F.unary_band i).limit hx y
  exact tendsto_real_scaled (eventually_ge_atTop 0) h.fin h.lim

theorem tendsto_gen_width {x} (hx : F.Small x) (y) :
    Tendsto (fun w => (F.ell w x y).toReal / vol w)
      atTop (𝓝 (gap (F.gen x) (F.gen y))) := by
  rw [gap_gen, F.genGap_eq false]
  have h := F.width_limit false hx y
  exact tendsto_real_scaled (Eventually.of_forall vol_nonneg) h.fin h.lim

theorem band_upper (i a) {x} {p : D.pr} (hx : x ≤ F.scalar p) :
    F.band i a x ⊥ ≤ ofReal (a - D.deg p i) * F.genGap x ⊥ := by
  rw [F.genGap_eq i]
  exact (F.unary_band i).upper hx a

theorem band_le_rk (i a) {x} (hx : x ≤ F.scalar 0) :
    (F.band i a x ⊥).toReal ≤ max a 0 * rk (F.gen x) := by
  rw [← ENNReal.toReal_ofReal', rk_gen, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (F.genGap_finite ..).ne) ?_
  simpa using F.band_upper i a (p := 0) hx

theorem ell_le_rk (w) {x} (hx : x ≤ F.scalar 0) :
    (F.ell w x ⊥).toReal ≤ vol w * rk (F.gen x) := by
  rw [vol_eq false, mul_comm (max (w false) _), mul_assoc]
  exact (F.ell_le_band false w hx).trans (mul_le_mul_of_nonneg_left
    (F.band_le_rk false _ hx) (le_max_right ..))

theorem gen_bot_iff {x} : F.gen x = ⊥ ↔ x = ⊥ := by
  refine ⟨fun h => ?_, by rintro rfl; exact F.gen_bot⟩
  rw [← F.exhaust_inf x]
  refine bot_unique (iSup_le fun p => F.reflect fun w => ?_)
  have e : F.genGap (x ⊓ F.scalar p) ⊥ = 0 := F.gen_le_gen.mp (by rw [gen_inf,h]; simp)
  refine nonpos_iff_eq_zero.mp ((F.ell_upper false w inf_le_right).trans ?_)
  refine (mul_le_mul_right (F.band_upper false _ inf_le_right) _).trans ?_
  rw [e, mul_zero, mul_zero]

theorem rep_bot : F.rep ⊥ = ⊥ := F.gen_bot_iff.mp F.actual_bot

end Fam

end OAI.NumberTheory.Langlands.BlochKato.Section
