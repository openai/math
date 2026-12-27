module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.QuasiCat
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolScalar
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.Space.RankLattice
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ClosedImage


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]


namespace Ban

open Real

variable [P.Saturated]
variable {X Y : Ban 𝕜 P}

/-- The induced map from the quotient by the kernel to the closure of
the image. -/
def comparison (f : X ⟶ Y) : (ker f).quot ⟶ (range f).obj :=
  (ker f).desc (factorRange f) (by
    rw [← cancel_mono (range f).ι, Category.assoc, factorRange_ι, ker_ι_comp, zero_comp])

@[reassoc]
theorem π_comparison (f : X ⟶ Y) :
    (ker f).π ≫ comparison f = factorRange f := Space.π_desc ..

instance (f : X ⟶ Y) : Mono (comparison f) := by
  have : comparison f ≫ (range f).ι = coimageArrow f := by
    rw [← cancel_epi (ker f).π, π_comparison_assoc, factorRange_ι, π_coimageArrow]
  exact mono_of_mono_fac this

instance (f : X ⟶ Y) : Epi (comparison f) :=
  have := range_eq_top_iff.mp (range_factorRange f)
  epi_of_epi_fac (π_comparison f)


theorem strict_comparison (f : X ⟶ Y) : Strict (comparison f) ↔ Strict f := by
  rw [strict_iff,strict_iff,Balls.IsClosed,Balls.IsClosed,
    Subobject.part_image,Subobject.part_image]
  have hi : Y.gauge.IsClosed (Subobject.mk (range f).ι.hom) := by
    show Y.gauge.IsClosed (Subobject.mk (range f).sub.arrow)
    simpa using (range f).closed
  refine (Balls.closed_induced_iff hi _).trans ?_
  conv_lhs => rw [← Part.image_top (ker f).π.hom]
  rw [← Part.image_comp, ← Part.image_comp, ← comp_hom, ← comp_hom,
    π_comparison_assoc,factorRange_ι]

theorem strict_iff_isIso_comparison (f : X ⟶ Y) : Strict f ↔ IsIso (comparison f) := by
  rw [← strict_comparison,← isIso_hom_iff]
  constructor
  · intro h
    have := (strictEpi_iff _).mp ⟨inferInstance,h⟩
    exact isIso_of_mono_of_epi _
  · intro h
    exact ((strictEpi_iff _).mpr inferInstance).2

theorem rank_ker_quot (hX : X.Finite) (f : X ⟶ Y) : (ker f).quot.rank = rk f := by
  rw [← rk_mono ((ker f).finite_quot hX) (comparison f), rk,
    range_eq_top_of_epi (comparison f), Space.rank_top]
  rfl

private theorem upper (hX : X.Finite) (t : ℝ) {S : X.obj.Part}
    (hs : S ≤ X.ball (exp t)) (V : X.obj.Part)
    (R : ℝ) (hr : 0 < R) :
    (h S V : EReal) - ↑(X.dim*t) ≤
      ↑(X.dim * log (1+R/exp t)) - volAt X.ballOrigin (V ⊓ X.ball R) := by
  rw [EReal.le_sub_iff_add_le (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _)),
    sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg,
    EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    ← EReal.coe_add]
  have e : exp t + R = (1+R/exp t)*exp t := by field_simp
  apply le_trans _ (show volAt X.ballOrigin (X.ball (exp t + R)) ≤ _ from ?_)
  · rw [volAt,← add_assoc]
    exact add_le_add ((add_le_add
      (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (h_mono_left hs V)) le_rfl).trans
      (hX.isLC.pad_ball V (exp_pos t).le hr.le)) le_rfl
  · rw [hX.volAt_ball (by positivity), e, log_mul (by positivity) (by positivity),
      log_exp,mul_add]

private theorem lower (hX : X.Finite) (t : ℝ) {S V : X.obj.Part}
    (hs : vol S = vol (X.ball (exp t))) (hv : vol V ≠ ⊥) :
    -volAt X.ballOrigin V ≤ (h S V : EReal) - ↑(X.dim*t) := by
  rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    add_comm, ← sub_eq_add_neg,
    EReal.sub_le_iff_le_add (.inl (by simp [volAt,hv])) (.inr (by simp))]
  convert volAt_le X.ballOrigin (.inl hv) using 1
  rw [volAt,hs,← volAt, hX.volAt_ball (exp_pos t),log_exp]

private theorem asymptotic (hX : X.Finite) {S : ℝ → X.obj.Part} {V : X.obj.Part}
    (hs : ∀ t, S t ≤ X.ball (exp t))
    (he : ∀ t, vol (S t) = vol (X.ball (exp t))) (hv : vol V ≠ ⊥) :
    Tendsto (fun t : ℝ => (h (S t) V : EReal) - ↑(X.dim*t))
      atTop (𝓝 (-volAt X.ballOrigin V)) := by
  refine tendsto_order.2 ⟨fun _ h => .of_forall fun t => h.trans_le (lower hX t (he t) hv), ?_⟩
  intro b hb
  have h : Tendsto (fun R => -volAt X.ballOrigin (V ⊓ X.ball R))
      atTop (𝓝 (-volAt X.ballOrigin V)) := by
    simp only [volAt,add_comm _ (X.ballOrigin : EReal)]
    exact ((EFin.coe _).tendsto_add tendsto_const_nhds (X.gauge.tendsto_vol_inf_ball V)).neg
  obtain ⟨R,hr,hR⟩ := ((eventually_gt_atTop 0).and (h.eventually (gt_mem_nhds hb))).exists
  have hi : Tendsto (fun t => ((X.dim * log (1+R/exp t) : ℝ) : EReal)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t => 1+R/exp t) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.div_atTop (a := R) tendsto_exp_atTop).const_add 1
    simpa only [log_one,mul_zero,EReal.coe_zero] using! (continuous_coe_real_ereal.tendsto _).comp
      ((h0.log one_ne_zero).const_mul X.dim)
  have hh := EFin.zero.tendsto_add hi (tendsto_const_nhds (x := -volAt X.ballOrigin (V ⊓ X.ball R)))
  rw [zero_add] at hh
  filter_upwards [hh.eventually (gt_mem_nhds hR)] with t ht
  exact (upper hX t (hs t) V R hr).trans_lt ht

private def V (g : X ⟶ Y) : X.obj.Part := (Y.ball 1).preimage g.hom

private theorem strict_of_v (hX : X.Finite) (hY : Y.Finite)
    (g : X ⟶ Y) (hv : vol (V g) ≠ ⊤) : Strict g := by
  -- Apply padding to two sets mapping to the half-ball; their
  -- difference is contained in V.
  rw [strict_iff,hY.isLC.isClosed_iff]
  have hp : (0:ℝ) < 1/2 := by norm_num
  apply hX.isLC.closed_image_of_h (s := 1) hY.isLC hp
  let U := (Y.ball (1/2)).preimage g.hom
  have hu : vol U ≠ ⊥ := hY.lc.vol_preimage_ne_bot _ (hY.finiteVol hp).ne_bot
  refine ne_top_of_le_ne_top ?_
    (h_anti_right U (inf_le_left (a := X.ball 1) (b := U)))
  apply hX.lc.h_ne_top ((hX.finiteVol zero_lt_one).inf_of_pos hu).ne_bot
  refine vol_ne_top_mono ?_ hv
  apply Part.image_le_iff_le_preimage.mp
  rw [Part.image_sub]
  have h : Y.ball (1/2) - Y.ball (1/2) ≤ Y.ball 1 := by
    simpa only [sub_eq_add_neg,ball,Balls.neg_ball,add_halves] using Y.gauge.add_ball hp.le hp.le
  exact (Part.sub_mono (Part.image_le_iff_le_preimage.mpr le_rfl)
    (Part.image_le_iff_le_preimage.mpr inf_le_right)).trans h

private theorem v_iso (hX : X.Finite) (hY : Y.Finite) (g : X ⟶ Y) [IsIso g] :
    -volAt X.ballOrigin (V g) = ↑(logDet g.hom + Y.ballOrigin - X.ballOrigin) := by
  have h := hX.lc.volAt_image g.hom X.ballOrigin Y.ballOrigin (V g)
  rw [V,Part.image_preimage_of_epi,hY.ball_norm] at h
  have e : volAt X.ballOrigin (V g) = -((logDet g.hom + Y.ballOrigin - X.ballOrigin : ℝ) : EReal) := by
    apply (EFin.coe (logDet g.hom + Y.ballOrigin - X.ballOrigin)).add_eq.mp
    rw [add_comm,V,← h,← EReal.coe_neg,← EReal.coe_add,add_neg_cancel,EReal.coe_zero]
  rw [e,neg_neg]

private theorem limit (hX : X.Finite) (f : X ⟶ Y) :
    Tendsto (fun t => (ocost f (-t) : EReal) - ↑((rk f).toReal * t))
      atTop (𝓝 (-volAt (ker f).quot.ballOrigin (V (comparison f)))) := by
  rw [← rank_ker_quot hX f,toReal_rank]
  have hQ := (ker f).finite_quot hX
  have hZ := finite_range hX f
  refine (asymptotic hQ (fun t => (ker f).image_le_quot _) (fun t =>
    hQ.vol_ball_of_contains (exp_pos t) ((ker f).image_le_quot _)
      (fun _ _ h => (ker f).quot_le_image h))
    (hZ.lc.vol_preimage_ne_bot _ (hZ.finiteVol zero_lt_one).ne_bot)).congr fun t => ?_
  rw [h_image, ← Part.preimage_comp, ← comp_hom,π_comparison,
    ← ocost_factorRange,ocost_scaled_preimage _ _ (exp_pos t),
    ← exp_add, neg_add_cancel, exp_zero]

theorem intercept_strict (hX : X.Finite) {f : X ⟶ Y} (hf : Strict f) :
    Tendsto (fun t => (ocost f (-t) : EReal) - ↑((rk f).toReal * t)) atTop
      (𝓝 (↑(logDet (comparison f).hom + (range f).obj.ballOrigin -
        (ker f).quot.ballOrigin) : EReal)) := by
  have := (strict_iff_isIso_comparison f).mp hf
  rw [← v_iso ((ker f).finite_quot hX) (finite_range hX f)]
  exact limit hX f

theorem intercept_not_strict (hX : X.Finite) {f : X ⟶ Y} (hf : ¬ Strict f) :
    Tendsto (fun t => (ocost f (-t) : EReal) - ↑((rk f).toReal * t)) atTop (𝓝 ⊥) := by
  have hv : vol (V (comparison f)) = ⊤ :=
    of_not_not fun hv => hf ((strict_comparison f).mp
      (strict_of_v ((ker f).finite_quot hX) (finite_range hX f) _ hv))
  simpa [volAt,hv] using limit hX f

end Ban

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
