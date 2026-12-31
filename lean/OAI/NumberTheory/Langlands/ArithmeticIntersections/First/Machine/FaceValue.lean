module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Invoiced.ScalarMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Refine
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.MeasureTheory.Langlands.FiniteHaarProbability
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# All-width affine slot fee on first machines

`price:subfield`, numerical part. In our approach on the **first**
machine we don't build external slot bundles, using actual image slots
instead. These exist only at tape widths, of course, but their fees
(as a function of width for the given profile, on the tail) still have
unique affine extension. The extension satisfies the bound of the
corollary at all real widths. Hence in particular this applies to
any slot bundles whose degrees are affine and asymptotically agree
with the fees.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine

open MeasureTheory.Langlands

open Price Mixed Filter _root_.Topology

variable {o : OrdFrame} {T : PlaceTower} {M : Machine o T}
  {F K : GField}

/-- Affine extrapolation of wide-slot fee. -/
def faceValue (m : o.Axes) (f : Profile K.G) (w : ℝ) : ℝ :=
  m.r K * (w * f.moment + intercept K f)

lemma faceValue_sub (m : o.Axes) (f : Profile K.G) (w w' : ℝ) :
    faceValue m f w - faceValue m f w' = m.r K * f.moment * (w - w') := by
  unfold faceValue; ring

theorem Invoiced.wide (h : M.Invoiced) (m : o.Axes) (W : o.Width) (f : Profile K.G)
    (hs : f.Step) (hw : f.mass < W.w) :
    M.h (M.slot K m W f) = (faceValue m f W.w : EReal) :=
  h.height K m W f hs hw


theorem Invoiced.unique_affine (h : M.Invoiced) (m : o.Axes) (f : Profile K.G) (hs : f.Step)
    (d : ℝ → ℝ) (r : ℝ) (ha : ∀ w w', d w - d w' = r * (w - w'))
    (hlim : Tendsto (fun w => d w - (M.h (M.slot K m (o.width w) f)).toReal)
      atTop (𝓝 0)) :
    d = faceValue m f := by
  have h0 : Tendsto (fun w => d w - faceValue m f w) atTop (𝓝 0) := by
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop f.mass] with w hw
    have e := o.width_w (f.mass_nonneg.trans hw.le)
    rw [h.wide _ _ _ hs (e.symm ▸ hw), e, EReal.toReal_coe]
  have h1 := (h0.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub h0
  have hr : r - m.r K * f.moment = 0 := by
    rw [sub_zero] at h1
    refine tendsto_nhds_unique tendsto_const_nhds (h1.congr fun w => ?_)
    dsimp
    rw [sub_sub_sub_comm,ha,faceValue_sub]
    ring
  funext w
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique tendsto_const_nhds (h0.congr fun x => ?_)
  rw [sub_eq_sub_iff_sub_eq_sub,ha,faceValue_sub,sub_eq_zero.mp hr]

variable {L : ℝ}

lemma faceValue_slope (m : o.Axes) (B : Box L) (A : Set K.G) :
    m.r K * (B.colored A).moment = m.ρ * A.ncard * B.moment := by
  rw [OrdFrame.Axes.r, Box.moment_bar, haarProb_real, ← (show Nat.card K.G = Module.finrank ℚ K from K.card_G)]
  field_simp


lemma Invoiced.subfield_image (h : M.Invoiced) (hv : M.Slots) (m : o.Axes)
    (B : Box L) (hl : B.band.len ≤ 1) (hFK : F ≤ K)
    (A : Set K.G) (ha : ∃ s, A = (GField.res hFK) ⁻¹' s) (W : o.Width) :
    M.h (M.slot K m W (B.colored A)) ≤
      ((m.ρ * A.ncard * B.moment * (W.w + B.age * rate F B.band.len) : ℝ) : EReal) := by
  obtain ⟨s,hr⟩ := ha
  have eq : B.colored A = refineSlot hFK (B.colored s) := by
    ext z
    rw [hr,refineSlot_apply,Box.bar_apply,Box.bar_apply]
    rfl
  rw [← faceValue_slope,eq,refineSlot_moment]
  exact h.subfield hv hFK m W B s hl

theorem Invoiced.subfield_faceValue (h : M.Invoiced) (hv : M.Slots) (m : o.Axes)
    (B : Box L) (hl : B.band.len ≤ 1) (hFK : F ≤ K)
    (A : Set K.G) (ha : ∃ s, A = (GField.res hFK) ⁻¹' s) (w : ℝ) :
    faceValue m (B.colored A) w ≤
      m.ρ * A.ncard * B.moment * (w + B.age * rate F B.band.len) := by
  let W := o.width ((B.colored A).mass + 1)
  have hw : (B.colored A).mass < W.w := by
    rw [o.width_w (add_nonneg (B.colored A).mass_nonneg zero_le_one)]
    exact lt_add_one _
  have ht := h.subfield_image hv m B hl hFK A ha W
  rw [h.wide _ _ (B.colored A) (Profile.step_bar ..) hw, EReal.coe_le_coe_iff, ← faceValue_slope] at ht

  rw [← faceValue_slope]
  linarith [faceValue_sub m (B.colored A) w W.w]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine
