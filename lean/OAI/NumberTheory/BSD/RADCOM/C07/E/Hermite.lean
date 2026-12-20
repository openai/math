module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Beam
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Spec.Basic
import OAI.NumberTheory.BSD.RADCOM.C08.Profile.Basic

/-!
# Two-band Hermite bound with masks

Overlap of high and low *specialized* tape kernels maps into high
and low output kernels modulo two errors, each controlled by a bare
cokernel (no need to estimate costs for the varying masks).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open Sheet OAI.NumberTheory.HeckeWeil.AR

namespace Sheet.LocLen

variable {C : Sheet} (ℓ : C.LocLen)

/-- Specialized condition cut K with matching colength; L actual condition in a target.
Leakage through L bounds leakage through K up to cokernel. -/
lemma surcharge {f : C.Arr} {X Y : C.Ob} (hf : f :ₒ X ⟶ Y)
    (hx : ℓ.Local X.full)
    {K L : C.Cut} (hK : K ≤ X.full) (hL : ℓ.Local L)
    (hm : f.map K ≤ L)
    (he : ℓ X.full - ℓ K = ℓ Y.full - ℓ L)
    {W : C.Cut} (hW : W ≤ X.full) :
    ℓ.gap W K ≤ ℓ.gap (f.map W) L + (ℓ Y.full - ℓ f.im) := by
  obtain ⟨rfl, rfl⟩ := hf

  rw [ℓ.gap_map f (hx.of_le hW) hW]
  refine (ℓ.gap_triangle (hx.of_le hW) (hx.of_le (f.comap_le_full L)) K).trans
    (add_le_add le_rfl ?_)
  rw [ℓ.gap_of_ge ((Arr.map_le_iff_le_comap hK).mp hm)]
  have H : ℓ f.im - ℓ L ≤ ℓ.gap (f.map f.src.full) L := ℓ.sub_le_gap f.im hL
  rw [ℓ.gap_map _ hx le_rfl, ℓ.gap_of_ge (f.comap_le_full _)] at H
  linarith only [H, he]

end Sheet.LocLen

namespace PhaseRF
variable [EvalTheory]
variable {W : Coh} [W.Here] {S : GoodSet} {G : QGroup}
  (F : PhaseRF W S G) (p : S) (ω : (W.place p.val).Ev) (w : ℝ)

/-- Evaluated local slot cokernel length. -/
def shortfall (d : ℝ) (B : Box) : ℝ :=
  ω.len (F.LS p w d B).full - ω.len (F.eva p w d B).im

namespace Valid

variable {F p} (h : F.Valid)
include h


lemma shortfall_nonneg {d} (hd : 0 ≤ d) (B) : 0 ≤ F.shortfall p ω w d B := by
  apply sub_nonneg.mpr
  exact ω.len.mono (F.localLS w ω hd B)
    ((F.eva p w d B).im_le_full.trans (by rw [(h.eva_on ..).2]))

omit h in
private lemma len_red {d} (hd : 0 ≤ d) {A} (hA : W.Bundle A) :
    ω.len ((W.place p.val).red d A).full = d * W.r A := by
  rw [← (W.place p.val).spec_full hd hA,
    ω.len_spec hd (hA.dom_full _)]
  rfl

lemma len_LT {d} (hd : 0 ≤ d) :
    ω.len (F.LT p w d).full = d * (F.fam.ρ * max w 0) := by
  rw [LT, len_red ω hd (h.rf.bundle_T _), h.rf.rank_T]

lemma len_LS {d} (hd : 0 ≤ d) (B) :
    ω.len (F.LS p w d B).full = d * (F.fam.ρ * B.mass) := by
  rw [LS, len_red ω hd (h.rf.bundle_S ..), h.rf.rank_S]

lemma len_specKer [KernelTheory] {d} (hd : 0 ≤ d) (P) :
    ω.len (F.specKer p w d P) = d * len (F.ker w P) :=
  ω.len_spec hd ((W.extended _).dom (h.k.host_ker ..))

lemma len_locSlotKer [KernelTheory] {d} (hd : 0 ≤ d) (B P) :
    ω.len (F.locSlotKer p.val d B w P) = d * len (F.slotKer B w P) :=
  ω.len_spec hd ((W.extended _).dom (h.k.host_slotKer ..))


lemma gap_specKer_le [KernelTheory] {d} (hd : 0 ≤ d)
    {X} (hX : X ≤ (F.LT p w d).full)
    {B : Box} (hw : B.mass ≤ w) {P : Profile G} (hP : P ≤ B.profile) :
    ω.len.gap X (F.specKer p w d P) ≤
      ω.len.gap ((F.eva p w d B).map X) (F.locSlotKer p.val d B w P) +
        F.shortfall p ω w d B := by
  have k := h.k.loc p.property hd
  apply ω.len.surcharge (h.eva_on p w d B) (F.localLT w ω hd) (h.specKer_le w hd P)
    ((F.localLS w ω hd B).of_le (k.le ..)) (k.eval ..) _ hX
  rw [h.len_LT ω w hd, h.len_specKer ω w hd, h.len_LS ω w hd,
    h.len_locSlotKer ω w hd, h.k.len_ker_of_le_box hP hw, h.k.len_slotKer,
    max_eq_left (B.mass_nonneg.trans hw), inf_eq_left.mpr hP]
  ring

end Valid


/-- Local leak in two-band kernel interpolation. -/
def twoGap (D d : ℝ) (P Q P' Q' : Profile G) :=
  ω.len.gap
    ((F.dropT p w D d).map (F.specKer p w D P ⊓ F.specKer p w D Q))
    (F.specKer p w d P' ⊓ F.specKer p w d Q')

variable {F p} in
lemma Valid.twoGap_nonneg [KernelTheory] (h : F.Valid) {D} (hD : 0 ≤ D) (d P Q P' Q') :
    0 ≤ F.twoGap p ω w D d P Q P' Q' :=
  ω.len.gap_nonneg ((h.local_specKer w ω hD P).inf_left.map _) _

namespace Seeded

variable [KernelTheory] [LocalTheory]
variable {F p} {R : Rotation (W.evalBase S) G} (h : F.Seeded R)
variable {D d : ℝ} {U : Set (Z G)}

local notation "α" => R.α (Sigma.mk p ω)

include h


private lemma lift_pair {M A B C E : Box} {k l m n : ℤ}
    (fa : Fit p.val M D A D k) (fb : Fit p.val M D B D l)
    (fc : Fit p.val M D C d m) (fe : Fit p.val M D E d n)
    (wc : C.mass ≤ w) (we : E.mass ≤ w)
    (hU : MeasurableSet U)
    (hpair : F.fam.crossKer p w M D A D ⊓ F.fam.crossKer p w M D B D ≤
      F.fam.crossKer p w M D C d ⊓ F.fam.crossKer p w M D E d) :
    F.twoGap p ω w D d
        (A.profile.piece (back α k U))
        (B.profile.piece (back α l U))
        (C.profile.piece (back α m U))
        (E.profile.piece (back α n U)) ≤
      F.shortfall p ω w d C + F.shortfall p ω w d E := by
  let X := F.specKer p w D (A.profile.piece (back α k U)) ⊓
    F.specKer p w D (B.profile.piece (back α l U))
  let Y := (F.eva p w D M).map X
  have ly : ω.len.Local Y := h.toValid.local_eva w ω fa.nonneg M X
  have gy : ω.len.gap Y ((F.loc p D M w U).comap
      (F.fam.crossKer p w M D A D ⊓ F.fam.crossKer p w M D B D)) ≤ 0 := by
    rw [Arr.comap_inf]
    refine (ω.len.gap_to_inf ly ..).trans ?_
    unfold Y X
    rw [h.feed w ω fa hU le_rfl inf_le_left, h.feed w ω fb hU le_rfl inf_le_right, zero_add]

  have hx : (F.dropT p w D d).map X ≤ (F.LT p w d).full := by
    simpa only [(F.dropT_on p w fc.nonneg fc.le).2] using (F.dropT p w D d).map_le_full X
  have key (G : Box) (i) (f : Fit p.val M D G d i) (wg : G.mass ≤ w)
      (out : F.fam.crossKer p w M D A D ⊓ F.fam.crossKer p w M D B D ≤
        F.fam.crossKer p w M D G d) :
      ω.len.gap ((F.dropT p w D d).map X)
        (F.specKer p w d (G.profile.piece (back α i U))) ≤ F.shortfall p ω w d G := by
    refine (h.toValid.gap_specKer_le ω w f.nonneg hx wg (Profile.piece_le _)).trans ?_
    rw [← h.gap_ray_eva w ω f hU X, add_le_iff_nonpos_left]
    exact (ω.len.gap_anti_right ly ((F.loc p D M w U).comap_mono out)).trans gy
  exact (ω.len.gap_to_inf ((F.localLT w ω fc.nonneg).of_le hx) ..).trans
    (add_le_add (key C _ fc wc (hpair.trans inf_le_left))
      (key E _ fe we (hpair.trans inf_le_right)))


end Seeded

/-- High piece of a box. -/
def slice (I : Band) (U : Set (Z G)) (b : ℝ) : Profile G :=
  (I.box b).profile.piece U

omit [EvalTheory] in
lemma slice_rt_eq (I : Band) {U : Set (Z G)} (hU : MeasurableSet U) (b : ℝ) (x : Z G) :
    (slice I U b).rt x⁻¹ =
      ((I.translate (-x.t)).box b).profile.piece (back x 1 U) := by
  have e := piece_back_rt ((I.translate (-x.t)).box b) x 1 hU
  have he : ((I.translate (-x.t)).box b).translate x.t = I.box b :=
    Box.ext (by simp [Band.translate_translate]) rfl
  rw [zpow_one, he] at e
  rw [slice, ← e, Profile.rt_inv_cancel]

omit [EvalTheory] in
lemma slice_eq_step (I : Band) {U : Set (Z G)} (hU : MeasurableSet U) (hI : U ⊆ I.strip)
    (b : ℝ) :
    slice I U b = Profile.step U b := by
  ext z
  rw [Profile.step_apply hU (I.isBounded_strip.subset hI), slice, Profile.piece_apply _ hU]
  by_cases hz : z ∈ U
  · simp [hz, Box.profile_apply, hI hz, max_comm]
  · simp [hz]


namespace Seeded

variable [KernelTheory] [LocalTheory] [W.TorComplete] [SlotTheory]
variable {F p} {R : Rotation (W.evalBase S) G} (h : F.Seeded R)

local notation "α" => R.α (Sigma.mk p ω)
local notation "δ" => pWeight p.val

include h

/-- Hermite interpolation with masks. -/
lemma hermite (I : Band) {U : Set (Z G)} (hU : MeasurableSet U)
    {a t r B b : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hb : 0 ≤ b) (hB : b ≤ B) (hD : I.nuHi * (a + t) ≤ B)
    (hd : r + b / I.nuLo ≤ a + t)
    (hw : (I.box r).mass ≤ w) :
    F.twoGap p ω w (B * δ) (b * δ)
        (slice I U a) ((slice I U t).rt α⁻¹)
        (slice I U r) ((slice I U r).rt α⁻¹) ≤
      F.shortfall p ω w (b * δ) (I.box r) +
        F.shortfall p ω w (b * δ) ((I.box r).translate (-(logPrime p))) := by
  let L := logPrime p
  let J := I.translate (-L)
  have ji : J.translate L = I := by simp [J, Band.translate_translate]
  have hp := (pWeight_pos p.val).le
  have nn := mul_nonneg hb hp
  have le := mul_le_mul_of_nonneg_right hB hp
  have NN := nn.trans le
  obtain ⟨s, f, g⟩ := ((Fit.eventually p I NN 0 (I.box (t + a)) (by simp)).and
    (Fit.eventually p I NN 1 (J.box (t + a)) (by simpa using ji.le))).exists

  have Hd : b ≤ (t + a - r) * I.nuLo :=
    (div_le_iff₀ I.nuLo_pos).mp (by linarith only [hd])
  have rta : r ≤ t + a := by
    linarith only [hd, div_nonneg hb I.nuLo_pos.le]
  have hw' : (J.box r).mass ≤ w :=
    (Box.mass_translate (I.box r) (-L)).trans_le hw
  have tα : (α).t = L := rfl
  rw [slice_rt_eq I hU, slice_rt_eq I hU, tα]
  have H := h.lift_pair ω w (f.thinner (le_add_of_nonneg_left ht) NN le_rfl)
    (g.thinner (le_add_of_nonneg_right ha) NN le_rfl)
    (f.thinner rta nn le) (g.thinner rta nn le) hw hw' hU
  rw [back_zero] at H
  apply H
  rw [inf_comm, inf_comm _ (F.fam.crossKer _ _ _ _ (J.box r) _)]
  refine SlotTheory.pairOverlap h.rf p.property w ji.symm ht ha ?_ g.cross f.cross hr nn ?_
  · apply le_trans _ (mul_le_mul_of_nonneg_right hD hp)
    simp only [J, L, Band.nuHi_translate, Real.exp_neg, exp_logPrime, pWeight]
    exact le_of_eq (by ring)
  · apply le_trans (mul_le_mul_of_nonneg_right Hd hp)
    simp only [J, L, Band.nuLo_translate, Real.exp_neg, exp_logPrime, pWeight]
    exact le_of_eq (by ring)

end Seeded

namespace Prefull
variable [KernelTheory] {F p} {R : Rotation (W.evalBase S) G} (h : F.Prefull R)

include h

lemma gap_specKer {d} (hd : 0 ≤ d) (P Q : Profile G) :
    ω.len.gap (F.specKer p w d P) (F.specKer p w d Q) ≤
      d * (F.fam.ρ * dist P Q) := by
  have A := (W.extended p.val).dom (h.toValid.k.host_ker w P)
  have B := (W.extended p.val).dom (h.toValid.k.host_ker w Q)
  rw [LocLen.gap]
  refine (sub_le_sub le_rfl (ω.len.mono (h.toValid.local_specKer w ω hd P).inf_left
    (A.spec_inf_le hd B))).trans ?_
  rw [h.toValid.len_specKer ω w hd, ω.len_spec hd (A.inf B), ← mul_sub]
  apply mul_le_mul_of_nonneg_left _ hd
  have := h.toValid.k.dist_ker_le w P Q
  rw [show F.intensity = _ from h.haar, Intensity.δ_haar] at this
  exact (gap_le_d1 ..).trans this


lemma twoGap_le {D d} (hD : 0 ≤ D) (hd : 0 ≤ d) (P Q P' Q' U U' : Profile G) :
    F.twoGap p ω w D d P Q P' Q' ≤
      D * (F.fam.ρ * dist Q U) +
      (F.twoGap p ω w D d P U P' U' + d * (F.fam.ρ * dist Q' U')) := by
  let X V := F.specKer p w D P ⊓ F.specKer p w D V
  let Y V := F.specKer p w d P' ⊓ F.specKer p w d V
  have hx V : ω.len.Local (X V) := (h.toValid.local_specKer w ω hD P).inf_left
  have hy : ω.len.Local (Y U') := (h.toValid.local_specKer w ω hd P').inf_left
  refine (ω.len.gap_triangle ((hx Q).map _) ((hx U).map (F.dropT p w D d)) (Y Q')).trans
    (add_le_add ((ω.len.gap_map_le _ (hx Q) _).trans ?_) ?_)
  · exact (ω.len.gap_inf_left_le (h.toValid.local_specKer w ω hD Q) ..).trans
      (h.gap_specKer ω w hD Q U)
  · rw [dist_comm Q']
    exact (ω.len.gap_triangle ((hx U).map _) hy _).trans (add_le_add le_rfl
      ((ω.len.gap_inf_left_le (h.toValid.local_specKer w ω hd U') ..).trans
        (h.gap_specKer ω w hd U' Q')))

end Prefull

variable {F p}

lemma Valid.twoGap_zero [KernelTheory] (h : F.Valid) {D} (hD : 0 ≤ D)
    (hw : w ≤ 0) (d P Q P' Q') :
    F.twoGap p ω w D d P Q P' Q' = 0 := by
  apply le_antisymm _ (h.twoGap_nonneg ω w hD ..)
  have hx := h.local_specKer w ω hD P
  refine (ω.len.gap_le (hx.inf_left.map _) _).trans ((ω.len.map_le _ hx.inf_left).trans
    ((ω.len.mono (F.localLT w ω hD)
      (inf_le_left.trans (h.specKer_le w hD P))).trans ?_))
  rw [h.len_LT ω w hD, max_eq_right hw, mul_zero, mul_zero]

end PhaseRF
end OAI.NumberTheory.BSD.RADCOM
