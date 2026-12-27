module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.VolScalar
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Lattice


@[expose] public section
noncomputable section

universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open scoped ENNReal Topology

namespace BSD.P3.Vol
open Probe Probe.RAb

variable {P : Probe.{u}} {𝕜 : Type} [RCLike 𝕜]


variable {D Y : P.RAb}

/-- Counting along a map adds kernel length on the image. We use the
additive capacity identity, so this equality of counts itself does
not require local compactness. -/
theorem count_preimage (f : D ⟶ Y) (S : Y.Part) :
    h (S.preimage f) 0 =
      h (S.preimage (imageSubobject f).arrow) 0 + (kernel f).entropy := by
  let q := factorThruImageSubobject f
  have e : kernelSubobject q = kernelSubobject f :=
    (kernelSubobject_comp_mono q (imageSubobject f).arrow).symm.trans (by simp [q])
  have hs : S.preimage f + (kernelSubobject f).part ≤ S.preimage f := by
    rw [Part.add_le_iff, Subobject.part_kernel]
    intro U x y hx hy
    rw [Part.preimage_apply,PreAb.Hom.app_add,show f y = 0 from hy,add_zero]
    exact hx
  rw [h_trans_group hs (kernelSubobject f).isGroup_part (show (0 : D.Part) ≤ _ from bot_le)]
  congr 1
  · rw [← e, Subobject.part_kernel, ← h_preimage_of_epi _ _ q, ← Part.preimage_comp]
    simp [q]
    rfl
  · exact (congrArg (h · 0) (Subobject.part_mk _)).trans (h_image_zero _ _)

namespace Ban

open Real

abbrev countQ (f : D ⟶ Y) : P.RAb := cokernel (imageSubobject f).arrow
abbrev countQπ (f : D ⟶ Y) : Y ⟶ countQ f := cokernel.π _

variable (X : Ban 𝕜 P)

structure CanCount (f : D ⟶ X.obj) : Prop where
  finite : X.Finite
  discrete : LCDiscrete D
  ker : LCFinite (kernel f)
  closed : LCClosed (imageSubobject f)

def countOrigin (f : D ⟶ X.obj) : ℝ :=
  defect (imageSubobject f).arrow (countQπ f) + X.ballOrigin -
    (counting (imageSubobject f : P.RAb) + (kernel f).entropy.toReal)

/-- The limit, possibly minus infinity when the quotient is not compact. -/
def countLimit (f : D ⟶ X.obj) : EReal :=
  -volAt (X.countOrigin f) (⊤ : (countQ f).Part)

/-- Count minus predicted growth. -/
def countError (f : D ⟶ X.obj) (r : ℝ) : ℝ :=
  (h ((X.ball r).preimage f) 0).toReal - X.dim * log r

variable {X} [P.Saturated] {f : D ⟶ X.obj}

theorem countLimit_of_form (hf : IsForm f) :
    X.countLimit f = ↑(integralOrigin f - X.ballOrigin) := by
  rw [countLimit,hf.lattice.compact.finiteVol.volAt_eq, ← EReal.coe_neg]
  congr 1
  unfold countOrigin integralOrigin latticeOrigin probability
  ring

namespace CanCount

variable (hc : X.CanCount f)
include hc

theorem ses : LC.SES (imageSubobject f).arrow (countQπ f) :=
  hc.finite.lc.ses_sub _ hc.closed

theorem image_discrete : LCDiscrete (imageSubobject f : P.RAb) :=
  hc.discrete.imageSub f

theorem count_ne_top (r : ℝ) : h ((X.ball r).preimage f) 0 ≠ ⊤ := by
  have hB := hc.finite.isLC
  have hi := hB.subgroup _ ((hB.isClosed_iff _).mpr hc.closed)
  rw [count_preimage, ENNReal.add_ne_top]
  exact ⟨hi.h_ball_pos (hc.image_discrete.vol_ne_bot 0) r,hc.ker⟩

theorem notBot_iff : X.countLimit f ≠ ⊥ ↔ IsForm f := by
  refine ⟨fun h => ?_, fun hf => by rw [countLimit_of_form hf]; exact EReal.coe_ne_bot _⟩
  rw [countLimit, volAt] at h
  refine .of_lattice hc.discrete hc.finite hc.ker
    ⟨hc.finite.lc, hc.image_discrete, hc.ses.right.compact_iff.mpr (fun e => ?_)⟩
  simp [e] at h

omit hc in
private def trial (X : Ban 𝕜 P) (f : D ⟶ X.obj) (r : ℝ) : ℝ :=
  volR ((X.ball r).image (countQπ f)) + X.countOrigin f

private theorem volume_trial {r : ℝ} (hr : 0 < r) :
    volAt (X.countOrigin f) ((X.ball r).image (countQπ f)) = ↑(trial X f r) :=
  (hc.finite.isLC.finiteVol_image_ball hc.ses.right _ hr).volAt_eq _

omit hc in
private def leftOrigin (f : D ⟶ Y) : ℝ :=
  counting (imageSubobject f : P.RAb) + (kernel f).entropy.toReal

private theorem volume_left (r : ℝ) :
    volAt (leftOrigin f) ((X.ball r).preimage (imageSubobject f).arrow) =
      ↑(h ((X.ball r).preimage f) 0).toReal := by
  rw [EReal.coe_ennreal_toReal (hc.count_ne_top r), count_preimage,
      EReal.coe_ennreal_add, ← hc.image_discrete.count,
      leftOrigin, volAt, volAt, EReal.coe_add, add_assoc, EReal.coe_ennreal_toReal hc.ker]

omit hc [P.Saturated] in
private theorem cancel :
    defect (imageSubobject f).arrow (countQπ f) + X.ballOrigin - leftOrigin f -
      X.countOrigin f = 0 := sub_self _

theorem lower {r : ℝ} (hr : 0 < r) : X.countLimit f ≤ ↑(X.countError f r) := by
  have h := hc.ses.fiber_volAt (leftOrigin f) X.ballOrigin (X.countOrigin f) (X.ball r)
  rw [cancel, EReal.coe_zero, add_zero, hc.finite.volAt_ball hr, hc.volume_trial hr,
      hc.volume_left, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  rw [countLimit]
  refine le_trans (EReal.neg_le_neg_iff.mpr (volAt_mono _ (le_top (a :=
      (X.ball r).image (countQπ f))))) ?_
  rw [hc.volume_trial hr, ← EReal.coe_neg, EReal.coe_le_coe_iff,countError]
  linarith

private theorem upper {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    X.countError f r ≤ -trial X f t + X.dim * log (1+t/r) := by
  let i := (imageSubobject f).arrow
  have hs : X.ball t + ((X.ball r).preimage i).image i ≤ X.ball (t+r) :=
    (add_le_add le_rfl (Part.image_le_iff_le_preimage.mpr le_rfl)).trans
      (X.gauge.add_ball ht.le hr.le)
  have h := (hc.ses.sum_volAt (leftOrigin f) X.ballOrigin (X.countOrigin f)
    (X.ball t) ((X.ball r).preimage (imageSubobject f).arrow)).trans (volAt_mono _ hs)
  rw [cancel, EReal.coe_zero, add_zero, hc.volume_trial ht, hc.volume_left,
      hc.finite.volAt_ball (by positivity), ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  rw [countError, show 1+t/r = (t+r)/r by field_simp; ring,
    log_div (by positivity) hr.ne']
  linarith

private theorem tendsto_trial :
    Tendsto (fun t => ((-trial X f t : ℝ) : EReal)) atTop (𝓝 (X.countLimit f)) := by
  have hm : Monotone (fun t => (X.ball t).image (countQπ f)) :=
    fun _ _ h => Part.image_mono _ (X.gauge.ball_mono h)
  have h := tendsto_vol_iSup hm
  have ex : (⨆ t, X.ball t) = ⊤ := X.gauge.exhaust
  rw [← Part.image_iSup, ex, Part.image_top] at h
  rw [countLimit, volAt, add_comm]
  refine ((EFin.coe _).tendsto_add tendsto_const_nhds h).neg.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [EReal.coe_neg, ← hc.volume_trial ht, volAt, add_comm]

/-- Count minus predicted growth tends to the negative quotient volume. -/
theorem tendsto :
    Tendsto (fun r => (X.countError f r : EReal)) atTop (𝓝 (X.countLimit f)) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with r hr using hb.trans_le (hc.lower hr)
  obtain ⟨t,ht,ht'⟩ := ((eventually_gt_atTop 0).and
    (hc.tendsto_trial.eventually (gt_mem_nhds hb))).exists
  have h := ((((tendsto_const_nhds.div_atTop (a := t) tendsto_id).const_add 1).log
    (by norm_num)).const_mul X.dim).const_add (-trial X f t)
  rw [add_zero,log_one,mul_zero,add_zero] at h
  filter_upwards [eventually_gt_atTop 0, (EReal.tendsto_coe.mpr h).eventually
    (gt_mem_nhds ht')] with r hr h
  exact (EReal.coe_le_coe_iff.mpr (hc.upper hr ht)).trans_lt h

theorem tendsto_iff (c : ℝ) :
    Tendsto (X.countError f) atTop (𝓝 c) ↔ IsForm f ∧ integralOrigin f - X.ballOrigin = c := by
  rw [← EReal.tendsto_coe]
  refine ⟨fun h => ?_, ?_⟩
  · have e := tendsto_nhds_unique hc.tendsto h
    have hf := hc.notBot_iff.mp (by rw [e]; exact EReal.coe_ne_bot _)
    rw [countLimit_of_form hf,EReal.coe_eq_coe_iff] at e
    exact ⟨hf,e⟩
  · rintro ⟨hf,rfl⟩
    rw [← countLimit_of_form hf]
    exact hc.tendsto

theorem lower_iff (c : ℝ) :
    (∀ r : ℝ, 0 < r → c ≤ X.countError f r) ↔
      IsForm f ∧ c ≤ integralOrigin f - X.ballOrigin := by
  constructor
  · intro h
    have h' : (c : EReal) ≤ X.countLimit f :=
      ge_of_tendsto hc.tendsto ((eventually_gt_atTop 0).mono fun r hr =>
        EReal.coe_le_coe_iff.mpr (h r hr))
    have hf := hc.notBot_iff.mp (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) h')
    rw [countLimit_of_form hf,EReal.coe_le_coe_iff] at h'
    exact ⟨hf,h'⟩
  · rintro ⟨hf,h⟩ r hr
    have g := hc.lower hr
    rw [countLimit_of_form hf,EReal.coe_le_coe_iff] at g
    exact h.trans g

end CanCount
end Ban

open Real

variable [P.Saturated]

namespace IsForm

variable (X : Ban 𝕜 P) {f : D ⟶ X.obj} (hf : IsForm f)
include hf

theorem canCount : X.CanCount f :=
  ⟨hf.tgt,hf.src,hf.ker,hf.image_closed⟩

theorem count_ne_top (r : ℝ) :
    h ((X.ball r).preimage f) 0 ≠ ⊤ := (hf.canCount X).count_ne_top r

theorem lower_count {r : ℝ} (hr : 0 < r) :
    integralOrigin f - X.ballOrigin ≤ (h ((X.ball r).preimage f) 0).toReal - X.dim * log r :=
  ((hf.canCount X).lower_iff _).mpr ⟨hf,le_rfl⟩ r hr

theorem tendsto_count :
    Tendsto (fun r => (h ((X.ball r).preimage f) 0).toReal - X.dim * log r)
      atTop (𝓝 (integralOrigin f - X.ballOrigin)) :=
  ((hf.canCount X).tendsto_iff _).mpr ⟨hf,rfl⟩

theorem tendsto_count_sub {D' : P.RAb} {g : D' ⟶ X.obj} (hg : IsForm g) :
    Tendsto (fun r => (h ((X.ball r).preimage f) 0).toReal - (h ((X.ball r).preimage g) 0).toReal)
      atTop (𝓝 (integralOrigin f - integralOrigin g)) := by
  simpa using (hf.tendsto_count X).sub (hg.tendsto_count X)

end IsForm

namespace Ban

variable {X : Ban 𝕜 P}

section
omit [P.Saturated]
private theorem h_count_arrow (S : Subobject X.obj) (V : X.obj.Part) :
    h (V.preimage S.arrow) 0 = h (S.part ⊓ V) 0 := by
  rw [← h_image_zero _ S.arrow, Part.image_preimage]
  rfl

private theorem count_arrow (S : Subobject X.obj) :
    X.countError S.arrow =
      fun r => (h (S.part ⊓ X.ball r) 0).toReal - X.dim * log r := by
  ext
  rw [countError,h_count_arrow]

private theorem canCount_arrow (hX : X.Finite) (S : Subobject X.obj)
    (hd : LCDiscrete (S : P.RAb)) (hc : LCClosed S) : X.CanCount S.arrow :=
  ⟨hX,hd,.of_isZero (isZero_kernel_of_mono _),by rwa [imageSubobject_mono,Subobject.mk_arrow]⟩

end

private theorem isForm_arrow (hX : X.Finite) (S : Subobject X.obj) :
    IsForm S.arrow ↔ LCLattice S := by
  rw [IsForm.iff_isLCForm,IsLCForm.iff_lattice,Subobject.mk_arrow,
    and_iff_left (show FiniteBan _ from hX)]

namespace Finite

variable (hX : X.Finite) (S : Subobject X.obj)
    (hd : LCDiscrete (S : P.RAb)) (hc : LCClosed S)

include hX hd hc

theorem tendsto_lattice_iff (c : ℝ) :
    Tendsto (fun r => (h (S.part ⊓ X.ball r) 0).toReal - X.dim * log r) atTop (𝓝 c) ↔
      LCLattice S ∧ latticeOrigin S - X.ballOrigin = c := by
  rw [← count_arrow S, (canCount_arrow hX S hd hc).tendsto_iff,
    isForm_arrow hX, integralOrigin_mono, Subobject.mk_arrow]

theorem count_lattice_ne_top (r : ℝ) : h (S.part ⊓ X.ball r) 0 ≠ ⊤ := by
  rw [← h_count_arrow]
  exact (canCount_arrow hX S hd hc).count_ne_top _

theorem lower_lattice_iff (c : ℝ) :
    (∀ r, 0 < r → c ≤ (h (S.part ⊓ X.ball r) 0).toReal - X.dim * log r) ↔
      LCLattice S ∧ c ≤ latticeOrigin S - X.ballOrigin := by
  have e := (canCount_arrow hX S hd hc).lower_iff c
  rwa [count_arrow, isForm_arrow hX, integralOrigin_mono, Subobject.mk_arrow] at e

theorem tendsto_lattice (q : ℝ)
    (hq : X.ballOrigin = counting (S : P.RAb) + q - defect S.arrow (cokernel.π S.arrow)) :
    Tendsto (fun r => (h (S.part ⊓ X.ball r) 0 : EReal) - ↑(X.dim * log r)) atTop
      (𝓝 (-volAt q (⊤ : (cokernel S.arrow).Part))) := by
  have ht := (canCount_arrow hX S hd hc).tendsto
  unfold countLimit countOrigin at ht
  rw [entropy_eq_zero.mpr (isZero_kernel_of_mono _), ENNReal.toReal_zero, add_zero] at ht
  let limit (T : Subobject X.obj) : EReal :=
    -volAt (defect T.arrow (cokernel.π T.arrow) + X.ballOrigin - counting (T : P.RAb))
      (⊤ : (cokernel T.arrow).Part)
  change Tendsto _ _ (𝓝 (limit (imageSubobject S.arrow))) at ht
  rw [imageSubobject_mono, Subobject.mk_arrow] at ht
  unfold limit at ht
  have e : defect S.arrow (cokernel.π S.arrow) + X.ballOrigin - counting (S : P.RAb) = q := by
    linarith
  rw [e,count_arrow] at ht
  refine ht.congr fun r => ?_
  rw [EReal.coe_sub, EReal.coe_ennreal_toReal (hX.count_lattice_ne_top S hd hc r)]

end Finite
end Ban

namespace LCLattice

variable (X : Ban 𝕜 P) {S : Subobject X.obj} (hS : LCLattice S)
include hS

omit [P.Saturated] in
theorem finite : X.Finite := Ban.finite_iff_lc.mpr hS.lc

theorem count_ne_top (r : ℝ) : h (S.part ⊓ X.ball r) 0 ≠ ⊤ :=
  (hS.finite X).count_lattice_ne_top _ hS.discrete hS.closed r

theorem tendsto_count :
    Tendsto (fun r => (h (S.part ⊓ X.ball r) 0).toReal - X.dim * log r)
      atTop (𝓝 (latticeOrigin S - X.ballOrigin)) :=
  ((hS.finite X).tendsto_lattice_iff _ hS.discrete hS.closed _).mpr ⟨hS,rfl⟩

theorem lower_count {r : ℝ} (hr : 0 < r) :
    latticeOrigin S - X.ballOrigin ≤ (h (S.part ⊓ X.ball r) 0).toReal - X.dim * log r :=
  ((hS.finite X).lower_lattice_iff _ hS.discrete hS.closed _).mpr ⟨hS,le_rfl⟩ r hr

theorem tendsto_count_sub {T : Subobject X.obj} (hT : LCLattice T) :
    Tendsto (fun r => (h (S.part ⊓ X.ball r) 0).toReal - (h (T.part ⊓ X.ball r) 0).toReal)
      atTop (𝓝 (latticeOrigin S - latticeOrigin T)) := by
  simpa using (hS.tendsto_count X).sub (hT.tendsto_count X)

end LCLattice

end BSD.P3.Vol

end OAI.NumberTheory.BirchSwinnertonDyer
