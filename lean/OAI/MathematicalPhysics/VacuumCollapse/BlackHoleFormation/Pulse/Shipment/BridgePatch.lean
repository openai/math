module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Handoff.Cover
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment.BridgeReflection
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Physical.Splice.Splice

/-!
# Patching the Ferry metrics
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching
open Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-!
## The domains for past and future clocks and the compact AP metric
-/

section
open Kerr Handoff Ferry

variable {z : V 4} {A : ℝ}

/-- Positive-depth part done directly in the compact AP slab. -/
def cold (A : ℝ) := {z ∈ strip | z 0 < 5.25*A ∧ cTime z < 0.0001}

/-- v > .02 part in range of handoff. -/
def pool := {z ∈ strip | 0.02 < z 0 ∧ cTime z < 0.0001}

lemma thin (h : z ∈ strip) : x z < 2 := h.2.trans six_two

lemma narrow (h : z ∈ strip) : x z ∈ Ioo 0 0.62 := ⟨h.1, h.2.trans (by norm_num)⟩

lemma strip_eventually (h : x z = 0) : ∀ᶠ y in 𝓝 z, 0 < x y → y ∈ strip :=
  (continuous_x.continuousAt.eventually (eventually_lt_nhds
    (show x z < 0.6 by rw [h]; norm_num))).mono fun _ h hx => ⟨hx, h⟩

lemma shift_min (h : z ∈ strip) : 0.9 < vShift (x z) := by
  linarith only [vShift_ge h.1, h.2]

lemma shift_lim (h : x z = 0) : Tendsto (vShift ∘ x) (𝓝[strip] z) atTop :=
  tendsto_vShift.comp (tendsto_nhdsWithin_iff.mpr
    ⟨h ▸ continuous_x.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
      (eventually_mem_nhdsWithin).mono fun _ h => h.1⟩)

lemma early_lim (h : x z = 0) : Tendsto cTime (𝓝[strip] z) atBot :=
  (cont_time.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add_atBot
    (tendsto_neg_atTop_atBot.comp (shift_lim h))

lemma late_lim (h : x z = 0) : Tendsto advanced (𝓝[strip] z) atTop :=
  (cont_time.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).add_atTop (shift_lim h)

lemma early_cont (h : z ∈ strip) : ContinuousAt cTime z :=
  cont_time.continuousAt.sub
    ((contDiffAt_vShift h.1).continuousAt.comp continuous_x.continuousAt)

lemma cold_open (A) : IsOpen (cold A) :=
  isOpen_iff_mem_nhds.mpr fun _ h =>
    inter_mem (open_strip.mem_nhds h.1)
      (inter_mem (cont_time.continuousAt (gt_mem_nhds h.2.1))
        (early_cont h.1 (gt_mem_nhds h.2.2)))

lemma cold_strip (hA : 2 ≤ A) (hx : z ∈ strip)
    (hv : z 0 ≤ 5.2*A) (ht : cTime z ≤ 0) :
    z ∈ cold A :=
  ⟨hx, hv.trans_lt (by linarith only [hA]), ht.trans_lt (by norm_num)⟩

lemma cold_face (hA : 2 ≤ A) (hx : x z = 0) (hv : z 0 ≤ 5.2*A) :
    ∀ᶠ y in 𝓝 z, 0 < x y → y ∈ cold A := by
  have h : z 0 < 5.25*A := hv.trans_lt (by linarith only [hA])
  filter_upwards [strip_eventually hx, cont_time.continuousAt (gt_mem_nhds h),
    eventually_nhdsWithin_iff.mp ((early_lim hx).eventually (eventually_lt_atBot 0.0001))]
    with y hs hv ht
  exact fun hy => ⟨hs hy, hv, ht (hs hy)⟩

lemma far_pos (hA : 2 ≤ A) {v : ℝ} (hv : 5.2*A < v) : 0.02 < v := by
  linarith only [hA, hv]

lemma pool_face (hA : 2 ≤ A) (hx : x z = 0) (hv : 5.2*A < z 0) :
    ∀ᶠ y in 𝓝 z, 5.2*A < y 0 ∧
      (0 < x y → y ∈ pool ∧ seam (4*A) y ≤ 1) := by
  have hs : Continuous (seam (4*A)) :=
    (cont_time.sub continuous_const).mul continuous_x
  have h : seam (4*A) z < 1 := by rw [seam, hx, mul_zero]; exact zero_lt_one
  filter_upwards [strip_eventually hx, cont_time.continuousAt (lt_mem_nhds hv),
    eventually_nhdsWithin_iff.mp ((early_lim hx).eventually (eventually_lt_atBot 0.0001)),
    hs.continuousAt (ge_mem_nhds h)] with y hs hv ht he
  exact ⟨hv, fun hy => ⟨⟨hs hy, far_pos hA hv, ht (hs hy)⟩, he⟩⟩

lemma strip_advanced (a : V 3) (h : z ∈ strip) : advanced (radInv a z) = z 0 := by
  rw [advanced, x_radInv a (thin h), radInv_time, sub_add_cancel]

lemma pool_zone (a : V 3) (h : z ∈ pool) : radInv a z ∈ zone 0.0001 :=
  ⟨h.2.2, x_radInv a (thin h.1) ▸ narrow h.1, h.2.1.trans_eq (strip_advanced a h.1).symm⟩

lemma splitF (hA : GoodSize A) (hx : 0 < x z) (ht : z 0 < 0.0001)
    (hs : 1 ≤ p A z * x z) :
    7*A < advanced z ∧ (4*A-z 0)*x z < 2 := by
  obtain ⟨-, hv, hx, -⟩ := hA.split (ht.trans (by norm_num)) hx (le_trans (by norm_num) hs)
  unfold p at hv
  exact ⟨by linarith only [hv], hx.trans (by norm_num)⟩

lemma split_future {a : V 3} (hA : GoodSize A) (hx : z ∈ strip) (ht : z 0 ≤ 0)
    (hs : 1 ≤ seam (4*A) (radial a z)) :
    z ∈ zone 0.0001 ∧ (4*A-z 0)*x z < 2 := by
  rw [seam, x_radial a (thin hx)] at hs
  have ht : z 0 < 0.0001 := ht.trans_lt (by norm_num)
  obtain ⟨hv, hx'⟩ := splitF hA hx.1 ht hs
  exact ⟨⟨ht, narrow hx, lt_trans (by linarith only [hA.large]) hv⟩, hx'⟩

lemma splitP (hA : GoodSize A) (hx : z ∈ strip) (ht : cTime z < 0.0001)
    (hs : 1 ≤ seam (4*A) z) : 5.25*A < z 0 := by
  have he := strip_advanced 0 hx
  have ex := x_radInv 0 (thin hx)
  have h := (splitF (z := radInv 0 z) hA (ex.symm ▸ hx.1) ht (by
    rw [p, he, ex]; exact hs)).1.trans_eq he
  linarith only [h, hA.large]

lemma seam_face (A : ℝ) (a : V 3) (hx : x z = 0) :
    ∀ᶠ y in 𝓝[strip] z, 1 < seam (4*A) (radial a y) := by
  have h : strip ⊆ {y | 0 < x y} := fun _ h => h.1
  filter_upwards [((seam_tendsto A hx).mono_left (nhdsWithin_mono z h)).eventually
    (eventually_gt_nhds (by norm_num : (1:ℝ)<2)), self_mem_nhdsWithin] with y he hy
  rw [seam, x_radial a (thin hy)]
  exact he

end

/-!
## Patching the compact formula and the spliced metric

Here we define the metrics. First patch on the positive depth strip
(P). The spliced metric lives in F, so this patching uses pullback.
At the minus end (zero depth in P), use our reflection procedure.
In F keep the spliced metric, except at positive depth where v is
very early; there just use the P chart's metric.
-/

open scoped VacuumCollapse.Extensions.Matrix
open Kerr Ferry AP AP.Scri Handoff Physical
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed
sb_fix_matrix

section
variable (s : Shipment) (p : Param) (h : Lor (flat 4))

open Classical in
def raw : Lor (flat 4) :=
  ⟨fun z => if z ∈ cold s.A then (oriented (s.skin p)).cone z
    else (Splice.incoming s.spin h).cone z⟩

def pp := finish (s.raw p h)

def ff : Lor (flat 4) :=
  ⟨fun z => if x z ≤ 0 ∨ 0.02 < advanced z then h.cone z
    else ((s.pp p h).pullback (flat 4) (radial s.spin)).cone z⟩

/-- Context for building these metrics. -/
structure Hook (K : ℝ) (g : V 4 → Mat 4 4) (d : Backdrop) : Prop where
  gs : s.Good
  big : GoodSize s.A
  param : p ∈ params
  matched : Matches s.A 0.02 s.spin g (s.c p)
  spliced : Splice.Output K s.A s.spin g d h

variable {z : V 4}

lemma pp_pos (hz : 0 < x z) : (s.pp p h).cone z = (s.raw p h).cone z :=
  finish_pos _ hz

lemma raw_cold (hz : z ∈ cold s.A) :
    (s.raw p h).cone z = (oriented (s.skin p)).cone z := ite_eq_left hz

lemma pp_cold (hz : z ∈ cold s.A) :
    (s.pp p h).cone z = (oriented (s.skin p)).cone z :=
  (s.pp_pos p h hz.1.1).trans (s.raw_cold p h hz)

lemma cold_near (hz : z ∈ cold s.A) :
    (s.pp p h).cone =ᶠ[𝓝 z] (oriented (s.skin p)).cone :=
  eventually_of_mem ((cold_open _).mem_nhds hz) fun _ => s.pp_cold p h

lemma ff_at (hz : x z ≤ 0 ∨ 0.02 < advanced z) :
    (s.ff p h).cone z = h.cone z := ite_eq_left hz

lemma ff_open (hx : 0 < x z) (hz : 0.02 < advanced z) :
    (s.ff p h).cone =ᶠ[𝓝 z] h.cone := by
  have hc : ContinuousAt advanced z :=
    cont_time.continuousAt.add
      ((contDiffAt_vShift hx).continuousAt.comp continuous_x.continuousAt)
  exact (hc.eventually (eventually_gt_nhds hz)).mono fun _ hy => s.ff_at p h (.inr hy)

lemma ff_late (hz : x z = 0 ∨ z ∈ deck) : (s.ff p h).cone =ᶠ[𝓝 z] h.cone := by
  by_cases ex : x z = 0
  · filter_upwards [strip_eventually ex, eventually_nhdsWithin_iff.mp
      ((late_lim ex).eventually (eventually_gt_atTop 0.02))] with y hx hv
    exact s.ff_at p h (or_iff_not_imp_left.mpr fun he => hv (hx (not_le.mp he)))
  · have hd := hz.resolve_left ex
    have hx : z ∈ strip := ⟨hd.2.1.lt_of_ne (Ne.symm ex), deck_lt hd⟩
    refine s.ff_open p h hx.1 ?_
    unfold advanced
    linarith only [hd.1, shift_min hx]

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Shipment
