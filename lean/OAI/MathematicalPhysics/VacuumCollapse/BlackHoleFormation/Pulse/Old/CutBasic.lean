module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Slab
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Cut geometry
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {p : V 4} {n : V 3} {w v : ℝ} {k : ℕ∞ω}

@[simp] lemma ap_time : ap v w n 0 = v := rfl

@[simp] lemma ap_WN (p : V 4) : ap (p 0) (W p) (N p) = p := by
  simp [ap, W, N]

lemma W_lt : W p < 2 ↔ sp p ≠ 0 :=
  (sub_lt_self_iff _).trans rad_pos_iff

lemma rad_N (hp : W p < 2) : rad (N p) = 1 :=
  rad_dir (W_lt.mp hp)

lemma W_ap (v : ℝ) (hw : w < 2) (hn : rad n = 1) :
    W (ap v w n) = w := by
  rw [W, ap, sp_tx, rad_smul, abs_of_pos (sub_pos.mpr hw), hn, mul_one, sub_sub_cancel]

lemma N_ap (v : ℝ) (hw : w < 2) (hn : rad n = 1) :
    N (ap v w n) = n := by
  rw [N, ap, sp_tx, dir_smul (sub_pos.mpr hw), dir_eq hn]

lemma continuous_W : Continuous W :=
  continuous_const.sub (continuous_rad.comp continuous_sp)

lemma cd_W (hp : W p < 2) : ContDiffAt ℝ k W p :=
  contDiffAt_const.sub ((contDiffAt_rad (W_lt.mp hp)).comp p contDiff_sp.contDiffAt)

lemma cd_N (hp : W p < 2) : ContDiffAt ℝ k N p :=
  (contDiffAt_dir (W_lt.mp hp)).comp p contDiff_sp.contDiffAt

lemma cd_inward (hp : W p < 2) : ContDiffAt ℝ k inward p :=
  contDiffAt_const.tx (cd_N hp).neg

lemma cd_ap : ContDiff ℝ k (fun z : ℝ × ℝ × V 3 => ap z.1 z.2.1 z.2.2) :=
  contDiff_fst.tx ((contDiff_const.sub contDiff_snd.fst).smul contDiff_snd.snd)

lemma continuous_ap : Continuous (fun z : ℝ × ℝ × V 3 => ap z.1 z.2.1 z.2.2) :=
  (cd_ap (k := 0)).continuous

lemma ap_hasDerivAt (v : ℝ) (hw : w < 2) (hn : rad n = 1) :
    HasDerivAt (fun r => ap v r n) (inward (ap v w n)) w := by
  rw [inward, N_ap _ hw hn]
  exact (hasDerivAt_const w v).tx (by simpa using
    ((hasDerivAt_id' w).const_sub 2).smul_const n)

namespace Cut
variable {c : Cut} (h : c.Regular k)

lemma mem_cut : p ∈ c.cut ↔ p 0 = c.v ∧ W p < 2 ∧ W p ∈ Icc 0 (c.edge (N p)) := Iff.rfl

include h

namespace Regular

lemma ap_cut (hn : rad n = 1) (hw : w ∈ Icc 0 (c.edge n)) : ap c.v w n ∈ c.cut := by
  have hl := hw.2.trans_lt (h.bounds hn).2.2
  rwa [mem_cut, W_ap _ hl hn, N_ap _ hl hn, and_iff_right ap_time, and_iff_right hl]

lemma ap_lo (hn : rad n = 1) (hw : w ∈ Icc 0 (c.seam n)) : ap c.v w n ∈ c.lo := by
  have he := hw.2.trans_lt (h.bounds hn).2.1
  have hl := he.trans (h.bounds hn).2.2
  refine ⟨h.ap_cut hn ⟨hw.1, he.le⟩, ?_⟩
  rw [W_ap _ hl hn, N_ap _ hl hn]
  exact hw.2

lemma ap_hi (hn : rad n = 1) (hw : w ∈ Icc (c.seam n) (c.edge n)) :
    ap c.v w n ∈ c.hi := by
  have hl := hw.2.trans_lt (h.bounds hn).2.2
  refine ⟨h.ap_cut hn ⟨(h.bounds hn).1.le.trans hw.1, hw.2⟩, ?_⟩
  rw [W_ap _ hl hn, N_ap _ hl hn]
  exact hw.1

lemma seam_lt (hn : rad n = 1) : c.seam n < 2 :=
  (h.bounds hn).2.1.trans (h.bounds hn).2.2

end Regular
end Cut

lemma compact_of_local {X : Type*} [TopologicalSpace X] [T2Space X] {K : Set X} (hK : IsCompact K)
    (P : X → Prop) (hp : ∀ x ∈ K, ¬P x → ∀ᶠ y in 𝓝 x, ¬P y) :
    IsCompact {x ∈ K | P x} := by
  refine hK.of_isClosed_subset (isClosed_iff_frequently.mpr ?_) fun _ h => h.1
  intro x hx
  have hk := isClosed_iff_frequently.mp hK.isClosed x (hx.mono fun _ h => h.1)
  exact ⟨hk, by_contra fun hn => hx ((hp x hk hn).mono fun _ h h' => h h'.2)⟩

namespace Cut.Regular
variable {c : Cut} (h : c.Regular k)
include h

lemma compact : IsCompact c.cut := by
  let K := Icc (0 : ℝ) 2 ×ˢ {n : V 3 | rad n = 1}
  have hc : IsCompact K := isCompact_Icc.prod (isCompact_rad_eq 1)
  have hcc := compact_of_local hc (fun z => z.1 ≤ c.edge z.2) fun z hz hn =>
    (((h.edge_cd hz.2).continuousAt.comp continuous_snd.continuousAt).eventually_lt
      continuous_fst.continuousAt (not_le.mp hn)).mono fun _ h => h.not_ge

  have he : (fun z : ℝ × V 3 => ap c.v z.1 z.2) '' {z ∈ K | z.1 ≤ c.edge z.2} = c.cut := by
    ext p
    constructor
    · rintro ⟨⟨w, n⟩, ⟨⟨hw, hn⟩, hw'⟩, rfl⟩
      exact h.ap_cut hn ⟨hw.1, hw'⟩
    · rintro ⟨e, lt, hw⟩
      exact ⟨(W p, N p), ⟨⟨⟨hw.1, lt.le⟩, rad_N lt⟩, hw.2⟩,
        by simpa only [e] using ap_WN p⟩
  rw [← he]
  exact hcc.image (continuous_ap.comp (continuous_const.prodMk continuous_id))

lemma compact_lo : IsCompact c.lo :=
  compact_of_local h.compact _ fun _ hp hn =>
    (((h.seam_cd (rad_N hp.2.1)).continuousAt.comp
        ((cd_N (k := 0) hp.2.1).continuousAt)).eventually_lt
      continuous_W.continuousAt (not_le.mp hn)).mono fun _ h => h.not_ge

lemma compact_hi : IsCompact c.hi :=
  compact_of_local h.compact _ fun _ hp hn =>
    (continuous_W.continuousAt.eventually_lt ((h.seam_cd (rad_N hp.2.1)).continuousAt.comp
        ((cd_N (k := 0) hp.2.1).continuousAt)) (not_le.mp hn)).mono fun _ h => h.not_ge

end Cut.Regular

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old
