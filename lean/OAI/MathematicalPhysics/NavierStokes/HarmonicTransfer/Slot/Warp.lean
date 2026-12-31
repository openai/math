module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MatchStatement
public import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Param
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# The final warp of the slot clock

Freeze just shy of the right endpoint, at level `Ex.depth`. This serves
for truncation like Paper II A17; it enables a self-map in the match
without closing the rates under unbounded compression.
-/

open OAI.Analysis AsymptoticField.SeparatedParameters NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace HarmonicTransfer.Slot

open AsymptoticField Match Filter Set
open scoped FastNormed FastCol
variable [Scale] {s t : 𝓡}

private def brake (s : 𝓡) := cstep (3 - 2000 * s)

private theorem brake_regular : Regular brake := by unfold brake; fun_prop

private theorem brake_ni {I} : NearlyInternalOn brake I := brake_regular.ni.mono (subset_univ _)

theorem regular_freeze : Regular freeze := regular_intervalIntegral_right brake_regular 0

theorem hasDerivAt_freeze (s) : HasDerivAt freeze (cstep (3 - 2000 * s)) s :=
  hasDerivAt_intervalIntegral brake_regular.ni 0 s

private theorem sub_freeze (s t) : freeze t - freeze s = intervalIntegral s t brake :=
  (sub_eq_iff_eq_add').mpr (intervalIntegral_add_adjacent brake_ni brake_ni).symm

theorem freeze_mono : Monotone freeze := fun s t h =>
  sub_nonneg.mp ((sub_freeze s t).symm ▸ intervalIntegral_nonneg h brake_ni
    (fun _ _ => cstep_nonneg _))

theorem freeze_id (h : s ≤ 0.001) : freeze s = s := by
  change intervalIntegral 0 s brake = s
  rw [intervalIntegral_congr (g := fun _ => 1) ?_,
    intervalIntegral_const, smul_eq_mul, mul_one, sub_zero]
  intro t ht
  have ht : t ≤ 0.001 := ht.2.trans (max_le (by norm_num) h)
  exact cstep_one_of_one_le (by linarith)

theorem freeze_le (s) : freeze s ≤ s := by
  rcases le_total s 0 with h | h
  · exact (freeze_id (h.trans (by norm_num))).le
  simpa using! intervalIntegral_mono h brake_ni (.const 1) (fun _ _ => cstep_le_one _)

theorem freeze_const (h : 0.0015 ≤ s) : freeze s = freeze 0.0015 := by
  rw [← sub_eq_zero, sub_freeze]
  apply intervalIntegral_eq_zero_of_uIcc
  intro t ht
  have ht := (uIcc_of_le h ▸ ht).1
  exact cstep_zero_of_nonpos (by linarith)

theorem freeze_max (s) : freeze s ≤ 0.0015 := by
  rcases le_total s 0.0015 with h | h
  · exact (freeze_le s).trans h
  · rw [freeze_const h]; exact freeze_le _

section affine
variable (a b d : 𝓡)

/-- Freeze conjugated by affine clock changes of scale `d`. -/
def halt (s : 𝓡) := b + freeze (a + s / d) * d

theorem regular_halt : Regular (halt a b d) :=
  (.add (.const b) (.mul (regular_freeze.after (by simp only [div_eq_mul_inv]; fun_prop)) (.const d)))

theorem hasDerivAt_halt (hd : d ≠ 0) (s) :
    HasDerivAt (halt a b d) (cstep (3 - 2000 * (a + s / d))) s := by
  have hs := ((hasDerivAt_id' s).div_const d).const_add a
  simpa only [one_div, mul_assoc, inv_mul_cancel₀ hd, mul_one] using!
    (((hasDerivAt_freeze _).comp s hs).mul_const d).const_add b

theorem jet_halt (s) (hd : d ≠ 0) {r : ℝ} (hr : r⁻¹ ≤ ‖d‖) :
    PositiveOrderJetBound (steps r) (halt a b d) s (steps r) := by
  refine PositiveOrderJetBound.of_deriv ((regular_halt _ _ _).regAt univ_mem) ?_
    (Eventually.of_forall (hasDerivAt_halt _ _ _ hd)) (fun v hv => (mul_one _).trans_le hv)
  apply JetBound.comp (f := fun s => 3 - 2000 * (a + s / d)) (cjet_cstep _)
  rw [show (fun s => 3 - 2000 * (a + s / d)) = (fun s => (-2000 / d) * s + (3 - 2000 * a)) by
    funext; ring]
  apply PositiveOrderJetBound.scalar_affine _ _ (by simp)
  intro v hv
  change ‖(-2000 / d) * v‖ ≤ 1
  rw [div_mul_eq_mul_div, norm_div, div_le_one (norm_pos_iff.mpr hd), norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by trop [])).trans (le_trans hv hr)

end affine

variable [p : Params]

private theorem warp_halt :
    warp = halt (psi^[Ex.depth] 0) (phi^[Ex.depth] 0) (beat Ex.depth) := by
  funext s
  rw [warp, halt, ← psi_iter_add, zero_add, ← phi_iter_add, zero_add]

theorem regular_warp : Regular warp := warp_halt ▸ regular_halt _ _ _

theorem deriv_warp_le (s) : ‖deriv warp s‖ ≤ 1 := by
  rw [warp_halt, (hasDerivAt_halt _ _ _ (beat_pos _).ne' _).deriv]
  exact (cjet_cstep _).norm

theorem warp_mono : Monotone warp :=
  (phi_mono.iterate _).comp (freeze_mono.comp (psi_mono.iterate _))

theorem warp_le (s) : warp s ≤ s := phi_iter_le.mpr (freeze_le _)

theorem warp_max (s) : warp s ≤ phi^[Ex.depth] 0.0015 :=
  phi_mono.iterate _ (freeze_max _)

theorem warp_lt_last (s) : warp s < last := by
  apply (warp_max s).trans_lt
  rw [phi_iter_lt, psi_iter_last]
  exact lt_trans (by norm_num) one_lt_last

theorem warp_collar (s) : warp s ∈ collar :=
  le_mem_collar (warp_lt_last s).le

theorem warp_id (h : s ≤ phi^[Ex.depth] 0.001) : warp s = s := by
  rw [warp, freeze_id (psi_iter_le.mpr h), phi_psi_iter]

theorem warp_through (h : s ≤ phi^[Ex.depth] 0) : warp s = s :=
  warp_id (h.trans (phi_mono.iterate _ (by norm_num)))

theorem one_le_depth_zero : 1 ≤ phi^[Ex.depth] 0 := by
  simpa using phi_iter_mono last_pos.le (show 1 ≤ Ex.depth from Params.K_pos _ _)

theorem warp_onset : warp onset = onset :=
  warp_through (onset_lt_one.le.trans one_le_depth_zero)

theorem warp_near (h : s ≤ last) : ‖s - warp s‖ ≤ ‖beat Ex.depth‖ := by
  rcases le_total s (phi^[Ex.depth] 0) with hs | hs
  · rw [warp_through hs, sub_self, norm_zero]
    exact norm_nonneg _
  have h0 := (warp_through le_rfl).symm.trans_le (warp_mono hs)
  apply (AsymptoticField.norm_mono (sub_nonneg.mpr (warp_le s)) (sub_le_sub h h0)).trans
  rw [norm_sub_rev, norm_phi_iter_sub_last, zero_sub, norm_neg, norm_last, one_mul]

variable [FarApart]

theorem warp_tiny (h : s ≤ last) : scalePowerNorm 12 * ‖s - warp s‖ ≤ warpError := by
  apply (mul_le_mul_of_nonneg_left (warp_near h) (Real.exp_pos _).le).trans
  rw [norm_beat_exp]
  trop []

/-!
## Warping before compression

After kick we want to compress histories at the rapid rate,
landing also at the rapid rate. Warping first allows us to read
those histories at depth one less: the last envelope step
is not yet active in the warp's range.
-/

/-- Remaining depth for readouts subject to one more compression. -/
def inner := envelope (Ex.depth - 1)

theorem inner_pos (s) : 0 < inner s := envelope_pos _ _

theorem inner_mono : Monotone inner := envelope_mono _

theorem rhoS_le_inner (s) : rhoS s ≤ inner s := rhoS_le_envelope _ _

omit [Scale] [FarApart] in
private theorem depth : Ex.depth - 1 + 1 = Ex.depth :=
  Nat.sub_add_cancel (Params.K_pos _ _)

omit [FarApart] in
theorem rapid_inner (h : kick < s) : rapid s = ‖Nscl‖ ^ 2 * inner (psi s) := by
  unfold rapid
  rw [← depth]
  exact envelope_after _ h

omit [FarApart] in
theorem envelope_shorter {m} (h : s ≤ phi^[m] kick) :
    envelope (m + 1) s = envelope m s := by
  induction m generalizing s with
  | zero => rw [envelope_before _ h, envelope_zero]
  | succ m ih =>
    rcases le_or_gt s kick with hs | hs
    · rw [envelope_before _ hs, envelope_before _ hs]
    rw [Function.iterate_succ_apply', ← psi_le] at h
    rw [envelope_after _ hs, ih h, envelope_after _ hs]

theorem inner_warp (s) : rapid (warp s) = inner (warp s) := by
  have h : warp s ≤ phi^[Ex.depth] onset :=
    (warp_max s).trans (phi_mono.iterate _
      ((show (0.0015 : 𝓡) ≤ 0.99 by norm_num).trans onset_lower.le))
  rw [← depth] at h
  unfold rapid
  rw [← depth]
  exact envelope_shorter h

theorem rapid_warp_le (s) : rapid (warp s) ≤ inner s := by
  rw [inner_warp]
  exact inner_mono (warp_le _)

theorem beat_inv_le_inner (h : phi^[Ex.depth] 0 ≤ s) : ‖beat Ex.depth‖⁻¹ ≤ inner s := by
  refine le_trans ?_ (inner_mono h)
  rw [← depth, Function.iterate_succ_apply, phi_zero, norm_beat_succ, inv_div, inner]
  have eq := envelope_iter_phi 0 (Ex.depth - 1) onset_lt_one
  rw [Nat.zero_add, envelope_zero, rhoS_late le_rfl] at eq
  rw [eq]
  exact div_le_div_of_nonneg_right (by trop []) (norm_nonneg _)

theorem jet_warp {r} (h : inner s ≤ r) :
    PositiveOrderJetBound (steps r) warp s (steps r) := by
  rcases lt_or_ge s (phi^[Ex.depth] 0) with hs | hs
  · exact (PositiveOrderJetBound.id_box _ (inv_pos.mpr ((inner_pos s).trans_le h)).le).congr
      ((gt_mem_nhds hs).mono fun _ ht => warp_through ht.le)
  rw [warp_halt]
  exact jet_halt _ _ _ _ (beat_pos _).ne'
    ((inv_le_comm₀ ((inner_pos s).trans_le h) (norm_beat_pos _)).mpr
      ((beat_inv_le_inner hs).trans h))

/-! ## Clock jets -/

section
omit p [FarApart]
variable {u v : ℝ}

theorem regular_phi : Regular phi := by
  unfold phi
  simp only [div_eq_mul_inv]
  fun_prop

theorem regular_psi : Regular psi := by unfold psi; fun_prop

theorem hasDerivAt_phi (s) : HasDerivAt phi (Nscl ^ 2)⁻¹ s := by
  simpa only [one_div] using! (((hasDerivAt_id' s).div_const (Nscl ^ 2)).const_add 1)

theorem hasDerivAt_psi (s) : HasDerivAt psi (Nscl ^ 2) s := by
  simpa only [one_mul] using! (((hasDerivAt_id' s).sub_const 1).mul_const (Nscl ^ 2))

theorem continuous_phi : Continuous phi :=
  continuous_iff_continuousAt.mpr fun _ => (hasDerivAt_phi _).continuousAt

theorem steps_sub (hu : 0 < u) (h : u ≤ v) : steps v ⊆ steps u :=
  fun _ hw => le_trans hw (inv_anti₀ hu h)

theorem jet_affine {c : 𝓡} (b : 𝓡) (hu : 0 < u) (hv : 0 < v) (h : ‖c‖ * v ≤ u) :
    PositiveOrderJetBound (steps u) (fun t => c * t + b) s (steps v) := by
  apply PositiveOrderJetBound.scalar_affine _ _ (norm_zero.trans_le (inv_pos.mpr hv).le)
  intro w hw
  change ‖c * w‖ ≤ v⁻¹
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left hw (norm_nonneg c)).trans
    ((mul_inv_le_iff₀ hu).mpr ((le_inv_mul_iff₀ hv).mpr (by rwa [mul_comm])))

theorem jet_phi (hu : 0 < u) (hv : 0 < v) (h : v ≤ ‖Nscl‖ ^ 2 * u) :
    PositiveOrderJetBound (steps u) phi s (steps v) := by
  rw [show phi = fun t => (Nscl ^ 2)⁻¹ * t + 1 by funext; unfold phi; ring]
  apply jet_affine _ hu hv
  rwa [norm_inv, norm_pow, inv_mul_le_iff₀ (by trop [])]

theorem jet_psi (hu : 0 < u) (hv : 0 < v) (h : ‖Nscl‖ ^ 2 * v ≤ u) :
    PositiveOrderJetBound (steps u) psi s (steps v) := by
  rw [show psi = fun t => Nscl ^ 2 * t + -(Nscl ^ 2) by funext; unfold psi; ring]
  exact jet_affine _ hu hv (by rwa [norm_pow])

end

theorem jet_phi_rapid (h : onset ≤ s) :
    PositiveOrderJetBound (steps (rapid s)) phi s (steps (rapid (phi s))) :=
  jet_phi (rapid_pos _) (rapid_pos _) (rapid_phi_le h)

theorem jet_psi_inner (h : kick < s) :
    PositiveOrderJetBound (steps (rapid s)) psi s (steps (inner (psi s))) :=
  jet_psi (rapid_pos _) (inner_pos _) (rapid_inner h).ge

theorem jet_psi_emit (h : 1 ≤ s) :
    PositiveOrderJetBound (steps (rapid s)) psi s (steps emitRate) :=
  jet_psi (rapid_pos _) (Real.exp_pos _)
    (le_trans (by rw [rhoS_late h]; trop []) (rhoS_le_rapid s))

end HarmonicTransfer.Slot

end

end OAI.MathematicalPhysics.NavierStokes
