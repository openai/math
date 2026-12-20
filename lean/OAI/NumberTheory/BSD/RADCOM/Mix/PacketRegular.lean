module
public import OAI.NumberTheory.BSD.RADCOM.Mix.PacketLength
import OAI.NumberTheory.BSD.RADCOM.Mix.Variation
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.ShiftSat
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Visible
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.IntervalIntegral
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Generic

/-!
# regularity at arbitrary depths
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.Mix
open Sheet OAI.NumberTheory.HeckeWeil.AR LitMult Filter Topology

variable {a : ℕ} {b : Frame a} {Q : HMat ℕ} {v : QRow ℕ}
variable [Arithmetic] {T : Tower} {W : Coh} (M : Mix T W a)
  [W.Zonal] [M.Action] [M.Transfer] [M.Energy] (P : T.E.dyadic) {r : ℝ}

lemma len_packet' (hq : b.OK Q) (hv : b.Row v) :
    len (M.packet b Q v P r) = b.mass Q v (max r 0) := by
  rw [← M.len_packet P hq hv (le_max_right _ _)]
  rcases le_total 0 r with h|h
  · rw [max_eq_left h]
  · rw [max_eq_right h, M.packet_nonpos P hv hq h, M.packet_nonpos P hv hq le_rfl]

omit [Arithmetic] in
private lemma continuous_anti {C : Sheet} [C.Length]
    {f : ℝ → C.Cut} (ha : Antitone f) (hc : Continuous (fun t => len (f t))) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  have k := tendsto_iff_dist_tendsto_zero.mp (hc.tendsto x)
  refine tendsto_iff_dist_tendsto_zero.mpr (k.congr (fun y => ?_))
  have h (U V : C.Cut) (l : V ≤ U) : dist (len U) (len V) = dist U V := by
    rw [dist_comm U, Cut.dist_eq, d1_of_le l, Real.dist_eq, abs_of_nonneg
      (sub_nonneg.mpr (len_mono l))]
  rcases le_total y x with h'|h'
  · exact h _ _ (ha h')
  · rw [dist_comm, h _ _ (ha h'), dist_comm]

lemma continuous_packet (hq : b.OK Q) (hv : b.Row v) :
    Continuous (M.packet b Q v P) := by
  apply continuous_anti (M.packet_anti ..)
  simp_rw [M.len_packet' P hq hv]
  fun_prop

lemma rat_deg (hv : b.Row v) {s t : ℚ} (ht : 0 ≤ t)
    (hle : t ≤ s) (hs : b.Fits Q (s • v.sq)) :
    W.Reg (M.obj b Q) (M.packet b Q v P t) ∧
    (b.energy (Q - s • v.sq) - t * wallCost T.E) * len (M.packet b Q v P t) ≤
      W.deg (M.obj b Q) (M.packet b Q v P t) := by
  have hf := hs.wall_mono hv hle
  have hle' := hs.sub.energy_mono hf.sub (sub_le_sub_left
    (smul_le_smul_of_nonneg_right hle v.sq_nonneg) _)
  rw [M.packet_rat P hv ht hf]
  have i := M.integral hf (hv.good P ht)
  have m := M.wall_mono P hv ht hf
  unfold wallMult at m ⊢
  have r := i.reg_map i.left.reg_full
  rw [Arr.map_full i.on.src, Coh.Place.reg_shift] at r
  refine ⟨r, ?_⟩
  have l := i.le_deg_map m i.left.reg_full
  rw [Arr.map_full i.on.src, (W.place none).deg_shift _ r, W.place_weight, one_mul, W.deg_full, (M.semi hf.sub).eq, ← W.rk_eta,
    ← i.on.src, ← m.len_eq, ← Arr.len_im] at l
  rw [sub_mul, sub_le_iff_le_add]
  exact (mul_le_mul_of_nonneg_right hle' (Cut.len_nonneg _)).trans l

lemma reg_packet (hq : b.OK Q) (hv : b.Row v) :
    W.Reg (M.obj b Q) (M.packet b Q v P r) := by
  rcases le_total r 0 with h|h
  · rw [M.packet_nonpos P hv hq h]; exact (M.semi hq).bundle.reg_full
  by_cases hr : ¬ 0 < b.mass Q v r
  · rw [M.packet_bot P hq hv hr]; exact (M.semi hq).bundle.reg_bot
  obtain ⟨s,hrs,hs⟩ := exists_right_rat (Frame.continuous_mass.continuousAt.eventually
    (eventually_gt_nhds (not_not.mp hr)))
  let f := fun t => (M.packet b Q v P t,
    (b.energy (Q - s • v.sq) - t * wallCost T.E) * len (M.packet b Q v P t))
  have c := M.continuous_packet P hq hv
  have fc : Continuous f := c.prodMk ((by fun_prop :
    Continuous (fun t => b.energy (Q - s • v.sq) - t * wallCost T.E)).mul
      (continuous_len.comp c))
  by_contra n
  obtain ⟨t,hrt,hts,nt⟩ := exists_right_rat ((eventually_lt_nhds hrs).and
    (((W.isClosed_deg _).preimage fc).isOpen_compl.eventually_mem
      (x := r) (fun j => n j.1)))
  exact nt (M.rat_deg P hv (by exact_mod_cast h.trans hrt.le)
    (by exact_mod_cast hts.le) ((hq.fits_iff_mass hv).mpr hs))

lemma regular_dualPacket [BackAPI] (hq : b.OK Q) (hv : b.Row v) :
    W.Regular (M.obj b Q) (M.dualPacket b Q v P r) :=
  (M.reg_packet P hq hv).regular_perp

end OAI.NumberTheory.BSD.RADCOM.Mix
