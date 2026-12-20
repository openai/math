module
public import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Tuning
import OAI.NumberTheory.BSD.RADCOM.Mix.TensorPackets
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.TenCut
import OAI.NumberTheory.BSD.RADCOM.Cat.Back.API
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Grating

/-!
# Landing in a wall packet

Kernel test to combine the interference and post targets.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Detect.Device
open Mix Sheet OAI.NumberTheory.ShaFiniteness

variable {a : ℕ} (d : Device a)
variable {E : Curve}

def bar : Step E := ⟨d.wall, 0, d.depth⟩
def dummy : Step E := ⟨d.z, 0, 1⟩

theorem bar_valid : (d.bar (E := E)).Valid d.hall.mark := Step.valid d.wall_row d.depth_pos
theorem dummy_valid : (d.dummy (E := E)).Valid d.last.fr.mark := Step.valid d.last.row one_pos

abbrev Grid (E : Curve) := d.p.Labels (E.grid d.p.D)
abbrev Ix := Option (Option (Fin d.p.d))

section

variable (r : d.Grid E)

def site := E.stageLabel d.p (d.p.dotE d.e r)

abbrev mid := d.o.finalStep (d.site r)

def finger (i : Fin d.p.d) : Step E :=
  ⟨d.x i, E.stageLabel d.p (r i), thin d.p⟩

def track : d.Ix → Step E
  | none => d.dummy
  | some none => d.mid r
  | some (some i) => d.finger r i

theorem finger_valid (i) : (d.finger r i).Valid (d.k i).fr.mark :=
  Step.valid (d.k i).row (div_pos d.A_pos (pow_pos (Nat.cast_pos.mpr d.p.D_pos) _))

theorem mid_in : (d.mid r).Valid d.bed.mark :=
  d.ok.final_step.mono d.y_le.1

theorem finger_in (i) : (d.finger r i).Valid d.fr.mark :=
  (d.finger_valid r i).mono (d.k_le i).1

theorem track_valid : ∀ j, (d.track r j).Valid d.hall.mark
  | none => d.dummy_valid.mono d.last_le.1
  | some none => (d.mid_in r).mono d.bed_le.1
  | some (some i) => (d.finger_in r i).mono (d.fr_le.trans d.bed_le).1

theorem track_fits : d.hall.Fits d.initial (∑ j, (d.track r j).dec) := by
  have wing : d.fr.Fits (rays d.k d.t d.A) (∑ i, (d.finger r i).dec) :=
    Frame.Fits.sum (fun i _ => ((d.k i).ok_ray _ d.A_pos).fits d.size.depth) d.pair
  rw [Fintype.sum_option, Fintype.sum_option, add_comm]
  exact ((d.ok.final_fits d.ok.g_lt_b).add wing d.sep).add (d.dummy_ok.fits d.w_gt) d.sep'

theorem hit : d.bar.Hit (d.track r) where
  comb := by
    refine ⟨fun j => j.elim 1 (fun i => i.elim 1 d.n), ?_, ?_⟩
    · simp only [Fintype.sum_option, Option.elim, one_smul]
      rfl
    · simp only [Fintype.sum_option, Option.elim, one_smul, track,
        mid, Optics.finalStep, site, finger, dummy, bar, n, Param.dotE, map_sum,
        map_zsmul, Finset.smul_sum, mul_smul, neg_add_cancel, zero_add]
  thick := by
    rw [Fintype.sum_option, Fintype.sum_option]
    change 1 + (d.o.r + ∑ _ : Fin d.p.d, thin d.p) ≤ ρ*d.o.ω
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith [d.size.total, d.ok.ω_le]

private def axis : d.Ix → ℕ
  | none => d.last.z
  | some none => yIx
  | some (some i) => (d.k i).z

private theorem distinct : Pairwise (fun i j => d.axis i ≠ d.axis j) := by
  rintro (_|(_|i)) (_|(_|j)) h
  · exact (h rfl).elim
  · exact (y_ne _).symm
  · exact (d.apart j).z
  · exact y_ne _
  · exact (h rfl).elim
  · exact y_ne _
  · exact (d.apart i).z.symm
  · exact (y_ne _).symm
  · exact (d.spread (fun e : i = j => h (by rw [e]))).z

private theorem v_axis (i) :
    ∃ n : ℤ, n ≠ 0 ∧ (d.track r i).v = n • QMat.unitRow (d.axis i) := by
  rcases i with (_|(_|i))
  · exact ⟨1, one_ne_zero, (one_smul ..).symm⟩
  · exact ⟨_, d.o.m_pos.ne', rfl⟩
  · exact ⟨1, one_ne_zero, (one_smul ..).symm⟩

theorem independent : Step.Independent (d.track r) := by
  intro i
  refine ⟨QMat.unitCol (d.axis i), probe_unit ?_, ?_, ?_⟩
  · rcases i with (_|(_|i))
    · exact d.last.color_z
    · exact y_color
    · exact (d.k i).color_z
  · obtain ⟨n,hn,e⟩ := d.v_axis r i
    rw [e, z_mul, QMat.unitRow_mul_unitCol_self]
    exact z_ne hn Optics.one_cell_ne
  · intro j h
    obtain ⟨n,_,e⟩ := d.v_axis r j
    rw [e, z_mul, QMat.unitRow_mul_unitCol, ite_eq_right (d.distinct h), smul_zero]

end

variable {T : Tower} {W : Coh} (M : Mix T W a)

abbrev Z := M.stageZ d.p d.k d.t
abbrev base := M.obj d.bed (d.o.foot + rays d.k d.t d.A)
abbrev target := d.o.target M d.p (d.Z M) d.e

abbrev band (r : d.Grid T.E) :=
  d.o.pocket M (d.site r) * (d.Z M).part r

abbrev extra := d.dummy.packet M d.last.fr (d.w • d.last.ray 0)

variable [T.CoreBridge] [W.Coords] [M.Core]

theorem base_eq : d.base M = d.o.Y M * (d.Z M).E := by
  rw [base, bed, fr, M.obj_add d.sep d.ok.foot_ok d.wing_ok,
    M.obj_rays d.t d.spread d.A_pos]
  rfl

theorem initial_eq :
    M.obj d.hall d.initial = d.base M * M.host 0 d.last d.w :=
  M.obj_add d.sep' d.base_ok d.dummy_ok.ok

variable [T.Laws] [M.Energy] [M.Transfer] [PacketAPI] [BackAPI]
variable (r : d.Grid T.E)

theorem part_finger (i) : (d.Z M).part r ≤
    (d.finger r i).packet M d.fr (rays d.k d.t d.A) := by
  change _ ≤ M.bpacket (frames d.k) _ (d.k i).z (T.E.stageLabel d.p (r i)) (thin d.p)
  rw [thin, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_natCast,
    M.packets.bpacket_rays d.spread d.t d.A_pos]
  refine Finset.ten_le_ten fun j _ => ?_
  dsimp
  split
  · rename_i h
    subst j
    exact le_rfl
  · exact M.dualPacket_le ..

theorem band_mid : d.band M r ≤
    (d.mid r).packet M d.bed (d.o.foot + rays d.k d.t d.A) := by
  rw [Step.packet, bed, M.packets.dualPacket_add_left d.sep d.ok.foot_ok d.wing_ok
    d.ok.final_step.row]
  exact mul_le_mul' le_rfl ((d.part_finger M r 0).trans (Step.packet_le ..))

theorem band_le : d.band M r ≤ (W.H (d.base M)).full :=
  (d.band_mid M r).trans (Step.packet_le ..)

theorem target_le : d.target M ≤ (W.H (d.base M)).full :=
  Finset.sup_le fun i _ => d.band_le M i

theorem band_finger (i) : d.band M r ≤
    (d.finger r i).packet M d.bed (d.o.foot + rays d.k d.t d.A) := by
  rw [Step.packet, bed, M.packets.dualPacket_add_right d.sep d.ok.foot_ok d.wing_ok
    (d.finger_in r i).row]
  exact mul_le_mul' (M.dualPacket_le ..) (d.part_finger M r i)

private theorem left {f : Step T.E} (v : f.Valid d.bed.mark)
    (h : d.band M r ≤ f.packet M d.bed (d.o.foot + rays d.k d.t d.A)) :
    d.band M r * d.extra M ≤ f.packet M d.hall d.initial := by
  rw [Step.packet, hall, initial,
    M.packets.dualPacket_add_left d.sep' d.base_ok d.dummy_ok.ok v.row]
  exact mul_le_mul' h (Step.packet_le ..)

theorem box : ∀ j, d.band M r * d.extra M ≤ (d.track r j).packet M d.hall d.initial
  | none => by
    rw [track, Step.packet, hall, initial,
      M.packets.dualPacket_add_right d.sep' d.base_ok d.dummy_ok.ok d.dummy_valid.row]
    exact mul_le_mul' (d.band_le M r) le_rfl
  | some none => d.left M r (d.mid_in r) (d.band_mid M r)
  | some (some i) =>
    d.left M r ((d.finger_in r i).mono d.fr_le.1) (d.band_finger M r i)

variable [Kernel] [LitMult.Arithmetic]

/-- The tensor echo will land in the wall packet. -/
theorem landing : d.target M * d.extra M ≤ d.bar.packet M d.hall d.initial := by
  change Finset.univ.sup (d.band M) * d.extra M ≤ _
  rw [Cut.finset_sup_mul]
  exact Finset.sup_le fun i _ => Step.rectangle M d.bar_valid d.initial_fits
    (d.track_valid i) (d.independent i) (d.hit i) (d.track_fits i) (d.box M i)

end OAI.NumberTheory.BSD.RADCOM.C14.Detect.Device
