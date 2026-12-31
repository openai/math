module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Buffer
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.RoomLaw
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.FinalInsertion.Pitch

/-!
# Longitude occupancy, screening and workspace bounds

Stability (input to workspace charging), zone inclusion and the
common pad for all sector lanes of class A. Longitude stability
here is at the narrower lamp price. Then mark occupancy by one
shared screen, including a wide longitude marker and its lane roster. Finally
apply the pitch estimates in the solver room.
-/

open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open SmoothRepresentative
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.FinalInsertion.Arcs

open Analysis.AsymptoticField Set Cadence WindingPlacement
open BufferedCylinder (Day Hall)
open Material
open scoped FastCol
open Real (exp)

variable [Scale]

section

section
variable [p : Params] {S T : Set AsymptoticVector3}

lemma margin_inter (h : Margin S) (h' : Margin T) : Margin (S ∩ T) :=
  ⟨h.op.inter h'.op, fun hx ha hb => ⟨h.nearby hx.1 ha hb, h'.nearby hx.2 ha hb⟩⟩

lemma margin_union (h : Margin S) (h' : Margin T) : Margin (S ∪ T) :=
  ⟨h.op.union h'.op, fun hx ha hb =>
    hx.imp (fun hm => h.nearby hm ha hb) (fun hm => h'.nearby hm ha hb)⟩

lemma margin_yard [Farm] [YardLaws] (r) : Margin (yard r) :=
  ⟨YardLaws.region r, fun hx ha _ => YardLaws.stable hx ha⟩

end

variable [LaunchLabels.Address] [BufferedCylinder.Day] [Act]

lemma qpatch (r) :
    Qpatch r = ⋃ s : {s : Station // s.isPort = false}, s.val.patch r := by
  ext x
  simp [Qpatch]

lemma in_lane (i : Lane) :
    {x : AsymptoticVector3 | cue x ∈ fan i 0.199} = eraCore ∩ lane i := by
  ext x
  constructor
  · exact fun hx => ⟨⟨i, hx⟩, Fans.fan_mono (by norm_num) hx⟩
  · rintro ⟨⟨j, h⟩, h'⟩
    have e : j = i := Fans.zone_unique (Fans.fan_mono (by norm_num) h) h'
    subst j
    exact h

lemma b_eq : Bzone = eraCore ∩ WindingPlacement.lanes true := in_lane none

variable [p : Params]

section
variable [BufferedCylinder.Hall] [Encore] [GridOK]

lemma lane_buffer (i : Lane) : Buffer longDirs (eraCore ∩ lane i) (lane i) := by
  rw [← in_lane]
  exact (round_buffer (center i) 0.199 0.2
    (by norm_num) (by norm_num) (by norm_num)).azimuth.long

lemma pad : Buffer longDirs (eraCore ∩ WindingPlacement.lanes false)
    (WindingPlacement.lanes false) := by
  rw [WindingPlacement.lanes, inter_iUnion]
  exact Buffer.iUnion (fun _ => lane_buffer _)

lemma qbuffer : Buffer longDirs (Qpatch 0.03) (Qpatch 0.04) := by
  rw [qpatch, qpatch]
  exact Buffer.iUnion (fun _ => patch_buffer _ _ _ (by norm_num) (by norm_num) (by norm_num))

variable [Separated p]

lemma margin_q (r) : Margin (Qpatch r) where
  op := by rw [qpatch]; exact OpenRep.iUnion (fun _ => patch_open _ _)
  nearby := by
    rintro x y ⟨s, hp, hx⟩ _ h
    exact ⟨s, hp, stable s r (h.trans_lt (by tfast)) hx⟩

lemma margin_b : Margin Bzone where
  op := cue_arc_open (center none) 0.199
  nearby hx _ h := Fans.fan_local _ _ (phase_short (h.trans_lt (by tfast))) hx

end

variable [Marker] [MarkerLaw]

omit [MarkerLaw] [Params] [BufferedCylinder.Day] [Act] [LaunchLabels.Address] in
lemma lamp_pos {x} (h : x ∈ litPort 0.2) : 0 < Marker.lamp (x 2) :=
  Fringe.lower h (by norm_num) (by norm_num)

omit [MarkerLaw] [Params] [BufferedCylinder.Day] [Act] [LaunchLabels.Address] in
lemma wider_port : litPort 0.9 ⊆ litPort 0.2 :=
  fun _ h => Fringe.of_le (by norm_num) h

lemma port_station {x} (h : x ∈ litPort 0.2) : ∃ i, x ∈ (Station.port i).island :=
  MarkerLaw.base (lamp_pos h).ne'

lemma port_buffer :
    Buffer {v | ‖v 2‖ ≤ exp (-p.B 810.2)} (litPort 0.9) (litPort 0.2) := by
  refine Buffer.mono
    ((buffer_ramp (show (-0.9 : 𝓡) < -0.2 by norm_num) (by norm_num)
      MarkerLaw.lamp_regular.neg (fun z => (MarkerLaw.lamp_jet z).neg.toOffset)).fiber
        (by simp [(Real.exp_pos _).le]) (fun _ hx => hx)) ?_ ?_
  · exact fun _ hx => Fringe.neg hx
  · exact fun _ hx => Fringe.le (neg_le_neg_iff.mp (le_of_lt hx))

lemma lamp_diff (z w) :
    ‖Marker.lamp w - Marker.lamp z‖ ≤ ‖w - z‖ * exp (p.B 810.2) := by
  rw [show exp (p.B 810.2) = 1 / exp (-p.B 810.2) by simp [Real.exp_neg]]
  exact MarkerLaw.lamp_regular.lip_of_cjet isOpen_univ (fun _ _ => trivial) (Real.exp_pos _)
    (fun x _ => (MarkerLaw.lamp_jet x).mono_set (fun _ hv => mem_closedBall_zero_iff.mp hv))

lemma margin_port [Separated p] (r) : Margin (litPort r) where
  op := (Fringe.openRep_right zero_lt_one r).preimage
    (MarkerLaw.lamp_regular.after (RegularOn.id.apply 2)).ni
  nearby hx _ h := by
    refine Fringe.trans hx (Fringe.ball' ?_)
    exact ((lamp_diff _ _).trans
      (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)).trans_lt (by tfast)

lemma painted {x} (h : x ∈ Azone) : ∃ s : Station, x ∈ s.island := by
  rcases h with h | ⟨s, _, h⟩
  · obtain ⟨i, hi⟩ := port_station (wider_port h)
    exact ⟨_, hi⟩
  · exact ⟨s, h⟩

lemma inner : Azone ⊆ eraCore ∩ WindingPlacement.lanes false :=
  fun _ h =>
    let ⟨s, hs⟩ := painted h
    inside s (wider s hs)

variable [Farm]

lemma lanes_inner : FinalInsertion.lanes ⊆ eraCore ∩ WindingPlacement.lanes false := by
  rintro x ⟨_, h | ⟨s, _, h⟩⟩
  · obtain ⟨i, hi⟩ := port_station h
    exact inside _ (wider _ hi)
  · exact inside s h

variable [Separated p] [BufferedCylinder.Hall] [Encore] [GridOK] [YardLaws]

omit [Farm] [YardLaws] in
lemma margin_a : Margin Azone :=
  margin_union (margin_port _) (margin_q _)

lemma zoned : Zoned where
  angle := margin_inter (margin_yard _) margin_a
  ink := margin_inter (margin_yard _) (margin_union margin_a margin_b)
  lanes := margin_inter (margin_yard _) (margin_union (margin_port _) (margin_q _))
  has h := port_station (wider_port h)
  painted := painted
  b_eq := b_eq
  a_inner := inner
  inset := by
    rintro x ⟨hx, h⟩
    refine ⟨yard_mono (by norm_num) hx, ?_⟩
    rcases h with h | ⟨s, hp, h⟩
    · exact Or.inl (wider_port h)
    · exact Or.inr ⟨s, hp, wider s h⟩
  in_active := by
    rintro x ⟨hx, h⟩
    refine ⟨yard_mono (by norm_num) hx, ?_⟩
    rcases h with h | h
    · exact Or.inl (inner h).2
    · rw [b_eq] at h
      exact Or.inr h.2
  lanes_inner := lanes_inner
  lanes_active := fun _ h => ⟨h.1, Or.inl (lanes_inner h).2⟩
  level h := MarkerLaw.plateau (h.2.imp_left (fun hp => (lamp_pos hp).ne'))
  pad := by
    obtain ⟨f, hf⟩ := pad
    exact ⟨f, hf.reg,
      fun x => (hf.jet x).mono_set (fun _ h => h.2.trans (by tfast)),
      fun _ h => hf.full (lanes_inner h),
      fun _ h => by_contra fun hh => h (hf.active hh)⟩

end

/-!
## Screening at viscous workspace prices

Convert each smooth buffer to the two signed-threshold tests of
the viscous solver. Use yard 7.4 to buffer the inner aperture
and quiet zone, yard 8 itself for the outer cutoff. Even the
longitude-only markers are cut off beyond the relevant axial range.
The wide marker buffers page halos rather than merely active
sectors; on the whole buffer the required axis of oscillation can
be designated unambiguously.
-/

open VR

variable [p : Params]

section
variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]

structure Sign (D S T : Set X) (f : X → 𝓡) : Prop where
  mark : Mark D f
  low {x} : x ∈ S → f x < -0.9
  high {x} : f x ≤ 0.9 → x ∈ T

lemma Buffer.sign {D S T : Set X} (h : Buffer D S T)
    (small : ∀ x ∈ T, ‖x‖ ≤ bill 600) : ∃ f, Sign D S T f := by
  obtain ⟨f, hf⟩ := h
  have on x (h : 1 - 2 * f x ≠ 1) : x ∈ T :=
    hf.active (fun hh => h (by rw [hh, mul_zero, sub_zero]))
  refine ⟨fun x => 1 - 2 * f x, ⟨(RegularOn.const _).sub ((RegularOn.const _).mul hf.reg),
    ?_, fun x h => small x (on x h), ?_⟩, ?_, ?_⟩
  · intro x
    obtain ⟨lo, hi⟩ := hf.values x
    constructor <;> linarith only [lo, hi]
  · exact fun x =>
      ((JetBound.const _).sub ((JetBound.const _).mul (hf.jet x))).mono (by simp)
  · intro x hx
    rw [hf.full hx]; norm_num
  · exact fun h => on _ (h.trans_lt (by norm_num)).ne

end

def strip (r : ℚ) : Set 𝓡 := {z | ‖z‖ ≤ bill r}

lemma radius_buffer {r s} (hrs : bill r < bill s) (h : (bill 810.8)⁻¹ ≤ bill s) :
    Buffer zMark (strip r) (strip s) := by
  let L := cpowN (p.B s)
  have hn : ‖L‖ = bill s := norm_cpowN _
  have hp : 0 < L := cpowN_pos _
  exact ⟨ccut L, regular_ccut _, fun z => (cjet_ccut hp z).mono_set
    (fun _ hv => le_max_of_le_right (le_trans hv (h.trans hn.ge))),
    fun z => ⟨ccut_nonneg L z, ccut_le_one L z⟩,
    fun hz => ccut_eq_one_of_lt hp (lt_of_le_of_lt hz (hrs.trans_le hn.ge)),
    fun hz => le_of_not_gt fun h' => hz (ccut_eq_zero_of_lt hp (hn.trans_lt h'))⟩

variable [Separated p]

lemma patch_yard : patchMark ⊆ yardDirs := by
  intro v hv
  change ‖v‖ ≤ _
  rw [norm_asymptoticVector3]
  exact max_le (hv.1.trans (by tfast)) (le_trans hv.2 (by tfast))

lemma z_axis : zMark ⊆ axial :=
  fun _ h => le_trans h (show (bill 810.8)⁻¹ ≤ exp (-p.B 800) by tfast)

lemma freq_gap {i j : Fin 19} (h : i < j) :
    bill 702 * sticker i * ‖Master.freq i‖ ≤ ‖Master.freq j‖ := by
  have he : i ≠ probe := by change i ≠ 18; omega
  rw [sticker, ite_eq_right he]
  split
  · exact le_trans (mul_le_mul_of_nonneg_right (by tfast) (norm_nonneg _))
      (Phrase.order.gap h)
  next hn =>
    change i ≠ 17 at hn
    exact le_trans (mul_le_mul_of_nonneg_right (by tfast) (norm_nonneg _))
      (Phrase.order.wide h (by omega)).le

section
variable [Farm] [YardLaws]

lemma yard_small {r : ℝ} (hr : r < 9) {x} (hx : x ∈ yard r) : ‖x‖ ≤ bill 600 :=
  (YardLaws.size hr hx).trans (by tfast)

lemma yard_strip {x} (hx : x ∈ yard 8) : x 2 ∈ strip 500 :=
  (norm_le_pi_norm x 2).trans ((YardLaws.size8 hx).trans (by tfast))

lemma yard_sign {S T} (h : Buffer patchMark S T) :
    ∃ f, Sign patchMark (yard 7.2 ∩ S) (yard 7.4 ∩ T) f :=
  Buffer.sign (((yard_buffer _ _ (by norm_num)).dirs patch_yard).inter h)
    (fun _ hx => yard_small (by norm_num) hx.1)

end

variable [LaunchLabels.Address] [BufferedCylinder.Day] [Act]

def band (r : 𝓡) (i : Slot) := phase ⁻¹' fan (some i) r
def bars (r : 𝓡) := ⋃ i, band r i

omit [Separated p] [Params] in
lemma band_iff {i z r} : z ∈ band r i ↔ phase z ∈ fan (some i) r := Iff.rfl

open Classical in
def index (z : 𝓡) : Slot :=
  if h : ∃ i, z ∈ band 0.74 i then h.choose else 0

omit [Separated p] [Params] in
lemma is_index {i z} (h : z ∈ band 0.74 i) : index z = i := by
  unfold index
  split
  next he => exact Fans.wide_unique he.choose_spec h
  next he => exact (he ⟨i, h⟩).elim

variable [BufferedCylinder.Hall] [Encore] [GridOK]

lemma w_sign :
    ∃ f, Sign zMark (strip 500 ∩ bars 0.66)
      (strip 550 ∩ bars 0.7) f :=
  Buffer.sign ((radius_buffer (by tfast) (by tfast)).inter
    (Buffer.iUnion (fun i =>
      (round_buffer (center (some i)) 0.66 0.7 (by norm_num)
        (by norm_num) (by norm_num)).azimuth.dirs z_axis)))
    (fun _ hz => le_trans hz.1 (by tfast))

lemma l_sign (i : Slot) :
    ∃ f, Sign zMark (strip 550 ∩ band 0.7 i)
      (strip 600 ∩ band 0.74 i) f :=
  Buffer.sign ((radius_buffer (by tfast) (by tfast)).inter
    ((round_buffer (center (some i)) 0.7 0.74 (by norm_num)
      (by norm_num) (by norm_num)).azimuth.dirs z_axis))
    (fun _ hz => hz.1)

variable [Farm] [YardLaws]

lemma b_sign :
    ∃ f, Sign patchMark (yard 7.2 ∩ Bzone) (yard 7.4 ∩ WindingPlacement.lanes true) f := by
  rw [b_eq]
  exact yard_sign ((lane_buffer none).dirs (fun _ h => z_axis h.2))

variable [Marker] [MarkerLaw]

lemma a_sign : ∃ f, Sign patchMark FinalInsertion.angle FinalInsertion.lanes f :=
  yard_sign ((port_buffer.dirs (fun _ h => le_trans h.2
    (show (bill 810.8)⁻¹ ≤ exp (-p.B 810.2) by tfast))).union
    (qbuffer.dirs (fun _ h => z_axis h.2)))

lemma draw : ∃ _ : Tracery, Drawn := by
  obtain ⟨c, hc⟩ : ∃ f, Sign {v | ‖v‖ ≤ (bill 600)⁻¹} workspace (yard 8) f :=
    Buffer.sign ((yard_buffer 7.6 8 (by norm_num)).dirs (fun _ h => le_trans h
      (show (bill 600)⁻¹ ≤ exp (-p.B 281) by tfast)))
      (fun _ => yard_small (by norm_num))
  obtain ⟨w, hw⟩ := w_sign
  obtain ⟨a, ha⟩ := a_sign
  obtain ⟨b, hb⟩ := b_sign
  choose l hl using l_sign
  let screen : Screen := ⟨c, a, b, w, l, index, row, Master.freq⟩
  have whalo {x} (hx : x ∈ yard 8) {i} (hi : phase (x 2) ∈ halo i) :
      w (x 2) ≤ -0.9 ∧ index (x 2) = i :=
    ⟨(hw.low ⟨yard_strip hx, mem_iUnion.mpr ⟨i, band_iff.mpr hi⟩⟩).le,
      is_index (band_iff.mpr (Fans.halo_wide i hi))⟩
  have ok : screen.Ok :=
    { c_mark := hc.mark
      a_mark := ha.mark
      b_mark := hb.mark
      w_mark := hw.mark
      l_mark i := (hl i).mark
      a h := by
        have hx := ha.high h
        obtain ⟨i, hi⟩ := mem_iUnion.mp (lanes_inner hx).2
        exact ⟨(hc.low (yard_mono (by norm_num) hx.1)).le,
          (whalo (yard_mono (by norm_num) hx.1) (Fans.halo_left i hi)).1⟩
      b h := by
        have hx := hb.high h
        refine ⟨(hc.low (yard_mono (by norm_num) hx.1)).le, le_of_not_gt fun h' => ?_⟩
        obtain ⟨i, hi⟩ := mem_iUnion.mp (hw.high h'.le).2
        exact disjoint_left.mp (Fans.wide_right i)
          (Fans.fan_mono (by norm_num) (band_iff.mp hi)) hx.2
      lane {z} h := by
        have hx := hw.high h
        obtain ⟨i, hi⟩ := mem_iUnion.mp hx.2
        have e : screen.lane z = i :=
          is_index (band_iff.mpr (Fans.fan_mono (by norm_num) (band_iff.mp hi)))
        refine ⟨?_, fun d hd => le_of_not_gt fun h' => ?_⟩
        · rw [e]
          exact ((hl i).low ⟨hx.1, hi⟩).le
        · exact hd (is_index ((hl d).high h'.le).2).symm
      axis_big := norm_row
      freq i := ⟨le_trans (by tfast) (Phrase.order.lo i),
        (Phrase.order.hi i).trans (by tfast)⟩
      gap := freq_gap }
  have patch : Patch screen (yard 8) :=
    ⟨ok, (YardLaws.region _).isOpen,
      fun hx h => YardLaws.stable hx (h.le.trans (by tfast)), hc.high⟩
  let : Tracery := ⟨screen⟩
  refine ⟨this, patch, rfl, rfl, whalo, hc.low, ha.low, hb.low, ha.high, ?_⟩
  rintro x (h | h)
  · have hx := ha.high h
    exact ⟨hx.1, Or.inl (lanes_inner hx).2⟩
  · exact ⟨(hb.high h).1, Or.inr (hb.high h).2⟩

end PressureFeedback.FinalInsertion.Arcs

namespace PressureFeedback.FinalInsertion
open Cadence

public theorem pitch_zone :
    WStep (GridOK YardLaws MarkerLaw)
      (Tracery Drawn : Zoned) := by
  filter_upwards [SeparatedParameters.eventually_isSeparated] with p hp
  intros
  obtain ⟨screen, h⟩ := Arcs.draw
  exact ⟨screen, h, Arcs.zoned⟩

end PressureFeedback.FinalInsertion

/-!
## Workspace bounds and all pitch certificates in the solver room

We only need a loose upper estimate even at the rougher world width.
At the static width the lower estimate in the vertical drives both
workspace stability and crew smallness at all costs in the quotation.
-/

namespace PressureFeedback.FinalInsertion

open Analysis.AsymptoticField Set NonlinearStack Phrase Master
open scoped FastCol
open Real (exp)

section

variable [Scale] [p : Params]

namespace PitchRoom
open Cadence PortEnvironment Material WaveMatch
open BufferedCylinder (Day Hall)

variable [BufferedCylinder.Day] [BufferedCylinder.Hall] [Act] [Encore]
variable [GridOK] [Separated p] [LaunchLabels.Address] [Farm] [Room] [Location]

variable [WindingPlacement.ArcOK] [YardLaws]

omit [Separated p] in
lemma stable {x y} (hx : x ∈ Room.world.W) (h : ‖y - x‖ ≤ exp (-p.B 281))
    (hz : ‖y 2 - x 2‖ < exp (-p.B 800)) : y ∈ Room.world.W := by
  rw [Location.W] at hx ⊢
  rw [← Arcs.kappa_inv] at hz
  exact ⟨YardLaws.stable hx.1 h, WindingPlacement.ArcOK.lanes_local _ hz hx.2⟩

lemma boxes {d H} (hd : exp (p.B 811) ≤ d) (hw : exp (0.97 * p.B 800) ≤ H)
    (x) (hx : x ∈ Room.world.W) : box d H x ⊆ Room.world.W := by
  rintro y ⟨h, hz⟩
  refine stable hx ?_ (hz.trans_lt (by trop [hd]))
  rw [norm_asymptoticVector3]
  exact max_le (h.trans (by trop [hw])) (hz.trans (by trop [hd]))

omit [Separated p] [GridOK] in
lemma space : OpenRep Room.world.W := by
  rw [Location.W]
  exact (YardLaws.region _).inter (WindingPlacement.ArcOK.lanes_open _)

omit [WindingPlacement.ArcOK] [Separated p] in
lemma inset : MovingDomain.Inset Room.world.W Room.core := by
  rw [Location.W, Location.core]
  obtain ⟨s, hs, h₁, h₂⟩ := YardLaws.margin (show (7.2 : ℝ) < 8 by norm_num) (by norm_num)
  obtain ⟨f, hf⟩ := Arcs.pad
  obtain ⟨t, ht, h₃, h₄⟩ := hs.superlevel (hf.reg.ni.mono (subset_univ _)) (1 / 2)
  refine ⟨t, ht, fun x hx => h₃ ⟨h₁ hx.1.1, ?_⟩, fun x hx => ?_⟩
  · rw [hf.full ⟨hx.1.2, hx.2⟩]
    norm_num
  · exact ⟨h₂ (h₄ hx).1, hf.active (lt_of_lt_of_le (by norm_num) (h₄ hx).2).ne'⟩

lemma op : IsOpen (Room.world.W \ Room.core) := by
  refine space.isOpen.sdiff (clopen_of_stable (Real.exp_pos (-p.B 800)) ?_).isClosed
  rw [Location.core]
  intro x y hx h
  have hz := (norm_le_pi_norm (y - x) 2).trans_lt h
  rw [← Arcs.kappa_inv] at hz
  exact ⟨⟨YardLaws.stable hx.1.1 (h.le.trans (by tfast)), WindingPlacement.cars_local hz hx.1.2⟩,
    WindingPlacement.ArcOK.lanes_local _ hz hx.2⟩

lemma add {x y} (hx : x ∈ Room.world.W) (hy : ‖Room.dxStatic * y‖ < 1) :
    x + y ∈ Room.world.W := by
  refine stable hx ?_ ?_
  · rw [add_sub_cancel_left]
    exact (Banner.dx_lower width_pos (fun i => (Location.rates i).1) y).trans
      ((div_le_iff₀ width_pos).mpr (hy.le.trans (by tfast)))
  · rw [Pi.add_apply, add_sub_cancel_left]
    have h : ‖Room.dxStatic 2 * y 2‖ < 1 := (norm_le_pi_norm (Room.dxStatic * y) 2).trans_lt hy
    trop [Location.dx_z, h]

variable [StationLaw]

omit [Separated p] [GridOK] [WindingPlacement.ArcOK] [YardLaws] in
lemma ne : Room.world.W.Nonempty := by
  rw [Location.W]
  exact (StationLaw.nonemptyU (.port 0)).mono Station.red

variable {r : Reed} {g : Gate}

lemma surface (hr : r.Ready) (hg : (banner r g).Gates) : Surface r (banner r g) where
  ready := hr
  gates := hg
  slot := rfl
  ell := rfl
  theta := rfl
  grad := rfl
  radius x hx := by
    change x ∈ Room.world.W at hx
    rw [Location.W] at hx
    exact (YardLaws.size8 hx.1).trans (by tfast)
  dx i := by
    change 0 < Room.dxStatic i
    rw [Location.dxStatic]; exact labels_pos _ _
  da := Location.da_pos
  dx_size i := by
    obtain ⟨lo, cmp, hi⟩ := Location.rates i
    exact ⟨le_trans (by tfast) lo, cmp.trans hi⟩
  dx_z := Location.dx_z
  da_size k := by
    change ‖Room.world.da k‖ ∈ _
    rw [Location.norm_da, ceiling]
    split <;> constructor <;> tfast
  w_add := add
  ne := ne
  core := op

lemma room (hr : r.Ready) (hg : (banner r g).Gates) : RoomQuote (banner r g) := by
  have h := surface hr hg
  have fit (ok : Room.world.OK) : (banner r g).Fits Room.world :=
    ⟨h.ok, ok, rfl, fun i => (Location.rates i).2.1, rfl⟩
  have slow := h.slow_target (fun j => (Location.rates j).2.2)
  exact
    { fits := fit
      cost_room := fun ok i =>
        (fit ok).cost (h.fast i _ (by tfast)) (slow i)
      inset := inset
      ticket hd hx hH := h.ticket hd hx hH (boxes hd hx)
      warrant _ hd hc := h.warrant space inset hd hc }

lemma strung : Strung where
  space := space
  ne := ne
  stable := stable
  add := add
  room := room

end PitchRoom

end

open Cadence

public theorem pitch_room :
    WStep (GridOK WindingPlacement.ArcOK YardLaws StationLaw Location) (: Strung) := by
  filter_upwards [SeparatedParameters.eventually_isSeparated] with p hp
  intros
  exact PitchRoom.strung

end PressureFeedback.FinalInsertion

end

end OAI.MathematicalPhysics.NavierStokes
