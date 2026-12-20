module
public import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Resonance
public import OAI.NumberTheory.BSD.RADCOM.Mix.Shear
public import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Literal
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
public import OAI.NumberTheory.BSD.RADCOM.C14.Back.Local
import OAI.NumberTheory.BSD.RADCOM.Mix.Register
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.ChargeGap
import OAI.NumberTheory.BSD.RADCOM.C14.Detect.Landing
import OAI.NumberTheory.BSD.RADCOM.C14.Back.Register

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Detect
open Mix Sheet OAI.NumberTheory.HeckeWeil.AR

namespace Device

variable {a : ℕ} (d : Device a)
variable {T : Tower} {W : Coh} (M : Mix T W a)
variable {v : W.Place}
variable (rules : EchoRules v d.p.T)

abbrev loud := returnPrecision * d.p.T

abbrev start := d.target M * d.extra M
abbrev center := d.bar.packet M d.hall d.pivot
abbrev finish :=
  M.dualPacket d.hall d.finalQ d.z 0 d.depth

abbrev output := M.origin d.c d.last d.o.ω d.depth

variable [M.Energy]

theorem neutral_last : W.Neutral (M.host d.c d.last d.o.ω) :=
  (M.register_ray d.last _ d.ok.ω_pos).neutral

variable [BackAPI]

theorem read_return [Coh.BackLocal] [W.Strict]
    (h : Echo v d.p.T (M.host d.c d.last d.o.ω) (d.output M) d.loud) :
    M.Returns v (d.o.rate d.p) d.c d.last := by
  obtain ⟨X,x,xpos,h⟩ := h
  have cost := x.cost_nonneg (d.neutral_last M)
  have time : d.o.rate d.p * d.o.ω = d.p.T :=
    div_mul_cancel₀ _ (Rat.cast_ne_zero.mpr d.ok.ω_pos.ne')
  have cast : (d.depth : ℝ) = returnPrecision * d.o.ω := by
    rw [depth, Rat.cast_mul, cast_ρ]
  refine ⟨d.o.ω, X, x, d.ok.ω_pos, ?_, ?_, ?_⟩
  · intro e
    rw [e, Cut.len_bot] at xpos
    exact lt_irrefl _ xpos
  · rw [time]
    exact le_trans (le_add_of_nonneg_right ((v.strict_bred d.p.T_pos.le _).gap_nonneg
      (v.bar_le _ _ X) _)) h.le
  · rw [time, ← cast, ← mul_assoc]
    exact le_trans (le_add_of_nonneg_left cost) h.le

variable [T.Laws] [T.Bridge] [W.Coords] [M.Core]

omit [BackAPI] [T.Laws] in
theorem neutral_pad : W.Neutral (M.obj d.bed d.pad) := by
  rw [bed, pad, M.obj_add d.sep d.low_ok d.half_ok, fr,
    M.obj_rays d.t d.spread (half_pos d.A_pos)]
  refine (pureFrame.register M y_color (half_pos d.ok.b_pos)).neutral.mul ?_
  exact Finset.ten_induction W.Neutral (fun _ _ => Coh.Neutral.mul) W.neutral_one
    (fun _ _ => (M.register_ray _ _ (half_pos d.A_pos)).neutral)

omit [M.Energy] in
theorem sends_finish [T.Levels] [ShearAPI] :
    Sends (M.obj d.hall d.pivot) (d.center M)
      (M.obj d.hall d.finalQ) (d.finish M) := by
  obtain ⟨f,hf,hi,move⟩ := Mix.shear M d.can d.final_fits.ok
  intro X hx ne
  refine ⟨f,hf,?_,?_⟩
  · change (W.Harr f).map (M.dualPacket _ _ d.wall _ _) ≤ _
    rw [← d.wall_eq]
    exact (move _ d.last_row _ _).le
  · rw [Ne, Arr.map_eq_bot_iff (by rw [(W.Harr_on hf).src]; exact hx),
      (W.iso_Harr hi).mono.ker, le_bot_iff]
    exact ne

variable [M.Transfer] [PacketAPI]

include rules in
theorem finish_cancel
    (e : Echo v d.p.T (M.obj d.hall d.finalQ) (d.finish M) d.loud) :
    Echo v d.p.T (M.host d.c d.last d.o.ω) (d.output M) d.loud := by
  rw [finish, hall, finalQ, M.obj_add d.sep' d.pad_ok d.end_ok.ok,
    M.packets.dualPacket_add_right d.sep' d.pad_ok d.end_ok.ok d.last.row] at e
  exact rules.cancel (d.neutral_pad M) ⟨(d.neutral_last M).bundle, M.dualPacket_le ..⟩ e

omit [BackAPI] in
theorem reg_extra : W.Regular (M.host 0 d.last d.w) (d.extra M) :=
  M.packets.regular_dualPacket d.dummy_ok.ok d.last.row

theorem host_target : W.BHost (d.base M) (d.target M) :=
  ⟨M.bundle d.base_ok, d.target_le M⟩

theorem host_start : W.BHost (M.obj d.hall d.initial) (d.start M) := by
  refine ⟨M.bundle d.initial_ok, ?_⟩
  rw [d.initial_eq, W.H_mul, Ob.full_mul]
  exact mul_le_mul' (d.target_le M) (d.reg_extra M).le

include rules in
theorem start_echo
    (dummy : d.o.dummyCost M d.last < δ * d.p.T)
    (e : Echo v d.p.T (d.base M) (d.target M) (δ * d.p.T)) :
    Echo v d.p.T (M.obj d.hall d.initial) (d.start M) d.loud := by
  rw [show d.loud = δ * d.p.T + δ * d.p.T by rw [← add_mul, δ, add_halves],
    d.initial_eq]
  have extra : d.extra M = M.origin 0 d.last d.w 1 := by
    change M.origin 0 d.last d.w ((1:ℚ) : ℝ) = _
    rw [Rat.cast_one]
  have len : len (d.extra M) = 1 := by
    rw [extra]
    exact M.packets.len_bpacket d.dummy_ok zero_le_one (by exact_mod_cast d.w_gt.le)
  refine rules.mul (d.host_target M) (d.reg_extra M).toBHost e
    (rules.target (d.reg_extra M) (len.symm ▸ zero_lt_one) ?_)
  rw [len, mul_one, extra]
  exact dummy

variable [M.Restores] [Kernel] [LitMult.Arithmetic]

theorem sends_center :
    Sends (M.obj d.hall d.initial) (d.start M)
      (M.obj d.hall d.pivot) (d.center M) := by
  obtain ⟨s, reach⟩ := M.reaches d.initial_ok d.pivot_fits.ok
    d.D_step d.D_width.on d.D_free d.dominate
  intro X hx ne
  have exists_f : ∃ f ∈ s, ¬ X ≤ f.ker := by
    by_contra! h
    exact ne (reach.joint hx h)
  obtain ⟨f,hf,hn⟩ := exists_f
  obtain ⟨g,hg,eg⟩ := (reach.integral hf).lift
  refine ⟨g.back, hg.back, ?_⟩
  rw [W.Harr_back, eg, Arr.back_front]
  refine ⟨(f.map_mono (d.landing M)).trans ?_, ?_⟩
  · rw [center, Step.packet_eq M d.bar_valid d.pivot_fits,
      Step.packet_eq M d.bar_valid d.initial_fits]
    exact reach.map_ker hf d.initial_fits d.pivot_fits d.bar_valid.adm
  · rw [Ne, Arr.map_eq_bot_iff (by rw [(reach.typed hf).src]; exact hx)]
    exact hn

include rules in
theorem returns [T.Levels] [ShearAPI] [Coh.BackLocal]
    (cheap : d.o.dummyCost M d.last < δ * d.p.T)
    (e : Echo v d.p.T (d.o.Y M * (d.Z M).E) (d.target M) (δ * d.p.T)) :
    M.Returns v (d.o.rate d.p) d.c d.last := by
  have pivot : W.BHost (M.obj d.hall d.pivot) (d.center M) :=
    ⟨M.bundle d.pivot_fits.ok, Step.packet_le ..⟩
  have final : W.BHost (M.obj d.hall d.finalQ) (d.finish M) :=
    ⟨M.bundle d.final_fits.ok, M.dualPacket_le ..⟩
  rw [← d.base_eq] at e
  exact d.read_return M (d.finish_cancel M rules
    (rules.map pivot final (d.sends_finish M)
      (rules.map (d.host_start M) pivot (d.sends_center M)
        (d.start_echo M rules cheap e))))

end Device

public theorem resonance [Kernel] [LitMult.Arithmetic]
    [PacketAPI] [ShearAPI] [BackAPI] [Coh.BackLocal] [EchoTheory] :
    Resonance where
  fire M _ _ _ _ _ norm _ ok _ size _ digit last k spread apart dir dummy t := by
    intro Z e
    let d : Device _ := ⟨_,ok,_,size,_,digit,last,k,spread,apart,dir,t⟩
    exact d.returns M (EchoTheory.rules norm d.p.T_pos) dummy e

end OAI.NumberTheory.BSD.RADCOM.C14.Detect
