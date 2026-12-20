module
public import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Chamber.Theory
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.MarkerAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.HJetAPI
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Det
public import OAI.NumberTheory.BSD.RADCOM.C04.Eval.Defs
public import OAI.NumberTheory.BSD.RADCOM.LitMult.Bridge
public import OAI.NumberTheory.BSD.RADCOM.LitMult.API
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.PEC
public import OAI.NumberTheory.BSD.RADCOM.C07.B.VMark.JointTheory
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Paired
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Anti.Link
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Anti.Detector
import OAI.NumberTheory.BSD.RADCOM.C06.Paired.Anti.ClashProof

/-!
# Crossing against a cheap pair

Evaluate the cost of a step; conclude `AntiTheory`.
-/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Paired

open SF Coh

namespace Leg

variable {p : Finset Pos} {T : Tower} {W : Coh} [W.Coords] [EvalTheory]
  {P : GoodSet} [W.RRegular P] {v : VMark T .M W P} {m : Matchup T W Site}
  {L U : Leg v p m} {K : ℝ} {u w : HMat ℕ}

def Route (L : Leg v p m) (u : HMat ℕ) :=
  u.Width (yAxes p) ∧ L.seat.first ≤ u ∧ u ≤ L.seat.last

variable [T.CoreBridge] in
def glow (L : Leg v p m) := L.seat.signal L.q L.reading

section
variable (H : L.Ready K)
include H

namespace Ready

lemma route_first : L.Route L.seat.first :=
  ⟨H.seat.first_dp.width, le_rfl, L.seat.first_le.trans L.seat.middle_le⟩

lemma route_middle : L.Route L.seat.middle :=
  ⟨H.seat.middle_width, L.seat.first_le, L.seat.middle_le⟩

lemma route_last : L.Route L.seat.last :=
  ⟨H.seat.last_dp.width, H.route_first.2.2, le_rfl⟩

lemma scale (hu : L.Route u) : L.k.s • u ∈ L.lane :=
  H.domain.upper H.first_mem (hu.1.rat_smul _)
    (smul_le_smul_of_nonneg_left hu.2.1 H.k.s_pos.le)

lemma arena_short (hu : L.Route u) : u + L.seat.short L.q ∈ arena p :=
  ⟨(hu.1.mono yAxes_subset).add ((H.seat.short_width H.coeff).mono zAxes_subset),
    _, H.seat.fit (by norm_num) (by norm_num),
    add_le_add hu.2.1 (L.seat.short_lower H.unit)⟩

lemma arena_last : L.seat.last + L.seat.Z 100 ∈ arena p :=
  (H.seat.fit (by unfold wide copies; norm_num) (by norm_num)).mem

variable [T.CoreBridge] (beam : Beam (marks p) (arena p) L.reading)
include beam

lemma glow_nonneg : 0 ≤ L.glow :=
  (beam.mixed_beam H.coeff).nonneg H.arena_last

lemma bill_motion [Pen.Steps]
    (low : L.glow ≤ 2 * level * L.seat.vol) (hu : L.Route u)
    (move : u + (copies : ℚ) • L.seat.pin.vy L.q = w) :
    L.seat.bill L.q L.reading w - L.seat.bill L.q L.reading u ≤
      6 * L.seat.vol * 100^2 := by
  have a := H.arena_short hu
  have small := ((beam.mixed_beam H.coeff).mono a H.arena_last
    (add_le_add hu.2.2 (L.seat.short_le _))).trans low
  have eq := beam.blend_smul a (L.seat.pin.ray_vy H.coeff) (L.seat.pin.ray_vz H.coeff)
    (by positivity : (0:ℚ) ≤ copies) (by norm_num : (0:ℚ) ≤ 3)
  rw [blend_apply, add_right_comm u _ ((copies : ℚ) • _), move] at eq
  have plus (v) : v + L.seat.short L.q + (3:ℚ) • L.seat.pin.vz L.q = v + L.seat.Z 100 := by
    rw [add_assoc, Seat.short, sub_add_cancel]
  rw [plus, plus] at eq
  unfold Seat.bill
  unfold Pin.mixed at small
  unfold level at small
  norm_num [copies] at eq
  linarith only [eq,small]

end Ready
end

variable [T.Laws] [T.Levels] [T.Bridge] [W.TorComplete]
  [Pen.Steps] [MarkerAPI] [HWallsAPI] [HJetAPI] [WallDetTheory]
  [LitMult.Arithmetic] [Tower.BaseMultAPI] [Cones.PairedThm.{0,1}]
  [VMark.PECTheory] [VMark.JointTheory]

namespace Ready
variable (H : L.Ready K) (beam : Beam (marks p) (arena p) L.reading)
  (low : L.glow ≤ 2 * level * L.seat.vol)
include H beam low

lemma cost_motion (hu : L.Route u) (hw : L.Route w)
    (move : u + (copies : ℚ) • L.seat.pin.vy L.q = w) :
    L.player.cost (L.k.s • w) - L.player.cost (L.k.s • u) ≤
      6 * m.d * (L.yRank * L.zRank) := by
  rw [H.cost_eq H.switch hw.1.on (H.scale hw), H.cost_eq H.switch hu.1.on (H.scale hu),
    ← mul_sub, H.rank_mul]
  exact (mul_le_mul_of_nonneg_left (H.bill_motion beam low hu move)
      (mul_pos H.pos (H.k.unit_pos _)).le).trans (le_of_eq (by ring))

lemma middle_low (sign : L.q = -qi) :
    L.player.cost m.mid ≤ 100000 * m.d * L.yRank * L.zRank := by
  rw [H.mid]
  have step := H.cost_motion beam low H.route_first H.route_middle (by rw [sign]; rfl)
  have pos := mul_pos H.pos (mul_pos H.yRank_pos H.zRank_pos)
  linarith only [H.cost_first, step, pos]

lemma growth_low (sign : L.q = qi) :
    L.player.cost m.finish - L.player.cost m.mid ≤
      50000 * m.d * L.yRank * L.zRank := by
  rw [H.mid, H.finish]
  apply (H.cost_motion beam low H.route_middle H.route_last (sign ▸ L.seat.second)).trans
  have pos := mul_pos H.pos (mul_pos H.yRank_pos H.zRank_pos)
  linarith only [pos]

end Ready

lemma Duel.lower_bound (d : L.Duel U K)
    (b : Beam (marks p) (arena p) L.reading)
    (b' : Beam (marks p) (arena p) U.reading) :
    2 * level * L.seat.vol ≤ L.glow + U.glow := by
  by_contra! low
  have l := (le_add_of_nonneg_right (d.hi.glow_nonneg b')).trans low.le
  have l' : U.glow ≤ 2 * level * U.seat.vol := by
    rw [d.seat]
    exact (le_add_of_nonneg_left (d.lo.glow_nonneg b)).trans low.le
  have mid := d.lo.middle_low b l d.lower
  have growth := d.hi.growth_low b' l' d.upper
  rw [d.rank] at growth
  apply Player.Clash.impossible (show L.player.Clash U.player (L.cross U) L.yRank from ?_)
  refine
    { duration := d.lo.pos
      gain := d.lo.gain
      lo := d.lo.plays
      hi := d.hi.plays
      link := d.link
      pos := d.lo.yRank_pos
      final := d.lo.rank_final
      middle := d.lo.horiz_rank ▸ mid
      growth := ?_ }
  rw [d.hi.horiz_rank]
  exact growth.trans (le_of_eq (by ring))

end Leg

public theorem proveAntiTheory [EvalTheory]
    [Pen.Steps] [MarkerAPI] [HWallsAPI] [HJetAPI] [WallDetTheory]
    [LitMult.Arithmetic] [Tower.BaseMultAPI] [Cones.PairedThm.{0,1}]
    [VMark.PECTheory] [VMark.JointTheory] : AntiTheory := by
  constructor
  intro T _ _ _ W P _ _ _ _ _ _ _ v p K k k' q σ A sess g g' dub good inert sound sound' fit
  obtain ⟨y,z,sp,rfl⟩ := fit.split
  let s : Seat p := ⟨σ,y,z⟩
  have h : s.OK := ⟨sp,sess.color⟩
  obtain ⟨d,pos,aligned⟩ := dub.duration g
  let m : Matchup T W Site :=
    ⟨q, d, Classical.ofNonempty, k.s • s.middle, k.s • s.last⟩
  let l : Leg v p m := ⟨s,k,-qi,plusSite⟩
  let u : Leg v p m := ⟨s,k',qi,minusSite⟩
  have duel : l.Duel u K :=
    { lo := ⟨sess, h, g, h.plus_gaussian _, good, pos, rfl, rfl⟩
      hi := ⟨sess, h, g', h.minus_gaussian _, good, pos,
        congrArg (· • s.middle) dub.scale.symm, congrArg (· • s.last) dub.scale.symm⟩
      seat := rfl
      lower := rfl
      upper := rfl
      plus := rfl
      minus := rfl
      inert := inert
      double := dub
      aligned := aligned }
  have probe : σ.probe (y + z) = s.last + s.Z 100 := (s.join _ _).symm
  rw [Anti, probe]
  exact duel.lower_bound (sound.pair σ) (sound'.pair σ)

end OAI.NumberTheory.BSD.RADCOM.Paired
