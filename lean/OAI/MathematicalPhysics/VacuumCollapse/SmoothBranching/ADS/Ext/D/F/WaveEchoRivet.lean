module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Gateway.WaveEchoMixed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Gateway.WaveHymnal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# The kinematic table

Finishes rigging the gateway. In addition to null/mixed estimates,
the sum of crossing momenta has size controlled by the much softer
change scales.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open ZoomCalc T.Glide Spool
open scoped Matrix

variable [Request] [Design] [Forecast] [Zoom]

open J Geo Geo.Meridian Filter

namespace Gateway.Sturdy
open scoped XPay
variable {f : Gateway} (s : f.Sturdy)
variable {z : Place} {τ : f.Txn} (h : f.Cross τ z.2)
include s h

theorem cross_radial : Price (0.270 * f.c.ω) z.2.1 :=
  ((s.won.rays (τ, f.register.mark)).here le_rfl (h _)).depth

theorem cross_stage : f.WakeStage (f.pay.change τ) z where
  d := by
    classical
    rintro ⟨t, i⟩ hi
    change (-(Payee.full τ)) (t, i) ≠ 0 at hi
    rw [Finsupp.neg_apply, Payee.full_apply] at hi
    split at hi
    · subst t; exact h i
    · simp at hi
  e i hi := by
    rcases τ with τ | τ
    · exact (hi rfl).elim
    obtain rfl := (f.coupon_ne τ i).mp hi
    obtain ⟨_, ⟨w, hw, rfl⟩, b⟩ := (s.won.exchange h).seat
    refine ⟨(s.cross_radial h).mono (by xpay f.c.y.pos []),
      f.seat (.inr τ) + f.c.b.a * w, ?_, ?_⟩
    · rw [(s.note_sound _).flag_deck hw]
      exact s.won.seat_flag τ.1 τ.2
    · rw [← sub_sub]
      exact b.mono (by xpay f.c.y.pos [])
  glow := (s.cross_radial h).mono (by xpay f.c.y.pos [])

variable [ArcTheory]

theorem fee_change :
    Price (-100 * f.c.ω) (f.road.momentum (f.pay.change τ) z) := by
  let p := f.road.chirp (f.pay.change τ)
  have hf : p.freq = 0 := s.won.keyed.balance τ
  have ht : p.tone = 0 := s.won.tone τ
  have hs (v : K × K) (hv : Price 0 v) :
      Price (-100 * f.c.ω) (difZ p.space z.2 v) := by
    have sub := disc_dCell s.valid (s.cross_radial h)
    have a : Hol p.space (disc f.c.ω z.2) := (s.won.hol_change h).mono sub
    have b := (a.sub (.const (p.space z.2))).price_difZ_disc (p := 0)
      (fun _ hy => (s.won.small_change s.valid h (sub hy)).price)
      mem_disc_self hv
    rw [(a.atZ (.disc ..)).difZ_sub (.const _), difZ_const, sub_zero] at b
    exact b.mono (by xpay f.c.y.pos [])
  change Price _ (f.c.momentum p z)
  rw [Chance.momentum, Chirp.tempo, hf, ht, zero_mul, zero_mul, zero_div]
  intro i
  fin_cases i
  · exact Price.zero
  · exact Price.zero
  · exact hs _ (.pair .one .zero)
  · exact hs _ (.pair .zero .one)

variable [MeridianTheory]

theorem cross :
    Price (-100 * f.c.ω)
      (∑ i : f.Leg, f.road.momentum (.beam (τ, i) 1) z) := by
  have u := s.cross_stage h
  let score : Score f.register (KV 4) :=
    ⟨fun l => f.dAtom l z, fun i => f.eAtom i z, fun j => f.gAtom j z⟩
  have hr : f.road.momentum (f.pay.change τ) z = score.read (f.pay.change τ) :=
    s.won.wake_decompose u
  have P := s.fee_change h
  rw [hr, Score.read_change] at P
  have E : Price (-100 * f.c.ω) ((f.pay.coupon τ).dot score.e) := by
    refine Rivets.price_sum _ (fun i hi => ?_)
    have e := ((s.railsE (u.e i hi)).note one_ne_zero).price
    rw [momentum_note] at e
    exact e.mono (le_trans (by xpay f.c.y.pos []) (s.ee_mem i).1)
  have G : Price (-100 * f.c.ω) ((f.pay.coin τ).dot score.g) :=
    ((s.won.glare_sum s.geometry _).raw_price u.glow).mono (by xpay f.c.y.pos [])
  have D := ((P.sub G).sub E).neg
  rw [add_sub_cancel_right, add_sub_cancel_right, neg_neg] at D
  simp only [momentum_beam]
  exact D

omit h

theorem rig [TransferTheory] [FilterTheory] : f.Rig where
  rock := s.rock
  solo := {
    beam h := s.railsD h
    note i := ⟨_, s.ee_mem i, fun _ h => s.railsE h⟩
    primary h := s.won.primary_solo h
    cross h := s.cross h
    beam_lift := by simp only [momentum_beam]; exact s.won.lift_dAtom s.valid
    note_lift := by simp only [momentum_note]; exact s.won.lift_eAtom
    primary_lift := by simp only [momentum_primary]; exact s.won.lift_gAtom
  }
  here h := s.rig_at h
  lift := s.won.liftMomentumRig s.valid

end Gateway.Sturdy

theorem Wave.provide_rivet [ArcTheory] [MeridianTheory] [PocketTheory]
    [ElemTheory] [TransferTheory] [FilterTheory] : Wave.Rivet where
  rig v w g := Gateway.Sturdy.rig ⟨v, w, g, v.rock⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.F.Wave.provide_rivet

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F
