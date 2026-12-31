module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumProof.DrumSetup
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationTransmission
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.StationSimple
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodePeriodExec

/-!
# Drum chamber input from the station theorems

Provider of the hypotheses gathered in `Setup`, by station convergence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumProof

set_option autoImplicit false

-- Products in the state coefficient package.

set_option synthInstance.maxSize 192

@[expose] public section
noncomputable section
section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.UPar

open Stab Ultra Param Ha EAlg WJ Feas _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "lim" => Budget.level YY

private lemma uniform_cue {k : Hy ℕ} {f : Hy Fld} {P : Hy ℝ}
    (s : Std YY P) (pos : Ev (0 < P))
    (c : Ev (ContDiff ℝ k f)) (per : Ev (Function.Periodic f (tx P 0)))
    (tiny : ∀ y z : Hy (V 4), NearStd YY y z → NearStd YY 0 (jnorm k f z)) :
    ∃ r : Hy ℝ, r ≺[lim] 1 ∧
      ∀ x : Hy (V 4), Ev (sp x ∈ ki) → JetAt lim k r f x := by
  have cp : Ev (IsCompact (plinth P ki)) :=
    .of_forall (fun [_i : UIdx] => plinth_compact (isCompact_rad_le _))
  have peak : Ev (∃ z ∈ plinth P ki, IsMaxOn (jnorm k f) (plinth P ki) z) := by
    filter_upwards [pos, c, cp] with i p d h
    have nz : (plinth P ki).Nonempty :=
      ⟨_, ⟨(0, 0), ⟨⟨le_rfl, p.le⟩, by simp [ki]; norm_num⟩, rfl⟩⟩
    exact h.exists_isMaxOn nz fun _ _ => d.contDiffAt.continuousAt_jnorm.continuousWithinAt
  obtain ⟨z, hz⟩ := ev_exists.mp peak
  obtain ⟨y, -, near⟩ := NearStd.of_compact (s.map (plinth · ki)) cp hz.left
  refine ⟨jnorm k f z, ?_, fun x hx => ⟨c.mono (·.contDiffAt), ?_⟩⟩
  · simpa [abs_of_nonneg (jnorm_nonneg ..)] using (tiny y z near).close
  · apply Budget.Bound.of_le (.of_forall (jnorm_nonneg ..))
    filter_upwards [pos, hz, per, hx] with i p h a g
    obtain ⟨x', e, eq⟩ := exists_plinth (periodic_jnorm a k) p g
    exact eq ▸ h.2 e

private lemma health_ok : Ev ((health+200) ≤ Param.S - 200) := by
  unfold health
  upar

open Cal

variable [Device] [Program] [Bench] [Stock] [Scope]
variable [Venue] [Display] [Studio] [Master] [DeviceOK]

private lemma master_period : Ev (Scope.P generic = cal.P) := by
  filter_upwards [Master.generic, Master.period, cal_P] with i e p q
  rw [← e] at p
  exact p.trans q.symm

section

variable [SiteCore] [SiteData] [CoreSeed] [Channel]
variable [StockOK] [SurfaceChannel]

private lemma near_ticket {tk : Hy Station} {q : Hy Req}
    (h : InHalo YY current (tk, q)) : NearTicket tk := by
  have c : Ev (∀ᶠ a in current, ContDiff ℝ (health+200 : ℕ) (uT a.1)
      ∧ Scope.P a.1 = Scope.P generic
      ∧ Scope.scene a.1 = bare
      ∧ Function.Periodic (Scope.u a.1) (Scope.P generic)) := by
    filter_upwards [SurfaceChannel.now, health_ok] with i s k
    filter_upwards [s.eventually, s.period, s.scene] with t b e f
    exact ⟨b.cd_u.of_le (Nat.cast_le.mpr k), e, f.trans s.center.west, e ▸ b.per_u⟩
  have c' := h.ev ?_ c
  swap
  · unfold bare booth
    ustd [StockOK.std_generic, std_health]
  refine ⟨?_, c'.right.right.left, ?_, c'.left, ?_⟩
  · filter_upwards [c'.right.left, master_period] with i p q using p.trans q
  · filter_upwards [c'.right.right.right, master_period] with i p e
    exact e ▸ p
  · refine uniform_cue (StockOK.std_generic.map Scope.P)
      (SurfaceChannel.now.mono (·.center.P_pos)) ?_ ?_ ?_
    · filter_upwards [c'.left, SurfaceChannel.now, health_ok] with i p s k
      exact p.sub (s.center.cd_u.of_le (Nat.cast_le.mpr k))
    · filter_upwards [c'.right.right.right, SurfaceChannel.now] with i p s
      exact (periodic_uncurry p).sub (periodic_uncurry s.center.per_u)
    · intro y z n
      refine (h.prod n.halo).lim
        (f := fun p => jnorm (health+200) (uT p.1.1 - uT generic) p.2)
        (by ustd [std_health, StockOK.std_generic]) (.const _) ?_
      filter_upwards [SurfaceChannel.now, health_ok] with i s k
      exact (s.u _ (mem_univ _)).tendsto_jnorm_sub (Nat.cast_le.mpr k)

variable [ChannelOK] [Cusp.Engine] [Tracks] [Stage] [Gear.Climate] [TransmissionChannel]

lemma booth_ok : BoothOK where
  std := StockOK.std_generic
  right := by
    filter_upwards [SurfaceChannel.now, master_period] with i s p
    rw [← p]
    exact s.center.cipher.west
  reference := by
    refine near_ticket (q := baseReq) ⟨ChannelOK.current_std, fun _ _ m => ?_⟩
    filter_upwards [ChannelOK.current_center, m] with i h b using h b
  good := TransmissionChannel.now.mono fun t x hx =>
    t.base.duet.play.studio.good (x 0) _ hx
  out := TransmissionChannel.now.mono fun t => t.base.duet.play.studio.out
  damped := by
    filter_upwards [TransmissionChannel.now, master_period] with i t p
    rw [← p]
    exact t.base.duet.shielded.west.damped
  ticket := by
    rintro tk ⟨q, h, e⟩
    have n : InHalo YY current (factory q, q) :=
      ⟨ChannelOK.current_std, ChannelOK.current_near h⟩
    exact near_ticket (q := q) (n.congr (e.mono fun g => Prod.ext g.symm rfl))

end

lemma booth_exec [BoothOK] [Page.Alphabet] [Recorder] [MasterSimple] [RecordPlay]
    [PeriodExec] : BoothExec where
  play _ _ := by
    have le : YY ≤ TicketLvl := by decide
    refine RecordPlay.record cal.P booth ?_ (std_booth.mono le) (std_period.mono le)
      PeriodExec.period
    filter_upwards [master_period, Master.generic, MasterSimple.preset] with i p g h
    rw [← p]
    rw [← g] at h
    exact h.west

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.DrumProof.booth_ok SmoothBranching.CPU.DrumProof.booth_exec

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.DrumProof
