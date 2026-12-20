module

public import OAI.NumberTheory.BSD.RADCOM.C10.Qry.Spectator
import OAI.NumberTheory.BSD.RADCOM.C08.Section.Optimal
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle
import OAI.NumberTheory.BSD.RADCOM.C08.Core.Action
import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Neutral

/-!
# Raw pressure rules

Scaling, and collecting the rules.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet Filter Topology
open scoped Quaternion

namespace Signal
variable {G : QGroup}

/-- Translate a signal. -/
@[expose] noncomputable def rt (s : Signal) (z : Z G) : Signal where
  val i := (s.val i).rt z
  norm_bdd := by
    obtain ⟨C,hC⟩ := s.norm_bdd
    exact ⟨C * ‖z.s‖, fun i => by rw [Pulse.q_rt, norm_mul]; gcongr; exact hC i⟩
  offset_bdd := by
    obtain ⟨C,hC⟩ := s.offset_bdd
    refine ⟨min (C + z.t) 0, fun i => ?_⟩
    by_cases h : s.val i = 0
    · simp [h]
    · rw [Pulse.offset_rt h]
      exact (min_le_left ..).trans (add_le_add_left (hC i) _)

lemma q_rt (s : Signal) (z : Z G) : (s.rt z).q = s.q * z.s :=
  tendsto_nhds_unique ((s.rt z).tendsto_q) (s.tendsto_q.mul_const _)

lemma zero_rt (z : Z G) : (0 : Signal).rt z = 0 :=
  Signal.ext (funext fun _ => Pulse.zero_rt z)

end Signal

namespace Room
variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ} (r : Room W G a)
    [r.Φ.Optimal]

section
variable [r.QueryLaw] (d : Desk) (i : NW)

lemma domain_code (p y) :
    r.Φ.Code (d.board (r.kit i) * y).widen (r.domain d i p y) :=
  (r.zone_code d i p).mul ((W.neutral_widen y).code_full r.Φ)

lemma domain_tr (p y) (z : Z G) :
    r.Φ.tr (d.board (r.kit i) * y).widen (r.domain d i p y) z =
      r.domain d i (fun k => (p k).rt z) y := by
  have h := (r.zone_code d i p).core.tr_mul ((W.neutral_widen y).code_full r.Φ).core z
  rw [r.zone_tr, (W.neutral_widen y).tr_full r.Φ] at h
  exact h

lemma testD_tr (p y) {ι : Type} [Fintype ι] {u : Pens ι W.G.Cut}
    (hp : u.Nonneg)
    (hu : ∀ j, W.Clear (d.board (r.kit i) * y).widen (u.tgt j))
    (z : Z G) (t) :
    (r.testD d i (fun k => (p k).rt z) y).P (u.scale z.R) (z.R*t) =
      z.R * (r.testD d i p y).P u t := by
  have he : r.Φ.trPens (d.board (r.kit i) * y).widen u z = u.scale z.R :=
    Pens.ext rfl (funext fun j => (hu j).tr r.Φ z)
  rw [testD, testD, Deg.P_shift, Deg.P_shift, r.shift_tr, ← mul_add, ← r.domain_tr, ← he]
  exact (r.domain_code d i p y).P_tr_le hp (fun j => (hu j).code _) z _

end

variable [UPTheory] [r.Good] [r.limit.PPRank] [r.limit.PPLaw] [r.Moments]

theorem R_tr {I ι : Type} [Fintype I] [Fintype ι] {P : Pins I} {Y : r.limit.N.Ob}
      {X} (hx : P.Legal X) (q : I → Signal) {p : Pens ι (Term r.limit P Y)}
      (hp : p.Nonneg) (z : Z G) (t) :
    r.limit.R X (fun k => (q k).rt z) (p.scale z.R) (z.R*t) =
      z.R * r.limit.R X q p t := by
  obtain ⟨c,hc,σ,hσ,rfl⟩ := exists_ctx_signal r.limit hx q
  obtain ⟨y,hy⟩ := UP.RepOb.exists_rep Y
  have hu j := r.repTerm_rep c hy (p.tgt j)
  apply mul_left_cancel₀ (hc.pos_core r.limit).ne'
  have hz k (hk : k ∉ Set.range c.incl.anc) : (σ k).rt z = 0 := by
    rw [hσ k hk, Signal.zero_rt]
  refine tendsto_nhds_unique
    (r.testD_pressure hx hc (fun k => (σ k).rt z) hz hy (hp.scale z.R_pos.le) (z.R*t) hu) ?_
  rw [mul_left_comm _ z.R]
  refine ((r.testD_pressure hx hc σ hσ hy hp t hu).const_mul z.R).congr' ?_
  filter_upwards [eventually_all.mpr (fun j => (hu j).le)] with i hi
  let u := realPens p.w (fun j => r.repTerm c y (p.tgt j)) i
  exact (r.testD_tr c.toDesk i (ask σ i) (y i) (u := u) hp
    (fun j => W.clear_νη (hi j)) z t).symm

theorem rawPress [TensorPressureTheory] : r.limit.RawPress where
  star_raw hx _ p _ hb _ fit k := r.star_raw_result hx p hb fit k
  R_spectator u _ _ hx _ hz q _ hp t := r.spectator_result u hx hz q hp t
  R_amp hx q _ hp t Z := r.amp_result hx q hp t Z
  opt_R hx q _ hp t := (r.profile_result hx q hp t).1
  le_R_top hx q _ hp t := (r.profile_result hx q hp t).2
  R_scale hx q _ hp t c hc := by
    let z : Z G := Z.tau (Real.log c * 2)
    have hs : z.s = (c : ℍ) := by
      rw [Z.s_tau, mul_div_cancel_right₀ _ (by norm_num), Real.exp_log hc]
    have hd : z.R = c^2 := by rw [← z.normSq_s, hs, Quaternion.normSq_coe, sq]
    rw [← hd]
    refine ⟨fun k => (q k).rt z, fun k h => by simp only [h, Signal.zero_rt],
      QMat.ext (fun i j => ?_), r.R_tr hx q hp z t⟩
    rw [sigCol_apply, Signal.q_rt, hs, Quaternion.mul_coe_eq_smul, QMat.smul_apply, sigCol_apply]

end Room
end OAI.NumberTheory.BSD.RADCOM.C10
