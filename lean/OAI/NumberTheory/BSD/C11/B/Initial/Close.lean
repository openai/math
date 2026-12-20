module

public import OAI.NumberTheory.BSD.C11.B.Initial.Entry
public import OAI.NumberTheory.BSD.C11.B.Initial.Run
public import OAI.NumberTheory.BSD.MRP.Rich
import OAI.NumberTheory.BSD.C11.B.Initial.Campaign
import OAI.NumberTheory.BSD.C11.B.Initial.Fisher
import OAI.NumberTheory.BSD.C10.Local.Letter
import OAI.NumberTheory.BSD.C10.Local.Mass
import OAI.NumberTheory.BSD.C10.Local.Noise
import OAI.NumberTheory.ShaFiniteness.Flags.LevelsLaw
import OAI.NumberTheory.BSD.C05.Sep.FlagLink
import OAI.NumberTheory.BSD.C05.Flags.SectorTransfer
import OAI.NumberTheory.RankCircuits.Cash
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.Cat.TensorBasic

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.Startup
open HeckeWeil.AR ShaFiniteness ShaFiniteness.Stage ShaFiniteness.Stage.Obj Entry C10

variable {C : Stage} [C.Full] [C.Tensor]

structure Ticket (s : Sites C) (K τ : ℝ) (n : ℕ) (T : Table)
    (coeff : T.Row → C.Obj) where
  hs : s.Good
  hK : 1 ≤ K
  hτ : 0 < τ
  weights : 0 < (T.letter coeff).weight → (T.letter coeff).Good
  row (θ a) : ((T.letter coeff).rowObj s θ a).vol =
    (coeff a).vol * Fisher.density s (T.sched.mate a) θ
  F : ∀ θ, ((T.letter coeff).sumObj s θ).Flt
  refMean : T.Row → ℝ
  wins : Wins s.noise K τ n T.loss (fun θ => stats n T.π refMean (F θ))
  g : Levels
  levels (θ) : g.Supports (F θ)
  cap (θ) : InCap (-(K*√n)) (K*√n) (F θ)
  adm (t : ℝ) : (T.letter coeff).Adm s (fun θ => cut (F θ) t)

variable {s : Sites C} {K τ ε : ℝ} {n : ℕ} {T : Table} {coeff : T.Row → C.Obj}

namespace Ticket

variable (u : Ticket s K τ n T coeff)
include u

lemma mass_pos : 0 < (T.letter coeff).mass s := u.wins.pos

lemma exists_pos : ∃ a, 0 < (coeff a).vol := by
  by_contra! h
  have hh a := le_antisymm (h a) (coeff a).vol_nonneg
  apply u.mass_pos.ne'
  simp [Letter.mass, Letter.sumObj, vol_pi, u.row, hh, Noise.E]

lemma good : (T.letter coeff).Good := by
  apply u.weights
  obtain ⟨a,ha⟩ := u.exists_pos
  exact Finset.sum_pos' (fun _ _ => vol_nonneg _) ⟨a, Finset.mem_univ _, ha⟩

lemma vol_pos (θ) : 0 < ((T.letter coeff).sumObj s θ).vol := by
  obtain ⟨a,ha⟩ := u.exists_pos
  rw [Letter.sumObj, vol_pi]
  refine Finset.sum_pos' (fun _ _ => vol_nonneg _) ⟨a, Finset.mem_univ _, ?_⟩
  rw [u.row]
  exact mul_pos ha (Fisher.density_pos s _ u.hs θ)

def packet (t : ℝ) : (T.letter coeff).Family s := fun θ => cut (u.F θ) t
def size (t : ℝ) (θ) := len (u.packet t θ)
def charge (θ) := len (u.F θ)
def stepSize (i : Fin u.g.n) (θ) := u.g.jump i * u.size (u.g i.succ) θ

lemma charge_eq : u.charge = fun θ =>
    u.g.lo * ((T.letter coeff).sumObj s θ).vol + ∑ i, u.stepSize i θ :=
  funext fun θ => by
    rw [charge, (u.levels θ).len_eq]
    rw [rate_F]
    rfl

lemma cont_vol : Continuous (fun θ => ((T.letter coeff).sumObj s θ).vol) :=
  ((T.letter coeff).Adm_top s).continuous_len u.hs

lemma cont_size (t) : Continuous (u.size t) := (u.adm t).continuous_len u.hs

lemma cont_stepSize (i) : Continuous (u.stepSize i) :=
  continuous_const.mul (u.cont_size _)

lemma cont_charge : Continuous u.charge := by
  rw [u.charge_eq]
  exact (continuous_const.mul u.cont_vol).add (continuous_finsetSum _ (fun i _ => u.cont_stepSize i))

lemma fisher :
    Fisher.tilt s (fun θ => ((T.letter coeff).sumObj s θ).vol) = 0 ∧
    |Fisher.tilt s u.charge / (T.letter coeff).mass s| ≤
      √(Fisher.variance s) * τ * √n * √T.count :=
  Fisher.estimate s u.hs (f := fun a θ => ((T.letter coeff).rowObj s θ a).vol)
    (fun a => ⟨_, _, funext fun θ => u.row θ a⟩)
    (m := fun θ => ((T.letter coeff).sumObj s θ).vol)
    (fun θ => vol_pi _) u.vol_pos u.cont_charge u.refMean
    T.card_le u.hτ.le (by positivity) u.wins.mse

lemma tilt_charge :
    Fisher.tilt s u.charge =
      ∑ i, u.g.jump i * Fisher.tilt s (u.size (u.g i.succ)) := by
  rw [u.charge_eq, Fisher.tilt_add, Fisher.tilt_const_mul, u.fisher.1,
    mul_zero, zero_add, Fisher.tilt_sum s u.cont_stepSize]
  · exact Finset.sum_congr rfl (fun i _ => Fisher.tilt_const_mul s _ _)
  · exact continuous_const.mul u.cont_vol
  · exact continuous_finsetSum _ (fun i _ => u.cont_stepSize i)

variable {M : Stage} [M.Full] {b : T.Row → M.Obj}
  (R : Readout s (T.letter coeff) b)

/-- Readout before adding spectator. -/
def x : (M.pi b).Flt :=
  u.g.flag (fun i => R.read (u.packet (u.g i.succ)))

lemma levels_x : u.g.Supports (u.x R) := u.g.supports_flag _

lemma cut_x (t : ℝ) : cut (u.x R) t = R.read (u.packet t) := by
  induction t using u.g.cases with
  | @lo t h =>
    have eq : u.packet t = ⊤ := funext fun θ => (u.levels θ).lo h
    rw [(u.levels_x R).lo h, eq, R.read_top]
  | @hi t h =>
    have eq : u.packet t = ⊥ := funext fun θ => (u.levels θ).hi h
    rw [(u.levels_x R).hi h, eq, R.read_bot]
  | @gap t i hl hr =>
    have eq : u.packet t = u.packet (u.g i.succ) :=
      funext fun θ => (u.levels θ).gap i hl hr
    rw [(u.levels_x R).gap i hl hr, eq, x, u.g.cut_flag]
    intro j k h
    exact R.read_mono (u.adm _) (u.adm _) (fun θ => u.g.sample_anti (u.F θ) h)

lemma tracks :
    (Tracks.integral (s.noise.prod _) ((T.letter coeff).mass s)).Input u.g u.F (u.x R) where
  src := u.levels
  tgt := u.levels_x R
  mask t S := by
    have hm := (T.letter coeff).Adm_mask s S
    have h := (u.adm t).inf hm
    refine ⟨s.noise.integrable (h.continuous_len u.hs), ?_⟩
    have hp : (T.letter coeff).Adm s (u.packet t) := u.adm t
    rw [u.cut_x, ← R.read_mask, ← R.read_inf hp hm]
    exact R.len_read h
  perm σ t t' := by
    refine ⟨s.noise.integrable ((u.adm t).continuous_permLen (u.adm t') u.hs σ), ?_⟩
    rw [u.cut_x, u.cut_x]
    exact R.permLen_read (u.adm t) (u.adm t') σ

lemma pooled :
    (n : ℝ) / bound K ≤ (sectors b).pooled n T.π (u.x R) := by
  rw [((u.tracks R).pooled n T.π).2]
  exact (le_div_iff₀ u.mass_pos).mpr u.wins.width

lemma cost : permCost T.π (u.x R) ≤ bound K := by
  rw [((u.tracks R).cost T.π).2]
  exact (div_le_iff₀ u.mass_pos).mpr u.wins.cost

variable [M.Tensor] [M.TensorVol] (Y : M.Obj)

def y : ((M.pi b) ⊗ₒ Y).Flt := Y.tensRight.mapF (u.x R)

lemma cut_y (t) : cut (u.y R Y) t = R.padded Y (u.packet t) := by
  rw [y, AddFun.cut_mapF, tensRight_cut, u.cut_x]
  rfl

lemma levels_y : u.g.Supports (u.y R Y) := by
  intro t t' h
  have h' : u.packet t = u.packet t' := funext fun θ => u.levels θ h
  rw [u.cut_y, u.cut_y, h']

lemma cap_y : InCap (-(bound K * √n)) (bound K * √n) (u.y R Y) := by
  have h := mul_le_mul_of_nonneg_right (le_bound u.hK) (Real.sqrt_nonneg (n:ℝ))
  constructor
  · have eq : u.packet (-(bound K * √n)) = ⊤ :=
      funext fun θ => (u.cap θ).cut_top (neg_le_neg h)
    rw [anchor_le_iff, u.cut_y, Readout.padded, eq, R.read_top]
    simp
  · rw [le_anchor_iff]
    intro t ht
    have eq : u.packet t = ⊥ := funext fun θ => (u.cap θ).cut_bot (h.trans_lt ht)
    rw [u.cut_y, Readout.padded, eq, R.read_bot]
    simp

lemma stable (t : ℝ) (f : Y ⟶ₒ Y) :
    ((M.pi b).id ⊗ₕ f).map (cut (u.y R Y) t) ≤ cut (u.y R Y) t := by
  rw [u.cut_y, Readout.padded, Hom.map_tens]
  exact Cut.tens_mono (by simp) le_top

variable {R Y} {D : QDegree T.Ax (((M.pi b) ⊗ₒ Y).Cut)}
  (htop : D.d ⊤ = 0) (hR : R.Estimates Y D)
include hR

/-- The centered score bound on each padded cut. -/
lemma cut_bound (t : ℝ) :
    Fisher.tilt s (u.size t) / (T.letter coeff).mass s ≤
      ∑ i, (D.probe (QCol.e i)).d (cut (u.y R Y) t) := by
  have hadm : (T.letter coeff).Adm s (u.packet t) := u.adm t
  rw [Letter.mass, Fisher.tilt_centered s (u.cont_size t) u.cont_vol
    u.fisher.1 u.mass_pos.ne', u.cut_y]
  apply Finset.sum_le_sum
  intro i _
  rw [D.d_probe, QHerm.eval_e]
  have h := hR.diag i hadm
  rw [R.len_read hadm] at h
  exact h

include htop

lemma spread_bound :
    Fisher.tilt s u.charge / (T.letter coeff).mass s ≤
      ∑ i, spread (D.probe (QCol.e i)).d (u.y R Y) := by
  have h0 i : (D.probe (QCol.e i)).d ⊤ = 0 := by rw [D.d_probe, htop]; simp
  have eq i := (u.levels_y R Y).spread_eq (D.probe (QCol.e i)).d_bot
  simp only [eq, h0, mul_zero, zero_add]
  rw [u.tilt_charge, Finset.sum_div, Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_div_assoc, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (u.cut_bound hR _) (u.g.jump_pos j).le

lemma lower {q : QHerm Bool} (ha : 1 / 40 ≤ Table.amplitude q)
    (hε : 20 * √(Fisher.variance s) * τ ≤ ε) :
    -(ε * √n) ≤ T.htrace q D (u.y R Y) := by
  rw [Table.htrace]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((abs_le.mp u.fisher.2).1.trans (u.spread_bound htop hR)) (sq_nonneg _))
  have hc := Real.sqrt_pos.2 T.count_pos
  have ha0 : 0 < Table.amplitude q := lt_of_lt_of_le (by norm_num) ha
  have ha' : T.scale q ^ 2 * √T.count ≤ 20 := by
    rw [T.scale_sq, inv_mul_le_iff₀ (by positivity)]
    cash
  have := u.hτ
  cash

end Ticket

omit [C.Full] in
lemma exists_tol (s : Sites C) (hε : 0 < ε) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ τ ^ 2 ≤ ε ∧
      20 * √(Fisher.variance s) * τ ≤ ε := by
  let v := 20 * √(Fisher.variance s)
  have hv : 0 ≤ v := by unfold v; positivity
  let τ := ε / (1 + ε + v)
  have hp : 0 < τ := by unfold τ; positivity
  have eq : τ * (1 + ε + v) = ε := div_mul_cancel₀ _ (by positivity)
  have h1 : τ ≤ 1 := by
    unfold τ
    exact (div_le_one (by positivity)).mpr (by linarith)
  refine ⟨τ, hp, h1, ?_, ?_⟩
  · cash
  · change v * τ ≤ ε
    cash

lemma Ticket.enter (u : Ticket s K τ n T coeff)
    (hτ : τ ^ 2 ≤ ε) (hε : 20 * √(Fisher.variance s) * τ ≤ ε) :
    T.Enter s coeff n (bound K) ε where
  good := u.good
  loss := u.wins.small.le.trans hτ
  seed := by
    intro M _ _ _ _ b Y q D R hv htop hR ha
    refine ⟨u.y R Y, ⟨(u.levels_y R Y).simple, ?_, u.cap_y R Y, ?_, ?_,
      u.lower htop hR ha hε⟩, u.stable R Y⟩
    · intro t
      rw [u.cut_y]
      exact hR.reg (u.adm t)
    · rw [Ticket.y, pooled_piTens, hv, one_mul]
      exact u.pooled R
    · rw [Ticket.y, permCost_piTens, hv, one_mul]
      exact u.cost R

omit [C.Tensor] in
lemma stats_map {a b : T.Row → C.Obj} (e : ∀ i, a i ≅ₒ b i)
    (z : T.Row → ℝ) (F : (C.pi a).Flt) :
    stats n T.π z ((Iso.pi e).mapF F) = stats n T.π z F := by
  rw [stats, stats]
  rw [permCost_pi_mapF, pooled_pi_mapF, Iso.len_mapF, ← (Iso.pi e).vol_eq]
  simp only [← (e _).vol_eq]

def build [C.TensorVol] [C.TensorFlat] (v : Draft s K τ n T coeff)
    (hs : s.Good) (hK : 1 ≤ K) (hτ : 0 < τ) :
    Ticket s K τ n T coeff where
  hs := hs
  hK := hK
  hτ := hτ
  weights := v.weights
  row θ a := ((T.letter coeff).vol_rowObj hs θ a).trans (mul_comm ..)
  F θ := (Iso.pi (v.e θ)).mapF (v.F θ)
  refMean := v.refMean
  wins := by simpa only [stats_map] using v.wins
  g := v.g
  levels θ := by
    intro t t' h
    rw [Iso.cut_mapF, Iso.cut_mapF, v.levels θ h]
  cap θ := (Iso.pi _).inCap_mapF (v.cap θ)
  adm t := by simpa only [Iso.cut_mapF] using v.adm t

open Filter in
/-- Closure of the simultaneous selection and readout argument. -/
public theorem entryResult [Freeze] [MRP.RichRecording] : Entry where
  get := by
    intro C _ _ _ _ _ _ rich
    obtain ⟨K, hK, hk⟩ := rich
    refine ⟨bound K, hK.trans (le_bound hK), ?_⟩
    intro s hs ε hε n₀
    obtain ⟨τ, hτ, h1, hsq, hsmall⟩ := exists_tol s hε
    have hc := collect hK hτ h1 ⟨s, hs⟩
    obtain ⟨n, hn, ⟨r⟩, f⟩ := ((eventually_ge_atTop n₀).and (hk.and hc)).exists
    obtain ⟨T, coeff, ⟨v⟩⟩ := f r
    exact ⟨n, hn, T, coeff, (build v hs hK hτ).enter hsq hsmall⟩

end OAI.NumberTheory.BSD.C11.Startup
