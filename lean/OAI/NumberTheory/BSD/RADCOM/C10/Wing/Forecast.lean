module

public import OAI.Algebra.Order.MultiplicationBounds
public import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Orbit
public import OAI.NumberTheory.BSD.RADCOM.C10.Wing.Gate
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Transit
import OAI.NumberTheory.BSD.RADCOM.C10.PP.Critical
import OAI.NumberTheory.BSD.RADCOM.C10.Actual.Functor
import OAI.NumberTheory.BSD.RADCOM.HMat.Tactic
import OAI.NumberTheory.BSD.RADCOM.HMat.Schur
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.Diag

/-!
# Critical exit estimates for decoupling

The quantitative kernel estimates are uniform across presentations.
Here convert to rank estimates on terms. We require these estimates
only at fixed r ∈ {θ, r₀, 1}.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10.Wing
open Sheet Filter OAI.NumberTheory.HeckeWeil.AR

variable {s : Kit} {D : Type} [Fintype D] {p : Params D} {a : Tune s p}

theorem scalar_factor {r : ℝ} (hr : 0 < r) :
    (r • (1 : HMat D)).det ^ s.a = factor s D r := by
  rw [HMat.det_smul, HMat.det_one, mul_one, abs_of_pos hr, ← pow_mul,
    Nat.card_eq_fintype_card, Nat.mul_comm, factor]

/-- Uniform tray forecast. -/
def Tune.Forecast (a : Tune s p) (n : ℕ) (r : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (B : Solo I (Leaves D n)) {P : Pins I} {X : HMat I},
    P.Legal X → B.res s.a X = repDiag s.a n (r • 1) →
      |(B.room s P).rk X - factor s D r| ≤ a.η * factor s D r ∧
      ((∀ k, lengths s D n r k ≤ (B.ind k).b) →
        (B.spill s P (lengths s D n r)).rk X ≤ a.η * factor s D r)

variable [s.Law]

theorem Tune.eventually_forecast (a : Tune s p) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ n in atTop, a.Forecast n r := by
  have hc : (r • (1 : HMat D)).PosDef := HMat.posDef_one.smul hr
  have hd : ∀ i, (r • (1 : HMat D)).diagonal i ≤ r := by
    intro i; rw [HMat.diagonal_smul,HMat.diagonal_one,mul_one]
  have he := mul_pos a.η_pos (factor_pos s D hr)
  filter_upwards [s.eventually_len_tray hc he, s.eventually_ker_tray hc hr hd he]
    with n h₁ h₂ I _ B P X hx hb
  obtain ⟨c,w⟩ := hx.exists_ctx s
  constructor
  · have h := h₁ B w hb
    rw [scalar_factor hr] at h
    apply le_of_mul_le_mul_left _ (w.pos_core s)
    conv_lhs => lhs; rw [← abs_of_pos (w.pos_core s)]
    rw [← abs_mul, mul_sub, ← w.len_eval hx, mul_comm _ (a.η * _)]
    exact h
  · intro fits
    apply le_of_mul_le_mul_left _ (w.pos_core s)
    rw [← w.len_eval hx, B.eval_spill, mul_comm _ (a.η * _)]
    exact h₂ B w hb (fun _ => le_rfl) (fun k => (fits k).trans (B.ind k).fits)

namespace Rig

variable {f : Frame D} (o : Rig f a)

/-- Gate exit uses a parameter slightly larger than critical. -/
def param : ℝ := o.l ^ 2 * a.θ

abbrev ink : o.R.J ↪ ℕ :=
  ⟨_,(Countable.exists_injective_nat _).choose_spec⟩

theorem gate_on :
    s.pinProject o.R (pinTint o.ink) (fun _ => o.param) :ₒ
      s.plate o.R (pinTint o.ink) ⟶ s.pinWindows o.R (pinTint o.ink) (fun _ => o.param) :=
  s.pinProject_on ..

abbrev gate : Gate s o.P o.R o.Q :=
  ⟨o.split, o.ink, _, _, gate_on o⟩

omit [s.Law] in
private theorem param_mem (a : Tune s p) {l : ℝ} (hl : l ∈ Set.Ioc (0 : ℝ) 1) :
    l ^ 2 * a.θ ∈ Set.Ioc (0 : ℝ) 1 :=
  ⟨mul_pos (pow_pos hl.1 _) a.θ_pos, OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (pow_le_one₀ hl.1.le hl.2) a.θ_pos.le a.θ_one.le⟩

theorem rate {r : ℝ} (hr : 1 ≤ r) (X : HMat f.I) :
    o.gate.rate (o.pre r X) * factor s D r ∈
      Set.Icc (factor s D a.θ) ((1 + a.η) * factor s D a.θ) := by
  have mem : o.param ∈ Set.Ioc (0 : ℝ) 1 := param_mem a o.lmem
  have fw : o.gate.W.rk = factor s D o.param := by
    rw [show o.gate.W.rk = _ from s.rk_pinWindows o.R _ _
      (fun _ => mem.1) (fun _ => mem.2), Finset.prod_const, Finset.card_univ, ← pow_mul]
    rfl
  have e : o.param / o.v r * r = r / a.w r * a.θ := by
    unfold param v
    field_simp [o.lmem.1.ne']
  rw [Gate.rate, fw, pre_res, scalar_factor (o.v_pos hr)]
  unfold factor
  rw [← div_pow, ← mul_pow, e, mul_pow]
  have fp := factor_pos s D a.θ_pos
  exact ⟨le_mul_of_one_le_left fp.le (a.κ_mem hr).1,
    mul_le_mul_of_nonneg_right (a.κ_mem hr).2 fp.le⟩

omit [s.Law] in
private theorem joint {r l : ℝ} (a : Tune s p) (hr : 1 ≤ r) (hl : 0 < l) :
    let C := r • (1 : HMat D)
    let A := (l ^ 2 * a.w r) • (1 : HMat D)
    let G := (l * a.w r) • (1 : QMat D D)
    (A.block G C).PosDef ∧
    ∀ i, (C.schur G.adj A).diagonal i ≤ l ^ 2 * a.θ := by
  have rp := zero_lt_one.trans_le hr
  intro C A G
  have e : C.schur G.adj A = (l ^ 2 * a.θ * (a.w r / r)) • 1 := by
    unfold C G A
    rw [HMat.schur, scalar_inv rp]
    unfold Tune.w
    hmat [rp]
  have z := mul_pos (pow_pos hl 2) a.θ_pos
  constructor
  · have h : (C.block G.adj A).PosDef := by
      rw [HMat.posDef_block_iff, e]
      exact ⟨HMat.posDef_one.smul rp,
        HMat.posDef_one.smul (mul_pos z (div_pos (a.w_pos hr) rp))⟩
    simpa using pd_swap h
  · intro i
    rw [e,HMat.diagonal_smul,HMat.diagonal_one,mul_one]
    exact mul_le_of_le_one_right z.le ((div_le_one rp).mpr (sub_le_self _ a.θ_pos.le))

/-- Gate forecast on a rig. -/
def Safe (r : ℝ) : Prop :=
  ∀ {X}, o.P.Legal (o.pre r X) →
    (o.gate.ker (o.packet.room s o.Q)).rk (o.R.after (o.pre r X)) ≤
      a.η * factor s D a.θ


theorem eventually_safe (f : Frame D) (a : Tune s p)
    {r : ℝ} (hr : 1 ≤ r) {l : ℝ} (hl : l ∈ Set.Ioc (0 : ℝ) 1) :
    ∀ᶠ n in atTop, ∀ d, a.Tall n d → (⟨l,hl,n,d⟩ : Rig f a).Safe r := by
  have he := mul_pos (factor_pos s D (mul_pos (pow_pos hl.1 2) (a.w_pos hr)))
    (mul_pos a.η_pos (factor_pos s D a.θ_pos))
  obtain ⟨hp,diag⟩ := joint a hr hl.1
  filter_upwards [s.eventually_ker_pin hp (param_mem a hl) diag he] with n hn d tall
  let o : Rig f a := ⟨l,hl,n,d⟩
  change o.Safe r
  intro X hx
  obtain ⟨c,b,⟨j⟩,w⟩ := o.gate.t.exists_pair_weighs s o.gate.α hx
  have hh : o.packet.res s.a (o.pre r X) = repDiag s.a o.n (r • 1) :=
    Tune.probes_res tall (o.pre_spot r X)
  have h := hn o.R.mat j o.packet w (o.pre_res r X) (o.pre_cross r X) hh
  have res := o.pre_res_pos (X := X) hr
  have wb := j.weighs_after w res
  apply le_of_mul_le_mul_left _ (wb.pos_core s)
  rw [← wb.len_eval (o.split.legal_after hx res), j.len_core s w res,
    pre_res, scalar_factor (o.v_pos hr), mul_assoc, mul_comm (len _)]
  unfold Gate.ker
  rw [j.eval_ker _ o.gate.on.1]
  exact h

end Rig
end OAI.NumberTheory.BSD.RADCOM.C10.Wing
