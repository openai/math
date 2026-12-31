module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Verify.Geometry
public import OAI.Analysis.AsymptoticField.Param
public import Mathlib.LinearAlgebra.Matrix.DotProduct
import OAI.Analysis.AsymptoticField.Periodic
import OAI.Analysis.AsymptoticField.Transport
import Mathlib.Tactic.LinearCombination

/-!
# Single-layer verification: action integral

We propagate an initial gauge by the action formula. In the collar
this gives a velocity potential. In general it makes the impulse a
transported one-form.
-/

open OAI.Combinatorics.Fin
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Verify

open Set Filter Function
open Analysis.AsymptoticField Endpoint
open scoped Topology FastCol Matrix

variable [Scale]
variable {T : 𝓡} {C R : ℝ} {d : Trial}
variable {t : 𝓡} {a : AsymptoticVector3}

namespace Trial

variable (d)

def rate (p : ST) :=
  let v := d.V p.1 p.2
  (v ⬝ᵥ v) / 2 - d.p p.1 p.2 - d.U ⬝ᵥ v

def changeAction (p : ST) := intervalIntegral d.t₀ p.1 (fun t => d.rate (t, p.2))
def action (p : ST) := d.ψ p.2 + d.changeAction p

/-- Impulse pulled back to labels. -/
def pull (w : AsymptoticVector3) (p : ST) :=
  (d.V p.1 p.2 - d.U) ⬝ᵥ dirDerivWithin univ w (d.Y p.1) p.2 -
    dirDerivWithin univ w (fun a => d.action (p.1, a)) p.2

/-- Gauge difference. -/
def gap (p : ST) := d.action p - d.φ p.1 (d.Y p.1 p.2)

/-- Velocity difference. -/
def jump (t : 𝓡) (a : AsymptoticVector3) := d.V t a - d.v t (d.Y t a)

end Trial

def grad (φ : ST → 𝓡) (p : ST) := cgrad univ (fun x => φ (p.1, x)) p.2

theorem cjet_grad {φ : ST → 𝓡} {p : ST} {B C} (hf : JetBound (cell (-C)) φ p (Real.exp B)) :
    JetBound (cell (-C)) (grad φ) p (Real.exp (B + C)) := by
  refine .pi (by positivity) (fun i => ?_)
  have j := hf.map.dirDerivWithin_ball (Real.exp_pos _) (0, asymptoticUnitVec i)
  rw [Prod.norm_def, norm_zero, norm_asymptoticUnitVec, max_eq_right zero_le_one, one_mul,
    ← Real.exp_sub, sub_neg_eq_add] at j
  refine j.congr ?_
  filter_upwards [hf.reg.eventually] with q hq
  exact hq.dirDerivWithin_right _

namespace Good

variable (h : Good T C R d) {p : ST}
include h

theorem regV : RegularOn (uncurry d.V) (d.slabDom R) :=
  h.regY.sliceCds_left_open openSlabDom.isOpen [1]

theorem jetV (hp : p ∈ d.slabDom R) :
    JetBound (cell (-C)) (uncurry d.V) p (Real.exp (2 * C)) := by
  rw [two_mul]
  have hj := h.jetY hp
  have j := hj.dirDerivWithin_ball (Real.exp_pos _) (1, 0)
  simp only [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one, one_mul,
    ← Real.exp_sub, sub_neg_eq_add] at j
  refine j.congr ?_
  exact hj.reg.eventually.mono fun _ hq => hq.dirDerivWithin_left _

private theorem reg_rate : RegularOn d.rate (d.slabDom R) := by
  unfold Trial.rate
  simp only [div_eq_mul_inv]
  exact (((h.regV.dot h.regV).mul (RegularOn.const _)).sub h.pressure.reg).sub
    ((RegularOn.const _).dot h.regV)

private theorem jet_rate (hp : p ∈ d.slabDom R) :
    JetBound (cell (-C)) d.rate p (Real.exp (4 * C)) := by
  have hj := h.jetV hp
  unfold Trial.rate
  simp only [div_eq_mul_inv]
  refine ((((hj.dot hj).mul (JetBound.const _)).sub (h.pressure.jet _ hp)).sub
    (((JetBound.const _).mono h.norm_U).dot hj)).mono ?_
  rw [norm_inv, norm_ofNat_col, inv_one, mul_one]
  simp only [max_le_iff, ← Real.exp_add, Real.exp_le_exp]
  constructor
  · constructor <;> linarith [h.pos]
  · linarith [h.pos]

private theorem reg_prim : RegularOn (d.changeAction) (d.slabDom R) :=
  h.reg_rate.intervalIntegral_first openI.isOpen openSlab.isOpen ordConnected_Ioo h.start

theorem reg_action : RegularOn d.action (d.slabDom R) :=
  (h.initial.reg.comp RegularOn.id.snd (fun _ hp => hp.2)).add h.reg_prim

theorem jet_action (hp : p ∈ d.slabDom R) :
    JetBound (cell (-C)) d.action p (Real.exp (5 * C)) := by
  have hj : JetBound (cell (-C)) (d.changeAction) p (Real.exp C * Real.exp (4 * C)) := by
    have he : (cell (-C) : Set ST) = Metric.closedBall 0 (Real.exp (-C)) ×ˢ cell (-C) := by
      ext; simp [cell, Prod.norm_def]
    rw [he]
    refine h.reg_rate.cjet_intervalIntegral_first
      openI.isOpen openSlab.isOpen ordConnected_Ioo h.start
      hp ?_ (Real.exp_le_exp.mpr (neg_le_self h.pos.le)) (h.span _ hp.1)
    intro t ht
    rw [← he]
    exact h.jet_rate ⟨ordConnected_Ioo.uIcc_subset h.start hp.1 ht, hp.2⟩
  have hi : JetBound (cell (-C)) (fun p => d.ψ p.2) p (Real.exp C) :=
    (h.initial.jet _ hp.2).comp jetSnd
  refine (hi.add hj).mono ?_
  rw [← Real.exp_add]
  exact max_le (Real.exp_le_exp.mpr (by linarith [h.pos]))
    (Real.exp_le_exp.mpr (by linarith))

theorem action_dt (hp : p ∈ d.slabDom R) :
    HasRegularDerivAlongAt p.1 1 (fun t => d.action (t, p.2)) (d.rate p) := by
  have hn : NearlyInternalOn (fun t => d.rate (t, p.2)) d.I := h.reg_rate.ni.holdRight hp.2
  refine ⟨(h.jet_action hp).reg.holdRight, ?_⟩
  rw [dirDerivWithin_univ]
  exact (((hasDerivWithinAt_intervalIntegral ordConnected_Ioo hn h.start hp.1).hasDerivAt
    (openI.isOpen.mem_nhds hp.1)).const_add (d.ψ p.2)).deriv

omit h in
theorem action_initial (a : AsymptoticVector3) : d.action (d.t₀, a) = d.ψ a := by
  simp [Trial.action, Trial.changeAction]

private theorem rate_space (ht : t ∈ d.I) (ha : a ∈ d.slab R) (w) :
    dirDerivWithin univ w (fun z => d.rate (t, z)) a =
      (d.V t a - d.U) ⬝ᵥ dirDerivWithin univ w (d.V t) a - dirDerivWithin univ w (d.p t) a := by
  have hv : RegularAt (d.V t) a := (h.jetV (p := (t, a)) ⟨ht, ha⟩).reg.holdLeft
  have hp : RegularAt (d.p t) a := (h.pressure.jet (t, a) ⟨ht, ha⟩).reg.holdLeft
  have hd := hv.cdat w
  refine ((((hd.dot hd).div_const 2).sub (hp.cdat w)).sub
    ((HasRegularDerivAlongAt.const d.U).dot hd)).eqn.trans ?_
  rw [zero_dotProduct, dotProduct_comm (dirDerivWithin ..), sub_dotProduct]
  ring

private theorem reg_pull (w) : RegularOn (d.pull w) (d.slabDom R) :=
  ((h.regV.sub (RegularOn.const _)).dot (h.regY.sliceCds_right_open openSlabDom.isOpen [w])).sub
    (h.reg_action.sliceCds_right_open openSlabDom.isOpen [w])

theorem pull_dt (ht : t ∈ d.active) (ha : a ∈ layer R)
    (hm : t ∈ times T ∨ a ∉ d.coreSet) (w) :
    HasRegularDerivAlongAt t 1 (fun s => d.pull w (s, a)) 0 := by
  have hp : (t, a) ∈ d.slabDom R := ⟨ht.1, h.wider ha⟩
  have hv : RegularAt (d.V · a) t := (h.jetV hp).reg.holdRight
  have hY := (h.jetY hp).reg
  have hdY : HasRegularDerivAlongAt t 1 (fun s => dirDerivWithin univ w (d.Y s) a)
    (dirDerivWithin univ w (d.V t) a) :=
    ⟨(hY.reg_cds_right [w]).holdRight, hY.dirDerivWithin_swap _ _⟩
  have hr := (h.jet_action hp).reg
  have hd : HasRegularDerivAlongAt t 1 (fun s => dirDerivWithin univ w (fun z => d.action (s, z)) a)
      (dirDerivWithin univ w (fun z => d.rate (t, z)) a) := by
    refine ⟨(hr.reg_cds_right [w]).holdRight,
      (hr.dirDerivWithin_swap 1 w).trans (dirDerivWithin_congr_near ?_ w)⟩
    filter_upwards [openSlab.isOpen.mem_nhds hp.2] with z hz
    exact (h.action_dt (p := (t, z)) ⟨ht.1, hz⟩).eqn
  refine ((((hv.cdat 1).sub (HasRegularDerivAlongAt.const d.U)).dot hdY).sub hd).of_eq ?_
  rw [sub_zero, h.momentum _ ht _ ha hm, h.rate_space ht.1 hp.2]
  abel

theorem sweep (ht : t ∈ d.active) : uIcc d.t₀ t ⊆ d.active :=
  (ordConnected_Ioo.inter ordConnected_Ici).uIcc_subset ⟨h.start, le_rfl⟩ ht

theorem action_space (ht : t ∈ d.active) (ha : a ∈ layer R)
    (ho : a ∉ d.coreSet) (w) :
    dirDerivWithin univ w (fun z => d.action (t, z)) a =
      (d.V t a - d.U) ⬝ᵥ dirDerivWithin univ w (d.Y t) a := by
  have hi : d.pull w (d.t₀, a) = 0 := by
    unfold Trial.pull
    rw [show (fun z => d.action (d.t₀, z)) = d.ψ from funext action_initial,
      h.launch _ ha ho, sub_self]
  have hn : NearlyInternalOn (fun t => d.pull w (t, a)) (uIcc d.t₀ t) :=
    ((h.reg_pull w).ni.holdRight (h.wider ha)).mono fun _ hs => (h.sweep ht hs).1
  refine (sub_eq_zero.mp ((hn.eq_of_deriv_zero ?_).trans hi)).symm
  exact fun s hs => (h.pull_dt (h.sweep ht hs) ha (.inr ho) w).hasDerivAt.hasDerivWithinAt

/-! ## Comparison on the interfaces -/

theorem jetVac (ht : t ∈ d.active) {x} (hx : x ∈ d.vacuum R t) :
    JetBound (cell (-C)) (uncurry d.v) (t, x) (Real.exp (2 * C)) := by
  have hj := cjet_grad (h.vacJet _ ht _ hx)
  rw [two_mul]
  exact ((JetBound.const d.U).add hj).mono (max_le (h.norm_U.trans
    (Real.exp_le_exp.mpr (by linarith [h.pos]))) le_rfl)

theorem past_gap : RegPast d.gap (d.active ×ˢ faces R) := by
  obtain ⟨S, ho, hr, hm⟩ := h.vacReg
  refine ⟨d.slabDom R ∩ d.path ⁻¹' S, ?_, ?_, ?_⟩
  · exact h.regPath.continuousOn.isOpen_inter_preimage openSlabDom.isOpen ho
  · exact fun _ hp => ⟨⟨hp.1.1, h.wider (faceLayer hp.2)⟩, hm _ hp.1 _ (h.faceVac hp.1.1 hp.2)⟩
  · exact (h.reg_action.mono inter_subset_left).sub
      (hr.comp (h.regPath.mono inter_subset_left) (fun _ h => h.2))

theorem gap_initial (ha : a ∈ faces R) : d.gap (d.t₀, a) = 0 := by
  rw [Trial.gap, action_initial, h.trace _ ha, sub_self]

private theorem dirDerivWithin_gap (ht : t ∈ d.active) (ha : a ∈ faces R) (v w) :
    dirDerivWithin univ (v, w) d.gap (t, a) =
      dirDerivWithin univ (v, w) d.action (t, a) -
        dirDerivWithin univ (v, dirDerivWithin univ (v, w) (uncurry d.Y) (t, a))
          (uncurry d.φ) (t, d.Y t a) := by
  have hp : (t, a) ∈ d.slabDom R := ⟨ht.1, h.wider (faceLayer ha)⟩
  have hy : HasRegularDerivAlongAt (t, a)
    (v, w) d.path (v, dirDerivWithin univ (v, w) (uncurry d.Y) (t, a)) :=
    HasRegularDerivAlongAt.id.fst.prod ((h.jetY hp).reg.cdat _)
  have hf := (h.vacJet _ ht _ (h.faceVac ht.1 ha)).reg
  exact (((h.jet_action hp).reg.cdat _).sub (hy.after _ hf)).eqn

omit h in
private theorem vac_dot (t x r) :
    dirDerivWithin univ r (d.φ t) x = (d.v t x - d.U) ⬝ᵥ r := by
  rw [Trial.v, add_sub_cancel_left, cgrad_dotProduct]

theorem gap_dt (ht : t ∈ d.active) (ha : a ∈ faces R) :
    dirDerivWithin univ (1, 0) d.gap (t, a) = (d.jump t a ⬝ᵥ d.jump t a) / 2 := by
  have hp : (t, a) ∈ d.slabDom R := ⟨ht.1, h.wider (faceLayer ha)⟩
  have hf := (h.vacJet _ ht _ (h.faceVac ht.1 ha)).reg
  rw [h.dirDerivWithin_gap ht ha, ← (h.jet_action hp).reg.dirDerivWithin_left,
    (h.action_dt hp).eqn, ← (h.jetY hp).reg.dirDerivWithin_left,
    hf.dirDerivWithin_pair]
  unfold Trial.jump Trial.rate
  dsimp only [uncurry]
  rw [← Trial.V, vac_dot]
  simp only [dotProduct_sub, sub_dotProduct]
  rw [dotProduct_comm (d.V t a) (d.v _ _)]
  have hd := h.dynamic _ ht _ ha
  dsimp only at hd
  linarith only [hd]

theorem gap_space (ht : t ∈ d.active) (ha : a ∈ faces R) (w) :
    dirDerivWithin univ (0, w) d.gap (t, a) = d.jump t a ⬝ᵥ dirDerivWithin univ w (d.Y t) a := by
  have hp : (t, a) ∈ d.slabDom R := ⟨ht.1, h.wider (faceLayer ha)⟩
  have hf := (h.vacJet _ ht _ (h.faceVac ht.1 ha)).reg
  rw [h.dirDerivWithin_gap ht ha, ← (h.jet_action hp).reg.dirDerivWithin_right,
    h.action_space ht (faceLayer ha) (rim_out (h.rim_face ha)),
    ← (h.jetY hp).reg.dirDerivWithin_right, ← hf.dirDerivWithin_right]
  dsimp only [uncurry]
  rw [vac_dot, Trial.jump, ← sub_dotProduct, sub_sub_sub_cancel_right]

/-- Gap transported along a tangent direction, with bounded speed. -/
theorem gap_tangent (ht : t ∈ d.active) (ha : a ∈ faces R) :
    ∃ w, ‖w‖ ≤ Real.exp (7 * C) ∧ dirDerivWithin univ w rad a =
      0 ∧ dirDerivWithin univ (1, w) d.gap (t, a) = 0 := by
  obtain ⟨w, hw, he⟩ := h.kinematic _ ht _ ha
  change d.jump t a = _ at he
  have hp : (t, a) ∈ d.slabDom R := ⟨ht.1, h.wider (faceLayer ha)⟩
  have hj : ‖d.jump t a‖ ≤ Real.exp (2 * C) :=
    um_sub (h.jetV hp).norm (h.jetVac ht (h.faceVac ht.1 ha)).norm
  have hl := (h.fiber hp).lower_fiber w
  rw [← Real.exp_nat_mul] at hl
  rw [← (h.jetY hp).reg.dirDerivWithin_right] at hl
  refine ⟨(-1 / 2 : 𝓡) • w, ?_, by rw [dirDerivWithin_smul_dir, hw, smul_zero], ?_⟩
  · rw [norm_smul, norm_div, norm_neg, norm_one, norm_ofNat_col, div_one, one_mul,
      show 7 * C = 5 * C + 2 * C by ring, Real.exp_add]
    rw [he] at hj
    exact hl.trans (mul_le_mul_of_nonneg_left hj (Real.exp_pos _).le)
  · rw [show ((1 : 𝓡), (-1 / 2 : 𝓡) • w) = (1, 0) + (-1 / 2 : 𝓡) • (0, w) by simp,
      dirDerivWithin_add_dir, dirDerivWithin_smul_dir,
        h.gap_dt ht ha, h.gap_space ht ha, he, smul_eq_mul]
    ring

end Good

/-! ## Interface transport

Use a finite-speed uniqueness estimate directly on the trace on
each seam, parametrized by angle and axial coordinate. -/

namespace Seam

abbrev Vars := 𝓡 × 𝓡 × 𝓡

def spin (a : AsymptoticVector3) (p : Vars) : ST :=
  (p.1, ![ccos p.2.1 * a 0 - csin p.2.1 * a 1,
    csin p.2.1 * a 0 + ccos p.2.1 * a 1, a 2 + p.2.2])

def slide (a : AsymptoticVector3) (u v : 𝓡) : AsymptoticVector3 := ![-a 1 * u, a 0 * u, v]

theorem spin_base : spin a (t, 0, 0) = (t, a) := by
  ext i
  · rfl
  · cases i using cases_fin_three <;> simp [spin]

theorem rad_spin (p) : rad (spin a p).2 = rad a := by
  simp [rad, spin]
  linear_combination (a 0 ^ 2 + a 1 ^ 2) * csin_sq_add_ccos_sq p.2.1

theorem d_spin (p w) :
    HasRegularDerivAlongAt p w (spin a) (w.1, slide (spin a p).2 w.2.1 w.2.2) := by
  unfold spin
  jets
  simp [slide]
  constructor <;> ring

theorem ni_spin : NearlyInternal (spin a) := by
  refine NearlyInternalOn.prod NearlyInternalOn.id.fst ?_
  refine NearlyInternalOn.pi fun i => ?_
  cases i using cases_fin_three <;> simp <;> fun_prop

theorem spin_face (hr : 0 < R) (ha : a ∈ faces R) {p : Vars}
    (hz : ‖p.2.2‖ < Real.exp R) :
    (spin a p).2 ∈ faces R := by
  have he := rad_spin (a := a) p
  refine ⟨(pi_norm_lt_iff (Real.exp_pos R)).mpr (fun i => ?_),
    show rad (spin a p).2 ∈ ({0, 1} : Set 𝓡) by rw [he]; exact ha.2⟩
  obtain ⟨h₀, h₁⟩ := rad_bound (he.trans_le (faceLayer ha).2.2)
  cases i using cases_fin_three
  · exact h₀.trans_lt (Real.one_lt_exp_iff.mpr hr)
  · exact h₁.trans_lt (Real.one_lt_exp_iff.mpr hr)
  · exact um_add_lt ((norm_le_pi_norm _ _).trans_lt ha.1) hz

theorem params (ha : a ∈ faces R) {w} (hw : dirDerivWithin univ w rad a = 0) :
    ∃ u v, ‖u‖ ≤ ‖w‖ ∧ ‖v‖ ≤ ‖w‖ ∧ slide a u v = w := by
  rw [drad] at hw
  have hz := (mul_eq_zero.mp hw).resolve_left (by norm_num)
  have hne := (zero_lt_one.trans_le (radius ha)).ne'
  obtain ⟨h₀, h₁⟩ := rad_bound (faceLayer ha).2.2
  refine ⟨(a 0 * w 1 - a 1 * w 0) / (a 0 ^ 2 + a 1 ^ 2), w 2, ?_,
    norm_le_pi_norm _ _, ?_⟩
  · have hr := norm_mono zero_le_one (radius ha)
    rw [norm_one] at hr
    rw [norm_div]
    refine (div_le_self (norm_nonneg _) hr).trans ?_
    exact um_sub (um_mul_left h₀ (norm_le_pi_norm ..)) (um_mul_left h₁ (norm_le_pi_norm ..))
  · ext i
    cases i using cases_fin_three <;> simp [slide]
    · field_simp
      linear_combination -(a 0) * hz
    · field_simp
      linear_combination -(a 1) * hz

theorem tangent (ht : t ∈ times T) (ha : a ∈ faces R) (q) {w}
    (hw : dirDerivWithin univ w rad a = 0) :
    (q, w) ∈ tangentConeAt 𝓡 (times T ×ˢ faces R) (t, a) := by
  obtain ⟨u, v, -, -, rfl⟩ := params ha hw
  have hd := d_spin (a := a) (t, 0, 0) (q, u, v)
  let S := spin a ⁻¹' (times T ×ˢ faces R)
  have hs : S ∈ 𝓝 (t, 0, 0) := by
    have h : spin a (t, 0, 0) ∈ dom T R := by rw [spin_base]; exact ⟨ht, ha.1⟩
    filter_upwards [hd.reg.diff.continuousAt (openDom.isOpen.mem_nhds h)] with p hp
    exact ⟨hp.1, hp.2, show rad (spin a p).2 ∈ ({0, 1} : Set 𝓡) by rw [rad_spin]; exact ha.2⟩
  have htan : (q, u, v) ∈ tangentConeAt 𝓡 S (t, 0, 0) :=
    (tangentConeAt_of_mem_nhds hs).symm.subset trivial
  have h := hd.reg.diff.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone htan
  rw [← dirDerivWithin_univ, hd.eqn, spin_base] at h
  exact tangentConeAt_mono (image_preimage_subset ..) h

theorem crossed : Crossed (times T ×ˢ faces R) := by
  rintro ⟨t, a⟩ ⟨ht, ha⟩
  refine ⟨a, fun w => ?_⟩
  let s := dirDerivWithin univ w.2 rad a / dirDerivWithin univ a rad a
  refine ⟨s, tangent ht ha (w.1 - s • 0) (w := w.2 - s • a) ?_⟩
  rw [dirDerivWithin, map_sub, map_smul, smul_eq_mul]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ (drad_ne ha)).symm

end Seam

namespace Good

open Seam

variable (h : Good T C R d)
include h

theorem seamCrossed : Crossed (d.wet T R ∩ d.dry T R) := by
  rw [h.seam]
  have hf : ∀ p ∈ times T ×ˢ faces R, FiberJet (Real.exp C) (uncurry d.Y) p :=
    fun _ hp => h.fiber (h.slab hp.1 (faceLayer hp.2))
  exact crossed_along Seam.crossed (fun _ hp => (hf _ hp).jetNorm.reg) (fun _ hp => (hf _ hp).bij)

theorem gap_zero (ht : t ∈ d.active) (ha : a ∈ faces R) : d.gap (t, a) = 0 := by
  let S := spin a ⁻¹' (d.active ×ˢ faces R)
  obtain ⟨_, ho, hs, hr⟩ := h.past_gap
  have hn : NearlyInternalOn (d.gap ∘ spin a) S :=
    hr.ni.comp (ni_spin.mono (subset_univ _)) (fun _ hp => hs hp)
  rw [← spin_base]
  change (d.gap ∘ spin a) (t, 0, 0) = 0
  have hface (p : Vars) (hz : ‖p.2.2‖ ≤ Real.exp (9 * C)) : (spin a p).2 ∈ faces R :=
    spin_face (h.pos.trans h.lt) ha
      (hz.trans_lt (Real.exp_lt_exp.mpr (by linarith [h.room, h.pos])))
  refine WaveCone.zero (h := d.t₀ - t) (e := (1, 0, 0)) (p := (0, 1, 0)) (q := (0, 0, 1))
    hn ?_ (Real.exp_pos (9 * C)) ?_ ?_ ?_
  · exact fun p hp => (hr.regAt (ho.mem_nhds (hs hp))).diff.comp p (d_spin p 0).reg.diff
  · intro s h₁ u v _ hv
    refine ⟨h.sweep ht ?_, hface _ ?_⟩
    · simp only [spin]
      simpa using (convex_uIcc (𝕜 := 𝓡) d.t₀ t).add_smul_sub_mem right_mem_uIcc left_mem_uIcc h₁
    · simpa using um_mul_left ((norm_mono h₁.1 h₁.2).trans_eq norm_one) hv
  · intro u v _ hv
    simpa [spin] using h.gap_initial (hface (d.t₀, u, v) hv)
  · intro p hp
    obtain ⟨w, hb, hw, hd⟩ := h.gap_tangent hp.1 hp.2
    obtain ⟨u, v, hu, hv, rfl⟩ := params hp.2 hw
    have hspeed (x : 𝓡) (hx : ‖x‖ ≤ Real.exp (7 * C)) : ‖(d.t₀ - t) * x‖ < Real.exp (9 * C) := by
      rw [norm_mul, norm_sub_rev]
      apply (mul_le_mul (h.span t ht.1) hx (norm_nonneg _) (Real.exp_pos _).le).trans_lt
      rw [← Real.exp_add, Real.exp_lt_exp]
      linarith [h.pos]
    refine ⟨u, v, hspeed u (hu.trans hb), hspeed v (hv.trans hb), ?_⟩
    simpa using! ((d_spin p (1, u, v)).after _ (hr.regAt (ho.mem_nhds (hs hp)))).eqn.trans hd

theorem jump_zero (ht : t ∈ times T) (ha : a ∈ faces R) : d.jump t a = 0 := by
  have he : (fun s => d.gap (s, a)) =ᶠ[𝓝 t] fun _ => 0 :=
    eventually_of_mem (openTimes.isOpen.mem_nhds ht)
      fun _ hs => h.gap_zero (h.final hs) ha
  have hd := h.gap_dt (h.final ht) ha
  rw [← (h.past_gap.atPt (x := (t, a)) ⟨h.final ht, ha⟩).dirDerivWithin_left] at hd
  rw [dirDerivWithin_congr_near he, dirDerivWithin_const] at hd
  exact dotProduct_self_eq_zero.mp (by linarith only [hd])

end Good

end HarmonicTransfer.Verify

end

end OAI.MathematicalPhysics.NavierStokes
