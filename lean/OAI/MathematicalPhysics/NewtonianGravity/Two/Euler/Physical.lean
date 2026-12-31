module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.MiddleSpec
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Local
import OAI.MathematicalPhysics.NewtonianGravity.CAt
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Geometry
import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Wedge.Physical
import OAI.MathematicalPhysics.NewtonianGravity.Triple.Virial
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import OAI.MathematicalPhysics.NewtonianGravity.RegSys.RegArc
import OAI.MathematicalPhysics.NewtonianGravity.Coordinates
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiffSpecial
import OAI.MathematicalPhysics.NewtonianGravity.Est

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

open Triple Wall Real Set Filter
open scoped Topology RealInnerProductSpace OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox

namespace Wedge

variable {m : Wedge} {D : Wall} {ρ : ℝ} {z : State}

local notation "e" => axis 2 0

/-! ## Ordinary formulas, also giving the formal radial velocity at a contact -/

lemma ordinary_fst (m : Wedge) (D ρ z) :
    (m.ordinary D ρ z).1 = ρ ^ 2 • m.polar D z.theta := by
  rw [ordinary, x, y, polar]
  vector

namespace Valid

variable (hz : m.Valid z)
include hz

lemma ordinary_snd (D ρ) :
    (m.ordinary D ρ z).2 = (m.bStar / ρ) •
      (z.v • m.polar D z.theta + m.w z • m.polar' D z.theta) := by
  rw [ordinary, hz.x'_polar, y', polar, polar']
  vector

lemma change_ordinary (D E : Wall) (ρ) :
    D.split.change E.split m (m.ordinary D ρ z) = m.ordinary E ρ z := by
  rw [Split.change_apply, ordinary_fst, hz.ordinary_snd, map_smul, map_smul,
    map_add, map_smul, map_smul, hz.pos.change_polar, hz.pos.change_polar']
  rw [← ordinary_fst, ← hz.ordinary_snd]

lemma ordinary_rev (D ρ) :
    m.ordinary D ρ z.rev = Triple.rev 2 (m.ordinary D ρ z) := by
  rw [rev_apply]
  refine Prod.ext rfl ?_
  dsimp only
  rw [hz.rev.ordinary_snd, hz.ordinary_snd, State.v_rev, State.theta_rev, w_rev]
  vector

lemma pairing_ordinary (D ρ) :
    pairing 2 (m.ordinary D ρ z).1 (m.ordinary D ρ z).2 = ρ * m.bStar * z.v := by
  rw [ordinary_fst, hz.ordinary_snd]
  vector [m.norm_polar D z.theta, m.cross_polar D z.theta]

lemma ordinary_mem (D : Wall) (hr : 0 < ρ) (hi : m.Interior z) :
    m.ordinary D ρ z ∈ D.split.dom m := by
  intro t
  rw [ordinary_fst, map_smul]
  exact smul_ne_zero (pow_pos hr _).ne' (hz.pos.dom_polar D hi t)

public lemma ordinary_energy (D : Wall) (hr : 0 < ρ) (hi : m.Interior z) :
    D.split.H m (m.ordinary D ρ z) = z.q / ρ ^ 2 := by
  have hu (q : Q 2) : D.split.U m (ρ ^ 2 • q) = D.split.U m q / ρ ^ 2 := by
    simp only [Split.U, map_smul, Prod.smul_snd, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg ρ), Finset.sum_div, div_div, mul_comm (ρ ^ 2)]
  have hn (x : ℝ) : ‖x • e‖ ^ 2 = x ^ 2 := by
    rw [norm_smul, norm_axis (by decide), mul_one, Real.norm_eq_abs, sq_abs]
  rw [Split.H, ordinary_fst, hu, hz.pos.U_polar D hz.theta_mem, ordinary, Triple.K, hn, hn,
    hz.kinetic hi D hr, add_div, add_sub_cancel_right]

lemma eq_ord (D : Wall) (ρ) (hi : m.Interior z) :
    m.toPhys ρ z = D.split.ord m (m.ordinary D ρ z) := by
  rw [toPhys, ite_eq_right (hi.not_contact _), ite_eq_right (hi.not_contact _),
    ← hz.change_ordinary D B, split_B, Split.ord_change _ _ hz.pos]

end Valid

/-! ## At a contact -/

namespace Pos

variable (hm : m.Pos)
include hm

lemma put_change (s : Split) (z : Pt 2) (u) :
    (sys m 2).put s (s.change .A m z) u =
      s.change .A m ((z.1.1, u.1), (z.2.1, u.2)) := by
  have h := change_put hm s (s.change .A m z) u
  rw [Split.change_change _ _ _ hm, Split.change_self _ hm] at h
  rw [← h, Split.change_change _ _ _ hm, Split.change_self _ hm]

lemma proj_change (s : Split) (z : Pt 2) :
    (sys m 2).proj s (s.change .A m z) = (z.1.2, z.2.2) := by
  change binary 2 (Split.A.change s m (s.change .A m z)) = _
  rw [Split.change_change _ _ _ hm, Split.change_self _ hm]
  rfl

lemma p_change (s : Split) (z : Pt 2) :
    (sys m 2).p s (s.change .A m z) = z.2.2 := by
  rw [RegSys.p, hm.proj_change]

lemma q_change (s t : Split) (z : Pt 2) :
    (sys m 2).q t (s.change .A m z) = (s.changeQ t m z.1).2 := by
  change (Split.A.change t m (s.change .A m z)).1.2 = _
  rw [Split.change_change _ _ _ hm]
  rfl

omit hm in
lemma invert_zero (q : OAI.MathematicalPhysics.NewtonianGravity.V 2) : Kepler.invert (q, 0) = (0, 0) := by
  rw [Kepler.invert]
  simp

/-- Axial outer position, Moser position parallel, Moser momentum zero. -/
lemma wall_chart (D : Wall) {x c : ℝ} (hx : x ≠ 0) (hc : c < 0) (p h) :
    let z := D.split.change .A m ((x • e, c • e), (p, 0))
    z ∈ (sys m 2).chartDom (some D.split) ∧
      (sys m 2).K (some D.split) h z = -c / 2 - D.split.k m := by
  intro z
  have hp : (sys m 2).p D.split z = 0 := hm.p_change ..
  have hq : ‖(sys m 2).q D.split z‖ = -c := by
    rw [RegSys.q, hm.proj_change, norm_smul, norm_axis (by decide), mul_one,
      Real.norm_eq_abs, abs_of_neg hc]
  constructor
  · refine ⟨?_, trivial, fun t ht => ?_⟩
    · rw [← norm_pos_iff, hq]; exact neg_pos.mpr hc
    · rw [RegSys.base, hm.proj_change, invert_zero, hm.put_change, hm.q_change]
      exact hm.gap_wall D hx t ht
  · rw [RegSys.K_eq_of_zero hp, hq]
    rfl

lemma atWall_chart (D : Wall) (hr : 0 < ρ) (v h) :
    let z := D.split.change .A m (m.atWall D ρ v)
    z ∈ (sys m 2).chartDom (some D.split) ∧
      (sys m 2).K (some D.split) h z = 0 := by
  dsimp only
  rw [atWall]
  have hc : -2 * D.split.k m < 0 := by est [D.split.k_pos hm]
  have g := hm.wall_chart D (pow_pos hr 2).ne' hc ((m.bStar * v / ρ) • e) h
  exact ⟨g.1, g.2.trans (by vector)⟩

lemma wallPhys_rev (D ρ v) : m.wallPhys D ρ (-v) = revR 2 (m.wallPhys D ρ v) := by
  have hv : m.atWall D ρ (-v) = rev 2 (m.atWall D ρ v) := by
    rw [rev_apply, atWall, atWall]
    vector
  rw [wallPhys, wallPhys, revR_write hm, hv, Split.change_rev]

lemma toPhys_contact (hd : m.Contact D z) (ρ) :
    m.toPhys ρ z = m.wallPhys D ρ z.v := by
  rw [toPhys]
  cases D with
  | A => rw [ite_eq_left hd]
  | B => rw [ite_eq_right (show ¬ m.Contact A z from hd.not_other hm), ite_eq_left hd]

end Pos

namespace Valid

variable (hz : m.Valid z)
include hz

lemma toPhys_contact (hd : m.Contact D z) (hr : 0 < ρ) :
    (m.toPhys ρ z).Contact D.split := by
  rw [hz.pos.toPhys_contact hd]
  exact ((sys_valid hz.pos 2).contact_write_iff (hz.pos.atWall_chart D hr _ 0).1).mpr
    (hz.pos.p_change ..)

lemma toPhys_ordinary (hr : 0 < ρ) :
    (m.toPhys ρ z).Ordinary ↔ m.Interior z := by
  rcases hz.interior_or_contact with hi | ⟨_, hd⟩
  · rw [hz.eq_ord A ρ hi, Split.ordinary_ord _ hz.pos]
    exact iff_of_true (hz.ordinary_mem A hr hi) hi
  · exact iff_of_false (hz.toPhys_contact hd hr).2 hd.not_interior

lemma toPhys_good (hr : 0 < ρ) :
    (sys m 2).Good (z.q / ρ ^ 2) (m.toPhys ρ z) := by
  rcases hz.interior_or_contact with hi | ⟨D, hd⟩
  · rw [hz.eq_ord A ρ hi, Split.good_ord _ hz.pos]
    exact ⟨hz.ordinary_mem A hr hi, hz.ordinary_energy A hr hi⟩
  rw [hz.pos.toPhys_contact hd]
  have g := hz.pos.atWall_chart D hr z.v (z.q / ρ ^ 2)
  exact RegSys.good_write g.1 g.2

lemma toPhys_rev (ρ) : m.toPhys ρ z.rev = revR 2 (m.toPhys ρ z) := by
  rcases hz.interior_or_contact with hi | ⟨D, hd⟩
  · rw [hz.rev.eq_ord A ρ hi, hz.eq_ord A ρ hi, hz.ordinary_rev, Split.revR_ord _ hz.pos]
  rw [hz.pos.toPhys_contact (z := z.rev) hd, hz.pos.toPhys_contact hd,
    State.v_rev, hz.pos.wallPhys_rev]

lemma read_toPhys (hr : 0 < ρ) (hi : m.Interior z) :
    (m.toPhys ρ z).read none = m.ordinary B ρ z := by
  rw [hz.eq_ord B ρ hi, Split.read_ord _ hz.pos (hz.ordinary_mem B hr hi),
    split_B, Split.change_self _ hz.pos]

lemma phys_toPhys (hr : 0 < ρ) :
    (sys m 2).phys (m.toPhys ρ z) = m.ordinary B ρ z := by
  rcases hz.interior_or_contact with hi | ⟨D, hd⟩
  · rw [RegSys.phys_of_ordinary _ ((hz.toPhys_ordinary hr).mpr hi), hz.read_toPhys hr hi]
  have hy : m.y' D ρ z = 0 := by
    rw [y', hd, sin_zero, w, hd.reg_eq]
    vector
  rw [hz.pos.toPhys_contact hd, wallPhys,
    (sys_valid hz.pos 2).phys_write (hz.pos.atWall_chart D hr _ 0).1,
    RegSys.invert, hz.pos.proj_change, atWall, Pos.invert_zero, hz.pos.put_change,
    ← hz.change_ordinary D B, split_B]
  refine congrArg _ ?_
  rw [ordinary, hd.x_eq, hd.y_eq, hy, hz.x'_contact hd]
  vector

end Valid

/-! ## Continuity across contacts -/

/-- Regular extension of `y*y'^2` near this wall. -/
def score (m : Wedge) (D : Wall) (ρ : ℝ) (z : State) : ℝ :=
  2 * m.regV z.theta / sin (m.ang D.other z.theta) +
    m.y D ρ z * (2 * z.q / ρ ^ 2 - m.x' D ρ z ^ 2)

/-- Regular extension of `y*y'`. -/
def impulse (m : Wedge) (D : Wall) (ρ : ℝ) (z : State) : ℝ :=
  ρ * m.bStar * z.v - m.x D ρ z * m.x' D ρ z

/-- Moser data near wall. -/
def chart (m : Wedge) (D : Wall) (ρ : ℝ) (z : State) : Pt 2 :=
  ((m.x D ρ z • e, (-m.score D ρ z) • e),
   (m.x' D ρ z • e, (m.impulse D ρ z / m.score D ρ z) • e))

lemma invert_axial (y p : ℝ) (hn : y * p ^ 2 ≠ 0) :
    Kepler.invert (y • e, p • e) = ((-(y * p ^ 2)) • e, (y * p / (y * p ^ 2)) • e) := by
  rw [Kepler.invert, ← real_inner_self_eq_norm_sq]
  vector [hn, inner_X]

namespace Valid

variable (hz : m.Valid z)
include hz

lemma impulse_eq (D ρ) : m.impulse D ρ z = m.y D ρ z * m.y' D ρ z := by
  rw [impulse, ← hz.pairing_ordinary D, ordinary, pairing_apply]
  vector [inner_X]

lemma score_interior (D : Wall) (hr : 0 < ρ) (hi : m.Interior z) :
    m.score D ρ z = m.y D ρ z * m.y' D ρ z ^ 2 := by
  rw [score, hz.pos.regV_eq hi, m.reg_eq D, y]
  vector [hz.sin_pos (hi.not_contact D.other), hz.kinetic hi D hr, hr]

lemma score_contact (ρ) (hd : m.Contact D z) :
    m.score D ρ z = 2 * D.split.k m := by
  rw [score, hd.y_eq, hd.theta_eq, regV_wall, ang_other, ang_ang, sub_zero, k_eq]
  vector [hz.pos.sin_alpha_pos]

lemma chart_contact (ρ) (hd : m.Contact D z) :
    m.chart D ρ z = m.atWall D ρ z.v := by
  rw [chart, atWall, hz.score_contact ρ hd, hd.x_eq, hz.x'_contact hd, hz.impulse_eq, hd.y_eq]
  vector

lemma eq_write (hr : 0 < ρ) (he : ¬ m.Contact D.other z) (hn : m.score D ρ z ≠ 0) :
    m.toPhys ρ z =
      (sys m 2).write (some D.split) (D.split.change .A m (m.chart D ρ z)) := by
  by_cases hd : m.Contact D z
  · rw [hz.chart_contact ρ hd]
    exact hz.pos.toPhys_contact hd _
  have hi := hz.interior hd he
  rw [hz.score_interior D hr hi] at hn
  have hp : (sys m 2).p D.split (D.split.change .A m (m.ordinary D ρ z)) ≠ 0 := by
    rw [hz.pos.p_change, ordinary]
    have h : m.y' D ρ z ≠ 0 := fun h => hn (by rw [h, pow_two, mul_zero, mul_zero])
    exact smul_ne_zero h (norm_pos_iff.mp (by rw [norm_axis (by decide)]; exact one_pos))
  rw [hz.eq_ord D ρ hi, Split.ord, ← (sys_valid hz.pos 2).write_invert hp,
    RegSys.invert, hz.pos.proj_change, hz.pos.put_change, ordinary, invert_axial _ _ hn,
    chart, hz.score_interior D hr hi, hz.impulse_eq]

abbrev Space := Wedge × ℝ × State

def dom : Set Space := {p | p.1.Valid p.2.2 ∧ 0 < p.2.1}

lemma eventually_not (ρ) (hd : ¬ m.Contact D z) :
    ∀ᶠ p : Space in 𝓝[dom] (m, ρ, z), ¬ p.1.Contact D p.2.2 := by
  have ha : AnalyticAt ℝ (fun p : Space => p.1.ang D p.2.2.theta) (m, ρ, z) := by
    cd [hz.pos.analyticAt_ang D z.theta, z.analyticAt_theta]
  exact (ha.continuousAt.eventually_ne hd).filter_mono nhdsWithin_le_nhds

lemma analyticAt_score (hr : 0 < ρ) (he : ¬ m.Contact D.other z) :
    AnalyticAt ℝ (fun p : Space => p.1.score D p.2.1 p.2.2) (m, ρ, z) := by
  unfold score
  cd [hz.pos.analyticAt_ang D.other z.theta, z.analyticAt_theta, z.analyticAt_q,
    hz.pos.analyticAt_regV hz.theta_mem, hz.pos.analyticAt_y D ρ z, hz.analyticAt_x' hr he]
  · exact (hz.sin_pos he).ne'
  · exact (pow_pos hr _).ne'

lemma analyticAt_chart (hr : 0 < ρ) (he : ¬ m.Contact D.other z) (hn : m.score D ρ z ≠ 0) :
    AnalyticAt ℝ (fun p : Space => D.split.change .A p.1 (p.1.chart D p.2.1 p.2.2)) (m, ρ, z) := by
  unfold chart impulse
  cd [hz.analyticAt_score hr he, hz.pos.analyticAt_x D ρ z, hz.analyticAt_x' hr he,
    hz.pos.analyticAt_bStar, z.analyticAt_v, (D.split.ncAt_change .A hz.pos 2).analyticAt]
  exact hn

lemma continuous_toPhys (hr : 0 < ρ) :
    ContinuousWithinAt (fun p : Space => p.1.toPhys p.2.1 p.2.2) dom (m, ρ, z) := by
  rcases hz.interior_or_contact with hi | ⟨D, hd⟩
  · let d := Wall.A
    have ha : AnalyticAt ℝ (fun p : Space => p.1.ordinary d p.2.1 p.2.2) (m, ρ, z) := by
      unfold ordinary
      cd [hz.pos.analyticAt_x d ρ z, hz.pos.analyticAt_y d ρ z,
        hz.analyticAt_x' hr (hi.not_contact d.other), hz.analyticAt_y' hr d hi]
    have ho := (d.split.ncAt_ord hz.pos (hz.ordinary_mem d hr hi)).analyticAt
    have hc := (ho.comp_of_eq (analyticAt_fst.prod ha) rfl).continuousAt
    refine hc.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ ⟨hz, hr⟩
    filter_upwards [self_mem_nhdsWithin, hz.eventually_not ρ (hi.not_contact d),
      hz.eventually_not ρ (hi.not_contact d.other)] with p hp h₁ h₂
    exact hp.1.eq_ord d _ (hp.1.interior h₁ h₂)
  · have he := hd.not_other hz.pos
    have hn : m.score D ρ z ≠ 0 := by
      rw [hz.score_contact ρ hd]
      exact (mul_pos zero_lt_two (D.split.k_pos hz.pos)).ne'
    have hm : D.split.change .A m (m.chart D ρ z) ∈ (sys m 2).chartDom (some D.split) := by
      rw [hz.chart_contact ρ hd]
      exact (hz.pos.atWall_chart D hr z.v 0).1
    have ho := (Split.A.familyOn 2).analyticAt_write (a := m) hz.pos hm
    have ha := hz.analyticAt_chart hr he hn
    have hc := (ho.comp_of_eq (analyticAt_fst.prod ha) rfl).continuousAt
    refine hc.continuousWithinAt.congr_of_eventuallyEq_of_mem ?_ ⟨hz, hr⟩
    filter_upwards [self_mem_nhdsWithin, hz.eventually_not ρ he,
      ((hz.analyticAt_score hr he).continuousAt.eventually_ne hn).filter_mono nhdsWithin_le_nhds]
      with p hp he hn
    exact hp.1.eq_write hp.2 he hn

end Valid

/-! ## Mapping wedge solutions to physical passages -/

namespace Track

variable (a : Track m) {t : ℝ}

def phase (t : ℝ) : RPt 2 := m.toPhys (a.R t) (a.Z t)

lemma phase_good (t : ℝ) : (sys m 2).Good a.h (a.phase t) := by
  have g := (a.valid t).toPhys_good (a.R_pos t)
  rw [a.q_eq, mul_div_cancel_right₀ _ (pow_pos (a.R_pos t) _).ne'] at g
  exact g

lemma phase_ord (t : ℝ) : (a.phase t).Ordinary ↔ m.Interior (a.Z t) :=
  (a.valid t).toPhys_ordinary (a.R_pos t)

lemma cphase : Continuous a.phase := by
  have hc : Continuous (fun t => (m, a.R t, a.Z t)) :=
    continuous_const.prodMk ((continuous_iff_continuousAt.mpr fun t =>
      (a.dR t).continuousAt).prodMk a.hz.continuous_flow)
  have hg : ContinuousOn (fun p : Valid.Space => p.1.toPhys p.2.1 p.2.2) Valid.dom :=
    fun _ hp => hp.1.continuous_toPhys hp.2
  exact hg.comp_continuous hc fun t => ⟨a.valid t, a.R_pos t⟩

lemma dordinary (hi : m.Interior (a.Z t)) :
    HasDerivAt (fun u => m.ordinary B (a.R u) (a.Z u))
      (a.τ' t • B.split.vec m (m.ordinary B (a.R t) (a.Z t))) t := by
  have e₂ (u) : (m.ordinary B (a.R u) (a.Z u)).2 =
      a.P u • m.polar B (a.φ A u) + a.J A u • m.polar' B (a.φ A u) := by
    rw [(a.valid u).ordinary_snd, P, J, sgn_A, one_mul, φ, ang_A]
    vector
  have d₂ : HasDerivAt (fun u => (m.ordinary B (a.R u) (a.Z u)).2)
      (a.τ' t • B.split.accel m (m.ordinary B (a.R t) (a.Z t)).1) t := by
    rw [funext e₂, ordinary_fst, Split.accel_smul _ _ (pow_pos (a.R_pos t) _),
      a.pos.accel_polar B hi]
    cd [a.dP A hi, a.dφ A t, a.dJ A hi,
      m.hasDerivAt_polar B (a.φ A t), m.hasDerivAt_polar' B (a.φ A t)]
    rw [sgn_A, φ, ang_A]
    vector
  have d₁ : HasDerivAt (fun u => (a.X B u • e, a.Y B u • e))
      (a.τ' t • (a.X' B t • e, a.Y' B t • e)) t := by
    cd [a.dX B t, a.dY B t]
    vector
  exact d₁.prodMk d₂

lemma dphase (hi : m.Interior (a.Z t)) :
    HasDerivAt (fun u => (a.phase u).read none)
      (a.τ' t • (sys m 2).vec ((a.phase t).read none)) t := by
  have he {u} := (a.valid u).read_toPhys (a.R_pos u)
  rw [phase, he hi, sys, ← split_B,
    Split.reg_vec _ a.pos ((a.valid t).ordinary_mem B (a.R_pos t) hi)]
  refine (a.dordinary hi).congr_of_eventuallyEq ?_
  exact (a.hz.continuous_flow.continuousAt.eventually (m.isOpen_interior.mem_nhds hi)).mono
    fun _ => he

lemma phase_pass (t : ℝ) :
    Pass m a.h (a.phase 0) (a.phase t) (a.τ t) := by
  have hc : Continuous a.τ := continuous_iff_continuousAt.mpr fun s => (a.dτ s).continuousAt
  have he : a.τ t = a.τ t - a.τ 0 := by rw [τ, clock_zero, sub_zero]
  rw [he]
  refine RegSys.pass_of_reparam ordConnected_univ hc.continuousOn a.strictMono.injective.injOn
    a.cphase.continuousOn (fun s _ => a.phase_good s) ?_ ?_ trivial trivial
  · intro s _
    rw [nhdsWithin_univ]
    filter_upwards [eventually_nhdsWithin_iff.mp (a.hz.eventually_interior s)]
    exact fun _ h ne => (a.phase_ord _).mpr (h ne)
  · intro s _ ho
    have hi := (a.phase_ord s).mp ho
    exact ⟨_, (a.τ'_pos hi).ne', (a.dτ s).hasDerivWithinAt,
      (a.dphase hi).hasDerivWithinAt⟩

end Track

/-! ## Recovering scale and radial velocity -/

def size (m : Wedge) (y : RPt 2) : ℝ :=
  let q := ((sys m 2).phys y).1
  √(√(pairing 2 q q))

def rateV (m : Wedge) (y : RPt 2) : ℝ :=
  virial m y / (m.size y * m.bStar)

lemma Pos.size_pos (hm : m.Pos) {h y} (hy : (sys m 2).Good h y) : 0 < m.size y := by
  let q := ((sys m 2).phys y).1
  have hq : q ≠ 0 := by
    intro hz
    have hv := sys_valid hm 2
    have hc (s : Split) : y.Contact s := by
      rw [hy.contact_iff hv]
      change (Split.A.changeQ s m q).2 = 0
      rw [hz, map_zero]
      rfl
    exact (by decide : some Split.A ≠ some Split.B) (hy.has_of_contact hv (hc .B) (hc .A).1)
  suffices 0 < pairing 2 q q from sqrt_pos_of_pos (sqrt_pos_of_pos this)
  rw [pairing_apply]
  by_cases h : q.1 = 0
  · rw [h, inner_zero_left, zero_add]
    exact real_inner_self_pos.mpr fun h' => hq (Prod.ext h h')
  · exact add_pos_of_pos_of_nonneg (real_inner_self_pos.mpr h) real_inner_self_nonneg

lemma Pos.continuous_size (hm : m.Pos) (h) :
    ContinuousOn m.size {y | (sys m 2).Good h y} := by
  have hc := continuousOn_position hm 2 h
  exact (((pairing 2).continuous.comp_continuousOn hc).clm_apply hc).sqrt.sqrt

lemma Pos.continuous_rateV (hm : m.Pos) (h) :
    ContinuousOn m.rateV {y | (sys m 2).Good h y} :=
  (continuousOn_virial hm h).div ((hm.continuous_size h).mul continuousOn_const)
    fun _ hy => (mul_pos (hm.size_pos hy) hm.bStar_pos).ne'

namespace Track
variable (a : Track m)

lemma size_phase (s) : m.size (a.phase s) = a.R s := by
  have hr := a.R_pos s
  rw [phase, size, (a.valid s).phys_toPhys hr, ordinary_fst]
  have hp := m.norm_polar B (a.Z s).theta
  have he : pairing 2 ((a.R s) ^ 2 • m.polar B (a.Z s).theta)
      ((a.R s) ^ 2 • m.polar B (a.Z s).theta) = ((a.R s) ^ 2) ^ 2 := by vector [hp]
  rw [he, sqrt_sq (sq_nonneg _), sqrt_sq hr.le]

lemma rateV_phase (s) : m.rateV (a.phase s) = (a.Z s).v := by
  -- extend from the interior along this track
  have hc := (a.pos.continuous_rateV a.h).comp_continuous a.cphase a.phase_good
  have hv := State.continuous_v.comp a.hz.continuous_flow
  apply tendsto_nhds_unique (l := 𝓝[≠] s) hc.continuousAt.continuousWithinAt
  apply hv.continuousAt.continuousWithinAt.tendsto.congr'
  filter_upwards [a.hz.eventually_interior s] with t hi
  change (a.Z t).v = m.rateV (a.phase t)
  rw [rateV, a.size_phase, phase, (a.valid t).eq_ord A _ hi,
    virial_ord a.pos ((a.valid t).ordinary_mem A (a.R_pos t) hi),
    (a.valid t).pairing_ordinary]
  vector [a.R_pos t, a.pos.bStar_pos]

/-! ## Maximality -/

/-- Over a compact set of physical states we stay in a compact subset
of valid positive-scale data. -/
lemma compact_over {S : Set (RPt 2)} (hc : IsCompact S)
    (hg : S ⊆ {y | (sys m 2).Good a.h y}) :
    ∃ K : Set (ℝ × State), IsCompact K ∧ (∀ p ∈ K, 0 < p.1 ∧ m.Valid p.2) ∧
      (∀ s, a.phase s ∈ S → (a.R s, a.Z s) ∈ K) := by
  have hs := (a.pos.continuous_size a.h).mono hg
  have hq : ContinuousOn (fun y => |a.h * m.size y ^ 2|) S :=
    (continuousOn_const.mul (hs.pow 2)).abs
  obtain ⟨C, hC⟩ := hc.bddAbove_image hq
  obtain ⟨M, hM⟩ := hc.bddAbove_image ((a.pos.continuous_rateV a.h).mono hg).abs
  refine ⟨_, (hc.image_of_continuousOn hs).prod (a.pos.compact_valid C M), ?_, ?_⟩
  · rintro p ⟨⟨y, hy, he⟩, hv⟩
    exact ⟨he ▸ a.pos.size_pos (hg hy), hv.1⟩
  intro s h
  refine ⟨⟨_, h, a.size_phase s⟩, a.valid s, hC ⟨_, h, ?_⟩, hM ⟨_, h, ?_⟩⟩
  · dsimp only; rw [size_phase, q_eq]
  · dsimp only; rw [rateV_phase]

lemma uniform_cover {S : Set (RPt 2)} (hc : IsCompact S)
    (hg : S ⊆ {y | (sys m 2).Good a.h y}) :
    ∃ δ > 0, ∀ s, a.phase s ∈ S → ∀ t, dist (a.τ s) t < δ → t ∈ range a.τ := by
  obtain ⟨K, hK, hv, hk⟩ := a.compact_over hc hg
  let c (u : ℝ) (p : ℝ × State) := m.clock p.1 p.2 u
  have hc (u) : ContinuousOn (c u) K := by
    intro p hp
    have ht := (hv p hp).2.analyticAt_T u
    have hb := ht.comp_of_eq (x := p)
      (analyticAt_const.prod (analyticAt_snd.prod analyticAt_const)) rfl
    exact ((analyticAt_fst.pow 3).mul hb).continuousAt.continuousWithinAt
  have hpos (p) (hp : p ∈ K) : 0 < min (-c (-1) p) (c 1 p) := by
    have hs := (hv p hp).2.strictMono_clock (hv p hp).1
    unfold c
    rw [lt_min_iff, neg_pos, ← clock_zero m p.1 p.2, hs.lt_iff_lt, hs.lt_iff_lt]
    exact ⟨neg_neg_of_pos one_pos, one_pos⟩
  obtain ⟨δ, hδ, hb⟩ := hK.exists_forall_le' ((hc (-1)).neg.inf (hc 1)) hpos
  refine ⟨δ, hδ, fun s hs t ht => ?_⟩
  have hτ : Continuous a.τ := continuous_iff_continuousAt.mpr fun x => (a.dτ x).continuousAt
  apply (isPreconnected_range hτ).ordConnected.out
    (mem_range_self (s + -1)) (mem_range_self (s + 1))
  have add (u) : a.τ (s + u) = a.τ s + c u (a.R s, a.Z s) := a.hz.clock_add a.ρ s u
  rw [add, add]
  obtain ⟨hl, hr⟩ := le_min_iff.mp (hb _ (hk s hs))
  rw [Pi.neg_apply] at hl
  rw [Real.dist_eq] at ht
  constructor
  · est [hl, ht]
  · est [hr, ht]

lemma propagate {X : Type} [MetricSpace X] {I S : Set X} (hi : IsPreconnected I)
    (hne : (I ∩ S).Nonempty) {δ : ℝ} (hδ : 0 < δ)
    (step : ∀ x ∈ I, x ∈ S → ∀ y, dist x y < δ → y ∈ S) : I ⊆ S := by
  classical
  have hc : ContinuousOn (fun x => decide (x ∈ S)) I := by
    intro x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hδ)] with y hy hd
    rw [decide_eq_decide]
    exact ⟨fun h => step x hx h y (dist_comm x y ▸ hd), fun h => step y hy h x hd⟩
  obtain ⟨x, hx, h⟩ := hne
  intro y hy
  exact (decide_eq_decide.mp (hi.constant hc hx hy)).mp h

lemma phase_pass_iff {y t} :
    Pass m a.h (a.phase 0) y t ↔ ∃ s, y = a.phase s ∧ t = a.τ s := by
  constructor
  · rintro ⟨f, hf, hf₀, rfl⟩
    have compat (s) (hs : a.τ s ∈ uIcc 0 t) : f (a.τ s) = a.phase s := by
      have h := hf.pass ordConnected_uIcc left_mem_uIcc hs
      rw [hf₀, sub_zero] at h
      exact Pass.unique h (a.phase_pass s) a.pos
    obtain ⟨δ, hδ, step⟩ := a.uniform_cover (isCompact_uIcc.image_of_continuousOn hf.continuous)
      (image_subset_iff.mpr (fun _ hx => hf.good hx))
    have hsub : uIcc 0 t ⊆ range a.τ := by
      refine propagate isPreconnected_uIcc ⟨0, left_mem_uIcc, 0, clock_zero ..⟩ hδ ?_
      rintro _ hs ⟨s, rfl⟩
      exact step s ⟨_, hs, compat s hs⟩
    obtain ⟨s, rfl⟩ := hsub right_mem_uIcc
    exact ⟨_, compat s right_mem_uIcc, rfl⟩
  · rintro ⟨s, rfl, rfl⟩
    exact a.phase_pass s

end Track

lemma Valid.toPhys_pass_iff {y t h} (hz : m.Valid z) (hr : 0 < ρ) (hq : z.q = h * ρ ^ 2) :
    Pass m h (m.toPhys ρ z) y t ↔ ∃ s, y = m.along ρ z s ∧ t = m.clock ρ z s := by
  let a : Track m := ⟨z, ρ, hz, hr⟩
  have he : a.h = h := (div_eq_iff (pow_pos hr _).ne').mpr hq
  have hp : a.phase 0 = m.toPhys ρ z := along_zero ..
  rw [← he, ← hp]
  exact a.phase_pass_iff

end Wedge

public theorem physicalSpec : PhysicalSpec where
  good hz hr := hz.toPhys_good hr
  continuous := fun _ hp => hp.1.continuous_toPhys hp.2
  position D _ _ _ hz hr := by
    rw [hz.phys_toPhys hr, ← split_B, hz.change_ordinary]
  rev hz _ := hz.toPhys_rev _
  ord D _ _ _ hz hr hi := ⟨hz.ordinary_mem D hr hi, hz.eq_ord D _ hi⟩
  wall hz hr hd := ⟨hz.pos.toPhys_contact hd _, hz.toPhys_contact hd hr⟩
  ordinary hz hr := hz.toPhys_ordinary hr
  pass_iff hz hr hq := hz.toPhys_pass_iff hr hq
  pass_ord D m ρ z h y t hz hr hq := by
    have hp (s) := mul_pos hr (m.R_pos z s)
    rw [hz.toPhys_pass_iff hr hq]
    unfold Wedge.along
    constructor
    · rintro ⟨hy, s, he, rfl⟩
      have hi : m.Interior (m.flow z s) := by
        rw [← (hz.flow s).toPhys_ordinary (hp s), ← he, Split.ordinary_ord _ hz.pos]
        exact hy
      rw [(hz.flow s).eq_ord D _ hi] at he
      exact ⟨s, hi, D.split.injOn_ord hz.pos 2 hy ((hz.flow s).ordinary_mem D (hp s) hi) he, rfl⟩
    · rintro ⟨s, hi, rfl, rfl⟩
      exact ⟨(hz.flow s).ordinary_mem D (hp s) hi, s, ((hz.flow s).eq_ord D _ hi).symm, rfl⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler

open Triple Filter Symp
open scoped Topology ContDiff RealInnerProductSpace
    OAI.MathematicalPhysics.NewtonianGravity.FastNormed OAI.MathematicalPhysics.NewtonianGravity.FastBox

namespace Middle

local instance : FastBox (Center 2) := inferInstanceAs (FastBox Pair)

local notation "X" => axis 2 0
local notation "Y" => axis 2 1
local notation "L" => ℝ × Port 2
local notation "P" => Vars (Port 2)

variable {m : Wedge}

/-! ## Energy as implicit equation -/

variable (D : Wall)

def C (p : P × ℝ) : Pt 2 :=
  chart p.1.1 D p.1.2.2.1 p.1.2.2.2 p.2

def F (p : P × ℝ) : ℝ :=
  (sys p.1.1 2).K (some D.split) p.1.2.1 (C D p)

def rel (p : P × ℝ) : Prop :=
  C D p ∈ (sys p.1.1 2).chartDom (some D.split) ∧ F D p = 0

def hidden (p : P) : ℝ :=
  root p.1 D p.2.1 p.2.2.1 p.2.2.2

def guess (p : P) : ℝ :=
  -2 * D.split.k p.1

lemma hidden_choose : hidden D = Local.choose (rel D) (guess D) := rfl

lemma coeff_pos (hm : m.Pos) : 0 < 2 * m.bStar :=
  mul_pos zero_lt_two hm.bStar_pos

lemma R_pos (hm : m.Pos) {x : Pair} (hx : 0 < x.1) : 0 < x.1 / (2 * m.bStar) :=
  div_pos hx (coeff_pos hm)

lemma analytic_C (hm : m.Pos) (h j : ℝ) {z : Port 2} (hx : 0 < z.2.1) (c) :
    AnalyticAt ℝ (C D) ((m, h, j, z), c) := by
  unfold C chart
  cd [hm.analyticAt_bStar, (D.split.ncAt_change .A hm 2).analyticAt]
  · exact (coeff_pos hm).ne'
  · exact (R_pos hm hx).ne'
  · exact (pow_pos (R_pos hm hx) _).ne'

lemma axial (hm : m.Pos) (h j : ℝ) {x : Pair} (hx : 0 < x.1) {c : ℝ} (hc : c < 0) :
    let p : P := (m, h, j, 0, x)
    C D (p, c) ∈ (sys m 2).chartDom (some D.split) ∧
      F D (p, c) = -c / 2 - D.split.k m := by
  dsimp only [F, C, chart, Prod.fst_zero, Prod.snd_zero]
  rw [zero_smul, add_zero]
  exact hm.wall_chart D (pow_pos (R_pos hm hx) _).ne' hc _ _

lemma branch (hm : m.Pos) (h j : ℝ) {x : Pair} (hx : 0 < x.1) :
    Local.Branch (rel D) (hidden D) (m, h, j, 0, x) (-2 * D.split.k m) := by
  let p : P := (m, h, j, 0, x)
  let c := -2 * D.split.k m
  have hc : c < 0 := mul_neg_of_neg_of_pos (by norm_num) (D.split.k_pos hm)
  obtain ⟨hd, hv⟩ := axial D hm h j hx hc
  have hag : AnalyticAt ℝ (guess D) p := by
    unfold guess
    cd [(D.split.ncAt_k hm).analyticAt]
  have ha : AnalyticAt ℝ (C D) (p, c) := analytic_C D hm h j hx c
  have hf := Split.A.familyOn 2
  rw [hidden_choose]
  apply Local.branch_choose (H := F D) hag.continuousAt
  · unfold F
    cd [ha, hf.analyticAt_K (a := m) hm h hd] <;> rfl
  · exact hv.trans (by unfold c; vector)
  · have hd' : HasDerivAt (fun z => F D (p, z)) (-1 / 2) c := by
      apply HasDerivAt.congr_of_eventuallyEq (f := fun z => -z / 2 - D.split.k m)
      · cd
      · filter_upwards [gt_mem_nhds hc] with z hz
        exact (axial D hm h j hx hz).2
    exact fderiv_isInvertible_real (hd'.deriv.trans_ne (by norm_num))
  · have ho := hf.isOpen_chartDom (some D.split)
    have t : ContinuousAt (fun q => (q.1.1, C D q)) (p, c) :=
      continuousAt_fst.fst.prodMk ha.continuousAt
    filter_upwards [t.eventually (ho.mem_nhds ⟨hm, hd⟩)] with q hq
    exact and_iff_right hq.2

lemma axis (hm : m.Pos) (h R v : ℝ) (hr : 0 < R) :
    m.middle D h (0, 0, (2 * m.bStar * R, v)) =
      m.toPhys R (m.launch D (h * R ^ 2) v) := by
  let x : Pair := (2 * m.bStar * R, v)
  have hx : 0 < x.1 := mul_pos (coeff_pos hm) hr
  have hc : root m D h 0 (0, x) = -2 * D.split.k m :=
    (branch D hm h 0 hx).eq
  rw [Wedge.middle_def, hm.toPhys_contact (m.contact_launch D _ _), Wedge.wallPhys, hc]
  congr 1
  rw [chart, Wedge.atWall, Wedge.v_launch]
  congr 1
  vector [(coeff_pos hm).ne']

def lifted (p : P) : Pt 2 := C D (p, hidden D p)

lemma family_eq (p : P) :
    family D p = (sys p.1 2).write (some D.split) (lifted D p) :=
  Wedge.middle_def ..

/-! ## Symplectic calculation -/

lemma chart_J (hm : m.Pos) (j : ℝ) {z : Port 2} (hx : 0 < z.2.1) (c) :
    J (chart m D j z c) = j • north 2 := by
  rw [chart, Split.J_change _ _ hm, J, north]
  vector [wedge_self X, wedge_self Y, R_pos hm hx]

/-- Keep both unpaired components (axial Q, transverse outer velocity)
arbitrary functions. -/
def darboux (b : ℝ) (c n : L → ℝ) (v : L) : Pt 2 :=
  let r := v.2.2.1 / (2 * b)
  ((r ^ 2 • X, c v • X + v.2.1.1 • Y),
   ((b * v.2.2.2 / r) • X + n v • Y, v.2.1.2 • Y))

def tangent (b r y : ℝ) (z : Port 2) (c n : ℝ) : Pt 2 :=
  let dp := b * z.2.2 / r - y * z.2.1 / (2 * r ^ 2)
  (((r * z.2.1 / b) • X, c • X + z.1.1 • Y),
   (dp • X + n • Y, z.1.2 • Y))

lemma tangent_form {b r : ℝ} (hb : b ≠ 0) (hr : r ≠ 0) (y z w c d n t) :
    form 2 (tangent b r y z c n) (tangent b r y w d t) = portForm 2 z w := by
  rw [form_apply, pairing_apply, pairing_apply, tangent, tangent, portForm,
    prodForm_apply, centerForm_two, canon_real_apply, canon_real_apply]
  have xx : ⟪X, X⟫ = 1 := by rw [inner_axis_axis, ite_eq_left (by decide)]
  have yy : ⟪Y, Y⟫ = 1 := by rw [inner_axis_axis, ite_eq_left (by decide)]
  have xy : ⟪X, Y⟫ = 0 := by rw [inner_axis_axis, ite_eq_right (by decide)]
  vector [xx, yy, xy, hb, hr]

lemma deriv_darboux {b : ℝ} (hb : b ≠ 0) {v : L} (hx : v.2.2.1 ≠ 0) {c n : L → ℝ}
    (hc : AnalyticAt ℝ c v) (hn : AnalyticAt ℝ n v) (g : Pt 2 →L[ℝ] Pt 2) (u) :
    fderiv ℝ (g ∘ darboux b c n) v u =
      g (tangent b (v.2.2.1 / (2 * b)) v.2.2.2 u.2 (fderiv ℝ c v u) (fderiv ℝ n v u)) := by
  unfold darboux tangent
  fd lhs [hc, hn]
  · refine congrArg _ ?_
    vector [hx, hb]
  · exact div_ne_zero hx (mul_ne_zero two_ne_zero hb)

lemma chart_form (hm : m.Pos) {v : L} (hx : 0 < v.2.2.1) {c : L → ℝ} (hc : AnalyticAt ℝ c v)
    (s t : L) :
    let A := fderiv ℝ (fun u => chart m D u.1 u.2 (c u)) v
    form 2 (A s) (A t) = portForm 2 s.2 t.2 := by
  let n (u : L) := (u.1 - c u * u.2.1.2) / (u.2.2.1 / (2 * m.bStar)) ^ 2
  have hb := hm.bStar_pos.ne'
  have hr := R_pos hm hx
  have hn : AnalyticAt ℝ n v := by
    unfold n
    cd [hc]
    exact (pow_pos hr _).ne'
  dsimp only
  rw [show (fun u => chart m D u.1 u.2 (c u)) =
      (D.split.change .A m) ∘ darboux m.bStar c n from rfl]
  rw [deriv_darboux hb hx.ne' hc hn, deriv_darboux hb hx.ne' hc hn,
    Split.form_change _ _ hm, tangent_form hb hr.ne']

/-! ## Slice families -/

structure Nice (p : P) : Prop where
  valid : Valid p.1 D p.2.1 p.2.2.1 p.2.2.2
  analytic : AnalyticAt ℝ (hidden D) p

lemma eventually_nice (hm : m.Pos) (h j : ℝ) {x : Pair} (hx : 0 < x.1) :
    ∀ᶠ p in 𝓝 (m, h, j, 0, x), Nice D p := by
  have hb := branch D hm h j hx
  have hp : ContinuousAt (fun p : P => p.2.2.2.2.1) (m, h, j, 0, x) := by
    exact continuousAt_snd.snd.snd.snd.fst
  have ho : ∀ᶠ p : P in 𝓝 (m, h, j, 0, x), p.1.Pos :=
    continuousAt_fst.eventually (Wedge.isOpen_pos.mem_nhds hm)
  filter_upwards [hb.eventually, hb.solves, hp.eventually (lt_mem_nhds hx), ho] with p hb hs hx hm
  exact ⟨⟨hm, hx, hs⟩, hb.analytic⟩

namespace Nice

variable {D} {p : P} (hp : Nice D p)
include hp

lemma dom : lifted D p ∈ (sys p.1 2).chartDom (some D.split) :=
  hp.valid.root.1

lemma analytic_lifted : AnalyticAt ℝ (lifted D) p :=
  (analytic_C D hp.valid.pos _ _ hp.valid.x_pos _).comp_of_eq
    (analyticAt_id.prod hp.analytic) rfl

lemma analytic_family : AnalyticAt ℝ (family D) p := by
  rw [funext (family_eq D)]
  have h := (Split.A.familyOn 2).analyticAt_write (a := p.1) hp.valid.pos hp.dom
  exact without_expected_type h.comp_of_eq (analyticAt_fst.prod hp.analytic_lifted) rfl

lemma good : (sys p.1 2).Good p.2.1 (family D p) := by
  rw [family_eq]
  exact RegSys.good_write hp.dom hp.valid.root.2

lemma momentum : regJ (family D p) = p.2.2.1 • north 2 := by
  rw [family_eq, regJ_write hp.valid.pos hp.dom]
  exact chart_J D hp.valid.pos p.2.2.1 hp.valid.x_pos _

lemma pullback :
    pull2 (regForm 2) (fun u => family D (p.1, p.2.1, u)) p.2.2 =
      pull (portForm 2) (ContinuousLinearMap.snd ℝ ℝ _) := by
  let f (u : L) := lifted D (p.1, p.2.1, u)
  have ha : AnalyticAt ℝ (fun u => (p.1, p.2.1, u)) p.2.2 := by cd
  have hf := (hp.analytic_lifted.comp_of_eq ha rfl).differentiableAt
  have hv := sys_valid hp.valid.pos 2
  have hg := (hv.analyticAt_write hp.dom).differentiableAt
  rw [show (fun u => family D (p.1, p.2.1, u)) =
      (sys p.1 2).write (some D.split) ∘ f from funext fun _ => family_eq D _,
    pull2, fderiv_comp (f := f) p.2.2 hg hf, pull_comp]
  have ht : pull2 (regForm 2) ((sys p.1 2).write (some D.split)) (f p.2.2) = form 2 :=
    hv.pull2_write (Split.A.compatible p.1 2) hp.dom
  rw [Function.comp_apply, ← pull2, ht]
  apply ContinuousLinearMap.ext; intro s; apply ContinuousLinearMap.ext; intro t
  exact chart_form D hp.valid.pos hp.valid.x_pos (hp.analytic.comp_of_eq ha rfl) s t

end Nice

lemma sliceFamily (hm : m.Pos) (h j : ℝ) {x : Pair} (hx : 0 < x.1) :
    SliceFamilyAt ω (portForm 2) (family D) (m, h, j, 0, x) := by
  have hn := eventually_nice D hm h j hx
  refine ⟨hn.mono fun _ h => h.analytic_family.contDiffAt, ?_⟩
  filter_upwards [hn.eventually_nhds] with p hp
  have he : ∀ᶠ u in 𝓝 p.2.2, Nice D (p.1, p.2.1, u) :=
    (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds tendsto_id)).eventually hp
  refine ⟨le_top, hp.self_of_nhds.valid.pos, isSymp_portForm 2, .inl rfl, by simp,
    finrank_port (by decide), ?_, he.mono fun _ h => h.good,
    he.mono fun _ h => h.momentum, he.mono fun _ h => h.pullback⟩
  filter_upwards [he] with u hu
  have ha : AnalyticAt ℝ (fun v => (p.1, p.2.1, v)) u := by cd
  exact (hu.analytic_family.comp_of_eq ha rfl).contDiffAt

/-! ## Symmetries -/

lemma rev_eq (hm : m.Pos) (h j : ℝ) (z : Port 2) :
    m.middle D h (-j, rev z) = revR 2 (m.middle D h (j, z)) := by
  have he (c) : chart m D (-j) (rev z) c = Triple.rev 2 (chart m D j z c) := by
    rw [chart, chart, ← Split.change_rev, rev, rev_apply]
    refine congrArg _ ?_
    vector
  have he' : Root m D h (-j) (rev z) = Root m D h j z := by
    funext c
    rw [Root, he, rev_mem_chartDom hm, sys_K_rev hm]
    rfl
  rw [Wedge.middle_def, Wedge.middle_def, he, revR_write hm, root, he']
  rfl

local notation "M" => flipAxis 2 1

lemma mirror_eq (hm : m.Pos) (h j : ℝ) (z : Port 2) :
    m.middle D h (-j, mirror z) = mapR M (m.middle D h (j, z)) := by
  have he (c) : chart m D (-j) (mirror z) c = mapPt M (chart m D j z c) := by
    rw [chart, chart, ← Split.change_mapPt, mirror, mapPt_apply, mapQ_apply, mapQ_apply]
    refine congrArg _ ?_
    have hx : M X = X := by rw [flipAxis_axis, ite_eq_right (by decide)]
    have hy : M Y = -Y := by rw [flipAxis_axis, ite_eq_left rfl]
    vector [hx, hy]
  have hi := isOrth_flipAxis 2 1
  have he' : Root m D h (-j) (mirror z) = Root m D h j z := by
    funext c
    rw [Root, he, mapPt_mem_chartDom hm hi, sys_K_mapPt hm hi]
    rfl
  rw [Wedge.middle_def, Wedge.middle_def, he, mapR_write hm hi, root, he']
  rfl

end Middle

public theorem middleSpec : MiddleSpec where
  family hm D h j _ hx := Middle.sliceFamily D hm h j hx
  valid hm D h j _ hx := (Middle.eventually_nice D hm h j hx).mono fun _ h => h.valid
  axis hm D := Middle.axis D hm
  rev hz := Middle.rev_eq _ hz.pos _ _ _
  mirror hz := Middle.mirror_eq _ hz.pos _ _ _

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler
