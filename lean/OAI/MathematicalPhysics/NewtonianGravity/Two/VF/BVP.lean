module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.BVPData
import OAI.MathematicalPhysics.NewtonianGravity.Two.VF.LaneSolver
import Mathlib.Tactic.FinCases

/-!
## The coupled lane system for a BVP

Given valid BVP data, set up and solve the coupled lanes moving both forwards and
backwards. The lane solver takes care of convergence and of preserving the parameter
regularity of all iterates. We verify at the fixed point that all boundary conditions hold.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF.BVP

open Matrix Filter Set

inductive Channel where
  | panel (w : End) (n : ℕ) (i : Fin 7)
  | seam (i : Fin 7)

abbrev Trace := Paths Channel

variable (b : BVP) (q : Model ℝ)

def base := sweepBase b.ε

def mode : Channel → Lane
  | .panel w n i => (b.p w n).lane i
  | .seam i =>
      let R := b.seam.radius i
      ⟨true, 0, R, R, R, 0⟩

/-- Unknown moving coordinates `path` on each panel, seam correction `front` and
unstable values `back` at seam. The seam lanes are dummy (zero derivative); we use
them only at time −1. -/
def path (y : Trace) (w : End) (n : ℕ) (t : ℝ) : State Jet :=
  fun i ↦ y (.panel w n i, t)

def front (y : Trace) : State Jet := fun i ↦ y (.seam i, -1)

def back (y : Trace) (w : End) : Jet := path y w 0 (-1) 0

def err (z : Sweep ℂ) (y : Trace) (w : End) (n : ℕ) (t : ℝ) : State Jet :=
  ((b.p w n).P z t)⁻¹ *ᵥ path y w n t

def force (z : Sweep ℂ) (y : Trace) : Channel → ℝ → Jet
  | .panel w n i, t => (b.p w n).forcing q.lift z t (b.err z y w n t) i
  | .seam _, _ => 0

def across (z : Sweep ℂ) (y : Trace) (w : End) (n : ℕ) :=
  (b.p w n).cross (b.p w (n+1)) z (b.err z y w n 1)

def update (z : Sweep ℂ) (y : Trace) :=
  b.seam.update b.first q.lift z (front y) (back y)

def stableStart (z : Sweep ℂ) (y : Trace) (w : End) : ℕ → State Jet
  | 0 => Collar.toPanel b.first z (b.seam.X z + b.update q z y) w
  | n+1 => b.across z y w n

def start (z : Sweep ℂ) (y : Trace) : Channel → Jet
  | .seam i => b.update q z y i
  | .panel w n i =>
      if i = 0 then path y w n 1 0 + (path y w (n+1) (-1) 0 - b.across z y w n 0)
      else b.stableStart q z y w n i

def sys : LaneSystem Channel (Sweep ℂ) :=
  ⟨b.base, b.mode, b.force q, b.start q⟩

namespace Valid
variable {b q} (v : b.Valid q.lift)

theorem lo : (-1 : ℝ) ∈ interval := left_mem_Icc.mpr (by norm_num)
theorem hi : (1 : ℝ) ∈ interval := right_mem_Icc.mpr (by norm_num)

section Checks

variable {z : Sweep ℂ} (hz : z ∈ b.base.s)
variable {y : Trace} (hy : Admissible b.mode y)

include hy in
theorem front_fits : Fits b.seam.radius (front y) :=
  fun i ↦ hy.left (.seam i)

include hy in
theorem back_bound (w) : ‖back y w‖ ≤ (b.first w).left 0 :=
  hy.left (.panel w 0 0)

include v

theorem valid (i) : (b.mode i).Valid := by
  cases i with
  | panel w n i => exact (v.panel w n).lane i
  | seam i =>
    have h := v.seam.radius_pos i
    refine ⟨h, h, le_rfl, le_rfl, le_rfl, ?_⟩
    change Real.exp (2 * 0) * b.seam.radius i + _ * 0 ≤ _
    rw [mul_zero, Real.exp_zero, one_mul, mul_zero, add_zero]
    exact le_rfl

theorem unstable (w n) : ((b.p w n).lane 0).stable = false := by
  rw [(v.panel w n).stable, decide_eq_false (not_not.mpr rfl)]

theorem stable (w n) {i} (hne : i ≠ 0) : ((b.p w n).lane i).stable = true := by
  rw [(v.panel w n).stable, decide_eq_true hne]

include hz

theorem path_eq (y w n) {t} (ht : t ∈ interval) :
    path y w n t = (b.p w n).P z t *ᵥ b.err z y w n t :=
  (mulVec_solve ((v.panel w n).test z hz t ht).unit _).symm

theorem diffP (w n i j) :
    DifferentiableOn ℝ (fun t ↦ (b.p w n).P z t i j) interval :=
  fun t ht ↦ ((v.panel w n).derivP z hz t ht i j).differentiableWithinAt

include hy

theorem err_fits (w n) {t} (ht : t ∈ interval) :
    Fits (b.p w n).radius ((b.p w n).P z t *ᵥ b.err z y w n t) := by
  rw [← v.path_eq hz y w n ht]
  exact fun i ↦ hy.bound (.panel w n i) t ht

theorem err_right (w n) :
    Fits (b.p w n).right ((b.p w n).P z 1 *ᵥ b.err z y w n 1) := by
  rw [← v.path_eq hz y w n hi]
  exact fun i ↦ hy.right (.panel w n i)

theorem force_bound (k t) (ht : t ∈ interval) :
    ‖b.force q z y k t‖ ≤ b.η * (b.mode k).force := by
  cases k with
  | seam _ =>
    change ‖(0 : Jet)‖ ≤ b.η * 0
    rw [norm_zero, mul_zero]
  | panel w n i =>
    exact (((v.panel w n).test z hz t ht).box _ (v.err_fits hz hy w n ht)).2.2.2 i

theorem start_bound (k) :
    ‖b.start q z y k‖ ≤ b.η * (b.mode k).inRadius := by
  have hs := (v.seam.test z hz).box _ (front_fits hy) _ (back_bound hy)
  have hj w n := v.joint w n z hz _ (v.err_right hz hy w n)
  cases k with
  | seam i => exact hs.1 i
  | panel w n i =>
    rw [start, mode, Lane.inRadius]
    split
    · subst i
      rw [v.unstable, ite_eq_right Bool.false_ne_true, v.path_eq hz y w n hi]
      exact (hj w n).2 _ (hy.left (.panel w (n+1) 0))
    · rename_i hne
      rw [ite_eq_left (v.stable w n hne)]
      cases n with
      | zero => exact hs.2 w i hne
      | succ n => exact (hj w n).1 i hne

omit v hz hy in
theorem mulVec_cont {P : ℝ → Mat Jet} {x : ℝ → State Jet}
    (hP : ∀ i j, ContinuousOn (fun t ↦ P t i j) interval)
    (hx : ∀ i, ContinuousOn (fun t ↦ x t i) interval) (i) :
    ContinuousOn (fun t ↦ (P t *ᵥ x t) i) interval :=
  continuousOn_finsetSum Finset.univ fun j _ ↦ (hP i j).mul (hx j)

theorem force_cont_panel (w n i) :
    ContinuousOn (b.force q z y (.panel w n i)) interval := by
  have pv := v.panel w n
  have dp := v.diffP hz w n
  have di := diff_matrix_inverse dp (fun t ht ↦ (pv.test z hz t ht).unit)
  have cp i j := (dp i j).continuousOn
  have ce : ∀ i, ContinuousOn (fun t ↦ b.err z y w n t i) interval :=
    mulVec_cont (fun i j ↦ (di i j).continuousOn) (fun j ↦ hy.cont (.panel w n j))
  have cx i : ContinuousOn (fun t ↦ (b.p w n).X z t i) interval :=
    fun t ht ↦ (pv.derivX z hz t ht i).continuousWithinAt
  have cr i : ContinuousOn
      (fun t ↦ rhs q.lift ((b.p w n).X z t + b.err z y w n t) i) interval :=
    fun t ht ↦ ((pv.test z hz t ht).box _ (v.err_fits hz hy w n ht)).1.tendsto
      (fun _ ↦ tendsto_const_nhds) (fun i ↦ ((cx i).add (ce i)) t ht) i
  exact ((mulVec_cont (pv.contdP z hz) ce i).add
    (mulVec_cont cp (fun i ↦ (continuousOn_const.smul (cr i)).sub (pv.contdX z hz i)) i)).sub
      (continuousOn_const.smul (mulVec_cont cp ce i))

theorem force_cont (k) : ContinuousOn (b.force q z y k) interval := by
  cases k with
  | seam _ => exact continuousOn_const
  | panel w n i => exact v.force_cont_panel hz hy w n i

end Checks

/-! ### Regularity of the system -/

section Reg

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℂ T]
  {D : Jet.Base T} {p : T → Sweep ℂ} (hp : D.Map b.base p)
  {y : T → Trace} (hy : ∀ a ∈ D.s, Admissible b.mode (y a))
  (hr : ∀ i, ∀ t ∈ interval, D.Reg (fun a ↦ y a (i, t)))

theorem pack_reg {s : T → Fin 5 → Jet} {h : T → End → Jet}
    (hs : ∀ i, D.Reg (fun a ↦ s a i)) (hh : ∀ w, D.Reg (fun a ↦ h a w)) (i) :
    D.Reg (fun a ↦ Collar.pack (s a) (h a) i) := by
  fin_cases i
  · exact hs 0
  · exact hs 1
  · exact hs 2
  · exact hs 3
  · exact hs 4
  · exact hh .outgoing
  · exact hh .incoming

include v hp

theorem toPanel_reg {x : T → State Jet} (hx : ∀ i, D.Reg (fun a ↦ x a i))
    (w i) : D.Reg (fun a ↦ Collar.toPanel b.first (p a) (x a) w i) := by
  have hinit i : D.Reg (fun a ↦ w.initial (p a) (x a) i) := by
    cases w
    · exact (hx i).add (hp.reg (jumpJet_reg i))
    · exact .reflect hx i
  exact .mulVec (fun j k ↦ hp.reg ((v.panel w 0).regP _ lo j k))
    (fun j ↦ (hinit j).sub (hp.reg ((v.panel w 0).regX _ lo j))) i

include hr

theorem err_reg (w n) {t} (ht : t ∈ interval) (i) :
    D.Reg (fun a ↦ b.err (p a) (y a) w n t i) := by
  have pv := v.panel w n
  exact .mulVec (.matrix_inverse
      (fun j k ↦ hp.reg (pv.regP _ ht j k))
      (fun _ ha ↦ (pv.test _ (hp.maps ha) _ ht).unit))
    (fun j ↦ hr (.panel w n j) t ht) i

theorem across_reg (w n i) :
    D.Reg (fun a ↦ b.across (p a) (y a) w n i) :=
  .mulVec (fun j k ↦ hp.reg ((v.panel w (n+1)).regP _ lo j k))
    (fun j ↦ ((hp.reg ((v.panel w n).regX _ hi j)).sub
      (hp.reg ((v.panel w (n+1)).regX _ lo j))).add (v.err_reg hp hr w n hi j)) i

include hy

theorem force_reg (k) {t} (ht : t ∈ interval) :
    D.Reg (fun a ↦ b.force q (p a) (y a) k t) := by
  cases k with
  | seam _ => exact .zero
  | panel w n i =>
    have pv := v.panel w n
    have e := v.err_reg hp hr w n ht
    have P i j := hp.reg (pv.regP _ ht i j)
    have dP i j := hp.reg (pv.regdP _ ht i j)
    let x a := (b.p w n).X (p a) t + b.err (p a) (y a) w n t
    have r j : D.Reg (fun a ↦ rhs q.lift (x a) j) :=
      .rhs (fun a ha ↦ ((pv.test _ (hp.maps ha) t ht).box _
        (v.err_fits (hp.maps ha) (hy a ha) w n ht)).1)
        (fun _ ↦ .ofReal _) (fun j ↦ (hp.reg (pv.regX t ht j)).add (e j)) j
    exact .sub (.add (.mulVec dP e i)
      (.mulVec P (fun j ↦ ((r j).smul _).sub (hp.reg (pv.regdX t ht j))) i))
      (.smul (.mulVec P e i) _)

theorem update_reg (i) :
    D.Reg (fun a ↦ b.update q (p a) (y a) i) := by
  have e j : D.Reg (fun a ↦ front (y a) j) := hr _ _ lo
  let x a := b.seam.X (p a) + front (y a)
  have hx j : D.Reg (fun a ↦ x a j) := (hp.reg (v.seam.regX j)).add (e j)
  have u : D.Reg (fun a ↦ b.seam.uJet (p a)) :=
    hp.reg (.add (.ofReal _) (.mul (.ofReal _) sJet_reg))
  have H : D.Reg (fun a ↦ b.seam.HJet (p a)) :=
    hp.reg (.add (.ofReal _) (.mul (.ofReal _) hJet_reg))
  have hs j : D.Reg (fun a ↦ VF.seam q.lift (b.seam.uJet (p a)) (b.seam.HJet (p a)) (x a) j) :=
    .seam (fun a ha ↦ ((v.seam.test _ (hp.maps ha)).valid _ (front_fits (hy a ha))).1)
      (fun _ ↦ .ofReal _) u H hx j
  exact (e i).sub (.mulVec (fun j k ↦ hp.reg (v.seam.regB j k))
    (pack_reg hs (fun w ↦ (v.toPanel_reg hp hx w 0).sub (hr (.panel w 0 0) _ lo))) i)

theorem start_reg (k) :
    D.Reg (fun a ↦ b.start q (p a) (y a) k) := by
  cases k with
  | seam i => exact v.update_reg hp hy hr i
  | panel w n i =>
    by_cases h : i = 0
    · simp only [start, ite_eq_left h]
      exact (hr (.panel w n 0) _ hi).add ((hr (.panel w (n+1) 0) _ lo).sub
        (v.across_reg hp hr w n 0))
    · simp only [start, ite_eq_right h]
      cases n with
      | zero =>
        exact v.toPanel_reg hp
          (fun j ↦ (hp.reg (v.seam.regX j)).add (v.update_reg hp hy hr j)) w i
      | succ n => exact v.across_reg hp hr w n i

end Reg

include v in
theorem checked : (b.sys q).Check b.η where
  range := v.strict
  valid := v.valid
  cont hz _ hy := v.force_cont hz hy
  force hz _ hy := v.force_bound hz hy
  start hz _ hy := v.start_bound hz hy
  reg hp _ hy hr i := ⟨v.start_reg hp hy hr i, fun _ ht ↦ v.force_reg hp hy hr i ht⟩

end Valid

/-! ### The solution -/

/-- The system's solution (in lane coordinates). -/
def tracePath := (b.sys q).solution

/-- Seam state. -/
def x (z) := b.seam.X z + front (b.tracePath q z)

/-- Panel states. -/
def state (z) (w : End) (n : ℕ) (t : ℝ) :=
  (b.p w n).X z t + b.err z (b.tracePath q z) w n t

namespace Valid
variable {b q} (v : b.Valid q.lift)
include v

theorem x_reg (i) : b.base.Reg (fun z ↦ b.x q z i) :=
  (v.seam.regX i).add (v.checked.solution_reg (.seam i) (-1))

theorem state_reg (w n) {t} (ht : t ∈ interval) (i) :
    b.base.Reg (fun z ↦ b.state q z w n t i) :=
  ((v.panel w n).regX t ht i).add (v.err_reg
    (show b.base.Map b.base id from ⟨fun _ ↦ id, id⟩)
    (fun k t _ ↦ v.checked.solution_reg k t) w n ht i)

section

variable {z : Sweep ℂ} (hz : z ∈ b.base.s)
include hz

theorem x_fits : Fits b.seam.radius (front (b.tracePath q z)) :=
  front_fits (v.checked.admissible hz)

theorem x_valid :
    let a := b.x q z
    SeamRegular q.lift (b.seam.uJet z) (b.seam.HJet z) a ∧
    DataRegular q.lift a ∧ RHSRegular q.lift a ∧
    (seamData q.lift a 1).Pos ∧ (rhs q.lift a 1).Pos :=
  (v.seam.test z hz).valid _ (v.x_fits hz)

theorem state_valid (w n) {t} (ht : t ∈ interval) :
    RHSRegular q.lift (b.state q z w n t) ∧ (b.state q z w n t 0).Pos :=
  let h := ((v.panel w n).test z hz t ht).box _
    (v.err_fits hz (v.checked.admissible hz) w n ht)
  ⟨h.1, h.2.1⟩

theorem start_eq (k) :
    b.tracePath q z (k, (b.mode k).start) = b.start q z (b.tracePath q z) k :=
  v.checked.solution_start hz k

theorem stable_eq (w n) {i} (hne : i ≠ 0) :
    path (b.tracePath q z) w n (-1) i = b.stableStart q z (b.tracePath q z) w n i := by
  have h := v.start_eq hz (.panel w n i)
  rw [mode, Lane.start, Lane.d, ite_eq_left (v.stable w n hne), start, ite_eq_right hne] at h
  exact h

theorem across_eq (w n) :
    path (b.tracePath q z) w (n+1) (-1) = b.across z (b.tracePath q z) w n := by
  funext i
  by_cases he : i = 0
  · subst i
    have h := v.start_eq hz (.panel w n 0)
    rw [mode, Lane.start, Lane.d, v.unstable, ite_eq_right Bool.false_ne_true,
      neg_neg, start, ite_eq_left rfl] at h
    exact sub_eq_zero.mp (add_eq_left.mp h.symm)
  · exact v.stable_eq hz w (n+1) he

theorem update_eq :
    b.update q z (b.tracePath q z) = front (b.tracePath q z) := by
  funext i
  exact (v.start_eq hz (.seam i)).symm

omit v hz in
theorem pack_eq_zero {s : Fin 5 → Jet} {h : End → Jet}
    (he : Collar.pack s h = 0) : s = 0 ∧ h = 0 := by
  constructor
  · funext i
    fin_cases i
    · exact congrFun he 0
    · exact congrFun he 1
    · exact congrFun he 2
    · exact congrFun he 3
    · exact congrFun he 4
  · funext w
    cases w
    · exact congrFun he 5
    · exact congrFun he 6

theorem seam_eq :
    VF.seam q.lift (b.seam.uJet z) (b.seam.HJet z) (b.x q z) = 0 ∧
    (fun w ↦ Collar.toPanel b.first z (b.x q z) w 0 - back (b.tracePath q z) w) = 0 := by
  apply pack_eq_zero
  apply mulVec_injective_of_isUnit (v.seam.test z hz).unit
  rw [mulVec_zero]
  exact sub_eq_self.mp (v.update_eq hz)

theorem seam_zero : VF.seam q.lift (b.seam.uJet z) (b.seam.HJet z) (b.x q z) = 0 :=
  (v.seam_eq hz).1

theorem toPanel_eq (w) :
    path (b.tracePath q z) w 0 (-1) = Collar.toPanel b.first z (b.x q z) w := by
  funext i
  by_cases he : i = 0
  · subst i
    exact (sub_eq_zero.mp (congrFun (v.seam_eq hz).2 w)).symm
  rw [v.stable_eq hz w 0 he, stableStart, v.update_eq hz, x]

theorem initial (w) : b.state q z w 0 (-1) = w.initial z (b.x q z) := by
  unfold state
  apply eq_sub_iff_add_eq'.mp
  apply mulVec_injective_of_isUnit ((v.panel w 0).test z hz _ lo).unit
  rw [← v.path_eq hz _ _ _ lo]
  exact v.toPanel_eq hz w

theorem matching (w n) : b.state q z w n 1 = b.state q z w (n+1) (-1) := by
  symm
  unfold state
  apply eq_sub_iff_add_eq'.mp
  apply mulVec_injective_of_isUnit ((v.panel w (n+1)).test z hz _ lo).unit
  rw [← v.path_eq hz _ _ _ lo, add_sub_right_comm]
  exact v.across_eq hz w n

theorem path_deriv (w n) {t} (ht : t ∈ interval) (i) :
    let P := b.p w n
    let vel := P.dt • rhs q.lift (b.state q z w n t) - P.dX z t
    HasDerivWithinAt (fun t ↦ path (b.tracePath q z) w n t i)
      ((P.dP z t *ᵥ b.err z (b.tracePath q z) w n t) i + (P.P z t *ᵥ vel) i)
      interval t := by
  have h : HasDerivWithinAt (fun t ↦ path (b.tracePath q z) w n t i)
      (((b.p w n).lane i).rate • path (b.tracePath q z) w n t i +
        b.force q z (b.tracePath q z) (.panel w n i) t) interval t :=
    v.checked.solution_deriv hz (.panel w n i) ht
  rw [v.path_eq hz _ w n ht, force, Panel.forcing, add_sub_cancel] at h
  exact h

theorem state_deriv (w n) {t} (ht : t ∈ interval) (i) :
    HasDerivWithinAt (fun t ↦ b.state q z w n t i)
      ((b.p w n).dt • rhs q.lift (b.state q z w n t) i) interval t := by
  let P := b.p w n
  let vel := P.dt • rhs q.lift (b.state q z w n t) - P.dX z t
  have hp := v.panel w n
  have hu : UniqueDiffWithinAt ℝ interval t :=
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)) t ht
  have he := deriv_solve (v := vel) ht hu (v.diffP hz w n)
    (fun s hs ↦ (hp.test z hz s hs).unit) (hp.derivP z hz t ht)
    (v.path_deriv hz w n ht) i
  exact ((hp.derivX z hz t ht i).add he).congr_deriv (add_sub_cancel ..)

end

/-! ### Decay on the tail

On the part of the tail where the reference states are exact equilibria, zero error
remains exactly zero each step if it (and its immediate neighbors) were zero. Therefore
uniform convergence of iteration also gives decay as the panel index tends to infinity.
-/

def Ref (b : BVP) (q : Model ℝ) (z : Sweep ℂ) (w : End) (n : ℕ) : Prop :=
  ∀ t ∈ interval, (b.p w n).X z t = equilibrium q.lift

def ZeroPanel (y : Trace) (w : End) (n : ℕ) : Prop :=
  ∀ t ∈ interval, path y w n t = 0

section
variable {z : Sweep ℂ} (hz : z ∈ b.base.s)
include hz

theorem dX_zero {w n} (hr : Ref b q z w n)
    {t} (ht : t ∈ interval) : (b.p w n).dX z t = 0 := by
  funext i
  have hu : UniqueDiffWithinAt ℝ interval t :=
    (uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1)) t ht
  exact hu.eq_deriv _ ((v.panel w n).derivX z hz t ht i)
    ((hasDerivWithinAt_const _ _ (equilibrium q.lift i)).congr
      (fun r h ↦ congrFun (hr r h) i) (congrFun (hr t ht) i))

theorem eq_regular {w n} (hr : Ref b q z w n) :
    RHSRegular q.lift (equilibrium q.lift) := by
  have hp := v.panel w n
  have h := (hp.test z hz _ hi).box 0
  rw [mulVec_zero, add_zero, hr _ hi] at h
  exact (h (fun i ↦ norm_zero.trans_le
    ((hp.lane i).left_pos.le.trans (hp.lane i).left_le))).1

omit v hz in
theorem err_zero (b : BVP) (z) {y w n} (hy : ZeroPanel y w n)
    {t} (ht : t ∈ interval) : b.err z y w n t = 0 := by
  rw [err, hy _ ht, mulVec_zero]

omit v hz in
theorem across_zero {w n y} (hL : Ref b q z w n) (hR : Ref b q z w (n+1))
    (hy : ZeroPanel y w n) :
    b.across z y w n = 0 := by
  rw [across, err_zero b z hy hi, Panel.cross, add_zero, hL _ hi, hR _ lo, sub_self, mulVec_zero]

theorem zero_step (he : rhs q (equilibrium q) = 0) {y w n}
    (a : Ref b q z w n) (c : Ref b q z w (n+1)) (d : Ref b q z w (n+2))
    (u : ZeroPanel y w n) (r : ZeroPanel y w (n+1)) (s : ZeroPanel y w (n+2)) :
    ZeroPanel ((b.sys q).apply z y) w (n+1) := by
  intro t ht
  funext i
  refine (b.sys q).apply_zero z y (.panel w (n+1) i) ?_ ?_ ht
  · change b.start q z y (.panel w (n+1) i) = 0
    rw [start]
    split
    · rw [r _ hi, s _ lo, across_zero c d r, sub_self, add_zero]
      rfl
    · rw [stableStart, across_zero a c u]
      rfl
  · intro τ hτ
    change b.force q z y (.panel w (n+1) i) τ = 0
    rw [force, err_zero b z r hτ, Panel.forcing, c _ hτ, add_zero,
      rhs_equilibrium_lift he (v.eq_regular hz c), smul_zero, v.dX_zero hz c hτ,
      sub_zero, mulVec_zero, mulVec_zero, Pi.zero_apply, add_zero, smul_zero, sub_zero]

end

theorem eventually_zero (he : rhs q (equilibrium q) = 0) (w) (k : ℕ) :
    ∀ᶠ n in atTop, ∀ z ∈ b.base.s, ZeroPanel ((b.sys q).iterate z k) w n := by
  induction k with
  | zero => exact .of_forall fun _ _ _ _ _ ↦ rfl
  | succ k ih =>
    have h := (v.tail w).and ih
    rw [← map_add_atTop_eq_nat 1, eventually_map]
    refine (h.and (((tendsto_add_atTop_nat 1).eventually h).and
      ((tendsto_add_atTop_nat 2).eventually h))).mono ?_
    rintro n ⟨⟨a, u⟩, ⟨c, r⟩, d, s⟩ z hz
    rw [LaneSystem.iterate, Function.iterate_succ_apply']
    exact v.zero_step hz he (a z hz) (c z hz) (d z hz) (u z hz) (r z hz) (s z hz)

omit v in
theorem err_small {L : Panel} {q : Model Jet} {η z t}
    (hl : L.Test q η z t) {d : ℝ} (hd : 0 < d) {e : State Jet}
    (h : ∀ i, ‖(L.P z t *ᵥ e) i‖ ≤ d * L.radius i) (i) :
    ‖e i‖ ≤ d * L.errorBound := by
  have hf : Fits L.radius (L.P z t *ᵥ d⁻¹ • e) := by
    intro j
    rw [mulVec_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd).le,
      inv_mul_le_iff₀ hd]
    exact h j
  have hb := (hl.box _ hf).2.2.1 i
  rwa [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd).le,
    inv_mul_le_iff₀ hd] at hb

theorem decay (he : rhs q (equilibrium q) = 0) (w) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ b.base.s, ∀ t ∈ interval, ∀ i,
      dist (b.state q z w n t i) (equilibrium q.lift i) < ε := by
  obtain ⟨M, hM⟩ := ((v.finite w).image Panel.errorBound).bddAbove
  have ht :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one v.strict.1.le v.strict.2).mul_const 2).mul_const M
  rw [zero_mul, zero_mul] at ht
  obtain ⟨k, hk⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  have hp := mul_pos (pow_pos v.strict.1 k) zero_lt_two
  refine ((v.tail w).and (v.eventually_zero he w k)).mono ?_
  rintro n ⟨hr, hu⟩ z hz t ht i
  have hm : (b.p w n).errorBound ≤ M := hM ⟨_, ⟨n, rfl⟩, rfl⟩
  rw [state, hr z hz t ht, Pi.add_apply, dist_eq_norm_sub, add_sub_cancel_left]
  refine (err_small ((v.panel w n).test z hz t ht) hp ?_ i).trans_lt
    ((mul_le_mul_of_nonneg_left hm hp.le).trans_lt hk)
  intro j
  rw [← v.path_eq hz _ _ _ ht, ← dist_zero_right, mul_assoc]
  have hu' : (b.sys q).iterate z k (.panel w n j, t) = 0 := congrFun (hu z hz t ht) j
  rw [← hu']
  exact v.checked.error hz _ _ _

end Valid
end OAI.MathematicalPhysics.NewtonianGravity.Two.VF.BVP

end

/-!
## Finishing the proof of the BVP solver theorem

Restrict the jet solution to real parameters, glue the panels to obtain
genuine outgoing solutions, and transfer the density test for the sweep.
-/

noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.Two.VF

open Set Filter
open scoped Topology

/-! ### Gluing consecutive panels -/

structure Clock where
  rate : ℕ → ℝ
  pos : ∀ n, 0 < rate n
  finite : (Set.range rate).Finite

namespace Clock

variable (c : Clock)

def node : ℕ → ℝ
  | 0 => 0
  | n+1 => node n + 2 * c.rate n

theorem mono : StrictMono c.node :=
  strictMono_nat_of_lt_succ fun n ↦ lt_add_of_pos_right _ (mul_pos zero_lt_two (c.pos n))

theorem exists_index {x : ℝ} (hx : 0 ≤ x) : ∃ n, x ∈ Ico (c.node n) (c.node (n+1)) := by
  obtain ⟨r, ⟨m, rfl⟩, h⟩ : ∃ r, IsLeast (range c.rate) r :=
    ⟨_, c.finite.isCompact.isLeast_sInf (range_nonempty _)⟩
  have hn (n) : n • (2 * c.rate m) ≤ c.node n := by
    induction n with
    | zero => rw [zero_smul]; exact le_rfl
    | succ n ih =>
      rw [succ_nsmul, node]
      exact add_le_add ih (mul_le_mul_of_nonneg_left (h ⟨n, rfl⟩) zero_le_two)
  obtain ⟨n, hlt⟩ := exists_nat_gt (x / (2 * c.rate m))
  rw [div_lt_iff₀ (mul_pos zero_lt_two (c.pos m)), ← nsmul_eq_mul] at hlt
  have hi := hlt.trans_le (hn n)
  clear hlt
  induction n with
  | zero => exact (not_lt.mpr hx hi).elim
  | succ n ih =>
    rcases lt_or_ge x (c.node n) with h | h
    · exact ih h
    · exact ⟨n, h, hi⟩

def idx (x : ℝ) := if hx : 0 ≤ x then (c.exists_index hx).choose else 0

theorem idx_mem {x} (hx : 0 ≤ x) : x ∈ Ico (c.node (c.idx x)) (c.node (c.idx x + 1)) := by
  rw [idx, dite_eq_left hx]
  exact (c.exists_index hx).choose_spec

theorem idx_lower {x n} (h : c.node n ≤ x) : n ≤ c.idx x :=
  let hx : 0 ≤ x := (c.mono.monotone (Nat.zero_le n)).trans h
  Nat.lt_succ_iff.mp (c.mono.lt_iff_lt.mp (h.trans_lt (c.idx_mem hx).2))

theorem idx_eq {x n} (hl : c.node n ≤ x) (hr : x < c.node (n+1)) : c.idx x = n :=
  let hx : 0 ≤ x := (c.mono.monotone (Nat.zero_le n)).trans hl
  le_antisymm (Nat.lt_succ_iff.mp
    (c.mono.lt_iff_lt.mp ((c.idx_mem hx).1.trans_lt hr))) (c.idx_lower hl)

def time (n : ℕ) (x : ℝ) := (x - c.node n) / c.rate n - 1

theorem time_left (n) : c.time n (c.node n) = -1 := by
  rw [time, sub_self, zero_div, zero_sub]

theorem time_right (n) : c.time n (c.node (n+1)) = 1 := by
  rw [time, node, add_sub_cancel_left, mul_div_cancel_right₀ _ (c.pos n).ne']
  norm_num

theorem time_maps (n) : MapsTo (c.time n) (Icc (c.node n) (c.node (n+1))) interval := by
  have hm : Monotone (c.time n) :=
    fun _ _ h ↦ sub_le_sub
      (div_le_div_of_nonneg_right (sub_le_sub h le_rfl) (c.pos n).le) le_rfl
  intro x hx
  exact ⟨(c.time_left n).symm.trans_le (hm hx.1), (hm hx.2).trans_eq (c.time_right n)⟩

variable {E : Type*}

def glue (p : ℕ → ℝ → E) (x : ℝ) := p (c.idx x) (c.time (c.idx x) x)

theorem at_node (p : ℕ → ℝ → E) (n) : c.glue p (c.node n) = p n (-1) := by
  rw [glue, c.idx_eq le_rfl (c.mono (Nat.lt_succ_self n)), time_left]

variable {p : ℕ → ℝ → E} (hp : ∀ n, p n 1 = p (n+1) (-1))
include hp

theorem glue_on (n) {x} (hx : x ∈ Icc (c.node n) (c.node (n+1))) :
    c.glue p x = p n (c.time n x) := by
  rcases hx.2.lt_or_eq with h | rfl
  · rw [glue, c.idx_eq hx.1 h]
  · rw [at_node, time_right, hp]

theorem deriv [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E}
    (hd : ∀ n t, t ∈ interval →
      HasDerivWithinAt (p n) (c.rate n • F (p n t)) interval t)
    {x} (hx : 0 ≤ x) :
    HasDerivWithinAt (c.glue p) (F (c.glue p x)) (Ici 0) x := by
  have localD n (h : x ∈ Icc (c.node n) (c.node (n+1))) :
      HasDerivWithinAt (c.glue p) (F (c.glue p x)) (Icc (c.node n) (c.node (n+1))) x := by
    have ht : HasDerivAt (c.time n) (1 / c.rate n) x :=
      (((hasDerivAt_id' x).sub_const _).div_const _).sub_const _
    have hh := (hd n _ (c.time_maps _ h)).scomp x ht.hasDerivWithinAt (c.time_maps n)
    rw [smul_smul, div_mul_cancel₀ _ (c.pos n).ne', one_smul, ← c.glue_on hp _ h] at hh
    exact hh.congr (fun _ h ↦ c.glue_on hp _ h) (c.glue_on hp _ h)
  obtain ⟨n, hl, hr⟩ := c.exists_index hx
  have h := localD n ⟨hl, hr.le⟩
  rcases hl.lt_or_eq with hl' | he
  · exact h.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hl' hr))
  cases n with
  | zero =>
    exact h.mono_of_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hr)))
  | succ n =>
    have hlt := (c.mono (Nat.lt_succ_self n)).trans_eq he
    have hu := (localD n ⟨hlt.le, he.ge⟩).union h
    rw [Icc_union_Icc_eq_Icc (c.mono.monotone (Nat.le_succ n))
      (c.mono.monotone (Nat.le_succ _))] at hu
    exact hu.mono_of_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds hlt hr))

end Clock

/-! ### Restriction to real parameters -/

def incl : Sweep ℝ →L[ℝ] Sweep ℂ :=
  (Complex.ofRealCLM.prodMap Complex.ofRealCLM).prodMap
    (ContinuousLinearMap.piMap fun _ ↦ Complex.ofRealCLM)

def basePart : Jet →L[ℝ] ℝ :=
  Complex.reCLM.comp (Jet.fstCLM.restrictScalars ℝ)

def project {ι : Type*} [Fintype ι] : (ι → Jet) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.piMap fun _ ↦ basePart

def slice {α : Type*} [Zero α] (s : α) : Sweep α := ((s, 0), 0)

theorem incl_real (b : BVP) (z : Sweep ℝ) : b.base.real (incl z) :=
  ⟨rfl, rfl, fun _ ↦ rfl⟩

theorem slice_incl (s : ℝ) : incl (slice s) = slice (s : ℂ) := rfl

theorem lift_real (q : Model ℝ) (i) : (q.lift i).IsReal := .ofReal _

theorem rhs_project {q : Model ℝ} {x : State Jet} (hr : RHSRegular q.lift x)
    (hx : ∀ i, (x i).IsReal) :
    project (rhs q.lift x) = rhs q (project x) :=
  funext (hr.fst_re (lift_real q) hx)

theorem data_project {q : Model ℝ} {x : State Jet} (hr : DataRegular q.lift x)
    (hx : ∀ i, (x i).IsReal) :
    project (seamData q.lift x) = seamData q (project x) :=
  funext (hr.fst_re (lift_real q) hx)

theorem seam_project {q : Model ℝ} {x : State Jet} {u H : Jet}
    (hr : SeamRegular q.lift u H x) (hu : u.IsReal) (hH : H.IsReal)
    (hx : ∀ i, (x i).IsReal) :
    project (seam q.lift u H x) = seam q u.fst.re H.fst.re (project x) :=
  funext (hr.fst_re (lift_real q) hu hH hx)

theorem ctrl_part (a b : ℝ) (x : Jet) :
    (Jet.ofReal a + Jet.ofReal b * x).fst.re = a + b * x.fst.re := by
  rw [Jet.fst_add, Complex.add_re, Jet.fst_mul, Jet.fst_ofReal, Jet.fst_ofReal,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem project_reflect (x : State Jet) :
    project (reflect x) = reflect (project x) := by
  funext i
  fin_cases i <;> rfl

namespace BVP

variable (b : BVP) (q : Model ℝ)

def xr (z : Sweep ℝ) := project (b.x q (incl z))

namespace Valid

variable {b q} (v : b.Valid q.lift)

theorem arc_small {s : ℝ} (hs : s ∈ arcDomain) : |s| < 1 :=
  abs_lt.mpr ⟨(by norm_num : -(1 : ℝ) < -1 / 2).trans_le hs.1,
    hs.2.trans_lt (by norm_num)⟩

include v

theorem slice_mem {s : ℂ} (hs : ‖s‖ < 1) : slice s ∈ b.base.s :=
  ⟨hs, norm_zero.trans_lt v.εpos, norm_zero.trans_lt v.εpos⟩

theorem slice_real {s : ℝ} (hs : |s| < 1) : incl (slice s) ∈ b.base.s := by
  rw [slice_incl]
  exact v.slice_mem (by rwa [Complex.norm_real, Real.norm_eq_abs])

theorem arc_nhds {s : ℝ} (hs : s ∈ arcDomain) :
    ∀ᶠ z in 𝓝 (slice s), incl z ∈ b.base.s :=
  (incl.continuous.tendsto _).eventually
    (b.base.isOpen.eventually_mem (v.slice_real (arc_small hs)))

section
variable {z : Sweep ℝ} (hz : incl z ∈ b.base.s)
include hz

omit v in
theorem analytic_of_reg {ι : Type*} [Fintype ι] {f : Sweep ℂ → ι → Jet}
    (hf : ∀ i, b.base.Reg (fun z ↦ f z i)) :
    AnalyticAt ℝ (fun z ↦ project (f (incl z))) z := by
  have ha : AnalyticAt ℂ f (incl z) :=
    AnalyticAt.of_eventually_differentiableAt ((b.base.isOpen.eventually_mem hz).mono fun _ hy ↦
      differentiableAt_pi.mpr fun i ↦ (hf i _ hy).diff)
  exact (project.analyticAt _).comp ((ha.restrictScalars (𝕜 := ℝ)).comp (incl.analyticAt _))

theorem x_real (i) : (b.x q (incl z) i).IsReal :=
  (v.x_reg i _ hz).real (incl_real b z)

theorem seam_ok :
    VF.seam q (b.seam.u + b.seam.du * z.1.1) (b.seam.H + b.seam.dH * z.1.2)
        (b.xr q z) = 0 ∧
      0 < seamData q (b.xr q z) 1 ∧ 0 < rhs q (b.xr q z) 1 := by
  obtain ⟨hs, hd, hr, hJ, hR⟩ := v.x_valid hz
  have hu : (b.seam.uJet (incl z)).IsReal :=
    .add (.ofReal _) (.mul (.ofReal _) ⟨rfl, rfl⟩)
  have hH : (b.seam.HJet (incl z)).IsReal :=
    .add (.ofReal _) (.mul (.ofReal _) ⟨rfl, rfl⟩)
  have h := seam_project hs hu hH (v.x_real hz)
  rw [v.seam_zero hz, map_zero, Collar.uJet, Collar.HJet, ctrl_part, ctrl_part] at h
  rw [xr, ← data_project hd (v.x_real hz), ← rhs_project hr (v.x_real hz)]
  exact ⟨h.symm, hJ, hR⟩

end

/-! ### Real orbits -/

def clock (v : b.Valid q.lift) (w : End) : Clock where
  rate n := (b.p w n).dt
  pos n := (v.panel w n).pos
  finite := by
    rw [show (fun n ↦ (b.p w n).dt) = Panel.dt ∘ b.p w from rfl, range_comp]
    exact (v.finite w).image _

def realState (b : BVP) (q : Model ℝ) (w : End) (z : Sweep ℝ) (n : ℕ) (t : ℝ) :=
  project (b.state q (incl z) w n t)

def orbit (v : b.Valid q.lift) (w) (z) :=
  (v.clock w).glue (realState b q w z)

section
variable {z : Sweep ℝ} (hz : incl z ∈ b.base.s) (w : End)
include hz

theorem panel_deriv (n t) (ht : t ∈ interval) :
    HasDerivWithinAt (realState b q w z n)
      ((v.clock w).rate n • rhs q (realState b q w z n t)) interval t := by
  let y := b.state q (incl z) w n
  have hd : HasDerivWithinAt y ((v.clock w).rate n • rhs q.lift (y t)) interval t :=
    hasDerivWithinAt_pi.mpr (v.state_deriv hz w n ht)
  have hr := (v.state_valid hz w n ht).1
  have hy i := (v.state_reg w n ht i _ hz).real (incl_real b z)
  change HasDerivWithinAt (project ∘ y) (_ • rhs q (project (y t))) _ _
  rw [← rhs_project hr hy, ← map_smul]
  exact project.hasFDerivAt.comp_hasDerivWithinAt t hd

theorem outgoing : Outgoing q
    (project (w.initial (incl z) (b.x q (incl z)))) (v.orbit w z) := by
  let c := v.clock w
  let p := realState b q w z
  have hp n : p n 1 = p (n+1) (-1) := congrArg project (v.matching hz w n)
  constructor
  · exact (c.at_node p 0).trans (congrArg project (v.initial hz w))
  intro x hx
  have ht := c.time_maps _ (Ico_subset_Icc_self (c.idx_mem hx))
  exact ⟨(v.state_valid hz w _ ht).2, c.deriv hp (v.panel_deriv hz w) hx⟩

end

variable (he : rhs q (equilibrium q) = 0)
include he

theorem outgoingAt (w : End) {f : Sweep ℝ → State ℝ}
    (hf : ∀ z, project (w.initial (incl z) (b.x q (incl z))) = f z)
    {s : ℝ} (hs : s ∈ arcDomain) : OutgoingAt q f (slice s) := by
  refine ⟨v.orbit w, (v.arc_nhds hs).mono fun z hz ↦ hf z ▸ v.outgoing hz w, ?_⟩
  let c := v.clock w
  let y (p : Sweep ℝ × ℝ) :=
    b.state q (incl p.1) w (c.idx p.2) (c.time (c.idx p.2) p.2)
  have e : equilibrium q = project (equilibrium q.lift) := by
    funext i
    change _ = (equilibrium q.lift i).fst.re
    rw [equilibrium_lift]
    rfl
  rw [e]
  filter_upwards [(v.arc_nhds hs).eventually_nhds] with z₀ hz₀
  apply (project.continuous.tendsto _).comp (f := y)
  apply tendsto_pi_nhds.mpr
  intro i
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := eventually_atTop.mp (v.decay he w hε)
  refine (hz₀.prod_mk (eventually_ge_atTop (c.node n))).mono ?_
  rintro ⟨z, t⟩ ⟨hz, ht⟩
  have ht' : 0 ≤ t := (c.mono.monotone (Nat.zero_le n)).trans ht
  exact hn _ (c.idx_lower ht) (incl z) hz _
    (c.time_maps _ (Ico_subset_Icc_self (c.idx_mem ht'))) i

end Valid

/-! ### Density -/

def data (z) := seamData q.lift (b.x q z)
def probe (s : ℂ) := b.data q (slice s)
def realData (s h : ℝ) := seamData q (b.xr q ((s, h), 0))

namespace Valid

variable {b q} (v : b.Valid q.lift)

include v

theorem data_reg (i) : b.base.Reg (fun z ↦ b.data q z i) :=
  .seamData (fun _ h ↦ (v.x_valid h).2.1) (fun _ ↦ .ofReal _) v.x_reg i

theorem probe_diff (s : ℂ) (hs : ‖s‖ < 1) (i) :
    DifferentiableAt ℂ (fun t ↦ b.probe q t i) s :=
  (v.data_reg i _ (v.slice_mem hs)).diff.comp s
    ((differentiableAt_id.prodMk (differentiableAt_const _)).prodMk (differentiableAt_const _))

theorem test : ArcSigns (jetDensity b.seam.du b.seam.dH (b.probe q)) :=
  v.seam.density _ v.probe_diff (fun _ hs ↦ ⟨_, v.x_fits (v.slice_mem hs), rfl⟩)

theorem read_data {z : Sweep ℝ} (hz : incl z ∈ b.base.s) :
    project (b.data q (incl z)) = seamData q (b.xr q z) :=
  data_project (v.x_valid hz).2.1 (v.x_real hz)

section
variable {s : ℝ} (hs : |s| < 1)
include hs

theorem probe_val (i) : b.realData q s 0 i = (b.probe q s i).fst.re :=
  congrFun (v.read_data (v.slice_real hs)).symm i

theorem deriv_s :
    deriv (fun t ↦ b.realData q t 0) s =
      fun i ↦ deriv (fun t : ℝ ↦ (b.probe q t i).fst.re) s := by
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  intro i
  have hd : DifferentiableAt ℂ (fun z ↦ (b.probe q z i).fst) s :=
    Jet.fstCLM.differentiableAt.comp _ (v.probe_diff _ (by rwa [Complex.norm_real,
      Real.norm_eq_abs]) i)
  exact hd.hasDerivAt.real_of_complex.differentiableAt.hasDerivAt.congr_of_eventuallyEq
    ((continuous_abs.continuousAt.eventually (gt_mem_nhds hs)).mono
      (fun _ ht ↦ v.probe_val ht i))

theorem deriv_h :
    deriv (b.realData q s) 0 = fun i ↦ (b.probe q s i).snd.re := by
  apply HasDerivAt.deriv
  apply hasDerivAt_pi.mpr
  intro i
  let p := incl (slice s)
  let d : Sweep ℂ := ((0, 1), 0)
  have hd : HasDerivAt (fun z : ℂ ↦ (b.data q (p + z • d) i).fst)
      (b.data q p i).snd ((0 : ℝ) : ℂ) :=
    (v.data_reg i _ (v.slice_real hs)).jet d rfl
  apply hd.real_of_complex.congr_of_eventuallyEq
  have ht : Tendsto (fun t ↦ incl ((s, t), 0)) (𝓝 0) (𝓝 p) :=
    (incl.continuous.comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const)).tendsto 0
  refine (ht.eventually (b.base.isOpen.eventually_mem (v.slice_real hs))).mono ?_
  intro t h
  have eq : p + (t : ℂ) • d = incl ((s, t), 0) := by
    change ((((s : ℂ), 0), 0) : Sweep ℂ) + (t : ℂ) • (((0, 1), 0) : Sweep ℂ) =
      (((s : ℂ), (t : ℂ)), 0)
    simp only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, Prod.mk_add_mk, add_zero,
      zero_add, mul_zero]
  dsimp only
  rw [eq]
  exact congrFun (v.read_data h).symm i

theorem density_eq :
    density q b.seam.du b.seam.dH (b.xr q) s =
      jetDensity b.seam.du b.seam.dH (b.probe q) s := by
  let du := b.seam.du
  let dH := b.seam.dH
  change (let ds := deriv (fun t ↦ b.realData q t 0) s
          let dh := deriv (b.realData q s) 0
          ds 2 * dh 0 - ds 0 * dh 2 + du * dH * (b.realData q s 0 1)^3) = _
  rw [v.deriv_s hs, v.deriv_h hs, v.probe_val hs]
  rfl

end

/-- From validity (and stationarity), solutions on both half-lines and
the density test as required by `ValSpec` at this parameter. -/
public theorem solves (he : rhs q (equilibrium q) = 0) : Nonempty (SweepSolution q) :=
  ⟨{
    u := b.seam.u
    H := b.seam.H
    du := b.seam.du
    dH := b.seam.dH
    du_pos := v.seam.du_pos
    dH_pos := v.seam.dH_pos
    x := b.xr q
    analytic := fun _ hs ↦ analytic_of_reg (v.slice_real (arc_small hs)) v.x_reg
    seam_ok := fun _ hs ↦ (v.arc_nhds hs).mono fun _ hz ↦ v.seam_ok hz
    incoming := fun _ hs ↦ v.outgoingAt he .incoming (fun _ ↦ project_reflect _) hs
    outgoing := fun _ hs ↦ v.outgoingAt he .outgoing (fun _ ↦ map_add project _ _) hs
    analytic_data := fun _ hs ↦ (analytic_of_reg (v.slice_real (arc_small hs)) v.data_reg).congr
      ((v.arc_nhds hs).mono fun _ hz ↦ v.read_data hz)
    signs := v.test.congr fun _ hs ↦
      ((continuous_abs.tendsto _).eventually (gt_mem_nhds (arc_small hs))).mono
        fun _ ht ↦ v.density_eq ht
  }⟩

end Valid
end BVP

end OAI.MathematicalPhysics.NewtonianGravity.Two.VF
