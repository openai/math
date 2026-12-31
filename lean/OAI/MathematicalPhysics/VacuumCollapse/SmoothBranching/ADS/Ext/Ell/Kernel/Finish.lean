module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.MerGlobal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EllReducedGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Theory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyPeterAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Kernel.Vanish
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Reduced.Trace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Engine.ReducedNatural

/-!
# Kernel theorem

Screen conditions, parity, regular bolt conditions and conclusion
of Schwarzschild kernel calculation (kernel arguments).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

section
namespace ADS.Ext.Ell.Kernel
open scoped VacuumCollapse.Extensions.Matrix

open Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

/-!
## Screen conditions

Transfer the screen equations to stationary frame components. The key geometric
calculation is the bend tensor: connection variation in a moving orthonormal frame.
At the screen the two principal curvatures coincide. We retain the radial projections
needed for the curvature row and the lapse and rotation tests.
-/

namespace PhotonSphere
open scoped TensorRing.Gen

local instance game : Problem := .screen

open Ax MeasureTheory
open Face (radV pt gam)

def ν := rim N
def μ := rim M

lemma νsq : ν * ν = 3⁻¹ := by rw [← sq]; exact rim_lapse
lemma νpos : 0 < ν := rim_N_pos
lemma μν : μ = 3 * ν := rim_M
lemma μsq : μ * μ = 3 := by rw [μν]; linear_combination 9 * νsq
lemma νμ : ν * μ = 1 := by rw [μν]; linear_combination 3 * νsq
lemma μpos : 0 < μ := by rw [μν]; exact mul_pos (by norm_num) νpos

variable (s : S2) (i j : Fin 3)

def slot (y : VF) : V 4 := fun a => lip s (y a)

def τ : V 4 := μ • dt
def base : V 4 := Pi.single i.succ 1
def e : V 4 := base i - s.val i • radV s

lemma dt_single : dt = (Pi.single 0 1 : V 4) := by
  funext a
  cases a using Fin.cases
  · rfl
  · simp [dt_succ]

lemma rad0 : radV s 0 = 0 := rfl
lemma rads : radV s i.succ = s.val i := tx_succ ..

lemma dt_dot (y : V 4) : dt ⬝ᵥ y = y 0 := by rw [dt_single]; simp

lemma slot_t : slot s T = τ := by
  funext a
  cases a using Fin.cases <;> simp [slot, T0, Ts, lip_rad, τ, μ, dt_single]

lemma slot_r : slot s R = ν • radV s := by
  funext a
  cases a using Fin.cases <;> simp [slot, R0, Rs, lip_rad, lip_n, ν, rad0, rads]

lemma slot_e : slot s (E i) = e s i := by
  funext a
  cases a using Fin.cases <;>
    simp [slot, E0, Es, P, e, base, apply_ite (lip s), lip_n, Pi.single_apply, rad0, rads]

lemma in_dom : pt s ∈ dom game := point_mem three s

lemma lip_at : lip s = ev (in_dom s) := rfl

lemma slot_ev : slot s = evV (in_dom s) := rfl

lemma normal : radV s ⬝ᵥ radV s = 1 := by
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [rad0, zero_mul, zero_add, rads]
  have h := congrArg (lip s) nn
  simpa only [map_sum, map_mul, map_one, lip_n] using h

def Tan (y : V 4) := y ⬝ᵥ radV s = 0

lemma tan_t : Tan s τ := by rw [Tan, τ, smul_dotProduct, dt_dot, rad0, smul_zero]
lemma tan_e : Tan s (e s i) := by
  rw [Tan, e, sub_dotProduct, smul_dotProduct, normal]
  simp [base, rads]

lemma e0 : e s i 0 = 0 := by simp [e, base, rad0]

lemma τ0 : τ 0 = μ := by simp [τ, dt_single]

section
variable {s} {y y' : V 4} {H : Mat 4 4}

lemma Tan.left (hy : Tan s y) : y ᵥ* Face.tang s = y := by
  rw [Face.tang, Matrix.vecMul_sub, Matrix.vecMul_one, Matrix.vecMul_vecMulVec, hy,
    zero_smul, sub_zero]

lemma Tan.right (hy : Tan s y) : Face.tang s *ᵥ y = y := by
  rw [Face.tang, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, dotProduct_comm,
    hy]
  simp

lemma Tan.project (hy : Tan s y) (hy' : Tan s y') :
    bil (Face.cut s H) y y' = bil H y y' := by
  rw [Face.cut, bil, ← Matrix.mulVec_mulVec, hy'.right, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, hy.left]
  rfl

lemma bil_add (H K : Mat 4 4) : bil (H+K) y y' = bil H y y' + bil K y y' := by
  rw [bil, Matrix.add_mulVec, dotProduct_add]; rfl
lemma bil_sub (H K : Mat 4 4) : bil (H-K) y y' = bil H y y' - bil K y y' := by
  rw [bil, Matrix.sub_mulVec, dotProduct_sub]; rfl
lemma bil_scale (a : ℝ) : bil (a • H) y y' = a * bil H y y' := by
  rw [bil, Matrix.smul_mulVec, dotProduct_smul]; rfl
lemma dyad (v w : V 4) :
    bil (Matrix.vecMulVec v w) y y' = (v ⬝ᵥ y) * (w ⬝ᵥ y') := by
  rw [bil, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMulVec, smul_dotProduct, dotProduct_comm y]
  rfl

lemma Tan.angular (hy : Tan s y) : e s i ⬝ᵥ y = y i.succ := by
  rw [e, sub_dotProduct, smul_dotProduct, dotProduct_comm _ y, dotProduct_comm (radV s), hy]
  simp [base]

lemma Tan.gam (hy : Tan s y) : bil (Face.gam s) y y' = y ⬝ᵥ y' - 4/3 * (y 0 * y' 0) := by
  rw [Face.gam, bil_sub, bil_scale, dyad, dt_dot, dt_dot, bil, Matrix.dotProduct_mulVec, hy.left]

lemma gam_e (hy : Tan s y) : bil (gam s) (e s i) y = y i.succ := by
  rw [(tan_e s i).gam, hy.angular, e0]
  ring

end

lemma gam_t (y : V 4) : bil (gam s) τ y = -ν * y 0 := by
  rw [(tan_t s).gam, τ0, τ, smul_dotProduct, dt_dot, μν, smul_eq_mul]
  ring

lemma gam_tt : bil (gam s) τ τ = -1 := by rw [gam_t, τ0, neg_mul, νμ]

lemma gam_te : bil (gam s) τ (e s i) = 0 := by rw [gam_t, e0, mul_zero]

lemma gam_ee : bil (gam s) (e s i) (e s j) = lip s (P i j) := by
  rw [gam_e _ (tan_e s j), P_symm, ← slot_e s j]
  rw [slot, Es]

lemma gamUp_frame (a b : Fin 4) :
    Face.gamUp s a b = -(τ a * τ b) + ∑ l, e s l a * e s l b := by
  have ang (i j : Fin 3) :
      ∑ l, e s l i.succ * e s l j.succ = lip s (P i j) := by
    simp only [← slot_e, slot, Es, ← map_mul, ← map_sum]
    congr 1
    tensor_ring over ℚ [P_symm, PP]
  have ts (i : Fin 3) : τ i.succ = 0 := by simp [τ, dt_succ]
  have d0 : dt 0 = 1 := rfl
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    simp [Face.gamUp, Face.tang, Matrix.one_apply, τ0, ts, e0, ang, rad0, rads, d0, dt_succ,
      Matrix.vecMulVec_apply, μsq, P, apply_ite (lip s), lip_n, eq_comm]
  norm_num

lemma face_trace (H : Mat 4 4) : Face.tr s H = -bil H τ τ + ∑ i, bil H (e s i) (e s i) := by
  simp only [Face.tr, EE.pair, gamUp_frame, bil, dotProduct, Matrix.mulVec]
  tensor_ring

/-! ### Rotations -/

inductive Cycle : Fin 3 → Fin 3 → Fin 3 → Prop
  | xy : Cycle 0 1 2
  | yz : Cycle 1 2 0
  | zx : Cycle 2 0 1

variable {i j} {l : Fin 3}

lemma Cycle.cross (cy : Cycle i j l) (a b : V 3) :
    cross3 a b i = a j * b l - a l * b j := by cases cy <;> rfl

lemma Cycle.next (cy : Cycle i j l) : Cycle j l i := by cases cy <;> constructor
lemma Cycle.ne (cy : Cycle i j l) : i ≠ j := by cases cy <;> decide

lemma zero_vector {y : V 4} (t : y 0 = 0)
    (h : ∀ {i j l}, Cycle i j l → y l.succ = 0) : y = 0 := by
  funext a
  fin_cases a
  exact t
  exact h .yz
  exact h .zx
  exact h .xy

lemma motion0 (d : V 4) : Face.kill d (pt s) 0 = d 0 := rfl

lemma Cycle.motion_eq (cy : Cycle i j l) (d : V 4) :
    Face.kill d (pt s) i.succ = 3 * (d j.succ * s.val l - d l.succ * s.val j) := by
  rw [Face.kill, pt, tx_succ, sp_tx, cy.cross]
  simp only [sp, Pi.smul_apply, smul_eq_mul]
  ring

lemma tan_motion (d : V 4) : Tan s (Face.kill d (pt s)) := by
  rw [Tan, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_three, rad0, rads, rads, rads,
    Cycle.xy.motion_eq, Cycle.yz.motion_eq, Cycle.zx.motion_eq]
  ring

lemma motion_zero : Face.kill 0 (pt s) = 0 := by
  apply zero_vector rfl
  intro i j l cy
  rw [cy.next.next.motion_eq]; simp

lemma post_zero : Face.post 0 s = 0 := by rw [Face.post, motion_zero, Matrix.mulVec_zero]

lemma axis0 : axis (pt s) 0 = 0 := rfl

lemma three_cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> simp

lemma axis_motion : axis (pt s) = Face.kill (Pi.single 3 1) (pt s) := by
  have a : axis (pt s) (0:Fin 3).succ = -(3*s.val 1) := rfl
  have b : axis (pt s) (1:Fin 3).succ = 3*s.val 0 := rfl
  have c : axis (pt s) (2:Fin 3).succ = 0 := rfl
  funext l
  cases l using Fin.cases with
  | zero => rfl
  | succ l =>
    rcases three_cases l with rfl|rfl|rfl
    · rw [a, Cycle.xy.motion_eq]; simp +decide
    · rw [b, Cycle.yz.motion_eq]; simp +decide
    · rw [c, Cycle.zx.motion_eq]; simp +decide

lemma tan_axis : Tan s (axis (pt s)) := axis_motion s ▸ tan_motion s _

lemma motion_time : Face.kill (Pi.single 0 1) (pt s) = ν • τ := by
  rw [τ, smul_smul, νμ, one_smul]
  apply sub_eq_zero.mp
  apply zero_vector (sub_self 1)
  intro i j l cy
  rw [Pi.sub_apply, dt_succ, cy.next.next.motion_eq]
  simp

lemma Cycle.span (cy : Cycle i j l) (a : Fin 3) : a = i ∨ a = j ∨ a = l := by
  cases cy <;> rcases three_cases a with rfl|rfl|rfl <;> simp

lemma Cycle.motion_plane (cy : Cycle i j l) :
    Face.kill (Pi.single l.succ 1) (pt s) =
      (3:ℝ) • (s.val i • e s j - s.val j • e s i) := by
  have bu : s.val i • e s j - s.val j • e s i =
      s.val i • base j - s.val j • base i := by
    rw [e, e, smul_sub, smul_sub, smul_comm (s.val i) (s.val j)]
    abel
  rw [bu]
  funext a
  cases a using Fin.cases with
  | zero => simp [motion0, base]
  | succ b =>
    rcases cy.span b with h|h|h <;> rw [h] <;>
      simp [cy.motion_eq, cy.next.motion_eq, cy.next.next.motion_eq, base, cy.ne, cy.ne.symm,
        cy.next.ne, cy.next.ne.symm, cy.next.next.ne, cy.next.next.ne.symm]

/-! ### Testing low modes -/

def vol : ℝ := area2.real Set.univ

lemma rim_unit : rim (areaSum 1) = vol := by rw [rim, ev_area]; simp [vol]

lemma rim_integral {y : S2 → ℝ} (a : F) (h : ∀ s, lip s a = y s) :
    rim (areaSum a) = ∫ s, y s ∂area2 := by
  rw [rim, ev_area, ← funext h]
  rfl

lemma mean_constant {a : F} {z : ℝ} (h : ∀ s, lip s a = z) :
    rim (pick 1 a) = vol * z := by rw [pick_one, rim_integral _ h, integral_const]; rfl

lemma variance (i j : Fin 3) :
    rim (pick (n i) (n j)) = if j = i then vol/3 else 0 := by
  have a := congrArg rim (area_ang i (n j))
  rw [ang_n, P, map_sub, map_sub, mul_assoc, two_mul, map_add, map_add] at a
  rw [pick_def]
  split <;> simp only [*, ↓reduceIte, rim_unit, map_zero] at a ⊢ <;> linarith

lemma spin_test (cy : Cycle i j l) {o : Spins} (a b c : ℝ)
    (hi : ∀ s, lip s (o i) = b * s.val l - c * s.val j)
    (hj : ∀ s, lip s (o j) = c * s.val i - a * s.val l) :
    rim (rot i j o) = (2*vol/3) * c := by

  have Bi : Blank (o i - (b • n l - c • n j)) := fun s => by simp [hi, lip_n]
  have Bj : Blank (o j - (c • n i - a • n l)) := fun s => by simp [hj, lip_n]
  have ei := Bi.moment (n j)
  have ej := Bj.moment (n i)
  simp only [map_sub, map_smul, variance, cy.next.ne.symm, cy.next.next.ne, ↓reduceIte,
    smul_eq_mul] at ei ej
  rw [rot, map_sub]
  linear_combination ej - ei

lemma Cycle.all_rot {o : Spins} (zero : ∀ {i j l}, Cycle i j l → rim (rot i j o) = 0)
    (i j : Fin 3) : rim (rot i j o) = 0 := by
  have aux : ∀ {i j l}, Cycle i j l → rim (rot j i o) = 0 := by
    intro i j l cy
    rw [rot, ← neg_sub, map_neg, ← rot, zero cy, neg_zero]
  rcases three_cases i with rfl|rfl|rfl <;> rcases three_cases j with rfl|rfl|rfl <;>
    first | exact zero .xy | exact zero .yz | exact zero .zx | exact aux .xy | exact aux .yz
          | exact aux .zx | simp [rot]

/-! ### The exceptional motions -/

variable {f : VF} {d : V 4}

lemma lip_dot (f y : VF) :
    lip s (f ⬝ᵥ y) = slot s y ⬝ᵥ slot s f := by
  rw [dotProduct_comm (slot s y)]
  simp [slot, dotProduct, map_sum]

def Posted (f : VF) (d : V 4) := ∀ s, slot s f = Face.post d s

lemma Posted.time (hf : Posted f d) :
    rim (pick 1 (fT f)) = vol * (-ν * d 0) := by
  apply mean_constant
  intro s
  rw [fT, lip_dot, slot_t, hf, Face.post, ← bil, gam_t, motion0]

lemma Posted.ang (hf : Posted f d) (cy : Cycle i j l) :
    lip s (fE f i) = 3*d j.succ * s.val l - 3*d l.succ * s.val j := by
  rw [fE, lip_dot, slot_e, hf, Face.post, ← bil, gam_e _ (tan_motion s d), cy.motion_eq]; ring

lemma vol_pos : 0 < vol := area_pos

lemma Posted.test (hf : Posted f d) (ht : rim (pick 1 (fT f)) = 0)
    (he : ∀ i j, rim (rot i j (fE f)) = 0) : d = 0 := by
  apply zero_vector
  · rw [hf.time] at ht
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left vol_pos.ne')).resolve_left
      (neg_ne_zero.mpr νpos.ne')
  · intro i j l cy
    have hh := he i j
    rw [spin_test cy _ _ _ (fun s => hf.ang s cy) (fun s => hf.ang s cy.next)] at hh
    have := vol_pos
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (by positivity))).resolve_left
      (by norm_num)

lemma dir (h : ∀ s, slot s f = 0) : Dir f := by
  have bl (y : VF) : Blank (f ⬝ᵥ y) := fun s => by rw [lip_dot, h, dotProduct_zero]
  exact ⟨bl T, bl R, fun i => bl (E i)⟩

lemma Posted.probe (hf : Posted f d) : Probe f := by
  intro ht he
  apply dir
  intro s
  rw [hf, hf.test ht he, post_zero]

lemma Posted.source (hf : Posted f d) (z : f = 0) : d = 0 := by
  apply hf.test <;> simp [z, fT, rot, fE]

variable {h : MF} {H : V 4 → Mat 4 4}

/-- Values at screen points (also used for the strain). -/
def Matches (h : MF) (H : V 4 → Mat 4 4) :=
  ∀ s a b, lip s (h a b) = H (pt s) a b

lemma matches_of_rep (hh : RepM h H) : Matches h H :=
  fun s a b => (hh a b).eval (in_dom s)

lemma Matches.bil_on (hh : Matches h H) (v w : VF) :
    lip s (bil h v w) = bil (H (pt s)) (slot s v) (slot s w) := by
  simp only [bil, Matrix.mulVec, dotProduct, map_sum, map_mul, slot, hh s]

lemma Matches.dial (hh : Matches h H) (hs : h.IsSymm) (hd : Face.dial H = 0) : Dial h := by
  constructor
  · rw [pick_one]
    refine Eq.trans ?_ (congrFun hd 0)
    apply rim_integral
    intro s
    rw [z, bil_symm hs, hh.bil_on, slot_t, slot_r, motion_time, ← bil,
      bil_smul_left, bil_smul_right]
  · apply Cycle.all_rot
    intro i j l cy
    have eq : rim (areaSum ((3*μ) • (n i * w h j - n j * w h i))) = Face.dial H l.succ := by
      apply rim_integral
      intro s
      rw [← bil]
      simp only [map_smul, map_sub, map_mul, lip_n, w, hh.bil_on, slot_e, slot_r, cy.motion_plane,
        bil_smul_left, bil_smul_right, bil_sub_right, smul_eq_mul]
      linear_combination 3 *
        (s.val i * bil (H (pt s)) (radV s) (e s j) -
          s.val j * bil (H (pt s)) (radV s) (e s i)) * νμ

    rw [hd, Pi.zero_apply, map_smul, map_sub, ← pick_def, ← pick_def, ← rot, map_smul,
      smul_eq_mul] at eq
    exact (mul_eq_zero.mp eq).resolve_left (mul_ne_zero (by norm_num) μpos.ne')

/-! ### Kinematic row -/

section
variable {a b : ℝ}

lemma adj_tt : bil (Face.adjust s a b) τ τ = -2*a := by
  rw [Face.adjust, bil_add, dyad, dyad, dt_dot, τ0, dotProduct_comm _ τ,
    τ, smul_dotProduct, dt_dot, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    axis0, show dt 0 = 1 from rfl]
  simp only [smul_eq_mul]
  linear_combination -2*a/3 * μsq

lemma adj_ee (i j : Fin 3) : bil (Face.adjust s a b) (e s i) (e s j) = 0 := by
  rw [Face.adjust, bil_add, dyad, dyad, dt_dot, dt_dot, e0, e0]
  ring

lemma adj_te (i : Fin 3) :
    bil (Face.adjust s a b) τ (e s i) = μ*b*axis (pt s) i.succ := by
  rw [Face.adjust, bil_add, dyad, dyad, dt_dot, τ0, dt_dot, e0, mul_zero, add_zero,
    add_dotProduct, smul_dotProduct, smul_dotProduct, dt_dot, e0,
    dotProduct_comm, (tan_axis s).angular]
  simp only [smul_eq_mul]; ring

structure Skin (h : MF) (a b : ℝ) : Prop where
  round (i j : Fin 3) : Blank (k h i j - P i j * (EE.half * sphereTr h))
  time (s : S2) : lip s (2*p h - sphereTr h) = 4*a
  velocity (s : S2) (i : Fin 3) : lip s (v h i) = μ*b*axis (pt s) i.succ

lemma Matches.skin (hh : Matches h H) (hk : Face.kin H a b = 0) : Skin h a b := by
  let ψ (s : S2) := Face.tr s (H (pt s) - Face.adjust s a b) / 3
  have tang (s) {y t} (hy : Tan s y) (ht : Tan s t) :
      bil (H (pt s)) y t = ψ s * bil (gam s) y t + bil (Face.adjust s a b) y t := by
    rw [← sub_eq_iff_eq_add, ← bil_sub, ← hy.project ht, ← bil_scale]
    rw [sub_eq_zero.mp (congrFun hk s)]
  have ang (s i j) : lip s (k h i j) = ψ s * lip s (P i j) := by
    rw [k, hh.bil_on, slot_e, slot_e, tang s (tan_e ..) (tan_e ..), gam_ee, adj_ee, add_zero]
  have trace (s) : lip s (sphereTr h) = ψ s * 2 := by
    change lip s (∑ i, k h i i) = _
    simp only [map_sum, ang, ← Finset.mul_sum]
    rw [← map_sum, trP, map_ofNat]

  constructor
  · intro i j s
    rw [map_sub, ang, map_mul, map_mul, lip_half, trace]; ring
  · intro s
    rw [map_sub, map_mul, map_ofNat, trace, p, map_neg, hh.bil_on, slot_t,
      tang s (tan_t _) (tan_t _), gam_tt, adj_tt]
    ring
  · intro s i
    rw [v, hh.bil_on, slot_t, slot_e, tang s (tan_t _) (tan_e ..), gam_te, mul_zero,
      zero_add, adj_te]

namespace Skin

variable (hs : Skin h a b)
include hs

lemma xy (s : S2) :
    lip s (v h 0) = -(μ*b*3*s.val 1) ∧
    lip s (v h 1) = μ*b*3*s.val 0 ∧ lip s (v h 2) = 0 := by
  rw [hs.velocity, hs.velocity, hs.velocity]
  change μ*b * -(3*s.val 1) = _ ∧ μ*b*(3*s.val 0) = _ ∧ μ*b*0 = 0
  simp [mul_assoc]

lemma spin_off (hz : rim (rot 0 1 (v h)) = 0) : b = 0 := by
  rw [spin_test Cycle.xy 0 0 (μ*b*3)
    (fun s => by rw [(hs.xy s).1]; ring)
    (fun s => by rw [(hs.xy s).2.1]; ring)] at hz
  have := vol_pos
  have := μpos
  by_contra h
  exact mul_ne_zero (by positivity)
    (mul_ne_zero (mul_ne_zero μpos.ne' h) (by norm_num)) hz

lemma locked (hz : rim (rot 0 1 (v h)) = 0) (i : Fin 3) : Blank (v h i) := by
  intro s
  rw [hs.velocity, hs.spin_off hz, mul_zero, zero_mul]

lemma clock : ∃ y : I, Blank (2 * p h - sphereTr h - σ y) := by
  refine ⟨algebraMap ℝ I (4*a), fun s => ?_⟩
  rw [map_sub, hs.time, lip_rad, rim.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]

lemma shift : Blank (sdiv (v h)) := by
  let y := algebraMap ℝ I (μ*b*3)
  have yr (s) : lip s (σ y) = μ*b*3 := by simp [y]
  have B₀ : Blank (v h 0 + σ y * n 1) := fun s => by
    rw [map_add, map_mul, yr, lip_n, (hs.xy s).1, neg_add_cancel]
  have B₁ : Blank (v h 1 - σ y * n 0) := fun s => by
    rw [map_sub, map_mul, yr, lip_n, (hs.xy s).2.1, sub_self]
  have B₂ : Blank (v h 2) := fun s => (hs.xy s).2.2
  intro s
  rw [sdiv_adiv, adiv, Fin.sum_univ_three, map_mul, map_add, B₂.ang 2 s, add_zero, map_add]
  apply mul_eq_zero_of_right
  have a := B₀.ang 0 s
  have b := B₁.ang 1 s
  simp only [map_add, map_sub, ang_mul, ang_rad, ang_n, zero_mul, zero_add] at a b
  rw [P_symm] at a
  linear_combination a + b

lemma off (hz : h = 0) : a = 0 ∧ b = 0 := by
  subst h
  have bt := hs.time (Classical.arbitrary S2)
  simp [p, sphereTr, bil] at bt
  exact ⟨by linarith, hs.spin_off (by simp [rot, v, bil])⟩

end Skin
end

/-! ### The curvature row -/

def nabPart (h : MF) (y t : VF) :=
  bil (nab h y) t R + bil (nab h t) y R - bil (nab h R) y t

def bendPart (h : MF) (y t : VF) (a d : I) (g : F) :=
  nabPart h y t + (σ a + σ d) * bil h y t - σ a * q h * g

lemma part_tt :
    bendPart h T T u u (-1) = δ R (p h) - σ u * q h := by
  simp only [bendPart, nabPart, nab_eq, δ_T, conn_TT, conn_TR, conn_RT, bil_smul_left,
    bil_smul_right, bil_zero_left, bil_zero_right, p, q, map_neg]
  ring

lemma part_te (hs : h.IsSymm) (i : Fin 3) :
    bendPart h T (E i) u b 0 = δ (E i) (z h) - δ R (v h i) := by
  simp only [bendPart, nabPart, nab_eq, δ_T, conn_TE, conn_TR, conn_ET, conn_ER,
    conn_RT, conn_RE, bil_smul_right, bil_zero_left, bil_zero_right, z, v, bil_symm hs (E i) T]
  ring

lemma part_ee (hs : h.IsSymm) :
    ∑ i, bendPart h (E i) (E i) b b (P i i) =
      2 * sdiv (w h) + 2 * σ b * q h - δ R (sphereTr h) := by
  simp only [bendPart, nabPart, nab_eq, conn_EE, conn_ER, conn_RE, bil_sub_left, bil_smul_left,
    bil_smul_right, bil_zero_left, bil_zero_right, bil_symm hs (E _) R, q, sphereTr, sdiv, w,
    map_sum]
  tensor_ring over ℚ [trP, n_bil_right R h]

structure Trace (h : MF) (H : V 4 → Mat 4 4) : Prop where
  rep : RepM h H
  symm : h.IsSymm
  near (s : S2) : EE.Spot.IsSymmAt H (pt s)

lemma Trace.matchesLip (hh : Trace h H) : Matches h H := matches_of_rep hh.rep

section
open EE.Spot Cal

attribute [local instance] laws_real

variable [Kerr.BLTheory]

lemma normal_up (j) :
    ∑ a, radV s a * (schw (pt s))⁻¹ a j = ν * lip s (R j) := by
  have push (a) : (schw (pt s))⁻¹ a j = lip s (g⁻¹ a j) := (inv_ev (in_dom s) a j).symm
  simp only [push, inverse, map_add, map_sum, map_mul, map_neg]
  have dt : ∑ a, lip s (T a) * radV s a = 0 := by
    change slot s T ⬝ᵥ radV s = 0
    rw [slot_t]
    exact tan_t s
  have dr : ∑ a, lip s (R a) * radV s a = ν := by
    change slot s R ⬝ᵥ radV s = ν
    rw [slot_r, smul_dotProduct, normal, smul_eq_mul, mul_one]
  have de (i) : ∑ a, lip s (E i a) * radV s a = 0 := by
    change slot s (E i) ⬝ᵥ radV s = 0
    rw [slot_e]
    exact tan_e s i
  tensor_ring [dt, dr, de]

variable [EE.Theory]

lemma Trace.conn_var (hh : Trace h H) (y t : VF) :
    bil (∑ i, radV s i • Matrix.of (linChrist schw H (pt s) i)) (slot s y) (slot s t) =
      ν/2 * lip s (nabPart h y t) := by
  have move (i a b) :
      EE.Spot.nabla schw H (pt s) i a b = lip s (coord.nabla g h i a b) := by
    rw [lip_at]
    exact ((hh.rep.covariant i a b).eval (in_dom s)).symm
  rw [(schw_spot (high (in_dom s))).linChrist_eq (hh.near s)]
  simp only [bil, dotProduct, Matrix.mulVec, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
    EE.christ, show (EE.half : ℝ) = 2⁻¹ by simp [EE.half], move, slot, nabPart, nab,
    map_add, map_sub, map_mul, map_sum]
  tensor_ring! [normal_up s]

lemma Trace.bend (hh : Trace h H) {y t : VF} {a d : I} {z : F}
    (hy : Tan s (slot s y)) (ht : Tan s (slot s t))
    (ha : rim a = ν * 3⁻¹) (hd : rim d = ν * 3⁻¹)
    (hz : bil (gam s) (slot s y) (slot s t) = lip s z) :
    bil (Face.bend H s) (slot s y) (slot s t) = ν/2 * lip s (bendPart h y t a d z) := by
  rw [Face.bend, hy.project ht, bil_add, bil_scale, bil_sub, bil_scale, ← bil,
    hh.conn_var, hz, bendPart, map_sub, map_add, map_mul, map_add, map_mul, map_mul,
    lip_rad, lip_rad, ha, hd, q, hh.matchesLip.bil_on, hh.matchesLip.bil_on,
    slot_r, bil_smul_left, bil_smul_right]
  tensor_ring [νsq]

lemma Trace.tt (hh : Trace h H) :
    bil (Face.bend H s) τ τ = ν/2 * lip s (δ R (p h) - σ u * q h) := by
  rw [← slot_t s, ← part_tt]
  apply hh.bend s _ _ rim_u rim_u
  · rw [slot_t, gam_tt, map_neg, map_one]
  all_goals rw [slot_t]; exact tan_t s

lemma Trace.te (hh : Trace h H) (i : Fin 3) :
    bil (Face.bend H s) τ (e s i) =
      ν/2 * lip s (δ (E i) (z h) - δ R (v h i)) := by
  rw [← slot_t s, ← slot_e, ← part_te hh.symm]
  apply hh.bend s _ _ rim_u rim_b
  · rw [slot_t, slot_e, gam_te, map_zero]
  · rw [slot_t]; exact tan_t s
  · rw [slot_e]; exact tan_e ..

lemma Trace.ee (hh : Trace h H) (i : Fin 3) :
    bil (Face.bend H s) (e s i) (e s i) =
      ν/2 * lip s (bendPart h (E i) (E i) b b (P i i)) := by
  rw [← slot_e]
  apply hh.bend s _ _ rim_b rim_b
  · rw [slot_e, gam_ee]
  all_goals rw [slot_e]; exact tan_e ..

lemma Trace.curvature (hh : Trace h H) (hc : ∀ s, Face.tr s (Face.bend H s) = 0) :
    Blank (2 * sdiv (w h) + 3 * σ u * q h - δ R (tr h - q h)) := by
  intro s
  apply (mul_eq_zero.mp (show ν/2 * _ = 0 from ?_)).resolve_left (half_pos νpos).ne'

  rw [← hc s, face_trace, hh.tt]
  simp only [hh.ee, ← Finset.mul_sum, ← map_sum]
  rw [part_ee hh.symm, tr_eq]
  simp only [map_add, map_sub, map_mul, map_ofNat, lip_rad, rim_u, rim_b, ν]
  ring

lemma Trace.lapse (hh : Trace h H) (hw : Face.workL H = 0) :
    rim (pick 1 (δ R (p h) - σ u * q h)) = 0 := by
  have val (s) : bil (Face.bend H s) τ τ = 3 * Face.bend H s 0 0 := by
    rw [τ, bil_smul_left, bil_smul_right, ← mul_assoc, μsq, bil, dt_dot, dt_single]
    simp
  have eq : rim (areaSum ((ν/2) • (δ R (p h) - σ u * q h))) = 3 * Face.workL H := by
    rw [Face.workL, ← integral_const_mul]
    apply rim_integral
    intro s
    rw [map_smul, smul_eq_mul, ← hh.tt, val]
  rw [map_smul, map_smul, smul_eq_mul, ← pick_one, hw, mul_zero] at eq
  exact (mul_eq_zero.mp eq).resolve_left (half_pos νpos).ne'

lemma Trace.shift (hh : Trace h H) (hw : Face.workV H = 0) :
    rim (rot 0 1 (fun i => δ R (v h i))) = 0 := by
  let a (i : Fin 3) := δ (E i) (z h) - δ R (v h i)
  have eq : rim (areaSum ((3*(ν/2)) • (n 0 * a 1 - n 1 * a 0))) = μ * Face.workV H := by
    rw [Face.workV, ← integral_const_mul]
    apply rim_integral
    intro s
    have val : μ * (Face.bend H s *ᵥ axis (pt s)) 0 =
        bil (Face.bend H s) τ (axis (pt s)) := by rw [τ, bil_smul_left, bil, dt_dot]
    rw [val, axis_motion]
    rw [show (3:Fin 4) = (2:Fin 3).succ from rfl, Cycle.xy.motion_plane, bil_smul_right,
      bil_sub_right, bil_smul_right, bil_smul_right, hh.te, hh.te,
      map_smul, smul_eq_mul, map_sub, map_mul, map_mul, lip_n, lip_n]
    unfold a
    ring
  rw [map_smul, map_smul, smul_eq_mul, map_sub, ← pick_def, ← pick_def, hw, mul_zero] at eq
  have hz := (mul_eq_zero.mp eq).resolve_left (mul_pos (by norm_num) (half_pos νpos)).ne'
  unfold a at hz
  rw [map_sub (pick _), map_sub (pick _), pick_grad 0 1] at hz
  simp only [map_sub] at hz
  rw [rot, map_sub]
  linear_combination -hz

end

/-! ### Assembling screen conditions -/

open Cal EE.Spot

attribute [local instance] laws_real

variable [Kerr.BLTheory] [GaugeTheory] [EE.Theory]

lemma Trace.gauge (hh : Trace h H) : slot s (B h) = Face.B H (pt s) := by
  have m := schw_spot (high (in_dom s))
  rw [slot_ev, hh.rep.gauge.eval, m.reduced.bGauge_eq (hh.near s), Reduced.bForm_trace m (hh.near s)]
  rfl

lemma Trace.transfer (hh : Trace h H) {aux} (bc : Face.bc .m H aux = 0) :
    Photon h ∧ (h = 0 → aux = 0) := by
  rcases aux with ⟨a, b, d⟩
  simp only [Face.bc, Prod.mk_eq_zero] at bc
  obtain ⟨hk, hc, hp, hL, hV, hd⟩ := bc
  have po : Posted (B h) d := by
    intro s; rw [hh.gauge]
    exact sub_eq_zero.mp (congrFun hp s)
  have ski := hh.matchesLip.skin hk
  constructor
  · exact ⟨hh.matchesLip.dial hh.symm hd, ski.round, ski.clock, ski.shift, ski.locked,
      hh.curvature (congrFun hc), hh.lapse hL, hh.shift hV, po.probe⟩
  · intro hz
    have bz := po.source (by rw [hz, B_zero])
    obtain ⟨az, bz'⟩ := ski.off hz
    exact Prod.ext az (Prod.ext bz' bz)

variable {J : V 4 → V 4}

omit [Kerr.BLTheory] [GaugeTheory] [EE.Theory] in
lemma dir_transfer (hf : RepV f J) {aux} (bc : Face.bc .v J aux = 0) :
    Dir f ∧ aux = 0 := by
  simp only [Face.bc, Prod.mk_eq_zero] at bc
  refine ⟨dir (fun s => ?_), bc.2.2.2⟩
  rw [slot_ev, hf.eval]
  exact congrFun bc.1 s

omit [GaugeTheory] [EE.Theory] in
lemma flux_transfer (hf : RepV f J)
    (harm : Harm f) (high : OneEnd (Faint far) f)
    (post : ∀ s, J (pt s) = Face.post d s)
    (dial : Face.dial ((2:ℝ) • DeT.symD schw J) = 0) :
    d = 0 := by
  have po : Posted f d := fun s => by rw [slot_ev, hf.eval, post]
  have m : Matches (strain f) ((2:ℝ) • DeT.symD schw J) := by
    intro s a b
    rw [strain, Matrix.add_apply, Matrix.transpose_apply, map_add,
      Pi.smul_apply, deform_eq, lip_at,
      (hf.covariant a b).eval, (hf.covariant b a).eval]
    rfl
  have ms : (strain f).IsSymm := Matrix.IsSymm.ext fun a b => add_comm _ _
  exact po.source (harm.flux rfl high po.probe (m.dial ms dial))

end PhotonSphere

open Engine Ax

/-! ## Parity

First angular moments vanish if for each coordinate we have *some*
axis sign reversal symmetry including that coordinate.
-/

namespace Signs
open MeasureTheory

def Good (d : V 4) := ∀ i, d i ^ 2 = 1

variable {d : V 4}

namespace Good

lemma dot (hd : Good d) (v : V 3) :
    (sp d * v) ⬝ᵥ (sp d * v) = v ⬝ᵥ v :=
  Finset.sum_congr rfl fun i _ => by
    change d i.succ * v i * (d i.succ * v i) = _
    linear_combination v i ^ 2 * hd i.succ

def flip (hd : Good d) (w : S2) : S2 :=
  ⟨sp d * w.val, (hd.dot w.val).trans w.property⟩

lemma coe (hd : Good d) (w : S2) (i : Fin 3) :
    (hd.flip w).val i = d i.succ * w.val i := rfl

lemma mp (hd : Good d) : MeasurePreserving hd.flip area2 area2 :=
  sph.mp_orthogonal (LinearMap.mulLeft ℝ (sp d)) (fun x =>
    congrArg Real.sqrt (hd.dot x)) (fun _ => rfl)

lemma point_flip (hd : Good d) (s : ℝ) (w : S2) :
    point s (hd.flip w).val = Matrix.diagonal d *ᵥ point s w.val := by
  funext i
  rw [Matrix.mulVec_diagonal, point, point]
  cases i using Fin.cases with
  | zero => rw [tx_zero, tx_zero, mul_zero]
  | succ i => simp only [tx_succ, Pi.smul_apply, smul_eq_mul, hd.coe]; ring

variable [game : Problem] {i : Fin 3} {hd : Good d}

lemma odd (hi : d i.succ = -1) {a : F}
    (h : ∀ s (hs : s ∈ ray game) w, shell hs w a = shell hs (hd.flip w) a) :
    pick (n i) a = 0 := by
  apply Script.ext; intro s hs
  rw [map_zero, ev_pick]
  set b := fun w => shell hs w (n i) * shell hs w a
  have cb : Continuous b := (shell_cont hs (n i)).mul (shell_cont hs a)
  have eq : (fun w => b (hd.flip w)) = fun w => -b w := by
    funext w; dsimp only [b]
    rw [shell_n, hd.coe, hi, ← h, shell_n]; ring
  have t := integral_map (μ := area2) hd.mp.measurable.aemeasurable cb.aestronglyMeasurable
  rw [hd.mp.map_eq, eq, integral_neg] at t
  linarith

end Good

variable [game : Problem] {i : Fin 3} {h : MF} {H : V 4 → Mat 4 4}

structure Law (H : V 4 → Mat 4 4) (i : Fin 3) (d : V 4) : Prop where
  good : Good d
  flip : d i.succ = -1
  action : ∀ x ∈ dom game, Rank.m.pull (Matrix.diagonal d)
    (H (Matrix.diagonal d *ᵥ x)) = H x

lemma Law.diagonal (L : Law H i d) (hh : RepM h H) {s : VF}
    {e : ℝ} (he : e^2 = 1)
    (hs : ∀ r (hr : r ∈ ray game) w j, shell hr (L.good.flip w) (s j) =
      e * d j * shell hr w (s j)) :
    pick (n i) (bil h s s) = 0 := by
  apply Good.odd (hd := L.good) L.flip
  intro r hr w
  simp only [bil, dotProduct, Matrix.mulVec, Finset.mul_sum, map_sum, map_mul]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [hs, hs r hr w l]
  have eq : shell hr w (h j l) =
      d j * shell hr (L.good.flip w) (h j l) * d l := by
    rw [shell, shell, (hh ..).eval, (hh ..).eval, L.good.point_flip]
    conv_lhs => rw [← L.action _ (point_mem hr w)]
    change ((Matrix.diagonal d)ᵀ * H _ * Matrix.diagonal d) j l = _
    rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [eq]
  linear_combination
    -d j * d l * shell hr w (s j) * shell hr (L.good.flip w) (h j l) *
      shell hr w (s l) * he

lemma parity (hh : RepM h H) (law : ∀ i, ∃ d, Law H i d) : Even h := by
  have hp (i) : pick (n i) (p h) = 0 := by
    obtain ⟨d,L⟩ := law i
    rw [p, map_neg, L.diagonal hh (L.good 0), neg_zero]
    intro r hr w j
    cases j using Fin.cases
    · rw [T0, shell_rad, shell_rad, ← sq, L.good, one_mul]
    · simp [Ts]
  have hq (i) : pick (n i) (q h) = 0 := by
    obtain ⟨d,L⟩ := law i
    apply L.diagonal hh (one_pow _)
    intro r hr w j
    cases j using Fin.cases
    · simp [R0]
    · simp only [Rs, map_mul, shell_rad, shell_n, L.good.coe]; ring
  refine ⟨hp,hq,fun i => ?_⟩
  rw [tr_eq, map_add, map_add, hp, hq, zero_add, zero_add, sphereTr, map_sum]
  apply Finset.sum_eq_zero
  intro j _
  obtain ⟨d,L⟩ := law i
  apply L.diagonal hh (L.good j.succ)
  intro r hr w a
  cases a using Fin.cases with
  | zero => simp [E0]
  | succ l =>
    simp only [Es, P, map_sub, map_mul, shell_n, L.good.coe]
    split
    · subst l; rw [map_one, map_one]; linear_combination -L.good j.succ
    · rw [map_zero, map_zero]; ring

lemma inversion_parity (hh : RepM h H)
    (law : ∀ x ∈ dom game, Rank.m.pull inversion (H (inversion *ᵥ x)) = H x) :
    Even h := by
  refine parity hh fun i => ⟨vec4 1 (-1) (-1) (-1), ?_, ?_, law⟩
  · intro a; fin_cases a <;> first | exact one_pow _ | exact neg_one_sq
  · fin_cases i <;> rfl

lemma axial_parity (hh : RepM h H) (law : ∀ x ∈ dom game, Rank.m.Both H x) : Even h := by
  apply parity hh
  intro i
  by_cases h0 : i = 0
  · subst i
    have e : Matrix.diagonal (vec4 1 (-1) (-1) 1) = rotM Real.pi := by
      apply Matrix.ext_of_mulVec_single; intro i; rw [rotM_mulVec]
      apply ext4 <;> simp [Matrix.mulVec_diagonal, Ax.rot]
    refine ⟨vec4 1 (-1) (-1) 1, ?_, ?_, fun x hx => ?_⟩
    · intro a; fin_cases a <;> first | exact one_pow _ | exact neg_one_sq
    · rfl
    · rw [e, rotM_mulVec]; exact (law x hx).axial _
  refine ⟨vec4 (-1) 1 (-1) (-1), ?_, ?_, fun x hx => ?_⟩
  · intro a; fin_cases a <;> first | exact one_pow _ | exact neg_one_sq
  · fin_cases i
    · exact absurd rfl h0
    all_goals rfl
  · rw [← revM, revM_mulVec]
    exact (law x hx).reverse

end Signs

/-! ## Regular bolt

Push the frame through the imaginary-time polar change. We retain the
free normal-plane angle `θ`. Frame components admit continuous extensions
with known values at the bolt. In particular we can compare angles to
find the constraints there.
-/

namespace Normal
open SmoothBranching.Extensions
local instance game : Problem := .bolt

open Chart
open scoped Real

structure Extension (a : F) (c : ℝ × S2 → ℂ) : Prop where
  cont (o : S2) : ContinuousAt c (2, o)
  eq {s : ℝ} (hs : s ∈ ray game) (ht : s < 2.2) (o : S2) : c (s, o) = shell hs o a

namespace Extension

variable {a b : F} {f g : ℝ × S2 → ℂ}

lemma unique (hf : Extension a f) (hg : Extension a g) (o : S2) :
    f (2, o) = g (2, o) := by
  have t : Tendsto (fun s => (s, o)) (𝓝[>] (2:ℝ)) (𝓝 (2,o)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
  refine tendsto_nhds_unique_of_eventuallyEq ((hf.cont o).tendsto.comp t)
    ((hg.cont o).tendsto.comp t) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (2:ℝ) < 2.2 by norm_num)] with s hs
  exact (hf.eq hs.1 hs.2 o).trans (hg.eq hs.1 hs.2 o).symm

lemma neg (hf : Extension a f) : Extension (-a) (fun x => -f x) :=
  ⟨fun o => (hf.cont o).neg, fun hs ht o => by rw [hf.eq hs ht, map_neg, Complex.ofReal_neg]⟩

lemma sub (hf : Extension a f) (hg : Extension b g) :
    Extension (a-b) (fun x => f x - g x) :=
  ⟨fun o => (hf.cont o).sub (hg.cont o), fun hs ht o => by
    rw [hf.eq hs ht, hg.eq hs ht, map_sub, Complex.ofReal_sub]⟩

lemma bound (hf : Extension a f) {c : ℝ} (h : ∀ o, ‖f (2,o)‖ < c) :
    ∀ᶠ x in neck, ∀ hx : x ∈ dom game, |ev hx a| ≤ c := by
  have sub : ({2} : Set ℝ) ×ˢ Set.univ ⊆ interior {y | ‖f y‖ < c} := by
    rintro ⟨s,o⟩ ⟨(rfl : s = 2),-⟩
    exact mem_interior_iff_mem_nhds.mpr ((hf.cont o).norm.eventually (gt_mem_nhds (h o)))
  obtain ⟨u,v,hu,-,tu,tv,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    isOpen_interior sub
  apply eventually_comap.mpr
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hu.mem_nhds (tu rfl)),
    Ioo_mem_nhdsGT (show (2:ℝ) < 2.2 by norm_num)] with s us hs x rfl hx
  rw [on_ray hx, ← Real.norm_eq_abs, ← Complex.norm_real, ← hf.eq _ hs.2]
  apply le_of_lt
  exact (interior_subset (h (a := (srad x, sph.toSph (sp x))) ⟨us,tv trivial⟩) :
    _ ∈ {y | ‖f y‖ < c})

lemma faint (hf : Extension a f) (h : ∀ o, f (2,o) = 0) : Faint neck a :=
  fun ε hε => hf.bound fun o => by simpa [h]

lemma kept (hf : Extension a f) : Kept neck a := by
  obtain ⟨c,h⟩ := (isCompact_singleton (x := 2) |>.prod isCompact_univ)
    |>.exists_bound_of_continuousOn (f := f) (by
      rintro ⟨s,o⟩ ⟨(rfl : s = 2),-⟩
      exact (hf.cont o).continuousWithinAt)
  exact ⟨c+1, hf.bound fun o => (h (2,o) ⟨rfl,trivial⟩).trans_lt (lt_add_one _)⟩

end Extension

/-! ### Unwrapping -/

lemma jac {x : V 4} (hx : x ∈ extDom) (v : V 4) :
    let r := √(srad x - 2)
    let a := (dr x ⬝ᵥ v) / (2*r)
    let c := Real.cos (x 0 / 4)
    let s := Real.sin (x 0 / 4)
    jacmat whirl x *ᵥ v =
      tx (a*s + r * (c * (v 0 / 4)))
        ((1+r*c) • dn x v + (a*c + r * (-s * (v 0 / 4))) • unitDir x) := by
  let p (z : ℝ) := x + z • v
  have h : p 0 = x := by simp [p]
  have h0 : p 0 ∈ extDom := h.symm ▸ hx
  have dp : HasDerivAt p v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have r := ((curve_srad dp (Chart.srad_pos h0)).sub_const 2).sqrt (sub_pos.mpr h0).ne'
  have t := (hasDerivAt_pi.mp dp 0).div_const 4
  rw [← h, jacmat_mulVec]
  refine (((cd_whirl h0).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ dp).unique ?_
  exact (r.mul t.sin).tx (((r.mul t.cos).const_add 1).smul (curve_dn dp (Chart.srad_pos h0)))

variable (θ : ℝ) {s : ℝ} (hs : s ∈ ray game) (o : S2)

def atAngle (θ s : ℝ) (o : S2) : V 4 := tx (θ * 4) (s • o.val)

include hs in
lemma radX : srad (atAngle θ s o) = s := Kernel.radius (ray_pos hs) o

lemma angle : atAngle θ s o 0 / 4 = θ := by rw [atAngle, tx_zero]; ring

include hs

lemma in_dom : atAngle θ s o ∈ dom game := by
  change 2 < srad _
  rwa [radX θ hs]

lemma in_patch (ht : s < 2.2) : atAngle θ s o ∈ overlap :=
  ⟨in_dom θ hs o, by rwa [radX θ hs]⟩

lemma angle_eval (a : F) :
    ev (in_dom θ hs o) a = shell hs o a := by
  rw [shell, a.rep.eval, a.rep.eval]
  convert a.rep.shift (point_mem hs o) (θ*4) using 2
  change _ = Kernel.point _ _ + _ • Pi.single 0 1
  rw [slide, shiftT, Kernel.point, tx_zero, zero_add, sp_tx]; rfl

lemma angle_dir : unitDir (atAngle θ s o) = o.val := by
  rw [unitDir, atAngle, sp_tx, dir_smul (ray_pos hs), dir_eq (rad_eq_one.mpr o.property)]

lemma angle_dr : dr (atAngle θ s o) = tx 0 o.val := by
  rw [dr, radX θ hs, atAngle, sp_tx, inv_smul_smul₀ (ray_pos hs).ne']

lemma lapse : √(1-2/s) = √(s-2) / √s := by
  rw [← Real.sqrt_div (sub_pos.mpr (ray_high hs)).le, sub_div, div_self (ray_pos hs).ne']

lemma turn (b : ℝ) (v : V 3) :
    let c := Real.cos θ
    let d := Real.sin θ
    let k := √(s - 2)
    let a := (o.val ⬝ᵥ v) / (2*k)
    jacmat whirl (atAngle θ s o) *ᵥ tx b v =
      tx (a*d + k * (c * (b/4)))
        ((1+k*c) • s⁻¹ • (v - (o.val ⬝ᵥ v) • o.val) + (a*c + k * (-d * (b/4))) • o.val) := by
  have h : atAngle θ s o ∈ extDom := in_dom θ hs o
  have eq : tx 0 o.val ⬝ᵥ tx b v = o.val ⬝ᵥ v := by
    rw [dotProduct, Fin.sum_univ_succ]; simp [dotProduct]
  dsimp only
  rw [jac h, dn_eq (Chart.srad_pos h), angle_dir θ hs, angle_dr θ hs, eq, angle, radX θ hs,
    sp_tx, tx_zero]

omit hs

def land (θ : ℝ) (x : ℝ × S2) : V 4 :=
  tx (√(x.1-2) * Real.sin θ) ((1 + √(x.1-2) * Real.cos θ) • x.2.val)

def core (o : S2) : V 4 := tx 0 o.val

lemma land_core : land θ (2,o) = core o := by simp [land, core]

include hs in
lemma whirl_eq_land : whirl (atAngle θ s o) = land θ (s,o) := by
  rw [whirl_eq, angle_dir θ hs, angle, radX θ hs]
  rfl

lemma core_mem : core o ∈ wickDom := by
  change rho _ < _
  rw [rho, core, srad, sp_tx, rad_eq_one.mpr o.property, tx_zero]; norm_num

lemma lands {Z : Type*} [TopologicalSpace Z] {h : V 4 → Z} (c : ContinuousOn h wickDom) :
    ContinuousAt (fun x => h (land θ x)) (2,o) := by
  have m : land θ (2,o) ∈ wickDom := land_core θ o ▸ core_mem o
  refine (c.continuousAt (isOpen_wickDom.mem_nhds m)).comp ?_
  unfold land; apply ContinuousAt.tx <;> fun_prop

def τ (θ : ℝ) (x : ℝ × S2) : V 4 :=
  let k := √x.1 / 4
  tx (k * Real.cos θ) ((-k * Real.sin θ) • x.2.val)

def ν (θ : ℝ) (x : ℝ × S2) : V 4 :=
  let k := (2 * √x.1)⁻¹
  tx (k * Real.sin θ) ((k * Real.cos θ) • x.2.val)

def tangent (i : Fin 3) (o : S2) : V 3 := Pi.single i 1 - (o.val i) • o.val

def wing (i : Fin 3) (θ : ℝ) (x : ℝ × S2) : V 4 :=
  tx 0 ((1 + √(x.1-2) * Real.cos θ) • x.1⁻¹ • tangent i x.2)

def slot (hs : s ∈ ray game) (o : S2) (y : VF) : V 4 := fun i => shell hs o (y i)

include hs

lemma slot_T : slot hs o T = tx ((√(s-2) / √s)⁻¹) 0 := by
  funext i
  cases i using Fin.cases
  · rw [slot, T0, shell_rad, ev_M, lapse hs, tx_zero]
  · simp [slot, Ts]

lemma slot_R : slot hs o R = tx 0 ((√(s-2) / √s) • o.val) := by
  funext i
  cases i using Fin.cases
  · simp [slot, R0]
  · simp [slot, Rs, shell_n, shell_rad, ev_N, lapse hs]

lemma slot_E (i : Fin 3) : slot hs o (E i) = tx 0 (tangent i o) := by
  funext a
  cases a using Fin.cases with
  | zero => simp [slot, E0]
  | succ j => simp [slot, Es, P, shell_n, tangent, Pi.single_apply, apply_ite]

lemma turn_T : jacmat whirl (atAngle θ s o) *ᵥ slot hs o T = τ θ (s,o) := by
  have k := Real.sqrt_pos.mpr (sub_pos.mpr (ray_high hs))
  rw [slot_T, turn θ hs, dotProduct_zero, τ]
  simp only [zero_smul, sub_zero, smul_zero, zero_div, zero_mul, zero_add, inv_div]
  congr 1
  · field_simp
  · congr 1
    field_simp

lemma turn_R : jacmat whirl (atAngle θ s o) *ᵥ slot hs o R = ν θ (s,o) := by
  have k := Real.sqrt_pos.mpr (sub_pos.mpr (ray_high hs))
  have r := Real.sqrt_pos.mpr (ray_pos hs)
  rw [slot_R, turn θ hs, dotProduct_smul, o.property, smul_eq_mul, mul_one,
    show (√(s-2) / √s) / (2 * √(s-2)) = (2 * √s)⁻¹ by field_simp]
  simp [ν]

lemma turn_E (i : Fin 3) :
    jacmat whirl (atAngle θ s o) *ᵥ slot hs o (E i) = wing i θ (s,o) := by
  have t : o.val ⬝ᵥ tangent i o = 0 := by simp [tangent, dotProduct_sub, o.property]
  rw [slot_E, turn θ hs, t]; simp [wing]

omit hs

abbrev CV := Fin 4 → ℂ
abbrev cast : V 4 →L[ℝ] CV := Rank.v.cast
abbrev J (x : V 4) := (jacmat whirl x).map Complex.ofReal

structure Through (y : VF) (θ : ℝ) (l : ℝ × S2 → CV) : Prop where
  cont (o : S2) : ContinuousAt l (2,o)
  eq {s : ℝ} (hs : s ∈ ray game) (o : S2) :
    ∃ v, imag *ᵥ v = cast (slot hs o y) ∧ J (atAngle θ s o) *ᵥ v = l (s,o)

lemma cast_mv (x v : V 4) :
    J x *ᵥ cast v = cast (jacmat whirl x *ᵥ v) := by
  funext i
  change ∑ j, (jacmat whirl x i j : ℂ) * (v j : ℂ) =
    ((∑ j, jacmat whirl x i j * v j : ℝ) : ℂ)
  simp

lemma cast_apply (v : V 4) (i) : cast v i = v i := rfl

lemma through_T : Through T θ (fun x => -Complex.I • cast (τ θ x)) where
  cont o := by
    suffices t : ContinuousAt (τ θ) (2,o) from
      (continuousAt_const (y := -Complex.I)).smul (cast.continuous.continuousAt.comp t)
    unfold τ; apply ContinuousAt.tx <;> fun_prop
  eq hs o := by
    refine ⟨-Complex.I • cast (slot hs o T), ?_, by rw [Matrix.mulVec_smul, cast_mv, turn_T]⟩
    funext i
    rw [imag, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, slot_T, cast_apply]
    cases i using Fin.cases
    · simp [← mul_assoc]
    · simp

lemma imag_fixed {v : V 4} (h : v 0 = 0) : imag *ᵥ cast v = cast v := by
  apply ext4 <;> simp [imag, Matrix.mulVec_diagonal, cast_apply, h]

lemma through_R : Through R θ (fun x => cast (ν θ x)) where
  cont o := by
    have : ContinuousAt (fun x : ℝ × S2 => (2 * √x.1)⁻¹) (2,o) :=
      (continuousAt_const.mul continuousAt_fst.sqrt).inv₀ (by dsimp; positivity)
    refine cast.continuous.continuousAt.comp ?_
    unfold ν; apply ContinuousAt.tx <;> fun_prop
  eq hs o := ⟨_, imag_fixed (by rw [slot_R, tx_zero]), by rw [cast_mv, turn_R]⟩

lemma through_E (i : Fin 3) : Through (E i) θ (fun x => cast (wing i θ x)) where
  cont o := by
    refine cast.continuous.continuousAt.comp ?_
    have v : ContinuousAt (fun x : ℝ × S2 => x.2.val i) (2,o) :=
      (continuous_apply i |>.comp (continuous_subtype_val.comp continuous_snd)).continuousAt
    unfold wing tangent; apply ContinuousAt.tx <;> fun_prop (disch := norm_num)
  eq hs o := ⟨_, imag_fixed (by rw [slot_E, tx_zero]), by rw [cast_mv, turn_E]⟩

lemma pull_dot (A : Matrix (Fin 4) (Fin 4) ℂ) (v w : CV) :
    v ⬝ᵥ (A *ᵥ w) = Rank.v.pull A v ⬝ᵥ w := by
  rw [Rank.pull_v, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

lemma pull_bil (A h : Matrix (Fin 4) (Fin 4) ℂ) (v w : CV) :
    bil h (A *ᵥ v) (A *ᵥ w) = bil (Rank.m.pull A h) v w := by
  symm
  rw [bil, Rank.pull_m, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, bil]

lemma cont_dot : Continuous (fun x : CV × CV => x.1 ⬝ᵥ x.2) := by
  unfold dotProduct; fun_prop

lemma cont_bil : Continuous (fun x : Rank.m.C × CV × CV => bil x.1 x.2.1 x.2.2) := by
  unfold bil Matrix.mulVec dotProduct; fun_prop

variable {θ}

/-- The constraint needed for extensions. This includes the case of the
gauge: it is enough that there is some Wick partner. -/
structure PartnerV (f : VF) (h : Pair .v) : Prop where
  eval : ∀ x (hx : x ∈ dom game), evV hx f = h.1 x
  link : Linked h
  cont : ContinuousOn h.2 wickDom

variable {y z' : VF} {l m : ℝ × S2 → CV}

lemma PartnerV.extend {f : VF} {h} (p : PartnerV f h) (t : Through y θ l) :
    Extension (f ⬝ᵥ y) (fun x => h.2 (land θ x) ⬝ᵥ l x) where
  cont o := cont_dot.continuousAt.comp ((lands θ o p.cont).prodMk_nhds (t.cont o))
  eq hs ht o := by
    obtain ⟨v,hv,r⟩ := t.eq hs o
    rw [← whirl_eq_land θ hs, ← r, pull_dot, p.link _ (in_patch θ hs o ht),
      ← pull_dot, hv, ← p.eval _ (in_dom θ hs o)]
    change cast _ ⬝ᵥ _ = _
    simp [dotProduct, cast_apply, slot, evV, angle_eval θ hs o]

lemma PartnerV.end_low {f : VF} {h} (p : PartnerV f h) :
    OneEnd (Kept neck) f :=
  ⟨(p.extend (through_T 0)).kept, (p.extend (through_R 0)).kept,
    fun i => (p.extend (through_E 0 i)).kept⟩

structure Partner (h : MF) (H : Pair .m) : Prop where
  rep : RepM h H.1
  ok : BOK .m 0 H

variable {h : MF} {H : Pair .m}

namespace Partner

variable (ph : Partner h H)
include ph

lemma extend (t : Through y θ l) (t' : Through z' θ m) :
    Extension (bil h y z') (fun x => bil (H.2 (land θ x)) (l x) (m x)) where
  cont o := by
    have c : ContinuousOn H.2 wickDom :=
      fun _ hy => (ph.ok.wick_cd _ hy).continuousAt.continuousWithinAt
    exact cont_bil.continuousAt.comp ((lands θ o c).prodMk ((t.cont o).prodMk (t'.cont o)))
  eq hs ht o := by
    obtain ⟨v,hv,r⟩ := t.eq hs o
    obtain ⟨w,hw,r'⟩ := t'.eq hs o
    rw [← whirl_eq_land θ hs, ← r, ← r', pull_bil, ph.ok.linked _ (in_patch θ hs o ht),
      ← pull_bil, hv, hw, ← ph.rep.eval (in_dom θ hs o)]
    change bil ((evM _ h).map Complex.ofReal) _ _ = _
    simp [bil, Matrix.mulVec, dotProduct, cast_apply, slot, evM, angle_eval θ hs o]

omit ph in
lemma ν_quarter : ν (π/2) (2,o) = τ 0 (2,o) := by
  simp [τ, ν]
  congr 1
  field_simp
  norm_num

omit ph in
lemma τ_quarter : τ (π/2) (2,o) = -ν 0 (2,o) := by
  have e : (2 * √2)⁻¹ = √2/4 := by field_simp; norm_num
  simp [τ, ν, ← tx_neg, e]

lemma shear : Faint neck (q h - p h) := by
  apply ((ph.extend (through_R (π/2)) (through_R _)).sub
    (ph.extend (through_T 0) (through_T _)).neg).faint
  intro o
  rw [ν_quarter, land_core, land_core, bil_smul_left, bil_smul_right,
    ← mul_assoc, neg_mul_neg, Complex.I_mul_I, neg_one_mul, neg_neg, sub_self]

lemma off : Faint neck (z h) := by
  have e (t) := ph.extend (through_T t) (through_R t)
  apply (e 0).faint
  intro o
  have m := (e 0).unique (e (π/2)) o
  rw [τ_quarter, ν_quarter, map_neg, land_core, land_core, bil_smul_left, bil_smul_left,
    bil_neg_left, bil_symm (ph.ok.wick_symm _ (core_mem o))] at m
  rw [land_core, bil_smul_left, bil_symm (ph.ok.wick_symm _ (core_mem o))]
  linear_combination m/2

lemma right (i : Fin 3) : Faint neck (w h i) := by
  have e (t) := ph.extend (through_R t) (through_E t i)
  apply (e 0).faint
  intro o
  have v : ν π (2,o) = -ν 0 (2,o) := by simp [ν, ← tx_neg]
  have g : wing i π (2,o) = wing i 0 (2,o) := by simp [wing]
  have m := (e 0).unique (e π) o
  rw [v, g, map_neg, land_core, land_core, bil_neg_left] at m
  rw [land_core]
  linear_combination m/2

end Partner

lemma to_bolt {x : V 4} (hx : x ∈ dom game) : x ∈ boltDom 0 := ⟨hx, .inl rfl⟩

variable [GaugeTheory] [Kerr.BLTheory] [ChartTheory] [EE.Theory]

lemma Partner.low_gauge (ph : Partner h H) : OneEnd (Kept neck) (B h) := by
  apply PartnerV.end_low (h :=
    (GaugeB (model 0).1 H.1, GaugeB (model 0).2 H.2))
  have m := model_input (show |(0:ℝ)| < 1 by norm_num)
  have w (y) (hy : y ∈ wickDom) : GoodTwo .m false H.2 y :=
    ⟨(ph.ok.wick_cd _ hy).of_le (by decide),
      (isOpen_wickDom.eventually_mem hy).mono ph.ok.wick_symm, trivial⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    dsimp only
    rw [model_fst_zero, gaugeB_eq (schw_spot hx), ph.rep.gauge.eval]
    exact ⟨ph.rep.nice hx, ph.ok.symm _ (to_bolt hx)⟩
  · intro x hx
    have hx' := to_bolt hx.1
    exact Proof.natural_b.link_normalized hx m.linked ph.ok.linked
      (m.real _ hx.1) ⟨(ph.ok.near_cd _ hx').self_of_nhds.of_le (by decide),
        ph.ok.symm _ hx', trivial⟩
      (m.complex _ (whirl_mem hx)) (w _ (whirl_mem hx))
      ((isOpen_extDom.eventually_mem hx.1).mono fun _ hy => (m.both _ hy).time)
      ((isOpen_extDom.eventually_mem hx.1).mono fun _ hy => (ph.ok.both _ (to_bolt hy)).time)
  · intro y hy
    have g := m.complex _ hy
    have u := w y hy
    have c := (cd_jetTwo (m := 0) g.cd le_rfl).prodMk (cd_jetTwo u.cd le_rfl)
    have a := Proof.natural_b.analytic (jetTwo (model 0).2 y, jetTwo H.2 y) g.usable u.usable
    exact (a.continuousAt.comp (f := fun z => (jetTwo (model 0).2 z, jetTwo H.2 z))
      c.continuousAt).continuousWithinAt

lemma Partner.bolt (ph : Partner h H) : Bolt h where
  bounds := {
    tt := (ph.extend (through_T 0) (through_T 0)).neg.kept
    rr := (ph.extend (through_R 0) (through_R 0)).kept
    tr := ph.off.kept
    te i := (ph.extend (through_T 0) (through_E 0 i)).kept
    re i := (ph.right i).kept
    ang i j := (ph.extend (through_E 0 i) (through_E 0 j)).kept
    gauge := ph.low_gauge }
  shear := ph.shear
  off := ph.off
  right := ph.right

end Normal

/-! ## Assembly -/

section
variable [g₀ : Problem]

lemma RepV.zero {f : VF} {J} (hf : RepV f J) (z : f = 0) :
    Set.EqOn J 0 (dom g₀) := by
  intro x hx
  rw [← hf.eval hx, z]
  funext i
  exact map_zero (ev (p := exterior g₀) hx)

lemma RepM.zero {h : MF} {H} (hh : RepM h H) (z : h = 0) :
    Set.EqOn H 0 (dom g₀) := by
  intro x hx
  rw [← hh.eval hx, z]
  ext i j
  exact map_zero (ev (p := exterior g₀) hx)

end

namespace PhotonSphere

attribute [local instance] game

lemma to_screen {x} (hx : x ∈ dom game) : x ∈ screenDom 0 := ⟨hx, .inl rfl⟩

variable [Kerr.BLTheory] [GaugeTheory] {p : ℝ}

lemma repre {u} (hp : 0 < p) (ok : SOK .v 0 u) (eq : SEq .v 0 u 0) (far' : Faded p u) :
    ∃ f, RepV f u ∧ Harm f ∧ OneEnd (Faint far) f := by
  obtain ⟨f,hf⟩ := lift_v (J := u)
    (fun _ hx => ok.near_cd _ (to_screen hx))
    (fun _ hx => ok.time _ (to_screen hx))
  exact ⟨f,hf,hf.harm (fun _ hx => eq (to_screen hx)), hf.end_far hp far'⟩

lemma screen [EE.Theory] [S2.Peter] {k : Rank} {u} {aux}
    (hp : 0 < p) (ok : SOK k 0 u) (eq : SEq k 0 u 0) (hi : Faded p u)
    (bc : Face.bc k u aux = 0) :
    Set.EqOn u 0 (screenDom 0) ∧ aux = 0 := by
  cases k with
  | v =>
    obtain ⟨f,hf,harm,high⟩ := repre hp ok eq hi
    obtain ⟨d,a⟩ := dir_transfer hf bc
    have z := harm.zero high (by intro h; cases h) (fun _ => d)
    exact ⟨fun _ hx => hf.zero z hx.1, a⟩
  | m =>
    obtain ⟨h,hh⟩ := lift_m (H := u)
      (fun _ hx => ok.near_cd _ (to_screen hx))
      (fun _ hx => ok.time _ (to_screen hx))
    have s := fun x hx => ok.symm x (to_screen hx)
    have pde := hh.pde s fun _ hx => eq (to_screen hx)
    have t : Trace h u :=
      ⟨hh,pde.symm,fun o => ⟨hh.nice (in_dom o), s _ (in_dom o)⟩⟩
    obtain ⟨pho,a⟩ := t.transfer bc
    have sol : Solution h :=
      ⟨pde, hh.end_far hp hi, fun _ => pho, (by intro e; cases e),
        Signs.inversion_parity hh fun _ hx => ok.parity _ (to_screen hx)⟩
    have z := sol.zero
    exact ⟨fun _ hx => hh.zero z hx.1, a z⟩

end PhotonSphere

variable [Kerr.BLTheory] [GaugeTheory] [ChartTheory] [EE.Theory] [S2.Peter]

namespace Normal
open Chart
attribute [local instance] game

lemma bolt {k : Rank} {u} {p : ℝ}
    (hp : 0 < p) (ok : BOK k 0 u) (eq : BEq k 0 u 0) (hi : Faded p u.1) :
    Set.EqOn u.1 0 (boltDom 0) ∧ Set.EqOn u.2 0 wickDom := by
  have cont : ContinuousOn u.2 wickDom :=
    fun _ hy => (ok.wick_cd _ hy).continuousAt.continuousWithinAt
  suffices z : Set.EqOn u.1 0 (dom game) from
    ⟨fun _ hx => z hx.1, ok.linked.eq_on Linked.zero cont continuousOn_const
      (fun _ hx => z hx.1)⟩
  have sm := fun x hx => ok.near_cd x (to_bolt hx)
  have bm := fun x hx => ok.both x (to_bolt hx)
  have tm := fun x hx => (bm x hx).time
  have e := fun x hx => eq.1 (to_bolt (x := x) hx)
  cases k with
  | v =>
    obtain ⟨f,hf⟩ := lift_v sm tm
    have part : PartnerV f u := ⟨fun _ => hf.eval, ok.linked, cont⟩
    exact hf.zero ((hf.harm e).zero (hf.end_far hp hi)
      (fun _ => part.end_low) (by intro a; cases a))
  | m =>
    obtain ⟨h,hh⟩ := lift_m sm tm
    have sol : Solution h :=
      ⟨hh.pde (fun _ hx => ok.symm _ (to_bolt hx)) e,
        hh.end_far hp hi,
        (by intro a; cases a),
        fun _ => Partner.bolt (H := u) ⟨hh,ok⟩,
        Signs.axial_parity hh bm⟩
    exact hh.zero sol.zero

end Normal

public theorem theory : KernelTheory where
  screen := PhotonSphere.screen
  bolt := Normal.bolt
  flux hp ok eq hi post dial := by
    obtain ⟨_,hf,harm,high⟩ := PhotonSphere.repre hp ok eq hi
    exact PhotonSphere.flux_transfer hf harm high post dial

end ADS.Ext.Ell.Kernel
end

namespace Assembly.Main
attribute [scoped instance] SmoothBranching.ADS.Ext.Ell.Kernel.theory
end Assembly.Main

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
