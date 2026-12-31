module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Band.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Recur.Core
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
-- only for the scalar Taylor mean value formula
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Strong.Loop.Barrier

/-!
# Setting up the weak hinge recurrence

Coercivity and positivity give transverse weighted stability.
We prove it by a flux argument on differences of two arrays
(using the local two-end Hessian inequality with error that telescopes).
For unrestricted existence in the recurrence we use a nonexpanding
clipping, which also agrees with this coercivity argument.

We also show that the center dynamics has a definite negative drift
quadratic in the longitudinal offset, by comparing a repeated-position
loop and using convexity. This does not use uniform smoothness of
the center manifold.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Band

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped RealArith Ultra.Grow
open Hb Filter Set Ultra Recur
open scoped Topology ContDiff FastInstances FastInstances.Normed

/-- Parameters fixed across the construction (roll itself may vary). -/
structure Board where
  K : ℝ
  δ : ℝ
  ρ : ℝ
  γ : ℝ
  c : VSeam
  S : Scale
  one : 1 < K
  pos : 0 < ρ
  le : ρ ≤ δ
  good : c.Good
  small : γ ≤ S.δ
  enough : 100*K*δ ≤ γ
  tiny : 1000*K^2*S.C^3 * γ ≤ 1

namespace Board
variable (p : Board)

structure On (r : Roll) : Prop extends OK p.K p.δ p.ρ p.c r

theorem K0 : 0 < p.K := one_pos.trans p.one
theorem δ0 : 0 < p.δ := p.pos.trans_le p.le

theorem δle : 100*p.δ ≤ p.γ := by rarith [p.enough,p.one*p.δ0]
theorem γ0 : 0 < p.γ := by rarith [p.δle,p.δ0]
theorem γ1 : p.γ ≤ 1 := p.small.trans p.S.δ1

theorem soft : 1000*p.S.C^3 * p.γ ≤ 1 := by
  rarith [p.tiny,(one_le_pow₀ (n := 2) p.one.le)* (pow_pos p.S.C0 3) * p.γ0]

theorem soft2 : 1000*p.S.C^2 * p.γ ≤ 1 := by
  rarith [p.soft,p.S.C1 * sq_nonneg p.S.C * p.γ0]

theorem soft1 : 1000*p.S.C * p.γ ≤ 1 := by
  rarith [p.soft2,p.S.C1 * p.S.C0 * p.γ0]

theorem soft0 : 1000*p.γ ≤ 1 := by rarith [p.soft1,p.S.C1 * p.γ0]

end Board

/-! ### Local estimates

All edges are in coordinates recentered at the bridge.
-/

namespace Roll
variable (r : Roll)

def atEdge (z : Edge) : Ends := r.center + z

-- Centered output longitude (not increment).

def u (z : Edge) := r.L (r.atEdge z) - r.z.1
def send (z : Edge) := (launch r.L (r.atEdge z)).2
def rcv (z : Edge) := (land r.L (r.atEdge z)).2
def m (z : Edge) := lu r.L (r.atEdge z)
def d (z : Edge) := fderiv ℝ r.L (r.atEdge z)

theorem box_atEdge {ρ z} (hz : ‖z‖ < ρ) : r.atEdge z ∈ r.box ρ := by
  rwa [box,Metric.mem_ball,dist_eq_norm,atEdge,add_sub_cancel_left]

end Roll

namespace Board
variable (p : Board) {r : Roll} {z z' : Edge}

/-- On the band. -/
def Local (z : Edge) : Prop := ‖z‖ < p.ρ

theorem local_zero : p.Local 0 := by simpa [Local] using p.pos

namespace On
variable {p} (h : p.On r)
include h

theorem expand (hz : p.Local z) (hz' : p.Local z') :
    ∃ b ∈ r.box p.ρ, r.u z - r.u z' - r.d z' (z-z') =
      fderiv ℝ (fderiv ℝ r.L) b (z-z') (z-z') / 2 := by
  have hb : Convex ℝ (r.box p.ρ) := convex_ball _ _
  obtain ⟨b,hb,he⟩ := Strong.Loop.loss_taylor hb (r.box_atEdge hz') (r.box_atEdge hz) h.cd
  refine ⟨b,hb,?_⟩
  rw [Strong.Loop.loss, show r.atEdge z - r.atEdge z' = z-z' from add_sub_add_left_eq_sub ..] at he
  unfold Roll.u Roll.d
  rarith [he]

theorem taylor (hz : p.Local z) (hz' : p.Local z') :
    |r.u z - r.u z' - r.d z' (z-z')| ≤ p.K * ‖z-z'‖^2 := by
  obtain ⟨b,hb,he⟩ := h.expand hz hz'
  rw [he]
  have hn := (fderiv ℝ (fderiv ℝ r.L) b).le_opNorm₂ (z-z') (z-z')
  rw [Real.norm_eq_abs] at hn
  rw [abs_div, abs_of_pos (show (0:ℝ)<2 by rarith)]
  rarith [hn, h.hess b hb * sq_nonneg ‖z-z'‖, p.K0 * sq_nonneg ‖z-z'‖]

theorem d_lip (hz : p.Local z) (hz' : p.Local z') :
    ‖r.d z - r.d z'‖ ≤ p.K * ‖z-z'‖ := by
  have hb : Convex ℝ (r.box p.ρ) := convex_ball _ _
  have ht := hb.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => ((h.cd x hx).fderiv_right (m := 1) (by decide)).differentiableAt (by decide))
    h.hess (r.box_atEdge hz') (r.box_atEdge hz)
  rwa [show r.atEdge z - r.atEdge z' = z-z' from add_sub_add_left_eq_sub ..] at ht

theorem d_apply (hz : p.Local z) (hz' : p.Local z') (v) :
    |r.d z v - r.d z' v| ≤ p.K * ‖z-z'‖ * ‖v‖ :=
  ((r.d z - r.d z').le_opNorm v).trans (mul_le_mul_of_nonneg_right (h.d_lip hz hz') (norm_nonneg v))

theorem m_lip (hz : p.Local z) (hz' : p.Local z') :
    |r.m z - r.m z'| ≤ p.K * ‖z-z'‖ := by
  have hv : ‖along‖ = 1 := by simp [along,Prod.norm_def]
  simpa only [hv,mul_one] using! h.d_apply hz hz' along

theorem send_zero : ‖r.send 0‖ ≤ p.δ := by
  simpa only [Roll.send,Roll.atEdge,add_zero] using h.angle

theorem rcv_zero : r.rcv 0 = r.send 0 := by
  rw [Roll.rcv,Roll.send,Roll.atEdge,add_zero,h.fixed]

theorem m_zero : r.m 0 = 1 := by
  rw [Roll.m,Roll.atEdge,add_zero,h.lu]

theorem u_zero : r.u 0 = 0 := by
  rw [Roll.u,Roll.atEdge,add_zero]
  exact sub_eq_zero.mpr (congrArg (·.1.1) h.fixed)

theorem m_near (hz : p.Local z) : |r.m z - 1| ≤ p.γ/100 := by
  have ht := h.m_lip hz p.local_zero
  rw [h.m_zero,sub_zero] at ht
  have hz₁ : ‖z‖ ≤ p.δ := (show ‖z‖ < _ from hz).le.trans p.le
  rarith [ht,p.K0*hz₁,p.enough]

theorem m_half (hz : p.Local z) : 1/2 ≤ r.m z := by
  rarith [(abs_le.mp (h.m_near hz)).1,p.γ1]

theorem m_two (hz : p.Local z) : r.m z ≤ 2 := by
  rarith [(abs_le.mp (h.m_near hz)).2,p.γ1]

theorem m_pos (hz : p.Local z) : 0 < r.m z := by rarith [h.m_half hz]

theorem formula (hz : p.Local z) (v : Edge) :
    r.d z v = r.m z * (v.1.1 - r.send z ⬝ᵥ v.1.2) + r.rcv z ⬝ᵥ v.2 :=
  sub_eq_iff_eq_add.mp (leg_formula (show lu _ _ ≠ _ from (h.m_pos hz).ne') _)

theorem rcv_lip (hz : p.Local z) (hz' : p.Local z') :
    ‖r.rcv z - r.rcv z'‖ ≤ p.K * ‖z-z'‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg p.K0.le (norm_nonneg _))).mpr
  intro i
  have hv : ‖((0, Pi.single i 1) : Edge)‖ = 1 := by simp [Prod.norm_def,Pi.norm_single]
  simpa only [hv,mul_one] using! h.d_apply hz hz' (0,Pi.single i 1)

private theorem send_lip_aux (hz : p.Local z) (hz' : p.Local z') (hs : ‖r.send z'‖ ≤ 1) :
    ‖r.send z - r.send z'‖ ≤ 4*p.K * ‖z-z'‖ := by
  have hk : 0 ≤ 4*p.K := by rarith [p.K0]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hk (norm_nonneg _))).mpr
  intro i
  let v : Edge := ((0,Pi.single i 1),0)
  have hv : ‖v‖ = 1 := by simp [v,Prod.norm_def,Pi.norm_single]
  have ht := h.d_apply hz hz' v
  rw [hv,h.formula hz,h.formula hz'] at ht
  simp only [v,dotProduct_zero,dotProduct_single_one] at ht
  have hi : |r.send z' i| ≤ 1 := (norm_le_pi_norm (r.send z') i).trans hs
  have he : |(r.m z-r.m z') * r.send z' i| ≤ p.K * ‖z-z'‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hi).trans (h.m_lip hz hz')
  have hj : |r.m z * (r.send z i - r.send z' i)| ≤ 2*p.K * ‖z-z'‖ := by
    apply abs_le.mpr
    constructor <;> rarith [abs_le.mp ht,abs_le.mp he]
  rw [abs_mul,abs_of_pos (h.m_pos hz)] at hj
  rw [Pi.sub_apply,Real.norm_eq_abs]
  rarith [hj,h.m_half hz * abs_nonneg (r.send z i - r.send z' i)]

theorem send_bd (hz : p.Local z) : ‖r.send z‖ ≤ p.γ := by
  have ht := h.send_lip_aux hz p.local_zero (by rarith [h.send_zero,p.δle,p.γ1])
  rw [sub_zero] at ht
  have hz₁ : ‖z‖ ≤ p.δ := (show ‖z‖ < _ from hz).le.trans p.le
  rarith [norm_sub_norm_le (r.send z) (r.send 0),h.send_zero,ht,p.K0*hz₁,p.enough,p.δle,p.γ0]

theorem send_lip (hz : p.Local z) (hz' : p.Local z') :
    ‖r.send z - r.send z'‖ ≤ 4*p.K * ‖z-z'‖ :=
  h.send_lip_aux hz hz' ((h.send_bd hz').trans p.γ1)

theorem rcv_bd (hz : p.Local z) : ‖r.rcv z‖ ≤ p.γ := by
  have ht := h.rcv_lip hz p.local_zero
  rw [sub_zero,h.rcv_zero] at ht
  have hz₁ : ‖z‖ ≤ p.δ := (show ‖z‖ < _ from hz).le.trans p.le
  rarith [norm_sub_norm_le (r.rcv z) (r.send 0),h.send_zero,ht,p.K0*hz₁,p.enough,p.δle,p.γ0]

end On
end Board

theorem dot_bd (x y : V 2) : |x ⬝ᵥ y| ≤ 2*‖x‖*‖y‖ := calc
  _ ≤ ∑ _i : Fin 2, ‖x‖*‖y‖ := (Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum fun i _ => by
      rw [abs_mul]
      exact mul_le_mul (norm_le_pi_norm x i) (norm_le_pi_norm y i) (abs_nonneg _) (norm_nonneg _))
  _ = _ := by simp [mul_assoc]

theorem dot_le {x y : V 2} {a b} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    |x ⬝ᵥ y| ≤ 2*a*b :=
  (dot_bd x y).trans (by rarith [hx*norm_nonneg y, ((norm_nonneg _).trans hx)*hy])

namespace Board
variable {p : Board} {r : Roll} {z z' : Edge}

theorem On.incr_lip (h : p.On r) (hz : p.Local z) (hz' : p.Local z') :
    |(r.u z - z.1.1) - (r.u z' - z'.1.1)| ≤ p.γ * ‖z-z'‖ := by
  let v := z-z'
  have hv := h.d_apply hz' p.local_zero v
  rw [sub_zero,h.formula p.local_zero,h.m_zero,h.rcv_zero] at hv
  have h₁ := dot_le h.send_zero (norm_snd_le v)
  have h₂ := dot_le h.send_zero ((norm_snd_le _).trans (norm_fst_le v))
  have ht : |r.u z - r.u z' - r.d z' v| ≤ p.K * ‖v‖^2 := h.taylor hz hz'
  have hu : p.K * ‖z'‖ + p.K * ‖v‖ + 4*p.δ ≤ p.γ := by
    have h₃ : ‖v‖ + ‖z'‖ ≤ 3*p.δ := by
      have h₄ : ‖v‖ ≤ ‖z‖ + ‖z'‖ := norm_sub_le ..
      unfold Local at hz hz'
      rarith [h₄,hz,hz',p.le]
    rarith [p.K0*h₃,p.enough,p.δle,p.γ0]
  apply abs_le.mpr
  constructor <;> rarith [abs_le.mp hv,abs_le.mp h₁,abs_le.mp h₂,abs_le.mp ht,
    hu * norm_nonneg v, show v.1.1 = z.1.1-z'.1.1 from rfl]

/-- The Taylor inequality consequence of transverse positivity. -/
structure Penalty (p : Board) (r : Roll) (s : V 2 → ℝ) : Prop where
  bd (x) : |s x| ≤ p.K * ‖x‖^2
  lower {z z' : Edge} (hz : p.Local z) (hz' : p.Local z') (h : z.1.1 = z'.1.1) :
    let v := z-z'
    p.K⁻¹ * (‖v.1.2‖^2 + ‖v.2‖^2) + s v.1.2 - s v.2 ≤
      2 * (r.u z - r.u z' - r.d z' v)
  mono {z z' : Edge} (hz : p.Local z) (hz' : p.Local z') (h : z.1.1 = z'.1.1) :
    let v := z-z'
    p.K⁻¹ * (‖v.1.2‖^2 + ‖v.2‖^2) + s v.1.2 - s v.2 ≤ r.d z v - r.d z' v

theorem On.penalty (h : p.On r) : ∃ s, Penalty p r s := by
  obtain ⟨s,hb,hs⟩ := h.positive
  have hp {b} (hb : b ∈ r.box p.ρ) {z z' : Edge} (he : z.1.1 = z'.1.1) :
      let v := z-z'
      p.K⁻¹ * (‖v.1.2‖^2 + ‖v.2‖^2) + s v.1.2 - s v.2 ≤
        fderiv ℝ (fderiv ℝ r.L) b v v := by
    intro v
    have he' : ((0,v.1.2),v.2) = v :=
      Prod.ext (Prod.ext (sub_eq_zero.mpr he).symm rfl) rfl
    simpa only [he'] using hs b hb v.1.2 v.2
  refine ⟨s,hb,?_,?_⟩
  · intro z z' hz hz' he
    dsimp only
    obtain ⟨b,hb,ht⟩ := h.expand hz hz'
    rarith [hp hb he,ht]
  · intro z z' hz hz' he
    dsimp only
    obtain ⟨a,ha,hu⟩ := h.expand hz hz'
    obtain ⟨b,hb,ht⟩ := h.expand hz' hz
    rw [← neg_sub z z'] at ht
    simp only [map_neg,neg_apply] at ht
    rarith [hp ha he,hp hb he,hu,ht]

/-! ### Setting up the recurrence -/

variable (p)

def clip (x : ℝ) := max (-(p.ρ/2)) (min x (p.ρ/2))
def clipX (x : V 2) : V 2 := fun i => p.clip (x i)
def clipE (z : Edge) : Edge := ((p.clip z.1.1,p.clipX z.1.2),p.clipX z.2)

def ops (r : Roll) : Ops where
  F _ z := r.u (p.clipE z) - (p.clipE z).1.1
  G _ z := p.clipX z.2.1.2 + (r.send (p.clipE z.2) - r.rcv (p.clipE (z.1,z.2.1.2)))

theorem half : 0 < p.ρ/2 := half_pos p.pos

theorem clip_lip (x y) : |p.clip x - p.clip y| ≤ |x-y| := by
  unfold clip
  rw [max_comm _ (min x _),max_comm _ (min y _)]
  apply (abs_max_sub_max_le_abs ..).trans
  simpa using abs_min_sub_min_le_max x (p.ρ/2) y (p.ρ/2)

theorem clip_bd (x) : |p.clip x| ≤ p.ρ/2 :=
  abs_le.mpr ⟨le_max_left .., max_le (by rarith [p.pos]) (min_le_right ..)⟩

theorem clip_eq {x} (hx : |x| ≤ p.ρ/2) : p.clip x = x := by
  rw [clip,min_eq_left (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]

theorem clip_pos (x y) :
    0 ≤ (x-y - (p.clip x-p.clip y)) * (p.clip x-p.clip y) := by
  have hm : Monotone p.clip := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)
  have hh := abs_le.mp (p.clip_lip x y)
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hh
    exact mul_nonneg (sub_nonneg.mpr hh.2) (sub_nonneg.mpr (hm h))
  · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_neg] at hh
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh.1) (sub_nonpos.mpr (hm h))

theorem clipX_lip (x y) : ‖p.clipX x - p.clipX y‖ ≤ ‖x-y‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (p.clip_lip (x i) (y i)).trans (norm_le_pi_norm (x-y) i)

theorem clipX_bd (x) : ‖p.clipX x‖ ≤ p.ρ/2 :=
  (pi_norm_le_iff_of_nonneg p.half.le).mpr fun _ => p.clip_bd _

theorem clipX_eq {x} (hx : ‖x‖ ≤ p.ρ/2) : p.clipX x = x :=
  funext fun i => p.clip_eq ((norm_le_pi_norm x i).trans hx)

theorem clipX_pos (x y) :
    0 ≤ (x-y - (p.clipX x-p.clipX y)) ⬝ᵥ (p.clipX x-p.clipX y) :=
  Finset.sum_nonneg fun i _ => p.clip_pos (x i) (y i)

theorem clipE_lip (z z') : ‖p.clipE z - p.clipE z'‖ ≤ ‖z-z'‖ :=
  max_le_max (max_le_max (p.clip_lip ..) (p.clipX_lip ..)) (p.clipX_lip ..)

theorem clipE_bd (z) : ‖p.clipE z‖ ≤ p.ρ/2 :=
  max_le (max_le (p.clip_bd _) (p.clipX_bd _)) (p.clipX_bd _)

theorem local_of_le (hz : ‖z‖ ≤ p.ρ/2) : p.Local z := hz.trans_lt (half_lt_self p.pos)

theorem clip_local (z) : p.Local (p.clipE z) := p.local_of_le (p.clipE_bd z)

theorem clipE_eq (hz : ‖z‖ ≤ p.ρ/2) : p.clipE z = z := by
  simp only [Prod.norm_def,max_le_iff] at hz
  rw [clipE,p.clip_eq hz.1.1,p.clipX_eq hz.1.2,p.clipX_eq hz.2]

namespace On
variable {p} (h : p.On r)
include h

theorem G_bd (i z) : ‖(p.ops r).G i z‖ ≤ 1 := by
  apply (norm_add_le _ _).trans
  apply (add_le_add (p.clipX_bd _) (norm_sub_le ..)).trans
  apply (add_le_add le_rfl (add_le_add (h.send_bd (p.clip_local _))
    (h.rcv_bd (p.clip_local _)))).trans
  rarith [p.soft0,p.le,p.δle]

theorem F_lip (i z z') :
    |(p.ops r).F i z - (p.ops r).F i z'| ≤ p.γ * ‖z-z'‖ :=
  (h.incr_lip (p.clip_local z) (p.clip_local z')).trans
    (mul_le_mul_of_nonneg_left (p.clipE_lip ..) p.γ0.le)

theorem G_lip (i z z') :
    ‖(p.ops r).G i z - (p.ops r).G i z'‖ ≤ (1+5*p.K) * ‖z-z'‖ := by
  have hp := norm_snd_le (z-z')
  have hq := (norm_snd_le _).trans ((norm_fst_le _).trans hp)
  simp only [ops]
  rw [add_sub_add_comm, sub_sub_sub_comm (r.send _)]
  apply (norm_add_le _ _).trans
  apply (add_le_add ((p.clipX_lip ..).trans hq) (norm_sub_le ..)).trans
  apply (add_le_add le_rfl (add_le_add
    (h.send_lip (p.clip_local _) (p.clip_local _))
    (h.rcv_lip (p.clip_local _) (p.clip_local _)))).trans
  have h₁ := (p.clipE_lip z.2 z'.2).trans hp
  have h₂ := (p.clipE_lip (z.1,z.2.1.2) (z'.1,z'.2.1.2)).trans
    (max_le (norm_fst_le (z-z')) hq)
  rarith [p.K0*h₁,p.K0*h₂]

theorem good_of_xStable (hx : (p.ops r).XStable p.S) :
    (p.ops r).Good 1 p.S p.γ where
  nonneg := p.γ0.le
  small := p.small
  F_bd i z := by
    have hh := h.incr_lip (p.clip_local z) p.local_zero
    simpa only [h.u_zero, Prod.fst_zero, sub_zero] using! hh.trans (by
      rw [sub_zero]
      exact (mul_le_of_le_one_left (norm_nonneg _) p.γ1).trans
        ((p.clipE_bd z).trans (by rarith [p.le,p.δle,p.γ1])))
  G_bd := h.G_bd
  F_lip i z z' := (h.F_lip ..).trans
    (le_add_of_nonneg_left (mul_nonneg p.S.δ0.le (abs_nonneg _)))
  F_cont i := LipschitzWith.continuous
    ((lipschitzWith_iff_norm_sub_le (C := ⟨_,p.γ0.le⟩)).mpr (h.F_lip i))
  G_cont i := LipschitzWith.continuous
    ((lipschitzWith_iff_norm_sub_le (C := ⟨1+5*p.K,by rarith [p.K0]⟩)).mpr (h.G_lip i))
  xStable := hx

theorem zero_sol (I) : (p.ops r).Sol I (fun _ => 0) where
  step {i} _ _ := by
    change 0 = 0 + (r.u (p.clipE 0) - (p.clipE 0).1.1)
    rw [p.clipE_eq (by rw [norm_zero]; exact p.half.le),h.u_zero]
    simp
  side {i} _ _ _ := by
    change 0 = p.clipX 0 + (r.send (p.clipE 0) - r.rcv (p.clipE 0))
    rw [p.clipE_eq (by rw [norm_zero]; exact p.half.le),h.rcv_zero]
    rw [p.clipX_eq (by rw [norm_zero]; exact p.half.le),sub_self,add_zero]

end On
end Board

/-! ### Flux on differences -/

/-- Counterexample to transverse stability. We keep all quantities
unscaled; `size` is the weighted least transverse majorant. -/
structure Test where
  p : Board
  r : Roll
  I : Set ℤ
  k : ℤ
  a : ℝ
  Z : ℝ
  size : ℝ
  l : Track
  t : Track
  s : V 2 → ℝ
  on : p.On r
  rate : a ∈ Icc p.S.η p.S.σ
  nonneg : 0 ≤ Z
  bad : p.S.L * Z < size
  fst (i) : i ∈ I → |(l i).1 - (t i).1| ≤ Z * w a k i
  dx (i) : i ∈ I → ‖(p.ops r).dx I l i - (p.ops r).dx I t i‖ ≤ Z * w a k i
  snd (i) : i ∈ I → ‖(l i).2 - (t i).2‖ ≤ size * w a k i
  large : ∃ i ∈ I, size * w a k i < 2 * ‖(l i).2 - (t i).2‖
  pen : p.Penalty r s

theorem Board.On.test {p : Board} {r} (h : p.On r) (hx : ¬ (p.ops r).XStable p.S) :
    ∃ d : Test, d.p = p := by
  unfold Ops.XStable at hx
  push Not at hx
  obtain ⟨I,k,_,_,a,ha,Z,hZ,l,t,hf,hd,i,hi,hb⟩ := hx
  obtain ⟨X,hX,hs,least⟩ := Ops.least_transverse h.G_bd (p.S.rate_pos ha).le hZ hd
  have hb' := lt_of_mul_lt_mul_right (hb.trans_le (hs i hi)) w_pos.le
  obtain ⟨s,hp⟩ := h.penalty
  refine ⟨⟨p,r,I,k,a,Z,X,l,t,s,h,ha,hZ,hb',hf,hd,hs,?_,hp⟩,rfl⟩
  by_contra! hn
  have hh := least (X/2) (by rarith [hX]) (fun j hj => by rarith [hn j hj])
  rarith [hh,p.S.L0*hZ,hb']

namespace Test
variable (d : Test) (i : ℤ)

def W := w d.a d.k i
def D := d.size * d.W i
def x := (d.l i).2 - (d.t i).2
def y := d.p.clipX (d.l i).2 - d.p.clipX (d.t i).2
def b := d.p.clipE (d.l i, (d.l (i+1)).2)
def c := d.p.clipE (d.t i, (d.t (i+1)).2)
def f := d.r.send (d.b i) - d.r.send (d.c i)
def g := d.r.rcv (d.b i) - d.r.rcv (d.c i)

open Classical in
/-- Incoming flux at a vertex; previous edge omitted at left endpoint. -/
def flux := (if i-1 ∈ d.I then d.g (i-1) ⬝ᵥ d.y i else 0) + d.s (d.y i)

theorem size0 : 0 < d.size := (mul_nonneg d.p.S.L0.le d.nonneg).trans_lt d.bad
theorem W1 : 1 ≤ d.W i := w_one (d.p.S.rate_pos d.rate).le
theorem D0 : 0 < d.D i := mul_pos d.size0 w_pos

theorem neighbor {i j} (h : steps i j = 1) : d.D j ≤ Real.exp d.p.S.σ * d.D i := by
  have hh : d.W j ≤ d.W i * Real.exp d.p.S.σ := by
    apply (w_triangle (d.p.S.rate_pos d.rate).le d.k i j).trans
    apply mul_le_mul_of_nonneg_left _ w_pos.le
    rw [w,h,mul_one]
    exact Real.exp_le_exp.mpr d.rate.2
  unfold D; rarith [d.size0*hh]

theorem y_bd : ‖d.y i‖ ≤ ‖d.x i‖ := d.p.clipX_lip ..

theorem b_loc : d.p.Local (d.b i) := d.p.clip_local _
theorem c_loc : d.p.Local (d.c i) := d.p.clip_local _

theorem bc_u (hi : i ∈ d.I) : |(d.b i).1.1 - (d.c i).1.1| ≤ d.Z * d.W i :=
  (d.p.clip_lip ..).trans (d.fst i hi)

theorem bc_bd (hi : i ∈ d.I) :
    ‖d.b i - d.c i‖ ≤ max (max (d.Z*d.W i) ‖d.y i‖) ‖d.y (i+1)‖ :=
  max_le_max (max_le_max (d.bc_u i hi) le_rfl) le_rfl

theorem f_bd : ‖d.f i‖ ≤ 4*d.p.K * ‖d.b i - d.c i‖ :=
  d.on.send_lip (d.b_loc i) (d.c_loc i)

theorem g_bd : ‖d.g i‖ ≤ d.p.K * ‖d.b i - d.c i‖ :=
  d.on.rcv_lip (d.b_loc i) (d.c_loc i)

theorem boundary (hi : i ∈ d.I) (hn : ¬Inner d.I i) : ‖d.x i‖ ≤ d.Z * d.W i := by
  have hh := d.dx i hi
  rwa [Ops.dx_of_not_inner _ _ hn, Ops.dx_of_not_inner _ _ hn] at hh

theorem residual (hi : i ∈ d.I) (hn : Inner d.I i) :
    ‖d.x i - d.y i - d.f i + d.g (i-1)‖ ≤ d.Z * d.W i := by
  have hh := d.dx i hi
  rw [Ops.dx,Ops.dx,ite_eq_left hn,ite_eq_left hn] at hh
  unfold W
  convert hh using 2
  simp only [x,y,f,g,b,c,sub_add_cancel,Board.ops]
  abel

theorem node (hi : i ∈ d.I) (hj : i+1 ∈ d.I) :
    -(d.f i ⬝ᵥ d.y i) ≤ d.s (d.y i) - d.flux i +
      2*d.Z*d.W i * (‖d.y i‖ + ‖d.f i‖) := by
  have hz : 0 ≤ d.Z*d.W i := mul_nonneg d.nonneg w_pos.le
  by_cases hn : i-1 ∈ d.I
  · have hp : 0 ≤ (d.x i - d.y i) ⬝ᵥ d.y i := d.p.clipX_pos ..
    have hq := (abs_le.mp (dot_le (d.residual i hi ⟨hn,hj⟩) (le_refl ‖d.y i‖))).2
    rw [add_dotProduct,sub_dotProduct] at hq
    rw [flux,ite_eq_left hn]
    rarith [hp,hq,hz*norm_nonneg (d.f i)]
  · have hy := (d.y_bd i).trans (d.boundary i hi (fun h => hn h.1))
    rw [flux,ite_eq_right hn]
    rarith [(abs_le.mp (dot_le (le_refl ‖d.f i‖) hy)).1,hz*norm_nonneg (d.y i)]

def v : Edge := ((0,d.y i),d.y (i+1))

theorem v_bd : ‖d.v i‖ ≤ ‖d.b i - d.c i‖ :=
  max_le_max (max_le_max (show ‖(0:ℝ)‖ ≤ _ from
    (norm_zero.trans_le (norm_nonneg _))) le_rfl) le_rfl

theorem edge (hi : i ∈ d.I) :
    d.p.K⁻¹ * (‖d.y i‖^2 + ‖d.y (i+1)‖^2) + d.s (d.y i) - d.s (d.y (i+1)) ≤
      d.r.d (d.b i) (d.v i) - d.r.d (d.c i) (d.v i) +
        d.p.K * (d.Z*d.W i) * ‖d.v i‖ := by
  let c' : Edge := (((d.b i).1.1, (d.c i).1.2), (d.c i).2)
  have hc' : d.p.Local c' := by
    have hb := d.b_loc i
    have hc := d.c_loc i
    simp only [Board.Local,c',Prod.norm_def,max_lt_iff] at hb hc ⊢
    exact ⟨⟨hb.1.1,hc.1.2⟩,hc.2⟩
  have hh := d.pen.mono (d.b_loc i) hc' rfl
  rw [show d.b i - c' = d.v i from Prod.ext (Prod.ext (sub_self _) rfl) rfl] at hh
  apply hh.trans
  have he : ‖c' - d.c i‖ ≤ d.Z * d.W i := by
    simpa [c',Prod.norm_def] using d.bc_u i hi
  rarith [(abs_le.mp (d.on.d_apply hc' (d.c_loc i) (d.v i))).1,
    d.p.K0 * he * norm_nonneg (d.v i)]

def err :=
  2*d.Z*d.W i * (‖d.y i‖ + ‖d.f i‖) +
  d.p.K * (d.Z*d.W i) * ‖d.v i‖ +
  (1 - d.r.m (d.b i)) * (d.f i ⬝ᵥ d.y i) -
  (d.r.m (d.b i) - d.r.m (d.c i)) * (d.r.send (d.c i) ⬝ᵥ d.y i)

theorem gain (hi : i ∈ d.I) (hj : i+1 ∈ d.I) :
    d.p.K⁻¹ * (‖d.y i‖^2 + ‖d.y (i+1)‖^2) ≤
      d.flux (i+1) - d.flux i + d.err i := by
  rw [flux,add_sub_cancel_right,ite_eq_left hi,g,sub_dotProduct,err]
  have hn := d.node i hi hj
  have he := d.edge i hi
  rw [d.on.formula (d.b_loc i), d.on.formula (d.c_loc i)] at he
  simp only [v,f,sub_dotProduct] at he hn ⊢
  rarith [hn,he]
theorem flux_bd {G} (hG : 0 ≤ G) (hg : i-1 ∈ d.I → ‖d.g (i-1)‖ ≤ G) :
    |d.flux i| ≤ 2*G*‖d.y i‖ + d.p.K*‖d.y i‖^2 := by
  unfold flux
  apply (abs_add_le ..).trans
  refine add_le_add ?_ (d.pen.bd _)
  split
  · exact dot_le (hg ‹_›) le_rfl
  · rw [abs_zero]
    positivity

/-- Normalized flux. -/
def n := d.flux i / (d.D i)^2

theorem flux_eq : d.flux i = d.n i * (d.D i)^2 :=
  (div_mul_cancel₀ _ (pow_ne_zero _ (d.D0 i).ne')).symm

end Test

/-- Test in the regime of bounded Hessians and tiny angle tolerance and
weight rate, but violating transverse stability by a large factor. -/
structure Extreme (d : Hy Test) : Prop where
  K : d.p.K ≲ 1
  slow : Real.exp d.p.S.σ - 1 ≺ 1
  large : 1 ≺ d.p.S.L

namespace Extreme
variable {d : Hy Test} {i j : Hy ℤ}

private theorem Dpos (d : Hy Test) (i : Hy ℤ) : Ev (0 < d.D i) :=
  .of_forall fun [_] => d.D0 i

variable (h : Extreme d)
include h

private theorem soft : d.p.γ ≺ 1 := by
  have hc : Ev (d.p.S.L ≤ d.p.S.C) := .of_forall fun [_] => by
    rarith [d.p.S.C_DL,d.p.S.D1*d.p.S.L0,d.p.S.L0]
  have hc' : 1 ≺ d.p.S.C := by
    ugrow [hc,h.large,(show Ev (0 < d.p.S.L) from .of_forall fun [_] => d.p.S.L0)]
  have hs : Ev (1000*d.p.S.C*d.p.γ ≤ 1 ∧ 0 < d.p.S.C ∧ 0 < d.p.γ) :=
    .of_forall fun [_] => ⟨d.p.soft1,d.p.S.C0,d.p.γ0⟩
  ugrow [hc',hs]

private theorem Zsmall (i : Hy ℤ) : d.Z * d.W i ≺ d.D i := by
  have hb : Ev (d.p.S.L*d.Z < d.size ∧ 0 ≤ d.Z ∧ 0 < d.p.S.L ∧ 0 < d.W i) :=
    .of_forall ⟨d.bad,d.nonneg,d.p.S.L0,w_pos⟩
  unfold Test.D
  ugrow [hb,h.large]

private theorem near (i : Hy ℤ) :
    d.D (i+1) ≐ d.D i ∧ d.D (i+1) - d.D i ≺ d.D i := by
  have ha : Ev (d.D (i+1) ≤ Real.exp d.p.S.σ * d.D i ∧
      d.D i ≤ Real.exp d.p.S.σ * d.D (i+1)) :=
    .of_forall ⟨d.neighbor (by simp [steps]), d.neighbor (by rw [steps_comm]; simp [steps])⟩
  have hb : d.D (i+1) ≐ d.D i := by
    ugrow [ha,h.slow,Dpos d i,Dpos d (i+1)]
  have hc : Ev (- ((Real.exp d.p.S.σ-1) * d.D (i+1)) ≤ d.D (i+1)-d.D i ∧
      d.D (i+1)-d.D i ≤ (Real.exp d.p.S.σ-1) * d.D i) :=
    ha.mono fun a => by constructor <;> rarith [a]
  exact ⟨hb,by ugrow [hc,h.slow,hb,Dpos d i]⟩
omit h in
private theorem ybd (hi : Ev (i ∈ d.I)) : ‖d.y i‖ ≲ d.D i :=
  Bound.of_le (.of_forall (norm_nonneg _)) (hi.mono fun a => (d.y_bd i).trans (d.snd i a))

omit h in
private theorem diff (hi : Ev (i ∈ d.I)) :
    ‖d.b i - d.c i‖ ≲ |d.Z*d.W i| + ‖d.y i‖ + ‖d.y (i+1)‖ :=
  Bound.of_le (.of_forall (norm_nonneg _)) (hi.mono fun a =>
    (d.bc_bd i a).trans (by
      refine max_le (max_le ?_ ?_) ?_ <;>
        rarith [abs_nonneg (d.Z*d.W i),le_abs_self (d.Z*d.W i),norm_nonneg (d.y i),
          norm_nonneg (d.y (i+1))]))

private theorem bc (hi : Ev (i ∈ d.I)) (hj : Ev (i+1 ∈ d.I)) :
    ‖d.b i - d.c i‖ ≲ d.D i := by
  ugrow [diff hi,ybd hi,ybd hj,h.Zsmall i,(h.near i).1]

private theorem fbd (i : Hy ℤ) : ‖d.f i‖ ≲ ‖d.b i - d.c i‖ := by
  ugrow [h.K,Ev.of_forall (d.f_bd i)]

private theorem gbd (i : Hy ℤ) : ‖d.g i‖ ≲ ‖d.b i - d.c i‖ := by
  ugrow [h.K,Ev.of_forall (d.g_bd i)]

omit h in
private theorem dot (x y : Hy (V 2)) : x ⬝ᵥ y ≲ ‖x‖ * ‖y‖ := by
  ugrow [Ev.of_forall (dot_bd x y)]

private theorem err (hi : Ev (i ∈ d.I)) (hj : Ev (i+1 ∈ d.I)) :
    d.err i ≺ (d.D i)^2 := by
  have hd := h.bc hi hj
  have hy := ybd hi
  have hv : ‖d.v i‖ ≲ d.D i := by ugrow [Ev.of_forall (d.v_bd i),hd]
  have hf := (h.fbd i).trans hd
  have ha : 1 - d.r.m (d.b i) ≺ 1 := by
    have he : Ev (|1 - d.r.m (d.b i)| ≤ d.p.γ/100) :=
      .of_forall (by intro; rw [abs_sub_comm]; exact d.on.m_near (d.b_loc i))
    ugrow [he,h.soft]
  have hb : d.r.m (d.b i) - d.r.m (d.c i) ≲ d.D i := by
    ugrow [Ev.of_forall (d.on.m_lip (d.b_loc i) (d.c_loc i)),hd,h.K]
  have hc : ‖d.r.send (d.c i)‖ ≺ 1 := by
    ugrow [Ev.of_forall (d.on.send_bd (d.c_loc i)),h.soft]
  unfold Test.err
  ugrow [Dpos d i,hy,hv,hf,ha,hb,hc,dot (d.f i) (d.y i),dot (d.r.send (d.c i)) (d.y i),
    h.K,h.Zsmall i]

private theorem flux (hi : Ev (i ∈ d.I)) : d.flux i ≲ d.D i * ‖d.y i‖ := by
  have hy := ybd hi
  by_cases hj : Ev (i-1 ∈ d.I)
  · have hg : ‖d.g (i-1)‖ ≲ d.D i := by
      simpa only [sub_add_cancel] using (h.gbd (i-1)).trans
        ((h.bc hj (by simpa only [sub_add_cancel])).trans (h.near (i-1)).1.2)
    ugrow [Ev.of_forall (d.flux_bd i (norm_nonneg _) (fun _ => le_rfl)),hy,hg,h.K]
  · ugrow [(ev_not.mpr hj).mono (fun a => d.flux_bd i (le_refl 0) (fun b => (a b).elim)),hy,h.K]

private theorem nbd (hi : Ev (i ∈ d.I)) : d.n i ≲ 1 := by
  ugrow [h.flux hi,ybd hi,Ev.of_forall (d.flux_eq i),Dpos d i]

private theorem ntiny (hi : Ev (i ∈ d.I)) (hy : ‖d.y i‖ ≺ d.D i) : d.n i ≺ 1 := by
  ugrow [h.flux hi,hy,Ev.of_forall (d.flux_eq i)]

private theorem outer (hi : Ev (i ∈ d.I)) (hn : ¬Ev (Inner d.I i)) :
    ‖d.y i‖ ≺ d.D i := by
  have hb := (hi.and (ev_not.mpr hn)).mono fun a => (d.y_bd i).trans (d.boundary i a.1 a.2)
  ugrow [hb,h.Zsmall i]

private theorem edge (hi : Ev (i ∈ d.I)) (hj : Ev (i+1 ∈ d.I)) {e : Hy ℝ}
    (he : e ≺ 1) (hn : Ev (d.n (i+1) ≤ d.n i + e)) :
    ‖d.y i‖ ≺ d.D i ∧ ‖d.y (i+1)‖ ≺ d.D (i+1) := by
  have ht : d.n (i+1) * (d.D (i+1)-d.D i)*(d.D (i+1)+d.D i)
      + e*(d.D i)^2 + d.err i ≺ (d.D i)^2 := by
    ugrow [he,h.nbd hj,h.near i,h.err hi hj]
  have hs : Ev (d.p.K⁻¹ * (‖d.y i‖^2 + ‖d.y (i+1)‖^2) ≤
      d.n (i+1) * (d.D (i+1)-d.D i)*(d.D (i+1)+d.D i)
      + e*(d.D i)^2 + d.err i) := by
    filter_upwards [hi,hj,hn] with _ a b c
    rarith [d.gain i a b,d.flux_eq i,d.flux_eq (i+1),c * sq_nonneg (d.D i)]
  ugrow [hs,ht,h.K,Ev.of_forall d.p.one,(h.near i).1]

private theorem little (hi : Ev (i ∈ d.I)) : d.n i ≺ 1 := by
  -- Pick a vertex nearly maximizing the absolute normalized flux.
  have hb : Ev (∀ i ∈ d.I, |d.n i| ≤ d.p.S.L) := by
    refine ev_forall.mpr fun j => ev_imp.mpr fun hj => ?_
    ugrow [h.nbd hj,h.large,Ev.of_forall d.p.S.one]
  have hx : Ev (∃ j ∈ d.I, ∀ k ∈ d.I, |d.n k| ≤ |d.n j| + d.p.γ) := by
    filter_upwards [hb,hi] with _ hb hi
    let s := (fun k => |d.n k|) '' d.I
    have hne : s.Nonempty := ⟨_,i,hi,rfl⟩
    have hd : BddAbove s := by
      refine ⟨d.p.S.L, ?_⟩
      rintro _ ⟨k,hk,rfl⟩
      exact hb k hk
    obtain ⟨_,⟨j,hj,rfl⟩,hj'⟩ := exists_lt_of_lt_csSup hne (sub_lt_self _ d.p.γ0)
    exact ⟨j,hj,fun k hk => (le_csSup hd ⟨k,hk,rfl⟩).trans (sub_lt_iff_lt_add.mp hj').le⟩
  obtain ⟨j,hj⟩ := ev_exists.mp hx
  have hm : Ev (j ∈ d.I) := hj.mono fun a => a.1
  have hy : ‖d.y j‖ ≺ d.D j := by
    by_cases hn : Ev (Inner d.I j)
    · rcases ev_or.mp (.of_forall (le_total (d.n j) 0)) with ha|ha
      · have hk : Ev (j-1 ∈ d.I) := hn.mono fun a => a.1
        have hz : Ev (d.n (j-1+1) ≤ d.n (j-1) + d.p.γ) := by
          filter_upwards [hk,hj,ha] with _ a b c
          rw [sub_add_cancel]
          rarith [(abs_le.mp (b.2 _ a)).1,abs_of_nonpos c]
        simpa only [sub_add_cancel] using (h.edge hk (by simpa only [sub_add_cancel]) h.soft hz).2
      · have hk : Ev (j+1 ∈ d.I) := hn.mono fun a => a.2
        refine (h.edge hm hk h.soft ?_).1
        filter_upwards [hk,hj,ha] with _ a b c
        rarith [(abs_le.mp (b.2 _ a)).2,abs_of_nonneg c]
    · exact h.outer hm hn
  ugrow [(hj.and hi).mono (fun a => a.1.2 _ a.2),h.ntiny hm hy,h.soft]

private theorem ytiny (hi : Ev (i ∈ d.I)) : ‖d.y i‖ ≺ d.D i := by
  by_cases hn : Ev (Inner d.I i)
  · have hj : Ev (i+1 ∈ d.I) := hn.mono fun a => a.2
    exact (h.edge hi hj ((h.little hj).sub (h.little hi))
      (.of_forall (by intro; rarith))).1
  · exact h.outer hi hn

private theorem tiny (hi : Ev (i ∈ d.I)) (hj : Ev (i+1 ∈ d.I)) :
    ‖d.b i - d.c i‖ ≺ d.D i := by
  ugrow [diff hi,h.ytiny hi,h.ytiny hj,(h.near i).1,h.Zsmall i]

private theorem xtiny (hi : Ev (i ∈ d.I)) : ‖d.x i‖ ≺ d.D i := by
  by_cases hn : Ev (Inner d.I i)
  · have hm : Ev (i-1 ∈ d.I) := hn.mono fun a => a.1
    have hj : Ev (i+1 ∈ d.I) := hn.mono fun a => a.2
    have hf := (h.fbd i).trans_strict (h.tiny hi hj)
    have hg : ‖d.g (i-1)‖ ≺ d.D i := by
      simpa only [sub_add_cancel] using ((h.gbd (i-1)).trans_strict
        (h.tiny hm (by simpa only [sub_add_cancel]))).trans_bound (h.near (i-1)).1.2
    have hr := (hi.and hn).mono fun a => d.residual i a.1 a.2
    have hx : Ev (‖d.x i‖ ≤ d.Z * d.W i + ‖d.g (i-1)‖ + ‖d.f i‖ + ‖d.y i‖) := by
      filter_upwards [hr] with _ a
      have b := norm_sub_norm_le (d.x i - d.y i - d.f i) (-d.g (i-1))
      rw [sub_neg_eq_add,norm_neg] at b
      rarith [a,norm_sub_norm_le (d.x i) (d.y i),
        norm_sub_norm_le (d.x i - d.y i) (d.f i),
        b]
    ugrow [hx,hf,hg,h.ytiny hi,h.Zsmall i]
  · ugrow [(hi.and (ev_not.mpr hn)).mono (fun a => d.boundary i a.1 a.2),h.Zsmall i]

theorem impossible : False := by
  obtain ⟨i,hi⟩ := ev_exists.mp (.of_forall d.large)
  have hb : Ev (d.D i < 2*‖d.x i‖) := hi.mono fun a => a.2
  apply h.xtiny (hi.mono fun a => a.1)
  ugrow [hb,Dpos d i]

end Extreme

theorem exists_scale (K : ℝ) : ∃ S : Scale, ∀ p : Board, p.K = K → p.S = S →
    ∀ r, p.On r → (p.ops r).Good 1 p.S p.γ := by
  by_contra! h
  have bad (t : ℝ) (ht : t ∈ Ioc 0 1) :
      ∃ d : Test, d.p.K = K ∧ Real.exp d.p.S.σ - 1 = t ∧ d.p.S.L = t⁻¹ := by
    have hs : 1 < 1+t := by rarith [ht.1]
    have he := Real.exp_log (one_pos.trans hs)
    let S : Scale := ⟨t⁻¹, Real.log (1+t), (one_le_inv₀ ht.1).mpr ht.2,
      Real.log_pos hs, by rarith [he,ht.2]⟩
    obtain ⟨p,hp,hq,r,hr,hb⟩ := h S
    obtain ⟨d,hd⟩ := hr.test (fun a => hb (hr.good_of_xStable a))
    refine ⟨d,?_⟩
    rw [hd,hp,hq]
    exact ⟨rfl,show Real.exp (Real.log (1+t)) - 1 = _ from by rarith [he],rfl⟩
  have he : ∀ᶠ _ in 𝓝[>] (0 : ℝ), False := by
    refine eventually_iff_near.mpr fun t ht => ?_
    have hpos : Ev (t ∈ Ioc 0 1) := ht.tendsto (Ioc_mem_nhdsGT zero_lt_one)
    have h0 : Ev (0 < t) := hpos.mono fun a => a.1
    have hs : t ≺ 1 := near_zero_iff.mp (ht.tendsto.mono_right nhdsWithin_le_nhds)
    obtain ⟨d,hd⟩ := ev_exists.mp (hpos.mono fun a => bad _ a)
    have hx : Extreme d := by constructor <;> ugrow [hd,hs,h0]
    exact hx.impossible.elim
  exact he.exists.choose_spec

namespace Board
variable (p : Board)

structure Good (r : Roll) : Prop extends p.On r where
  recurs : (p.ops r).Good 1 p.S p.γ

theorem available {K : ℝ} (hK : 1 < K) :
    ∃ δ > (0:ℝ), ∀ ρ ∈ Ioc 0 δ, ∀ c : VSeam, c.Good →
    ∃ p : Board, p.K = K ∧ p.δ = δ ∧ p.ρ = ρ ∧ p.c = c ∧
      ∀ r, p.On r → p.Good r := by
  obtain ⟨S,hS⟩ := exists_scale K
  have hk : 0 < K := one_pos.trans hK
  have hm := S.C0
  let γ := min S.δ (1 / (1000*K^2*S.C^3))
  have hγ : 0 < γ := lt_min S.δ0 (by positivity)
  refine ⟨γ/(100*K),by positivity,fun ρ hρ c hc => ?_⟩
  have he : 100*K*(γ/(100*K)) ≤ γ := (mul_div_cancel₀ _ (by positivity)).le
  have hs : 1000*K^2*S.C^3 * γ ≤ 1 :=
    (le_div_iff₀' (by positivity)).mp (min_le_right ..)
  let p : Board := ⟨_,_,_,γ,c,S,hK,hρ.1,hρ.2,hc,min_le_left ..,he,hs⟩
  exact ⟨p,rfl,rfl,rfl,rfl,fun r h => ⟨h,hS p rfl rfl r h⟩⟩

end Board

/-! ### Full solutions and parabolicity estimates -/

def edge (q : Track) (i : ℤ) : Edge := (q i,(q (i+1)).2)

theorem edge_norm {q : Track} {B i} (hi : ‖q i‖ ≤ B) (hj : ‖q (i+1)‖ ≤ B) :
    ‖edge q i‖ ≤ B := max_le hi ((norm_snd_le (q (i+1))).trans hj)

namespace Board
variable {r : Roll} {p : Board} {q : Track} {I : Set ℤ} {i : ℤ}

theorem step_eq (hq : (p.ops r).Sol I q)
    (hi : i ∈ I) (hj : i+1 ∈ I) (hb : ‖edge q i‖ ≤ p.ρ/2) :
    (q (i+1)).1 = r.u (edge q i) := by
  rw [hq.step hi hj]
  change _ + (r.u (p.clipE (edge q i)) - (p.clipE (edge q i)).1.1) = _
  rw [p.clipE_eq hb]
  exact add_sub_cancel ..

theorem side_eq (hq : (p.ops r).Sol I q)
    (hi : i ∈ I) (hn : Inner I i) (ha : ‖edge q (i-1)‖ ≤ p.ρ/2) (hb : ‖edge q i‖ ≤ p.ρ/2) :
    r.send (edge q i) = r.rcv (edge q (i-1)) := by
  unfold edge at *
  rw [sub_add_cancel] at ha ⊢
  have he := hq.side hi hn.1 hn.2
  simp only [ops,p.clipE_eq ha,p.clipE_eq hb] at he
  rw [p.clipX_eq] at he
  · exact sub_eq_zero.mp (by simpa using he.symm)
  · exact (norm_snd_le (q (i-1),(q i).2)).trans ha

theorem On.step_bound (h : p.On r) (hq : (p.ops r).Sol I q)
    (hi : i ∈ I) (hj : i+1 ∈ I) :
    |(q (i+1)).1 - (q i).1| ≤ p.γ * ‖edge q i‖ := by
  have he : (p.ops r).F i 0 = 0 := by
    change r.u (p.clipE 0) - (p.clipE 0).1.1 = _
    rw [p.clipE_eq (by rw [norm_zero]; exact p.half.le),h.u_zero]
    simp
  rw [hq.step hi hj,add_sub_cancel_left]
  simpa only [he,sub_zero] using! h.F_lip i (edge q i) 0

theorem full_shift (hq : (p.ops r).Sol univ q) (n : ℤ) :
    (p.ops r).Sol univ (fun i => q (n+i)) where
  step {j} _ _ := by
    rw [← add_assoc]
    exact hq.step (mem_univ _) (mem_univ _)
  side {j} _ _ _ := by
    rw [← add_assoc, ← add_sub_assoc]
    exact hq.side (mem_univ _) (mem_univ _) (mem_univ _)

def height (p : Board) := p.ρ / (100*p.S.C^3)

theorem height0 (p : Board) : 0 < p.height := by
  have := p.S.C0
  exact div_pos p.pos (by positivity)

theorem height_eq (p : Board) : p.height * (100*p.S.C^3) = p.ρ := by
  have := p.S.C0
  exact div_mul_cancel₀ _ (by positivity)

theorem height2 (p : Board) : p.height * (100*p.S.C^2) ≤ p.ρ := by
  rarith [p.height_eq,p.height0*sq_nonneg p.S.C*p.S.C1]

theorem height1 (p : Board) : p.height * (100*p.S.C) ≤ p.ρ := by
  rarith [p.height2,p.height0*p.S.C0*p.S.C1]

namespace Good
variable (h : p.Good r)
include h

theorem full_lip {q' : Track} (hq : (p.ops r).Sol univ q) (hq' : (p.ops r).Sol univ q') (i j) :
    ‖q i - q' j‖ ≤ p.S.C * |(q i).1 - (q' j).1| := by
  have he (n) {s : Track} (hs : (p.ops r).Sol univ s) :
      (p.ops r).center 0 0 (s n).1 = s n := by
    simpa only [add_zero] using h.recurs.center_eq (full_shift hs n) 0 0
  simpa only [he i hq,he j hq',w_self,mul_one] using
    h.recurs.center_lip 0 0 (q i).1 (q' j).1

variable (hq : (p.ops r).Sol univ q)
include hq

theorem full_bd (i) : ‖q i‖ ≤ p.S.C * |(q i).1| := by
  simpa using h.full_lip hq (h.zero_sol univ) i i

theorem full_near {j} (hj : |j-i| ≤ 2) : ‖q j‖ ≤ 4*p.S.C * |(q i).1| := by
  have he := h.recurs.center_lip i j (q i).1 0
  rw [h.recurs.center_eq hq, show (p.ops r).center i j 0 = 0 from
    h.recurs.center_eq (h.zero_sol univ) _ _,sub_zero,sub_zero] at he
  rarith [he,p.S.C0*abs_nonneg (q i).1*p.S.w_two p.S.η_mem hj]

theorem full_diff {j} (hj : |j-i| ≤ 1) :
    |(q j).1 - (q i).1| ≤ 4*p.S.C*p.γ * |(q i).1| := by
  have hb (k) (hk : |k-i| ≤ 1) :=
    (h.step_bound hq (mem_univ k) (mem_univ _)).trans (mul_le_mul_of_nonneg_left
      (edge_norm (h.full_near hq (show |k-i| ≤ 2 from by omega))
        (h.full_near hq (by rw [abs_le]; have := abs_le.mp hk; omega))) p.γ0.le)
  rw [show 4*p.S.C*p.γ * |(q i).1| = p.γ * (4*p.S.C * |(q i).1|) by rarith]
  rcases (show j = i+1 ∨ j+1 = i ∨ j = i from by have := abs_le.mp hj; omega) with rfl|rfl|rfl
  · exact hb i (by simp)
  · rw [abs_sub_comm]; exact hb j hj
  · rw [sub_self,abs_zero]
    exact (abs_nonneg _).trans (hb j hj)

theorem full_slow {j} (hj : |j-i| ≤ 1) :
    |(q j).1 - (q i).1| ≤ |(q i).1|/100 := by
  rarith [h.full_diff hq hj,p.soft1 * abs_nonneg (q i).1,abs_nonneg (q i).1]

variable (hs : |(q i).1| ≤ 4*p.height)
include hs

theorem full_small {j} (hj : |j-i| ≤ 2) : ‖q j‖ ≤ p.ρ/2 := by
  rarith [h.full_near hq hj,p.S.C0 * hs,p.height1,p.pos]

private theorem plus : ‖edge q i‖ ≤ p.ρ/2 :=
  edge_norm (h.full_small hq hs (by simp))
    (h.full_small hq hs (by rw [abs_le]; omega))

omit h hq hs in
private def loop (q : Track) (i : ℤ) : Edge := (q i,(q i).2)

omit h hq hs in
private theorem loop_norm : ‖loop q i‖ = ‖q i‖ :=
  max_eq_left (norm_snd_le (q i))

private theorem loop_loc : p.Local (loop q i) :=
  p.local_of_le (by rw [loop_norm]; exact h.full_small hq hs (by simp))

omit hs in
private theorem edge_loop :
    ‖edge q i - loop q i‖ ≤ p.S.C * |(q (i+1)).1-(q i).1| := by
  apply le_trans _ (h.full_lip hq hq (i+1) i)
  simpa only [edge,loop,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_self,norm_zero] using
    max_le (norm_nonneg (q (i+1)-q i)) (norm_snd_le (q (i+1)-q i))

private theorem loop_gap :
    |(q (i+1)).1 - r.u (loop q i)| ≤ |(q (i+1)).1-(q i).1| / 4 := by
  have hb := h.plus hq hs
  have he := h.incr_lip (p.local_of_le hb) (h.loop_loc hq hs)
  rw [show (loop q i).1.1 = (edge q i).1.1 from rfl,sub_sub_sub_cancel_right,
    ←step_eq hq (mem_univ _) (mem_univ _) hb] at he
  rarith [he,p.γ0 * (h.edge_loop hq (i := i)),
    p.soft1 * abs_nonneg ((q (i+1)).1-(q i).1),abs_nonneg ((q (i+1)).1-(q i).1)]

private theorem seam_error :
    ‖r.rcv (loop q i) - r.send (loop q i)‖ ≤ 20*p.K*p.S.C^2*p.γ * |(q i).1| := by
  have ho := h.full_small hq hs (show |i-i| ≤ 2 from by simp)
  have ha : ‖edge q (i-1)‖ ≤ p.ρ/2 :=
    edge_norm (h.full_small hq hs (by rw [abs_le]; omega)) (by simpa using ho)
  have hb := h.plus hq hs
  have hl := h.loop_loc hq hs
  apply (norm_sub_le_norm_sub_add_norm_sub _ (r.rcv (edge q (i-1))) _).trans
  have da : ‖loop q i - edge q (i-1)‖ ≤ p.S.C * |(q (i-1)).1-(q i).1| := by
    rw [norm_sub_rev]
    apply le_trans _ (h.full_lip hq hq (i-1) i)
    rw [edge,sub_add_cancel,loop,Prod.norm_def]
    exact max_le le_rfl (by simp)
  apply (add_le_add (h.rcv_lip hl (p.local_of_le ha)) le_rfl).trans
  rw [←side_eq hq (mem_univ _) ⟨mem_univ _,mem_univ _⟩ ha hb]
  rarith [h.send_lip (p.local_of_le hb) hl,p.K0 * da,p.K0 * h.edge_loop hq (i := i),
    p.K0*p.S.C0*h.full_diff hq (show |i-1-i| ≤ 1 from by rw [abs_le]; omega),
    p.K0*p.S.C0*h.full_diff hq (show |i+1-i| ≤ 1 from by rw [abs_le]; omega)]

private theorem loop_flat :
    -p.K⁻¹/8 * (q i).1 ^ 2 ≤ r.d (loop q i) ((0,-(q i).2), -(q i).2) := by
  have hl := h.loop_loc hq hs
  let y := -(q i).2
  rw [h.formula hl]
  have hy : ‖y‖ ≤ p.S.C * |(q i).1| :=
    (norm_neg _).trans_le ((norm_snd_le _).trans (h.full_bd hq i))
  have hm := h.m_lip hl p.local_zero
  rw [h.m_zero,sub_zero,loop_norm] at hm
  have hm' : |r.m (loop q i) - 1| ≤ p.K * (p.S.C^2 * |(q i).1|) := by
    rarith [hm,p.K0*h.full_bd hq i,p.K0*p.S.C0*p.S.C1*abs_nonneg (q i).1]
  have h₁ := mul_le_mul hm' (dot_le (h.send_bd hl) hy) (abs_nonneg _) ((abs_nonneg _).trans hm')
  have h₂ := dot_le (h.seam_error hq hs) hy
  rw [← abs_mul] at h₁
  rw [sub_dotProduct] at h₂
  dsimp only
  apply le_of_mul_le_mul_left _ p.K0
  rw [← sq_abs (q i).1]
  rarith [mul_inv_cancel₀ p.K0.ne' * (|(q i).1|^2),p.tiny*sq_nonneg |(q i).1|,sq_nonneg |(q i).1|,
    p.K0*(abs_le.mp h₁).2,p.K0*(abs_le.mp h₂).1]

omit hq hs in
private theorem tangent_zero (a x) :
    r.d 0 ((a,x),x) = a := by
  rw [h.formula p.local_zero,h.rcv_zero,h.m_zero]
  dsimp only; rarith

omit hq hs in
private theorem axis {a} (ha : p.Local ((a,0),0)) :
    r.u ((a,0),0) - a ≤ -p.K⁻¹/2 * a^2 := by
  obtain ⟨b,hb,he⟩ := h.expand ha p.local_zero
  rw [sub_zero,h.u_zero,h.tangent_zero] at he
  rw [sub_zero] at he
  rw [he]
  rw [show ((a,0),0) = a • along from by simp [along]]
  rw [map_smul,map_smul,smul_apply]
  simp only [smul_eq_mul]
  rarith [h.toOn.along b hb * sq_nonneg a]

theorem parabolic :
    p.K⁻¹/4 * (q i).1 ^ 2 ≤ (q i).1 - (q (i+1)).1 ∧
    (q i).1 - (q (i+1)).1 ≤ 2*p.K*p.S.C^2 * (q i).1 ^ 2 := by
  have hl := h.loop_loc hq hs
  have ha : p.Local (((q i).1,0),0) := by
    simpa [Local,Prod.norm_def] using
      (norm_fst_le (q i)).trans_lt (show ‖q i‖ < p.ρ from loop_norm ▸ hl)
  have hb : r.u (loop q i) ≤ (q i).1 - 3*p.K⁻¹/8 * (q i).1 ^ 2 := by
    obtain ⟨s,hp⟩ := h.penalty
    have ht := hp.lower ha hl rfl
    rw [show (((q i).1,0),0) - loop q i = ((0,-(q i).2), -(q i).2) from by
      ext <;> simp [loop]] at ht
    rarith [ht, inv_pos.mpr p.K0 * sq_nonneg ‖-(q i).2‖, h.loop_flat hq hs,h.axis ha]
  have hk : 0 ≤ p.K⁻¹ * (q i).1 ^ 2 := mul_nonneg (inv_nonneg.mpr p.K0.le) (sq_nonneg _)
  have hd := h.loop_gap hq hs
  have hz : (q (i+1)).1 - (q i).1 ≤ 0 := by
    by_contra! hz
    rw [abs_of_pos hz] at hd
    rarith [hb,hz,hk,(abs_le.mp hd).2]
  rw [abs_of_nonpos hz] at hd
  refine ⟨by rarith [hb,hk,(abs_le.mp hd).2], ?_⟩
  have ht := h.taylor hl p.local_zero
  have h0 : r.d 0 (loop q i) = (q i).1 := h.tangent_zero ..
  rw [sub_zero,h.u_zero,h0,loop_norm] at ht
  rw [← sq_abs (q i).1]
  rarith [(abs_le.mp hd).1,(abs_le.mp ht).1,
    p.K0 * pow_le_pow_left₀ (norm_nonneg _) (h.full_bd hq i) 2,p.K0*sq_nonneg ‖q i‖]

end Good
end Board

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Band
