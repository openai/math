module

public import OAI.NumberTheory.Langlands.BlochKato.SR.TraceMeasure
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.LinearCombination
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Normalized envelopes and drops

In shot units the envelopes are recentered at the left edge, inverted in
sign, and divided by Λ. Thus the diagonal horizontal and vertical envelopes
`H`, `V` are convex nondecreasing. We also record a version with doubled
time, but the same centering.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Shot
open _root_.Filter
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}
  {K : ℝ} (z : Shot R K)

def h₀ : ℝ := z.p.H z.x z.t (z.sft (-z.B))
def v₀ : ℝ := z.p.V z.x z.t (z.sft (-z.B))

def loss (y : z.p.D.X) := (z.h₀ - (z.st y).h) / z.Λ
def vis (y : z.p.D.X) := (z.v₀ - (z.st y).v) / z.Λ

lemma loss_ax (s r) : z.loss (z.ax s r) = z.H s := by
  simp only [loss,h₀,ax,st,Station.h,H,z.p.h_ax z.ht]

lemma vis_ax (s r) : z.vis (z.ax s r) = z.V r := by
  simp only [vis,v₀,ax,st,Station.v,V,z.p.v_ax z.ht]

lemma h_eq (y) : (z.st y).h = z.h₀ - z.loss y * z.Λ := by
  rw [loss, div_mul_cancel₀ _ z.Λpos.ne']; ring

lemma v_eq (y) : (z.st y).v = z.v₀ - z.vis y * z.Λ := by
  rw [vis, div_mul_cancel₀ _ z.Λpos.ne']; ring

def Htime (t s : ℝ) := (z.h₀ - z.p.H z.x t (z.sft s)) / z.Λ
def double (s : ℝ) := z.Htime (2*z.t) s

lemma Htime_self : z.Htime z.t = z.H := rfl

lemma DH_eq (s) : z.DH s = z.H s - z.double s := by
  unfold DH H double Htime h₀
  ring

lemma double_le (s) : z.double s ≤ z.H s :=
  sub_nonneg.mp (z.DH_eq s ▸ z.DH_nn _)

lemma ht₂ : 0 < 2*z.t := mul_pos two_pos z.ht

lemma mono_Htime {t} (ht : 0 < t) : Monotone (z.Htime t) :=
  fun _ _ h => div_le_div_of_nonneg_right
    (sub_le_sub_left (z.p.H_anti ht z.x (show z.sft _ ≤ z.sft _ from add_le_add h le_rfl)) _)
    z.Λpos.le

lemma mono_H : Monotone z.H := z.mono_Htime z.ht
lemma mono_double : Monotone z.double := z.mono_Htime z.ht₂
lemma V_eq : z.V = z.flip.H := (funext z.flip_H).symm
lemma DV_eq : z.DV = z.flip.DH := (funext z.flip_DH).symm
lemma mono_V : Monotone z.V := z.V_eq.symm ▸ z.flip.mono_H

lemma H_left : z.H (-z.B) = 0 := by simp [H]
lemma V_left : z.V (-z.B) = 0 := by simp [V]

variable {s r : ℝ}

lemma H_nn (hs : -z.B ≤ s) : 0 ≤ z.H s := z.H_left.ge.trans (z.mono_H hs)
lemma V_nn (hr : -z.B ≤ r) : 0 ≤ z.V r := z.V_left.ge.trans (z.mono_V hr)

variable [Nonempty ι]

lemma continuous_Htime {t} (ht : 0 < t) : Continuous (z.Htime t) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  exact (tendsto_const_nhds.sub (z.p.tendsto_H ht tendsto_const_nhds
    (tendsto_id.add_const _))).div_const _

lemma continuous_double : Continuous z.double := z.continuous_Htime z.ht₂
lemma continuous_H : Continuous z.H := z.continuous_Htime z.ht
lemma continuous_V : Continuous z.V := z.V_eq.symm ▸ z.flip.continuous_H

lemma continuous_DH : Continuous z.DH := by
  rw [funext z.DH_eq]
  exact z.continuous_H.sub z.continuous_double

lemma continuous_DV : Continuous z.DV := z.DV_eq.symm ▸ z.flip.continuous_DH

lemma convex_Htime {t} (ht : 0 < t) : ConvexOn ℝ Set.univ (z.Htime t) := by
  refine ⟨convex_univ, ?_⟩
  intro s _ r _ a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  simp only [smul_eq_mul,Htime]
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ z.Λpos.le
  have h := z.p.H_interp ht z.x z.x (z.sft s) (z.sft r) hb (by linarith)
  have e : (1-b) * z.sft s + b * z.sft r = z.sft ((1-b)*s+b*r) := by unfold sft; ring
  rw [e, interp_self] at h
  linear_combination h

lemma convex_H : ConvexOn ℝ Set.univ z.H := z.convex_Htime z.ht
lemma convex_double : ConvexOn ℝ Set.univ z.double := z.convex_Htime z.ht₂

lemma trace_eq : z.trace = 2 * (tip z.H + tip z.V) := by
  let f := z.p.total z.t z.L z.x
  have e : (fun s => z.H s + z.V s) = fun s => z.Λ⁻¹ * (f (-z.B) - f s) := by
    funext s
    unfold H V sft f Ports.total
    ring
  rw [← tip_add z.continuous_H z.continuous_V, e, tip_mul,
    tip_sub continuous_const (z.p.total_cont z.ht ..), tip_const]
  change 2 * ((f (-z.B) - tip f)/z.Λ) = _
  ring

lemma doubling_eq : z.doubling = arθ z.B z.DH + arθ z.B z.DV := by
  let f := z.p.total z.t z.L z.x
  let g := z.p.total (2*z.t) z.L z.x
  have e : (fun s => z.DH s + z.DV s) = fun s => z.Λ⁻¹ * (g s - f s) := by
    funext s
    unfold DH DV sft g f Ports.total
    ring
  rw [← arθ_add z.continuous_DH z.continuous_DV, e, arθ_mul,
    arθ_sub (z.p.total_cont z.ht₂ ..) (z.p.total_cont z.ht ..)]
  change arθ z.B g / z.Λ - arθ z.B f / z.Λ = _
  ring

lemma H_le_trace (hs : s ≤ -1) : z.H s ≤ z.trace := by
  have hh : z.H s ≤ tip z.H := (tip_const _).ge.trans
    (tip_le continuous_const z.continuous_H fun _ hr => z.mono_H (hs.trans hr.1))
  have hv : 0 ≤ tip z.V := (tip_const _).ge.trans
    (tip_le continuous_const z.continuous_V fun _ hr =>
      z.V_nn ((neg_le_neg z.one_le).trans hr.1))
  linarith [z.trace_nn,z.trace_eq]

lemma V_le_trace (hr : r ≤ -1) : z.V r ≤ z.trace :=
  (z.flip_H r).ge.trans ((z.flip.H_le_trace hr).trans_eq z.flip_trace)

lemma ax_dist (s r t u) :
    dist (z.ax s r) (z.ax t u) ^ 2 = ((s-t)^2 + (r-u)^2)/4 := by
  simp [ax, z.p.ax_dist, sft]

lemma tendsto_ax {A : Type*} {l : Filter A} {f g : A → ℝ}
    (hf : Tendsto f l (𝓝 s)) (hg : Tendsto g l (𝓝 r)) :
    Tendsto (fun n => z.ax (f n) (g n)) l (𝓝 (z.ax s r)) :=
  z.p.tendsto_ax tendsto_const_nhds (hf.add_const _) (hg.add_const _)

lemma ax_interp (s r t u) {α : ℝ} (ha : 0 ≤ α) (hb : α ≤ 1) :
    interp (z.ax s r) (z.ax t u) α = z.ax ((1-α)*s+α*t) ((1-α)*r+α*u) := by
  unfold ax sft
  rw [z.p.ax_interp _ _ _ _ _ _ ha hb, interp_self]
  congr 1 <;> ring

omit [Nonempty ι] in
lemma sq_p (s r) :
    dist (z.ax s r) (z.st (z.ax s r)).p ^ 2 ≤ 4*z.τ*z.DH s := by
  have e := half_double z.p.D.d.h z.ht (z.ax s r)
  unfold halfDist ax at e
  rw [z.p.h_ax z.ht₂,z.p.h_ax z.ht] at e
  rw [DH,τ, ← mul_assoc, mul_assoc (4*z.t), mul_div_cancel₀ _ z.Λpos.ne']
  simp only [st,Station.p,ax]
  linear_combination 2*e

omit [Nonempty ι] in
lemma sq_q (s r) :
    dist (z.ax s r) (z.st (z.ax s r)).q ^ 2 ≤ 4*z.τ*z.DV r := by
  have e := half_double z.p.D.d.v z.ht (z.ax s r)
  unfold halfDist ax at e
  rw [z.p.v_ax z.ht₂,z.p.v_ax z.ht] at e
  rw [DV,τ, ← mul_assoc, mul_assoc (4*z.t), mul_div_cancel₀ _ z.Λpos.ne']
  simp only [st,Station.q,ax]
  linear_combination 2*e

end OAI.NumberTheory.Langlands.BlochKato.SR.Shot
