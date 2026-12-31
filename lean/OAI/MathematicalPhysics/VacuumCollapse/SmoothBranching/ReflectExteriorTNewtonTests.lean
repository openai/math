module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Newton.Torque
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp

/-!
# Geometry and open tests

We first analyze the tuned satellite scales; then check the remaining tests.

# Satellite-scale geometry

Complement the regular inclinations with an analysis around the
satellites, near their fast scale (the gap), and on their tails, including
the H-crossing scale.

There is a useful hierarchy here:

* The position is known through the first derivative. Thus the distance
  from the satellite controls both gap and angle offset.
* Hence the field is bounded.
* Hence we also control second derivatives of position.
* Then we get rather simple estimates, even after differentiating, upon
  writing the expressions of interest with denominator distance-squared.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace ADS.Ext.T.Newton
open Ultra.Extensions
open scoped RealArith

open Filter Set Topology
open scoped ContDiff ComplexConjugate FastInstances FastInstances.Normed
open Complex (I)
open scoped Real

open Ultra

section

/-! ## Mean-value tools -/

def Inside (x a b : ℝ) := (a < x ∧ x < b) ∨ (b < x ∧ x < a)

lemma Inside.mem {x a b : ℝ} (h : Inside x a b) : x ∈ uIcc a b := by
  rcases h with ⟨h,g⟩ | ⟨h,g⟩
  · rw [uIcc_of_le (h.trans g).le]; exact ⟨h.le,g.le⟩
  · rw [uIcc_of_ge (h.trans g).le]; exact ⟨h.le,g.le⟩

lemma mvt {f d : ℝ → ℝ} (h : ∀ x, HasDerivAt f (d x) x)
    {a b : ℝ} (he : b ≠ a) :
    ∃ x, Inside x a b ∧ f b - f a = d x * (b-a) := by
  have aux {s t : ℝ} (g : s < t) :
      ∃ x ∈ Ioo s t, f t - f s = d x * (t-s) := by
    obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope f d g
      (fun y _ => (h y).continuousAt.continuousWithinAt) (fun y _ => h y)
    exact ⟨x,hx,(div_eq_iff (sub_ne_zero.mpr g.ne')).mp e.symm⟩
  rcases lt_or_gt_of_ne he with g | g
  · obtain ⟨x,hx,e⟩ := aux g; exact ⟨x,.inr hx,by rarith [e]⟩
  · obtain ⟨x,hx,e⟩ := aux g; exact ⟨x,.inl hx,e⟩

section

variable {a b x : Hy ℝ} {θ : ℝ} {f d : Hy (ℝ → ℝ)}

lemma between_near (ha : a ⇝₀ θ) (hb : b ⇝₀ θ) (hx : Ev (x ∈ uIcc a b)) : x ⇝₀ θ :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((ha.min hb).qto (min_self _)).tendsto
    ((ha.max hb).qto (max_self _)).tendsto hx.left hx.right

lemma between_rate (hx : Ev (x ∈ uIcc a b)) : x - a ≲ b - a :=
  Bound.of_abs_le (hx.mono fun h => abs_sub_left_of_mem_uIcc h)

def Derived (f d : Hy (ℝ → ℝ)) := Ev (∀ x, HasDerivAt f (d x) x)

lemma Derived.mvt (h : Derived f d) (ha : a ⇝₀ θ) (hb : b ⇝₀ θ)
    (he : Ev (b ≠ a)) :
    ∃ x : Hy ℝ, x ⇝₀ θ ∧ Ev (Inside x a b) ∧ Ev (f b - f a = d x * (b-a)) := by
  have : Ev (∃ x, Inside x a b ∧ f b - f a = d x * (b-a)) :=
    (he.and h).mono fun ⟨hne,g⟩ => Newton.mvt g hne
  obtain ⟨x,g⟩ := ev_exists.mp this
  exact ⟨x, between_near ha hb (g.left.mono fun i => i.mem), g.left,g.right⟩

lemma Derived.between (h : Derived f d) (ha : a ⇝₀ θ) (hb : b ⇝₀ θ) :
    ∃ x : Hy ℝ, x ⇝₀ θ ∧ Ev (x ∈ uIcc a b) ∧ Ev (d x * (b-a) = f b - f a) := by
  by_cases he : Ev (b = a)
  · exact ⟨a,ha,.of_forall left_mem_uIcc, he.mono fun e => by rw [e,sub_self,mul_zero,sub_self]⟩
  obtain ⟨x,hx,i,g⟩ := h.mvt ha hb (ev_not.mpr he)
  exact ⟨x,hx,i.mono fun y => y.mem,g.mono fun e => e.symm⟩

lemma Derived.shift (h : Derived f d) (ha : a ⇝₀ θ) (hb : b ⇝₀ θ)
    (bd : ∀ s : Hy ℝ, s ⇝₀ θ → d s ≲ 1) :
    f b - f a ≲ b - a := by
  obtain ⟨x,hx,-,e⟩ := h.between ha hb
  exact ((bd x hx).qml .rfl).qto e

lemma Derived.anchor (h : Derived f d) (hb : b ⇝₀ θ)
    (z : Ev (f θ = 0)) (bd : ∀ s : Hy ℝ, s ⇝₀ θ → d s ≲ 1) :
    f b ≲ b - θ :=
  (h.shift (.const _) hb bd).qto (z.mono fun e => by rw [e, sub_zero])

end

/-! ## Further bounds -/
section
variable {x y z : Hy ℝ} {w v : Hy ℂ} {a : ℝ}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.zxRev
    (h : x ⇝₀ a) (ha : a ≠ 0) : 1 ≲ x := by
  have hi := (h.inv ha).qfin
  exact (hi.qml (.refl x)).qto ((h.ev_ne (.const _) ha).mono fun e => inv_mul_cancel₀ e)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.zxCompare
    (h : x/y ⇝₀ a) (ha : a ≠ 0) (hy : Ev (y ≠ 0)) : x ≐ y := by
  exact ⟨h.zxRate hy, ((h.zxRev ha).mul (.refl y)).congr
    (.of_forall (one_mul _)) (hy.mono fun e => div_mul_cancel₀ _ e)⟩

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound.zxCancel (h : x*z ≲ y*z) (hz : Ev (z ≠ 0)) : x ≲ y :=
  (h.mul (.refl z⁻¹)).congr (hz.mono fun e => mul_inv_cancel_right₀ e _)
    (hz.mono fun e => mul_inv_cancel_right₀ e _)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound.qratio (h : x ≲ y) : x/y ≲ 1 := by
  by_cases e : Ev (y = 0)
  · exact Bound.zero.qto (e.mono fun g => by rw [g,div_zero])
  apply Bound.zxCancel _ (ev_not.mpr e)
  exact h.congr ((ev_not.mpr e).mono fun g => (div_mul_cancel₀ _ g).symm)
    (.of_forall (one_mul _).symm)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound.zxRe (h : ‖w‖ ≲ x) : w.re ≲ x :=
  (Bound.of_abs_le (.of_forall ((Complex.abs_re_le_norm _).trans (le_abs_self _)))).trans h

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound.zxIm (h : ‖w‖ ≲ x) : w.im ≲ x :=
  (Bound.of_abs_le (.of_forall ((Complex.abs_im_le_norm _).trans (le_abs_self _)))).trans h

lemma parts_bound (h : w.re ≲ x) (g : w.im ≲ x) : ‖w‖ ≲ x :=
  (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (Complex.norm_le_abs_re_add_abs_im _))).trans
    (h.abs.add g.abs)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound.zxSum (h : ‖w‖ ≲ x) (g : ‖v‖ ≲ x) : ‖w+v‖ ≲ x :=
  (Bound.of_le (.of_forall (norm_nonneg _)) (.of_forall (norm_add_le ..))).trans (h.add g)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound.zxDot (h : ‖w‖ ≲ 1) (g : ‖v‖ ≲ x) : dot w v ≲ x :=
  (h.zxRe.qml g.zxRe).add (h.zxIm.qml g.zxIm)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Bound.zxLimit (h : ‖w‖ ≲ 1) : ∃ l, w ⇝₀ l := by
  obtain ⟨C,hC⟩ := bound_one_iff.mp h
  exact exists_near_of_norm_le (hC.mono fun g => (le_abs_self _).trans g)

end

/-! ## Edge equations -/

def offset (j : Fin 2) (s : ℝ) := s - edge j

lemma side_ne (j : Fin 2) : side j ≠ 0 := by
  intro h
  have := side_sq j
  rw [h] at this
  norm_num at this

lemma edge_turn (j : Fin 2) (s : ℝ) : Turn (2*edge j-s) (-s) := by
  unfold Turn J.Model.SameAngle
  fin_cases j
  · refine ⟨0, ?_⟩
    change 2*(0:ℝ)-s = _
    simp
  · refine ⟨1, ?_⟩
    change 2*π-s = _
    push_cast
    rarith

namespace Request

def Δ (o : Request) (j : Fin 2) (s : ℝ) := (o.X s).z - o.world.loc j
def N (o : Request) (j : Fin 2) (s : ℝ) := dot (o.Δ j s) (o.Δ j s)
def mass (o : Request) (j : Fin 2) := o.world.power j
def regG (o : Request) (j : Fin 2) (s : ℝ) := (o.world.cut j).field (o.X s).z
def regS (o : Request) (j : Fin 2) (s : ℝ) := (o.world.cut j).slope (o.X s).z

def axisForce (o : Request) (s : ℝ) := (o.g s).re
def G (o : Request) (j : Fin 2) (s : ℝ) := o.N j s * o.axisForce s

def push (o : Request) (j : Fin 2) (s : ℝ) := dot (o.X s).n (o.Δ j s)
def cross (o : Request) (j : Fin 2) (s : ℝ) := dot (I * (o.X s).n) (o.Δ j s)
def dN (o : Request) (j : Fin 2) (s : ℝ) := 2*o.ell * o.cross j s

lemma N_eq (o : Request) (j : Fin 2) (s : ℝ) : o.N j s = ‖o.Δ j s‖ ^ 2 := dot_self _

lemma den_eq (o : Request) (j : Fin 2) (s : ℝ) :
    o.world.den j (o.X s).z = conj (o.Δ j s) := by simp [World.den, Δ]

lemma spike (o : Request) (j : Fin 2) (s : ℝ) :
    o.g s = o.regG j s + ((o.mass j / o.N j s : ℝ) : ℂ) * o.Δ j s := by
  change o.world.field _ = _
  rw [World.cut_field _ _ j, den_eq, Complex.inv_def, Complex.normSq_eq_norm_sq, N_eq]
  simp only [Complex.norm_conj, starRingEnd_self_apply, div_eq_mul_inv, Complex.ofReal_mul]
  unfold regG mass
  ring

lemma jump_re (o : Request) (j : Fin 2) (s : ℝ) :
    (o.stress o.world s).re = (o.stress (o.world.cut j) s).re +
      (o.mass j / o.N j s) * o.push j s := by
  rw [stress_re,stress_re]
  change dot _ (o.g s) = dot _ (o.regG j s) + _
  rw [spike _ j]
  simp only [push,dot, Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  rarith

lemma jump_im (o : Request) (j : Fin 2) (s : ℝ) :
    (o.stress o.world s).im = (o.stress (o.world.cut j) s).im -
      (o.mass j / o.N j s) * o.cross j s := by
  rw [stress_im,stress_im]
  change -dot _ (o.g s) = -dot _ (o.regG j s) - _
  rw [spike _ j]
  simp only [cross,dot, Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  rarith

lemma jump_H (o : Request) (j : Fin 2) (s : ℝ) :
    o.H o.world s = o.H (o.world.cut j) s + (o.mass j / o.N j s) * o.push j s := by
  unfold H
  rw [jump_re _ j]
  rarith

namespace Active

variable {o : Request} (a : o.Active) (j : Fin 2)
include a

lemma edgeAxis (j : Fin 2) : (o.X (edge j)).Axis := by
  fin_cases j
  · exact a.start_axis
  · exact a.finish_axis

lemma r_edge : o.r (edge j) = 0 := r_axis (a.edgeAxis j)

lemma N_pos (s : ℝ) : 0 < o.N j s := by
  have h := (a.ok s).clear.2 j
  change o.world.den _ _ ≠ 0 at h
  rw [den_eq,map_ne_zero] at h
  rw [N_eq]
  positivity

lemma tan_gap (s : ℝ) : Tan s (o.Δ j) (o.Δ j s) (o.δ s) :=
  ((a.tan_z s).sub (Tan.const _)).change (sub_zero _)

lemma tan_N (s : ℝ) : Tan s (o.N j) (o.N j s) (o.dN j s) :=
  ((a.tan_gap j s).dot (a.tan_gap j s)).change (by
    simp only [dN,cross,dot,δ,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im]
    rarith)

lemma tan_push (s : ℝ) :
    Tan s (o.push j) (o.push j s) (dot (o.ν s) (o.Δ j s)) :=
  ((a.tan_n s).dot (a.tan_gap j s)).change (by
    simp only [dot,δ,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    rarith)

lemma cutOK (s : ℝ) : (o.world.cut j).Clear (o.X s).z :=
  World.cut_clear (a.ok s).clear j

lemma G_form (s : ℝ) :
    o.G j s = o.N j s * (o.regG j s).re + o.mass j * (o.Δ j s).re := by
  unfold G axisForce
  rw [spike _ j]
  simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  have := (a.N_pos j s).ne'
  field_simp
  rarith

lemma dG (s : ℝ) : HasDerivAt (o.G j)
    (o.dN j s * (o.regG j s).re + o.N j s * dot (o.regS j s) (o.δ s) +
      o.mass j * (o.δ s).re) s := by
  have t : Tan s (fun v => (o.regG j v).re) (o.regG j s).re (dot (o.regS j s) (o.δ s)) :=
    ((a.tan_z s).field _ (a.cutOK j s)).re.change (by simp [dot, regS])
  exact ((((a.tan_N j s).mul t).add ((a.tan_gap j s).re.lmul _)).eq
    (fun v => (a.G_form j v).symm)).deriv

lemma H_form (s : ℝ) :
    o.N j s * o.H o.world s =
      o.N j s * o.H (o.world.cut j) s + o.mass j * o.push j s := by
  rw [jump_H _ j]
  have := (a.N_pos j s).ne'
  field_simp

lemma Hd {s : ℝ} (he : o.H o.world s = 0) :
    o.N j s * deriv (o.H o.world) s =
      o.dN j s * o.H (o.world.cut j) s + o.N j s * deriv (o.H (o.world.cut j)) s +
        o.mass j * dot (o.ν s) (o.Δ j s) := by
  have tf := a.tan_actual s
  have tc := a.tan_H s _ (a.cutOK j s)
  have e := (((a.tan_N j s).mul tf).eq (a.H_form j)).unique
    (((a.tan_N j s).mul tc).add ((a.tan_push j s).lmul _))
  rw [tf.deriv.deriv,tc.deriv.deriv, ← e, he, mul_zero,zero_add]

lemma force_reg : Regular o.axisForce where
  smooth := Complex.reCLM.contDiff.comp a.g_smooth
  even s := by simp [axisForce,g,a.reflected,o.par.g_rev]
  per s := by simp [axisForce,g,a.per s]

/-- At the right edge, quadratic departure of G implies that of the force. -/
lemma quadratic (he : o.axisForce 0 = 0)
    (low : ∀ᶠ s in 𝓝[≠] (0:ℝ), 1 < deriv (o.G 0) s / s) :
    0 < deriv (deriv o.axisForce) 0 := by
  let f := o.axisForce
  have td := tan_smooth a.force_reg.smooth
  have h0 : deriv f 0 = 0 := (even_deriv a.force_reg.even).map_zero
  have u : Tendsto (fun s => f s / s) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa [slope_fun_def_field,f,he,show deriv o.axisForce 0 = 0 from h0] using
      (td 0).deriv.tendsto_slope
  have v : Tendsto (fun s => deriv f s / s) (𝓝[≠] (0:ℝ)) (𝓝 (deriv (deriv f) 0)) := by
    simpa [slope_fun_def_field, show deriv o.axisForce 0 = 0 from h0] using
      (tan_smooth (smooth_deriv a.force_reg.smooth) 0).deriv.tendsto_slope
  have w : ContinuousAt (o.dN 0) 0 :=
    ((((a.tan_n 0).lmul I).dot (a.tan_gap 0 0)).lmul _).deriv.continuousAt
  have h := (w.continuousWithinAt.tendsto.mul u).add
    ((a.tan_N 0 0).deriv.continuousAt.continuousWithinAt.tendsto.mul v)
  rw [mul_zero,zero_add] at h
  apply pos_of_mul_pos_right _ (a.N_pos 0 0).le
  apply zero_lt_one.trans_le (ge_of_tendsto h ?_)
  filter_upwards [low] with s hs
  have d : deriv (o.G 0) s = o.dN 0 s * f s + o.N 0 s * deriv f s :=
    ((a.tan_N 0 s).mul (td s)).deriv.deriv
  rw [d, add_div, mul_div_assoc, mul_div_assoc] at hs
  exact hs.le

end Active
end Request

/-! ## Basic bounds -/

structure Edge (o : Hy Request) (t h : Hy ℝ) (j : Fin 2) (s : Hy ℝ)
    : Prop extends Spiked o t h where
  near : s ⇝₀ (edge j : ℝ)

variable {o : Hy Request} {t h : Hy ℝ} {j : Fin 2} {s : Hy ℝ}

namespace Edge
variable (p : Edge o t h j s)
include p

lemma move {v : Hy ℝ} (hv : v ⇝₀ (edge j:ℝ)) : Edge o t h j v :=
  ⟨p.toSpiked,hv⟩

lemma angle : cis s ⇝₀ cis (edge j) := p.near.zxCis

lemma normal : (o.X s).n ⇝₀ (side j : ℂ) :=
  (p.n p.angle).qto (edge_cis _)

lemma normal_re : (o.X s).n.re ⇝₀ side j := p.normal.zxRe

lemma delta_im : (o.δ s).im ⇝₀ side j :=
  (p.deltaZ p.angle).zxIm.qto (by simp [edge_cis])

lemma remote : o.regG j s ⇝₀ (side j : ℂ) :=
  ((p.edge_regular j).field p.angle).qto (edge_cis _)

lemma remote_re : (o.regG j s).re ⇝₀ side j := p.remote.zxRe

lemma anchor_re :
    Ev ((o.Δ j (edge j)).re = -side j * gap h) := by
  filter_upwards [p.active,p.poles] with i a g
  rw [Request.Δ, g, a.half_eq, Complex.sub_re, Complex.ofReal_re]
  change _ - ((o.trace (edge j)).z.re + _) = _
  rarith

lemma anchor_im : Ev ((o.Δ j (edge j)).im = 0) := by
  filter_upwards [p.active] with i a
  rw [Request.Δ, Complex.sub_im, Complex.ofReal_im, sub_zero]
  exact a.edgeAxis j 0

lemma D_re : Derived (fun v => (o.Δ j v).re) (fun v => (o.δ v).re) :=
  p.active.mono fun a v => (a.tan_gap j v).re.deriv

-- Transverse separation is offset times a factor near ±1.

lemma transverse :
    ∃ c : Hy ℝ, c ⇝₀ side j ∧ Ev ((o.Δ j s).im = c * offset j s) := by
  have d : Derived (fun v => (o.Δ j v).im) (fun v => (o.δ v).im) :=
    p.active.mono fun a v => (a.tan_gap j v).im.deriv
  obtain ⟨x,hx,-,e⟩ := d.between (.const _) p.near
  refine ⟨_, (p.move hx).delta_im, ?_⟩
  filter_upwards [e,p.anchor_im] with i he g
  rw [g,sub_zero] at he
  exact he.symm

lemma transverse_order : (o.Δ j s).im ≐ offset j s := by
  obtain ⟨c,hc,e⟩ := p.transverse
  exact (SameOrder.of_ev_eq e).trans
    (show c * offset j s ≐ offset j s from
      ⟨hc.qfin.qml .rfl,
       ((hc.zxRev (side_ne j)).mul .rfl).qto (.of_forall (one_mul _))⟩)

lemma longitudinal : (o.Δ j s).re + side j * gap h ≲ offset j s :=
  (p.D_re.shift (.const _) p.near
    (fun _ hx => ((p.move hx).deltaZ hx.zxCis).zxRe.qfin)).qto
      (p.anchor_re.mono fun e => by rw [e]; rarith)

lemma lower : offset j s ≲ ‖o.Δ j s‖ :=
  p.transverse_order.2.trans Bound.rfl.zxIm

lemma space : gap h ≲ ‖o.Δ j s‖ :=
  (((p.longitudinal.trans p.lower).sub Bound.rfl.zxRe).const_mul (side j)).qto
    (.of_forall (by
      intro; rw [add_sub_cancel_left, ← mul_assoc, ← sq, side_sq,one_mul]))

lemma upper {r : Hy ℝ} (hg : gap h ≲ r) (hs : offset j s ≲ r) :
    ‖o.Δ j s‖ ≲ r :=
  parts_bound
    (((p.longitudinal.trans hs).sub (hg.const_mul (side j))).qto
      (.of_forall (add_sub_cancel_right ..)))
    (p.transverse_order.1.trans hs)

lemma center : o.Δ j s ⇝₀ 0 :=
  ((p.z p.angle).sub (p.locations.apply j).zxCast).qto (by rw [edge_cis,sub_self])

lemma N : o.N j s ⇝₀ 0 :=
  (p.center.zxDot p.center).qto (by simp [dot])

lemma Npos : Ev (0 < o.N j s) := p.active.mono fun a => a.N_pos ..

lemma Nne : Ev (o.N j s ≠ 0) := p.Npos.mono fun g => g.ne'

omit p in
lemma N_bound {r : Hy ℝ} (hr : ‖o.Δ j s‖ ≲ r) :
    o.N j s ≲ r^2 := (hr.pow 2).qto (.of_forall (o.N_eq ..).symm)

lemma charge : o.mass j ⇝₀ 0 :=
  ((p.power j).trans_strict p.gap_zero.qsmall).qzero

lemma force_bound : ‖o.g s‖ ≲ 1 := by
  have r := ((p.power j).trans p.space).qratio
  have spike : ‖(o.world.power j : ℂ) * (o.world.den j (o.X s).z)⁻¹‖ ≲ 1 :=
    r.abs.qto (.of_forall (by intro; simp [Request.den_eq, div_eq_mul_inv]))
  exact (p.remote.norm.qfin.zxSum spike).qto
    (.of_forall (congrArg _ (o.world.cut_field _ j).symm))

lemma spin : ‖o.ν s‖ ≲ 1 := by
  obtain ⟨_,hg⟩ := p.force_bound.zxLimit
  exact (p.ell.tends.zxCast.mul ((Near.const I).mul hg)).norm.qfin

lemma recoil : ∃ R B, o.r s ⇝₀ R ∧ o.b s ⇝₀ B := by
  obtain ⟨_,hg⟩ := p.force_bound.zxLimit
  have st := p.normal.mul hg.zxStar
  exact ⟨_,_,
    ((p.ell.tends.mul st.zxIm).div (p.m p.angle).tends one_ne_zero).congr
      (.of_forall (o.r_expr s).symm),
    ((((Near.const 2).mul p.ell.tends).mul st.zxRe).div (p.m p.angle).tends one_ne_zero).congr
      (.of_forall (o.b_expr s).symm)⟩

lemma accel : (o.par.flow (o.X s)).pu ≲ 1 := by
  obtain ⟨_,_,r,b⟩ := p.recoil
  have q := ((((Near.const 2).mul (r.pow 2)).add
    ((b.pow 2).div (.const 2) (by norm_num)))).congr
      (p.active.mono fun a => (a.q_eq s).symm)
  have w := (((Near.const 2).mul r).mul (p.pu p.angle).tends).sub (q.mul (p.u p.angle).tends)
  exact (w.add (((Near.const 2).mul ((p.m p.angle).tends.pow 2)).div
    ((p.u p.angle).tends.pow 3) (by simp))).qfin

lemma u_velocity : (o.X s).pu ≲ offset j s := by
  have d : Derived (fun v => (o.X v).pu) (fun v => (o.par.flow (o.X v)).pu) :=
    p.active.mono fun a v => (a.motion v).pu.deriv
  exact d.anchor p.near (p.active.mono fun a => a.edgeAxis j 2) (fun _ hx => (p.move hx).accel)

lemma normal_im : (o.X s).n.im ≲ offset j s := by
  have d : Derived (fun v => (o.X v).n.im) (fun v => (o.ν v).im) :=
    p.active.mono fun a v => (a.tan_n v).im.deriv
  exact d.anchor p.near (p.active.mono fun a => a.edgeAxis j 1)
    (fun _ hx => (p.move hx).spin.zxIm)

lemma delta_re : (o.δ s).re ≲ offset j s :=
  (p.ell.tends.qfin.qml p.normal_im).neg.qto (.of_forall (by intro; simp [Request.δ]))

lemma tangent_contact : (o.Δ j s).re + side j * gap h ≲ offset j s ^ 2 := by
  obtain ⟨x,hx,i,e⟩ := p.D_re.between (.const _) p.near
  exact ((((p.move hx).delta_re.trans (between_rate i)).mul (.refl (s-edge j)))).congr
    (by filter_upwards [e,p.anchor_re] with k he g; rw [he,g]; rarith)
    (.of_forall (sq _).symm)

/-! ## Regularity at the edge with local satellite removed -/

lemma slope : ‖o.regS j s‖ ≲ 1 := by
  obtain ⟨_,hc,-,hw⟩ := (p.edge_regular j).limits
  exact ((hw.prodMk (p.z p.angle)).map_nhds (World.slope_cd hc).continuousAt).norm.qfin

lemma imaginary_bound (f : World → ℂ → ℂ)
    (sym : ∀ w z, f w (conj z) = conj (f w z))
    (cd : ∀ {w : World} {z}, w.Clear z →
      ContDiffAt ℝ 1 (fun y : World × ℂ => f y.1 y.2) (w,z)) :
    (f (o.world.cut j) (o.X s).z).im ≲ offset j s := by
  obtain ⟨_,hc,-,hw⟩ := (p.edge_regular j).limits
  have hz := p.z p.angle
  have hz' := hz.zxStar.qto (show conj (cis (edge j)) = cis (edge j) by simp [edge_cis])
  have k : Close (offset j s) (o.X s).z (conj (o.X s).z) :=
    Close.complex (Close.of_eq (.of_forall (Complex.conj_re _).symm)) (Close.real
      ((p.transverse_order.1.const_mul 2).qto
        (.of_forall (by intro; rw [Request.Δ,Complex.sub_im,Complex.ofReal_im,Complex.conj_im]; rarith))))
  have g := ((Close.refl _).pair k).push (hw.prodMk hz) (hw.prodMk hz') (cd hc)
  exact (g.bound.zxIm.const_mul (1/2)).qto
    (.of_forall (by intro; rw [sym, Complex.sub_im,Complex.conj_im]; rarith))

lemma shear : dot (o.regS j s) (o.δ s) ≲ offset j s :=
  (p.slope.zxRe.qml p.delta_re).add
    ((p.imaginary_bound _ World.slope_conj World.slope_cd).qmr p.delta_im.qfin)

lemma regular_stress : (o.stress (o.world.cut j) s).im ≲ offset j s := by
  have g : (o.regG j s).im ≲ offset j s :=
    p.imaginary_bound _ World.field_conj World.field_joint_cd
  exact ((p.normal_im.qmr p.remote_re.qfin).sub (p.normal_re.qfin.qml g)).qto
    (.of_forall (by
      intro
      unfold Request.stress Request.regG
      rw [Complex.mul_im,Complex.conj_im,Complex.conj_re]; rarith))

lemma regular_H : o.H (o.world.cut j) s / t ⇝₀ -(18/7)*side j :=
  ((p.edge_regular j).H p.angle).zero.qto (by rw [edge_cos]; rarith)

lemma regular_deriv : deriv (o.H (o.world.cut j)) s ≲ 1 := by
  obtain ⟨_,_,hr,-⟩ := p.recoil
  have mr := (p.m p.angle).tends
  have u := (p.u p.angle).tends
  have R : o.Rdot s ≲ 1 :=
    (((mr.pow 3).div ((p.ell.tends.pow 2).mul (u.pow 4)) (by simp)).mul
      (((p.v p.angle).tends.mul (((Near.const 6).mul hr).sub
        (((Near.const 4).mul (p.pu p.angle).tends).div u one_ne_zero))).add
        (p.pv p.angle).tends)).qfin
  obtain ⟨_,hs⟩ := p.slope.zxLimit
  have k := (p.normal.mul (hs.mul (p.deltaZ p.angle).zxStar).zxStar).zxRe.qfin
  exact (((p.spin.zxDot p.remote.norm.qfin).add k).sub R).qto
    (p.active.mono fun a => (a.tan_H s _ (a.cutOK j s)).deriv.deriv.symm)

end Edge

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Near.zxTimes {x y : Hy ℝ} (h : x ⇝₀ 0) (g : y ≲ 1) :
    x*y ⇝₀ 0 := by
  have k := h.qsmall.mul_bound g (.of_forall one_ne_zero)
  exact (k.trans_bound (.of_ev_eq (.of_forall (one_mul _)))).qzero

lemma offset_ne (h : Ev (s ≠ edge j)) : Ev (offset j s ≠ 0) :=
  h.mono fun e => sub_ne_zero.mpr e

/-! ## Quadratic departure -/

namespace Edge
variable (p : Edge o t h j s)
include p

lemma cross (hne : Ev (offset j s ≠ 0)) : o.cross j s / offset j s ⇝₀ 1 := by
  obtain ⟨c,hc,e⟩ := p.transverse
  have zero := p.center.zxRe.zxTimes p.normal_im.qratio
  refine (((p.normal_re.mul hc).sub zero).qto ?_).congr ?_
  · rw [sub_zero,← sq,side_sq]
  · filter_upwards [hne,e] with i hi g
    unfold Request.cross dot
    rw [g,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im]
    field_simp
    rarith

lemma area_rate (hne : Ev (offset j s ≠ 0)) : o.dN j s / offset j s ⇝₀ 2 :=
  (((Near.const 2).mul p.ell.tends).mul (p.cross hne)).zxEq (by simp)
    (by intro; exact (mul_div_assoc ..).symm)

lemma quad (hne : Ev (offset j s ≠ 0)) :
    deriv (o.G j) s / offset j s ⇝₀ 2*side j := by
  have d := (((p.area_rate hne).mul p.remote_re).add
    (p.N.zxTimes p.shear.qratio)).add (p.charge.zxTimes p.delta_re.qratio)
  refine (d.qto (by simp)).congr ?_
  filter_upwards [p.active] with i a
  rw [(a.dG j s).deriv]
  simp only [div_eq_mul_inv]
  rarith

lemma departing (hne : Ev (s ≠ edge j)) : Ev (0 < side j * o.axisForce s) := by
  have d : Derived (o.G j) (deriv (o.G j)) :=
    p.active.mono fun a v => (a.dG j v).differentiableAt.hasDerivAt
  obtain ⟨x,hx,ix,e⟩ := d.mvt (.const _) p.near hne
  have ne : Ev (offset j x ≠ 0) :=
    offset_ne (ix.mono fun h => h.elim (fun g => g.1.ne') (fun g => g.2.ne))
  have k := ((Near.const (side j)).mul ((p.move hx).quad ne)).ev_pos
    (by rarith [side_sq j])
  filter_upwards [k,ix,e,ne,p.tuned j,p.Npos] with i hk hi he hn ht hN
  have ht' : o.G j (edge j) = 0 := by rw [Request.G,Request.axisForce,ht,mul_zero]
  rw [ht',sub_zero] at he
  have g : 0 < offset j x * (s-edge j) :=
    hi.elim
      (fun h => mul_pos (sub_pos.mpr h.1) (sub_pos.mpr (h.1.trans h.2)))
      (fun h => mul_pos_of_neg_of_neg (sub_neg.mpr h.2) (sub_neg.mpr (h.1.trans h.2)))
  apply pos_of_mul_pos_right _ hN.le
  rw [mul_left_comm, ← Request.G, he]
  have m := mul_pos hk g
  rw [mul_assoc, ← mul_assoc (_ / _),div_mul_cancel₀ _ hn] at m
  exact m
end Edge

lemma Spiked.quadratic (p : Spiked o t h) :
    Ev (0 < deriv (deriv o.axisForce) 0) := by
  obtain ⟨U,hU,g⟩ := exists_set_of_near (l := 𝓝[≠] (0:ℝ))
    (fun x => 1 < deriv (o.G 0) x / x) (by
      intro x hx
      have k : Edge o t h 0 x := ⟨p,hx.of_within⟩
      have l := k.quad (offset_ne hx.mem_of_within)
      have m : deriv (o.G 0) x / x ⇝₀ 2 :=
        l.zxEq (mul_one _) (by
          intro; rw [show offset 0 x = x from sub_zero _])
      exact (Near.const _).ev_lt m (by norm_num))
  filter_upwards [p.active,p.tuned 0,g] with i a ht gi
  exact a.quadratic ht (eventually_of_mem hU fun _ hx => gi _ hx)

/-! ## The fast region

We use overlapping zones (in big-O terms):

* inner : offset ≲ h¹⁰ (includes the core on the gap scale h¹⁶ as
  well as an overlap with the outer zone);
* outer : h¹² ≲ offset.

In the inner zone we estimate the sign of the push and see a
dominant term in the odd stresses. In the outer zone the satellite
has negligible effect at scale t.
-/

lemma Tiny.power_ne (hh : Tiny h) (n : ℕ) : Ev (h^n ≠ 0) :=
  hh.ne.mono fun e => pow_ne_zero _ e

structure InnerEdge (o : Hy Request) (t h : Hy ℝ) (j : Fin 2) (s : Hy ℝ)
    : Prop extends Edge o t h j s where
  core : offset j s ≲ h^10

namespace InnerEdge
variable (p : InnerEdge o t h j s)
include p

lemma N_small : o.N j s ≺ gap h := by
  have d := p.upper (p.seed.lower (by decide)).bound p.core
  refine (Edge.N_bound d).trans_strict ?_
  exact (p.seed.lower (show 16 < 20 by decide)).qtoL
    (.of_forall (pow_mul h 10 2))

lemma thin_sq : offset j s * offset j s ≺ gap h :=
  (p.core.mul p.core).trans_strict
    ((p.seed.lower (show 16 < 20 by decide)).qtoL (.of_forall (pow_add h 10 10)))

lemma push : o.push j s / gap h ⇝₀ -1 := by
  have a := (p.tangent_contact.trans_strict (p.thin_sq.qtoL
    (.of_forall (sq _).symm))).qratio
  have b := ((p.normal_im.mul p.transverse_order.1).trans_strict p.thin_sq).qratio
  refine ((((p.normal_re.mul (a.sub (.const (side j)))).add b)).qto ?_).congr ?_
  · rarith [side_sq j]
  · filter_upwards [p.gap_ne] with i hi
    unfold Request.push dot
    field_simp
    rarith

lemma drop : Ev ((o.mass j / o.N j s) * o.push j s < 0) := by
  have a : o.mass j / gap h ⇝₀ 1 := p.masses j
  filter_upwards [a.ev_pos zero_lt_one,
      p.push.ev_lt (.const 0) (by norm_num),p.Npos,p.positive_gap] with i m g n d
  exact mul_neg_of_pos_of_neg (div_pos ((div_pos_iff_of_pos_right d).mp m) n)
    (by simpa using (div_lt_iff₀ d).mp g)

lemma r_dominant (ne : Ev (offset j s ≠ 0)) :
    (o.N j s / gap h) * (o.r s / offset j s) ⇝₀ -1 := by
  have a : o.mass j / gap h ⇝₀ 1 := p.masses j
  have z := p.N_small.qratio.zxTimes p.regular_stress.qratio
  refine ((((p.ell.tends.mul (z.sub (a.mul (p.cross ne)))).div
    (p.m p.angle).tends one_ne_zero)).qto (by norm_num)).congr ?_
  filter_upwards [p.Nne] with i hi
  rw [Request.r_expr,o.jump_im j]
  simp only [div_eq_mul_inv]
  rarith [mul_inv_cancel₀ hi * (o.ell * o.mass j * (gap h)⁻¹ *
    o.cross j s * (offset j s)⁻¹ * (o.X s).m⁻¹)]

lemma width_trend (ne : Ev (offset j s ≠ 0)) :
    Ev (0 < ((o.X s).pu / (o.X s).u - 2*o.r s) / offset j s) := by
  have z := (p.N_small.qratio.zxTimes p.u_velocity.qratio).div
    (p.u p.angle).tends one_ne_zero
  have k := (z.sub ((Near.const 2).mul (p.r_dominant ne))).ev_pos (by norm_num)
  filter_upwards [k,p.Npos,p.positive_gap] with i hk n d
  apply pos_of_mul_pos_right _ (div_pos n d).le
  rw [sub_div,mul_sub,mul_div_assoc,mul_left_comm _ (2:ℝ)]
  simpa only [← mul_div_assoc, div_right_comm _ (o.X s).u] using hk

lemma r_signs :
    Ev ((s ≤ edge j → 0 ≤ o.r s) ∧ ((edge j:ℝ) ≤ s → o.r s ≤ 0)) := by
  by_cases e : Ev (s = edge j)
  · filter_upwards [p.active,e] with i a g
    simp [g,a.r_edge]
  have ne := ev_not.mpr e
  have k := (p.r_dominant (offset_ne ne)).ev_lt (.const 0) (by norm_num)
  filter_upwards [k,p.Npos,p.positive_gap] with i hk n d
  have z : o.r s / (s-edge j) < 0 := neg_of_mul_neg_right hk (div_pos n d).le
  rcases div_neg_iff.mp z with g | g
  · exact ⟨fun _ => g.1.le,fun h => False.elim (not_le.mpr (sub_neg.mp g.2) h)⟩
  · exact ⟨fun h => False.elim (not_le.mpr (sub_pos.mp g.2) h), fun _ => g.1.le⟩

lemma pressure : Pressure o s (edge j) := by
  obtain ⟨R,B,hr,hb⟩ := p.recoil
  refine ⟨R,B,hr,hb,?_,fun hs => (Near.const _).le hr (hs.mp p.r_signs.left),
    fun hs => hr.le (.const _) (hs.mp p.r_signs.right)⟩
  apply hb.le (((((Near.const 2).mul p.ell.tends).mul
    ((p.edge_regular j).stress_re p.angle).tends).div
      (p.m p.angle).tends one_ne_zero).qto (by norm_num))
  filter_upwards [p.drop,p.active] with i hd a
  rw [Request.b_expr,o.jump_re j]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_of_nonpos_right hd.le) (mul_nonneg (by norm_num) a.ell.le)) (a.ok s).m.le

end InnerEdge

structure OuterEdge (o : Hy Request) (t h : Hy ℝ) (j : Fin 2) (s : Hy ℝ)
    : Prop extends Edge o t h j s where
  skirt : h^12 ≲ offset j s

namespace OuterEdge
variable (p : OuterEdge o t h j s)
include p

lemma tail {x : Hy ℝ} (hx : x ≲ ‖o.Δ j s‖) :
    o.mass j / o.N j s * x ≺ t := by
  have g : o.mass j ≲ h^4 * ‖o.Δ j s‖ :=
    (p.power j).trans (((Bound.refl (h^4)).mul (p.skirt.trans p.lower)).qto
      (.of_forall (pow_add h 4 12).symm))
  have d : o.mass j / o.N j s * x ≲ h^4 := by
    apply Bound.zxCancel _ p.Nne
    exact (g.mul hx).congr (p.Nne.mono fun e => by field_simp)
      (.of_forall (by intro; rw [Request.N_eq]; rarith))
  exact d.trans_strict ((p.seed.less (by decide)).trans p.small)

lemma real_jump : o.mass j / o.N j s * o.push j s ≺ t :=
  p.tail (p.normal.norm.qfin.zxDot .rfl)

lemma imag_jump : o.mass j / o.N j s * o.cross j s ≺ t :=
  p.tail (((Near.const I).mul p.normal).norm.qfin.zxDot .rfl)

lemma H : o.H o.world s / t ⇝₀ -(18/7)*side j :=
  (p.regular_H.add p.real_jump.qratio).zxEq (add_zero _)
    (by intro; rw [← add_div, ← Request.jump_H])

lemma pressure : Pressure o s (edge j) := by
  have tiny := (Near.of_within p.tiny).qsmall
  have sr := ((p.edge_regular j).stress_re p.angle).tends.add (p.real_jump.trans tiny).qzero
  have si := ((p.edge_regular j).stress_im p.angle).tends.sub (p.imag_jump.trans tiny).qzero
  have hm := (p.m p.angle).tends
  refine ⟨0,2, ?_, ?_, le_rfl, fun _ => le_rfl, fun _ => le_rfl⟩
  · exact ((p.ell.tends.mul si).div hm one_ne_zero).zxEq (by simp)
      (by intro; rw [← Request.jump_im, ← Request.r_expr])
  · exact ((((Near.const 2).mul p.ell.tends).mul sr).div hm one_ne_zero).zxEq (by simp)
      (by intro; rw [← Request.jump_re, ← Request.b_expr])

end OuterEdge

lemma Edge.inner (p : Edge o t h j s) (g : offset j s ≲ h^12) :
    InnerEdge o t h j s :=
  ⟨p, g.trans (p.seed.lower (by decide)).bound⟩

lemma Edge.pressure (p : Edge o t h j s) : Pressure o s (edge j) :=
  (bound_total (offset j s) (h^12)).elim (fun g => (p.inner g).pressure)
    (fun g => OuterEdge.pressure ⟨p,g⟩)

lemma Spiked.pressure (p : Spiked o t h) : EdgePressure o :=
  fun _ hs => Edge.pressure ⟨p,hs⟩

/-! ## Critical points at the edge -/

structure EdgeCritical (o : Hy Request) (t h : Hy ℝ) (j : Fin 2) (s : Hy ℝ)
    : Prop extends Edge o t h j s where
  critical : Ev (o.H o.world s = 0)

namespace EdgeCritical
variable (p : EdgeCritical o t h j s)
include p

lemma layer : offset j s ≺ h^12 := by
  intro no
  have g := (OuterEdge.H ⟨p.toEdge,no⟩).eq_of_const
    (b := 0) (p.critical.mono fun e => by rw [e, zero_div])
  exact (mul_ne_zero (by norm_num) (side_ne j)) g

lemma zone : InnerEdge o t h j s := p.inner p.layer.bound

lemma left : side j = -1 := by
  have g : 0 ≤ -(18/7)*side j := by
    apply (Near.const 0).le p.regular_H
    filter_upwards [p.zone.drop,p.critical,p.positive] with i d c ht
    rw [o.jump_H j] at c
    exact div_nonneg (by rarith [d,c]) ht.le
  rcases sq_eq_one_iff.mp (side_sq j) with e | e
  · rw [e] at g; norm_num at g
  · exact e

lemma away : gap h ≺ offset j s := by
  intro no
  have a : o.mass j / gap h ⇝₀ 1 := p.masses j
  have d := (Edge.N_bound (p.upper .rfl no)).qratio
  have hr := ((p.edge_regular j).H p.angle).tends
  have z := (hr.zxTimes d).add (a.mul p.zone.push)
  have e : 0+1*(-1) = (0:ℝ) := by
    apply z.eq_of_const
    filter_upwards [p.gap_ne,p.active,p.critical] with i g k c
    field_simp
    have m := k.H_form j s
    rw [c] at m
    rarith [m]
  norm_num at e

lemma flux :
    o.N j s * deriv (o.H o.world) s / (t * offset j s) ⇝₀ 36/7 := by
  have d := p.upper p.away.bound .rfl
  have lo := p.layer.trans ((p.seed.less (by decide)).trans p.small)
  have sq : offset j s ^ 2 ≺ t * offset j s :=
    (lo.mul_bound .rfl p.away.nz).qtoL (.of_forall (sq _).symm)
  have z := (((Edge.N_bound d).qmr p.regular_deriv).trans_strict sq).qratio
  have a : o.mass j ≺ t := (p.power j).trans_strict p.gap_small
  have w := (a.mul_bound (p.spin.zxDot d) p.away.nz).qratio
  refine (((((p.area_rate p.away.nz).mul p.regular_H).add z).add w).qto ?_).congr ?_
  · rw [p.left]; norm_num
  filter_upwards [p.active,p.critical] with i k c
  rw [k.Hd j c,div_mul_div_comm,mul_comm (offset j s) t,← add_div,← add_div]

lemma slope : Ev (0 < deriv (o.H o.world) s / offset j s) := by
  filter_upwards [p.flux.ev_pos (by norm_num),p.positive,p.Npos] with i g ht n
  rw [← div_mul_div_comm] at g
  exact pos_of_mul_pos_right g (div_pos n ht).le

end EdgeCritical

end

/-!
# Checking the tests

Finish the open tests by analyzing the curve of width data d,D,E.
Also verify the axis geometry of the tuned orbit.
-/

open Glide

/-! ## The d,D,E curve -/

namespace Request

abbrev d (o : Request) := o.model.d
abbrev D (o : Request) := o.model.D
abbrev E (o : Request) := o.model.E

def factor (o : Request) (s : ℝ) := 2*r₀*o.ell^2 * (o.X s).u / (o.X s).m^2

namespace Active
variable {o : Request} (a : o.Active)
include a

lemma d_state (s : ℝ) : r₀ * o.d s = (o.X s).v / (o.X s).u := by
  have := (a.M_pos s).ne'
  have := r₀_pos.ne'
  change r₀ * (o.ξ s / o.ρ s) = _
  unfold ξ ρ
  field_simp

lemma D_state (s : ℝ) :
    o.D s / r₀ =
      ((o.X s).u*(o.X s).pv - (o.X s).v*(o.X s).pu)/(o.X s).m := by
  rw [div_eq_div_iff r₀_pos.ne' (a.ok s).m.ne', ← a.M_sq]
  change (o.ρ s * deriv o.ξ s - o.ξ s * deriv o.ρ s)*_ = _
  rw [sub_mul, sub_mul, ← a.Mξ, mul_right_comm _ (o.X s).pu]
  rarith [a.dρ s * (o.M s * o.ξ s), a.dξ s * (o.M s * o.ρ s), a.Mρ s * (o.X s).pv]

lemma E_change (s : ℝ) :
    deriv o.E s = (2*o.E s)*((o.X s).pu/(o.X s).u - 2*o.r s) := by
  have h : o.E = fun v => (r₀*o.ell*(o.X v).u/(o.X v).m)^2 := by
    funext v
    change (o.ρ v / o.A v)^2 = _
    unfold ρ A
    rw [← a.M_sq]
    have := (a.M_pos v).ne'
    field_simp
  have hm := (a.ok s).m.ne'
  have hu := (a.ok s).u.ne'
  rw [h, ((((a.tan_u s).lmul _).div (a.tan_m s) hm).sq).deriv.deriv]
  field_simp

lemma E_pos (s : ℝ) : 0 < o.E s :=
  pow_pos (div_pos (a.ρ_pos s) (a.A_pos s)) _

lemma factor_pos (s : ℝ) : 0 < o.factor s := by
  have hu := (a.ok s).u
  have hm := (a.ok s).m
  have hl := a.ell
  have hr := r₀_pos
  unfold factor
  positivity

lemma changeD (hc : o.model.Calculus) (s : ℝ) :
    deriv o.D s = o.factor s * o.H o.world s := by
  have hm := (a.M_pos s).ne'
  have hu := (a.ok s).u.ne'
  have hl := a.ell.ne'
  have hr := r₀_pos.ne'
  have d : o.d s = ((o.X s).v/(o.X s).u)/r₀ := by
    rw [← a.d_state,mul_div_cancel_left₀ _ hr]
  have f : o.model.f s = o.ell * o.b s / o.M s := by
    rw [← a.f_M,mul_div_cancel_left₀ _ hm]
  rw [show o.D = o.model.D from rfl, hc.D_deriv]
  change o.ρ s * _ - o.d s / o.ρ s ^ 2 = _
  rw [d,f, b_expr]
  unfold ρ factor H R
  rw [← a.M_sq]
  field_simp
  rw [r₀_four]
  rarith

lemma H_zero (hc : o.model.Calculus) {s : ℝ} (h : deriv o.D s = 0) : o.H o.world s = 0 := by
  rw [a.changeD hc] at h
  exact (mul_eq_zero.mp h).resolve_left (a.factor_pos s).ne'

lemma critical_slope (hc : o.model.Calculus) {s : ℝ} (h : o.H o.world s = 0) :
    deriv (deriv o.D) s = o.factor s * deriv (o.H o.world) s := by
  rw [funext (a.changeD hc)]
  have g := (((a.tan_u s).lmul (2*r₀*o.ell^2)).div (a.tan_m s).sq
    (pow_ne_zero _ (a.ok s).m.ne'))
  have k := a.tan_actual s
  exact (g.mul k).deriv.deriv.trans (by rw [k.deriv.deriv,h,mul_zero,zero_add]; rfl)

lemma D_edge (j : Fin 2) : o.D (edge j) = 0 := by
  have hu : (o.X (edge j)).pu = 0 := a.edgeAxis j 2
  have hv : (o.X (edge j)).pv = 0 := a.edgeAxis j 3
  have h := a.D_state (edge j)
  rw [hu,hv,mul_zero,mul_zero,sub_self,zero_div,div_eq_zero_iff] at h
  exact h.resolve_right r₀_pos.ne'

end Active
end Request

variable {o : Hy Request} {t h s r : Hy ℝ} {j : Fin 2} {θ : ℝ}

namespace Profile
variable (p : Profile o t)
include p

lemma longitude (hs : cis s ⇝₀ cis θ) :
    (r₀ * o.d s - 1) / t ⇝₀ 36/7 * Real.cos θ := by
  have w := ((p.v hs).div (p.u hs) one_ne_zero).congr (p.active.mono fun a => (a.d_state s).symm)
  exact (w.as_eq (by simp) (by rarith)).coeff

lemma latitude (hs : cis s ⇝₀ cis θ) :
    (o.D s / r₀) / t ⇝₀ -(36/7) * Real.sin θ := by
  have w := ((p.u hs).mul (p.pv hs)).sub ((p.v hs).mul (p.pu hs))
  have k := (w.div (p.m hs) one_ne_zero).congr (p.active.mono fun a => (a.D_state s).symm)
  exact (k.as_eq (by simp) (by rarith)).zero

lemma angle_of_width (hs : cis s ⇝₀ cis θ)
    (hd : Ev (o.d s = o.d r)) (hD : Ev (o.D s = o.D r)) : cis r ⇝₀ cis θ := by
  obtain ⟨_,hr⟩ := direction r
  have a := (p.longitude hs).eq_of_eq (p.longitude hr) (hd.mono fun e => by rw [e])
  have b := (p.latitude hs).eq_of_eq (p.latitude hr) (hD.mono fun e => by rw [e])
  exact hr.qto (Complex.ext (mul_left_cancel₀ (by norm_num) a.symm)
    (mul_left_cancel₀ (by norm_num) b.symm))

lemma sin_of_D (hs : cis s ⇝₀ cis θ) (hD : Ev (o.D s = 0)) : Real.sin θ = 0 :=
  (mul_eq_zero.mp ((p.latitude hs).eq_of_const (b := 0)
    (hD.mono fun e => by simp [e]))).resolve_left (by norm_num)

lemma A_var : Ev (∃ s t, o.A s ≠ o.A t) := by
  suffices w : ¬ Ev (o.A 0 = o.A π) from (ev_not.mpr w).mono fun e => ⟨0,π,e⟩
  intro no
  have e : Ev ((o.X 0).m = (o.X π).m) := by
    filter_upwards [no,p.active] with i g a
    rw [← a.M_sq, ← a.M_sq, (div_left_inj' a.ell.ne').mp g]
  have h := (p.m (.const (cis 0))).coeff.eq_of_eq (p.m (.const (cis π))).coeff
    (e.mono fun k => by rw [k])
  rw [Real.cos_zero,Real.cos_pi] at h
  norm_num at h

lemma factor (hs : cis s ⇝₀ cis θ) : o.factor s ⇝₀ 2*r₀ :=
  (((((Near.const _).mul (p.ell.tends.pow 2)).mul (p.u hs).tends).div
    ((p.m hs).tends.pow 2) (by simp))).qto (by simp)

variable [J.ModelTheory]

lemma data : Ev (o.Active ∧ o.model.Calculus) := p.active.and p.calculus

lemma H_zero (hc : Ev (deriv o.D s = 0)) : Ev (o.H o.world s = 0) :=
  (p.data.and hc).mono fun ⟨⟨a,c⟩,h⟩ => a.H_zero c h

lemma DerivedD : Derived o.D (deriv o.D) :=
  p.calculus.mono fun c x => (c.D_smooth.differentiable (by simp) x).hasDerivAt

lemma DerivedE : Derived o.E (deriv o.E) :=
  p.calculus.mono fun c x => (c.E.smooth.differentiable (by simp) x).hasDerivAt

lemma Derived_d : Derived o.d (fun x => o.D x / o.ρ x ^ 2) :=
  p.calculus.mono fun c x => by
    change HasDerivAt o.model.d (o.model.D x / o.model.ρ x ^ 2) x
    rw [← c.d_deriv]
    exact (c.d.smooth.differentiable (by simp) x).hasDerivAt

end Profile

lemma Derived.rolle {f g : Hy (ℝ → ℝ)} (d : Derived f g) (hs : s ⇝₀ θ) (hr : r ⇝₀ θ)
    (ne : Ev (s ≠ r)) (e : Ev (f s = f r)) :
    ∃ x : Hy ℝ, x ⇝₀ θ ∧ Ev (Inside x s r) ∧ Ev (g x = 0) := by
  obtain ⟨x,hx,ix,k⟩ := d.mvt hs hr (ne.mono fun h => h.symm)
  refine ⟨x,hx,ix,?_⟩
  filter_upwards [ne,e,k] with i hi he hk
  rw [he,sub_self] at hk
  exact (mul_eq_zero.mp hk.symm).resolve_right (sub_ne_zero.mpr hi.symm)

/-! ## Morse condition -/

private lemma rising {f : ℝ → ℝ} (df : Differentiable ℝ f)
    {a b : ℝ} (hab : a < b) (ha : f a = 0) (hb : f b = 0)
    (pos : ∀ x ∈ Icc a b, f x = 0 → 0 < deriv f x) : False := by
  have sign (x : ℝ) (hx : x ∈ Icc a b) (z : f x = 0) :
      ∀ᶠ y in 𝓝[≠] x, 0 < f y / (y-x) := by
    simpa [slope_def_field,z] using (df x).hasDerivAt.tendsto_slope.eventually
      (lt_mem_nhds (pos x hx z))
  have k : Icc a b ⊆ {x | 0 ≤ f x} := by
    apply ((isClosed_le continuous_const df.continuous).inter
      isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin ha.ge
    rintro x ⟨(hx : 0 ≤ f x),lo,hi⟩
    rcases lt_or_eq_of_le hx with g | e
    · exact nhdsWithin_le_nhds ((df x).continuousAt (Ici_mem_nhds g))
    filter_upwards [nhdsGT_le_nhdsNE x (sign x ⟨lo,hi.le⟩ e.symm),
      self_mem_nhdsWithin] with y g h
    exact ((div_pos_iff_of_pos_right (sub_pos.mpr h)).mp g).le
  have t : ∀ᶠ y in 𝓝[<] b, False := by
    filter_upwards [nhdsLT_le_nhdsNE b (sign b ⟨hab.le,le_rfl⟩ hb),
      Ioo_mem_nhdsLT hab] with y g h
    exact g.not_ge (div_nonpos_of_nonneg_of_nonpos (k ⟨h.1.le,h.2.le⟩) (sub_nonpos.mpr h.2.le))
  exact t.exists.choose_spec

private lemma stationary_ne {f : ℝ → ℝ} (df : ContDiff ℝ 7 f)
    {e s : ℝ} (ne : s ≠ e) (c : deriv f s = 0)
    (rise : ∀ x ∈ uIcc e s, deriv f x = 0 → 0 < deriv (deriv f) x / (x-e)) :
    f s ≠ f e := by
  intro he
  obtain ⟨v,hv,hg⟩ := mvt (fun x => (df.differentiable (by simp) x).hasDerivAt) ne
  rw [he, sub_self] at hg
  have c' := (mul_eq_zero.mp hg.symm).resolve_right (sub_ne_zero.mpr ne)
  let g := fun x => (x-e)*deriv f x
  have d : Differentiable ℝ (deriv f) :=
    (df.deriv' (n := 6)).differentiable (by simp)
  have dg : Differentiable ℝ g := (differentiable_id.sub_const e).mul d
  have p {x} (hx : x ∈ uIcc e s) (hn : x ≠ e) (z : g x = 0) : 0 < deriv g x := by
    have h := (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr hn)
    have t := (((hasDerivAt_id' x).sub_const e).mul (d x).hasDerivAt).deriv
    change deriv g x = _ at t
    rw [t,h,mul_zero,zero_add,mul_comm]
    exact mul_pos_iff.mpr (div_pos_iff.mp (rise x hx h))
  have gs : g s = 0 := by simp [g,c]
  have gv : g v = 0 := by simp [g,c']
  rcases hv with ⟨h,k⟩ | ⟨h,k⟩
  · refine rising dg k gv gs fun x hx => p ?_ (h.trans_le hx.1).ne'
    rw [uIcc_of_le (h.trans k).le]
    exact ⟨h.le.trans hx.1,hx.2⟩
  · refine rising dg h gs gv fun x hx => p ?_ (hx.2.trans_lt k).ne
    rw [uIcc_of_ge (h.trans k).le]
    exact ⟨hx.1,hx.2.trans k.le⟩

section
variable [J.ModelTheory]

lemma Edge.critical (p : Edge o t h j s) (hc : Ev (deriv o.D s = 0)) :
    EdgeCritical o t h j s := ⟨p,p.H_zero hc⟩

lemma Edge.crossing (p : Edge o t h j s) (hc : Ev (deriv o.D s = 0)) :
    Ev (0 < deriv (deriv o.D) s / (s-edge j)) := by
  have w := p.critical hc
  filter_upwards [p.active,p.calculus,w.slope,w.critical] with i a c g e
  rw [a.critical_slope c e,mul_div_assoc]
  exact mul_pos (a.factor_pos s) g

lemma Edge.morse (p : Edge o t h j s) (hc : Ev (deriv o.D s = 0)) :
    Ev (deriv (deriv o.D) s ≠ 0 ∧ o.D s ≠ 0) := by
  have rise : Ev (∀ x ∈ uIcc (edge j:ℝ) s, deriv o.D x = 0 →
      0 < deriv (deriv o.D) x / (x-edge j)) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx => ev_imp.mpr
      (p.move (between_near (.const _) p.near hx)).crossing
  filter_upwards [rise,p.crossing hc,p.active,p.calculus,hc,(p.critical hc).away.nz]
    with i k g a c z d
  refine ⟨fun e => g.ne (by rw [e,zero_div]), ?_⟩
  rw [← a.D_edge j]
  exact stationary_ne c.D_smooth (sub_ne_zero.mp d) z k

lemma Outlook.nonedge (p : Outlook o t o.world θ)
    (hs : cis s ⇝₀ cis θ) (hc : Ev (deriv o.D s = 0)) : Real.sin θ ≠ 0 := by
  have k := (p.H hs).zero.eq_of_const (b := 0)
    ((p.H_zero hc).mono fun e => by rw [e,zero_div])
  have z := (mul_eq_zero.mp k).resolve_left (by norm_num)
  intro no
  have := Real.sin_sq_add_cos_sq θ
  rw [no,z] at this
  norm_num at this

lemma Outlook.morse (p : Outlook o t o.world θ)
    (hs : cis s ⇝₀ cis θ) (hc : Ev (deriv o.D s = 0)) :
    Ev (deriv (deriv o.D) s ≠ 0 ∧ o.D s ≠ 0) := by
  have ne := p.nonedge hs hc
  have g := (p.crossing hs).ev_ne (.const 0) (mul_ne_zero (by norm_num) ne)
  refine ev_and.mpr ⟨?_, ev_not.mpr (fun no => ne (p.sin_of_D hs no))⟩
  filter_upwards [p.active,p.calculus,p.H_zero hc,g] with i a c z h
  rw [a.critical_slope c z]
  exact mul_ne_zero (a.factor_pos s).ne' (fun e => h (by rw [e,zero_div]))

end

lemma Example.sector (p : Example o t) (s : Hy ℝ) :
    (∃ θ, cis s ⇝₀ cis θ ∧ Outlook o t o.world θ) ∨
      (∃ (j : Fin 2) (h : Hy ℝ), cis s ⇝₀ cis (edge j) ∧ Spiked o t h) := by
  obtain ⟨θ,hθ⟩ := direction s
  rcases p.cases with hb | ⟨h,hl⟩
  · exact .inl ⟨θ,hθ,hb.regular p.toProfile θ⟩
  by_cases he : Real.sin θ = 0
  · obtain ⟨j,hj⟩ := edge_class he
    exact .inr ⟨j,h,hθ.qto hj.cisEq,p.toProfile,hl⟩
  exact .inl ⟨θ,hθ,p.regular he⟩

lemma Example.morse [J.ModelTheory] (p : Example o t) :
    Ev (∀ s, deriv o.D s = 0 → deriv (deriv o.D) s ≠ 0 ∧ o.D s ≠ 0) := by
  refine ev_forall.mpr fun s => ev_imp.mpr fun g => ?_
  rcases p.sector s with ⟨θ,hs,h⟩ | ⟨j,h,hs,hp⟩
  · exact h.morse hs g
  obtain ⟨x,hx,k⟩ := translate hs
  have edge' : Edge o t h j x := ⟨hp,hx⟩
  have per : Ev (Function.Periodic o.D (2*π)) := p.calculus.mono fun c => c.D_periodic
  have z : Ev (deriv o.D x = 0) := by
    filter_upwards [g,k,per] with i e t' d
    rw [← t'.keep (periodic_deriv d),e]
  filter_upwards [k,per,edge'.morse z] with i t' d w
  rw [t'.keep (periodic_deriv (periodic_deriv d)), t'.keep d]
  exact w

/-! ## Triple condition

Two points with the same D value tending to the edge must both be
inner: they straddle a critical point, and on the outer shoulders
D / t has definite slope. We also have a bound on the inner excursion
which we absorb into the shoulder estimate.
-/

section
variable [J.ModelTheory]

lemma Edge.D_speed (p : Edge o t h j s) : deriv o.D s ≲ 1 := by
  obtain ⟨_,hg⟩ := p.force_bound.zxLimit
  have k := (((p.normal.mul hg.zxStar).zxRe).sub (p.R p.angle).tends)
  exact ((p.factor p.angle).mul k).qfin.qto
    (p.data.mono fun ⟨a,c⟩ => (a.changeD c s).symm)

lemma OuterEdge.D_speed (p : OuterEdge o t h j s) :
    deriv o.D s / t ⇝₀ 2*r₀ * (-(18/7)*side j) :=
  ((p.factor p.angle).mul p.H).congr (p.data.mono fun ⟨a,c⟩ => by
    rw [a.changeD c s,mul_div_assoc])

end

private lemma trim_exists (s e w : ℝ) (h : 0 ≤ w) :
    ∃ y ∈ uIcc e s, |y-e| ≤ w ∧
      (s = y ∨ ∀ x ∈ uIcc y s, w ≤ |x-e|) := by
  by_cases hs : |s-e| ≤ w
  · exact ⟨s,right_mem_uIcc,hs,.inl rfl⟩
  rcases lt_abs.mp (lt_of_not_ge hs) with k | k
  · have a : e ≤ e+w := by rarith [h]
    have b : e+w ≤ s := by rarith [k]
    rw [uIcc_of_le (a.trans b)]
    refine ⟨e+w, ⟨a,b⟩, by rw [add_sub_cancel_left,abs_of_nonneg h], .inr ?_⟩
    rw [uIcc_of_le b]
    exact fun _ g => (by rarith [g.1] : w ≤ _).trans (le_abs_self _)
  · have a : e-w ≤ e := by rarith [h]
    have b : s ≤ e-w := by rarith [k]
    rw [uIcc_of_ge (b.trans a)]
    refine ⟨e-w, ⟨b,a⟩, by rw [sub_sub_cancel_left,abs_neg,abs_of_nonneg h], .inr ?_⟩
    rw [uIcc_of_ge b]
    exact fun _ g => (by rarith [g.2] : w ≤ _).trans (neg_le_abs _)

namespace EdgeCritical

variable {c : Hy ℝ} (p : EdgeCritical o t h j c)
include p

lemma shoulder [J.ModelTheory] (hs : s ⇝₀ (edge j:ℝ)) :
    ∃ a : Hy ℝ, a / t ⇝₀ 2*r₀ * (18/7) ∧
      o.D s - o.D c - a*(s-c) ≲ h^12 := by
  have it : Ev (∃ y ∈ uIcc (edge j:ℝ) s, |offset j y| ≤ h^12 ∧
      (s=y ∨ ∀ x ∈ uIcc y s, h^12 ≤ |offset j x|)) :=
    .of_forall (trim_exists _ _ _ (by positivity))
  obtain ⟨y,k⟩ := ev_exists.mp it
  have hy := between_near (.const _) hs k.left
  have w : offset j y ≲ h^12 :=
    .of_abs_le (k.right.left.mono fun g => g.trans (le_abs_self _))
  have d : y-c ≲ h^12 :=
    (w.sub p.layer.bound).qto (.of_forall (sub_sub_sub_cancel_right ..))
  have small := (p.DerivedD.shift p.near hy (fun _ hx => (p.move hx).D_speed)).trans d
  have slope : ∃ a : Hy ℝ, a/t ⇝₀ 2*r₀ * (18/7) ∧
      Ev (a*(s-y) = o.D s - o.D y) := by
    rcases ev_or.mp k.right.right with he | houter
    · exact ⟨2*r₀*(18/7)*t,(Near.const _).congr
        (p.tiny.ne.mono fun n => (mul_div_cancel_right₀ _ n).symm),
        he.mono fun e => by simp [e]⟩
    obtain ⟨x,hx,ix,g⟩ := p.DerivedD.between hy hs
    have q : OuterEdge o t h j x := by
      refine ⟨p.move hx,Bound.of_abs_le ?_⟩
      filter_upwards [ix,houter] with i hi u
      rw [abs_of_nonneg (show 0 ≤ h^12 by positivity)]
      exact u _ hi
    exact ⟨_, q.D_speed.qto (by rw [p.left]; rarith), g⟩
  obtain ⟨a,ha,e⟩ := slope
  have fin := (ha.zxRate p.tiny.ne).trans (Near.of_within p.tiny).qfin
  exact ⟨a,ha,(small.sub (fin.qml d)).qto (e.mono fun g => by rarith [g])⟩

lemma into_core (hs : s ⇝₀ (edge j:ℝ))
    (g : t*(s-c) ≲ h^12) : InnerEdge o t h j s := by
  have hi := (p.seed.less (show 1 < 2 from by decide)).trans p.small
  have w : s-c ≲ h^10 := by
    refine Bound.zxCancel ?_ p.tiny.ne
    exact (g.qto (.of_forall (mul_comm ..))).trans
      (((Bound.refl (h^10)).mul hi.bound).qto (.of_forall (pow_add h 10 2).symm))
  exact ⟨p.move hs,(w.add p.zone.core).qto (.of_forall (sub_add_sub_cancel ..))⟩

lemma straddle [J.ModelTheory] (hs : s ⇝₀ (edge j:ℝ)) (hr : r ⇝₀ (edge j:ℝ))
    (ic : Ev (Inside c s r)) (hD : Ev (o.D s = o.D r)) :
    InnerEdge o t h j s := by
  obtain ⟨a,ha,wa⟩ := p.shoulder hs
  obtain ⟨b,hb,wb⟩ := p.shoulder hr
  have k : 0 < 2*r₀ * (18/7) := by have := r₀_pos; positivity
  have diff : a*(s-c)-b*(r-c) ≲ h^12 :=
    (wb.sub wa).qto (hD.mono fun e => by rw [e]; rarith)
  have ab : a*(s-c) ≲ h^12 := by
    refine (Bound.of_abs_le ?_).trans diff
    filter_upwards [ha.ev_pos k, hb.ev_pos k,p.positive,ic] with i x y z v
    have a' := (div_pos_iff_of_pos_right z).mp x
    have b' := (div_pos_iff_of_pos_right z).mp y
    rcases v with ⟨l,g⟩ | ⟨g,l⟩
    · rw [abs_of_neg (mul_neg_of_pos_of_neg a' (sub_neg.mpr l))]
      exact le_trans (by rarith [b'*g]) (neg_le_abs _)
    · rw [abs_of_pos (mul_pos a' (sub_pos.mpr l))]
      exact le_trans (by rarith [b'*g]) (le_abs_self _)
  exact p.into_core hs (((ha.zxCompare k.ne' p.tiny.ne).2.mul .rfl).trans ab)

end EdgeCritical

-- Inside the core E has no critical point except possibly at the edge.

lemma InnerEdge.E_edge (p : InnerEdge o t h j s) (g : Ev (deriv o.E s = 0)) :
    Ev (s = edge j) := by
  by_contra no
  have k := p.width_trend (offset_ne (ev_not.mpr no))
  obtain ⟨i,hi,a,e⟩ := (k.and (p.active.and g)).exists_point
  rw [a.E_change] at e
  have d := (mul_eq_zero.mp e).resolve_left (mul_pos (by norm_num) (a.E_pos _)).ne'
  rw [d,zero_div] at hi
  exact (lt_irrefl _ hi)

lemma InnerEdge.opposite [J.ModelTheory] (p : InnerEdge o t h j s)
    (q : InnerEdge o t h j r) (ne : Ev (s ≠ r)) (e : Ev (o.E s = o.E r)) :
    Ev (Inside (edge j) s r) := by
  obtain ⟨x,hx,ix,d⟩ := p.DerivedE.rolle p.near q.near ne e
  have w : r-s ≲ h^10 :=
    (q.core.sub p.core).qto (.of_forall (sub_sub_sub_cancel_right ..))
  have k := (between_rate (ix.mono fun i => i.mem)).trans w
  have u : InnerEdge o t h j x :=
    ⟨p.move hx,(k.add p.core).qto (.of_forall (sub_add_sub_cancel ..))⟩
  filter_upwards [u.E_edge d,ix] with i g m
  exact g ▸ m

lemma InnerEdge.mirror (p : InnerEdge o t h j r) :
    InnerEdge o t h j (2*edge j-r) :=
  ⟨p.move (((Near.const _).sub p.near).qto (by rarith)),
   p.core.neg.qto (.of_forall (by intro; unfold offset; rarith))⟩

lemma InnerEdge.symmetric [J.ModelTheory] (p : InnerEdge o t h j s)
    (q : InnerEdge o t h j r) (ne : Ev (s ≠ r)) (e : Ev (o.E s = o.E r)) :
    Ev (Turn s (-r) ∧ deriv o.E s ≠ 0) := by
  have v := p.opposite q ne e
  have k : Ev (o.E s = o.E (2*edge j-r)) := by
    filter_upwards [e,p.calculus] with i g c
    exact g.trans (((edge_turn j r).keep c.E.periodic).trans (c.E.even r)).symm
  have m : Ev (s = 2*edge j-r) := by
    by_contra no
    have w := p.opposite q.mirror (ev_not.mpr no) k
    obtain ⟨i,v',w'⟩ := (v.and w).exists_point
    rcases v' with ⟨a,b⟩|⟨a,b⟩ <;>
      rcases w' with ⟨c,d⟩|⟨c,d⟩ <;> rarith [a,b,c,d]
  refine ev_and.mpr ⟨m.mono fun e => by rw [e]; exact edge_turn ..,ev_not.mpr ?_⟩
  intro no
  obtain ⟨i,w,a⟩ := ((p.E_edge no).and v).exists_point
  exact a.elim (fun g => g.1.ne w) (fun g => g.2.ne' w)

structure Twin (o : Request) (s r : ℝ) : Prop where
  ne : ¬Turn s r
  d : o.d s = o.d r
  D : o.D s = o.D r
  E : o.E s = o.E r

lemma Twin.move {o : Request} {s r x y : ℝ}
    (h : Twin o s r) (u : Turn s x) (v : Turn r y) (c : o.model.Calculus) :
    Twin o x y where
  ne e := h.ne ((u.trans e).trans v.symm)
  d := (u.symm.keep c.d.periodic).trans (h.d.trans (v.keep c.d.periodic))
  D := (u.symm.keep c.D_periodic).trans (h.D.trans (v.keep c.D_periodic))
  E := (u.symm.keep c.E.periodic).trans (h.E.trans (v.keep c.E.periodic))

lemma Twin.distinct {o : Request} {s r : ℝ} (h : Twin o s r) : s ≠ r :=
  fun e => h.ne (turn_of_eq (congrArg cis e))

section
variable [J.ModelTheory]

lemma Outlook.no_twin (p : Outlook o t o.world θ)
    (hs : s ⇝₀ θ) (hr : r ⇝₀ θ) (tw : Ev (Twin o s r)) : False := by
  have ne := tw.mono fun g => g.distinct
  obtain ⟨_,hx,-,c⟩ := p.DerivedD.rolle hs hr ne (tw.mono fun g => g.D)
  obtain ⟨y,hy,-,d⟩ := p.Derived_d.rolle hs hr ne (tw.mono fun g => g.d)
  refine p.nonedge hx.zxCis c (p.sin_of_D hy.zxCis ?_)
  filter_upwards [d,p.active] with i e a
  exact (div_eq_zero_iff.mp e).resolve_right (pow_ne_zero _ (a.ρ_pos y).ne')

lemma Spiked.twin (p : Spiked o t h)
    (hs : s ⇝₀ (edge j:ℝ)) (hr : r ⇝₀ (edge j:ℝ)) (tw : Ev (Twin o s r)) :
    Ev (Turn s (-r) ∧ deriv o.E s ≠ 0) := by
  have ne := tw.mono fun g => g.distinct
  have d := tw.mono fun g => g.D
  obtain ⟨x,hx,ix,c⟩ := p.DerivedD.rolle hs hr ne d
  have v := Edge.critical ⟨p,hx⟩ c
  have k := v.straddle hr hs (ix.mono fun g => Or.symm g) (tw.mono fun g => g.D.symm)
  exact (v.straddle hs hr ix d).symmetric k ne (tw.mono fun g => g.E)

lemma Example.twin_sector (p : Example o t)
    (hs : cis s ⇝₀ cis θ) (tw : Ev (Twin o s r)) :
    ∃ x y : Hy ℝ, x ⇝₀ θ ∧ y ⇝₀ θ ∧
      Ev (Turn s x) ∧ Ev (Turn r y) ∧ Ev (Twin o x y) := by
  have hr := p.angle_of_width hs (tw.mono fun g => g.d) (tw.mono fun g => g.D)
  obtain ⟨x,hx,u⟩ := translate hs
  obtain ⟨y,hy,v⟩ := translate hr
  refine ⟨x,y,hx,hy,u,v,?_⟩
  filter_upwards [tw,u,v,p.calculus] with _ g a b c using g.move a b c

lemma Example.triple (p : Example o t) :
    Ev (∀ s r, Twin o s r → Turn s (-r) ∧ o.D s = 0 ∧ deriv o.E s ≠ 0) := by
  refine ev_forall.mpr fun s => ev_forall.mpr fun r => ev_imp.mpr fun tw => ?_
  rcases p.sector s with ⟨θ,hs,g⟩ | ⟨j,_,hs,g⟩
  · obtain ⟨_,_,hx,hy,-,-,k⟩ := p.twin_sector hs tw
    exact (g.no_twin hx hy k).elim
  obtain ⟨_,_,hx,hy,u,v,k⟩ := p.twin_sector hs tw
  filter_upwards [tw,u,v,g.twin hx hy k,p.calculus] with i w a b z c
  have e := (a.trans z.1).trans b.symm.neg
  refine ⟨e, ?_, mt (Eq.trans (a.symm.keep (periodic_deriv c.E.periodic))) z.2⟩
  have f : o.D s = -o.D r := (e.keep c.D_periodic).trans (c.D_odd r)
  rarith [w.D,f]

end

/-! ## Shapes -/

namespace Example
variable (p : Example o t)
include p

lemma pressure : EdgePressure o := by
  rcases p.cases with g | ⟨_,q⟩
  · exact fun j hs => (g.regular p.toProfile (edge j)).press hs
  · exact Spiked.pressure ⟨p.toProfile,q⟩

lemma jcond [J.ModelTheory] : Ev o.model.JCond := by
  filter_upwards [p.valid,p.signs p.pressure,p.A_var,p.morse,p.triple]
    with i v z w m g
  exact ⟨v,z.c_neg,z.κ_pos,z.Φ_gt,z.Φ_lt,w,
    fun s h => (m s h).1,fun s h => (m s h).2,
    fun s r a b c d => g s r ⟨a,b,c,d⟩,z.gMean_ne⟩

end Example

lemma tolerance : 0 < Test.tol := by unfold Test.tol; positivity

lemma tol_near {x y : Hy ℂ} {a : ℂ} (hx : x ⇝₀ a) (hy : y ⇝₀ a) :
    Ev (‖x-y‖ < Test.tol) :=
  (hx.sub hy).norm.ev_lt (.const _) (by simpa using tolerance)

lemma Bare.force (hb : Bare o) (p : Profile o t) :
    Ev (∀ s, ‖o.g s - cis s‖ < Test.tol) := by
  refine ev_forall.mpr fun s => ?_
  obtain ⟨θ,k⟩ := direction s
  exact tol_near ((hb.regular p θ).field k) k

namespace Profile
variable (p : Profile o t)
include p

lemma close : Ev (∀ s, ‖(o.X s).z - cis s‖ < Test.tol ∧
    ‖(o.X s).n - cis s‖ < Test.tol) := by
  refine ev_forall.mpr fun s => ?_
  obtain ⟨_,k⟩ := direction s
  exact (tol_near (p.z k) k).and (tol_near (p.n k) k)

lemma L : o.L ⇝₀ 1 :=
  ((p.lag_limit (.const finish)).div (.const _) Real.pi_ne_zero).qto (div_self Real.pi_ne_zero)

lemma delta : Ev (∀ s : Arc, ‖o.delta s - cis s‖ < Test.tol) := by
  refine ev_forall.mpr fun s => ?_
  obtain ⟨_,hx⟩ := exists_near_of_compactSpace s
  have hs := hx.map_nhds continuous_subtype_val.continuousAt
  have k := hs.zxCis
  have z := (((p.v k).tends.div (p.m k).tends one_ne_zero).smul (p.n k)).add
    (((hs.mul p.L).sub (p.lag_limit hx)).smul ((Near.const I).mul (p.n k)))
  exact tol_near ((z.qto (by simp)).congr
    (p.active.mono fun a => by rw [a.half_eq]; rfl)) k

end Profile

lemma Example.shape [J.ModelTheory] (p : Example o t) : Ev (Shape o) := by
  have k := (p.ell.tends.sub (.const 1)).norm.ev_lt (.const Test.tol) (by simpa using tolerance)
  filter_upwards [k,p.toProfile.close,p.delta,p.jcond,
    p.torque_test p.pressure (.inl rfl),p.torque_test p.pressure (.inr rfl)]
    with i e b d j g h
  exact ⟨e,fun s => (b s).1,fun s => (b s).2,d,j,g,h⟩

/-! ## Axis of the tuned orbit -/

structure AxisShape (o : Request) : Prop where
  arch (s : ℝ) (hs : s ∈ Ioo 0 π) : 0 < (o.X s).n.im
  fall : iteratedDeriv 4 (fun s => (o.X s).z.re) 0 < 0

namespace Request.Active

variable {o : Request} (a : o.Active)
include a

lemma n_up (s : ℝ) : Tan s (fun v => (o.X v).n.im) (o.X s).n.im (o.ell * o.axisForce s) :=
  (a.tan_n s).im.change (by simp [ν,axisForce])

lemma z_right (s : ℝ) : Tan s (fun v => (o.X v).z.re) (o.X s).z.re (-o.ell * (o.X s).n.im) :=
  (a.tan_z s).re.change (by simp [δ])

lemma fourth (s : ℝ) :
    iteratedDeriv 4 (fun v => (o.X v).z.re) s =
      -(o.ell ^ 2) * deriv (deriv o.axisForce) s := by
  have d₁ := funext fun v => (a.z_right v).deriv.deriv
  have d₂ := funext fun v => (((a.n_up v).lmul (-o.ell)).change
    (show _ = -(o.ell^2) * o.axisForce v by rarith)).deriv.deriv
  have g := a.force_reg.smooth
  have d₃ : deriv (fun v => -(o.ell^2) * o.axisForce v) = _ :=
    funext fun v => ((tan_smooth g v).lmul (-(o.ell^2))).deriv.deriv
  rw [show 4 = 1+1+1+1 from rfl, iteratedDeriv_succ,iteratedDeriv_succ,
    iteratedDeriv_succ,iteratedDeriv_one,d₁,d₂,d₃]
  exact ((tan_smooth (smooth_deriv g) s).lmul _).deriv.deriv

lemma span (h : AxisShape o) (s : ℝ) :
    (o.X s).z.re ∈ Icc (crossings o.trace 1) (crossings o.trace 0) := by
  have anti : AntitoneOn (fun u => (o.X u).z.re) (Icc 0 π) := by
    intro x hx y hy g
    rcases lt_or_eq_of_le g with l | rfl
    · obtain ⟨v,i,e⟩ := mvt (fun u => (a.z_right u).deriv) l.ne'
      have k := i.resolve_right (fun d => (d.1.trans d.2).not_ge l.le)
      have w := h.arch v ⟨hx.1.trans_lt k.1,k.2.trans_le hy.2⟩
      apply sub_nonpos.mp
      rw [e]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr a.ell.le) w.le) (sub_nonneg.mpr g)
    · exact le_rfl
  change _ ∈ Icc (o.trace finish).z.re (o.trace start).z.re
  rw [← a.half_eq, ← a.half_eq]
  revert s
  apply unfold_half
  · exact fun v => ⟨anti v.property finish.property v.property.2,
      anti start.property v.property v.property.1⟩
  · intro v g; rw [a.reflected]; exact g
  · intro v g; rw [a.flipped]; exact g

end Request.Active

lemma Edge.arch (p : Edge o t h j s) (k : Ev (0 < side j * (s-edge j))) :
    Ev (0 < (o.X s).n.im) := by
  have d : Derived (fun v => (o.X v).n.im) (fun v => o.ell * o.axisForce v) :=
    p.active.mono fun a v => (a.n_up v).deriv
  obtain ⟨x,hx,i,e⟩ := d.mvt (.const _) p.near
    (k.mono fun g w => g.ne (by rw [w,sub_self,mul_zero]))
  have z := (p.move hx).departing
    (i.mono fun r => r.elim (fun g => g.1.ne') (fun g => g.2.ne))
  filter_upwards [e,p.active,z,k] with m eq a g l
  have b : (o.X (edge j)).n.im = 0 := a.edgeAxis j 1
  rw [b,sub_zero] at eq
  rw [eq,mul_assoc]
  apply mul_pos a.ell
  have v := mul_pos g l
  rw [mul_mul_mul_comm,← sq,side_sq,one_mul] at v
  exact v

lemma Spiked.arch (p : Spiked o t h) :
    Ev (∀ s ∈ Ioo 0 π, 0 < (o.X s).n.im) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨θ,⟨g,k⟩,q⟩ := isCompact_Icc.exists_near
    (hx.mono fun i => Ioo_subset_Icc_self i)
  rcases eq_or_lt_of_le g with rfl | g
  · exact Edge.arch (j := 0) ⟨p,q⟩ (hx.mono fun i =>
      (show 0 < 1*(x-0) by rarith [i.1]))
  rcases eq_or_lt_of_le k with rfl | k
  · exact Edge.arch (j := 1) ⟨p,q⟩ (hx.mono fun i =>
      (show 0 < -1*(x-π) by rarith [i.2]))
  exact (p.n q.zxCis).zxIm.ev_pos (Real.sin_pos_of_pos_of_lt_pi g k)

lemma Spiked.axisShape (p : Spiked o t h) : Ev (AxisShape o) := by
  filter_upwards [p.arch,p.active,p.quadratic] with i g a v
  refine ⟨g,?_⟩
  rw [a.fourth]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos a.ell _)) v

end ADS.Ext.T.Newton

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
