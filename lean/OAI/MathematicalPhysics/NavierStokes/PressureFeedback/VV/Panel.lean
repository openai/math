module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VV.Station
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VV.SecondTourSignalPullback
import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VV.Transit

/-!
# Looking through one panel

Here is the geometric certification through a piece at or after F,
after the second tour. This involves:

* symbol bounds `Signal` (pullback in SecondTourSignalPullback.lean);
* decay and cost through every label;
* the static tests for running the viscous kernel. In the passive gaps
  the static reposition is zero; but we still need to pass the movement
  tests there. We get them through the stronger passive flash tests and
  the shear calculation of SecondTourSignalPullback.lean.

Then we certify the second tour:

* The suffix after gate F has a `Look`, and a seam certificate
  comparing it with station;
* Registration through the stove at F.
-/

open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace PressureFeedback.VV
open Hyperfinite hiding Ang
open Set Cadence BufferedCylinder WindingPlacement LaunchLabels LaunchLabels.Address VR Footage
open Filter
open scoped FastCol Matrix Matrix.Norms.Elementwise Topology

section
variable [Scale] [k : Params] [Day] [Act] [Address]

/-- Before (`v`) and after (`y`) the final pan.
Depth `R` through the piece, `d` at launch. -/
structure Panel (s : Screen) (I : Set 𝓡) (Ω : Set AsymptoticVector3) (R : 𝓡 → ℝ)
    (d H : ℝ) (z : Rotor) (v y : Footage) : Prop where
  pan : SecondTourBounds d H z s Ω
  time : IsOpen I
  blue : LookBlue s I Ω R v active d
  depth {t} : t ∈ I → R t ≤ d
  bias {t} : t ∈ I → z.bias = 0 ∨ d ≤ bill 700 * R t
  Y : EqOn y.Y (v.Y ∘ z.pan) (scope I Ω)
  u : EqOn y.u (v.u ∘ z.pan) (scope I Ω)

namespace Panel
variable {s I Ω R d H z v y} (p : Panel s I Ω R d H z v y)
include p

theorem op : IsOpen (scope I Ω) := scope_open p.time p.pan.patch.isOpen

theorem send_reg {q} (hq : q ∈ Ω) : RegularAt z.send q :=
  (p.pan.bearing.place.reg.mono p.pan.sub).regAt (p.pan.patch.isOpen.mem_nhds hq)

/-! ## Positions and rates -/

variable {x : Pt}

theorem dot : EqOn y.dot (v.dot ∘ z.pan) (scope I Ω) := by
  intro x hx
  let D : Pt := (1, 0, 0)
  have i := HasRegularDerivAlongAt.id (x := x) (v := D)
  have send := ((p.send_reg hx.2.1).cdat 0).of_eq (dirDerivWithin_zero_dir ..)
  have dz : HasRegularDerivAlongAt x D z.pan D :=
    i.fst.prod ((send.comp (x := x) (f := fun t => t.2.1) i.snd.fst).prod i.snd.snd)
  have r := p.blue.Y.reg.regAt (p.op.mem_nhds (p.pan.maps hx))
  have e : y.Y =ᶠ[𝓝 x] v.Y ∘ z.pan :=
    p.Y.eventuallyEq_of_mem (p.op.mem_nhds hx)
  exact (cds_congr_nhds e [D]).trans ((r.cdat D).comp dz).eqn

theorem slice_eq {f g : Pt → AsymptoticVector3} (e : EqOn f g (scope I Ω))
    (hx : x ∈ scope I Ω) :
    (fun q => f (x.1, q, x.2.2)) =ᶠ[𝓝 x.2.1] (fun q => g (x.1, q, x.2.2)) :=
  eventually_of_mem (p.pan.patch.isOpen.mem_nhds hx.2.1) fun _ h => e ⟨hx.1, h, trivial⟩

theorem jac {f g : Pt → AsymptoticVector3} (e : EqOn f (g ∘ z.pan) (scope I Ω))
    (r : RegularOn g (scope I Ω)) (hx : x ∈ scope I Ω) :
    labJac f x = labJac g (z.pan x) * z.J x.2.1 := by
  have t : RegularOn (fun q => g (x.1, q, x.2.2)) Ω :=
    r.comp ((RegularOn.const _).prod (RegularOn.id.prod (.const _))) (fun _ h => ⟨hx.1, h, trivial⟩)
  have n := p.pan.patch.isOpen.mem_nhds (p.pan.stays.mapsTo hx.2.1)
  exact (jacobianWithin_congr (p.slice_eq e hx)).trans
    (jacobianWithin_comp (f := z.send) (t.regAt n).diff (p.send_reg hx.2.1).diff)

theorem F (hx : x ∈ scope I Ω) :
    y.F x = v.F (z.pan x) * z.J x.2.1 :=
  p.jac p.Y p.blue.Y.reg hx

/-! ## Static inherited unchanged -/

theorem off (hx : x ∈ scope I Ω) (hi : -0.9 < s.A x.2.1) : v.u x = 0 :=
  not_ne_iff.mp fun h => hi.le.not_gt ((p.blue.movement _ hx).live h)

theorem static : EqOn y.u v.u (scope I Ω) := by
  intro x hx
  rw [p.u hx, Function.comp_apply]
  by_cases a : x.2.1 ∈ active
  · rw [p.pan.still hx.2.1 a]
  · have r := p.pan.passive ⟨hx.2.1, a⟩
    rw [p.off hx (p.pan.dark ⟨hx.2.1, a⟩), p.off (p.pan.maps hx) (p.pan.dark r)]

theorem static_H (hx : x ∈ scope I Ω) : y.H x = v.H x :=
  congrArg (1 + ·) (jacobianWithin_congr (p.slice_eq p.static hx))

theorem no_static (hx : x ∈ scope I Ω) (u : x.2.1 ∉ active) : y.G x = y.F x := by
  have e := p.pan.air_zone p.time (x := x) ⟨hx.1, ⟨hx.2.1, u⟩, trivial⟩
  have f : (fun q => v.u (x.1, q, x.2.2)) =ᶠ[𝓝 x.2.1] (fun _ => 0) := by
    have c : Tendsto (fun q => (x.1, q, x.2.2)) (𝓝 x.2.1) (𝓝 x) :=
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousAt
    exact (c.eventually e).mono fun _ h => p.off h.1 h.2
  have zero : labJac v.u x = 0 := by
    rw [labJac, jacobianWithin_congr f, jacobianWithin_const_univ]
  rw [Footage.G, p.static_H hx, Footage.H, zero, add_zero, inv_one, mul_one]

/-! ## Through an active lane -/

section
variable [ArcOK]

theorem J_active {q} (hq : q ∈ Ω) (u : q ∈ active) : z.J q = 1 :=
  (jacobianWithin_congr (p.pan.bearing.local_id (p.pan.sub hq) u)).trans (jacobianWithin_id _)

omit [ArcOK] in
theorem Y_active (hx : x ∈ scope I Ω) (u : x.2.1 ∈ active) : y.Y x = v.Y x := by
  rw [p.Y hx, Function.comp_apply, p.pan.still hx.2.1 u]

theorem F_active (hx : x ∈ scope I Ω) (u : x.2.1 ∈ active) : y.F x = v.F x := by
  rw [p.F hx, p.pan.still hx.2.1 u, p.J_active hx.2.1 u, mul_one]

theorem G_active (hx : x ∈ scope I Ω) (u : x.2.1 ∈ active) : y.G x = v.G x := by
  rw [Footage.G, p.F_active hx u, p.static_H hx, Footage.G]

end

/-! ## Passive gap -/

theorem flash (hx : x ∈ scope I Ω) (u : x.2.1 ∉ active) :
    Flash v s (z.pan x) (R x.1) d :=
  p.blue.flash _ ⟨hx.1, p.pan.passive ⟨hx.2.1, u⟩, trivial⟩

variable [Separated k]

/-- A horizontally shifted point gives a flash move at the unrelabeled panel.
Use the displacement estimates twice (no derivative needed here). -/
theorem step {x'} (hx : x ∈ scope I Ω) (hx' : x' ∈ scope I Ω)
    (t : x'.1 = x.1) (a : x'.2.1 2 = x.2.1 2) (b : ‖x'.2.1 - x.2.1‖ ≤ crawl) :
    FlashMove d (z.pan x' - z.pan x) := by
  obtain ⟨e, j⟩ := p.pan.gain hx.2.1 hx'.2.1 a
  have k := e.trans (show fee / d ^ 2 ≤ crawl by trop [p.pan.billd])
  refine ⟨sub_eq_zero.mpr t,
    (norm_hor_le _).trans (by simpa only [sub_add_cancel] using! um_add k b), j.trans ?_⟩
  trop [p.pan.billd]

theorem edge {q} (hq : q ∈ Ω) (w : -0.7 ≤ s.C q) :
    -0.8 ≤ s.C (z.send q) := by
  have m := p.pan.patch.screen.c_mark.move_ball
    ((p.pan.bearing.movement (p.pan.sub hq)).trans (by trop []))
  exact (show (-0.8:𝓡) ≤ -0.001 + -0.7 by norm_num).trans
    ((add_le_add_right w _).trans ((lt_sub_iff_add_lt.mp (abs_lt.mp m).1).le))

variable [Hall] [AddressOK]

theorem drum (hx : x ∈ scope I Ω) (u : x.2.1 ∉ active) :
    Drum (v.F (z.pan x)) (z.J x.2.1) (R x.1) d := by
  have g := p.flash hx u
  exact p.pan.drum (p.bias hx.1)
    ⟨(p.blue.cost _ (p.pan.maps hx)).jac,
      ⟨(p.blue.toLook.depth _ hx.1).1, p.depth hx.1, p.pan.billd, p.pan.dmax⟩,
      g.inverse, g.horizontal, g.vertical, g.row, g.shear⟩
    (p.pan.sub hx.2.1)

variable [Encore] [GridOK]

/-- Also useful with unrestricted angle changes. -/
theorem relative {x'} (hx : x ∈ scope I Ω) (hx' : x' ∈ scope I Ω)
    (u : x.2.1 ∉ active)
    (t : x'.1 = x.1) (a : x'.2.1 2 = x.2.1 2) (b : ‖x'.2.1 - x.2.1‖ ≤ crawl) :
    ‖(y.F x' - y.F x) * (y.F x)⁻¹‖ ≤ high := by
  rw [p.F hx, p.F hx']
  refine (p.drum hx u).relative ?_ ?_
  · simpa only [add_sub_cancel] using (p.flash hx u).relative (p.step hx hx' t a b)
  · exact p.pan.change (p.bias hx.1) (p.drum hx u).frame (p.pan.sub hx.2.1) a b

/-! ## Reading the panel -/

variable [ArcOK]

omit [Encore] [GridOK] in
theorem cost (hx : x ∈ scope I Ω) : y.Cost x (R x.1) := by
  have c := p.blue.cost _ (p.pan.maps hx)
  have rd : RegularOn v.dot (scope I Ω) := p.blue.Y.reg.cds_univ p.op [(1, 0, 0)]
  constructor
  · rw [p.F hx, Matrix.det_mul, c.jac]
    exact (one_mul _).trans (p.pan.bearing.place.vol _ (p.pan.sub hx.2.1))
  · rw [p.Y hx]; exact c.Y
  · rw [p.dot hx]; exact c.dot
  · rw [p.F hx]
    by_cases u : x.2.1 ∈ active
    · rw [p.J_active hx.2.1 u, mul_one]; exact c.F
    · exact (p.drum hx u).position.trans (by trop [])
  · rw [p.jac p.dot rd hx]
    by_cases u : x.2.1 ∈ active
    · rw [p.J_active hx.2.1 u, mul_one]; exact c.dF
    · exact (p.drum hx u).on_velocity (p.flash hx u).dF
  · rw [p.F hx]
    by_cases u : x.2.1 ∈ active
    · rw [p.J_active hx.2.1 u, mul_one]; exact c.inverse
    · exact (p.drum hx u).inverse.trans (by trop [(p.drum hx u).frame.levels])
  · intro j
    rw [p.F hx]
    by_cases u : x.2.1 ∈ active
    · rw [p.J_active hx.2.1 u, mul_one]; exact c.horizontal j
    · exact (p.drum hx u).horizontal j
  · intro β
    have hx' : (x.1, x.2.1, β) ∈ scope I Ω := ⟨hx.1, hx.2.1, trivial⟩
    rw [p.Y hx, p.Y hx']
    exact c.angle β

omit p [Separated k] [AddressOK] in
theorem active_local {q q' : AsymptoticVector3} (h : ‖q' 2 - q 2‖ < (κ 1)⁻¹) :
    q' ∈ active ↔ q ∈ active := by
  have i : ‖q' 2 - q 2‖ < ‖kappa‖⁻¹ := by
    rw [GridOK.norm_kappa]
    simpa only [κ, one_mul] using h
  exact ArcOK.active_local_iff i

omit [AddressOK] in
theorem changed (hx : x ∈ scope I Ω) {w} (c : Change s x.2.1 w) :
    x + w ∈ scope I Ω ∧
      (x + w).1 = x.1 ∧ (x + w).2.1 2 = x.2.1 2 ∧
      ‖(x + w).2.1 - x.2.1‖ ≤ crawl ∧
      ((x + w).2.1 ∈ active ↔ x.2.1 ∈ active) := by
  have t : (x + w).1 = x.1 := by rw [Prod.fst_add, c.time, add_zero]
  have a : (x + w).2.1 2 = x.2.1 2 := by
    rw [Prod.snd_add, Prod.fst_add, Pi.add_apply, c.vert, add_zero]
  have b : ‖(x + w).2.1 - x.2.1‖ ≤ crawl := by
    rw [Prod.snd_add, Prod.fst_add, add_sub_cancel_left, norm_asymptoticVector3, c.vert, norm_zero]
    exact max_le c.horiz (by trop [])
  exact ⟨⟨t.symm ▸ hx.1, p.pan.patch.margin hx.2.1 (b.trans_lt (by trop [])), trivial⟩,
    t, a, b, active_local (by rw [a, sub_self, norm_zero]; trop [])⟩

theorem movement (hx : x ∈ scope I Ω) : y.Movement s x := by
  have m := p.blue.movement _ hx
  constructor
  · rw [p.static hx]; exact m.live
  · rw [p.static hx]; exact m.horiz
  · intro w
    have hw : cycle x w ∈ scope I Ω := ⟨hx.1, hx.2.1, trivial⟩
    rw [p.static hw, p.static hx]; exact m.no_probe _
  · rw [p.static hx]; exact m.u
  · rw [p.static_H hx]; exact m.H
  · rw [p.static_H hx]; exact m.determinant
  · intro w c a i
    rw [p.static hx, p.static (p.changed hx c).1]
    exact m.pay c a i
  · intro w c
    obtain ⟨hx', t, a, b, g⟩ := p.changed hx c
    by_cases u : x.2.1 ∈ active
    · rw [p.G_active hx' (g.mpr u), p.G_active hx u]; exact m.relative c
    · rw [p.no_static hx' (mt g.mp u), p.no_static hx u]
      exact (p.relative hx hx' u t a b).trans (by trop [])
  · intro w c
    obtain ⟨hx', t, a, b, g⟩ := p.changed hx c
    by_cases u : x.2.1 ∈ active
    · rw [p.Y_active hx' (g.mpr u), p.Y_active hx u]; exact m.small c
    · rw [p.Y hx', p.Y hx]
      simpa only [add_sub_cancel, Function.comp_apply] using (p.flash hx u).small
        (p.step hx hx' t a b)
  · intro w c edge
    obtain ⟨hx', t, a, b, g⟩ := p.changed hx c
    by_cases u : x.2.1 ∈ active
    · rw [p.Y_active hx' (g.mpr u), p.Y_active hx u, p.F_active hx u]; exact m.outer c edge
    · rw [p.Y hx', p.Y hx, p.F hx, Function.comp_apply, Function.comp_apply]
      have h := (p.flash hx u).outer (p.step hx hx' t a b) (p.edge hx.2.1 edge)
      rw [add_sub_cancel] at h
      trop [h, (p.drum hx u).back]

theorem look : Look s I Ω R y where
  Y := (p.pan.signal p.time p.blue.Y p.blue.passive).congr p.op p.Y
  tight := (p.pan.sharp p.blue.tight).congr fun _ hx =>
    p.Y.eventuallyEq_of_mem (p.op.mem_nhds ⟨hx.1, hx.2.1.1, trivial⟩)
  u := p.blue.u.congr p.op p.static
  u_tight := p.blue.u_tight.congr fun _ hx =>
    p.static.eventuallyEq_of_mem (p.op.mem_nhds ⟨hx.1, hx.2.1.1, trivial⟩)
  depth := p.blue.toLook.depth
  inj {t} ht α := ((p.blue.inj ht α).comp p.pan.stays.injOn p.pan.stays.mapsTo).congr
    (fun x hx => (p.Y (show (t, x, α) ∈ _ from ⟨ht, hx, trivial⟩)).symm)
  decay x hx i := by
    have e (w) : y.Y (cycle x w) = v.Y (cycle (z.pan x) w) := p.Y ⟨hx.1, hx.2.1, trivial⟩
    simp only [e]
    exact p.blue.decay _ (p.pan.maps hx) i
  decay_dot x hx i := by
    have e (w) : y.dot (cycle x w) = v.dot (cycle (z.pan x) w) := p.dot ⟨hx.1, hx.2.1, trivial⟩
    simp only [e]
    exact p.blue.decay_dot _ (p.pan.maps hx) i
  cost _ := p.cost
  movement _ := p.movement

/-! ## Comparison across a passive seam at the station -/

variable {t : 𝓡}

omit [AddressOK] in
/-- Through tail, flash derivatives make absolute errors from label
shifts of error-size small even after paying the full inverse. -/
theorem passive_lip (ht : t ∈ I) (α : Ang) {q q' : AsymptoticVector3}
    (hq : q ∈ Ω \ active) (n : ‖q' - q‖ ≤ fee / d ^ 2)
    (a : ‖q' 2 - q 2‖ ≤ fee / d ^ 4) :
    ‖v.Y (t, q', α) - v.Y (t, q, α)‖ ≤ (κ 2)⁻¹ / (bill 810.6 * R t) := by
  have l := (p.blue.toLook.depth _ ht).1
  have u := p.depth ht
  have d0 := p.pan.billd
  have seg (r) (hr : r ∈ Icc (0:𝓡) 1) : q + r • (q' - q) ∈ Ω \ active := by
    have b : ‖q + r • (q' - q) - q‖ ≤ fee / d ^ 2 := by
      rw [add_sub_cancel_left, norm_smul]
      trop [n, (norm_mono hr.1 hr.2).trans_eq (norm_one (α := 𝓡))]
    exact ⟨p.pan.patch.margin hq.1 (b.trans_lt (by trop [d0])), mt (active_local
      ((norm_le_pi_norm _ 2).trans_lt (b.trans_lt (by trop [d0])))).mp hq.2⟩
  have r : RegularOn (fun x => v.Y (t, x, α)) Ω :=
    p.blue.Y.reg.comp ((RegularOn.const t).prod (RegularOn.id.prod (.const α)))
      (fun _ hx => ⟨ht, hx, trivial⟩)
  refine r.step_to p.pan.patch.isOpen (fun t h => (seg t h).1) ?_
  intro x hx
  rw [← jacobianWithin_mulVec]
  let w : Pt := (t, q + x • (q' - q), α)
  change ‖v.F w *ᵥ (q' - q)‖ ≤ _
  have g : Flash v s w (R t) d := p.blue.flash _ ⟨ht, seg x hx, trivial⟩
  have pos : 0 ≤ (κ 2)⁻¹ / (bill 810.6 * R t) := by trop [l]
  refine (pi_norm_le_iff_of_nonneg pos).mpr (fun i => ?_)
  unfold Matrix.mulVec dotProduct
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg pos (fun j _ => ?_)
  rw [norm_mul]
  induction j using hv_induction with
  | h j =>
    trop [l, d0, (norm_le_pi_norm _ j.castSucc).trans n,
      (le_col _ i _).trans (g.horizontal j)]
  | v =>
    rw [Pi.sub_apply]
    trop [l, u, d0, a, (le_col _ i _).trans g.vertical]

omit [Separated k] [AddressOK] in
theorem gap (ht : t ∈ I) {q : AsymptoticVector3} (hq : q ∈ Ω \ active)
    {w : Footage} (sig : Signal s I Ω w.Y) :
    Gap active w t q := by
  have j : 0 < (κ 1)⁻¹ := by trop []
  filter_upwards [p.pan.patch.isOpen.mem_nhds hq.1, Metric.ball_mem_nhds q j] with q' m b
  rw [Metric.mem_ball, dist_eq_norm] at b
  have u : q' ∉ active :=
    mt (active_local ((norm_le_pi_norm _ 2).trans_lt b)).mp hq.2
  exact ⟨u, sig.quiet ht m (p.pan.dark ⟨m, u⟩)⟩

theorem seam (zero : z.bias = 0) (ht : t ∈ I) :
    Seam active Ω v y t := by
  intro q hq
  by_cases u : q ∈ active
  · left
    exact eventually_of_mem ((p.pan.patch.isOpen.inter ArcOK.active_open.isOpen).mem_nhds ⟨hq, u⟩)
      fun _ h _ => p.Y_active ⟨ht, h.1, trivial⟩ h.2
  right
  obtain ⟨a, ha, rfl⟩ := p.pan.stays.surjOn hq
  have u' : a ∉ active := by
    intro h
    exact u (by rwa [p.pan.holds ha h])
  have n : ‖z.send a - a‖ ≤ fee / d ^ 2 := by
    simpa [shift, zero] using (p.pan.speck ha).1
  refine ⟨p.gap ht ⟨hq, u⟩ p.blue.Y, a, ha, ?_, p.gap ht ⟨ha, u'⟩ p.look.Y, ?_⟩
  · rw [norm_sub_rev]
    trop [n, p.pan.billd]
  intro α β
  let w : Pt := (t, a, β)
  have hw : w ∈ scope I Ω := ⟨ht, ha, trivial⟩
  refine ⟨(p.Y hw).trans (p.blue.Y.quiet ht hq (p.pan.dark ⟨hq, u⟩) β α), ?_⟩
  dsimp only
  intro h hz hn α' β'
  have mem {x} (hx : x ∈ Ω) : x + h ∈ Ω :=
    p.pan.patch.margin hx (by rw [add_sub_cancel_left]; trop [hn])
  have qu : z.send a + h ∉ active :=
    mt (active_local (by rw [Pi.add_apply, hz, add_zero, sub_self, norm_zero]; trop [])).mp u
  let w' : Pt := (t, a + h, β')
  have hw' : w' ∈ scope I Ω := ⟨ht, mem ha, trivial⟩
  constructor
  · have wq := p.pan.dark ⟨mem hq, qu⟩
    rw [p.blue.Y.quiet ht (mem hq) wq α' β', p.Y hw', norm_sub_rev]
    obtain ⟨y₁, y₂⟩ := p.pan.gain ha (mem ha) (by rw [Pi.add_apply, hz, add_zero])
    rw [add_sub_cancel_left, sub_sub] at y₁
    have i : ‖(y.F w)⁻¹‖ ≤ bill 810.6 * R t := by
      rw [p.F hw]
      exact (p.drum hw u').inverse
    change ‖v.Y (t, z.send (a + h), β') - _‖ * ‖(y.F w)⁻¹‖ ≤ _
    have lip := p.passive_lip ht β' ⟨mem hq, qu⟩ y₁ (by rwa [Pi.add_apply, hz, add_zero])
    trop [lip, i, (p.blue.toLook.depth _ ht).1]
  · change ‖y.F w' * (y.F w)⁻¹ - 1‖ < _
    rw [← mul_inv_of_det_one (p.cost hw).jac, ← sub_mul]
    exact (p.relative hw hw' u' rfl (by change _ + h 2 = _; rw [hz, add_zero])
      (by change ‖a + h - a‖ ≤ _; rwa [add_sub_cancel_left])).trans_lt (by trop [])

end Panel
end

/-! ## Certifying the second tour -/

open LaunchDepth LayerGeneration Carriage
open SupplementaryPaths (Roll)

section

variable [Scale] [k : Params] [Day] [Hall] [Act] [Address] [Encore] [LaunchDepth.Cabinet] [Interlude]
  [GridOK] [Separated k] [Depth₂]

variable {c : Carriage} {t : Tour} {s : Screen} {i : ℕ}
  (a : c.RollsOut t)

include a

theorem piece_pan (deck : c.Decked s) (l : nodeF ≤ i) (r : i ≤ nodeV) :
    ∃ H, SecondTourBounds (R₂ i) H (t.rotor i) s c.Ω := by
  obtain ⟨H, f, rides⟩ := a.tour
  exact ⟨H, GridOK.v.lo.trans (Depth₂.gear.anti r),
    ((Depth₂.gear.anti l).trans GridOK.f.hi).trans (by trop []),
    f.drive.pays, rides.rotor r, a.stays r, f.range.sub, deck.patch, fun h => deck.tight h⟩

omit [Interlude] [GridOK] [Separated k] [Depth₂] in
theorem end_zero : (t.rotor nodeV).bias = 0 := by
  obtain ⟨_, _, rides⟩ := a.tour
  rw [Tour.rotor_tail]; exact rides.tail_bias

variable [Routes] [Cadence.Calendar]

section
variable (b : c.Painted s)
include b

omit [Separated k] [Depth₂] in
theorem static (r : i ≤ nodeV) :
    EqOn (c.movie t).u ((c.piece i).u ∘ (t.rotor i).pan)
      (scope (route.patch 0 i) c.Ω) := by
  refine route_ok.join_patch
    (y := fun j => (c.piece j).u ∘ (t.rotor j).pan)
    (Ω := c.Ω ×ˢ univ) ?_ (Nat.zero_le _) r
  rintro j _ jv time tm ⟨x, β⟩ ⟨hx, -⟩
  dsimp only
  rw [piece_leg _ jv, b.zero]
  have jr : j + 1 ≤ nodeV := jv
  rcases jr.eq_or_lt with h | h
  · rw [h] at tm ⊢
    rw [piece_station]
    exact (b.fades time tm _ ((a.stays le_rfl).mapsTo hx) β).symm
  · rw [piece_leg _ h, b.zero]; rfl

theorem piece_panel (l : nodeF ≤ i) (r : i ≤ nodeV) :
    ∃ H, Panel s (route.patch 0 i) c.Ω (d₂ true 0)
      (R₂ i) H (t.rotor i) (c.piece i) (c.movie t) := by
  obtain ⟨H, g⟩ := piece_pan a b.toDecked l r
  have suffix := Roll.patch_suffix (r := route) (GridOK.f.pos.trans_le l)
  have im := route_ok.le_m r
  have depth : EqOn (d₂ true 0) (d₂ true i) (route.patch 0 i) :=
    fun _ ht => (Depth₂.line true).same (Nat.zero_le _) im (suffix ht)
  refine ⟨H, g, (route.open_patch ..).isOpen, ?_, fun ht =>
    (depth ht).trans_le ((Depth₂.line true).ceiling im _), ?_,
    a.patch (Nat.zero_le _) r, static a b r⟩
  · rcases r.eq_or_lt with rfl | h
    · rw [piece_station]
      exact b.station.shrink (Roll.patch_piece.trans route_ok.piece_screen) depth
    · rw [piece_leg _ h]
      exact (b.leg l h).shrink (fun _ ht =>
        (Roll.leg (r := route) h).subset (Roll.patch_piece ht)) depth
  · intro t ht
    rcases r.eq_or_lt with rfl | h
    · exact .inl (end_zero a)
    · right
      rw [depth ht]
      have r' := (Depth₂.line true).pair Routes.routes₂ (h.trans GridOK.v.lt)
        ((Roll.leg (r := route) h).subset (Roll.patch_piece ht))
      rw [Depth₂.gear.step (h.trans GridOK.v.lt)]
      trop [r'.1, Depth₂.gear.one_le (i + 1), GridOK.timed₂.mesh, GridOK.timed₂.mesh_min]

theorem painted_true [AddressOK] [ArcOK] : c.PaintedTrue s t where
  look := by
    obtain ⟨_, fit, _⟩ := a.tour
    let U := fun i : Icc nodeF nodeV => route.patch 0 i
    refine Look.paste U ?_ (fun i => route.open_patch ..) fit.op ?_
    · intro x hx
      have l := GridOK.fv.le
      obtain ⟨i, il, ir, hi⟩ := route_ok.cover l ⟨hx.1, route_ok.enter le_rfl l hx.2⟩
      exact ⟨⟨i, il, ir⟩, Roll.OK.next_patch il hx.2 hi⟩
    · intro i
      obtain ⟨_, p⟩ := piece_panel a b i.property.1 i.property.2
      exact p.look
  seam ht := by
    obtain ⟨_, p⟩ := piece_panel a b GridOK.fv.le le_rfl
    rw [← piece_station]
    exact p.seam (end_zero a) (station_patch ht)

end

theorem aimed [Ready₂] [AddressOK] [ArcOK]
    [Ticket] [Premiere] [Ticket.Seat] [View] [View.Scene]
    {q} (b : c.Spotted s q) (stream) :
    c.Sees s t (stage q t stream) := by
  obtain ⟨_, p⟩ := piece_pan a b.toDecked le_rfl GridOK.fv.le
  rw [Tour.rotor_leg _ GridOK.fv] at p
  exact sees_of_focus a b stream (focus stream p b) (fun _ hp => origin_near stream p hp)

end

public theorem finish :
    WStep (GridOK Routes Cadence.Calendar Depth₂ Ready₂ ArcOK AddressOK Ticket.Seat View.Scene)
      (: Finish) := by
  filter_upwards [eventually_isSeparated] with k hk
  intros
  exact ⟨fun a b => painted_true a b, fun a b => aimed a b⟩

end PressureFeedback.VV

end

end OAI.MathematicalPhysics.NavierStokes
