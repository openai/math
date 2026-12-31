module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Quiver.Kinematics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Edge
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Zone
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdTunePhotoExtra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLFKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthLineResetKit
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotLinear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.FifthLineSoftProp
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Box
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Direction
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotPd
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotUniform
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.BranchAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass.GlassAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Local
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcChord
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# The edge-reading symbol bundle

To exploit measurements at single probe phase points, we need a common
symbol: the transported reset, over this whole bundle and varying
arc-analytically in a semiclassical parameter (for interpolation).

Here we set up the domain and moving frame, access to readings, dilation
laws and parameter division, and do the leading terms calculation:
`approx_error` checks that the two-term expansion of the commutator
matches transport plus matrix polarization, with an error gaining a power.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Quiver

set_option autoImplicit false

open StableAttractors.Extensions
open scoped Dominance Est EvRW Price VDom

open _root_.Filter Topology PS Packet Fifth
open scoped Matrix.Norms.Elementwise
open scoped EstAuto SymbolEst.Linear Accelerate FastAdditive

variable [Epoch]

class QuiverStock : Prop where
  probes : ProbeGeometry
  photo : PhotoExtra
  flight : FlightFilm
  fields : LFKit
  reset : ResetKit

attribute [scoped instance] QuiverStock.probes QuiverStock.photo
  QuiverStock.flight QuiverStock.fields QuiverStock.reset

/-! ## Domain over the reading epoch -/

@[price_unfold] abbrev cost := 2*l

/-- Times in the construction, including buffers. -/
def Noon (t : ℋ ℝ) := ordinary.Dom t 1

def core (t : ℝ) : Y := (0, Gap.front t)

/-- Unit-frequency domain. -/
structure Near (w : ℋ W) : Prop where
  noon : Noon w.1
  gap : K.Bd (-cost) (w.2 - core w.1)

/-- Corresponding physical phase points. -/
def Here (Z : ℋ Z4) := Near (unitless Z)

section
omit [Epoch]
variable {s t u : ℋ ℝ}

theorem Noon.ord (ht : Noon t) : ordinary.Dom t 1 := ht

theorem Noon.const (a : ℝ) : Noon a := by
  unfold Noon; dominance

theorem Noon.bd (ht : Noon t) : K.Bd 0 t := by dominance [ht.ord]

theorem Noon.mid (hs : Noon s) (ht : Noon t) (hu : Ev (u ∈ Set.uIcc s t)) : Noon u := by
  have hl := hu.mono (q := min s t ≤ u) fun h => h.1
  have hr := hu.mono (q := u ≤ max s t) fun h => h.2
  unfold Noon
  vdom [hl, hr, hs.ord, ht.ord]

end

variable {t : ℋ ℝ} {w : ℋ W} {Z : ℋ Z4}

def core' (t : ℝ) : Y := (-κ) • core t

theorem front_axis (t : ℝ) : Gap.front t = Real.exp (-κ*t) • axisCov := by
  simp [Gap.front, axisCov, ← X.cons_smul]

theorem core_axis (t : ℝ) : core t = Real.exp (-κ*t) • (0, axisCov) := by
  simp [core, front_axis, Prod.smul_mk]

theorem core_deriv (t : ℝ) : HasDerivAt core (core' t) t := by
  rw [core', core_axis, show core = _ from funext core_axis]
  simpa [smul_smul, mul_comm] using
    (((hasDerivAt_id' t).const_mul (-κ)).exp.smul_const ((0, axisCov) : Y))

theorem Noon.core_sym (ht : Noon t) : K.Sym 0 0 core t := by
  unfold core Gap.front
  have he := exp_zero (show ordinary.Dom (-κ*t) 1 by dominance [ht.ord])
  est [ht.bd]

theorem Noon.core'_sym (ht : Noon t) : K.Sym 0 0 core' t := by
  unfold core'; est [ht.core_sym]

theorem Noon.near (ht : Noon t) : Near (t, core t) :=
  ⟨ht, by simp only [sub_self]; exact .zero⟩

theorem here_inflate : Here (inflate w) ↔ Near w := by
  simp [Here]

theorem here_iff : Here Z ↔ Noon (Z.1 0) ∧ Gap.box cost Z := by
  simp only [Here, unitless, charge_inv, Gap.box]
  constructor
  · intro h
    exact ⟨h.noon, by simpa [core] using h.gap.fst, h.gap.snd⟩
  · rintro ⟨h, hx, hp⟩
    refine ⟨h, ?_⟩
    simpa [core, Prod.mk_sub_mk] using hx.prodMk hp

theorem Here.of_during (h : Gap.during Z) : Here Z :=
  here_iff.mpr ⟨Noon.mid (.const _) (.const _) (h.2.mono fun hu => Set.Icc_subset_uIcc hu), h.1⟩

theorem cost_pos [Ladder] : 0 < cost := by price

variable [Ladder]

theorem Noon.move {u : ℋ ℝ} (ht : Noon t) (h : K.Bd (-cost) (u-t)) : Noon u := by
  have h' : ordinary.Dom (u-t) 1 := (show Cv (u-t) 0 by rw [cv_zero_iff]; dominance [cost_pos]).dom
  unfold Noon
  vdom [ht.ord, h']

theorem Near.move {u : ℋ W} (hw : Near w) (h : K.Bd (-cost) (u-w)) : Near u := by
  have h1 := hw.noon
  refine ⟨h1.move h.fst, ?_⟩
  have h2 := h.fst.wander_lip (fun v hv => (h1.move hv).core_sym.drift)
  vdom [hw.gap, h2, h.snd]

def times : Zone K cost ℝ where
  has := Noon
  move := Noon.move

def labels : Zone K cost Y where
  has y := K.Bd (-cost) y
  move := by intro x y hx h; vdom [hx, h]

abbrev tray := times.prod labels

def region : Zone K cost W where
  has := Near
  move := Near.move

/-- The spatial/cofrequency patch is usable even when
the time argument is shifted (e.g. reading the launch symbol). -/
structure Readable (Z : ℋ Z4) : Prop where
  site : K.Bd (-cost) (X.tail Z.1)
  freq : K.Mag q Z.2
  dir : AxisDirected Z.2

def launch (Z : Z4) : Z4 := (X.cons 0 (X.tail Z.1), Z.2)

section
omit [Ladder]

theorem Readable.launch (h : Readable Z) : Readable (launch Z) :=
  ⟨by simpa [Quiver.launch] using h.site, h.freq, h.dir⟩

omit [Epoch] in
theorem norm_axisCov : ‖axisCov‖ = 1 := by
  have : axisCov = Pi.single 0 (-1) := by
    ext i
    cases i using Fin.cases <;> simp [axisCov]
  simp [this, Pi.norm_single]

theorem Noon.front_ord (ht : Noon t) :
    ordinary.Dom (Gap.front t) 1 ∧ ordinary.Dom (1 : ℋ ℝ) ‖Gap.front t‖ := by
  have hp := exp_ord (show ordinary.Dom (-κ*t) 1 by dominance [ht.ord])
  have hn := exp_ord (show ordinary.Dom (-(-κ*t)) 1 by dominance [ht.ord])
  simp only [Real.exp_neg (-κ*_)] at hn
  simp only [front_axis]
  constructor
  · dominance
  · simp only [norm_smul, norm_axisCov]
    dominance

theorem Noon.front_mag (ht : Noon t) : K.Mag 0 (Gap.front t) := by
  dominance [ht.front_ord.1, ht.front_ord.2]

theorem axis_dir [Cur] (t : ℝ) :
    ‖charge • Gap.front t‖⁻¹ • (charge • Gap.front t) = axisCov := by
  rw [front_axis, smul_smul charge, norm_smul, norm_axisCov, mul_one]
  have h := mul_pos charge_pos (Real.exp_pos (-κ*t))
  rw [Real.norm_of_nonneg h.le, inv_smul_smul₀ h.ne']

end

theorem Here.read (h : Here Z) : Readable Z := by
  obtain ⟨ht, hx, hp⟩ := here_iff.mp h
  have hm : K.Mag q (charge • Gap.front (Z.1 0)) := by
    dominance [ht.front_mag]
  have hc : K.Bd (q-cost) (Z.2 - charge • Gap.front (Z.1 0)) := by
    have : K.Bd (q-cost) (charge • (K.val ^ (-q) • Z.2 - Gap.front (Z.1 0))) := by est
    simpa only [← charge_inv, smul_sub, fun [Cur] => smul_inv_smul₀ charge_ne Z.2]
  refine ⟨hx, by dominance [cost_pos], ?_⟩
  have he := dir_cv hm hc (by price [cost_pos])
  simp only [axis_dir] at he
  simpa using! he.add (cv_const (a := axisCov))

def Readable.patch (h : Readable Z) : Patch qScope :=
  patchAt Z q h.freq (sub_le_self _ (Epoch.tiny_pos _).le) le_rfl

section
variable [QuiverStock]

theorem Readable.print (h : Readable Z) : PrintPatch 55 false h.patch :=
  FilmKit.widen (FlightFilm.print_axis (P := h.patch) le_rfl le_rfl
    (h.site.mono (by price)) h.dir false)

theorem Readable.fits (h : Readable Z) : h.patch.Fits nominal :=
  nominal_fits h.print

theorem Near.field (h : Near w) : Field z q w :=
  have h' := (here_inflate.mpr h).read
  field_patch z _ h'.print rfl le_rfl (show q-q ≤ z by price) le_rfl

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {d m : ℝ}

theorem Readable.sym (h : Readable Z) (hd : z ≤ d) {f : ℋ (Z4 → E)}
    (hf : h.patch.Sym m f) : K.ASym (cap d) m f Z := by
  exact asym_of_patch (P := h.patch) hd
    (show q-q ≤ d by price) hf

/-! ## Moving frame

Labels of size `K^(-cost)` for the phase-space transport are propagated
by the Hamiltonian Jacobi system along the core. This affine approximation
gives global coordinates with especially simple proofs of regularity;
the omitted terms constitute a contraction on the symbol bundle.
-/

section
variable [Cur]

def lin (t : ℝ) : Y →L[ℝ] Y := linear (t, core t)

def vel (w : W) : Y := core' w.1 + lin w.1 (w.2-core w.1)

def spread (v : W) : W :=
  (v.1, core v.1 + Ode.prop lin (-Δ) v.1 v.2)

def mark (w : W) : W :=
  (w.1, Ode.prop lin w.1 (-Δ) (w.2-core w.1))

end

section
omit [Ladder]

private theorem wind_core [Cur] (t : ℝ) :
    wind (t, core t) - core' t =
    Ray.dil (Real.exp (-κ*t)) (wind (t, 0, axisCov) - (0, X.cons κ 0)) := by
  let a := Real.exp (-κ*t)
  have hw : wind (t, core t) = Ray.dil a (wind (t, 0, axisCov)) := by
    have he : core t = Ray.dil a (0, axisCov) := by simp [core_axis, Ray.dil, a]
    rw [he]
    exact Ray.rhs_dil _ (Real.exp_pos _) _ _
  have hd : core' t = Ray.dil a (0, X.cons κ 0) := by
    rw [core', core_axis, smul_comm]
    simp [Ray.dil, a, axisCov, ← X.cons_smul, ← X.cons_neg]
  rw [hw, hd]
  simp [a, Ray.dil, smul_sub]

theorem Noon.wind_core [QuiverStock] (ht : Noon t) : K.Bd (-1) (wind (t, core t) - core' t) := by
  have ha : K.Bd (-1) (wind (t, 0, axisCov) - (0, X.cons κ 0)) :=
    PhotoExtra.axis_rhs false t
  simp only [Quiver.wind_core, Ray.dil]
  have h := exp_zero (show ordinary.Dom (-κ*t) 1 by dominance [ht.ord])
  est [h.bd]

end

section

theorem Noon.core_drift (ht : Noon t) : K.Wander cost (-cost) core t :=
  ht.core_sym.drift.kpay (by price [cost_pos]) (by price)

theorem Noon.pair_drift (ht : Noon w.1) : K.Wander cost (-cost) (fun v => core v.1) w := by
  exact Gauge.Drift.comp (f := Prod.fst) ht.core_drift (by est)

theorem Near.gap_sym (hw : Near w) :
    K.Sym cost (-cost) (fun u : W => u.2-core u.1) w := by
  exact (show K.Wander cost (-cost) (fun u : W => u.2-core u.1) w by
    est [hw.noon.pair_drift]).ksym hw.gap

variable [QuiverStock]

theorem Near.wind_vel (hw : Near w) :
    K.Bd (-3.9*l) (wind w - vel w) := by
  let c : ℋ W := (w.1, core w.1)
  let u : ℋ W := (0, w.2-core w.1)
  have hc : Near c := hw.noon.near
  have hu : K.Bd (-cost) u := .prodMk .zero hw.gap
  have h (s : ℋ ℝ) (hs : K.Bd 0 s) : Near (c + s • u) :=
    hc.move (by simp only [add_sub_cancel_left]; est)
  have ht := wind_taylor hu (fun s hs => (h s hs).field)
  -- switch from the true value on axis to core'
  have hwt : K.Bd (z+2*z+2*-cost) (wind w - wind c - lin w.1 (w.2-core w.1)) := by
    have he : Ev (c+u=w) := .all (by intro; simp [c, u, Prod.mk_add_mk])
    evrw [he] at ht
    exact ht
  have ha : K.Bd (-1) (wind c-core' w.1) := hw.noon.wind_core
  unfold vel
  vdom [ha, hwt]

theorem Noon.lin_sym (ht : Noon t) :
    K.Sym cost cost lin t := by
  unfold lin
  est [ht.near.field.linear_sym, ht.core_drift]

theorem Near.vel_sym (hw : Near w) :
    K.Sym cost 0 vel w := by
  unfold vel
  est [hw.noon.lin_sym, hw.gap_sym, hw.noon.core'_sym]

end

omit [Ladder] in
theorem Noon.lin_ord [QuiverStock] (ht : Noon t) :
    ordinary.Dom (lin t) 1 := by
  have hp := (Photo.axis false (Ray.event t (core t))
    (by simpa [core, Ray.event] using Scale.Bd.zero)).1
  have hs := shear_low (t, core t) hp ht.front_ord.1 ht.front_ord.2
  unfold lin linear
  est

variable {s₀ : ℋ ℝ}

open Set

private theorem coeff {A : ℋ (ℝ → E →L[ℝ] E)}
    (h : times.On m A) (hs : Noon s₀) (ht : Noon t) :
    Ev (Ode.Coeff A s₀ t) := by
  unfold Ode.Coeff
  rw [Ev.forall_iff]
  intro u
  rw [Ev.imp_iff]
  intro hu
  simpa [CAt] using (h u (hs.mid ht hu)).uc 0 le_top

variable [QuiverStock]

private theorem Noon.coeff (hs : Noon s₀) (ht : Noon t) :
    Ev (Ode.Coeff lin s₀ t) :=
  Quiver.coeff (fun _ hu => Noon.lin_sym hu) hs ht

theorem Noon.M_bd (hs : Noon s₀) (ht : Noon t) : K.Bd 0 (Ode.prop lin s₀ t) := by
  have hm : Ode.Mass ordinary (fun _ => 1) s₀ t :=
    .one (by dominance [hs.ord, ht.ord])
  have hm' := hm.dom_prop (hs.coeff ht) (fun _ hr => (hs.mid ht hr).lin_ord)
    (.all left_mem_uIcc) (.all right_mem_uIcc)
  exact Scale.Bd.zero_iff.mpr hm'.of_ordinary

theorem Noon.M_sym (hs : Noon s₀) (ht : Noon t) :
    K.Sym cost 0 (fun x : ℝ × ℝ => Ode.prop lin x.1 x.2) (s₀, t) := by
  refine Ode.sym_prop_of_bd (fun r hr => (hs.mid ht hr).lin_sym) ?_
  intro r hr u hu
  have hm := hs.mid ht hr
  exact (hs.mid hm hu).M_bd hm

def forward [Cur] (t : ℝ) := Ode.prop lin (-Δ) t
def backward [Cur] (t : ℝ) := Ode.prop lin t (-Δ)

theorem Noon.forward (ht : Noon t) : K.Sym cost 0 forward t := by
  have hy : K.Wander cost (-cost) (fun u => (-Δ, u)) t := by est
  exact hy.kthen ((Noon.const (-Δ)).M_sym ht)

theorem Noon.backward (ht : Noon t) : K.Sym cost 0 backward t := by
  have hy : K.Wander cost (-cost) (fun u => (u, -Δ)) t := by est
  exact hy.kthen (ht.M_sym (Noon.const (-Δ)))

abbrev Seat (w : ℋ W) := tray.has w

theorem Near.mark_sym (hw : Near w) :
    K.Sym cost (-cost) (fun u => (mark u).2) w := by
  change K.Sym cost (-cost) (fun u : W => backward u.1 (u.2-core u.1)) w
  est [hw.noon.backward, hw.gap_sym]

theorem Near.mark (hw : Near w) : Seat (mark w) :=
  ⟨hw.noon, hw.mark_sym.kval⟩

theorem Near.mark_drift (hw : Near w) : K.Wander cost (-cost) Quiver.mark w := by
  change K.Wander cost (-cost) (fun u : W => (u.1, (Quiver.mark u).2)) w
  exact Gauge.Drift.prodMk (by est) hw.mark_sym.drift

variable {v : ℋ W}

theorem Seat.shift_sym (hv : Seat v) :
    K.Sym cost (-cost) (fun u : W => forward u.1 u.2) v := by
  have hp : K.Sym cost (-cost) (fun u : W => u.2) v := by
    suffices h : K.Wander cost (-cost) (fun u : W => u.2) v from h.ksym hv.2
    est
  est [Noon.forward hv.1]

theorem Seat.spread (hv : Seat v) : Near (spread v) :=
  ⟨hv.1, by simpa [Quiver.spread, forward] using hv.shift_sym.kval⟩

theorem Seat.spread_drift (hv : Seat v) :
    K.Wander cost (-cost) Quiver.spread v := by
  change K.Wander cost (-cost) (fun u : W => (u.1, core u.1 + forward u.1 u.2)) v
  est [hv.shift_sym.drift, Noon.pair_drift (w := v) hv.1]

theorem spread_mark (hw : Near w) : Ev (spread (mark w) = w) := by
  have hc := Noon.coeff hw.noon (.const (-Δ))
  evt [hc]
  simp [spread, mark, ← ContinuousLinearMap.comp_apply, hc.prop_trans hc.symm]

omit [Ladder] [QuiverStock] in
private theorem along [Cur] (w : W) (hc : Ode.Coeff lin w.1 (-Δ))
    (hd : DifferentiableAt ℝ mark w) :
    fderiv ℝ mark w (1, vel w) = (1, 0) := by
  let y (s : ℝ) := w.2 + (s-w.1) • vel w
  have hy : y w.1 = w.2 := by simp [y]
  have yd : HasDerivAt y (vel w) w.1 := by
    simpa only [one_smul] using
      ((((hasDerivAt_id' w.1).sub_const w.1).smul_const (vel w)).const_add w.2)
  have h : HasDerivAt (fun s => mark (s, y s)) (1, 0) w.1 := by
    have ha := (hasDerivAt_id' w.1).prodMk (hc.hasDerivAt_left.clm_apply
      (yd.sub (core_deriv _)))
    simpa [mark, vel, hy] using ha
  exact (hd.along_path ((hasDerivAt_id' w.1).prodMk yd) (Prod.ext rfl hy)).unique h

theorem along_mark (hw : Near w) :
    Ev (fderiv ℝ mark w (1, vel w) = (1, 0)) :=
  ((Noon.coeff hw.noon (.const (-Δ))).and (hw.mark_drift.uc.diff le_top)).mono
    fun h => along _ h.1 h.2

/-! ## Symbols over the frame

* `Family`: physical phase-space symbol extended to an arc.
* `lift`: same over the normalized `region`. This `Zone` formulation
  helps with the renewal lemma (unclog the derivative estimates by
  improving the value estimate).
* `ride`: carry over to labels; `plant`: go back.
-/

abbrev PacketFn (E : Type) := ℝ → Z4 → E

structure Family (m : ℝ) (f : ℋ (PacketFn E)) : Prop where
  sym {r : ℋ ℝ} {x : ℋ Z4} : K.Bd 0 r → Here x → K.ASym (cap cost) m (f r) x
  plot {x : ℋ Z4} : Here x → K.Plot .arc (fun r => f r x)

variable {r : ℋ ℝ} {f g : ℋ (PacketFn E)} {n : ℝ}

namespace Family
omit [Ladder] [QuiverStock]

theorem bd (h : Family m f) (hr : K.Bd 0 r) (hx : Here Z) : K.Bd m (f r Z) :=
  .of_dom (h.sym hr hx).val

theorem diff (h : Family m f) (hr : K.Bd 0 r) (hx : Here Z) :
    Ev (DifferentiableAt ℝ (f r) Z) :=
  (h.sym hr hx).uc.diff le_top

theorem sym_w (h : Family m f) (hr : K.Bd 0 r) (hw : Near w) :
    K.Sym cost m (fun u => f r (inflate u)) w :=
  asym_iff.mp (h.sym hr (here_inflate.mpr hw))

theorem mono (h : Family m f) (hm : m ≤ n) : Family n f :=
  ⟨fun hr hx => (h.sym hr hx).mono (by dominance), h.plot⟩

theorem sub (h : Family m f) (hg : Family m g) : Family m (f-g) :=
  ⟨fun hr hx => (h.sym hr hx).sub (hg.sym hr hx), fun hx => (h.plot hx).sub (hg.plot hx)⟩

theorem scale {a : ℋ (ℝ → ℝ)} (h : Family m f)
    (ha : ∀ r : ℋ ℝ, K.Bd 0 r → K.Bd n (a r)) (hp : K.Plot .arc a) :
    Family (m+n) (fun r Z => a r • f r Z) := by
  refine ⟨fun hr hx => ?_, fun hx => hp.smul (h.plot hx)⟩
  est [ha _ hr, h.sym hr hx]

end Family

namespace Family
omit [QuiverStock]

theorem lift (h : Family m f) : region.Family m (fun r w => f r (inflate w)) :=
  ⟨fun _ hr _ hw => h.sym_w hr hw, fun _ hw => h.plot (here_inflate.mpr hw)⟩

theorem from_lift (h : region.Family m (fun r w => f r (inflate w))) : Family m f := by
  constructor
  · intro r Z hr hx
    simpa only [inflate_unitless] using asym_iff.mpr (h.on_ r hr (unitless Z) hx)
  · intro Z hx
    simpa only [inflate_unitless] using h.plot (unitless Z) hx

theorem renew (h : Family m f)
    (hb : ∀ (r : ℋ ℝ) (Z : ℋ Z4), K.Bd 0 r → Here Z → K.Bd n (f r Z)) :
    Family n f :=
  from_lift ⟨fun r hr => (h.lift.on_ r hr).renew (fun _ hw =>
    hb r _ hr (here_inflate.mpr hw)), h.lift.plot⟩

/-- Time and phase derivatives of plotted families. -/
theorem plot_fd (h : Family m f) (hw : Near w) {v : ℋ W} (hv : K.Bd n v) :
    K.Plot .arc (fun r => fderiv ℝ (fun u => f r (inflate u)) w v) := by
  simp only [fderiv_eq_sum]
  exact Scale.Plot.sum _ fun i _ =>
    (Scale.Plot.const_bd (show K.Bd n (Axes.coord i v) by est)).smul
      ((h.lift.pd i).plot w hw)

theorem pd (h : Family m f) (i : Fin 4 ⊕ Fin 3) :
    Family (m+cap cost i) (fun r => pd i (f r)) := by
  constructor
  · intro r Z hr hx
    exact ((h.sym hr hx).pd i le_top).mono (by dominance)
  · intro Z hx
    have hv : K.Bd 0 (unitless (axis Z4 i)) := by
      unfold unitless charge; est
    refine (h.plot_fd hx hv).congr ?_
    intro r hr
    have hd := h.diff hr (here_inflate.mpr hx)
    evt [hd]
    rw [dinflate hd, inflate_unitless, inflate_unitless]
    rfl

end Family

section
variable [Cur]

def drive (u : Z4 → E) (Z : Z4) : E :=
  fderiv ℝ (fun w => u (inflate w)) (unitless Z) (0, vel (unitless Z))

def ride (u : PacketFn E) (r : ℝ) (w : W) : E :=
  u r (inflate (spread w))

def plant (u : ℝ → W → E) (r : ℝ) (Z : Z4) : E :=
  u r (mark (unitless Z))

end

theorem Family.drive (h : Family m f) : Family (m+cost) (fun r => drive (f r)) := by
  apply from_lift
  simp only [Quiver.drive, unitless_inflate]
  constructor
  · intro r hr w hw
    change Near w at hw
    est [(drift_fd (h.sym_w hr hw).drift), hw.vel_sym]
  · intro w hw
    exact h.plot_fd hw (.prodMk .zero (Near.vel_sym hw).kval)

theorem Family.ride (h : Family m f) : tray.Family m (ride f) :=
  ⟨fun r hr _ hv =>
    Zone.comp_sym (f := spread) (g := fun y => f r (inflate y))
      (Seat.spread_drift hv) (h.sym_w hr (Seat.spread hv)),
    fun _ hv => h.plot (here_inflate.mpr (Seat.spread hv))⟩

variable {u : ℋ (ℝ → W → E)}

theorem plant_family (h : tray.Family m u) : Family m (plant u) := by
  apply Family.from_lift
  simp only [plant, unitless_inflate]
  exact ⟨fun r hr _ hw =>
    Zone.comp_sym (Near.mark_drift hw) (h.on_ r hr _ (Near.mark hw)),
    fun _ hw => h.plot _ (Near.mark hw)⟩

theorem plant_advect (h : tray.Family m u) (hr : K.Bd 0 r) (hx : Here Z) :
    Ev (pd (.inl 0) (plant u r) Z + drive (plant u r) Z =
      pd (.inl ()) (u r) (mark (unitless Z))) := by
  have hp := (plant_family h).diff hr (here_inflate.mpr hx)
  have hd := (Near.mark_drift hx).uc.diff le_top
  have hu := (h.on_ r hr _ (Near.mark hx)).uc.diff le_top
  evt [hp, hd, hu, along_mark hx] with hp hd hu he
  have ht := tinflate hp
  rw [inflate_unitless] at ht
  rw [← ht]
  simp only [drive, plant, unitless_inflate, pd]
  rw [← map_add]
  have hd' := (hu.hasFDerivAt.comp _ hd.hasFDerivAt).fderiv
  simp only [Function.comp_def] at hd'
  rw [hd']
  simp [Prod.mk_add_mk, he]

/-! ## Matrix polarization

The central coefficient in the Picard solver is a commutator with
the subprincipal turn. On the physical polarization block the latter
is skew modulo scalars. The propagator thus preserves a fixed
positive definite energy, at ordinary scale.
-/

-- Use topology via normed spaces (transparency when taking CLMs).

attribute [-instance] instTopologicalSpaceMatrix

abbrev M := Matrix (Fin 2) (Fin 2) ℂ
abbrev Full := Matrix BIndex BIndex ℂ
abbrev Sheet := PacketFn M

def block : Full →L[ℝ] M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A.submatrix BIndex.y BIndex.y
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

def complexify : Matrix BIndex BIndex ℝ →L[ℝ] Full :=
  LinearMap.toContinuousLinearMap
    { toFun := cx
      map_add' := by intros; ext; simp [cx]
      map_smul' := by intros; ext; simp [cx] }

def turn [Cur] (Z : Z4) : M :=
  block (complexify (nominal.turnLeft Z))

def matmul : M →L[ℝ] M →L[ℝ] M :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℝ M))

def commutator : M →L[ℝ] M →L[ℝ] M := matmul - matmul.flip

def central [Cur] (t : ℝ) : M →L[ℝ] M :=
  commutator (turn (inflate (t, core t)))

theorem Here.turn_sym (hx : Here Z) : K.ASym (cap z) z turn Z :=
  ((hx.read.sym le_rfl hx.read.fits.sym_turnLeft).clm complexify).clm block

theorem Near.turn_sym (hw : Near w) :
    K.Sym z z (fun w => turn (inflate w)) w :=
  asym_iff.mp (Here.turn_sym (here_inflate.mpr hw))

theorem Noon.central (ht : Noon t) :
    K.Sym cost cost central t := by
  have hs := ht.near.turn_sym
  have hin : K.Wander cost (-z) (fun t => (t, core t)) t := by
    est [ht.core_drift]
  exact ((Zone.comp_sym hin hs).clm commutator).mono (by dominance)

theorem Near.turn_var (hw : Near w) :
    K.Bd (-1.9*l) (turn (inflate w) - turn (inflate (w.1, core w.1))) := by
  have hc := hw.noon.near
  have hd : K.Bd (-cost) (w-(w.1, core w.1)) := by
    have he (w : W) : w-(w.1, core w.1) = (0, w.2-core w.1) := by
      rcases w with ⟨_, _⟩; simp [Prod.mk_sub_mk]
    simp only [he]
    exact .prodMk .zero hw.gap
  exact (hd.wander_lip fun _ hv => (hc.move hv).turn_sym.drift).mono (by price)

private def Polar (A : M) := ∃ a : ℝ, star A + A = a • (1 : M)

section
omit [Ladder] [QuiverStock] [Epoch]

private theorem skew_tt (a : ℝ) (i j : Fin 2) :
    columns (ER.Raw.ttDrift a) j i = -columns (ER.Raw.ttDrift a) i j := by
  fin_cases i <;> fin_cases j <;> simp [columns, ER.Raw.ttDrift]

private theorem polar_turn (G : Glass) (Z : Z4) (h : G.Reg Z) :
    Polar (block (complexify (G.turnLeft Z))) := by
  have hm : block (complexify (G.turnLeft Z)) =
      cx (G.turnY Z - (G.div Z/2) • 1) := by
    rw [← h.turn_yy, Glass.turnLeft]
    ext i j
    change cx (G.turn Z - (G.div Z / 2) • 1) (BIndex.y i) (BIndex.y j) = _
    simp [cx, Matrix.one_apply, BIndex.y]
  rw [hm]
  refine ⟨2*(G.gain Z-G.div Z/2), ?_⟩
  ext i j
  simp only [Matrix.add_apply, Matrix.star_apply, Glass.turnY, Glass.pol, cx, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Complex.real_smul, Matrix.one_apply,
    Complex.star_def, Complex.conj_ofReal, eq_comm]
  rw [skew_tt _ i j]
  split <;> push_cast <;> ring

private def energy (X : M) : ℂ := (star X * X).trace

private theorem energy_sum (X : M) : energy X = ((∑ i, ∑ j, ‖X j i‖^2 : ℝ) : ℂ) := by
  simp [energy, Matrix.trace, Matrix.mul_apply, Matrix.star_apply, Complex.conj_mul']

private theorem Polar.skew {A : M} (h : Polar A) (X : M) :
    (star (commutator A X) * X + star X * commutator A X).trace = 0 := by
  obtain ⟨a, ha⟩ := h
  change (star (A*X-X*A) * X + star X * (A*X-X*A)).trace = _
  rw [star_sub, star_mul, star_mul, show star A = _ from eq_sub_of_add_eq ha]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
  simp only [← mul_assoc, Matrix.trace_add, Matrix.trace_sub]
  rw [Matrix.trace_mul_cycle (star X) X A]
  abel

private theorem Polar.deriv {A : M} {x : ℝ → M} {t : ℝ} (h : Polar A)
    (hx : HasDerivAt x (commutator A (x t)) t) :
    HasDerivAt (fun s => energy (x s)) 0 t := by
  have hp := matmul.hasDerivAt_of_bilinear (fun _ => hx.star) (fun _ => hx)
  rw [← h.skew (x t), add_comm]
  exact (Matrix.traceLinearMap _ ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hp

private theorem norm_le {X Y : M} (h : energy Y = energy X) : ‖Y‖ ≤ 2*‖X‖ := by
  rw [energy_sum, energy_sum, Complex.ofReal_inj] at h
  apply (Matrix.norm_le_iff (by positivity)).mpr
  intro i j
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ ≤ ∑ b, ∑ a, ‖Y a b‖^2 := by
      apply le_trans _ (Finset.single_le_sum
        (f := fun b => ∑ a, ‖Y a b‖^2) (fun _ _ => by positivity) (Finset.mem_univ j))
      exact Finset.single_le_sum (f := fun a => ‖Y a j‖^2)
        (fun _ _ => by positivity) (Finset.mem_univ i)
    _ = ∑ b, ∑ a, ‖X a b‖^2 := h
    _ ≤ ∑ _ : Fin 2, ∑ _ : Fin 2, ‖X‖^2 := by
      gcongr with a b
      exact Matrix.norm_entry_le_entrywise_sup_norm X
    _ = _ := by simp; ring

private theorem commutator_bound (A : ℝ → M) (s t : ℝ)
    (hc : Ode.Coeff (commutator ∘ A) s t) (ha : ∀ r ∈ uIcc s t, Polar (A r)) :
    ‖Ode.prop (commutator ∘ A) s t‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  let u r := Ode.prop (commutator ∘ A) s r x
  have hd (r) (hr : r ∈ uIcc s t) : HasDerivAt (energy ∘ u) 0 r :=
    (ha r hr).deriv ((hc.mono left_mem_uIcc hr).hasDerivAt_apply x)
  have hh := (convex_uIcc s t).norm_image_sub_le_of_norm_deriv_le (C := 0)
    (fun r hr => (hd r hr).differentiableAt)
    (fun r hr => by rw [(hd r hr).deriv]; simp) left_mem_uIcc right_mem_uIcc
  apply norm_le
  simpa [u, sub_eq_zero] using hh

end

theorem central_bd (hs : Noon s₀) (ht : Noon t) : K.Bd 0 (Ode.prop central s₀ t) := by
  have hc := coeff (A := central) (fun u hu => Noon.central hu) hs ht
  have hp : Ev (∀ r ∈ uIcc s₀ t, Polar (turn (inflate (r, core r)))) := by
    rw [Ev.forall_iff]
    intro r
    rw [Ev.imp_iff]
    intro hr
    have hx := here_inflate.mpr (hs.mid ht hr).near
    exact hx.read.fits.reg.mono (polar_turn _ _)
  have he : Ev (‖Ode.prop central s₀ t‖ ≤ 2) := by
    evt [hc, hp]
    exact commutator_bound (fun r => turn (inflate (r, core r))) _ _ hc hp
  dominance

theorem lead : Zone.Lead times (-Δ) central := by
  have hs := Noon.const (-Δ)
  refine ⟨cost_pos.le, by price, hs, ?_, fun ht => hs.mid ht,
    fun u hu => Noon.central hu, fun ht hr => central_bd (hs.mid ht hr) ht⟩
  intro u hu
  est [Noon.bd hu]

/-! ## Extended semiclassical parameter arc

Over the arc `r` the physical stencil parameter is `step r`.
The extension beyond ordinary stencil parameters is used to
interpolate high-precision symbol readings across the gaps in frequency.
Division by this parameter (for symbols vanishing at zero) is bounded
thanks to plots; for uniform symbol bounds we track the coefficient
extraction defining the division.
-/

@[price_unfold] abbrev reach := 0.03*q

@[price_unfold] def zoom [Cur] := K.val ^ reach

def step [Cur] (r : ℝ) := zoom * r

def param [Cur] (a : ℝ) := zoom⁻¹ * a

def divide [Cur] (f : PacketFn E) (r : ℝ) : Z4 → E :=
  zoom⁻¹ • K.deflate f r

section
omit [Ladder] [QuiverStock]

theorem zoom_ne [Cur] : zoom ≠ 0 := (Real.rpow_pos_of_pos K.pos _).ne'

@[simp] theorem step_param [Cur] (a : ℝ) : step (param a) = a :=
  mul_inv_cancel_left₀ zoom_ne a

theorem zoom_mag : K.Mag reach zoom := by dominance

theorem step_bd (hr : K.Bd 0 r) : K.Bd reach (step r) := by
  unfold step; dominance

theorem param_bd (hr : K.Bd 0 r) : K.Bd (-reach) (param r) := by
  unfold param; dominance

theorem plot_step : K.Plot .arc step := by
  unfold step; est [zoom_mag.bd]

theorem Family.deflate (h : Family m f) : Family m (K.deflate f) := by
  constructor
  · intro r Z hr hx
    apply Scale.deflate_induction (P := fun g => K.ASym (cap cost) m g Z) hr
    · intro p hp
      change K.ASym _ _ (fun x => p⁻¹ • (f p x - f 0 x)) _
      est [h.sym hp.bd hx, h.sym (r := 0) .zero hx]
    · exact fun _ hg => K.sym_pcoeff hg 0
  · intro Z hx
    simp only [Scale.deflate_apply]
    exact (h.plot hx).deflate

theorem Family.divide (h : Family m f) : Family (m-reach) (divide f) :=
  h.deflate.scale (a := fun _ => zoom⁻¹) (fun _ _ => zoom_mag.inv.bd)
    (.const_bd zoom_mag.inv.bd)

theorem Family.step_divide (h : Family m f) (hr : K.Bd 0 r) (hx : Here Z) :
    K.Negl (step r • Quiver.divide f r Z - (f r Z - f 0 Z)) := by
  simp only [step, Quiver.divide, Pi.smul_apply, Scale.deflate_apply, smul_smul]
  simp only [fun [Cur] => mul_comm zoom r, mul_assoc, fun [Cur] => mul_inv_cancel₀ zoom_ne, mul_one]
  exact (h.plot hx).smul_deflate hr

theorem divide_sub [Cur] (f g : PacketFn E) :
    divide (f-g) = divide f - divide g := by
  funext r
  simp only [divide, Scale.deflate, Pi.sub_apply, ← smul_sub, ← Scale.pcoeff_sub]
  congr 2
  funext s
  congr 1
  abel

theorem reach_pos : 0 < reach := mul_pos (by norm_num) (Epoch.tiny_pos _)

theorem param_small (hr : K.Bd 0 r) : K.Bd 0 (param r) :=
  (param_bd hr).mono (by price [reach_pos])

theorem small (hr : K.Bd reach r) : qScope.Small r :=
  hr.mono (show reach ≤ 0.82*q by price [reach_pos])

theorem step_small : qScope.ArcSmall step :=
  ⟨plot_step, fun _ hr => small (step_bd hr)⟩

theorem Family.unzoom (h : Family m f) : Family m (fun a => f (param a)) :=
  ⟨fun hr hx => h.sym (param_small hr) hx, fun hx => (h.plot hx).comp_mul
    (zoom_mag.inv.bd.mono (by price [reach_pos]))⟩

end

/-! ## Recorded data on the bundle

Nominal generator, its field variation, and both reset readings.
For the last we always read on the slice through time zero (also
when used as data at time `-Δ`).
-/

open ER

def record [Cur] (G : Glass) (a : ℝ) (Z : Z4) := block (qScope.gen G a Z)

def stretch (b : ℝ) (Z : Z4) : Z4 := (Z.1, b • Z.2)

section
omit [QuiverStock]
variable {G : ℋ Glass}

theorem record_family (h : ∀ {Z : ℋ Z4} (hx : Here Z), hx.read.patch.Fits G) :
    Family q (fun r => record G (step r)) := by
  constructor
  · intro r Z hr hx
    have hh := hx.read.sym (d := cost) (by price)
      (qScope.regular_gen.sym (h hx) (step_small.2 _ hr))
    simp only [one_mul] at hh
    exact hh.clm block
  · intro Z hx
    have ha : hx.read.patch.Arc (fun _ => G) :=
      { fits := fun _ _ => h hx
        plot := fun x hh => .const_bd (Scale.Bd.of_dom ((h hx).field x hh).val)
        close := ⟨1, one_pos, fun _ _ => by simp only [sub_self]; exact .zero⟩ }
    exact (qScope.regular_gen.plot ha step_small).map block

end

theorem base_family : Family q (fun r => Gap.base (step r)) :=
  record_family fun hx => hx.read.fits

variable {a : ℋ ℝ}

/-- Dilation is used backwards: control starts at the stretched point. -/
structure Ratio (a : ℋ ℝ) : Prop where
  pos : Ev (0 < a)
  mag : K.Mag 0 a

section
omit [QuiverStock]

omit [Epoch] [Ladder] in
theorem Ratio.back (ha : Ratio a) (R : ℋ (ℝ → Z4 → E))
    (h : K.Negl (R (a⁻¹ * a) (stretch a⁻¹ (stretch a Z)) - a⁻¹ • R a (stretch a Z))) :
    K.Negl (R 1 Z - a⁻¹ • R a (stretch a Z)) := by
  apply h.congr
  evt [ha.pos] with hp
  simp [stretch, inv_smul_smul₀ hp.ne', hp.ne']

omit [Ladder] in
theorem Ratio.small (ha : Ratio a) : qScope.Small a :=
  Quiver.small (ha.mag.bd.mono reach_pos.le)

omit [Epoch] [Ladder] in
theorem Ratio.inv (ha : Ratio a) : Ratio (a⁻¹) :=
  ⟨ha.pos.mono (inv_pos.mpr ·), by simpa using ha.mag.inv⟩

theorem record_scale (ha : Ratio a) (hx : Here (stretch a Z))
    {G : ℋ Glass} (h : hx.read.patch.Fits G) :
    K.Negl (record G 1 Z - a⁻¹ • record G a (stretch a Z)) := by
  apply ha.back (record G)
  have hn := qScope.regular_gen.dil h ha.small ha.inv.pos ha.inv.mag
  simp only [Real.rpow_one] at hn
  unfold record
  simp only [← map_smul, ← map_sub]
  intro b
  exact ((K.const_bd block).clm_apply (hn b)).mono (by price)

end

theorem base_scale (ha : Ratio a) (hx : Here (stretch a Z)) :
    K.Negl (Gap.base 1 Z - a⁻¹ • Gap.base a (stretch a Z)) :=
  record_scale ha hx hx.read.fits

variable {h : ℋ TenF}

theorem lf_dir (hh : Clean h) : PrintDir (linLowLF h) := by
  have h2 : (workV 20).Band 2 1 0 h :=
    hh.band.mono (by price) (by norm_num) le_rfl
  exact ((LFKit.linLowLF_band h2 le_rfl).restrict (d' := lfView) View.of_sub_all).mono
    (by decide) le_rfl (by norm_num)

def varied [Cur] (i : ℤ) (h : TenF) (r : ℝ) : Glass :=
  printGlass false i ((r / Gap.gain) • linLowLF h)

variable (i : ℋ ℤ)

theorem varied_fits (hh : Clean h) (hr : K.Bd 0 r)
    (hx : Here Z) : hx.read.patch.Fits (varied i h r) := by
  have hl : K.Bd (-10) (r / Gap.gain) := by unfold Gap.gain; dominance
  have hd := lf_dir hh
  unfold PrintDir LFGood at hd
  exact FilmKit.fits i hx.read.print
    ((hd.const_smul hl).mono le_rfl le_rfl (by norm_num)) one_pos

section
omit [QuiverStock] [Ladder]

theorem coeff_family {u : ℋ (ℝ → PacketFn E)}
    (hu : ∀ t : ℋ ℝ, K.Bd 0 t → Family m (u t)) :
    Family m (fun r => K.pcoeff .arc (fun t => u t r) 1) := by
  constructor
  · intro r Z hr hx
    apply K.sym_pcoeff
    exact fun t ht => (hu t ht).sym hr hx
  · intro Z hx
    simp only [Scale.pcoeff_apply]
    apply Scale.Plot.pcoeff_right
    exact fun t ht => (hu t ht).plot hx

theorem delta_eq [Cur] (i : ℤ) (h : TenF) (a : ℝ) :
    Gap.delta i h a =
      Gap.gain • K.pcoeff .arc (fun t => record (varied i h t) a) 1 :=
  rfl

omit [Epoch] in
theorem gain_bd : K.Bd 10 Gap.gain := by unfold Gap.gain; dominance

end

theorem delta_family (hh : Clean h) :
    Family 100 (fun r => Gap.delta i h (step r)) := by
  simp only [delta_eq]
  have hu := coeff_family (u := fun t r => record (varied i h t) (step r))
    (fun _ ht => record_family (fun hx => varied_fits i hh ht hx))
  exact (hu.scale (a := fun _ => Gap.gain) (fun _ _ => gain_bd) (.const_bd gain_bd)).mono
    (by price)

theorem delta_scale (hh : Clean h) (ha : Ratio a) (hx : Here (stretch a Z)) :
    K.Negl (Gap.delta i h 1 Z - a⁻¹ • Gap.delta i h a (stretch a Z)) := by
  have he [Cur] (x y : M) : Gap.gain • x - a⁻¹ • (Gap.gain • y) =
      Gap.gain • (x - a⁻¹ • y) := by rw [smul_sub, smul_comm a⁻¹]
  simp only [delta_eq, Pi.smul_apply, Scale.pcoeff_apply, he]
  intro b
  apply Scale.Bd.mono _ (show 10+(b-10) ≤ b by price)
  apply Scale.Bd.smul gain_bd
  simp only [← Scale.pcoeff_smul]
  apply K.pcoeff_sub_bd
  intro t ht
  exact record_scale ha hx (varied_fits i hh ht hx) _

theorem Here.reset (hx : Here Z) : ResetEst q hx.read.launch.patch := by
  apply ResetKit.est (.inr rfl) _ le_rfl hx.read.launch.fits
  change K.Bd (-0.8*l) (X.cons 0 (X.tail Z.1))
  est [hx.read.site, show K.Bd (-cost) (0 : ℋ ℝ) from .zero]

def reading [Cur] (h : TenF) (i : ℤ) (a : ℝ) (Z : Z4) :=
  reset q i (linLowLF h) a (launch Z)

theorem reading_family (hh : Clean h) :
    Family 100 (fun r => reading h i (step r)) := by
  constructor
  · intro r Z hr hx
    have hs := hx.read.launch.sym (d := cost) (by price)
      (hx.reset.sym i (lf_dir hh) (step_small.2 _ hr))
    have hm : K.Sym cost 2
        (fun w => reset q i (linLowLF h) (step r) (inflate w)) (0, (unitless Z).2) := by
      apply asym_iff.mp
      simpa [inflate, unitless, fun [Cur] => smul_inv_smul₀ charge_ne Z.2, launch] using hs
    have hd : K.Wander cost (-cost) (fun w : W => ((0 : ℝ), w.2)) (unitless Z) := by est
    rw [← show (fun [Cur] => inflate (unitless Z)) = @Z by funext; simp]
    apply asym_iff.mpr
    simp only [reading, launch, inflate, X.tail_cons]
    exact (Zone.comp_sym hd hm).mono (by dominance)
  · intro Z hx
    exact hx.reset.hplot i (lf_dir hh) step_small

theorem reading_scale (hh : Clean h) (ha : Ratio a) (hx : Here (stretch a Z)) :
    K.Negl (reading h i 1 Z - a⁻¹ • reading h i a (stretch a Z)) :=
  ha.back (reading h i) (hx.reset.dil i (lf_dir hh) ha.small ha.inv.pos ha.inv.mag)

omit [Ladder] [QuiverStock] in
theorem reading_self [Cur] (h : TenF) (i : ℤ) (a : ℝ) (Z : Z4) (ht : Z.1 0 = 0) :
    reading h i a Z = reset q i (linLowLF h) a Z := by
  rw [reading, launch, ← ht]
  simp

/-! ## The two leading terms

Here we estimate the residual for just the first two terms in the
stencil product expansion. The ordinary commutator of the principal part
vanishes; the Poisson term gives the negative transport. Replacing
the latter with our affine moving frame gains a power throughout the
tube. In the zeroth-order action we can freeze the subprincipal
coefficient on the core.
-/

def tone : ℝ →L[ℝ] M :=
  ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
    ((-Complex.I) • (1 : M))

def prin [Cur] (Z : Z4) : M := block (Packet.root BIndex nominal.ham Z)

section
omit [QuiverStock] [Ladder]

omit [Epoch] in
theorem tone_mul (x : ℝ) (A : M) :
    tone x * A = (-Complex.I) • x • A := by
  simp [tone, smul_comm x Complex.I]

omit [Epoch] in
theorem mul_tone (x : ℝ) (A : M) :
    A * tone x = (-Complex.I) • x • A := by
  simp [tone, smul_comm x Complex.I]

theorem prin_eq [Cur] : prin = tone ∘ nominal.ham := by
  ext Z i j
  change Packet.root BIndex nominal.ham Z (BIndex.y i) (BIndex.y j) = _
  simp [Packet.root, BIndex.y, tone, Matrix.one_apply, mul_comm]

theorem comm_prin [Cur] (Z) : commutator (prin Z) = 0 := by
  rw [prin_eq]
  apply ContinuousLinearMap.ext
  intro A
  exact sub_eq_zero.mpr ((tone_mul _ _).trans (mul_tone _ _).symm)

theorem pd_prin [Cur] {Z : Z4} (h : DifferentiableAt ℝ nominal.ham Z) (i) :
    pd i prin Z = tone (pd i nominal.ham Z) := by
  rw [prin_eq]
  exact DFunLike.congr_fun (tone.hasFDerivAt.comp _ h.hasFDerivAt).fderiv _

open Gap (Symb)

def beat (A B : Symb) (Z : Z4) : M :=
  (-Complex.I) • (contract 1 A B Z - contract 1 B A Z)

omit [Epoch] in
theorem contract_one (A B : Symb) (Z : Z4) :
    contract 1 A B Z = ∑ i : Fin 3, pd (.inr i) A Z * pd (.inl i.succ) B Z := rfl

theorem Law.beat_prin [Cur] {w : W} (h : Law w)
    {B : Symb} (hb : DifferentiableAt ℝ B (inflate w)) :
    beat prin B (inflate w) = -fderiv ℝ (fun u => B (inflate u)) w (0, wind w) := by
  simp only [beat, contract_one, pd_prin h.hdiff, tone_mul, mul_tone,
    ← Finset.smul_sum, ← smul_sub, smul_smul, neg_mul_neg, Complex.I_mul_I]
  rw [fderiv_eq_sum]
  have hc (x : ℝ) : charge⁻¹ * x * charge = x := by field_simp [charge_ne]
  simp only [neg_smul, one_smul, neg_sub, Fintype.sum_sum_type, Finset.univ_unique,
    PUnit.default_eq_unit, Axes.coord_inl, Axes.coord_real, zero_smul, Finset.sum_const_zero,
    Axes.coord_inr, Axes.coord_pi, h.fst, xinflate hb, h.snd, pinflate hb, smul_smul, neg_mul,
    hc, Finset.sum_neg_distrib, zero_add, neg_add_rev, neg_neg]
  rw [sub_eq_add_neg]

omit [Epoch] in
theorem beat_sub (A A' B : Symb) (Z : Z4)
    (ha : DifferentiableAt ℝ A Z) (ha' : DifferentiableAt ℝ A' Z) :
    beat (A-A') B Z = beat A B Z - beat A' B Z := by
  simp only [beat, contract_one, pd, fderiv_sub ha ha',
    sub_apply, sub_mul, mul_sub, Finset.sum_sub_distrib, smul_sub]
  abel

omit [Epoch] in
theorem approx_two (a : ℝ) (A B : Symb) (Z : Z4) :
    approx a 2 A B Z - approx a 2 B A Z =
      commutator (A Z) (B Z) + a • beat A B Z := by
  have hc (A B : Symb) : contract 0 A B Z = A Z * B Z := rfl
  have hm : commutator (A Z) (B Z) = A Z * B Z - B Z * A Z := rfl
  simp [approx, Finset.sum_range_succ, hc, hm, beat, mul_comm Complex.I (a : ℂ),
    mul_smul, smul_sub, Complex.coe_smul]
  abel

end

open Gap (Symb)

theorem base_zero (hx : Here Z) : K.Negl (Gap.base 0 Z - prin Z) := by
  change K.Negl (block (qScope.gen nominal 0 Z) - block (Packet.root BIndex nominal.ham Z))
  simp only [← map_sub]
  intro b
  exact ((K.const_bd block).clm_apply
    (hx.read.fits.lead_gen.zero _ hx.read.patch.box_self b)).mono (by price)

theorem base_prin (ha : K.Bd reach a) (hx : Here Z) :
    K.ASym (cap cost) (q-0.79*q) (Gap.base a - prin) Z := by
  have hs := hx.read.sym (d := cost) (by price) (hx.read.fits.lead_gen.error ha)
  have hh := hs.clm block
  simpa only [Pi.sub_apply, map_sub] using! hh

theorem base_turn (ha : K.Bd reach a) (hx : Here Z) :
    K.Bd (q-1.58*q) (Gap.base a Z - (prin Z + a • turn Z)) := by
  have hs := hx.read.sym (d := cost) (by price) (hx.read.fits.lead_gen.error2 ha)
  have hh := (hs.clm block).val
  simp only [Pi.sub_apply, map_sub, Pi.add_apply, Pi.smul_apply, map_add, map_smul] at hh
  exact .of_dom hh

section
omit [QuiverStock] [Ladder]
variable {A B : ℋ Symb}

theorem pd_bd (ha : K.ASym (cap cost) m A Z) (i) :
    K.Bd (m + cap cost i) (pd i A Z) := by
  dominance [(ha.pd (l := ⊤) i le_top).val]

theorem contract_one_bd (ha : K.ASym (cap cost) m A Z) (hb : K.ASym (cap cost) n B Z) :
    K.Bd (m+n-q+2*cost) (contract 1 A B Z) := by
  simp only [contract_one]
  apply Scale.Bd.sum
  intro i _
  have h₁ := pd_bd ha (.inr i)
  have h₂ := pd_bd hb (.inl i.succ)
  simp [cap] at h₁ h₂
  change K.Bd _ (matmul _ _)
  est

theorem beat_bd (ha : K.ASym (cap cost) m A Z) (hb : K.ASym (cap cost) n B Z) :
    K.Bd (m+n-q+2*cost) (beat A B Z) := by
  unfold beat; est [contract_one_bd ha hb, contract_one_bd hb ha]

end

theorem axis_var (hx : Here Z) :
    K.Bd (-1.9*l) (turn Z - turn (inflate (Z.1 0, core (Z.1 0)))) := by
  have hh := Near.turn_var hx
  simp only [inflate_unitless] at hh
  exact hh

theorem comm_var (ha : K.Bd reach a) (hx : Here Z) {X : ℋ M} (hb : K.Bd m X) :
    K.Bd (m+reach-l) (commutator (Gap.base a Z) X - a • central (Z.1 0) X) := by
  have hv : K.Bd (reach-l) (a • (turn Z - turn (inflate (Z.1 0, core (Z.1 0))))) := by
    est [axis_var hx]
  simp only [smul_sub] at hv
  have hc : K.Bd (reach-l)
      (Gap.base a Z - prin Z - a • turn (inflate (Z.1 0, core (Z.1 0)))) := by
    have h₀ := (base_turn ha hx).mono (show q-1.58*q ≤ reach-l by price)
    simpa only [← sub_sub, sub_add_sub_cancel] using h₀.add hv
  have hh : K.Bd (m+reach-l)
      (commutator (Gap.base a Z - prin Z - a • turn (inflate (Z.1 0, core (Z.1 0)))) X) := by
    est
  simpa [comm_prin, central] using hh

variable {B : ℋ Symb}

theorem drive_error (hb : K.ASym (cap cost) m B (inflate w)) (hw : Near w) :
    K.Bd (m-l) (beat prin B (inflate w) + drive B (inflate w)) := by
  have he : Ev (beat prin B (inflate w) + drive B (inflate w) =
      -fderiv ℝ (fun u => B (inflate u)) w (0, wind w - vel w)) := by
    evt [hw.field.law, hb.uc 1 le_top] with hl hd
    rw [hl.beat_prin (CAt.diff1 hd), drive, unitless_inflate,
      show ((0, wind w - vel w) : W) = (0, wind w) - (0, vel w) from by simp,
      map_sub]
    abel
  evrw [he]
  est [(drift_fd (asym_iff.mp hb).drift).kval, hw.wind_vel, show K.Bd (-3.9*l) (0 : ℋ ℝ) from .zero]

theorem beat_error (ha : K.Bd reach a) (hx : Here Z) (hb : K.ASym (cap cost) m B Z) :
    K.Bd (m-l) (beat (Gap.base a) B Z + drive B Z) := by
  have hd := base_prin ha hx
  have h₁ : K.Bd (m-l) (beat (Gap.base a) B Z - beat prin B Z) := by
    exact ((beat_bd hd hb).mono (by price)).congr (by
      have hl := (Near.field hx).law
      evt [hl, hd.uc 1 le_top] with hl hdiff
      have hp : DifferentiableAt ℝ prin Z := by
        rw [prin_eq]
        exact tone.differentiableAt.comp Z (by simpa using hl.hdiff)
      exact beat_sub _ _ _ _ (by simpa using ((CAt.diff1 hdiff).add hp)) hp)
  have h₂ := drive_error (m := m) (B := B) (by simpa) hx
  simp only [inflate_unitless] at h₂
  refine (h₁.add h₂).congr (.all ?_)
  intro; abel

/-- Leading residual with the moving-frame transport added back. -/
theorem approx_error (ha : K.Bd reach a) (hx : Here Z) (hb : K.ASym (cap cost) m B Z) :
    K.Bd (m+reach-l)
      ((approx a 2 (Gap.base a) B Z - approx a 2 B (Gap.base a) Z) -
        a • (central (Z.1 0) (B Z) - drive B Z)) := by
  have hc := comm_var ha hx (Scale.Bd.of_dom hb.val)
  have ht : K.Bd (m+reach-l) (a • (beat (Gap.base a) B Z + drive B Z)) := by
    est [beat_error ha hx hb]
  refine (hc.add ht).congr (.all ?_)
  intro
  rw [approx_two, smul_add, smul_sub]
  abel

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Q.Quiver
