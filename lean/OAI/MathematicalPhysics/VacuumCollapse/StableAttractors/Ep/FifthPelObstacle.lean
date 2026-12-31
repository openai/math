module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPelInstall
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamOK
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthTwistGate
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdTuneGatePatchSpec
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamDriver -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPelInstallAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Moving -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Hit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroWFDetect -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFWindows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBd -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneCalm -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPowerSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamReach -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamEventAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormalAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.EvRW -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra

-- internal

/-!
# If the remainder lacks an improved cap

For Afterglow and Bus. Contrapositive (`obstacle`): if cap cannot
be improved, there's an obstacle — a normalized covector N at
some point, from a wavefront Hit above target cap:

* Must annihilate (mod positive costs) every trial velocity along
  which we have plots locally at the corresponding scale (by
  Pel tangency).
* If mask active locally, must be null for inverse metric (mod
  positive costs), by Pel elliptic elimination.

`Obstacle.flat`: for gate interaction cells, transport to the Minkowski chart
(using the conformal patch).
Also some helpers below for splitting such cap arguments
on the interaction cell vs. legs.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false
open scoped Accelerate FastAdditive

section
namespace Pel
open scoped Dominance Price VDom

open Fifth ER
variable [Epoch]

/-- Activation on the wavefront aperture. -/
@[expose] public def Active (c : ℋ Cell) (x : ℋ (X 4)) : Prop :=
  ∀ w : ℋ (X 4), (Cell.view c).has w → K.Bd (-2*z) (w-x) → Ev (c.elMask w = 1)

/-- Would-be obstacle at x, frequency exponent r exceeding cap y. -/
public structure Obstacle (y : ℝ) (c : ℋ Cell) (u : ℋ (X 4 → Ten ℂ))
    (x : ℋ (X 4)) (r : ℝ) (N : ℋ (X 4)) : Prop where
  has : (Cell.view c).has x
  lt : y < r
  mag : K.Mag 0 N
  null : Active c x → K.Fine 0 ((tensor g0 x).inv.bil N N)
  tangent {F : ℋ (X 4 → X 4)} {p : ℋ (X 4)}
      (h : Chart F p) (hp : Ev (F p = x))
      {d : ℋ (X 4)} (hd : K.Bd 0 d)
      (ha : ∀ q : ℋ (X 4), K.Bd (-2*z) (q-p) →
        K.Plot .arc (fun t => u (F (q + t • K.val ^ (-r) • d)))) :
    K.Fine 0 (N ⬝ᵥ (jac F p).mv d)

/-- In Minkowski coordinates. For the tangent test, the extra H
factor is because `minkMove` takes displacements in width units. -/
public structure FlatObstacle (y : ℝ) (g : ℋ Gate) (i : ℋ ℤ) (u : ℋ (X 4 → Ten ℂ))
    (x : ℋ (X 4)) (r : ℝ) (N : ℋ (X 4)) : Prop where
  has : (Cell.view (Cell.gate g i)).has x
  lt : y < r
  mag : K.Mag 0 N
  null : Active (Cell.gate g i) x → K.Fine 0 ((mink 3).bil N N)
  tangent {d : ℋ (X 4)} (hd : K.Bd 0 d)
      (ha : ∀ w : ℋ (X 4), (Cell.view (Cell.gate g i)).has w → K.Bd (-2*z) (w-x) →
        K.Plot .arc (fun t => u (minkMove g i w (t • H.val • K.val ^ (-r) • d)))) :
    K.Fine 0 (N ⬝ᵥ d)

variable [BeamOK] {c : ℋ Cell} {y r : ℝ} {u : ℋ (X 4 → Ten ℂ)}
  {x N : ℋ (X 4)} {g : ℋ Gate} {i : ℋ ℤ}

-- begin internal

private theorem near {w : ℋ (X 4)} (hx : (Cell.view c).has x)
    (dw : K.Bd (-2*z) (w-x)) : (Cell.view c).has w := by
  have : Ladder := inferInstance
  exact ((Cell.elReady c).ball hx (dw.mono (by price))).1

omit [BeamOK] in
private theorem jet (hx : (Cell.view c).has x) (hu : (Cell.view c).Cap 0.051 u) :
    K.JetMod u x := by
  obtain ⟨b, hb⟩ := hu
  exact .of_sym (View.Band.bare_sym (d := Cell.view c) hb (by norm_num) x hx)
    (fun _ => (K.pow_mag _).1.modt) (K.pow_mag _).1.modt

private theorem probe (hu : (Cell.view c).Cap 0.051 u) (hy : e ≤ y)
    (fail : ¬ (Cell.view c).Cap y u) :
    ∃ (x ξ : ℋ (X 4)), (Cell.view c).has x ∧ K.Hit (fun _ => K.val ^ (2*z)) u x ξ ∧
      ∃ r > y, K.Mag r ξ := by
  have : Ladder := inferInstance
  by_contra! bad
  apply fail
  obtain ⟨b, hb⟩ := hu
  refine ⟨b, (View.band_zero_bare (d := Cell.view c) (by price)).mpr ?_⟩
  intro x hx
  have tame : K.HitTame (fun _ => K.val ^ (2*z)) u x := by
    intro w hw
    have dw := (Scale.xNear_mag (fun _ => K.pow_mag (2*z))).mp hw.symm
    exact jet (near hx (by vdom [dw])) ⟨_, hb⟩
  have res := K.res_pow (fun _ : Fin 4 => 2*z)
  apply Scale.sym_of_hits res (K.res_pow (fun _ => y)) (fun _ => by vdom [hy]) tame
  · intro ξ hit
    rw [Scale.fNear_mag (fun _ => K.pow_mag y)]
    simp only [sub_zero]
    by_contra hξ
    obtain ⟨r, hr⟩ := (hit.modt res tame).mag (fun h => hξ (h _))
    exact bad x ξ hx hit r (lt_of_not_ge fun he => hξ (hr.1.mono he)) hr
  · intro w hw
    have dw := (Scale.xNear_mag (fun _ => K.pow_mag y)).mp hw.symm
    have hw' := near hx (dw.mono (by price))
    have h := (View.Band.bare_sym (d := Cell.view c) hb (by norm_num) w hw').val
    vdom [h]

-- end internal

public theorem obstacle {f : ℋ LF} {a : ℋ Feed}
    (hd : (Cell.view c).Cap 0.051 (c.run f a .driver .lf))
    (hu : (Cell.view c).Cap 0.051 (c.run f a .rem .lf))
    (hy : e ≤ y)
    (fail : ¬ (Cell.view c).Cap y (c.run f a .rem .lf)) :
    ∃ (x : ℋ (X 4)) (r : ℝ) (N : ℋ (X 4)), Obstacle y c (c.run f a .rem .lf) x r N := /-impl-/ by
  have : Ladder := inferInstance
  obtain ⟨x, ξ, hx, hit, r, hr, hξ⟩ := probe hu hy fail
  refine ⟨x, r, K.val ^ (-r) • ξ, hx, hr, ?_, ?_, ?_⟩
  · vdom [hξ]
  · intro active
    have hm (w : ℋ (X 4)) (hw : K.Bd (-2*z) (w-x)) : K.Negl (c.elMask w - 1) :=
      Scale.Negl.zero.congr ((active _ (near hx hw) hw).mono fun e => by rw [e, sub_self])
    have he := (Cell.elReady c).pi_elliptic hx (hd.mono (by norm_num)) hm
      (ξ := ξ) (hit.change (fun _ _ => .all (congrFun (Cell.run_rem ..) _)))
    rw [Cell.elQ_symbol hx] at he
    simp only [Mat.bil_smul_left, Mat.bil_smul_right, smul_eq_mul]
    rcases he with he | he
    · exfalso
      vdom [hy, hr, he, hξ]
    dominance only [he, hξ]
  · intro F p h hp d hd ha
    have hh := hit.move (K.res_pow (fun _ => 2*z)) (y := F p)
      ((Scale.xNear_mag (fun _ => K.pow_mag (2*z))).mpr (by vdom [hp])) (.refl _)
    apply (h.wave_tangent ?_ hh (by price : 2*z < r) hξ.1 (by vdom [hd]) ha).congr
    · evt []
      rw [Mat.mv_smul, dotProduct_smul, smul_dotProduct]
    · intro w hw
      have j := jet (near hx (w := w) (by vdom [hp, hw])) hu
      exact (j.uc 0 le_top).mono fun h => h.continuousAt

/-! ## Transport to Minkowski -/

-- begin internal

omit [BeamOK] [Epoch] in
private theorem calm {F : ℋ (X 4 → X 4)} (h : Sill.Regular F x) : Sill.Calm F x :=
  fun _ => h.drift

omit [BeamOK] [Epoch] in
private theorem lip {F : ℋ (X 4 → X 4)} (h : Sill.Regular F x)
    {w : ℋ (X 4)} {d : ℝ} (hw : K.Bd d (w-x)) (hd : d < 0) :
    K.Bd d (F w-F x) := by
  have cv : Cv (w-x) 0 := by rw [cv_zero_iff]; vdom [hw, hd]
  have hl := (calm h).lip cv (r := ‖w-x‖) (by dominance only)
  vdom [hw, hl]

private theorem chart {F : ℋ (X 4 → X 4)} (h : Sill.Regular F x) :
    Chart F x := by
  have : Ladder := inferInstance
  refine ⟨?_, by vdom [h.det]⟩
  intro v hv
  have cv : Cv (v-x) 0 := by rw [cv_zero_iff]; vdom [hv]
  have slow : K.Wander 0 0 F v := by
    simp only [Scale.Wander, Real.rpow_zero]
    exact Gauge.Drift.of_ordinary (h.drift cv)
  exact slow.kpay (by price) (by price)

omit [BeamOK] [Epoch] in
private theorem around_mink (G : ℋ (Mat 4)) (h : K.Bd (-10) (G-mink 3)) :
    K.Bd (-10) (G.inv-mink 3) := by
  have mg : K.Bd 0 (mink 3) := by vdom []
  have gb : K.Bd 0 G := by vdom [mg, h]
  have hd := gb.det_sub mg h
  simp only [mink_det, zero_mul, zero_add] at hd
  have lo : K.Lo 0 G.det := by vdom [hd]
  have mi : K.Bd 0 (mink 3).inv := by vdom []
  have near := (gb.mat_inv₀ lo).mat_inv_sub mi lo.ne_zero (.all (by rw [mink_det]; norm_num)) h
  simpa only [mink_inv, zero_add, add_zero] using near

/-- Gate cell lies in the conformal patch. -/
private theorem window [GatePatches] (hg : OnBoard g) (hx : (Cell.view (Cell.gate g i)).has x) :
    let S : ℋ Sill := sillAt g.addr i
    Sill.Patch S (tensor g0) ∧
    Cv (x-S.x) 0 ∧ Ev (S.inv (S.coords x) = x) ∧
    K.Bd (-0.998*a) (S.coords x) := by
  intro S
  have : Ladder := inferInstance
  have hp : Sill.Patch S (tensor g0) := GatePatches.patch i (hg.mono Layout.addr_mem)
  have hx' : K.Bd (-0.998*a) (x-S.x) :=
    (Cell.view_loc (.all rfl) hx).congr (.all (congrArg _ (event_gate ..)))
  have cx : Cv (x-S.x) 0 := by rw [cv_zero_iff]; vdom [hx']
  refine ⟨hp, cx, hp.left cx, (lip hp.regular hx' (by price)).congr ?_⟩
  have hc : Ev (S.coords S.x = 0) := hp.normal.mono fun h => h.center
  evt [hc]; rw [hc, sub_zero]

-- end internal

variable [GatePatches]

public theorem Obstacle.flat (hg : OnBoard g)
    (h : Obstacle y (Cell.gate g i) u x r N) :
    ∃ M : ℋ (X 4), FlatObstacle y g i u x r M := /-impl-/ by
  have : Ladder := inferInstance
  let S : ℋ Sill := sillAt g.addr i
  let p : ℋ (X 4) := S.coords x
  let J : ℋ (Mat 4) := jac S.inv p
  let M : ℋ (X 4) := J.tp.mv N
  obtain ⟨patch, cx, he, hp⟩ := window hg h.has
  change Sill.Patch S _ at patch
  change Ev (S.inv p = x) at he
  change K.Bd _ p at hp
  have hr := patch.inv.at_of (y := p) (by rw [cv_zero_iff]; vdom [hp])
  have hc := chart hr
  have hd : K.Lo 0 J.tp.det := hc.det.congr (.all (Mat.det_tp _).symm)
  have hj : K.Bd 0 (jac S.inv p) := by dominance only [(calm hr).jac_val]
  have hm : K.Mag 0 M := hj.tp.mag_mv hd h.mag
  refine ⟨M, h.has, h.lt, hm, ?_, ?_⟩
  · intro active
    -- Null in the conformal metric, which is also close to Minkowski.
    let G : ℋ (Mat 4) := S.localMetric (tensor g0) p
    have small := (patch.flat (y := p) (by vdom [hp])).val
    have approx : K.Bd (-10) (G.inv - mink 3) :=
      around_mink _ (Scale.Bd.of_dom small)
    have err := (approx.bil hm.1 hm.1).fine (d := 0) (by price)
    have omega : K.Bd 0 (S.omega x ^ 2) := by
      dominance only [(patch.omega cx).val]
    have null : K.Fine 0 (G.inv.bil M M) := by
      refine ((h.null active).smul omega).congr ?_
      evt [he, hd.ne_zero] with he hdet
      change _ = ((((S.omega (S.inv p)^2)⁻¹ • tensor g0 (S.inv p)).pull J).inv.bil
        (J.tp.mv N) (J.tp.mv N))
      rw [he, Mat.inv_pull, Mat.pull_bil, Mat.tp_inv, Mat.inv_mv_mv hdet, Mat.inv_smul, inv_inv,
        Mat.smul_bil]
    apply (null.sub err).congr
    evt []; rw [Mat.sub_bil, sub_sub_cancel]
  · intro d hb ha
    -- Apply the tangent test in this chart.
    refine (h.tangent hc he hb ?_).congr ?_
    swap
    · evt []
      change N ⬝ᵥ J.mv d = J.tp.mv N ⬝ᵥ d
      rw [← Mat.dot_tp_mv, dotProduct_comm]
    intro q hq
    have hw : K.Bd (-2*z) (S.inv q-x) := by
      apply (lip hr hq (by price)).congr
      evt [he]; rw [he]
    apply (ha _ (near h.has hw) hw).congr
    intro t _
    evt [patch.right (y := q) (by rw [cv_zero_iff]; vdom [hp, hq])] with hr
    change u (S.inv (S.coords (S.inv q) + H.val⁻¹ • _)) = _
    rw [hr, smul_comm H.val⁻¹ t, inv_smul_smul₀ H.pos.ne']

/-- Minkowski contact implies within widths of center. -/
public theorem contact (hg : OnBoard g)
    (hx : (Cell.view (Cell.gate g i)).has x) (hw : K.Bd 0 (minkWidth g i x)) :
    K.Bd (-a) (x - (Cell.gate g i).loc) := /-impl-/ by
  have : Ladder := inferInstance
  let S : ℋ Sill := sillAt g.addr i
  obtain ⟨patch, _, he, _⟩ := window hg hx
  change Sill.Patch S _ at patch
  change Ev (S.inv (S.coords x) = x) at he
  change K.Bd _ (H.val • S.coords x) at hw
  have hp : K.Bd (-a) (S.coords x - 0) := by
    simp only [sub_zero]
    dominance only [hw]
  have hc : Ev (S.coords S.x = 0) := patch.normal.mono fun h => h.center
  have hi := patch.left (x := S.x) (by simp only [sub_self]; exact cv_const)
  apply (lip patch.inv hp (by price)).congr
  evt [he, hc, hi]
  rw [he, ← hc, hi]
  exact congrArg _ (event_gate ..).symm

end Pel
end

/-! ## Gate case split for remainder cap arguments -/

open scoped EvRW

open Fifth

variable [Epoch]

/-- At a gate: either the interaction cell, or the leg of a specified port. -/
public theorem Cell.gate_split [Designed] {g : ℋ Gate}
    (hg : OnBoard g) {c : ℋ Cell} (hc : Ev c.Ok) (hv : Ev (c.vertex = .gate g.addr)) :
    Ev (c = Cell.gate g c.ep) ∨
      ∃ a : ℋ Addr, Ev (a ∈ g.ports) ∧ Ev (c = (Cell.gate g c.ep).sail a) := /-impl-/ by
  suffices h : Ev (c = Cell.gate g c.ep ∨ ∃ a ∈ g.ports, c = (Cell.gate g c.ep).sail a) by
    simpa only [Ev.or_iff, Ev.exists_iff, Ev.and_iff] using h
  evt [cellNet, hg, hc, hv]
  have hr : c.root = Cell.gate g c.ep := Cell.ext hv rfl rfl
  cases h : c.leg with
  | none => exact .inl ((Cell.root_eq h).symm.trans hr)
  | some p =>
    rw [← Cell.slots_gate hg c.ep, ← hr]
    have hp := hc.leg h
    refine .inr ⟨_, hp.root.slot, Cell.ext rfl ?_ rfl⟩
    exact h.trans (congrArg some hp.root.port.symm)

public theorem Cell.view_same {c d : ℋ Cell} (h : Ev (c = d)) :
    Cell.view c = Cell.view d := /-impl-/ by
  unfold Cell.view
  congr 1
  funext x
  apply propext
  evrw [h]
  exact .rfl

public theorem Cell.transfer_cap {g : ℋ Gate} {f : ℋ LF} {u : ℋ Feed} {c d : ℋ Cell} {y : ℝ}
    (h : Ev (c = d)) (cap : (Cell.view d).Cap y (LFRun g f u d .rem)) :
    (Cell.view c).Cap y (LFRun g f u c .rem) := /-impl-/ by
  rw [Cell.view_same h]
  exact cap.congr (h.mono fun h => by rw [h])

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
