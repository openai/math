module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.Hall.FifthScatterOptics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.GateRoot
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Gate.ScatterWeight
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthScatterCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneCalm
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Sill.ThirdTuneNormalAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.ThirdLensDuctUse
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBdRewriteMatrix
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamEventAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcLog

/-!
# Width events and actual gate rays

A width event chooses a cylinder event on the actual outgoing ray with
the correct label and clock time. In conformal coordinates this agrees
accurately with the width event, and similarly for the label of each
other slot there. Thus the Cast mismatch agrees modulo turns with the ideal one.

This file also verifies the gate chart estimates required by the tensor
launch formula. Finally, proves the symbol bounds on clipped weights
and their comparison to central coefficients (`Installed.weights`).
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.Hall

set_option autoImplicit false

open Fifth ER
open scoped Matrix

open Filter Topology
open scoped Accelerate

open scoped BdRewrite Dominance Est EvRW Price VDom

/-! ## Event accuracy -/

variable [Epoch] [Rigged]
variable {b : ℋ Hall} {i o : ℋ Addr} {w x : ℋ (X 4)}

/-- Pass to a fixed arity as needed. -/
theorem Installed.slice {k : ℋ Addr} (h : Installed b k) :
    ∃ (n : ℕ) (l : ℋ (Fin n → Addr)),
      Ev (b.row k = ⟨n, l, (b.row k).out⟩) ∧
      Collision.Reg K ⟨b.label ∘ l, b.label (b.row k).out⟩ ∧
      ∀ i, Ev (l i ∈ b.g.ins) := by
  obtain ⟨n, l, he⟩ := Far.Row.slice h.wf
  refine ⟨n, l, he, h.good.valid.clear.collision h.key he, fun i => ?_⟩
  evt [he, h.wf] with he w
  rw [he] at w
  exact w.in_mem i

variable {k : ℋ Addr}

theorem Good.root (h : Good b) : GateRoot b.cell b.g := GateRoot.cell h _

omit [Epoch] [Rigged] in
theorem portIn (hi : Ev (i ∈ b.g.ins)) : Ev (i ∈ b.g.ports) :=
  hi.mono fun h => Finset.mem_union_left _ h

omit [Epoch] [Rigged] in
theorem portOut (hi : Ev (i ∈ b.g.outs)) : Ev (i ∈ b.g.ports) :=
  hi.mono fun h => Finset.mem_union_right _ h

omit [Rigged] in
theorem loc [Cur] (b : Hall) : b.cell.loc = b.sill.x :=
  event_gate b.g.addr b.j

omit [Rigged] in
theorem center [Cur] (b : Hall) : b.cell.center = b.sill.time := by
  rw [Cell.center, vertexTime_eq, ← Cell.loc, loc]
  rfl

omit [Rigged] in
/-- Ray parameter ↔ clock, with Jacobian at the central rate. -/
theorem time_step [Cur] (b : Hall) (i : Addr) (w : X 4) (t : ℝ) :
    b.time (w + t • (b.label i).ray) = b.time w + (b.frame.rate i / H.val) * t := by
  simp only [time, frame, Mat.mv_add, Mat.mv_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

namespace Good
variable (h : Good b)
include h

local notation "D" => (b.tube i)

theorem rate (hi : Ev (i ∈ b.g.ports)) :
    K.Mag 0 (b.frame.rate i) ∧ Ev (0 < b.frame.rate i) :=
  h.root.rate hi

theorem proj (hi : Ev (i ∈ b.g.ports)) : K.Bd 0 (b.label i).proj :=
  (h.root.reg hi).proj

theorem labelAt_bd (hi : Ev (i ∈ b.g.ports)) {c : ℝ} (hw : K.Bd c w) : K.Bd c (b.labelAt i w) := by
  unfold labelAt
  est [h.proj hi]; price

theorem coframe : K.Bd 0 b.sill.coframe.inv := h.root.coframe

theorem time_bd {c : ℝ} (hw : K.Bd c w) :
    K.Bd (-a + c) (b.time w - b.cell.center) := by
  simp only [center, time, add_sub_cancel_left]
  est [h.coframe, show K.Lo a H.val from by dominance only]
  price

theorem clear (hi : Ev (i ∈ b.g.ports)) :
    Duct.Clear (D) (tensor g0) z z := Cell.clear (h.root.has hi)

theorem gated (hi : Ev (i ∈ b.g.ports)) : Gated (D) b.sill := h.root.gated hi

/-- Even beyond the gate, the same duct cannot revisit contact
without clock time also being close. -/
theorem contact (hi : Ev (i ∈ b.g.ports)) {t : ℋ ℝ} {y : ℋ (X 3)}
    (hq : Duct.Here D (X.cons t y))
    (hx : K.Bd (-a) ((D).emb (X.cons t y) - b.cell.loc)) :
    K.Bd (-a) (t - b.cell.center) := by
  simp only [loc] at hx
  simp only [center]
  have hg := h.gated hi
  have hz : K.Bd (-a) ((D).emb (X.cons t y) - (D).emb (X.cons b.sill.time 0)) := by
    vdom [hx, hg.center]
  have hm := (Cell.back_ball (h.root.has hi) hg.visits (by price [a_pos])
    (x := (D).emb (X.cons t y)) hz).2
  evrw [((h.clear hi).sound hq).back_eq] at hm
  simpa using hm.coord 0

end Good

/-- Allow width events even a little outside the subpower aperture,
to cover the full range of the clip. -/
structure Anchor (b : ℋ Hall) (o : ℋ Addr) (w : ℋ (X 4)) : Prop where
  good : Good b
  out : Ev (o ∈ b.g.outs)
  wide : K.Bd (0.0001*a) w

omit [Rigged] in
theorem Good.anchor (h : Good b) (ho : Ev (o ∈ b.g.outs)) (hw : K.Bd 0 w) :
    Anchor b o w :=
  ⟨h, ho, hw.mono (by price [a_pos])⟩

omit [Rigged] in
theorem Good.clipped (h : Good b) (ho : Ev (o ∈ b.g.outs)) (w : ℋ (X 4)) :
    Anchor b o (clip w) := by
  refine ⟨h, ho, ?_⟩
  dominance only [(clip_sym w).val]

namespace Anchor
variable (h : Anchor b o w)
include h

local notation "X₀" => (b.event o w)
local notation "Y₀" => (H.val⁻¹ • b.labelAt o w)
local notation "D₀" => (b.tube o)

omit [Rigged] in
theorem port : Ev (o ∈ b.g.ports) := portOut h.out

theorem time : K.Bd (-0.9999*a) (b.time w - b.cell.center) :=
  (h.good.time_bd h.wide).mono (by price)

theorem label : K.Bd (-0.9999*a) (Y₀) := by
  dominance only [h.good.labelAt_bd h.port h.wide]

theorem window : Cell.Window b.cell (b.time w) :=
  (Cell.window_center h.good.root.leg).close (by price [a_pos]) h.time

theorem opening : Cell.Opening (Y₀) :=
  Cell.opening (by price [a_pos]) h.label

theorem here : Duct.Here (D₀) (X.cons (b.time w) (Y₀)) :=
  h.window.here (h.good.root.has h.port) h.opening.bd'

theorem back_eq : Ev ((D₀).back X₀ = X.cons (b.time w) (Y₀)) :=
  ((h.good.clear h.port).sound h.here).back_eq

theorem labels : Ev ((D₀).labels X₀ = Y₀) := by
  unfold Duct.labels
  evrw [h.back_eq]
  exact .all (by simp)

theorem time_eq : Ev ((D₀).time X₀ = b.time w) := by
  unfold Duct.time
  evrw [h.back_eq]
  exact .all (by simp)

theorem loc {c : ℝ} (hc : 0 ≤ c) (hw : K.Bd c w) :
    K.Bd (-a+c) (X₀ - b.cell.loc) := by
  have hy : K.Bd (-a+c) Y₀ := by dominance only [h.good.labelAt_bd h.port hw]
  have hz : K.Bd (-a+c) (X.cons (b.time w) Y₀ - X.cons b.sill.time 0) := by
    have ht := h.good.time_bd hw
    simp only [center] at ht
    simp only [← X.cons_sub, sub_zero]
    est; simp
  have hg := h.good.gated h.port
  simp only [Hall.loc, event]
  vdom [hc, hg.center, hz, (h.good.clear h.port).lip hg.visits h.here]

theorem near (hi : Ev (i ∈ b.g.ports)) : Cell.Near b.cell (b.cell.port i) X₀ :=
  Cell.contact_near h.good.root.leg (h.good.root.has hi) (by price [a_pos])
    (h.loc (by price [a_pos]) h.wide)

theorem view : (Cell.view b.cell).has X₀ :=
  (h.near h.port).view (h.good.root.has h.port)

theorem slot_time (hi : Ev (i ∈ b.g.ports)) :
    Ev ((b.tube i).time X₀ = b.time w) := by
  evrw [Cell.view_clock h.good.root.leg h.view (h.good.root.has hi),
    ← Cell.view_clock h.good.root.leg h.view (h.good.root.has h.port)]
  exact h.time_eq

end Anchor

/-- Local input label of a slot at x. -/
def localAt [Cur] (b : Hall) (i : Addr) (x : X 4) : X 3 :=
  Cast.localIn b.cell i ((b.tube i).labels x)

/-- Accurate clock and one accurate label identify the event,
to high accuracy even in width units. See also `Anchor.coords`
and `Optical` (`Anchor.aligned`). -/
theorem Good.locate (h : Good b) (hi : Ev (i ∈ b.g.ports))
    (hx : (Cell.view b.cell).has x)
    (ht : Ev ((b.tube i).time x = b.time w))
    (hy : K.Bd (-0.99) (b.localAt i x - b.labelAt i w)) :
    K.Bd (-0.99) (H.val • b.sill.coords x - w) := by
  refine h.root.clock_near hi hx le_rfl ?_ hy
  change K.Bd (-0.99)
    (H.val * ((b.tube i).time x - b.sill.time) - b.sill.coframe.inv.mv w 0)
  evrw [ht]
  have hp [Cur] := mul_inv_cancel_left₀ H.pos.ne'
  simp only [time, add_sub_cancel_left, hp, sub_self]
  exact .zero

namespace Anchor
variable (h : Anchor b o w)
include h

local notation "X₀" => (b.event o w)

theorem coords : K.Bd (-0.99) (H.val • b.sill.coords X₀ - w) := by
  refine h.good.locate h.port h.view h.time_eq ?_
  have hy : Ev (b.localAt o X₀ = b.labelAt o w) := by
    unfold localAt
    evt [h.labels, h.good.born h.out] with hy hp
    rw [hy, hp.label, smul_inv_smul₀ H.pos.ne']
  evrw [hy]
  simp only [sub_self]
  exact .zero

theorem label_error (hi : Ev (i ∈ b.g.ports)) :
    K.Bd (-0.99) (b.localAt i X₀ - b.labelAt i w) := by
  unfold labelAt
  bdrew (occs := .pos [2]) [← h.coords] only [h.good.proj hi]
  exact h.good.root.label hi h.view

end Anchor

omit [Epoch] [Rigged] in
theorem cis_turn (x : ℝ) (n : ℤ) :
    Cast.cis (x + n * (2 * Real.pi)) = Cast.cis x := by
  rw [cis_add]
  unfold Cast.cis
  push_cast
  rw [mul_comm Complex.I (↑n * _), mul_assoc (↑n : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]

open Cast (cis) in
/-- Phase factor in the packet integrand (before flight). Carrier mismatch
and LF phase comparisons, allowing for whole turns. -/
theorem Installed.beat {e : ℋ LF} {m : ℋ (X 4 → ℝ)}
    (h : Installed b k) (hm : Phase b (b.row k) e m) (hw : K.Bd 0 w) :
    let x : ℋ (X 4) := b.event (b.row k).out w
    let ℓ : ℋ ℝ := b.legPhase (b.row k).out (b.labelAt (b.row k).out w) e
    K.Bd (-0.98) (cis (Cast.mismatch b.cell (b.row k) x + Cast.shiftSum b.cell (b.row k) e x) -
      cis ((b.row k).mismatch b.label b.g.chirp w + m w - ℓ)) := by
  intro x ℓ
  have ha := h.good.anchor h.out hw
  obtain ⟨n, hn⟩ := h.good.root.mismatch h.has
  let f : ℋ (X 4 → ℝ) := (b.row k).mismatch b.label b.g.chirp
  let w' : ℋ (X 4) := H.val • b.sill.coords x
  have he : K.Bd (-0.99)
      (Cast.mismatch b.cell (b.row k) x - f w' - n * (2 * Real.pi)) := .of_dom (hn x ha.view).val
  have hw' : K.Bd (-0.99 + χ) (f w' - f w) :=
    h.good.root.mismatch_near h.has hw (by norm_num) ha.coords
  let ψ : ℋ ℝ := f w + m w - ℓ
  have heq : Ev (cis (ψ + n * (2 * Real.pi)) = cis ψ) := .all (cis_turn ..)
  change K.Bd (-0.98) (_ - cis ψ)
  evrw [← heq]
  apply cis_cmp
  unfold ψ
  have : Ladder := inferInstance
  have hm : K.Bd (-0.98) (Cast.shiftSum b.cell (b.row k) e x + ℓ - m w) := hm.shift hw
  vdom [he, hw', hm]

/-! ## Chart control -/

omit [Epoch] [Rigged] in
theorem vanishes {S : Scale} {E : Type} [NormedAddCommGroup E]
    {x : ℋ E} {c : ℝ} (hc : c < 0) (hx : S.Bd c x) : Cv x 0 := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  change Ev (dist x 0 < ε)
  simp only [dist_zero_right]
  dominance only [hc, hx, hε]

namespace Good
variable (h : Good b)
include h

theorem patch : Sill.Patch b.sill (tensor g0) := h.root.patch

theorem halo (hx : (Cell.view b.cell).has x) : H.Bd (-0.998) (x - b.sill.x) :=
  h.root.halo hx

theorem halo_near (hx : (Cell.view b.cell).has x) : Cv (x - b.sill.x) 0 :=
  vanishes (by norm_num) (h.halo hx)

theorem omega (hx : (Cell.view b.cell).has x) : K.Mag 0 (b.sill.omega x) := by
  have hn := h.patch.normal.mono Sill.Normal.omega
  have hc : Sill.Calm b.sill.omega b.sill.x := fun _ hx => (h.patch.omega hx).drift
  have hl := hc.lip (h.halo_near hx) Gauge.Dom.self_norm
  dominance only [hn, hl, h.halo hx]

local notation "J" => (jac b.sill.coords x)
local notation "Ω" => (b.sill.omega x)
local notation "A" => (b.frame.ortho x)

section
variable (hx : (Cell.view b.cell).has x)
include hx

theorem jac_bd : K.Bd 0 (J) := by
  dominance only [(Sill.sym_jac (h.patch.coords (h.halo_near hx)).drift).val]

theorem jac_det : K.Mag 0 (J).det := by
  refine ⟨(h.jac_bd hx).det₀, ?_⟩
  dominance only [(h.patch.regular.at_of (h.halo_near hx)).det]

theorem ortho : K.Bd 0 (A) := by
  change K.Bd 0 (Ω • J)
  dominance only [h.omega hx, h.jac_bd hx]

theorem ortho_det : K.Mag 0 (A).det := by
  change K.Mag 0 (Mat.det (Ω • J))
  simp only [Mat.det_smul]
  dominance only [h.omega hx, h.jac_det hx]

theorem ortho_inv : K.Bd 0 (A).inv :=
  (h.ortho hx).mat_inv₀ (h.ortho_det hx).lo

theorem metric : K.Bd (-0.99) (tensor g0 x - b.sill.model x) := by
  have hm := (h.patch.error ((h.halo hx).mono (by norm_num))).val
  simp only [Pi.sub_apply] at hm
  dominance only [hm]

theorem metric' : K.Bd (-0.99) (tensor g0 x - (mink 3).pull (A)) := by
  change K.Bd (-0.99) (tensor g0 x - (mink 3).pull (Ω • J))
  simpa [Mat.pull, Sill.model, smul_smul, pow_two] using h.metric hx

variable (hi : Ev (i ∈ b.g.ports))
include hi

local notation "L" => (b.label i)
local notation "D" => (b.tube i)

theorem cov : K.Bd (-0.99) ((D).cov x - (J).tp.mv (L).cov) := by
  have hh : K.Bd (-1 + eps0 / 2) ((D).cov x - (J).tp.mv (L).cov) :=
    .of_dom (((h.root.interface hi).cov ((h.halo hx).mono (by norm_num))).val)
  have : Ladder := inferInstance
  exact hh.mono (by price)

theorem cov' : K.Bd (-0.99)
    ((D).cov x - b.frame.invOmega x • (A).tp.mv (L).cov) := by
  have he : Ev (b.frame.invOmega x • (A).tp.mv (L).cov = (J).tp.mv (L).cov) := by
    evt [(h.omega hx).lo.ne_zero] with h
    change (Ω)⁻¹ • (Mat.tp (Ω • J)).mv (L).cov = _
    rw [Mat.tp_smul, Mat.smul_mv, inv_smul_smul₀ h]
  evrw [he]
  exact h.cov hx hi

theorem inside : Duct.Inside (D) x :=
  Cell.view_inside hx (h.root.has hi)

omit hx hi in
theorem window_bd {u : ℋ ℝ} (hu : Cell.Window b.cell u) :
    H.Bd (-0.997) (u - b.sill.time) := by
  simp only [← center]
  dominance only [a_pos, hu.bd_center h.root.leg]

theorem slot_window : Cell.Window b.cell ((D).time x) :=
  Cell.view_window hx (h.root.has hi)

theorem slot_label : H.Bd (-0.997) ((D).labels x) := by
  have hm : K.Bd (-0.998*a) ((D).labels x) := Cell.view_labels hx (h.root.has hi)
  dominance only [hm, a_pos]

theorem sound :
    Ev ((D).time =ᶠ[𝓝 ((D).emb ((D).back x))] b.sill.clock) ∧
      Duct.Sound (D) (tensor g0) ((D).back x) (0.99*a) (0.99*a) :=
  (h.gated hi).near (h.inside hx hi).here
    ((h.window_bd (h.slot_window hx hi)).mono (by norm_num))

/-- The actual ray vector, to high accuracy.
Test the model velocity v by lowering with the true metric G.
This recovers the carrier covector to high accuracy, since
in the conformal model lowering gives exactly the model covector. -/
theorem velocity : K.Bd (-0.99)
    ((D).k (tensor g0) x - ((Ω)^2)⁻¹ • (J).inv.mv (L).ray) := by
  let v : ℋ (X 4) := ((Ω)^2)⁻¹ • (J).inv.mv (L).ray
  let G : ℋ (Mat 4) := tensor g0 x
  have hv : K.Bd 0 v := by
    have hy : K.Bd 0 ((J).inv.mv (L).ray) :=
      ((h.jac_bd hx).mat_inv₀ (h.jac_det hx).lo).mv₀ (h.root.reg hi).ray.bd
    unfold v
    dominance only [hy, h.omega hx]
  have hd : Ev (G.det ≠ 0) :=
    (h.patch.temporal ((h.halo hx).mono (by norm_num))).mono fun h =>
      h.eventually_temporal.self_of_nhds.lorentz.det
  have hn : K.Bd 0 G.inv := by
    have hz := (h.sound hx hi).2.metric_inv.val
    evrw [(h.inside hx hi).eq] at hz
    unfold G
    dominance only [hz]
  have he : Ev ((b.sill.model x).mv v = (J).tp.mv (L).cov) := by
    evt [(h.omega hx).lo.ne_zero, (h.jac_det hx).lo.ne_zero] with hp hd
    dsimp only [v]
    rw [Sill.model, Mat.smul_mv, Mat.mv_smul, smul_inv_smul₀ (pow_ne_zero 2 hp), Mat.pull,
      Mat.mm_mv, Mat.mm_mv, Mat.mv_inv_mv hd, mink_mv]
    simp [Label.ray, Label.cov]
  have hdif : K.Bd (-0.99) ((D).cov x - G.mv v) := by
    unfold G
    bdrew [h.metric hx] only [hv]
    evrw [he]
    exact h.cov hx hi
  apply (hn.mv₀ hdif).congr
  evt [hd]
  rw [Mat.mv_sub, Mat.inv_mv_mv hd]
  rfl

omit [Epoch] [Rigged] h hx hi in
/-- The true k's clock component. Differentiate along the duct:
the clock identity is exact, so this amounts to the actual speed. -/
private theorem speed_aux {d : Duct} {s : Sill} {q : X 4} {g : X 4 → Mat 4}
    (hw : d.Works g q) (hc : d.time =ᶠ[𝓝 (d.emb q)] s.clock)
    (he : DifferentiableAt ℝ d.emb q)
    (hs : DifferentiableAt ℝ s.coords (d.emb q)) :
    s.coframe.inv.mv ((jac s.coords (d.emb q)).mv (d.k g (d.emb q))) 0 =
      d.k g (d.emb q) 0 / d.speed q := by
  let P : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let C := P.comp s.coframe.inv.clm
  have hm : (fun p => C ((s.coords ∘ d.emb) p)) =ᶠ[𝓝 q] fun p => P p - s.time := by
    filter_upwards [hw.back, hc.comp_tendsto he.continuousAt] with p hb hc
    change d.back (d.emb p) = p at hb
    change P (d.back (d.emb p)) = s.time + _ at hc
    rw [hb] at hc
    exact (eq_sub_iff_add_eq').mpr hc.symm
  have ht := pd_congr 0 hm
  rw [pd_clm _ C (hs.comp _ he),
    pd_sub _ P.differentiableAt (differentiableAt_const _), pd_const, sub_zero] at ht
  unfold pd at ht
  rw [fderiv_comp q hs he, P.fderiv] at ht
  change C ((fderiv ℝ _ _) (pd 0 d.emb q)) = axis (X 4) 0 0 at ht
  rw [axis_apply, ite_eq_left rfl, ← jac_mv] at ht
  conv_lhs => rw [hw.tangent, Mat.mv_smul, Mat.mv_smul]
  change _ * C _ = _
  rw [ht, mul_one]

theorem speed_eq :
    Ev (Cast.speed (D) x = b.sill.coframe.inv.mv ((J).mv ((D).k (tensor g0) x)) 0) := by
  obtain ⟨hc, hs⟩ := h.sound hx hi
  have hd := (h.patch.coords (h.halo_near hx)).uc.diff le_top
  evt [hs.works, hs.emb.diff le_top, hc, hd, (h.inside hx hi).eq]
    with hw he hc hd hb
  have hl := speed_aux hw hc he (by rwa [hb])
  rw [hb] at hl
  exact hl.symm

open scoped ActualSize in
/-- Consequently, speed agrees with model: rate divided by Ω². -/
theorem speed : K.Bd (-0.99)
    (Cast.speed (D) x - b.frame.invOmega x ^ 2 * b.frame.rate i) := by
  evrw [h.speed_eq hx hi]
  bdrew [h.velocity hx hi] only [h.jac_bd hx, h.coframe]
  refine Scale.Bd.zero.congr ?_
  evt [(h.jac_det hx).lo.ne_zero] with hd
  rw [Mat.mv_smul, Mat.mv_inv_mv hd, Mat.mv_smul, ← inv_pow]
  exact (sub_self _).symm

end

theorem chart_match (hx : (Cell.view b.cell).has x) : Cast.Match b.g b.j x b.frame := by
  have hp : ∀ {i : ℋ Addr}, Ev (i ∈ b.cell.slots) → Ev (i ∈ b.g.ports) := by
    intro i hi
    evrw [← h.root.slots]
    exact hi
  exact {
    ortho := h.ortho hx
    det := h.ortho_det hx
    invOmega := by
      change K.Mag 0 (b.sill.omega x)⁻¹
      dominance only [h.omega hx]
    metric := h.metric' hx
    rate := fun hi => (h.rate (hp hi)).1
    cov := fun hi => h.cov' hx (hp hi)
    time := fun hi => h.speed hx (hp hi)
  }

end Good

/-! ## Nominal relays at a gate -/

namespace Good
variable [RailLaw] (h : Good b) (hi : Ev (i ∈ b.g.ports)) (hx : (Cell.view b.cell).has x)
include h hi hx

local notation "D" => (b.tube i)
local notation "P" => (b.pad i)
local notation "t₁" => (b.sill.time)
local notation "t₂" => (Duct.time (D) x)
local notation "y₀" => (Duct.labels (D) x)

theorem adapted :
    Adapted ((P).stage (D) t₂ y₀) (b.label i) (b.frame.ortho x) := by
  have he : Ev (X.cons t₂ y₀ = (D).back x) := .all (X.cons_tail _)
  have hu := (h.inside hx hi).here.congr (he.mono Eq.symm)
  have ht := (h.ends hi).stage hu
    (h.window_bd (h.slot_window hx hi)) (h.slot_label hx hi)
  evrw [he, (h.inside hx hi).eq] at ht
  exact ht

/-- Both directions of the short relay between seat and event obey
the polarized transmission law. For the weight formula we also need
variation control. -/
theorem short {u v : ℋ ℝ} (hu : Cell.Window b.cell u) (hv : Cell.Window b.cell v) :
    Relay.Passing ((P).short (D) u v y₀) 0 ∧
    H.Bd (-0.0001) (((P).short (D) u v y₀).weight - 1) ∧
    K.g.Sym ⊤ (fun x : ℝ × ℝ × X 3 => ((P).short (D) x.1 x.2.1 x.2.2).weight)
      (u, v, y₀) (fun _ => H.val ^ (0.995 : ℝ)) 1 := by
  have hp := h.root.has hi
  have hy := Cell.view_labels hx hp
  exact (h.ends hi).short (hu.here hp hy) (hv.here hp hy)
    (h.window_bd hu) (h.window_bd hv) (h.slot_label hx hi)

omit hi hx [RailLaw] in
theorem seat_window : Cell.Window b.cell t₁ :=
  (Cell.window_center h.root.leg).congr (.all b.center)

theorem into : Relay.Passing (b.into i x) 0 :=
  (h.short hi hx h.seat_window (h.slot_window hx hi)).1

theorem back : Relay.Passing (b.back i x) 0 :=
  (h.short hi hx (h.slot_window hx hi) h.seat_window).1

end Good

/-! ## Symbol bounds in clipped coordinates

Drift, at scale H^(-.995), propagates cleanly through the maps
generating weight evaluations. Each use of a duct chart here is
very close to the gate.
-/

open scoped EstAuto

/-- Variation of event parameters in width coordinates. -/
abbrev Drift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℋ (X 4 → E)) (w : ℋ (X 4)) : Prop :=
  K.g.Drift ⊤ f w (fun _ => 1) (K.val ^ (-(0.995*a)))

namespace Good
variable (h : Good b) (ho : Ev (o ∈ b.g.outs)) (w : ℋ (X 4))
include h

theorem time_drift : Drift (fun w => b.time (clip w)) w := by
  have hc := clip_sym w
  have hA := h.coframe.dom
  have : Ladder := inferInstance
  unfold Drift time
  refine Gauge.Drift.add (.const _) ?_
  est

include ho

theorem y_drift : Drift (fun w => H.val⁻¹ • b.labelAt o (clip w)) w := by
  have hc := clip_sym w
  have hA := (h.proj (portOut ho)).dom
  have : Ladder := inferInstance
  unfold Drift labelAt
  est

theorem event_drift : Drift (fun w => b.event o (clip w)) w := by
  let f : ℋ (X 4 → X 4) := fun w => X.cons (b.time (clip w)) (H.val⁻¹ • b.labelAt o (clip w))
  have hf : Drift f w := by
    refine Gauge.Drift.pi ?_
    intro j
    cases j using Fin.cases with
    | zero => exact h.time_drift w
    | succ j => exact (h.y_drift ho w).coord j
  have ha := h.clipped ho w
  have hc : 0.99*a ≤ 0.995*a := by price [a_pos]
  have he := (h.sound ha.view ha.port).2
  evrw [ha.back_eq] at he
  refine ((he.cost hc hc).emb_drift le_rfl).comp (f := f) (x := w) (hf.fits ?_)
  intro j
  simp only [Duct.cap, ite_self]
  dominance only

theorem slot_drift (hi : Ev (i ∈ b.g.ports)) :
    Drift (fun w => (b.tube i).time (b.event o (clip w))) w ∧
    Drift (fun w => (b.tube i).labels (b.event o (clip w))) w := by
  let f : ℋ (X 4 → X 4) := fun w => b.event o (clip w)
  have hx := (h.clipped ho w).view
  have hc : 0.99*a ≤ 0.995*a := by price [a_pos]
  have hd := ((h.sound hx hi).2.cost hc hc).back_drift
  evrw [(h.inside hx hi).eq] at hd
  have hb : Drift (fun w => (b.tube i).back (f w)) w :=
    hd.comp (f := f) (x := w)
      ((h.event_drift ho w).fits (by intro; dominance only))
  exact ⟨hb.coord 0, Gauge.Drift.pi fun j => hb.coord j.succ⟩

end Good

section
omit [Rigged]
/-- Weight factor: cap zero; close to central. -/
private structure Approx (w : ℋ (X 4)) (f : ℋ (X 4 → ℂ)) (c : ℋ ℂ) : Prop where
  sym : K.g.Sym ⊤ f w (fun _ => 1) 1
  close : H.Bd (-0.0001) (f w - c)

namespace Approx
variable {f g : ℋ (X 4 → ℂ)} {c d : ℋ ℂ}

private theorem congr (h : Approx w f c) (he : Ev (f = g)) (hc : Ev (c = d)) :
    Approx w g d where
  sym := by evrw [← he]; exact h.sym
  close := by evrw [← he, ← hc]; exact h.close

private theorem const (hc : K.Bd 0 c) : Approx w (fun _ => c) c := by
  refine ⟨.const (by dominance only [hc]), ?_⟩
  simp only [sub_self]
  exact .zero

private theorem mul (h : Approx w f c) (k : Approx w g d) :
    Approx w (fun x => f x * g x) (c * d) := by
  refine ⟨by simpa only [one_mul] using h.sym.mul k.sym, ?_⟩
  bdrew [h.close, k.close] only [a_pos, h.sym.val, k.sym.val]
  simp only [sub_self]
  exact .zero

private theorem leaf {n : ℕ} (j : Fin n) (h : Approx w f 1) :
    Approx w (fun x => Far.signAct j (f x)) 1 := by
  unfold Far.signAct
  split
  · have he : K.g.Sym ⊤ (fun x => star (f x)) w (fun _ => 1) 1 :=
      h.sym.clm Complex.conjCLE.toContinuousLinearMap
    refine ⟨he, ?_⟩
    intro c hc
    evt [h.close c hc] with hc
    rw [← star_one (R := ℂ), ← star_sub, norm_star]
    exact hc
  · exact h

private theorem prod {ι : Type} (s : Finset ι) (f : ℋ (ι → X 4 → ℂ))
    (hf : ∀ i, Approx w (f i) 1) :
    Approx w (fun x => ∏ i ∈ s, f i x) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact const (by dominance only)
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi, one_mul] using mul (hf i) ih

private theorem coord {f : ℋ (X 4 → Amp)} {c : ℋ Amp}
    (hf : K.g.Sym ⊤ f w (fun _ => 1) 1) (hc : H.Bd (-0.0001) (f w - c))
    (i : ℋ Hel) :
    Approx w (fun x => f x i) (c i) := by
  refine ⟨?_, hc.coord i⟩
  obtain ⟨j, hj⟩ := Ev.exists_const i
  evrw [hj]
  exact hf.apply _

end Approx

end

variable [RailLaw]

namespace Good
variable (h : Good b) (ho : Ev (o ∈ b.g.outs)) (w : ℋ (X 4))
include h ho

/-- Short relay weight: cap zero in clipped width coordinates by drift
composed into `short`. Close to one. -/
private theorem short_approx (hi : Ev (i ∈ b.g.ports)) (j : ℋ Hel) :
    Approx w (fun z => (b.into i (b.event o (clip z))).weight j) 1 ∧
    Approx w (fun z => (b.back i (b.event o (clip z))).weight j) 1 := by
  have hx := (h.clipped ho w).view
  let C : ℋ (X 4 → ℝ) := fun _ => b.sill.time
  let T : ℋ (X 4 → ℝ) := fun z => (b.tube i).time (b.event o (clip z))
  let Y : ℋ (X 4 → X 3) := fun z => (b.tube i).labels (b.event o (clip z))
  have c : Drift C w := Gauge.Drift.const _
  obtain ⟨t, y⟩ : Drift T w ∧ Drift Y w := h.slot_drift ho w hi
  have pair (u v : ℋ (X 4 → ℝ)) (hu : Drift u w) (hv : Drift v w)
      (bu : Cell.Window b.cell (u w)) (bv : Cell.Window b.cell (v w)) :
      Approx w (fun z => ((b.pad i).short (b.tube i) (u z) (v z) (Y z)).weight j) 1 := by
    obtain ⟨_, he, hs⟩ := h.short hi hx bu bv
    exact Approx.coord
      (hs.comp (x := w) (f := fun z => (u z, v z, Y z))
        ((hu.prodMk (hv.prodMk y)).fits (by intro; dominance only)))
      he j
  have bs := h.slot_window hx hi
  exact ⟨pair C T c t h.seat_window bs, pair T C t c bs h.seat_window⟩

/-- Same with wire (or factor one). Compared here with the
ideal coefficient, not one. -/
private theorem factor_approx (j : ℋ Hel) :
    Approx w (fun z => b.factor o (b.labelAt o (clip z)) j) (Prism.centralFactor b.g o j) := by
  by_cases hw : Ev (o ∈ b.g.links)
  · have hy := (h.clipped ho w).label
    have hc := RailLaw.wire b.j ((h.linked hw).mono Linked.wire)
      (y := H.val⁻¹ • b.labelAt o (clip w)) (by dominance only [hy, a_pos])
    have ha := Approx.coord
      (hc.weight.comp (x := w) (f := fun z => H.val⁻¹ • b.labelAt o (clip z))
        ((h.y_drift ho w).fits (by intro; dominance only)))
      hc.coeff j
    refine ha.congr ?_ ?_
    · exact hw.mono fun hw => funext fun _ => (ite_eq_left hw).symm
    · evt [hw, h.linked hw] with hw hb
      simp only [Prism.centralFactor, ite_eq_left hw, hb.tx]
  · have hw := Ev.not_iff.mpr hw
    refine (Approx.const (c := 1) (by dominance only)).congr ?_ ?_
    · exact hw.mono fun hw => funext fun _ => (ite_eq_right hw).symm
    · exact hw.mono fun hw => (ite_eq_right hw).symm

end Good

private theorem Installed.approx (h : Installed b k)
    (w : ℋ (X 4)) (hv : ℋ (Fin (b.row k).n → Hel)) (ho : ℋ Hel) :
    Approx w (fun z => b.weight (b.row k) z hv ho)
      (Prism.centralFactor b.g (b.row k).out ho * ((b.row k).collision b.label).coeff hv ho) := by
  -- Extend hv for convenience changing arity.
  let hv' : ℋ (ℕ → Hel) := fun i => if h : i < (b.row k).n then hv ⟨i, h⟩ else .pos
  have he : Ev (hv = fun i => hv' i.val) := .all (funext fun i => by simp [hv'])
  obtain ⟨n, l, hl, coll, leaf⟩ := h.slice
  let v : ℋ (Fin n → Hel) := fun i => hv' i.val
  have hf := h.good.factor_approx h.out w ho
  have hb := (h.good.short_approx h.out w (portOut h.out) ho).2
  have hp := Approx.prod Finset.univ (w := w) (fun (i : Fin n) x =>
    Far.signAct i ((b.into (l i) (b.event (b.row k).out (clip x))).weight (v i))) fun i =>
      Approx.leaf i (h.good.short_approx h.out w (portIn (leaf i)) (v i)).1
  have hm := ((hf.mul hb).mul (Approx.const ((coll.coeff_bd.coord v).coord ho))).mul hp
  simp only [mul_one] at hm
  refine hm.congr ?_ ?_ <;> evt [he, hl] <;> rw [he, hl] <;> rfl

theorem Installed.weight_band (h : Installed b k)
    (hv : ℋ (Fin (b.row k).n → Hel)) (ho : ℋ Hel) :
    (View.all K (X 4)).Band 0 0 0 (fun z => b.weight (b.row k) z hv ho) := by
  rw [View.band_zero_all le_rfl]
  intro w
  simpa only [Real.rpow_zero] using (h.approx w hv ho).sym

omit [RailLaw] in
theorem weight_eq (b : ℋ Hall) (k : ℋ Addr) :
    Ev (b.weight (b.g.recipe.row k) = b.g.weight k) :=
  (period b.j).mono fun h => (h.weight_zero ..).symm

theorem Installed.weights (hi : Installed b k) :
    Prism.Weights b.g k := by
  have ok : Ev ((b.row k).collision b.label).Ok := by
    evt [hi.good.valid.clear.collisions_ok, hi.key] with h hk
    exact h _ hk
  have he := weight_eq b k
  constructor
  · intro hv ho
    evrw [← he]
    exact hi.weight_band hv ho
  · intro hv ho w
    evrw [← he]
    change K.Bd (-(0.0001*a))
      (b.weight (b.row k) w hv ho - Prism.centralFactor b.g (b.row k).out ho *
        ((b.row k).collision b.label).coeff hv ho)
    dominance only [(hi.approx w hv ho).close]
  · evt [he, ok]
    intro z i
    rw [← he, Hall.weight]
    simp only [ok.coeff_flip, mul_zero, zero_mul]
  · evt [he, ok]
    intro z i j
    rw [← he, Hall.weight]
    simp only [ok.coeff_zero, mul_zero, zero_mul]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.Hall
