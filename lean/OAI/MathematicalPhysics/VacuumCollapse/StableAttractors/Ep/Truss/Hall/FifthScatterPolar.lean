module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.Hall.FifthScatterOptics
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Prism.FifthScatterPrintPolar
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthScatterPrintedLaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamGrabAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Duct.FourthRaysDeliveryAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarRegAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstPi
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstCLM
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochPrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom

/-!
# Probes

After launch we need:

* Delivery through a wire and application of a socket splitter.
* Delivery to a print patch and reading on a print frame.

Here we provide the corresponding probes (defined in `Optics`).
These already factor in the LF phase of the flight cell; for the print
cell itself we wait to put its LF phase in at the end.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.Hall

set_option autoImplicit false

open Fifth ER
open scoped Matrix Accelerate

open scoped Dominance EvRW Price VDom

variable [Epoch]
variable [Rigged] {b : ℋ Hall} {o : ℋ Addr} {x : ℋ (X 4)}
variable [RailLaw]

/-! ## Probe to wire receipt -/

/-- At a width receipt label: label alignment; a probe by reading
after model propagation; damping of debris there. -/
theorem Good.receipt (h : Good b) (ho : Ev (o ∈ b.g.links)) (e : ℋ LF)
    {l : ℋ (X 3)} (hl : K.Bd 0 l) :
    let S : ℋ Splitter := (b.g.sends o).splitter l
    let Y : ℋ (X 3) := (b.g.tx o).back l
    K.Bd 0 Y ∧
    Ev (Cast.localOut (b.flight o) o (H.val⁻¹ • Y) = l) ∧
    Probe b o Y e (S.read.comp (b.receive o Y e)) ∧
    ∀ v : ℋ (Ten ℂ), K.Bd 0.001 v → K.Bd (-1) (S.debris (b.receive o Y e v)) := by
  intro S Y
  have link := h.linked ho
  have hp := link.mono Linked.wire
  have tx : Tx.Reg K (b.g.tx o) := by
    evrw [link.mono Linked.tx]
    exact tx_reg hp
  have hy : K.Bd 0 Y := tx.back hl
  refine ⟨hy, ?_, ?_⟩
  · evt [link, tx.ok] with link ok
    rw [link.label_out, smul_inv_smul₀ H.pos.ne']
    exact ok.go_back _

  -- Cable splitter and exact relay identities
  let r : ℋ Relay := long (b.g.port o) b.j (H.val⁻¹ • Y)
  let c : ℋ ℂ := Cast.cis (b.legPhase o Y e)
  have hc : K.Bd 0 c := (cis_mag _).bd
  have hs : Ev (S = r.splitter) := h.sends ho hl
  have eq : Ev (∀ v, b.receive o Y e v = c • r.send v) := by
    evt [link]
    intro v
    rw [receive, link.ref]
    simp only [smul_apply, ferry_apply, r, long, relay_send, c]
  have cab := RailLaw.wire b.j hp
    (by dominance only [hy, a_pos] : H.Bd (-0.998) (H.val⁻¹ • Y))
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · evt [eq, hs, cab.splits, cab.passing.polar, ho] with eq hs splits pol ho
    change r.Splits r.splitter at splits
    change r.Polar at pol
    intro v hv j
    have he : b.factor o Y j = r.weight j := ite_eq_left ho
    rw [hs, ContinuousLinearMap.comp_apply, eq, map_smul, splits.1,
      Pi.smul_apply, (pol _ hv).2, smul_eq_mul, ← mul_assoc, he]
    rfl
  · have hr : K.Bd 0 r.splitter.read := .of_dom (by simpa only [Real.rpow_zero] using cab.read.val)
    refine .of_clm fun v hv => ?_
    refine ((hr.clm_apply (hc.smul (cab.passing.send hv))).mono (by price)).congr ?_
    evt [hs, eq]
    rw [hs, ContinuousLinearMap.comp_apply, eq]
  · intro v hv
    refine ((hc.smul (cab.damps hv)).mono (by price)).congr ?_
    evt [hs, eq]
    rw [eq, hs, map_smul]

/-! ## Print frames and the probe for printing -/

/-- A port and a point near its print event. -/
structure Photo (p : ℋ Port) (k : ℋ Bool) (j : ℋ ℤ) (x : ℋ (X 4)) : Prop where
  prints : Ev (board.Prints p k)
  close : K.Bd (-z) (x - Ep.event (.print k) j)

variable {p : ℋ Port} {k : ℋ Bool} {j : ℋ ℤ}

omit [RailLaw] in
theorem epoch_mag {c : ℋ Cell} (hc : Ev c.Ok) (hl : Ev (c.leg = none))
    {t : ℋ ℝ} (ht : Cell.Window c t) :
    K.Mag 0 (Real.exp (t - mark c.ep)) := by
  have hb : Ev (|t - c.center| < 1) := by
    dominance only [a_pos, ht.bd_center hl]
  have he : Ev (Real.exp (-2) ≤ Real.exp (t-c.lo) ∧ Real.exp (t-c.lo) ≤ Real.exp 2) := by
    evt [hl, hb, Cell.cut_small] with hl hb hc
    simp only [Cell.lo, ite_eq_left hl, Real.exp_le_exp]
    price [Cell.cut_pos]
  have h0 : K.Mag 0 (Real.exp (t-c.lo)) := by
    vdom [he, Real.exp_pos (-2)]
  have eq : Ev (Real.exp (t-mark c.ep) =
      Real.exp (t-c.lo) * Real.exp (c.lo-mark c.ep)) := by
    exact .all (by simp [← Real.exp_add])
  evrw [eq]
  dominance only [h0, (SceneOK.bounds hc).lo_epoch]

namespace Photo
variable (h : Photo p k j x)
include h

/- We use three clock readings at label y₀ on the ray to x:
`t₁` center of birth cell c₁, `t₂` center of print cell c₂, `t₃` time at x.
Put each within sublog of the marker, and the first two before
`t₃ + 1`, to bound propagation to x from either center. -/

local notation "c₁" => (Cell.int p.birth j)
local notation "c₂" => (Cell.print k j)
local notation "d₀" => (duct p j)
local notation "t₁" => (Sill.time (Pad.sill (here p j)))
local notation "t₂" => (Cell.center c₂)
local notation "t₃" => (Duct.time d₀ x)
local notation "y₀" => (Duct.labels d₀ x)

section
omit [Rigged] [RailLaw]

theorem out : Ev (board.HasOut p) := h.prints.mono fun h => h.1

theorem born : Ev ((c₁).Has p) :=
  h.out.mono fun h => ⟨⟨h, .inl rfl⟩, .inl rfl⟩

theorem has : Ev ((c₂).Has p) :=
  h.prints.mono fun h => ⟨⟨h.1, .inr (by rw [Board.arrival, h.2]; rfl)⟩, .inl rfl⟩

theorem tube : Ev ((c₂).tube p = d₀) := by
  evt [h.prints] with hp
  simp [Cell.tube, Cell.birthEp, Board.shift, hp.2, Cell.print, Cell.int]

omit h in
theorem born_eq (p : ℋ Port) (j : ℋ ℤ) :
    Ev ((Cell.int p.birth j).tube p = duct p j) :=
  .all (by simp [Cell.int, Cell.tube, Cell.birthEp])

omit h in
theorem time_eq (p : ℋ Port) (j : ℋ ℤ) :
    Ev ((Cell.int p.birth j).center = (here p j).sill.time) :=
  .all (center_flight p j)

end

section
omit [RailLaw]

theorem close_loc : K.Bd (-a) (x - (c₂).loc) := by
  have : Ladder := inferInstance
  exact h.close.mono (by price)

theorem near : Cell.Near c₂ p x :=
  Cell.contact_near (.all rfl) h.has (by price [a_pos]) h.close_loc

theorem view : (Cell.view c₂).has x := h.near.view h.has

theorem inside : Duct.Inside d₀ x := by
  evrw [← h.tube]
  exact h.near.inside h.has

theorem window : Cell.Window c₂ t₃ := by
  evrw [← h.tube]
  exact h.near.window

theorem label : K.Bd (-a) y₀ := by
  evrw [← h.tube]
  exact (Cell.contact_coords (.all rfl) h.has le_rfl (by price [a_pos]) h.close_loc).2.2

/-- A usable clock reading along this print ray: in the duct,
and within sublog of the epoch marker. -/
private structure Stop (p : ℋ Port) (j : ℋ ℤ) (x : ℋ (X 4)) (t : ℋ ℝ) : Prop where
  here : Duct.Here (duct p j) (X.cons t ((duct p j).labels x))
  mag : K.Mag 0 (Real.exp (t - mark j))

private theorem stop {c : ℋ Cell} (hp : Ev (c.Has p)) (hl : Ev (c.leg = none))
    (he : Ev (c.ep = j)) (hd : Ev (c.tube p = d₀))
    {t : ℋ ℝ} (ht : Cell.Window c t) :
    Stop p j x t := by
  have here := ht.here hp (h.label.mono (by price [a_pos]))
  have mag := epoch_mag (Cell.ok_of_has hp) hl ht
  evrw [hd] at here
  evrw [he] at mag
  exact ⟨here, mag⟩

private theorem first : Stop p j x t₁ :=
  h.stop h.born (.all rfl) (.all rfl) (born_eq p j)
    ((Cell.window_center (.all rfl)).congr (time_eq p j))

private theorem second : Stop p j x t₂ :=
  h.stop h.has (.all rfl) (.all rfl) h.tube (Cell.window_center (.all rfl))

private theorem last : Stop p j x t₃ :=
  h.stop h.has (.all rfl) (.all rfl) h.tube h.window

theorem earlier₂ : Ev (t₂ ≤ t₃ + 1) := by
  vdom [h.window.bd_center (.all rfl), a_pos]

theorem earlier₁ : Ev (t₁ ≤ t₃ + 1) := by
  evrw [← time_eq p j]
  have hb := (Cell.duct_bounds h.born).birth_new (.all ⟨rfl, rfl⟩)
  have ht := (Cell.duct_bounds h.has).born
  evrw [born_eq p j] at hb
  evrw [h.tube] at ht
  evt [hb, ht, h.earlier₂] with hb ht he
  rw [Cell.lo, ite_eq_left (show (c₂).leg = none from rfl), sub_add_cancel, hb] at ht
  exact ht.trans he

theorem delivery : Duct.Delivery d₀ frozenStar g0 := Cell.delivery_duct _ h.out

private theorem gain {u : ℋ ℝ} (hu : Stop p j x u) :
    K.Mag 0 (Real.exp (t₃-u)) := by
  have e : Ev (Real.exp (t₃-u) = Real.exp (t₃-mark j) / Real.exp (u-mark j)) :=
    .all (by simp [← Real.exp_sub])
  evrw [e]
  dominance only [h.last.mag, hu.mag]

open scoped Matrix.Norms.Elementwise

private theorem ferry_bd {u : ℋ ℝ} (hu : Stop p j x u) (he : Ev (u ≤ t₃ + 1)) :
    K.Bd 0.00001 (ferry d₀ u t₃ y₀) := by
  have : Ladder := inferInstance
  have hr := (Cell.duct_bounds h.has).radius
  evrw [h.tube] at hr
  have ha : K.Bd 0.00001 ((d₀).prop .red frozenStar g0 u t₃ y₀) := by
    have ht := (h.delivery.prop_sym_all hu.here h.last.here
      (by price) le_rfl h.delivery.clear (hr.mono (by price)) ⟨1, he⟩ .red).val
    simp only [Duct.size] at ht
    dominance only [ht, h.gain hu]
  have hb : K.Bd 0.00001 (sailMap d₀ u t₃ y₀) := by
    refine .pi fun i => .pi fun j => ?_
    intro c hc
    simpa [sailMap] using ((ha.coord i).coord j) c hc
  refine .of_clm fun v hv => ?_
  change K.Bd _ (sailMap d₀ u t₃ y₀ *ᵥ v)
  refine .pi fun i => ?_
  refine .sum Finset.univ (f := fun j => sailMap d₀ u t₃ y₀ i j * v j) fun j _ => ?_
  exact (((hb.coord i).coord j).mul (hv.coord j)).mono (add_zero _).le

/-- Short continuation over the print cell. -/
def expose [Cur] (p : Port) (k : Bool) (j : ℤ) (x : X 4) : Ten ℂ →L[ℂ] Ten ℂ :=
  let d := duct p j
  ferry d (Cell.print k j).center (d.time x) (d.labels x)

theorem light : K.Bd 0.00001 (expose p k j x) := h.ferry_bd h.second h.earlier₂

omit h [Rigged] in
private theorem send_eq [Cur] (p : Port) (j : ℤ) (x : X 4) (v : Ten ℂ) :
    (lengthen p j x).send v =
      ferry (duct p j) (here p j).sill.time ((duct p j).time x) ((duct p j).labels x) v := by
  simp only [lengthen, relay_send, one_smul, ferry_apply]

theorem full {v : ℋ (Ten ℂ)} (hv : K.Bd 0 v) :
    K.Bd 0.00001 ((lengthen p j x).send v) := by
  simp only [send_eq]
  simpa only [add_zero] using (h.ferry_bd h.first h.earlier₁).clm_apply hv

theorem compose :
    Ev (∀ v, expose p k j x (ferry d₀ t₁ t₂ y₀ v) = (lengthen p j x).send v) := by
  evt [Cell.sail_mul h.delivery h.first.here h.second.here h.last.here] with e
  intro v
  rw [send_eq]
  simp only [expose, ferry_apply, Matrix.mulVec_mulVec, e]

end

theorem remote : RemoteLaw p j x :=
  RailLaw.print _ h.out h.inside (by dominance only [h.label, a_pos]) (h.gain h.first)

omit h [RailLaw] in
theorem frame_eq (p : ℋ Port) (j : ℋ ℤ) :
    Ev (printFrameAt p j = {
      n := fun x => (printStage p j x).n
      e := fun x => (printStage p j x).e }) := by
  evt [period j] with h
  unfold printFrameAt printFrame
  simp only [h.print_zero]

theorem tetrad : PrintTetrad p j x (printFrameAt p j) := by
  evrw [frame_eq p j]
  have hb := h.remote.basis
  exact {
    n := by simpa [Scale.Sym] using h.remote.n
    e := by simpa [Scale.Sym] using h.remote.e
    norm := hb.mono fun h => h.norm
    null := hb.mono fun h => h.null
    frame := hb.mono fun h => h.frame
    ortho := hb.mono fun h => h.perp
    ortho' := hb.mono fun h => h.orth }

end Photo

/-! ### Normalization of the print channel -/

open Prism (detector detector_bd)

section
omit [Epoch] [Rigged] [RailLaw]

open Complex (I)

private theorem bil_symm (h : Ten ℂ) (u v : Four ℂ) :
    Raw.bil h u v = Raw.bil h v u := by
  unfold Raw.bil unpack
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Sym2.eq_swap]
  ring

private theorem spin_bil (h : Ten ℂ) (u v : Four ℂ) {q : ℂ} (hq : q ^ 2 = -1) :
    Raw.bil h (fun i => u i + q * v i) (fun i => u i + q * v i) =
      Raw.bil h u u - Raw.bil h v v + q * (Raw.bil h u v + Raw.bil h u v) := by
  nth_rw 2 [bil_symm h u v]
  simp only [Raw.bil, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  linear_combination (unpack h i j * v i * v j) * hq

theorem print_pol (E : Canon.PolFrame) (x : X 4) (h : Ten ℂ) :
    detector E x h = (2 : ℂ) • Plane.read (E.e x) h := by
  let u := Plane.complexify (E.e x) 0
  let v := Plane.complexify (E.e x) 1
  have half_eq : (half : ℂ) = 1 / 2 := by norm_num [half]
  funext j
  simp only [Pi.smul_apply, smul_eq_mul, Plane.read]
  cases j with
  | pos =>
    change Raw.bil h (fun i => u i + I * v i) (fun i => u i + I * v i) / 2 =
      2 * ((half * (Raw.bil h u u - Raw.bil h v v) + I * Raw.bil h u v) / 2)
    rw [spin_bil h u v Complex.I_sq, half_eq]
    ring
  | neg =>
    change Raw.bil h (fun i => u i - I * v i) (fun i => u i - I * v i) / 2 =
      2 * ((half * (Raw.bil h u u - Raw.bil h v v) - I * Raw.bil h u v) / 2)
    have hm := spin_bil h u v (q := -I) (by simp)
    simp only [neg_mul, ← sub_eq_add_neg] at hm
    rw [hm, half_eq]
    ring

end

/-! ### Probe to print -/

open Photo (expose)

theorem Photo.observe (h : Photo p k j x) :
    K.Bd 0 (detector (printFrameAt p j) x) :=
  detector_bd (.of_dom h.tetrad.e.val)

/-- Probe for printing: model flight propagation, short continuation,
and reading on a print frame; normalize out a common (both helicities)
scalar factor. -/
theorem Good.photo_probe (h : Good b) (ho : Ev (b.g.Prints o k))
    (hx : K.Bd (-z) (x - Ep.event (.print k) b.j)) (e : ℋ LF) :
    let p : ℋ Port := b.g.port o
    let Y : ℋ (X 3) := H.val • (duct p b.j).labels x
    let T : ℋ (Ten ℂ →L[ℂ] Ten ℂ) := expose p k b.j x
    let P : ℋ Map := detector (printFrameAt p b.j) x
    ∃ z : ℋ ℂ, K.Mag 0 z ∧ Probe b o Y e (z⁻¹ • P.comp (T.comp (b.receive o Y e))) := by
  intro p Y T P
  have lit := h.lit ho
  have ph := Photo.mk (lit.mono Lit.prints) hx
  obtain ⟨g, hm, hg⟩ := ph.remote.weight
  let r : ℋ Relay := lengthen p b.j x
  let c : ℋ ℂ := Cast.cis (b.legPhase o Y e)
  have hc : K.Mag 0 c := cis_mag _
  have hm' : K.Mag 0 (2*g) := by dominance only [hm]
  -- Compose propagation exactly through the virtual print seat
  have eq : Ev (∀ v, T (b.receive o Y e v) = c • r.send v) := by
    evt [lit, ph.compose] with lit he
    intro v
    have hy : H.val⁻¹ • Y = (duct p b.j).labels x := inv_smul_smul₀ H.pos.ne' _
    simp only [receive, lit.zero, mark_zero, neg_zero, Real.exp_zero, one_smul, lit.ref,
      hy, smul_apply, map_smul]
    exact congrArg (c • ·) (he v)

  refine ⟨2*g, hm', ?_, ?_⟩
  · evt [eq, ph.remote.polar, hg, ho, Photo.frame_eq p b.j, hm'.lo.ne_zero]
      with eq pol hg ho hf hn
    have src : b.birth o Y = r.src := by
      rw [birth, show H.val⁻¹ • Y = _ from inv_smul_smul₀ H.pos.ne' _]
      rfl
    have away : o ∉ b.g.links := by simp [Gate.links, ho.2]
    unfold Exact
    rw [src]
    intro v hv i
    have he : P (r.send v) = (2 : ℂ) • r.dst.read (r.send v) := by
      unfold P
      rw [print_pol, hf]
      rfl
    change (2*g)⁻¹ * P (T (b.receive o Y e v)) i = c * _ * _
    rw [eq, map_smul, he, Pi.smul_apply, Pi.smul_apply, (pol v hv).2, hg,
      factor, ite_eq_right away, smul_eq_mul, smul_eq_mul]
    linear_combination c * (r.src.read v i) * (inv_mul_cancel₀ hn)
  · refine .of_clm fun v hv => ?_
    refine ((hm'.inv.bd.smul (ph.observe.clm_apply (hc.bd.smul (ph.full hv)))).mono ?_).congr ?_
    · price
    · evt [eq]
      rw [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, eq]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Truss.Hall
