module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict.Program.SynthesisSignal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Gen.Functor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerKeyPrice

/-!
# Paying the receipts

Assembly for `ProgramTheory`.

1. A single ordinary pen lane carrying a signal. Compare the actual
   reading with the ideal chirp transform; `K.Slot.Theory` gives pointwise
   payment and `Signal` the slot integral. The moment receipt follows
   with similar accuracy modulo a scalar multiple of the ruling matrix.
2. Prescription of the signal from a target (`signal`). Thus we can
   buy the scalar receipts to high accuracy (allowing cancellation between
   lanes); after combining with generator tests this yields the moment
   and optical calibrations.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict

set_option autoImplicit false

noncomputable section
section
namespace Program
open ZoomCalc Mint Pen Solo
open scoped Matrix

variable [Zoom]

/-! ## Estimates -/

private theorem price_contract {A D : Mat K} {p q} (h : Price p A) (g : Price q D) :
    Price (p + q) (contract A D) :=
  .sum fun i _ => .sum fun j _ => (h.entry i j).mul (g.entry i j)

private theorem lifts_contract (A : Mat K) {D : K → Mat K} (h : Lifts D) :
    Lifts (fun x => contract A (D x)) := by
  unfold contract
  exact .sum fun i _ => .sum fun j _ => (.mul (.const (A i j)) (h.entry i j))

private def cm (M : Mat K) := M.map (algebraMap K KC)

private theorem cm_sub (M N) : cm (M - N) = cm M - cm N :=
  Matrix.map_sub _ (map_sub _) _ _

private theorem cm_smul (c : K) (M) : cm (c • M) = (c : KC) • cm M := by
  ext i j : 1
  exact KC.ofK_mul _ _

private theorem price_cm {M p} (h : Price p M) : Price p (cm M) :=
  price_matrix_iff.mpr fun i j => (h.entry i j).ofK

private theorem lifts_cm {M : K → Mat K} (h : Lifts M) : Lifts (fun v => cm (M v)) :=
  LiftsOn.matrix fun i j => (h.entry i j).ofK

private theorem wash_matrix (f : K → KC) (m : Mat KC) :
    wash f • m = wash fun v => f v • m :=
  map_integralZ _ f ((LinearMap.id (R := KC) (M := KC)).smulRight m |>.restrictScalars K)

/-! ## A lane

Notation: intent is to wash `single`, the actual payment. Removing
the slot mask (`maskPower` here, slot glow to the 24th power) we see phase
`charge` paid against ink. The ideal model for the unmasked payment
has phase `shift + run`, against the intended signal on the slope.
-/

variable {ι : Type} {k : Key} {s : Staff}

section Travel
variable (u : Sleeve s ι) (r : Ray ι) (t : K) (i : s.Lane)

local notation "a" => (r.l, t)
local notation "p" => u.snap r.i
local notation "e" => u.e r.i
set_option quotPrecheck false in
local notation "B" => (p).mill.B
set_option quotPrecheck false in
local notation "D" => ((p).mill.paint i).D
local notation "q" => plot i r.z a

private def charge (v : K) :=
  contract (u.w r t) ((p).mix e i (q v)) + ((p).record e i (q v)).leg

private def maskPower (v : K) : KC :=
  (((p).badge e i (q v)).glow : KC) ^ 24

private def shift := contract (u.w r t) D

private def run (v : K) :=
  B * Synth.phase (leg u r) (drift u r) (slope u r t) v

private def ideal (g : View ι) (v : K) :=
  KC.phase (shift u r t i + run u r t v) * send u g r v

/-- Ideal moment payment matrix (to be used modulo `Q`). -/
private def headM := cm (B • (u.wing r.i).p r.l + D)

private theorem int_ideal (g) :
    (∫ᶻ v, ideal u r t i g v) = KC.phase (shift u r t i) *
      Synth.transform B (leg u r) (drift u r) (send u g r) (slope u r t) := by
  simp only [ideal, KC.phase_add, mul_assoc]
  exact (map_integralZ _ (fun v => KC.phase (run u r t v) * send u g r v)
    (LinearMap.mulLeft K (KC.phase (shift u r t i)))).symm

private theorem lifts_plot : Lifts q :=
  .pair (.const _) (.pair (.const _) (.add (.const _) (.mul (.const _) .id)))

variable {u r t i} (hu : u.Licensed k) (ht : u.V r t)
include hu ht

private theorem single_eq (hc : 0.4 ≤ u.canvas r t) (ink v) :
    single u r t i ink v = maskPower u r t i v *
      (KC.phase (charge u r t i v) * reg p e i (q v) (ink e)) := by
  have fr : ((p).wing e).fringe (q v).a = 1 :=
    Wing.fringe_eq_one (le_trans (by norm_num) hc)
  have gl : (p).stave.glow e (q v).z (q v).l = 1 := hu.glow ht.1
  rw [single, wage, glow, fr, gl, one_mul, one_mul, bill, tint, charge, KC.phase_add]
  simp only [sign, Int.cast_one, one_mul, maskPower]
  rw [mul_assoc, mul_left_comm, ← mul_assoc (KC.phase _)]; rfl

private theorem price_headM : Price (-k.w 1002) (headM u r i) := by
  have bd := (hu.built r.i).badged
  have ap := ((hu.legal _).calibration (hu.lit ht)).p
  exact price_cm (((bd.B.price.smul ap).mono (by penfee [bd.b])).add
    ((bd.D i).mono (by penfee [])))

section
variable [SpotTheory]
omit ht in
private theorem lifts_mix : Lifts (fun v => (p).mix e i (q v)) :=
  ((hu.built r.i).spotAPI.lifts.mix e i).comp (lifts_plot r t i) (Set.mapsTo_univ ..)

omit ht in
private theorem lifts_maskPower : Lifts (maskPower u r t i) :=
  (((hu.built r.i).spotAPI.lifts.glow e i).comp (lifts_plot r t i) (Set.mapsTo_univ ..)).ofK.pow _

private theorem lifts_single (hc : 0.4 ≤ u.canvas r t) {g ink} (hi : u.Hired r.i g ink) :
    Lifts (single u r t i ink) := by
  have lp := lifts_plot r t i
  have ls := (hu.built r.i).spotAPI.lifts
  have lc : Lifts (charge u r t i) :=
    (lifts_contract _ (lifts_mix hu)).add ((ls.leg e i).comp lp (Set.mapsTo_univ ..))
  rw [funext (single_eq hu ht hc ink)]
  refine (lifts_maskPower hu).mul (lc.phase.mul ?_)
  exact ((ls.flare e i).ofK.mul ((hi.lifts e).comp (ls.take e i)
    (Set.mapsTo_univ ..))).comp lp (Set.mapsTo_univ ..)

omit ht in
private theorem price_maskPower (v) : Price 0 (maskPower u r t i v) := by
  have h := ((hu.built r.i).spotAPI.badge e i (q v)).glow
  exact ((Price.one.of_le h.1 h.2).ofK.pow _).mono (by simp)

private theorem price_mix {v} (hv : v ∈ bank) :
    Price (k.w 44999) (cm ((p).mix e i (q v)) -
      (headM u r i - (↑(B * v) : KC) • Q u r)) := by
  have lit : ((p).wing e).Lit (q v).a := hu.lit ht
  change Price _ (_ - (cm _ - _ • cm _))
  rw [← cm_smul, ← cm_sub, ← cm_sub, add_sub_right_comm, mul_smul, ← smul_sub]
  apply price_cm
  have h := ((hu.built r.i).spotAPI.payment lit i).mix_sub
  rw [plot_slope _ _ _ _ _ hv] at h
  exact h

end

variable [Stave.Theory]

private theorem fee : Price (k.w 149) (shift u r t i) :=
  (price_contract (hu.posed ht).w ((hu.built r.i).badged.D i)).mono
    (by penfee [hu.b_le r.i])

private theorem price_charge [SpotTheory] {v} (hv : v ∈ bank) :
    Price (k.w 19999) (charge u r t i v - (shift u r t i + run u r t v)) := by
  let x := slope u r t
  let sig := (x - v) * drift u r x - leg u r x
  let c := contract ((u.wing r.i).w 0 a) D
  have lit : ((p).wing e).Lit (q v).a := hu.lit ht
  have hs := (hu.built r.i).spotAPI
  have ap := (hs.rates lit (hu.band ht.1) i).approximate
  have leg₀ := (hs.payment lit i).leg
  rw [plot_slope _ _ _ _ _ hv] at ap leg₀
  have lg : Price (k.w 19999) (((p).record e i (q v)).leg - B * leg u r v) := by
    apply Price.mono _ (show _ ≤ - k.w 1000 + k.w 44999 by penfee [])
    unfold Snap.record
    rw [← mul_sub]
    exact hs.badged.B.price.mul leg₀
  have ch : Price (k.w 19999) (c - shift u r t i) := by
    have h := price_contract (hu.posed ht).w_small (hs.badged.D i)
    rw [hs.badged.pitch] at h
    simp only [contract, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib] at h
    exact h.sub_symm.mono (by penfee [hs.badged.b])
  change Price _ (_ - (B * sig + c)) at ap
  have m := ap.add lg
  rw [sub_add_sub_comm] at m
  refine m.sub_trans ?_
  convert ch using 1
  unfold sig run Synth.phase x
  ring

/-! ## Ideal model and mask averaging -/

private theorem price_phase {v : K} (hv : Price 0 v) :
    Price (-k.w 1001) (shift u r t i + run u r t v) := by
  have y : Price 0 (slope u r t) :=
    Price.one.of_abs_le ((small_of_V hu ht).trans (le_abs_self _))
  have l := hu.legal r.i
  refine ((fee hu ht).mono (by penfee [])).add ?_
  have pf := ((l.leg_price r.l hv).sub (l.leg_price r.l y)).add
    (((y.sub hv).mul (l.g_price r.l y)).mono (by simp))
  exact ((hu.built r.i).badged.B.price.mul pf).mono (by penfee [hu.b_le r.i])

variable [ArcTheory] [DSL.ChartTheory]

private theorem hol_phase_near [ElemTheory] {v : K} (hv : Price 0 v) :
    Hol (fun x => KC.phase (shift u r t i + run u r t x)) (disc (k.w 2000) v) := by
  have f : Hol (fun x => shift u r t i + run u r t x) (disc (k.w 2) v) :=
    .add (.const _) (.mul (.const _) (.add (.sub ((air hu r).hol_L v) (.const _))
      (.mul (.sub (.const _) .id) (.const _))))
  have m : disc (k.w 2000) v ⊆ disc (k.w 2) v := fun _ h => High.mono h (by penfee [])
  refine (hol_phase _).comp (f.mono m) (fun x hx => High.mono
    (f.high_sub_disc (fun y hy => price_phase hu ht ?_) (m hx) mem_disc_self hx)
    (by penfee []))
  simpa using ((High.price hy).mono (by penfee [])).add hv

variable {P : View ι → Prop} {d} (hw : Weaver k u P d)
  {g} (hg : Signal u P g)
include hw hg

private theorem band_ideal [ElemTheory] :
    PhaseBand 0 (k.w 2000) (ideal u r t i g) := by
  have band := (hg.band hu hw r).mono le_rfl (by penfee [] : _ ≤ k.w 2000)
  have sup (v) (hv : ideal u r t i g v ≠ 0) := band.support v (right_ne_zero_of_mul hv)
  have l : Lifts (run u r t) :=
    .mul (.const _) (.add (.sub (air hu r).lift_L (.const _))
      (.mul (.sub (.const _) .id) (.const _)))
  refine ⟨.mul (.phase (.add (.const _) l)) band.lifts, sup, ?_⟩
  intro v
  by_cases h : Price 0 v
  · exact (hol_phase_near hu ht h).mul (band.hol v)
  · refine (Hol.const 0).congr ?_
    intro x hx
    symm
    by_contra hn
    apply h
    simpa using (sup x hn).sub ((High.price hx).mono (by penfee []))

variable (hp : u.Paid (-k.w 1700) g)
include hp

omit hu ht hw [Stave.Theory] [ArcTheory] [DSL.ChartTheory] in
private theorem price_ideal (v) : Price (-k.w 1700) (ideal u r t i g v) :=
  ((Price.phase _).mul (hg.price hp _ _)).mono (by simp)

private theorem wash_ideal [ElemTheory] [IntegrationTheory] [GenericTheory] [SynthTheory] :
    Price (k.w 99990)
      (wash (fun v => maskPower u r t i v * ideal u r t i g v)
      - ↑(fleckMass 24) * ∫ᶻ v, ideal u r t i g v) := by
  refine pulse (hu.built _).badged e i r.z a (n := 24) (by decide)
    (band_ideal hu ht hw hg) (fun v => (price_ideal hg hp v).mono (by penfee [])) ?_
  intro v
  by_cases h : ideal u r t i g v = 0
  · rw [h, mul_zero]
  · rw [envelope_one (hg.send_support hu (right_ne_zero_of_mul h))]
    simp

/-! ## Comparison at a spot -/

variable [SpotTheory] (lane : s.solo i = false) (hc : 0.4 ≤ u.canvas r t)
  {ink : Dye} (hi : u.Hired r.i g ink)
include lane hc hi

omit hc in
private theorem reg_approx {v} (hv : v ∈ bank) :
    Price (k.w 44000) (reg p e i (q v) (ink e) - send u g r v) := by
  have lit : ((p).wing e).Lit (q v).a := hu.lit ht
  have h := hi.sample hu (hw.wide hg.mem) hp lane lit
  dsimp only at h
  rw [plot_slope _ _ _ _ _ hv, hg.dim] at h
  exact h

private theorem single_approx {v} (hv : v ∈ bank) :
    Price (k.w 19000) (single u r t i ink v - maskPower u r t i v * ideal u r t i g v) := by
  rw [single_eq hu ht hc, ← mul_sub]
  refine Price.mono ((price_maskPower hu v).mul ?_) (show _ ≤ 0 + k.w 19000 by simp)
  apply Price.sub_trans (b := KC.phase (charge u r t i v) * send u g r v)
  · rw [← mul_sub]
    exact ((Price.phase _).mul (reg_approx hu ht hw hg hp lane hi hv)).mono (by penfee [])
  · rw [ideal, ← sub_mul]
    exact ((price_charge hu ht hv).phase_sub.mul (hg.price hp _ _)).mono (by penfee [])

private theorem single_fee {v} (hv : v ∈ bank) :
    Price (-k.w 1700) (single u r t i ink v) := by
  rw [← sub_add_cancel (single ..) (maskPower u r t i v * ideal u r t i g v)]
  exact ((single_approx hu ht hw hg hp lane hc hi hv).mono (by penfee [])).add
    (((price_maskPower hu v).mul (price_ideal hg hp v)).mono (by simp))

/-! ## Wash receipts -/

variable [IntegrationTheory] [GenericTheory]

/-- Moment follows from scalar receipt: before washing, replacing
the matrix by `headM` translates (to within error) by a scalar
multiple of `Q`. -/
private theorem moment_est {y} (hy : Price (k.w 18000) (scalar u r t i ink - y)) :
    ∃ z : KC, Price (k.w 17000)
      (moment u r t i ink - (y • headM u r i - z • Q u r)) := by
  refine ⟨wash (fun v => single u r t i ink v * (↑(B * v) : KC)), ?_⟩
  have dy := hy.smul (price_headM hu ht (i := i))
  rw [sub_smul] at dy
  apply Price.sub_trans (b := scalar u r t i ink • headM u r i - _)
  case g =>
    rw [sub_sub_sub_cancel_right]
    exact dy.mono (by penfee [])
  rw [scalar, wash_matrix, wash_matrix, moment]
  unfold wash
  rw [← integralZ_sub, ← integralZ_sub]
  have ls : Lifts (single u r t i ink) := lifts_single hu ht hc hi
  refine wash_price (((ls.smul (lifts_cm (lifts_mix hu))).sub
    ((ls.smul (.const _)).sub ((ls.mul (.ofK (.mul (.const _) .id))).smul (.const _)))).restrict _) ?_
  intro v hv
  dsimp only
  rw [mul_smul, ← smul_sub, ← smul_sub]
  exact ((single_fee hu ht hw hg hp lane hc hi hv).smul (price_mix hu ht hv)).mono
    (by penfee [])

private theorem scalar_est [ElemTheory] [SynthTheory] :
    Price (k.w 19000) (scalar u r t i ink -
      ↑(fleckMass 24) * (KC.phase (shift u r t i) *
        Synth.transform B (leg u r) (drift u r) (send u g r) (slope u r t))) := by
  rw [← int_ideal]
  refine Price.sub_trans ?_ ((wash_ideal hu ht hw hg hp).mono (by penfee []))
  unfold scalar wash
  rw [← integralZ_sub]
  exact wash_price (((lifts_single hu ht hc hi).sub
    ((lifts_maskPower hu).mul (band_ideal hu ht hw hg).lifts)).restrict _)
    (fun _ => single_approx hu ht hw hg hp lane hc hi)

end Travel

/-! ## Buying a lane -/

private structure Sale (k : Key) (u : Sleeve s ι) (P : View ι → Prop) (i : s.Lane)
    (f g : View ι) : Prop where
  stitch : Stitch u k P g
  buys {r t ink} : u.V r t → 0.4 ≤ u.canvas r t → u.Hired r.i g ink →
    Price (k.w 18000) (scalar u r t i ink - f r t) ∧
    ∃ z : KC, Price (k.w 17000)
      (moment u r t i ink - (f r t • headM u r i - z • Q u r))

open Pen.Print
section
variable [Request] [Design] [Forecast] [Press] {m : Menu} {u : Sleeve (staff m) ι}
  {knobs : ℕ → K} {P : View ι → Prop}

private theorem sell [Stave.Theory] [DSL.ChartTheory] [SpotTheory] [SynthTheory]
    [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
    (h : Setup k u knobs) {d} (hw : Weaver k u P d)
    {i} (lane : (staff m).solo i = false)
    (hx : Weaver.Mult P (fun r t => shift u r t i))
    {f} (hf : P f) (hp : u.Paid (-k.w 300) f) :
    ∃ g, Sale k u P i f g := by
  have hB : Setting (-k.w 1000) (build m knobs).B :=
    ⟨(h.setting 1000).toExactPrice.inv, inv_pos.mpr (h.setting 1000).pos⟩
  obtain ⟨g, hg, st, cert⟩ := signal h.license hw hx (fun _ _ ht => fee h.license ht) hB hf hp
  refine ⟨g, st, ?_⟩
  intro r t ink ht hc hi
  have sc := scalar_est h.license ht hw hg st.paid lane hc hi
  rw [h.mill] at sc
  have py := (sc.mono (k.mono (by decide : 18000 ≤ 19000))).sub_trans (cert ht hc)
  exact ⟨py, moment_est h.license ht hw hg st.paid lane hc hi py⟩

end

/-! ## Columns are allowed -/

private def dir (d : K) := ![1, d]

variable {P : View ι → Prop}

namespace Weaver
variable {u : Sleeve s ι} {d} (hw : Weaver k u P d)
include hw

private theorem mult_quad :
    Mult P (fun r t => Gen.stretch (u.G r t) (dir d)) := by
  unfold Gen.stretch Matrix.mulVec dotProduct
  exact hw.sum fun i => hw.times (hw.const _) (hw.sum fun j =>
    hw.times (hw.G i j) (hw.const _))

private theorem mult_rot (i j) :
    Mult P (fun r t => Gen.rot (u.pol r t) (dir d) i j) := by
  have v (i) : Mult P (fun r t => ((u.pol r t)ᵀ *ᵥ dir d) i) :=
    hw.sum fun j => hw.times (hw.pol j i) (hw.const _)
  fin_cases i <;> fin_cases j
  · exact v 0
  · exact hw.minus (v 1)
  · exact v 1
  · exact v 0

private theorem mult_turn (i j) :
    Mult P (fun r t => Gen.turn (u.G r t) (u.pol r t) (dir d) i j) := by
  simp only [Gen.turn, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  exact hw.times hw.quad (hw.sum fun k => hw.times (hw.mult_rot i k) (hw.mult_rot k j))

private theorem mult_spin (w : Pols) :
    Mult P (fun r t => Synth.spin (u.G r t) (u.pol r t) (dir d) w) :=
  hw.prod fun i => hw.mult_turn (w i) 0

end Weaver

/-! ## Calibration geometry -/

private theorem lens [Stave.Theory] {u : Sleeve s ι} (hu : u.Licensed k)
    {r t} (ht : u.V r t) {d : K} (hd : Price 0 d) :
    Synth.Lens (k.w 2) (k.w 100) (u.γ r t) (u.G r t) (u.pol r t) 0 (dir d) := by
  have H := hu.posed ht
  have l := neg_le_neg ((hu.built r.i).valid.η_le.trans (hu.b_le r.i))
  have q : Low (u.gear r.i).η (Gen.stretch (u.G r t) (dir d)) := by
    simpa only [mul_zero, zero_add] using! H.quad_low (t := dir d) 0 ExactPrice.one.low
  refine ⟨⟨Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr H.det_screen_pos.ne'),
    H.inv_eq_pol.symm, q.ne_zero⟩, (k.pos _).le, by penfee [], H.screen.mono l,
    H.screen_inv.mono l, H.pol_price.mono l, .zero, ?_, q.inv.mono l⟩
  apply Price.mono _ (show _ ≤ 0 by penfee [])
  refine price_pi_iff.mpr fun i => ?_
  fin_cases i
  · exact Price.one
  · exact hd

private def ballasts (p : Family) : Fin 24 → K := K.real ∘ p.wt

private theorem calibrated {ζ : K} (hz : Price (k.w 100) ζ) (p : Family) (d) :
    Synth.Near (k.w 100) p.u p.wt 0 (dir d) (p.velocities (yaw ζ d)) (ballasts p) := by
  refine ⟨fun i => price_pi_iff.mpr fun j => ?_, fun i => ?_⟩
  · fin_cases j <;> simp [Family.velocities, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Family.velocity, yaw, dir, show algebraMap ℝ K = K.real from rfl]
    rw [mul_comm d, add_sub_cancel_left]
    exact (hz.mul (.real _)).mono (by simp)
  · simp [ballasts]

/-- The dual-column estimate already pays the requested scalar:
assign the column components times the scalar to the lanes. -/
private theorem bill_column {col row : Pols → K}
    (h : Synth.Dual (10 ^ 9 * k.w 2) (k.w 100) col row)
    {z : KC} (hz : Price 0 z) :
    Price (k.w 80) ((∑ w, (row w : KC) * ((col w : KC) * z)) - z) := by
  have he := (h.price_error.ofK.mul hz).mono (show k.w 80 ≤ _ by penfee [])
  simpa only [KC.ofK_sub, KC.ofK_sum, KC.ofK_mul, KC.ofK_one, sub_mul,
    Finset.sum_mul, mul_assoc, one_mul] using he

private theorem Setup.color [Request] [Design] [Forecast] [Press] {m : Menu}
    {u : Sleeve (staff m) ι} {knobs} (h : Setup k u knobs) (j b sh) :
    (u.snap j).mill.paint (lane m b sh) = paint (knobs 100) (knobs 160000) (knobs 150) sh := by
  rw [h.mill, build]
  simp only [shape_lane]
  rfl

/-! ## Optical -/

omit [Zoom] in
private theorem left_card : Press.left.card = 12 := by decide

private def tilt [Press] : ℝ :=
  ∑ i ∈ Press.left, (Press.family true).wt i * (Press.family true).u i

private theorem calibrated_tilt [Press] {ζ : K} (hz : Price (k.w 100) ζ) (d) :
    let p := Press.family true
    Price (k.w 100) ((∑ i ∈ Press.left, ballasts p i • p.velocities (yaw ζ d) i) -
      K.real tilt • dir d) := by
  intro p
  have near := calibrated hz p d
  rw [tilt, map_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
  refine Price.sum fun i _ => ?_
  rw [map_mul, mul_smul]
  change Price _ (_ - ballasts p i • _)
  rw [← smul_sub]
  have v := near.velocity i
  rw [zero_add] at v
  exact ((Price.real _).smul v).mono (by simp)

section Optical
variable [Request] [Design] [Forecast] [Press] {m : Menu}
  {u : Sleeve (staff m) ι} {knobs : ℕ → K}

private def oCol (u : Sleeve (staff m) ι) (d : K) (r : Ray ι) (t : K) : Pols → K :=
  Synth.optical Press.left (Press.family true).u (Press.family true).wt tilt
    (u.G r t) (u.pol r t) (dir d)

private theorem Weaver.o_col {d} (hw : Weaver k u P d) (w) :
    Mult P (fun r t => oCol u d r t w) :=
  hw.times (hw.times (hw.const _) hw.mult_quad) (hw.mult_spin w)

variable (h : Setup k u knobs)
include h

private theorem o_shift (b l n w) (hw : Weaver k u P l.val) :
    Weaver.Mult P (fun r t => shift u r t (lane m b (.optic l n w))) := by
  simp only [shift, h.color, paint, txnPaint, contract, Matrix.zero_apply, mul_zero,
    Finset.sum_const_zero]
  exact hw.const _

private theorem o_dual [Stave.Theory] [Press.Rank] [SynthTheory] {r t} (ht : u.V r t)
    {d} (hd : Price 0 d) :
    Synth.Dual (10 ^ 9 * k.w 2) (k.w 100) (oCol u d r t)
      (wy (u.snap r.i) (u.e r.i) r.z (r.l, t) d) := by
  have op := Press.Rank.optical
  have c := SynthTheory.optic (by simp) (by rw [left_card]; decide)
    (by rw [Finset.card_compl, left_card]; decide) op op.left.tilt (lens h.license ht hd)
  have hz : Price (k.w 100) (u.snap r.i).mill.ζ := by
    rw [h.mill]; exact (h.setting 100).price
  exact c.dual (calibrated hz _ _) (calibrated_tilt hz d)

private theorem optical [Press.Rank] [Stave.Theory] [DSL.ChartTheory] [SpotTheory] [SynthTheory]
    [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
    (b l n) (hw : Weaver k u P l.val)
    {f} (hf : P f) (hp : u.Paid 0 f) :
    ∃ g, Optical k u P b l n f g := by
  have hd : Price 0 (l.val : K) := by penprice []
  let target (w : Pols) (r : Ray ι) (t) := (oCol u l.val r t w : KC) * f r t
  have pay (w) : u.Paid (-k.w 300) (target w) := by
    intro r t ht
    exact (((o_dual h ht hd).price_column w).ofK.mul (hp ht)).mono (by penfee [])
  choose g sale using fun w => sell h hw (by rw [solo_lane]; rfl) (o_shift h b l n w hw)
    (hw.o_col w hf) (pay w)
  refine ⟨g, fun w => (sale w).stitch, ?_⟩
  intro r t ht hc ink hi
  have dual := o_dual h ht hd
  refine Price.sub_trans ?_ (bill_column dual (hp ht))
  rw [← Finset.sum_sub_distrib]
  refine Price.sum fun w _ => ?_
  rw [← mul_sub]
  exact ((dual.price_row w).ofK.mul ((sale w).buys ht hc (hi w)).1).mono (by penfee [])

end Optical

/-! ## Physical -/

private theorem terrain {u : Sleeve s ι} (hp : u.Terrain (k.w 2) P) : Weaver k u P 0 := by
  refine ⟨hp.wide, hp.congr, hp.zero, hp.add, hp.smul, hp.dot, hp.stretch, hp.g',
    hp.inv_sqrt, hp.canvas (by norm_num) (by norm_num) (by norm_num), hp.G, hp.pol, ?_⟩
  simpa [Gen.stretch, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hp.quad

private theorem price_offset (d) : Price 0 (offset 1 d : Mat KC) := by
  refine price_matrix_iff.mpr fun i j => ?_
  rw [offset, Matrix.of_apply]
  generalize (if i ≠ j then (3 : Fin 4) else if i = 0 then 1 else 2) = z
  split
  · exact Price.one
  · exact .zero

private theorem offset_diff (x : K) (d) :
    cm (offset x d - offset x 0) = (x : KC) • offset 1 d := by
  ext i j : 1
  simp only [cm, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    offset, Matrix.of_apply]
  have h : 0 ≠ (if i ≠ j then (3 : Fin 4) else if i = 0 then 1 else 2) := by
    split_ifs <;> decide
  rw [ite_eq_right h, sub_zero]
  generalize (if i ≠ j then (3 : Fin 4) else if i = 0 then 1 else 2) = z
  split
  · rw [mul_one]; rfl
  · rw [map_zero, mul_zero]

private def ii : KC := KC.I / 2

private theorem ii_exact : ExactPrice 0 ii := by unfold ii; penprice [ExactPrice.I]

variable [Request] [Design] [Forecast] [Press] {m : Menu}

section
variable (u : Sleeve (staff m) ι) (knobs : ℕ → K) (r : Ray ι) (t : K)

local notation "fam" => Press.family false

private def col : Pols → K :=
  Synth.physical (fam).u (fam).wt (u.G r t) (u.pol r t) (dir 0)

private def row : Pols → K :=
  Gen.row (u.γ r t) (u.G r t) (u.pol r t) ((fam).velocities (yaw (knobs 100) 0))
    (ballasts fam) Finset.univ

private def pre : KC :=
  ii * (↑((u.area r t)⁻¹) : KC) ^ 22

/-- Target for both transactions in the pair. Compensate for
the small size of the offset and the screen-area factor. -/
private def target (f : View ι) (w : Pols) : View ι :=
  fun rr tt => ((knobs 150 : KC) * pre u rr tt)⁻¹ * ((col u rr tt w : KC) * f rr tt)

end

variable {u : Sleeve (staff m) ι} {knobs : ℕ → K}

private theorem Weaver.col_m (hw : Weaver k u P 0) (w) :
    Mult P (fun r t => col u r t w) :=
  hw.times (hw.times (hw.const _) hw.quad) (hw.mult_spin w)

private theorem target_mem (hp : u.Terrain (k.w 2) P) {f} (hf : P f) (w) :
    P (target u knobs f w) := by
  have hw := terrain hp
  refine hw.congr (hw.smul ((knobs 150 : KC) * ii)⁻¹ ((hp.area.pow 22) (hw.col_m w hf))) ?_
  intro r t _
  simp [target, pre, mul_assoc, mul_left_comm, inv_pow]

section
variable (h : Setup k u knobs)
include h

private theorem phys_shift (hp : u.Terrain (k.w 2) P) (b d w x) :
    Weaver.Mult P (fun r t => shift u r t (phys m b d w x)) := by
  simp only [shift, h.mill, contract]
  have hw := terrain hp
  exact hw.sum fun i => hw.sum fun j => hw.times (hp.w i j) (hw.const _)

private theorem heads (r b d w) :
    headM u r (phys m b d w true) - headM u r (phys m b d w false) =
      (knobs 150 : KC) • (offset 1 d : Mat KC) := by
  rw [headM, headM, ← cm_sub, add_sub_add_left_eq_sub, phys, phys, h.color, h.color]
  exact offset_diff _ _

private theorem kappa_eq [Tree.Theory] (r t b d w) :
    kappa u r t (phys m b d w true) w = pre u r t * (row u knobs r t w : KC) := by
  unfold kappa row phys
  rw [h.color]
  have wt : (Press.family false).weights 0 = ballasts (Press.family false) := by
    funext i
    rw [Family.weights, zero_mul, add_zero]
    rfl
  simp only [paint, txnPaint, wt]
  rw [← Gen.Functor.map_row]
  rfl

variable [Stave.Theory] {r : Ray ι} {t : K} (ht : u.V r t)
include ht

private theorem pre_fee :
    Price (-k.w 3) (pre u r t) ∧ Low (k.w 3) (pre u r t) := by
  have pose := h.license.posed ht
  have b := (h.license.built r.i).valid.η_le.trans (h.license.b_le r.i)
  have lo : Low (k.w 2) (u.area r t) := pose.area_low.mono b
  have hi : Price (-k.w 2) (u.area r t) := pose.area.mono (neg_le_neg b)
  unfold pre
  constructor <;> penprice [lo, hi, ii_exact]

private theorem undo (f w) :
    pre u r t * ↑(knobs 150) * target u knobs f w r t =
      (col u r t w : KC) * f r t := by
  rw [target, mul_comm (pre ..), mul_inv_cancel_left₀]
  exact mul_ne_zero (h.setting _).toExactPrice.ofK.low.ne_zero (pre_fee h ht).2.ne_zero

variable [Press.Rank] [SynthTheory]

private theorem dual :
    Synth.Dual (10 ^ 9 * k.w 2) (k.w 100) (col u r t) (row u knobs r t) :=
  (SynthTheory.action (by simp) Press.Rank.physical (lens h.license ht Price.zero)).dual
    (calibrated (h.setting 100).price _ 0)

private theorem target_fee {f} (hp : u.Paid 0 f) (w) :
    Price (-k.w 300) (target u knobs f w r t) :=
  ((((h.setting _).toExactPrice.ofK.low.mul (pre_fee h ht).2).inv).mul
    (((dual h ht).price_column w).ofK.mul (hp ht))).mono (by penfee [])

variable [Tree.Theory]

private theorem kappa_fee (b d w) :
    Price (-k.w 4) (kappa u r t (phys m b d w true) w) := by
  rw [kappa_eq h]
  exact ((pre_fee h ht).1.mul ((dual h ht).price_row w).ofK).mono (by penfee [])

/-! ### A pair of transactions

On both offsets buy the same scalar target (to high accuracy).
Thus the difference
* pays essentially nothing for the scalar;
* pays their offset difference times the target for the moment
  (modulo `Q`).
-/

variable {b : Fin (size m)} {d : Fin 4} {f : View ι} {ink : Pols → Bool → Dye}
  {g : Pols → Bool → View ι}
  (hc : 0.4 ≤ u.canvas r t)
  (sale : ∀ w x, Sale k u P (phys m b d w x) (target u knobs f w) (g w x))
  (hi : ∀ w x, u.Hired r.i (g w x) (ink w x))
include hc sale hi

private theorem pair (w) :
    ∃ z : KC, Price (k.w 50)
      (kappa u r t (phys m b d w true) w •
        (moment u r t (phys m b d w true) (ink w true) -
          moment u r t (phys m b d w false) (ink w false)) -
        z • Q u r -
        ((row u knobs r t w : KC) * ((col u r t w : KC) * f r t)) • offset 1 d) := by
  obtain ⟨z₁, h₁⟩ := ((sale w true).buys ht hc (hi w true)).2
  obtain ⟨z₀, h₀⟩ := ((sale w false).buys ht hc (hi w false)).2
  have err := h₁.sub h₀
  rw [sub_sub_sub_comm, sub_sub_sub_comm (_ • _) _ (_ • _) _, ← smul_sub, heads h,
    ← sub_smul, ← mul_smul] at err
  have coeff : (row u knobs r t w : KC) * ((col u r t w : KC) * f r t) =
      kappa u r t (phys m b d w true) w * (target u knobs f w r t * ↑(knobs 150)) := by
    rw [kappa_eq h, ← undo h ht]
    ac_rfl
  refine ⟨-(kappa u r t (phys m b d w true) w * (z₁ - z₀)), ?_⟩
  rw [coeff, mul_smul, neg_smul, mul_smul, sub_neg_eq_add, add_sub_right_comm, ← smul_sub,
    ← smul_add, sub_add]
  exact ((kappa_fee h ht b d w).smul err).mono (by penfee [])

private theorem receipt (hp : u.Paid 0 f) : Receipt k u b d r t ink (f r t) where
  scalar w := by
    have cost (x) := ((sale w x).buys ht hc (hi w x)).1
    exact ((cost true).sub_trans (cost false).sub_symm).mono (k.mono (by decide))
  moment := by
    choose z hz using pair h ht hc sale hi
    refine ⟨∑ w, z w, ?_⟩
    rw [sub_right_comm]
    have pay := (bill_column (dual h ht) (hp ht)).smul (price_offset d)
    rw [sub_smul] at pay
    refine Price.sub_trans ?_ (pay.mono (by penfee []))
    rw [Finset.sum_smul, Finset.sum_smul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Price.sum fun w _ => hz w

end

private theorem physical
    [Press.Rank] [Tree.Theory] [Stave.Theory] [DSL.ChartTheory] [SpotTheory] [SynthTheory]
    [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory]
    (h : Setup k u knobs) (ht : u.Terrain (k.w 2) P)
    (b d) {f} (hf : P f) (hp : u.Paid 0 f) :
    ∃ g, Physical k u P b d f g := by
  choose g sale using fun w x => sell h (terrain ht) (by rw [phys, solo_lane]; rfl)
    (phys_shift h ht b d w x) (target_mem ht hf w)
    (fun _ _ hv => target_fee h hv hp w)
  exact ⟨g, fun w x => (sale w x).stitch, fun hv hc _ hi => receipt h hv hc sale hi hp⟩

end Program
end

public section
section
open Pen ZoomCalc

/-- Ordinary synthesis for physical and optical pen dictionaries. -/
theorem programTheory
    [Request] [Design] [Forecast] [Press] [Press.Rank] [Tree.Theory]
    [Stave.Theory] [DSL.ChartTheory] [SpotTheory] [SynthTheory]
    [ElemTheory] [ArcTheory] [IntegrationTheory] [GenericTheory] :
    ProgramTheory where
  beacon_pos := Program.beacon_unit.1
  beacon_exact := Program.beacon_unit.2
  pulse_sq := Program.pulse_beacon
  physical h _ hp b d _ hm hd := Program.physical h hp b d hm hd
  optical h b l n _ hp _ hm hd := Program.optical h b l n hp hm hd

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Dict.programTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Dict
