module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineFitTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Ping.ProbeBeat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Pack.APIMoment
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Phosphor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spectrum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Cover
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeTies
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.LatticeFace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeMotifGrid
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Spread
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrimaryOK
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Jewel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Lace

/-!
# Sign estimates for readout of a packet

For the calibration step in the reflecting proof, we compare *quadratic*
readouts to energy. We use the kernel estimate (Strike, Beat) in a weak
probe setting; the symbol per unit energy needs no envelope derivatives.
We transfer inequalities on that symbol to inequalities on readings up
to small errors. In particular we can do this without tracking specific
angular density profiles. The estimates suffice for the signed sums over
all labels.

For the primary site, finitely many packets, we show how this detects
axial spin, and builds a clock probe and two independent tilt probes
(`mainSpark_finite`). For an oblique site we show how to make a probe
detecting even rotations about the vertical axis (`oblique`). Inputs
are conditions on geometry and total energies; applied in the proof of
`Phosphor`. Cf. ADS `isynth`, `iprice`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Ping

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc Pack Screen Matrix Normal Mem
open scoped ComplexConjugate

variable [Zoom]

/-- One-sided estimate up to an error. -/
def Fair (p : ℝ) (x : K) : Prop := ∃ y, Price p y ∧ y ≤ x

namespace Fair
variable {p : ℝ} {x y : K}

theorem nonneg (h : 0 ≤ x) : Fair p x := ⟨0, Price.zero, h⟩

theorem add (h : Fair p x) (k : Fair p y) : Fair p (x+y) :=
  let ⟨_,a,b⟩ := h
  let ⟨_,c,d⟩ := k
  ⟨_, a.add c, add_le_add b d⟩

theorem mono {q} (h : Fair p x) (le : q ≤ p) : Fair q x :=
  let ⟨_,a,b⟩ := h
  ⟨_, a.mono le, b⟩

theorem sum {ι : Type} {s : Finset ι} {f : ι → K} (h : ∀ i ∈ s, Fair p (f i)) :
    Fair p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nonneg (p := p) (le_refl (0:K))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

theorem lower (h : Fair p x) : Price p (min 0 x) := by
  obtain ⟨a,b,c⟩ := h
  exact b.of_abs_le (by rw [abs_of_nonpos (min_le_left ..)]; grind [abs_nonneg, neg_le_abs])

theorem price (h : Fair p x) (g : Fair p (-x)) : Price p x := by
  rcases le_total x 0 with e|e
  · simpa [min_eq_right e] using h.lower
  · simpa [min_eq_right (neg_nonpos.mpr e)] using g.lower.neg

variable [GenericTheory]

theorem integral {A R : Type} [Reps A R] {μ : MeasureZ A} [μ.Pos] {f : A → K}
    (hf : IntegrableZ f μ) (price : Price p (∫ᶻ x, min 0 (f x) ∂μ)) :
    Fair p (integralZ μ f) := by
  refine ⟨_, price, integralZ_mono ?_ hf (fun _ _ => min_le_right ..)⟩
  refine ⟨(LiftsOn.const _).min hf.lifts, ?_⟩
  obtain ⟨S,c,h,e⟩ := hf.support
  exact ⟨S,c,h, fun x m ne => e x m (fun z => ne (by simp [z]))⟩

theorem circle [IntegrationTheory] {f : K → K} (hf : IntegrableZ f circleZ)
    (h : ∀ ψ, Fair p (f ψ)) : Fair p (integralZ circleZ f) := by
  have : circleZ.Pos := pos_of_mass_nonneg (by rw [circleZ_mass]; exact zero_le_one)
  apply integral hf
  have m : Price 0 circleZ.mass := by rw [circleZ_mass]; exact Price.one
  simpa using price_integralZ_finite m ((LiftsOn.const _).min hf.lifts) (fun x _ => (h x).lower)

theorem area [IntegrationTheory] {q} {f : Y → K} (hf : IntegrableZ f volumeZ)
    (supp : ∀ y, f y ≠ 0 → Price q y) (h : ∀ y, Fair p (f y)) :
    Fair (p+2*q) (integralZ volumeZ f) := by
  apply integral hf
  have l := hf.lifts
  rw [volumeZ_set] at l
  have two : Nat.card (Cart.Index Y) = 2 := by
    change Nat.card ((i : Fin 2) × Unit) = 2
    simp [Nat.card_eq_fintype_card]
  simpa [two] using price_volumeZ ((LiftsOn.const _).min l) (fun y => (h y).lower)
    (fun y ne => supp y (fun z => ne (by simp [z])))

end Fair

namespace Scene
variable [Tide] [Chime] (d : Scene)

def receive (R : Rad) : Sheets := d.ℓ^2 • d.L.recover d.ℓ d.g R

/-- Pairing density. -/
def rate (R : Rad) (i : Fin 2) (ψ : K) (y : Y) : K :=
  (conj (d.U i ψ y) * d.receive R i ψ y).re

section
variable [Kinematics] {R : Rad}

theorem recover_web (h : Tube d.p d.row R) (i) :
    CutWeb d.p d.r d.e (d.L.recover d.ℓ d.g R i) :=
  (d.tuned i).unpackOne_web i h

theorem lift_rate (h : Tube d.p d.row R) (i) : Lifts (Function.uncurry (d.rate R i)) :=
  ((d.web i).lifts.conj.mul ((LiftsOn.const _).smul (d.recover_web h i).lifts)).re

theorem kip_eq (h : Tube d.p d.row R) :
    (kip2 d.packet R).re = ∑ i, ∫ᶻ ψ, integralZ volumeZ (d.rate R i ψ) ∂circleZ := by
  nth_rw 1 [← d.tuned.render_recover h]
  rw [packet, d.tuned.render_kip2 d.web (d.recover_web h)]
  unfold rate
  simp only [receive, Pi.smul_apply, mul_smul_comm, KC.smul_re, integralZ_const_mul,
    kip2, kip_kc, KC.re_sum, re_integralZ, Finset.mul_sum]

theorem pair_fair [IntegrationTheory] [GenericTheory] {S : Rad}
    (hr : Tube d.p d.row R) (hs : Tube d.p d.row S) (m n : K)
    (h : ∀ i ψ y, Fair 0.8 (m*d.rate R i ψ y + n*d.rate S i ψ y)) :
    Fair 0.75 (m*(kip2 d.packet R).re + n*(kip2 d.packet S).re) := by
  rw [d.kip_eq hr, d.kip_eq hs, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Fair.sum (fun i _ => ?_)
  let f ψ y := m*d.rate R i ψ y + n*d.rate S i ψ y
  have l : Lifts (Function.uncurry f) :=
    ((LiftsOn.const _).mul (d.lift_rate hr i)).add ((LiftsOn.const _).mul (d.lift_rate hs i))
  have supp (ψ y) (hy : ¬Price (-10*d.a) y) : f ψ y = 0 := by
    simp [f, rate, d.U_zero i ψ hy]
  have a (ψ) : IntegrableZ (f ψ) volumeZ :=
    localized (feed l (.pair (.const ψ) .id)) (supp ψ)
  have b : IntegrableZ (fun ψ => integralZ volumeZ (f ψ)) circleZ :=
    ((feed_y l supp).mono (Set.subset_univ _)).integrableZ
  have e := Fair.circle b (fun ψ => Fair.area (a ψ)
    (fun y => not_imp_comm.mp (supp ψ y)) (h i ψ))
  simpa only [f, integralZ_add, integralZ_const_mul] using
    e.mono (show 0.75 ≤ _ by linarith only [d.tiny])

end

def fuel : Rad := mADens 1 d.packet
def freq (i : Fin 2) (ψ : K) : K := d.g i ψ / d.L.β
def flash (ψ : K) (y : Y) : K :=
  strike (d.χ (d.time y)) d.v (pigment d.L.frm d.L.β ψ)

theorem sound_flash (zero : d.call = 0) (i ψ y) :
    d.soundOut i ψ y = (d.flash ψ y * d.freq i ψ) • d.U i ψ y := by
  have m : (0:Call).mix = 0 := rfl
  have s : (0:Call).slope = 0 := rfl
  simp [soundOut, strikeOut, touch, pitch, sound, zero, heddle_zero, weakTest, fore, port,
    m, s, flash, freq, KC.smul_def, mul_comm]

variable [Kinematics]

theorem fuel_tube [MomentTheory] : Tube d.p d.row d.fuel :=
  MomentTheory.dens_laws.act_tube (d.tuned 0).row (RegularZ.const 1) d.packet_tube

theorem receive_fuel (i ψ y) :
    d.receive d.fuel i ψ y = d.ℓ^2 • d.L.energy d.ℓ (d.g i) (d.U i) ψ y := by
  have u := congrFun (d.tuned.recover_render d.web) i
  change d.L.unpackOne _ _ _ d.packet = _ at u
  unfold receive Line.recover fuel
  simp only [Pi.smul_apply, (d.tuned i).dens i 1 d.packet_tube, u, Pi.one_apply, one_mul]

variable [ArcTheory]

theorem fuel_error (hq : -0.05 ≤ d.q) (i ψ y) :
    Price 0.85 (d.receive d.fuel i ψ y - d.freq i ψ • d.U i ψ y) := by
  have v : Price 0 (arr2 (1:K) 0) := by
    intro i; fin_cases i; exact Price.one; exact Price.zero
  have hol : Hol (d.U i ψ) (disc (d.p-d.r) y) :=
    ((d.web i).hol ψ y).comp ((Hol.const _).pair .id) (fun _ hy => ⟨mem_disc_self,hy⟩)
  have transverse := Price.I.neg.mul
    (hol.price_difZ_disc (fun z _ => d.price i ψ z) mem_disc_self v)
  have along := Price.I.neg.mul
    ((((d.web i).ribbon y).hol ψ).price_difZ_disc
      (fun z _ => d.price i z y) mem_disc_self Price.one)
  have e : d.ℓ^2 * (d.L.β⁻¹ * (d.g i ψ / d.ℓ^2)) = d.freq i ψ := by
    rw [mul_left_comm, mul_div_cancel₀ _ (d.scale.pow 2).ne_zero, freq, div_eq_inv_mul]
  rw [d.receive_fuel, Line.energy, axle]
  simp only [smul_add, smul_smul, e, add_assoc, add_sub_cancel_left]
  have w := (d.scale.pow 2).price
  refine Price.add (((w.mul d.radius.inv.price).smul along).mono ?_)
    (((w.mul (d.radius.abs.mul d.scale).inv.price).smul transverse).mono ?_) <;>
    push_cast <;> linarith only [d.tiny, abs_le.mp d.r_ok, abs_le.mp d.width, hq]

omit [Kinematics] [ArcTheory] in
theorem rate_error (hq : -0.05 ≤ d.q) {i ψ y R} {a : K}
    (h : Price 0.85 (d.receive R i ψ y - a • d.U i ψ y)) :
    Price 0.8 (d.rate R i ψ y - a * (d.U i ψ y).normSq) := by
  have p := (((d.price i ψ y).conj.mul h).re).mono
    (show 0.8 ≤ _ by linarith only [hq])
  rw [mul_sub, mul_smul_comm, KC.sub_re, KC.smul_re] at p
  simpa [rate, KC.normSq_apply, sq] using p

variable [ElemTheory] [IntegrationTheory] [GenericTheory] [Normal] [RibbonTheory]

theorem signal_error (zero : d.call = 0) (hq : -0.05 ≤ d.q) (i ψ y) :
    Price 0.85 (d.receive d.signal i ψ y - (d.flash ψ y * d.freq i ψ) • d.U i ψ y) := by
  rw [receive, ← d.record_eq, ← d.sound_flash zero]
  exact ((d.record_est i y).2.price ψ).mono (by
    unfold η; linarith only [hq, d.tiny, abs_le.mp d.r_ok])

theorem fair [MomentTheory] (zero : d.call = 0) (hq : -0.05 ≤ d.q)
    (tube : Tube d.p d.row d.signal) {m n : K} (pm : Price 0 m) (pn : Price 0 n)
    (h : ∀ ψ y, d.Small y → 0 ≤ m*d.flash ψ y + n) :
    Fair 0.75 (m*(kip2 d.packet d.signal).re + n*(kip2 d.packet d.fuel).re) := by
  refine d.pair_fair tube d.fuel_tube m n (fun i ψ y => ?_)
  by_cases hy : d.Small y
  swap
  · exact Fair.nonneg (by simp [rate, d.U_zero i ψ hy])
  have w := (pm.mul (d.rate_error hq (d.signal_error zero hq i ψ y))).add
    (pn.mul (d.rate_error hq (d.fuel_error hq i ψ y)))
  rw [zero_add] at w
  refine ⟨_, w, ?_⟩
  have pos : 0 ≤ d.freq i ψ := (d.good i ψ).2.2.le
  linear_combination mul_nonneg (mul_nonneg (h ψ y hy) pos) (KC.normSq_nonneg (d.U i ψ y))

end Scene

/-- Calibration probe (the electric part). -/
structure Mild (χ : Signal) : Prop extends Tide.Test 0 χ where
  price : Price 0 χ
  plate (t) : (χ t).2 = 0

theorem Mild.zero : Mild 0 :=
  ⟨⟨fun h => (h rfl).elim, RegularZ.const 0⟩, Price.zero, fun _ => rfl⟩

theorem Mild.broad {χ} (h : Mild χ) : BroadAt 0 χ :=
  ⟨h.cut, h.price.mono (by norm_num), h.reg⟩

theorem Mild.test {χ} (h : Mild χ) {p} (hp : 0 ≤ p) : Tide.Test p χ :=
  ⟨h.cut, h.reg.weaken hp⟩

section
variable [Tide]

def rayOp (χ : Signal) (v : Vec) (X : Rad) : Rad :=
  Tide.op χ X + Tide.spin v X

def gleam (χ : Signal) (v : Vec) (X : Rad) : K :=
  (kip2 X (rayOp χ v X)).re

section
variable [TideDetail]

@[simp] theorem rayOp_op (χ X) : rayOp χ 0 X = Tide.op χ X := by
  have e : Tide.spin 0 X = 0 := by simpa using TideDetail.smul_spin 0 0 X
  rw [rayOp, e, add_zero]

theorem rayOp_spin (v X) : rayOp 0 v X = Tide.spin v X := by
  have e : Tide.op 0 X = 0 := by simpa using TideDetail.smul_op 0 0 X
  rw [rayOp, e, zero_add]

end

variable [Chime]

/-- Quadratic lower bound for a wave, under all the calibration probes.
Energy itself is used as reference weight. -/
def Assay (X : Rad) (frm : KS3) (τ β : K) : Prop :=
  ∀ {χ : Signal} {v : Vec} {m n : K}, Mild χ → Price 0 v → (v = 0 ∨ χ = 0) →
    Price 0 m → Price 0 n →
    (∀ t, High 0 (τ-t) → ∀ ψ, 0 ≤ m*strike (χ t) v (pigment frm β ψ) + n) →
    Fair 0.75 (m*gleam χ v X + n*(kip2 X (mADens 1 X)).re)

variable [Normal] [TideDetail] [Kinematics] [RibbonTheory]
  [ArcTheory] [ElemTheory] [GenericTheory] [IntegrationTheory] [MomentTheory]

theorem assay_packet {a p r e : ℝ} {s : RayRow} {ℓ : K} {L : Line} {g : Chirps} {U : Sheets}
    (pos : 0 < a) (tiny : a ≤ 1/10^100) (width : |p-1| ≤ a)
    (hr : |r-1| ≤ a) (he : |e-1| ≤ a) (tuned : TunedPair s p r e ℓ L g)
    (web : ∀ i, CutWeb p r e (U i)) (price : Price (-0.05) U) :
    Assay (L.render ℓ g U) L.frm L.τ L.β := by
  intro χ v m n mild pv or pm pn h
  have hp : 0 < p := by linarith only [abs_le.mp width, tiny]
  have test := mild.test hp.le

  have setup : Setup a p s ℓ (heddle 0 L) χ v := by
    rw [heddle_zero]
    refine setup_of_tuned pos tiny width hr he tuned Price.zero test pv (fun t _ => ?_)
    rw [weakTest, smul_zero, sub_zero]
    exact ⟨(mild.price t).mono (by linarith only [pos]), mild.plate t⟩
  obtain ⟨k,hk⟩ := Normal.kernel setup
  let d : Scene := ⟨a,p,r,e,-0.05,ℓ,s,L,g,U,χ,v,0,k,hr,he,tuned,web,price,setup,hk⟩
  refine d.fair rfl le_rfl ?_ pm pn (fun ψ y hy => h _ (d.time_near hy) ψ)
  change Tube p s (rayOp χ v d.packet)
  rcases or with u|u
  · rw [u, rayOp_op]
    exact TideDetail.op_tube hp test setup.impact d.packet_tube
  · rw [u, rayOp_spin]
    exact TideDetail.spin_tube hp setup.impact d.packet_tube

end

/-! ## Calibration probes -/

namespace Mild
variable {χ : Signal}

theorem hol (h : Mild χ) (x) : Hol χ (disc 0 x) := by
  rw [← kBall_eq_disc]; exact h.reg.hol x trivial

variable [ArcTheory]

theorem grad [TransferTheory] [FilterTheory] (h : Mild χ) : Mild (Tide.grad χ) where
  cut {x} ne := by
    by_contra hx
    apply ne
    unfold Tide.grad
    refine (difZ_congr ?_ 1).trans (difZ_const 0 x 1)
    filter_upwards [disc_mem_nhdsZ 0] with y hy
    by_contra e
    exact hx (by simpa using (h.cut e).sub (mem_disc.mp hy).price)
  reg := by
    constructor
    · have l := h.reg.liftsOn.difZ_local (fun x _ => ⟨Set.subset_univ _, h.hol x⟩)
      unfold Tide.grad
      exact l.comp (f := fun x : K => (x, (1:K))) (LiftsOn.id.pair (.const (1:K))) (fun _ _ => ⟨trivial,trivial⟩)
    · intro x _
      rw [kBall_eq_disc]
      exact (h.hol x).hol_difZ_const (.disc ..) _
  price x := by
    simpa [Tide.grad] using
      (h.hol x).price_difZ_disc (fun y _ => h.price y) mem_disc_self Price.one
  plate x := by
    have a : HolAt χ x := ⟨0,h.hol x⟩
    rw [Tide.grad, ← a.difZ_snd, funext h.plate, difZ_const]

theorem tilt (h : Mild χ) {a} (ha : Price 0 a) : Mild (Tide.dTilt a χ) := by
  let L := Spectrum.dObsB (Lab.skewAxle a)
  change Mild (fun t => L (χ t))
  refine ⟨⟨fun {t} ne => h.cut (fun e => ne (by simp [e])), ?_⟩, ?_, ?_⟩
  · exact ⟨h.reg.lifts.linear L, fun t e => (h.reg.hol t e).linear L⟩
  · have p : Price 0 (Lab.skewAxle a) := by
      intro i j
      have b : Price 0 (Pi.single j (1:K) : Vec) := by
        intro k; rw [Pi.single_apply]; split; exact Price.one; exact Price.zero
      simp only [Lab.skewAxle, of_apply, cross3]
      fin_cases i <;>
        simpa using ((ha _).mul (b _)).sub ((ha _).mul (b _))
    intro t
    change Price 0 (Spectrum.dObs (Lab.skewAxle a) (χ t))
    simpa using Spectrum.price_dObs p (h.price t)
  · intro t
    change (Spectrum.dObs (Lab.skewAxle a) (χ t)).2 = 0
    rw [← Prod.eta (χ t), h.plate, Spectrum.dObs_pair]

end Mild

def up : Vec := Pi.single 2 1

theorem price_axis (j : Fin 3) : Price 0 (Pi.single j 1 : Vec) := by
  intro i; rw [Pi.single_apply]; split; exact Price.one; exact Price.zero

theorem price_up : Price 0 up := price_axis 2

def side (j : Fin 2) : Vec := Pi.single j.castSucc 1

theorem price_side (j) : Price 0 (side j) := price_axis _

/-- Time cutoff. -/
def taper (r t : K) := Call.window ((0-t)/r)

def Covers (r τ : K) : Prop :=
  ∀ t, High 0 (τ-t) → taper r t = 1

theorem covers {r τ : K} (large : 2*(|τ|+1) ≤ r) : Covers r τ := by
  intro t ht
  apply window_one
  have pos : 0 < r := by linarith [abs_nonneg τ]
  have e := ht.abs_lt (ExactPrice.one (A := K)).low
  rw [abs_one] at e
  have w : |t| ≤ |τ| + |τ-t| := by simpa using abs_sub τ (τ-t)
  rw [abs_div, zero_sub, abs_neg, abs_of_pos pos, div_le_iff₀ pos]
  linarith

theorem exists_cover {ι : Type} [Fintype ι] {τ : ι → K} (h : Price 0 τ) :
    ∃ r, ExactPrice 0 r ∧ ∀ i, Covers r (τ i) := by
  let a := ∑ i, |τ i|
  refine ⟨(a+1)+(a+1), ?_, ?_⟩

  · have p : Price 0 a := Price.sum (fun i _ => (h i).abs)
    have q := p.add Price.one
    refine ⟨q.add q, ExactPrice.one.low.of_abs_le ?_⟩
    have ha : 0 ≤ a := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    rw [abs_one]; exact le_trans (by linarith) (le_abs_self _)
  · intro i
    have m : |τ i| ≤ a := Finset.single_le_sum (fun j _ => abs_nonneg (τ j)) (Finset.mem_univ i)
    exact covers (by linarith)

section
variable [Chime]

def ruler (r : K) : Signal := fun t => (taper r t * t) • plate up up

def swatch (r : K) (w : Vec) : Signal := fun t => taper r t • plate up w

theorem ruler_grad [ArcTheory] {r τ} (h : Covers r τ) {t} (ht : High 0 (τ-t)) :
    Tide.grad (ruler r) t = plate up up := by
  have e : ruler r =ᶠ[nhdsZ t] fun s => s • plate up up := by
    filter_upwards [disc_mem_nhdsZ 0] with s hs
    rw [ruler, h s (by simpa using ht.sub (mem_disc.mp hs)), one_mul]
  rw [Tide.grad, difZ_congr e]
  rw [HolAt.id.difZ_smul (HolAt.const _), difZ_const, difZ_id, one_smul, smul_zero, add_zero]

theorem swatch_eq {r τ} (h : Covers r τ) {t} (ht : High 0 (τ-t)) (w : Vec) :
    swatch r w t = plate up w := by
  rw [swatch, h _ ht, one_smul]

variable [Tide] [Normal] [ElemTheory]

theorem mild_cut {r} (hr : ExactPrice 0 r) {w : Vec} (hw : Price 0 w) (f : K → K)
    (l : Lifts f) (hp : ∀ t, Price 0 t → Price 0 (f t)) (hol : ∀ x, Hol f (disc 0 x)) :
    Mild (fun t => (taper r t * f t) • plate up w) := by
  have cut {t} (h : taper r t ≠ 0) : Price 0 t := by
    simpa only [zero_add, div_mul_cancel₀ _ hr.ne_zero, zero_sub, neg_neg] using
      ((price_of_window h).mul hr.price).neg
  refine ⟨⟨fun ne => cut (fun z => ne (by simp [z])), ?_⟩, ?_, by simp [plate]⟩
  · constructor
    · exact (((lift_pull 0 r lift_window).mul l).smul (.const _)).mono (Set.subset_univ _)
    · intro x _
      rw [kBall_eq_disc]
      exact ((hol_pull le_rfl 0 hr.low hol_window x).mul (hol x)).smul (.const _)
  · intro t
    by_cases h : taper r t = 0
    · simp [h, Price.zero]
    have wt : Price 0 (taper r t) := Price.smoothTransition _
    simpa using (wt.mul (hp _ (cut h))).smul (price_plate price_up hw)

theorem ruler_mild {r} (hr : ExactPrice 0 r) : Mild (ruler r) :=
  mild_cut hr price_up _ LiftsOn.id (fun _ h => h) (fun _ => Hol.id)

theorem swatch_mild {r} (hr : ExactPrice 0 r) {w} (hw : Price 0 w) : Mild (swatch r w) := by
  unfold swatch
  simpa using mild_cut hr hw (fun _ => 1) (.const _) (fun _ _ => Price.one) (fun _ => Hol.const _)

end

/-! ## Calibration symbols -/

@[simp] theorem zenith_self (q) : zenith q ⬝ᵥ zenith q = 1 := by
  rw [zenith, KS3.rotate_dot]
  simp [dotProduct, Fin.sum_univ_succ]

@[simp] theorem zenith_east (q ψ) : zenith q ⬝ᵥ east q ψ = 0 := by
  rw [zenith, east, KS3.rotate_dot]
  simp [dotProduct, Fin.sum_univ_succ]

theorem east_unit (q ψ) :
    east q ψ 0 ^ 2 + east q ψ 1 ^ 2 + east q ψ 2 ^ 2 = 1 := by
  have e : east q ψ ⬝ᵥ east q ψ = 1 := by
    rw [east, KS3.rotate_dot]
    simpa [dotProduct, Fin.sum_univ_succ, sq] using K.sin_sq_add_cos_sq ψ
  simpa [dotProduct, Fin.sum_univ_succ, sq, add_assoc] using e

@[simp] theorem up_dot (x : Vec) : up ⬝ᵥ x = x 2 := by
  rw [up, single_dotProduct, one_mul]

section
variable [Chime]

theorem spin_symbol (q ψ β) :
    strike 0 up (pigment q β ψ) = Chime.pole * (zenith q 2 / β) := by
  rw [strike_v]
  change _ * (up ⬝ᵥ _) = _
  rw [up_dot]
  simp [pigment, div_eq_mul_inv, ← KC.ofK_inv]

def turnV (a x : Vec) := (Lab.skewAxle a)ᵀ *ᵥ x

omit [Chime] in
theorem turnV_eq (a x) : turnV a x = cross3 x a := by
  funext i
  fin_cases i <;>
    simp [turnV, Lab.skewAxle, mulVec, dotProduct, Fin.sum_univ_succ, cross3, Pi.single_apply] <;>
    ring

theorem turn_plate [ArcTheory] (a x y : Vec) :
    Spectrum.dObs (Lab.skewAxle a) (plate x y) =
      plate (turnV a x) y + plate x (turnV a y) := by
  rw [plate, Spectrum.dObs_pair]
  refine Prod.ext ?_ (by simp [plate])
  ext i j
  simp only [plate, Prod.fst_add, Matrix.add_apply, mul_apply, of_apply,
    turnV, mulVec, dotProduct, transpose_apply, Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro _ _ <;> ring

theorem turn_swatch [ArcTheory] {r τ} (h : Covers r τ) {t} (ht : High 0 (τ-t)) (a w : Vec) :
    Tide.dTilt a (swatch r w) t =
      plate (turnV a up) w + plate up (turnV a w) := by
  change Spectrum.dObs _ _ = _
  rw [swatch_eq h ht, turn_plate]

variable [Tide] [Normal]

theorem plate_symbol (q ψ β x y) :
    strike (plate x y) 0 (pigment q β ψ) =
      ((x ⬝ᵥ zenith q)*(y ⬝ᵥ zenith q) - (x ⬝ᵥ east q ψ)*(y ⬝ᵥ east q ψ))/β^2 := by
  rw [strike_plate, soak_pigment, soak_pigment]
  simp [div_eq_mul_inv, ← KC.ofK_inv, sq]; ring

end

@[simp] theorem zenith_one : zenith 1 = up := by
  have e (x : Vec) : KS3.rotate 1 *ᵥ x = x :=
    (Reads.one.rotate_mulVec (.rep x)).eq (.rep x)
      (.of_forall (by intro; rw [S3.rotate_one, one_mulVec]))
  rw [zenith, e]
  funext i; fin_cases i <;> simp [up]

/-- Second factor for measuring the primary tilt response. -/
def wing (i : Fin 2) := cross3 (side i) up

theorem wing_zero : wing 0 = -side 1 := by
  funext i
  fin_cases i <;> simp [wing, cross3, side, up]

theorem wing_one : wing 1 = side 0 := by
  funext i
  fin_cases i <;> simp [wing, cross3, side, up]

theorem wing_level (i) : wing i 2 = 0 := by
  simp [wing, cross3, up]

theorem price_wing (i) : Price 0 (wing i) := by
  fin_cases i
  · simpa [wing_zero] using (price_side 1).neg
  · simpa [wing_one] using price_side 0

theorem turn_up (j) : turnV (side j) up = -wing j := by
  rw [turnV_eq]
  funext i; fin_cases i <;> simp [wing, cross3, mul_comm]

theorem turn_wing (i j) : turnV (side j) (wing i) = if i = j then up else 0 := by
  rw [turnV_eq]
  fin_cases i <;> fin_cases j <;> simp [wing_zero, wing_one, cross3, side] <;>
    funext k <;> fin_cases k <;> simp [up]

def mixPct (i j : Fin 2) (ψ : K) :=
  (if i = j then 1 else 0) + (wing j ⬝ᵥ east 1 ψ)*(wing i ⬝ᵥ east 1 ψ)

theorem mix_bounds (i j ψ) :
    (if i = j then 1 else -1/2) ≤ mixPct i j ψ ∧
    mixPct i j ψ ≤ (if i = j then 2 else 1/2) := by
  have u := east_unit 1 ψ
  have z : east 1 ψ 2 = 0 := by simpa using zenith_east 1 ψ
  rw [z] at u
  fin_cases i <;> fin_cases j <;>
    simp [mixPct, wing_zero, wing_one, side, neg_dotProduct, single_dotProduct] <;>
    constructor <;> linarith only [u,
      sq_nonneg (east 1 ψ 0), sq_nonneg (east 1 ψ 1),
      sq_nonneg (east 1 ψ 0 + east 1 ψ 1), sq_nonneg (east 1 ψ 0 - east 1 ψ 1)]

section
variable [Chime] [Tide] [Normal] [ArcTheory] {r τ : K}

theorem mix_symbol (h : Covers r τ) {t} (ht : High 0 (τ-t)) (i j β ψ) :
    strike (Tide.dTilt (side j) (swatch r (wing i)) t) 0 (pigment 1 β ψ) =
      mixPct i j ψ / β^2 := by
  rw [turn_swatch h ht, strike_add_zero, plate_symbol, plate_symbol,
    turn_wing, turn_up, neg_dotProduct, neg_dotProduct]
  have e : up ⬝ᵥ east 1 ψ = 0 := by simpa using zenith_east 1 ψ
  have w (i) : wing i ⬝ᵥ zenith 1 = 0 := by rw [zenith_one, dotProduct_comm, up_dot, wing_level]
  have o : up ⬝ᵥ zenith 1 = 1 := by rw [← zenith_one, zenith_self]
  rw [w, w, o, e, mixPct]
  split <;> simp only [o, zero_dotProduct] <;> ring

theorem ruler_symbol (h : Covers r τ) {t} (ht : High 0 (τ-t)) (β ψ) :
    strike (Tide.grad (ruler r) t) 0 (pigment 1 β ψ) = 1/β^2 := by
  rw [ruler_grad h ht, plate_symbol, ← zenith_one, zenith_self, zenith_east]
  ring

end

/-- Second factor for testing azimuth response at a tilted site. -/
def vane (q : KS3) : Vec := arr3 (-zenith q 1) (zenith q 0) 0

theorem price_vane (q) : Price 0 (vane q) := by
  intro i; fin_cases i
  · exact (price_zenith q 1).neg
  · exact price_zenith q 0
  · exact Price.zero

theorem turn_vane (q) : turnV up (vane q) = zenith q - (zenith q 2) • up := by
  rw [turnV_eq]
  funext i; fin_cases i <;> simp [vane, up, cross3]

def rotPct (q : KS3) (ψ : K) :=
  zenith q 2 * (1 - zenith q 2 ^ 2 + east q ψ 2 ^ 2)

theorem vane_symbol [Chime] [Tide] [Normal] [ArcTheory] {r τ}
    (h : Covers r τ) {t} (ht : High 0 (τ-t)) (q β ψ) :
    strike (Tide.dTilt up (swatch r (vane q)) t) 0 (pigment q β ψ) =
      rotPct q ψ / β^2 := by
  have s : turnV up up = 0 := by
    rw [turnV_eq]
    funext i; fin_cases i <;> simp [up, cross3]

  rw [turn_swatch h ht, strike_add_zero, plate_symbol, plate_symbol, turn_vane, s]
  simp only [sub_dotProduct, smul_dotProduct, up_dot, zenith_self, zenith_east,
    zero_dotProduct, smul_eq_mul, rotPct]
  ring

theorem rot_bounds (q ψ) (lo : 0.5 ≤ zenith q 2) (hi : zenith q 2 ≤ 0.7) :
    0.2 ≤ rotPct q ψ ∧ rotPct q ψ ≤ 2 := by
  have pos : 0 ≤ zenith q 2 := by linarith
  have b : zenith q 2 ^ 2 ≤ 0.5 := by
    exact (pow_le_pow_left₀ pos hi 2).trans (by norm_num)
  have e : east q ψ 2 ^ 2 ≤ 1 := by
    linarith only [east_unit q ψ, sq_nonneg (east q ψ 0), sq_nonneg (east q ψ 1)]
  unfold rotPct
  constructor
  · calc
      _ ≤ 0.5 * 0.5 := by norm_num
      _ ≤ _ := mul_le_mul lo (by linarith [sq_nonneg (east q ψ 2)]) (by norm_num) pos
  · calc
      _ ≤ zenith q 2 * 2 := by
        gcongr
        linarith only [e, sq_nonneg (zenith q 2)]
      _ ≤ _ := by linarith

/-! ## Combining scalar estimates -/

def Span (x lo hi : K) : Prop :=
  Fair 0.75 (x-lo) ∧ Fair 0.75 (hi-x)

namespace Span

theorem sum {ι : Type} [Fintype ι] {x lo hi : ι → K} (h : ∀ i, Span (x i) (lo i) (hi i)) :
    Span (∑ i, x i) (∑ i, lo i) (∑ i, hi i) := by
  rw [Span, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact ⟨Fair.sum (fun i _ => (h i).1), Fair.sum (fun i _ => (h i).2)⟩

variable {x lo hi : K}

theorem price (h : Span x lo hi) (pl : Price 0 lo) (ph : Price 0 hi) : Price 0 x := by
  apply Fair.price
  · simpa using (h.1.mono (by norm_num : (0:ℝ) ≤ 0.75)).add (y := lo) ⟨_,pl,le_rfl⟩
  · rw [show -x = hi - x + -hi by ring]
    exact (h.2.mono (by norm_num)).add ⟨_,ph.neg,le_rfl⟩

theorem exact (h : Span x lo hi) (pl : ExactPrice 0 lo) (pos : 0 < lo) (ph : Price 0 hi) :
    ExactPrice 0 x := by
  obtain ⟨a,b,c⟩ := h.1
  have e := b.high (by norm_num : (0:ℝ) < 0.75)
  refine ⟨h.price pl.price ph, (pl.add e).low.of_abs_le ?_⟩
  have m := e.abs_lt pl.low
  rw [abs_of_pos pos] at m
  rw [abs_of_pos (by linarith [neg_le_abs a])]
  linarith [le_abs_self x]

theorem unit (h : Span x lo lo) (p : ExactPrice 0 lo) : ExactPrice 0 x := by
  have e := h.1.price (by simpa using h.2)
  simpa using p.add (e.high (by norm_num))

theorem within (h : Span x lo hi) {r} (p : Low 0 r) (pos : 0 < r) :
    lo-r ≤ x ∧ x ≤ hi+r := by
  have s {y} (hy : Fair 0.75 y) : -r ≤ y := by
    obtain ⟨a,b,c⟩ := hy
    have m := (b.high (by norm_num)).abs_lt p
    rw [abs_of_pos pos] at m
    exact (abs_le.mp m.le).1.trans c
  exact ⟨by linarith only [s h.1], by linarith only [s h.2]⟩

end Span

def lowMix (i j : Fin 2) : K := if i = j then 1 else -1/2

def hiMix (i j : Fin 2) : K := if i = j then 2 else 1/2

theorem price_two : ExactPrice 0 (2:K) := by
  simpa only [map_ofNat] using ExactPrice.real (c := 2) (by norm_num)

theorem price_lowMix (i j) : Price 0 (lowMix i j) := by
  unfold lowMix; split
  · exact Price.one
  · simpa using Price.one.neg.div price_two.low

theorem price_hiMix (i j) : Price 0 (hiMix i j) := by
  unfold hiMix; split
  · exact price_two.price
  · simpa using Price.one.div price_two.low

theorem stable (A : KMat 2 2) {w} (unit : ExactPrice 0 w) (pos : 0 < w)
    (h : ∀ i j, Span (A i j) (lowMix i j * w) (hiMix i j * w)) :
    Price 0 A ∧ ExactPrice 0 A.det := by
  have pa : Price 0 A := fun i j => (h i j).price
    (by simpa using (price_lowMix i j).mul unit.price)
    (by simpa using (price_hiMix i j).mul unit.price)

  rw [det_fin_two]
  refine ⟨pa, ?_, ?_⟩
  · simpa using ((pa 0 0).mul (pa 1 1)).sub ((pa 0 1).mul (pa 1 0))
  have ten : ExactPrice 0 (10:K) := by
    simpa only [map_ofNat] using ExactPrice.real (c := 10) (by norm_num)
  have b : Low 0 (w/10) := by simpa using (unit.div ten).low
  have bound (i j) := (h i j).within b (by positivity)
  have diag (i) : 0.9*w ≤ A i i := by
    have m := (bound i i).1
    rw [lowMix, ite_eq_left rfl] at m
    linarith only [m]
  have off (i j) (ne : i ≠ j) : |A i j| ≤ 0.6*w := by
    have m := bound i j
    rw [lowMix, hiMix, ite_eq_right ne, ite_eq_right ne] at m
    rw [abs_le]
    constructor <;> linarith only [m]
  have p := mul_le_mul (diag 0) (diag 1) (by positivity) (le_trans (by positivity) (diag 0))
  have q := mul_le_mul (off 0 1 (by decide)) (off 1 0 (by decide)) (abs_nonneg _) (by positivity)
  rw [← abs_mul] at q
  have three : ExactPrice 0 (3:K) := by
    simpa only [map_ofNat] using ExactPrice.real (c := 3) (by norm_num)
  have e : Low 0 (w^2/3) := by simpa using ((unit.pow 2).div three).low
  apply e.of_abs_le
  rw [abs_of_pos (by positivity)]
  refine le_trans ?_ (le_abs_self _)
  linarith only [p,(abs_le.mp q).2,sq_nonneg w]

end

section
open ZoomCalc Pack Screen Matrix Normal Mem
open Phosphor (spark Mixed Zonal turn)

variable [Request] [Design] [Block]
variable [Tide] [Chime]

omit [Tide] in
theorem ruler_zonal (r) : Zonal (ruler r) := by
  refine fun t => ⟨by simp [ruler, plate], fun i j h => ?_⟩
  by_cases a : i = 2
  · refine ⟨a, by_contra fun b => h ?_⟩
    simp [ruler, plate, up, Pi.single_eq_of_ne b]
  · exact (h (by simp [ruler, plate, up, Pi.single_eq_of_ne a])).elim

omit [Tide] in
theorem swatch_mixed (r) {w} (h : w 2 = 0) : Mixed (swatch r w) := by
  refine fun t => ⟨by simp [swatch, plate], fun i j k => ?_⟩
  by_cases a : i = 2
  · refine ⟨a, fun b => k ?_⟩
    simp [swatch, plate, b, h]
  · exact (k (by simp [swatch, plate, up, Pi.single_eq_of_ne a])).elim

theorem Assay.span {X frm τ β χ v lo hi} (h : Assay X frm τ β)
    (hc : Mild χ) (hv : Price 0 v) (or : v = 0 ∨ χ = 0)
    (pl : Price 0 lo) (ph : Price 0 hi)
    (bound : ∀ t, High 0 (τ-t) → ∀ ψ,
      strike (χ t) v (pigment frm β ψ) ∈ Set.Icc lo hi) :
    Span (gleam χ v X) (lo * waveMass X) (hi * waveMass X) := by

  unfold waveMass
  constructor
  · simpa [sub_eq_add_neg] using h hc hv or Price.one pl.neg (fun t ht ψ => by
      linarith only [(bound t ht ψ).1])
  · rw [sub_eq_add_neg, add_comm]
    simpa using h hc hv or Price.one.neg ph (fun t ht ψ => by
      linarith only [(bound t ht ψ).2])

variable [Loom] [Loft]

def shine (i : Site) (χ : Signal) (v : Vec) : K :=
  ∫ᶻ w, gleam χ v (Loft.o.X i w) ∂gridZ

omit [Chime] in
theorem shine_op [TideDetail] (i χ) : shine i χ 0 = spark i χ := by
  simp only [shine, gleam, rayOp_op, spark]

omit [Chime] in
theorem shine_spin [TideDetail] : shine 0 0 up = Phosphor.spin := by
  simp only [shine, gleam, rayOp_spin, up, Phosphor.spin]

/-- Primary part of Phosphor. -/
structure MainSpark : Prop where
  pole : ExactPrice 0 Phosphor.spin
  clock : ∃ χ, BroadAt 0 χ ∧ Zonal χ ∧ ExactPrice 0 (spark 0 (Tide.grad χ))
  tilt : ∃ χ, (∀ i, BroadAt 0 (χ i) ∧ Mixed (χ i)) ∧
    Price 0 (turn χ) ∧ ExactPrice 0 (turn χ).det

variable [Normal] [TideDetail] [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory]

theorem mainSpark_finite {ι : Type} [Fintype ι] (X : ι → Rad) (τ β : ι → K)
    (count : ∀ χ v, shine 0 χ v = ∑ i, gleam χ v (X i))
    (time : Price 0 τ) (radius : ∀ i, ExactPrice 0 (β i))
    (test : ∀ i, Assay (X i) 1 (τ i) (β i))
    (skew : ExactPrice 0 (∑ i, waveMass (X i) / β i))
    (w : ExactPrice 0 (∑ i, waveMass (X i) / β i ^ 2))
    (pos : 0 < ∑ i, waveMass (X i) / β i ^ 2) :
    MainSpark := by
  obtain ⟨r,hr,cover⟩ := exists_cover time
  constructor
  · rw [← shine_spin, count]

    have e := Normal.pole.mul skew
    rw [zero_add, Finset.mul_sum] at e
    refine Span.unit (Span.sum (fun i => ?_)) e
    rw [show Chime.pole * (_ / β i) = (Chime.pole / β i) * waveMass (X i) by ring]
    have p : Price 0 (Chime.pole / β i) := by simpa using Normal.pole.price.div (radius i).low
    refine Assay.span (test i) Mild.zero price_up (.inr rfl) p p (fun t ht ψ => ?_)
    rw [Pi.zero_apply, spin_symbol, zenith_one]; simp [up, div_eq_mul_inv]
  · have m := ruler_mild hr
    refine ⟨_, m.broad, ruler_zonal _, ?_⟩
    rw [← shine_op, count]
    refine Span.unit (Span.sum (fun i => ?_)) w
    rw [div_eq_inv_mul]
    have p : Price 0 ((β i)^2)⁻¹ := by simpa using ((radius i).pow 2).inv.price
    refine Assay.span (test i) m.grad Price.zero (.inl rfl) p p (fun t ht ψ => ?_)
    simp [ruler_symbol (cover i) ht]
  · have m (j) := swatch_mild hr (price_wing j)
    refine ⟨_, (fun j => ⟨(m j).broad, swatch_mixed _ (wing_level j)⟩), stable _ w pos ?_⟩
    intro j k
    rw [turn, of_apply, ← shine_op, count, Finset.mul_sum, Finset.mul_sum]
    refine Span.sum (fun i => ?_)

    have eq (c : K) : c * (waveMass (X i) / β i ^ 2) = (c / β i ^ 2) * waveMass (X i) := by ring
    rw [eq, eq (hiMix j k), show lat k = side k from rfl]
    have price {c} (pc : Price 0 c) : Price 0 (c / β i ^ 2) := by
      simpa using pc.div ((radius i).pow 2).low
    refine Assay.span (test i) ((m j).tilt (price_side k)) Price.zero (.inl rfl)
      (price (price_lowMix ..)) (price (price_hiMix ..)) (fun t ht ψ => ?_)
    rw [mix_symbol (cover i) ht]
    obtain ⟨l,u⟩ := mix_bounds j k ψ
    exact ⟨div_le_div_of_nonneg_right l (sq_nonneg _), div_le_div_of_nonneg_right u (sq_nonneg _)⟩

end

section
open ZoomCalc Pack Screen Matrix Normal Mem
variable [Request] [Design] [Block] [Loom]

/-! ## Summing estimates over the label grid -/

theorem Fair.grid [IntegrationTheory] [GenericTheory] {p : ℝ} {f : Word → K}
    (l : LiftsOn f {w | IntWord w}) (supp : ∀ w, IntWord w → f w ≠ 0 → Short w)
    (h : ∀ w, IntWord w → Fair p (f w)) :
    Fair p (integralZ gridZ f) := by
  rw [gridZ_eq_readZ l supp]
  have k : LiftsOn f readZ.set := l.mono (fun _ => int_readZ)
  apply Fair.integral k.integrableZ
  simpa using price_integralZ_finite mass_readZ ((LiftsOn.const _).min k)
    (fun w hw => (h w (int_readZ hw)).lower)

section
variable [KIPTheory] {X : Sheaf}

theorem lift_read (hx : X.Plain) {Y : Sheaf}
    (hy : LiftsOn (Function.uncurry Y) ({w | IntWord w} ×ˢ Set.univ)) :
    LiftsOn (fun w => (kip2 (X w) (Y w)).re) {w | IntWord w} :=
  (liftsOn_kip2 (hx.lifts.mono (fun _ h => h.1)) hy
    (fun w _ x ne _ => (hx.band w).band.support x ne)).re

theorem lift_mass [MomentTheory] (hx : X.Plain) :
    LiftsOn (fun w => waveMass (X w)) {w | IntWord w} :=
  lift_read hx
    ((MomentTheory.dens_laws.act_lifts (s := {w | IntWord w}) (w := fun _ => 1)
      (fun _ _ => RegularZ.const 1) (fun w _ => hx.band w) (.const _) hx.lifts).mono
      (fun _ h => h.1))

variable [Tide] [TideDetail]

theorem lift_op {q χ} (hx : X.Plain) (px : Price q X) (hc : Mild χ) :
    LiftsOn (fun w => (kip2 (X w) (Tide.op χ (X w))).re) {w | IntWord w} :=
  lift_read hx (TideDetail.op_lifts (χ := fun _ => χ) (by norm_num)
    (fun _ _ => hc.test (by norm_num)) (fun w _ => hx.band w)
    (fun _ _ => hc.price) (fun w _ => px w)
    (hc.reg.liftsOn.comp (.snd .id) (fun _ _ => trivial))
    (hx.lifts.mono (fun _ h => h.1)))

variable [MomentTheory] [IntegrationTheory] [GenericTheory]

def net (X : Sheaf) : K := ∫ᶻ w, waveMass (X w) ∂gridZ

theorem span_net {q χ lo hi} (hx : X.Plain) (px : Price q X) (hc : Mild χ)
    (h : ∀ w, IntWord w → X w ≠ 0 →
      Span (gleam χ 0 (X w)) (lo * waveMass (X w)) (hi * waveMass (X w))) :
    Span (∫ᶻ w, (kip2 (X w) (Tide.op χ (X w))).re ∂gridZ) (lo * net X) (hi * net X) := by
  simp only [gleam, rayOp_op] at h
  have wgt (c : K) := (LiftsOn.const c).mul (lift_mass hx)
  have op := lift_op hx px hc
  rw [Span, net, ← integralZ_const_mul, ← integralZ_const_mul,
    ← integralZ_sub, ← integralZ_sub]
  constructor
  · apply Fair.grid (op.sub (wgt lo))
    · intro w _ ne
      exact hx.short (fun e => ne (by simp [waveMass, e, kip2_zero_left]))
    · intro w hw
      by_cases e : X w = 0
      · exact Fair.nonneg (by simp [waveMass, e, kip2_zero_left])
      · exact (h w hw e).1
  · apply Fair.grid ((wgt hi).sub op)
    · intro w _ ne
      exact hx.short (fun e => ne (by simp [waveMass, e, kip2_zero_left]))
    · intro w hw
      by_cases e : X w = 0
      · exact Fair.nonneg (by simp [waveMass, e, kip2_zero_left])
      · exact (h w hw e).2

variable [Chime] [Normal] [ArcTheory] [ElemTheory]

theorem oblique {q : ℝ} (hx : X.Plain) (px : Price q X)
    (mass : ExactPrice 0 (net X)) (pos : 0 < net X)
    (frm : KS3) (lo : 0.5 ≤ zenith frm 2) (hi : zenith frm 2 ≤ 0.7)
    (test : ∀ w, IntWord w → X w ≠ 0 → ∃ β, |β| = 1 ∧ Assay (X w) frm 0 β) :
    ∃ χ, BroadAt 0 χ ∧ Phosphor.Mixed χ ∧
      ExactPrice 0 (∫ᶻ w,
        (kip2 (X w) (Tide.op (Tide.dTilt up χ) (X w))).re ∂gridZ) := by
  have two : ExactPrice 0 (2:K) := price_two
  have cover := covers (τ := 0) (r := 2) (by norm_num)
  have m := swatch_mild two (price_vane frm)
  refine ⟨_, m.broad, swatch_mixed _ (by simp [vane]), ?_⟩
  have c : ExactPrice 0 (0.2:K) := by
    rw [show (0.2:K) = 2/10 by norm_num]
    simpa only [map_div₀, map_ofNat] using ExactPrice.real (c := 2/10) (by norm_num)
  refine Span.exact (span_net hx px (m.tilt price_up) (lo := 0.2) (hi := 2) ?_)
    (by simpa using c.mul mass) (by positivity) (by simpa using (two.mul mass).price)
  intro w hw ne
  obtain ⟨β,b,h⟩ := test w hw ne
  refine Assay.span h (m.tilt price_up) Price.zero (.inl rfl) c.price two.price
    (fun t ht ψ => ?_)
  rw [vane_symbol cover ht, ← sq_abs, b, one_pow, div_one]
  exact rot_bounds frm ψ lo hi

end

end

/-!
# Finding marker readings

Reflecting proof, ADS `isynth`, `iprice`. Application to the
primary site and to a selected oblique site. These packet readings
provide the signals for calibrating time and axes; this includes the
existence of a site for detecting rotation around the primary vertical.

Provider for `Phosphor`.
-/

section
open ZoomCalc Pack Screen Mem WGeo
open Phosphor (spark Mixed)

variable [Request] [Design] [Block] [Loom]

/-- Every nonzero wave in this cell passes the calibration-probe test for
its frame and some participating ruling. -/
def Tested [Tide] [Chime] (s : Stem) : Prop :=
  ∀ w, s.X w ≠ 0 → ∃ i, w i ≠ 0 ∧
    Assay (s.X w) s.can.frm (s.can.τ i) (s.can.impact i)

/-- At a site with color zero inactive, all energy comes from count-weighted
ordinary labels as above. -/
theorem net_eq {s : Stem} {p} (h : Sheaf.Fits s.can false p s.X) (off : s.can.flag 0 = 0) :
    net s.X = s.σ := by
  unfold net Bud.σ budMass
  congr 1
  funext w
  by_cases ne : s.X w = 0
  · simp [ne, waveMass, kip2_zero_left]
  obtain ⟨i,_,live,use⟩ := (h.shot ne).1.2
  have z : w 0 = 0 := by
    by_contra hw
    have a := (use 0 hw).symm
    simp [off, live] at a
  simp [satDeg, z]

omit [Loom] in
theorem price_pond {x} (h : x ∈ pond) : ExactPrice 0 x ∧ 0 < x := by
  obtain ⟨(lo : 0.8 ≤ x), (hi : x ≤ 1.2)⟩ := h
  have pos : 0 < x := by linarith
  have half : ExactPrice 0 (2:K)⁻¹ := by simpa using price_two.inv
  exact ⟨⟨price_two.price.of_le pos.le (by linarith), half.low.of_abs_le (by
    rw [abs_of_pos pos, abs_of_pos (by norm_num)]; linarith)⟩, pos⟩

section
variable [Through] [Tide] [Chime] [TideDetail] [Normal]
  [FitTheory] [KIPTheory] [MomentTheory]
  [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory]

theorem dye_spark {d : Dye} {W p σ α t} (run : d.Run W p σ α)
    (off : d.stem.can.flag 0 = 0) (ready : d.stem.Ready false t) (mass : σ ∈ pond)
    (angle : d.c ∈ Set.Icc 0.59 0.65) (test : Tested d.stem) :
    ∃ χ, BroadAt 0 χ ∧ Mixed χ ∧
      ExactPrice 0 (∫ᶻ w,
        (kip2 (d.stem.X w) (Tide.op (Tide.dTilt up χ) (d.stem.X w))).re ∂gridZ) := by
  have deck := ready.deck
  have buf : d.stem.can.Buffered false t :=
    ⟨deck.tier, ⟨false, deck.valid.basic, le_rfl⟩, deck.valid.fits, deck.drop⟩
  have px := (Bud.price_iff.mp ready.price.1).2.2.2.2.2
  have mass' : net d.stem.X ∈ pond := by rwa [net_eq ready.fits.X off, run.mass]
  have z : zenith d.stem.can.frm 2 = d.c := by
    simpa [zenith, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Stem.body] using run.vertical 2
  obtain ⟨unit,pos⟩ := price_pond mass'
  refine oblique (ready.fits.X.plain buf) px unit pos d.stem.can.frm ?_ ?_ ?_
  · rw [z]; exact le_trans (by norm_num) angle.1
  · rw [z]; exact angle.2.trans (by norm_num)
  intro w _ ne
  obtain ⟨i,_,a⟩ := test w ne
  rw [run.τ] at a
  refine ⟨_, ?_, a⟩
  rw [Canopy.impact, run.b, Pi.one_apply, one_mul]
  split <;> simp

variable [Book] [WGeo.Prime] [Palette] [PaletteOK] [Script] [ScriptOK]
  [Motif.GridLaw] [Vapor] [Loft] [Lock.Foundry] [LoftLinks]

theorem marker_spark
    (test : ∀ i, i ≠ 0 → Script.t i = 1 → (Script.port i).vert = 1 →
      (Script.port i).ell = mon 1 → (Script.port i).ts = 0 →
      Tested (Loft.dye i).stem) :
    ∃ i, i ≠ 0 ∧ (Loft.tray i).flag 0 = 0 ∧
      ∃ χ, BroadAt 0 χ ∧ Mixed χ ∧ ExactPrice 0 (spark i (Tide.dTilt up χ)) := by
  obtain ⟨i,hi,ht,ang,vert,ell,ts⟩ := Motif.exists_marker
  obtain ⟨port,-,mass⟩ := LoftLinks.script hi
  have angle : (Loft.dye i).c ∈ Set.Icc 0.59 0.65 := by
    rwa [Loft.dye, ht, PaletteOK.endpt port mass]
  have run := LoftLinks.run hi
  have off : (Loft.dye i).stem.can.flag 0 = 0 := by
    by_contra active
    exact (run.sat.mp active) ts
  have perfect := LoftLinks.perfect base_mem_acres i
  rw [LoftLinks.ordinary hi, decide_eq_false hi] at perfect
  refine ⟨i,hi,by rwa [LoftLinks.tray hi],?_⟩
  unfold spark
  rw [LoftLinks.X hi]
  exact dye_spark run off perfect.toReady mass angle (test i hi ht vert ell ts)

end

/-! ## Cell coordinates for the packet test -/

section
variable {s : Seat} {pr : Bool} {r sat : ℝ} {z : Vars}
variable (h : s.Sound pr r sat)

omit [Block] [Loom] in
theorem slot_bounds : 0 < a₀ ∧ a₀ ≤ 1/10^100 ∧ a₁ ≤ a₀ := by
  constructor
  · price []
  constructor <;> price []

include h

theorem widths (w) :
    |(s.venue r sat r).pw w - 1| ≤ a₀ ∧
    |r - 1| ≤ a₀ ∧
    |(s.venue r sat r).ew w - 1| ≤ a₀ := by
  have ok (x : ℝ) (hx : r ≤ x) (hs : x ≤ sat) : |x-1| ≤ a₀ := by
    have hi : sat ≤ 1+a₁ := h.sat_le
    rw [abs_le]; constructor <;> linarith only [hx,hs,h.left,hi,slot_bounds.2.2]
  have er := ok r le_rfl h.sat_ge
  have es := ok sat h.sat_ge le_rfl
  simp only [Venue.pw, Venue.ew, Seat.venue, max_eq_right h.sat_ge]
  split <;> exact ⟨by assumption,er,by assumption⟩

theorem betaH {w i} (use : s.board.Uses w i) (pure : s.board.Pure w) :
    Canopy.avg w s.β = s.board.impact i := by
  apply Canopy.avg_eq _ _ use.ne_zero
  intro j ne
  have flag := pure j i ne use.1
  have nz : s.Active j := flag.trans_ne use.2.1
  have radius := (h.valid.basic.chamber nz (congrArg abs flag)).2
  rw [← h.beta nz, Canopy.impact, Canopy.impact, radius, flag]

variable (v : (s.venue r sat r).Normal pr z)
include v

theorem harm_price : Price (-0.05) (s.atZ z).harm := by
  have pz := v.small.price
  change Price (10^8 * (auxTop - r)) z at pz
  rw [Seat.atZ]
  simp only [Vars.add_harm, h.harm, zero_add]
  exact (Vars.price_iff.mp pz).2.2.2.2.2.2.mono (by linarith only [h.sat_ge, h.sat_le])

theorem window_at [Through] [CoverTheory] :
    s.View pr r sat r (s.atZ z) ∧ s.Window pr r sat r (s.atZ z) r := by
  have top := h.sat_ge.trans h.sat_le
  have stop : s.Stop pr r sat r z := ⟨h,le_rfl,top,v.toVisit⟩
  have frame := CoverTheory.frame stop (lam := 0) ⟨High.zero, fun ne => (ne rfl).elim⟩
  have le : r ≤ 1.1 := top.trans (by
    unfold auxTop; linarith only [slot_bounds.2.2,slot_bounds.2.1])
  exact ⟨frame.view, frame.window ⟨le_rfl, le, .inr v⟩⟩

variable [Through] [CoverTheory] [Tide] [Chime] [TideDetail] [Normal]
  [Kinematics] [MomentTheory] [RibbonTheory] [ArcTheory] [ElemTheory]
  [GenericTheory] [IntegrationTheory]

theorem tested_board :
    ∀ w, s.waves (s.atZ z) w ≠ 0 → ∃ i, w i ≠ 0 ∧
      Assay (s.waves (s.atZ z) w) s.frm (s.τ i) (s.board.impact i) := by
  obtain ⟨view,win⟩ := window_at h v
  intro w ne
  have pos := (view.positive w).mp (win.waves.shot ne)
  obtain ⟨bp,br,be⟩ := widths h w
  obtain ⟨a,b,_⟩ := slot_bounds
  by_cases harm : Harm w
  · have pure := view.pure ne
    obtain ⟨i,use⟩ := pos.1.2
    refine ⟨i, use.1, ?_⟩
    have time : Canopy.avg w s.τ = s.τ i := h.valid.basic.time use
    rw [view.waves_harm harm, ← betaH h use pure, ← time]
    intro χ v' m n
    exact assay_packet a b bp br be (win.tunedH pos pure) (view.ampH w)
      (view.price_ampH w (harm_price h v w))
  · unfold Harm at harm
    push Not at harm
    obtain ⟨i,rfl⟩ := harm
    have nz : Stem.car i i ≠ 0 := by simp [Stem.car]
    have act := (pos.1.uses nz).2.1
    refine ⟨i, nz, ?_⟩
    rw [view.waves_car, h.beta act]
    intro χ v' m n
    exact assay_packet a b bp br be (win.tuned act) (view.amp i)
      ((view.price_amp i).mono (by norm_num))

omit h v in
theorem tested_hot (hot : s.Hot pr r sat z) :
    Tested (s.form pr 0 (s.atZ z)) := by
  cases pr <;> exact tested_board hot.toSound hot.normal

end

/-! ## Primary site sums -/

theorem count_finite [IntegrationTheory] {ι : Type} [Fintype ι] {label : ι → Word}
    (inj : Function.Injective label) (int : ∀ i, IntWord (label i))
    (f : Word → K) (supp : ∀ w, f w ≠ 0 → w ∈ Set.range label) :
    integralZ gridZ f = ∑ i, f (label i) := by
  classical
  have e : f = fun w => ∑ i, if w = label i then f (label i) else 0 := by
    funext w
    by_cases h : w ∈ Set.range label
    · obtain ⟨i,rfl⟩ := h
      simp [inj.eq_iff]
    · have g (i) : w ≠ label i := fun e => h ⟨_,e.symm⟩
      have z : f w = 0 := by_contra fun ne => h (supp w ne)
      simp [g,z]
  conv => lhs; rw [e]
  rw [integralZ_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [gridZ_eq_single (x := label i) _ (fun _ _ ne => ite_eq_right ne), ite_eq_left rfl]
  exact cartInt_word.mpr (int i)

omit [Loom] in
theorem pos_sum {ι : Type} [Fintype ι] [Nonempty ι] {x : ι → K}
    (h : ∀ i, ExactPrice 0 (x i) ∧ 0 < x i) :
    ExactPrice 0 (∑ i, x i) ∧ 0 < ∑ i, x i := by
  let i : ι := Classical.ofNonempty
  have e := Finset.single_le_sum (fun j _ => (h j).2.le) (Finset.mem_univ i)

  have pos := lt_of_lt_of_le (h i).2 e
  exact ⟨⟨Price.sum (fun j _ => (h j).1.price), (h i).1.low.of_abs_le (by
    rwa [abs_of_pos (h i).2, abs_of_pos pos])⟩,pos⟩

variable [Book]

section
open WGeo.Pose
omit [Loom]

theorem minority {p : Pose} (hp : p.Valid)
    (log : logPlume = K.real (1-a₀) * K.logSize)
    (i : Chamber) :
    2 * (p.b i / logPlume) ≤ 1/2 := by
  have f : (1/2:K) ≤ K.real (1-a₀) := by
    have m : 1/2 ≤ 1-a₀ := by linarith only [slot_bounds.2.1]
    simpa only [map_div₀, map_one, map_ofNat] using K.real_strictMono.monotone m
  have g : 1/2 * K.logSize ≤ logPlume := by
    rw [log]; exact mul_le_mul_of_nonneg_right f K.logSize_pos.le
  have pos : 0 < logPlume := lt_of_lt_of_le (mul_pos (by norm_num) K.logSize_pos) g
  have high : 8*(21/20 * targetB i) < K.logSize := by
    have h := K.real_lt_logSize (8*(21/20 * (book.lock i / (2 * book.m i))))
    rwa [map_mul, map_ofNat, map_mul, map_div₀, map_ofNat, map_ofNat] at h
  rw [← mul_div_assoc, div_le_iff₀ pos]
  linarith only [hp.hi i, high, g]

end

open WGeo.Pose
variable [PoseTheory]

/-- After subtracting the minority, a positive primary signal remains. -/
theorem positive_diff {p : Pose} (hp : p.Valid) (i : Chamber) :
    ExactPrice 0 (p.energy (major i) - p.energy (minor i)) ∧
    0 < p.energy (major i) - p.energy (minor i) := by
  have half : ExactPrice 0 (mass i / 2) := by
    simpa using (PoseTheory.mass_price i).div price_two
  have lo : 0 < mass i / 2 := half_pos (PoseTheory.mass_pos i)
  have le : mass i / 2 ≤ p.energy (major i) - p.energy (minor i) := by
    change mass i / 2 ≤ mass i * (1 - p.b i / logPlume) - mass i * (p.b i / logPlume)
    rw [div_eq_mul_one_div (mass i), ← mul_sub]
    exact (mul_le_mul_of_nonneg_left
      (by linarith only [minority hp PoseTheory.logPlume_eq i])
      (PoseTheory.mass_pos i).le)
  have ep e := (PoseTheory.energy_price hp e).price
  refine ⟨⟨(ep _).sub (ep _), half.low.of_abs_le ?_⟩, lo.trans_le le⟩
  rw [abs_of_pos lo]; exact le.trans (le_abs_self _)

theorem skew_total {p : Pose} (hp : p.Valid) :
    ExactPrice 0 (∑ e, p.energy e / beta e) := by
  rw [Fintype.sum_prod_type]
  refine (pos_sum ?_).1
  intro i
  rw [Fintype.sum_bool]
  have posR : 0 < Pose.R i := by simpa [Pose.R] using K.real_strictMono (book_good.R_pos i)
  change ExactPrice 0 (_ / -Pose.R i + _ / Pose.R i) ∧ 0 < _ / -Pose.R i + _ / Pose.R i
  rw [add_comm, div_neg, ← sub_eq_add_neg, ← sub_div]
  obtain ⟨d,pos⟩ := positive_diff hp i
  have wd := d.div (PoseTheory.beta_price (major i))
  rw [sub_zero] at wd
  exact ⟨wd, div_pos pos posR⟩

omit [PoseTheory] in
theorem int_label (e) : IntWord (poseLabel e) := by
  intro i
  rw [poseLabel, Stem.car, Pi.single_apply]
  split
  · exact IntK.one
  · exact IntK.zero

theorem label_inj : Function.Injective poseLabel := by
  intro e e' h
  apply PoseTheory.clr_injective
  by_contra ne
  simpa [poseLabel, Stem.car, ne] using congrFun h (clr e)

variable [Through] [Loft] [Tide] [Chime] [TideDetail] [Normal] [UniformPair]
  [ArcTheory] [ElemTheory] [TransferTheory] [FilterTheory] [IntegrationTheory]

theorem primary_spark {p : Pose} (hp : p.Valid)
    {V s d} (hs : Posed p V s d)
    (link : Loft.o.X 0 = s.X) (test : Tested s) :
    MainSpark := by
  have rad := PoseTheory.beta_price
  have each (e) :
      ExactPrice 0 (waveMass (s.X (poseLabel e)) / beta e ^ 2) ∧
      0 < waveMass (s.X (poseLabel e)) / beta e ^ 2 := by
    rw [hs.energy]
    refine ⟨?_, div_pos (PoseTheory.energy_pos hp _) (sq_pos_of_ne_zero (rad e).ne_zero)⟩
    simpa using (PoseTheory.energy_price hp e).div ((rad e).pow 2)
  obtain ⟨sum,pos⟩ := pos_sum each
  refine mainSpark_finite _ (fun e => p.T e.1) beta ?_ ?_ rad ?_ ?_ sum pos

  · intro χ v
    unfold shine
    rw [link]
    apply count_finite label_inj int_label
    intro w hw
    obtain ⟨e,rfl⟩ := hs.carrier w (by
      intro z; exact hw (by simp [gleam, z, kip2_zero_left]))
    exact ⟨e,rfl⟩
  · intro e
    have t := PoseTheory.haze_price.price.of_abs_le
      ((hp.time e.1).trans (le_abs_self _))
    simpa using t.add (Price.real (book.T e.1))
  · intro e
    obtain ⟨i,hi,a⟩ := test (poseLabel e) (by
      intro z
      have en := hs.energy e
      rw [z] at en
      simp only [waveMass, kip2_zero_left] at en
      exact (PoseTheory.energy_pos hp e).ne (by simpa using en))
    have : i = clr e := by
      by_contra ne; exact hi (by simp [poseLabel, Stem.car, ne])
    subst i
    have t : p.can.τ (clr e) = p.T e.1 := PoseTheory.color_clr _ _
    rw [hs.can, PoseTheory.impact, t] at a
    exact @a
  · simp_rw [hs.energy]
    exact skew_total hp

theorem makePhosphor [Vapor] [WGeo.Prime] [Palette] [Script] [Lock.Foundry] [LoftLinks]
    [Preset] [PresetOK] [PrimeLaws] [PrimeOK] [PaletteOK] [ScriptOK] [Motif.GridLaw]
    [FitTheory] [KIPTheory] [MomentTheory] [GenericTheory] [Kinematics] [RibbonTheory]
    [CoverTheory] [EmberPrimary] [EmberTone] : Phosphor := by
  have h := PresetOK.posed PrimeLaws.valid PrimeOK.raw
  rw [PrimeOK.cell] at h
  have prime : MainSpark := by
    refine primary_spark PrimeLaws.valid h LoftLinks.X_zero ?_
    obtain ⟨s,z,hot,e⟩ := EmberPrimary.get
    rw [← e]
    exact tested_hot hot
  refine ⟨prime.pole, prime.clock, prime.tilt, marker_spark ?_⟩
  intro i hi _ _ _ ts
  obtain ⟨p,t,m⟩ := LoftLinks.script hi
  obtain ⟨r,s,z,_,hot,e⟩ := EmberTone.get p ts t m i.spin
  rw [Loft.dye, ← e]
  exact tested_hot hot

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.Ping.makePhosphor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Ping
