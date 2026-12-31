module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Barrel.Shop.Mirror
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVac.Phase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.RawVacTruncation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Luma.PatchAlchemy

/-!
# The hard part contributed by one center

We collect just the page data used in the ring estimates and expand first
in BL polar coordinates. This is the expansion before returning to EF and
before trading the phase for the even simpler linear one used in Seed.
The second part then performs that return and trade, completing
the expansion at the symbolic level.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Barrel.Shop

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Carry the whole toolkit telescope for these internal theorems

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section
open Ultra ZoomCalc Filter Topology
open scoped Matrix ContDiff FastInstances FastInstances.Normed Matrix.Norms.Elementwise

variable [Request] [Design] [Block]
variable [TransferTheory] [ArcTheory]
variable [AxK.Theory] [KerrK.Theory] [Atlas.Geometry] [ElemTheory]
variable [Ridge]
open AxK

variable [Ridge.Valid] [Radii.Spec]
variable [FourierTheory] [IntegrationTheory]
open T.Round (axial nVal)
open RawVac

open Ell

abbrev cost : ℝ := rVal + s 250

structure Stave (j : Center) where
  δ : KV 2
  detune : Price 0 δ
  page : Ward.Tensor
  quality : Ward.Page (space j δ Set.univ) cost page
  peak (Z ψ) : Price tall (page Z ψ)
  vanishes {Z} : ¬ Luma.Ring Z → page Z = 0
  mean (Z) : (∫ᶻ ψ, page Z ψ ∂unitZ) = 0
  mixed (Z) (a b) {k} : CartInt k → k 0 ≠ 0 → k 1 ≠ 0 →
    Price (3 * hVal) (fourierCoeffZ (fun ψ => KC.ofK (page Z ψ a b)) k)
  hard : Flask
  support {X} : hard X ≠ 0 → X ∈ Mer.tube
  atlas {p} : p ∈ Atlas.domain →
    pull (Atlas.chartJac p) (hard (Atlas.chart p)) = fill j δ page 0 p

theorem omegaP (i) : Price 0 (Atlas.omega i) := by
  fin_cases i
  · exact Atlas.omega_zero_sh.price
  · exact Atlas.omega_one_sh.price

theorem piExact : ExactPrice 0 K.pi := (Shadows.real _).exactPrice Real.pi_pos.ne'

namespace Stave

variable {j : Center} (w : Stave j)
variable {X q q' : KV 4} {v : KV 4}

/-- BL time frequency. -/
def σ := freq j w.δ

def play (q : KV 4) : KV 2 := fun i =>
  (w.σ i * q 0 + axial j i * q 1) / (2 * K.pi)

theorem sigmaDiff (i) :
    Price (nVal + tall) (w.σ i + axial j i * Atlas.omega i) := by
  unfold σ freq
  rw [show _ + axial j i * Atlas.omega i =
    axial j i * hZ ^ 2 * w.δ i * (Atlas.omega i.rev - Atlas.omega i) by ring]
  zprice [w.detune i, Round.axial_exact j i, omegaP i, omegaP i.rev]

theorem sigmaP (i) : Price nVal (w.σ i) := by
  rw [← add_sub_cancel_right (w.σ i) (axial j i * Atlas.omega i)]
  zprice [w.sigmaDiff i, Round.axial_exact j i, omegaP i]

theorem playTray (d : q' ∈ tray (-nVal) cost q) :
    w.play q' ∈ disc 0 (w.play q) := by
  refine high_pi_iff.mpr (fun i => ?_)
  simp only [Pi.sub_apply, play, ← sub_div, add_sub_add_comm, ← mul_sub]
  have a : High (-nVal) (q' 0 - q 0) := d 0
  have b : High (-nVal) (q' 1 - q 1) := d 1
  zprice [a, b, piExact, w.sigmaP i, Round.axial_exact j i]

theorem exact (h : Focus q) :
    cross w.hard q = pull (stem q) (w.page (pin j q) (w.play q)) := by
  have e : phase j w.δ (top2 (Atlas.unpolar q)) = w.play q := by
    funext i
    rw [phase_eq]
    conv => rhs; rw [← Atlas.polar_unpolar h]
    rfl
  have a := w.atlas h.domain
  rw [fill, e, zero_add, h.chart, ← h.jacAt] at a
  simp only [Atlas.unpolar, bot2_stack2] at a
  rw [pin, ← a, ← pull_mul, h.stem_eq, ← mul_assoc, Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr h.exact.ne_zero), one_mul]
  rfl

theorem off (h : Deck q) (n : ¬ Focus q) : cross w.hard q = 0 := by
  have e : w.hard (polar q) = 0 := by
    by_contra f
    exact n (h.focus (w.support f))
  rw [cross, e, map_zero]

theorem price (h : Deck q) : Price tall (cross w.hard q) := by
  by_cases f : Focus q
  · rw [w.exact f]; exact pullP f.stemP (w.peak _ _)
  rw [w.off h f]; exact .zero

-- As in Page.joint (Patch.Lantern), combine the disc bounds.

theorem joint (Z ψ) :
    Hol (Function.uncurry w.page) (disc (cost - rVal) Z ×ˢ disc 0 ψ) :=
  fun a ha m => arc_diag (fun t u => w.page (a t).1 (a u).2)
    (fun _ _ => (w.quality.reg.trig trivial).hol ψ ha.snd (fun _ hu => (m hu).2))
    (fun _ _ => w.quality.width (Z := Z) trivial _ ha.fst (fun _ ht => (m ht).1))

theorem subTray : tray (-nVal) cost q ⊆ disc 0 q :=
  tray_disc (by zprice []) (by zprice [])

theorem hol (h : Deck q) : Hol (cross w.hard) (tray (-nVal) cost q) := by
  by_cases f : Focus q
  · have p : Hol w.play (tray (-nVal) cost q) := by
      unfold play
      simp only [div_eq_mul_inv]
      exact hol_pi_iff.mpr fun _ =>
        (((Hol.const _).mul (Hol.id.apply 0)).add ((Hol.const _).mul (Hol.id.apply 1))).mul
          (.const _)
    exact (pullH (f.stemHol.mono subTray)
      ((w.joint _ _).comp (((f.pinHol _).mono subTray).pair p)
        (fun _ d => ⟨f.pin_disc (by zprice []) d _, w.playTray d⟩))).congr
        (fun _ d => (w.exact (f.ball (subTray d))).symm)
  exact (Hol.const 0).congr (fun _ d => (w.off (h.ball (subTray d))
    (fun k => f (k.ball (by rw [disc_eq (subTray d)]; exact mem_disc_self)))).symm)

theorem naked (h : Deck q) :
    w.hard (polar q) = pull (polarJac q)⁻¹ (cross w.hard q) := by
  rw [cross, ← pull_mul, Matrix.mul_nonsing_inv _ h.unit, pull_one]

theorem cash (h : Deck q) : Price tall (w.hard (polar q)) :=
  w.naked h ▸ pullP h.priceInv (w.price h)

theorem derivative (h : Deck q) (g : HolAt w.hard (polar q)) {p : ℝ}
    (hv : ∀ i, Price (split (-nVal) cost i + p) (v i)) :
    Price (tall + p) (difZ w.hard (polar q) (polarJac q *ᵥ v)) := by
  have a : Hol (fun z => w.hard (polar z)) (tray (-nVal) cost q) :=
    (pullH (h.invHol.mono subTray) (w.hol h)).congr
      (fun _ d => (w.naked (h.ball (subTray d))).symm)
  have b := a.price_difZ_box (fun _ d => w.cash (h.ball (subTray d))) mem_box_self hv
  rwa [(((polAt q).hasDifZ v).comp g).difZ, difZ_polar] at b

theorem bill (h : Deck q) (g : HolAt w.hard (polar q)) (hv : Price 0 v) :
    Price quick (difZ w.hard (polar q) v) := by
  have d : Price 0 ((polarJac q)⁻¹ *ᵥ v) := by simpa using h.priceInv.mulVec hv
  have a := w.derivative h g (p := nVal)
    (fun i => (d i).mono (by unfold split; split <;> zprice []))
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h.unit, Matrix.one_mulVec] at a
  exact a.mono (by zprice [])

theorem rad_eq (q : KV 4) :
    radial (polar q) = polarJac q *ᵥ Pi.single 2 (q 2) := by
  ext i
  simp
  rw [mul_comm]
  fin_cases i
  · exact (mul_zero _).symm
  all_goals rfl

theorem cheap (h : Deck q) (g : HolAt w.hard (polar q)) :
    Price (tall - quiet) (difZ w.hard (polar q) (radial (polar q))) := by
  rw [rad_eq]
  refine (w.derivative h g (p := -cost) (fun i => ?_)).mono (by zprice [])
  rcases eq_or_ne i 2 with rfl | d
  · rw [Pi.single_eq_same]
    simpa [split] using h.r.price
  · simp [d]

def Blank (X) := w.hard =ᶠ[nhdsZ X] 0

open Atlas.Geometry

theorem find (nz : ¬ w.Blank X) : ∃ q, Focus q ∧ polar q = X ∧ Price 0 (pin j q) := by
  have a : 0 ≤ rVal := by zprice []
  have ex : ∃ Y ∈ disc rVal X, w.hard Y ≠ 0 := by
    by_contra! e
    exact nz ⟨_, e⟩
  obtain ⟨_, d, n⟩ := ex
  obtain ⟨p, hp, rfl⟩ := chart_surj (w.support n)
  obtain ⟨b, db, rfl⟩ := (chart_disc a hp).surjOn
    (show X ∈ _ by rw [disc_eq d]; exact mem_disc_self)
  have f : Focus (Atlas.polar p) := Atlas.polar_maps hp
  have fb : Focus (Atlas.polar b) := Atlas.polar_maps (domain_open hp (disc_anti a db))
  have tight : Luma.Ring (pin j (Atlas.polar p)) := by
    by_contra k
    apply n
    rw [Atlas.chart, w.naked f.deck, w.exact f, w.vanishes k, Pi.zero_apply, map_zero, map_zero]
  refine ⟨_, fb, rfl, ?_⟩
  have d : pin j (Atlas.polar b) ∈ disc (rVal - rVal) (pin j (Atlas.polar p)) := by
    rw [← fb.project, ← f.project]
    change pinpoint j (Mer.project (Atlas.chart b)) ∈ disc _ (pinpoint j (Mer.project (Atlas.chart p)))
    rw [project_chart hp, project_chart (domain_open hp (disc_anti a db))]
    exact pinpoint_disc _ _ _ (bot_tray (disc_tray le_rfl le_rfl db))
  zprice [d, tight.price]

theorem sample (g : HolAt w.hard X) : Sample X w.hard := by
  by_cases z : w.Blank X
  · have all (p n) : Paid p n w.hard X := Paid.zero.congr (EventuallyEq.symm z)
    refine ⟨g, ?_, fun _ v => (all _ _).one le_rfl v, ?_, fun _ _ _ => ⟨_, .zero, z⟩⟩
    · obtain ⟨_, a⟩ := z
      have e : w.hard X = 0 := a mem_disc_self
      rw [e]; exact .zero
    · rw [difZ_congr z, Pi.zero_def, difZ_const]
      exact .zero
  obtain ⟨q, f, rfl, hp⟩ := w.find z
  exact ⟨g, w.cash f.deck, fun _ => w.bill f.deck g, w.cheap f.deck g,
    fun _ lt r => (r j ⟨_, lt, f.tight hp⟩).elim⟩

end Stave

/-- The symbolic approximation used in the expansion. -/
structure Tin where
  n : Nectar
  stave (j : Center) : Stave j

def Tin.world (t : Tin) : Flask := base + (t.n.soft + ∑ j, (t.stave j).hard)

/-! ## Complex amplitudes -/

abbrev Blocks (A : Type) := Fin 4 → Fin 4 → A
abbrev Amp := Blocks KC
abbrev RAmp := Blocks ℂ

/-- Complex pullback (still by a real matrix). -/
def dye {R A : Type} [Field R] [AddCommMonoid A] [Module R A]
    (J : Sq R) (c : Blocks A) : Blocks A :=
  fun a b => ∑ i, J i b • (∑ k, J k a • c k i)

def pale : Amp →ₗ[K] KM where
  toFun c := Matrix.of fun a b => (c a b).re
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def bare (c : RAmp) : RM := Matrix.of fun a b => (c a b).re

theorem dye_zero {R A : Type} [Field R] [AddCommMonoid A] [Module R A]
    (J : Sq R) : dye J (0 : Blocks A) = 0 := by
  ext; simp [dye]

theorem pale_apply (c : Amp) (a b) : pale c a b = (c a b).re := rfl

theorem pale_dye (J : KM) (c : Amp) : pale (dye J c) = pull J (pale c) := by
  ext
  simp [pale_apply, dye, pull_eq, Matrix.mul_apply, mul_comm]

theorem shade_dye (z : KC) (J : KM) (c : Amp) : z • dye J c = dye J (z • c) := by
  funext a b
  simp only [Pi.smul_apply, dye, Finset.smul_sum, smul_comm z]

theorem dyeP {p} {J : KM} {c : Amp} (h : Price 0 J) (k : Price p c) :
    Price p (dye J c) := by
  intro a b
  simp only [dye, Finset.smul_sum]
  exact .sum (fun i _ => .sum (fun r _ => by simpa using (h i b).smul ((h r a).smul (k r i))))

section
variable {U : Set (KV 4)} {J : Flask} {j : Hy Wine}
variable {c : KV 4 → Amp} {a : Hy (V 4 → RAmp)} {q : KV 4}

theorem dyeL (h : LiftsOn J U) (k : LiftsOn c U) :
    LiftsOn (fun q => dye (J q) (c q)) U :=
  .pi fun a => .pi fun b =>
    .sum (fun i _ => (h.entry i b).smul
      (.sum fun r _ => (h.entry r a).smul ((k.apply r).apply i)))

theorem dyeD (h : DrawsAt J j q) (k : DrawsAt c a q) :
    DrawsAt (fun q => dye (J q) (c q)) (fun x => dye (j x) (a x)) q :=
  .pi fun s => .pi fun b =>
    .sum (fun i _ => (h.entry i b).smul
      (.sum fun r _ => (h.entry r s).smul ((k.apply r).apply i)))

theorem paleD (k : DrawsAt c a q) :
    DrawsAt (fun q => pale (c q)) (fun x => bare (a x)) q :=
  .matrix (fun r i => ((k.apply r).apply i).re)

theorem dyeH (h : Hol J U) (k : Hol c U) :
    Hol (fun q => dye (J q) (c q)) U :=
  hol_pi_iff.mpr fun a => hol_pi_iff.mpr fun b =>
    .sum (fun i _ => (h.entryZ i b).smul
      (.sum fun r _ => (h.entryZ r a).smul ((k.apply r).apply i)))

theorem shadeH {f : KV 4 → KC} (h : Hol f U) (k : Hol c U) :
    Hol (fun q => f q • c q) U :=
  hol_pi_iff.mpr fun a => hol_pi_iff.mpr fun b => h.mul ((k.apply a).apply b)

end

namespace Stave
variable {j : Center} (w : Stave j)
variable {q q' : KV 4}

def entry (a b : Fin 4) : KM →ₗ[K] KC where
  toFun M := KC.ofK (M a b)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp; exact (Algebra.smul_def ..).symm

def scalar (a b) (Z ψ) := entry a b (w.page Z ψ)

theorem reg (a b) : Luma.Reg Round.wind Set.univ (w.scalar a b) :=
  w.quality.reg.linear (entry a b)

theorem lifts (a b) : Lifts (Function.uncurry (w.scalar a b)) :=
  (w.quality.lifts.mono (fun _ _ => ⟨trivial, trivial⟩)).linear _

theorem liftsZ (a b Z) : Lifts (w.scalar a b Z) :=
  (w.lifts a b).comp ((LiftsOn.const Z).pair .id) (fun _ _ => trivial)

/-- Standard Fourier coefficient of page. -/
def coeff (k : Note) (Z : KV 2) : Amp :=
  fun a b => fourierCoeffZ (w.scalar a b Z) (castFreq k)

theorem zero (Z) : w.coeff 0 Z = 0 := by
  funext a b
  simp only [coeff, map_zero, Pi.zero_apply, fourierCoeffZ_zero_index]
  unfold scalar
  rw [← map_integralZ, w.mean, map_zero]

theorem coeffHol (k Z) : Hol (w.coeff k) (disc (cost - rVal) Z) :=
  hol_pi_iff.mpr fun a => hol_pi_iff.mpr fun b => fun _ hz m =>
    (arc_iff_fourierCoeffZ (fun _ _ => w.liftsZ a b _) (fun _ _ =>
      ((w.reg a b).trig trivial).periodic)).mp
      (fun ψ => ((w.quality.width trivial ψ).linear (entry a b)) hz m) _ (freq_int k)

theorem coeffLift (k) : Lifts (w.coeff k) :=
  .pi fun a => .pi fun b =>
    liftsOn_fourierCoeffZ ((w.lifts a b).mono (Set.subset_univ _)) (.const (castFreq k))

theorem coeffP (k Z) : Price tall (w.coeff k Z) :=
  fun a b => price_fourierCoeffZ ((w.liftsZ a b Z).mono (Set.subset_univ _))
    (fun _ _ => (w.peak _ _ a b).ofK) _

theorem coeffMix {k} (h : ∀ i, k i ≠ 0) (Z) : Price (3 * hVal) (w.coeff k Z) :=
  fun _ _ => w.mixed _ _ _ (freq_int k) (Int.cast_ne_zero.mpr (h _)) (Int.cast_ne_zero.mpr (h _))

theorem ring {k Z} (h : w.coeff k Z ≠ 0) : Luma.Ring Z := by
  by_contra n
  apply h
  funext a b
  have z : w.scalar a b Z = 0 := by funext ψ; simp [scalar, w.vanishes n]
  simp only [coeff, z]
  exact fourierCoeffZ_zero _

abbrev fog : ℝ := s 510

theorem truncates : ∃ s : Finset Note, ∀ Z ψ, Price fog (w.page Z ψ -
    ∑ k ∈ s, pale (waveZ (castFreq k) ψ • w.coeff k Z)) := by
  classical
  choose t h using fun a b => (w.reg a b).approx (fun _ _ => trivial)
    ((w.lifts a b).mono (Set.subset_univ _)) fog
  let s := Finset.univ.biUnion fun i => Finset.univ.biUnion (t i)
  refine ⟨s, fun Z ψ a b => ?_⟩
  have e := (h a b s (fun k m => Finset.mem_biUnion.mpr
    ⟨a, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, m⟩⟩)
    Z trivial ψ).re
  rw [KC.sub_re, KC.re_sum] at e
  rw [Matrix.sub_apply, Matrix.sum_apply]
  have r : (w.scalar a b Z ψ).re = w.page Z ψ a b := by simp [scalar, entry]
  rw [r] at e
  exact e

def keys : Finset Note := w.truncates.choose

open Classical in
/-- The polar amplitude *before* incorporating residual phases. -/
def mask (k : Note) (q : KV 4) : Amp :=
  if Focus q then dye (stem q) (w.coeff k (pin j q)) else 0

theorem maskSize {k} (h : w.mask k q ≠ 0) : Price sVal (gap q) := by
  unfold mask at h
  split at h
  · next f =>
      exact f.small (w.ring (fun e => h (by rw [e, dye_zero]))).price
  · contradiction

theorem maskZero (q) : w.mask 0 q = 0 := by simp [mask, w.zero, dye_zero]

theorem maskSame (e : bot2 q = bot2 q') (k) : w.mask k q = w.mask k q' := by
  unfold mask Focus pin
  rw [stem_same e, e]

theorem masked (h : Deck q) :
    Price fog (cross w.hard q -
      ∑ k ∈ w.keys, pale (waveZ (castFreq k) (w.play q) • w.mask k q)) := by
  by_cases f : Focus q
  · simp only [mask, ite_eq_left f, shade_dye, pale_dye, ← map_sum (pull _), w.exact f, ← map_sub]
    exact pullP f.stemP (w.truncates.choose_spec _ _)
  · simp [w.off h f, mask, f]

theorem maskP (q k) : Price tall (w.mask k q) := by
  unfold mask; split
  · next f => exact dyeP f.stemP (w.coeffP _ _)
  · exact .zero

theorem maskMix {k} (h : ∀ i, k i ≠ 0) (q) : Price (3 * hVal) (w.mask k q) := by
  unfold mask; split
  · next f => exact dyeP f.stemP (w.coeffMix h _)
  · exact .zero

theorem maskHol (q k) : Hol (w.mask k) (tray 0 cost q) := by
  have m : tray 0 cost q ⊆ disc 0 q := tray_disc le_rfl (by zprice [])
  by_cases f : Focus q
  · exact (dyeH (f.stemHol.mono m)
      ((w.coeffHol _ _).comp ((f.pinHol _).mono m)
        (fun _ d => f.pin_disc (by zprice []) d _))).congr
      (fun _ d => (ite_eq_left (f.ball (m d))).symm)
  exact (Hol.const 0).congr (fun _ d =>
    Eq.symm (ite_eq_right (fun g : Focus _ => f (g.ball (by rw [disc_eq (m d)]; exact mem_disc_self)))))

theorem maskLifts (k) : Lifts (w.mask k) := by
  have g : Lifts gap := ((LiftsOn.id.apply 2).sub (.const _)).abs.add (LiftsOn.id.apply 3).abs
  have m {x} (d : High 0 (gap x)) : Focus x := by
    unfold gap at d
    refine Shadows.pi ?_
    intro i
    fin_cases i
    · exact shift_sh (.ofNat 3) (show High 0 (x 2 - 3) by zprice +sign [d])
    · exact High.shadows (a := x 3) (by zprice +sign [d])
  refine .glue₂ (.high g 0) (.not_price g sVal) (fun _ _ => by zprice []) ?_ ?_
  · exact ((dyeL Focus.stemLift ((w.coeffLift k).comp (Focus.pinLift j) (fun _ _ => trivial))).mono
      (fun _ d => m d.2)).congr (fun _ d => (ite_eq_left (m d.2)).symm)
  · exact (LiftsOn.const 0).congr (fun _ d => Eq.symm (by_contra fun h => d.2 (w.maskSize h)))

end Stave

/-! ## The two seed phases

The compact chamber asks for an EF phase of a particularly simple
form. Its slope remains tied to Kerr transport at the ridge. -/

open Seed.Chamber (Axis Charge speed angle Winding Mixed)

def finger (b : Bool) : Hand := if b then 1 else 0
def pitch (b : Bool) : K := -Atlas.omega (finger b)
def realPitch [UIdx] (b : Bool) : ℝ := -Atlas.Raw.omega holeSpin ridgeRad (finger b)

theorem pitchReads (b) : Reads (pitch b) (realPitch b) := (Atlas.omega_reads _).neg

theorem pitchP (b) : Price 0 (pitch b) := (omegaP _).neg

/-- Numerator of equatorial angular squared length times radius;
slope argument is minus angular speed. -/
def poly {F : Type} [Field F] (r a v : F) :=
  -r + (r ^ 3 + r * a ^ 2) * v ^ 2 + 2 * (1 + a * v) ^ 2

open Atlas in
theorem ridge (b) : poly Atlas.rad spin (pitch b) = 0 := by
  have e := fiber_zero (finger b) (finger b)
  rw [fiber, mer_zero, vec2_zero, vec2_one, frame_mul, ite_eq_left rfl, ite_eq_left rfl] at e
  have h := (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ tick_pos.ne')
  rw [normPair, fiberPolar_equator] at h
  simp only [Matrix.of_apply, vec2_zero, vec2_one] at h
  field_simp [Atlas.rad_pos.ne'] at h
  unfold poly pitch
  linear_combination h

/-- Quadratic accuracy at radius three from exact nullity at the ridge. -/
private theorem doubleRoot {r a v : K} (h : poly r a v = 0)
    (d : Price sVal (r - 3)) (ha : Price sVal a) (hv : Price 0 v) :
    Price sVal (27 * v ^ 2 - 1) ∧ Price (2 * sVal) (poly 3 a v) := by
  have hr : Price 0 r := by rw [← sub_add_cancel r 3]; zprice [d]
  let D := (27 * v ^ 2 - 1) + ((r - 3) * (r + 6) + a ^ 2) * v ^ 2
  have e : poly 3 a v = -(r - 3) * D := by
    unfold poly at *
    unfold D
    linear_combination h
  have p : Price sVal (poly 3 a v) := by
    rw [e]; unfold D; zprice [d, hr, ha, hv]
  have u : Price sVal (27 * v ^ 2 - 1) := by
    rw [show 27 * v ^ 2 - 1 = poly 3 a v - a * v * (4 + 5 * a * v) by unfold poly; ring]
    zprice [p, hv, ha]
  refine ⟨u, ?_⟩
  rw [e]; unfold D; zprice [d, hr, ha, hv, u]

theorem pitch_sq (b) : Price sVal (27 * (pitch b) ^ 2 - 1) ∧
    Price (2 * sVal) (poly 3 Atlas.spin (pitch b)) :=
  doubleRoot (ridge b)
    (by rw [Atlas.rad, add_sub_cancel_left]; zprice [Price.real ridgeR])
    spinP (pitchP b)

theorem speed_sq (b) : 27 * (speed b) ^ 2 = 1 := by
  unfold speed
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  split <;> norm_num

theorem pitch_sh (b) : Shadows (pitch b) (speed b) := by
  have e : 1 / (3*√3) = √3 / 9 := by
    field_simp
    norm_num
  cases b
  · rw [show speed false = -(√3 / 9) by rw [← e, ← neg_div]; rfl]
    exact Atlas.omega_zero_sh.neg
  · rw [show speed true = -(-√3 / 9) by rw [neg_div, neg_neg, ← e]; rfl]
    exact Atlas.omega_one_sh.neg

theorem speed_error (b) : Price sVal (pitch b - K.real (speed b)) := by
  have l := ((pitch_sh b).add (.real (speed b))).exactPrice (by
    rw [← two_mul]
    exact mul_ne_zero (by norm_num) (fun e => by simpa [e] using speed_sq b))
  have p : Price sVal (27 * ((pitch b + K.real (speed b)) * (pitch b - K.real (speed b)))) := by
    have e := congrArg K.real (speed_sq b)
    simp only [map_mul, map_pow, map_ofNat, map_one] at e
    rw [← sq_sub_sq, mul_sub, e]
    exact (pitch_sq b).1
  zprice [p, l]

/-- Value of Seed's quadratic at the ring test. Real-coordinate
identity later. -/
def residual [UIdx] (b : Bool) : ℝ :=
  -poly 3 holeSpin (realPitch b) / (3 * Kerr.delta holeSpin 3)

abbrev border : ℝ := s 345

theorem fee [UIdx] : loss = d ^ (-border) := rfl

theorem money [UIdx] : h ^ 2 = d ^ tall := by
  rw [tall, two_mul, Real.rpow_add d_pos, sq]; rfl

variable [Kerr.BLTheory]

theorem speed_ok : Ev (∀ b, |realPitch b - speed b| ≤ loss * h) := by
  have e [UIdx] : loss * h = d ^ (-border + hVal) := (Real.rpow_add d_pos _ _).symm
  simp only [e]
  exact eventually_all.mpr (fun b => Test.size ((pitchReads b).sub (.real _)).abs
    (by zprice [speed_error b]))

theorem residual_ok : Ev (∀ b, |residual b| ≤ loss * h ^ 2) := by
  have e [UIdx] : loss * h ^ 2 = d ^ (-border + tall) := by rw [fee, money, Real.rpow_add d_pos]
  simp only [e]
  refine eventually_all.mpr (fun b => ?_)
  have de : ExactPrice 0 (Atlas.delta 3) := (Atlas.delta_sh (.ofNat 3)).exactPrice (by norm_num)
  have m := pitchReads b
  have t := Atlas.spin_reads
  have r : Reads (-poly 3 Atlas.spin (pitch b) / (3 * Atlas.delta 3)) (residual b) :=
    .div (.neg (.add (.add (.neg (.ofNat _))
      (.mul (.add (.pow (.ofNat _) _) (.mul (.ofNat _) (t.pow _))) (m.pow _)))
      (.mul (.ofNat _) (.pow (.add .one (t.mul m)) _))))
      (.mul (.ofNat _) (Atlas.delta_reads (.ofNat _))) (mul_ne_zero (by norm_num) de.ne_zero)
  exact Test.size r.abs (by zprice [de, (pitch_sq b).2])

def count [UIdx] (j : Center) (b : Bool) : ℤ := (Round.axial_int j (finger b)).choose

def turns (b : Bool) (n : Axis) : K := ∑ j, n j * axial j (finger b)

def turnsR [UIdx] (b : Bool) : Axis →+ ℤ where
  toFun n := ∑ j, n j * count j b
  map_zero' := by simp
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]

theorem turnsRead (b n) : Reads (turns b n) (fun [UIdx] => (turnsR b n : ℝ)) :=
  (Reads.sum (fun j _ => (Reads.intCast _).mul
    (show Reads (axial j (finger b)) (fun [UIdx] => (count j b : ℝ)) from
      (Round.axial_int j (finger b)).choose_spec))).congr
    (.of_forall (by intro; simp [turnsR]))

theorem turnsP (b n) : Price nVal (turns b n) :=
  .sum fun j _ => by simpa using (Price.intCast (n j)).mul (Round.axial_exact j (finger b)).price

theorem turnsLow (b) {n} (nz : n ≠ 0) : Low (nVal + s 320) (turns b n) := by
  simpa only [map_intCast, turns] using
    Round.axial_low (finger b) (fun j => n j) (by
      obtain ⟨j, h⟩ := Function.ne_iff.mp nz
      exact Function.ne_iff.mpr ⟨j, Int.cast_ne_zero.mpr h⟩)

def wind [UIdx] (n : ℕ) : Winding := ⟨n, turnsR⟩

theorem depth_ok (n : ℕ) : Ev ((wind n).depth ≤ loss) :=
  Test.size (p := -border) (Reads.real (n : ℝ)) (by zprice [Price.real (n : ℝ)])

theorem gap_one (b) {k} (nz : k ≠ 0) :
    Ev (|(turnsR b k : ℝ)| ∈ Set.Icc (loss⁻¹ * (h ^ 2)⁻¹) (loss * (h ^ 2)⁻¹)) := by
  have l [UIdx] : loss⁻¹ * (h ^ 2)⁻¹ = d ^ (border - tall) := by
    rw [fee, money, Real.rpow_neg d_pos.le, inv_inv, ← div_eq_mul_inv, Real.rpow_sub d_pos border]
  have u [UIdx] : loss * (h ^ 2)⁻¹ = d ^ (-border - tall) := by
    rw [fee, money, ← div_eq_mul_inv, ← Real.rpow_sub d_pos]
  simp only [l, u]
  exact (((mon_reads _).ev_lt (turnsRead b k).abs
    (by zprice +sign [turnsLow b nz])).mono (fun h => h.le)).and
    (Test.size (turnsRead b k).abs (by zprice [turnsP b k]))

theorem gap_ok (n) : Ev (∀ b k, ‖k‖ ≤ (wind n).depth → k ≠ 0 →
    |((wind n).turns b k : ℝ)| ∈ Set.Icc (loss⁻¹ * (h ^ 2)⁻¹) (loss * (h ^ 2)⁻¹)) := by
  have fin : {k : Axis | ‖k‖ ≤ n}.Finite := by
    exact (isCompact_closedBall (0 : Axis) n).finite_of_discrete.subset (fun _ h => by simpa using h)
  refine eventually_all.mpr (fun b => ?_)
  exact (eventually_all_finite fin).mpr (fun _ _ =>
    ev_imp.mpr (fun nz => gap_one b (ev_const.mp nz)))

theorem depth_for (s : Finset Charge) :
    ∃ n : ℕ, depth ≤ n ∧ ∀ k ∈ s, ‖k‖ * (depth : ℝ) ≤ n := by
  obtain ⟨r, h⟩ := (s.finite_toSet.image (fun k => ‖k‖ * (depth : ℝ))).bddAbove
  obtain ⟨n, a, b⟩ : ∃ n : ℕ, (depth : ℝ) ≤ n ∧ r ≤ n := by
    obtain ⟨n, h⟩ := exists_nat_ge (max (depth : ℝ) r)
    exact ⟨_, max_le_iff.mp h⟩
  exact ⟨_, Nat.cast_le.mp a, fun _ m => (h ⟨_, m, rfl⟩).trans b⟩

def signal (b : Bool) (q : KV 4) :=
  q 1 - pitch b * (q 0 + 2 * q 2 - 9)

def carrier (l : Charge) (q : KV 4) : KC :=
  KC.phase (∑ b, turns b (l b) * signal b q)

def realCarrier [UIdx] (l : Charge) (x : V 4) :=
  Complex.exp (Complex.I * angle realPitch (wind 0) l x)

theorem carrierD (l q) : DrawsAt (carrier l) (realCarrier l) q := by
  unfold carrier realCarrier angle
  simp only [mul_comm Complex.I]
  exact .phase (.sum (fun b _ => (DrawsAt.const (turnsRead b (l b))).mul ((proj q 1).sub
    ((DrawsAt.const (pitchReads b)).mul (((proj q 0).add
      ((DrawsAt.const (.ofNat 2)).mul (proj q 2))).sub (.const (.ofNat 9)))))))

theorem carrierSmooth [UIdx] (l) : ContDiff ℝ ∞ (realCarrier l) := by
  have h : ContDiff ℝ ∞ (angle realPitch (wind 0) l) := by
    unfold angle Seed.Chamber.psi
    fun_prop
  unfold realCarrier
  apply ContDiff.cexp
  apply ContDiff.mul contDiff_const
  exact Complex.ofRealCLM.contDiff.comp h

theorem carrierPeriod [UIdx] (l) (n : ℤ) (x) :
    realCarrier l (Ax.shiftZ (n * (2 * Real.pi)) x) = realCarrier l x := by
  unfold realCarrier angle
  simp only [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl (fun b _ => ?_)
  have e : Seed.Chamber.psi (realPitch b) (Ax.shiftZ (n * (2 * Real.pi)) x) =
      Seed.Chamber.psi (realPitch b) x + n * (2 * Real.pi) := add_sub_right_comm ..
  rw [e, mul_add, Complex.ofReal_add, mul_add, Complex.exp_add]
  refine (congrArg (HMul.hMul (_ : ℂ)) ?_).trans (mul_one _)
  convert Complex.exp_int_mul_two_pi_mul_I ((wind 0).turns b (l b) * n) using 2
  push_cast
  ring

theorem carrierHol (l q) : Hol (carrier l) (disc (s 480) q) := by
  have h (b) : Hol (signal b) (disc (s 480) q) :=
    (Hol.id.apply 1).sub ((Hol.const _).mul
      (((Hol.id.apply 0).add ((Hol.const _).mul (Hol.id.apply 2))).sub (.const _)))
  refine (hol_phase (∑ b, turns b (l b) * signal b q)).comp
    (.sum (fun b _ => (Hol.const _).mul (h b))) (fun y d => ?_)
  rw [mem_disc, ← Finset.sum_sub_distrib]
  refine .sum (fun b _ => ?_)
  have a := mem_disc.mp d
  rw [← mul_sub, signal, signal, sub_sub_sub_comm, ← mul_sub, sub_sub_sub_cancel_right,
    add_sub_add_comm, ← mul_sub]
  have d (i) : High (s 480) (y i - q i) := a.apply i
  zprice [d 0, d 1, d 2, pitchP b, turnsP b (l b)]

def code (j : Center) (k : Note) : Charge := fun b => Pi.single j (k (finger b))

theorem codeZero {j k} (e : code j k = 0) : k = 0 := by
  have h (b) : k (finger b) = 0 := by simpa [code] using congrFun (congrFun e b) j
  funext i
  fin_cases i
  · exact h false
  · exact h true

theorem codeMixed {j k} (e : Mixed (code j k)) : ∀ i, k i ≠ 0 := by
  have h (b) : k (finger b) ≠ 0 := fun z => e b (by simp [code, z])
  intro i; fin_cases i
  · exact h false
  · exact h true

theorem codeTurns (j k b) :
    turns b (code j k b) = k (finger b) * axial j (finger b) := by
  unfold turns code
  rw [Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro i _ n
    simp [n]
  · simp

theorem compatible {j} (w : Stave j) (q q' : KV 4) (k : Note)
    (δ : Bool → K) (law : ∀ b,
      axial j (finger b) * signal b q + δ b = (2 * K.pi) * w.play q' (finger b)) :
    carrier (code j k) q * KC.phase (∑ b, k (finger b) * δ b) =
      waveZ (castFreq k) (w.play q') := by
  have e : ∀ f : Hand → K, ∑ i, f i = ∑ b, f (finger b) := by
    simp [Fin.sum_univ_two, finger, add_comm]
  rw [waveZ, KC.wave, pairZ_pi, e, Finset.mul_sum,
    carrier, ← KC.phase_add, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
  rw [pairZ_k, codeTurns, mul_assoc, ← mul_add, law, mul_left_comm]
  rfl

end

/-!
# The warping to EF in the ring certificate

The EF radius here stays fixed and safely exterior. In polar coordinates we
can treat the warp explicitly as the elementary transformation
`t' = a * (-t - o - logterm μ r)`, `z' = z + b * t'`.

In K we reorder the (finite) oscillatory expansion after warp. The
`t` and `r` slopes of the new phase near the waves make it possible
to replace it by the specified linear phase. We just absorb the
residual in the amplitude; its variability on the thin transverse
width is controlled. Importantly, the possibly very long **offset**
enters this estimate only in a constant.
-/

open Ultra ZoomCalc Filter Topology
open scoped Matrix ContDiff FastInstances FastInstances.Normed Matrix.Norms.Elementwise

variable [Request] [Design] [Block]
variable [TransferTheory] [ArcTheory]
variable [AxK.Theory] [KerrK.Theory] [Atlas.Geometry] [ElemTheory]
variable [Ridge]
open AxK

variable [Ridge.Valid] [Radii.Spec]
variable [FourierTheory] [IntegrationTheory]
open T.Round (axial nVal)
open RawVac

variable [Kerr.BLTheory]
open Seed.Chamber (Charge Belt quadratic KCore Mixed)

section
variable {F : Type} [Field F]

def slope (m r : F) := 2 * m / (r - 2 * m)

def flap (a b g : F) : Sq F :=
  rows4
    (vec4 (-a) 0 (-a * g) 0)
    (vec4 (b * -a) 1 (b * (-a * g)) 0)
    (vec4 0 0 1 0)
    (vec4 0 0 0 1)

end

/-! ## Overlap in real coordinates -/

namespace Raw
open SmoothBranching.Extensions

variable (f : HarborClock) (o : ℝ) {x : V 4}

def t (x : V 4) := f.a * (-(x 0 + o) - Ax.efLog f.mass (x 2))

def warp (x : V 4) : V 4 := vec4 (t f o x) (x 1 + f.b * t f o x) (x 2) (x 3)

def jac (x : V 4) := flap f.a f.b (slope f.mass (x 2))

def road := f.cap ∘ Ax.shiftT o

theorem road_polar (h : x ∈ Ax.polarDom) :
    road f o (Ax.polar x) = Ax.polar (warp f o x) := by
  rw [road, Function.comp_apply, ← Ax.polar_shiftT, f.cap_polar (show Ax.shiftT o x ∈ _ from h)]
  rfl

theorem warp_cd (h : 2 * f.mass < x 2) : ContDiffAt ℝ ∞ (warp f o) x := by
  have p (i) : ContDiffAt ℝ ∞ (fun y => y i) x := (contDiff_apply ..).contDiffAt
  have b := (Ax.efLog_cd h).comp x (contDiffAt_const.prodMk (p 2))
  have a : ContDiffAt ℝ ∞ (t f o) x :=
    contDiffAt_const.mul (((p 0).add contDiffAt_const).neg.sub b)
  exact contDiffAt_pi.mpr (four a ((p 1).add (contDiffAt_const.mul a)) (p 2) (p 3))

theorem warp_jac (h : 2 * f.mass < x 2) : jacmat (warp f o) x = jac f x := by
  apply Matrix.mulVec_injective
  funext v
  rw [jacmat_mulVec]
  have g := (warp_cd f o h).differentiableAt (by simp)
  have p (i) := hasFDerivAt_apply (𝕜 := ℝ) i x
  have t' := (((p 0).add_const o).neg.sub
    ((Ax.efLog_deriv h).comp_hasFDerivAt x (p 2))).const_mul f.a
  have e (i d) (h : HasFDerivAt (fun y => warp f o y i) d x) :
      fderiv ℝ (warp f o) x v i = d v :=
    DFunLike.congr_fun ((fderiv_apply g i).symm.trans h.fderiv) v
  apply ext4
  case' h0 => rw [e 0 _ t']
  case' h1 => rw [e 1 _ ((p 1).add (t'.const_mul f.b))]
  case' h2 => rw [e 2 _ (p 2)]
  case' h3 => rw [e 3 _ (p 3)]
  all_goals simp [jac, flap, slope, Matrix.mulVec, rows4_apply, dotProduct, Fin.sum_univ_four]
  all_goals ring

def pol (g : Wine) (x) := pull (Ax.polarJac x) (g (Ax.polar x))

def act (g : Wine) (x) := pull (jac f x) (pol g (warp f o x))

theorem pol_eq (g x) : Coord.pullback Ax.polar g x = pol g x := by
  rw [Coord.pullback, Ax.jacmat_polar]; rfl

theorem road_pull (d : x ∈ Ax.polarDom) (h : 2 * f.mass < x 2) (g) :
    pol (Coord.pullback (road f o) g) x = act f o g x := by
  have e : road f o ∘ Ax.polar =ᶠ[𝓝 x] Ax.polar ∘ warp f o :=
    Eventually.mono (Ax.isOpen_polarDom.mem_nhds d) fun _ => road_polar f o
  have u : jacmat (road f o ∘ Ax.polar) x = jacmat (Ax.polar ∘ warp f o) x := by
    ext; simp only [jacmat_apply, pd, e.fderiv_eq]
  have p := Ax.contDiff_polar.differentiable (n := 1) (by simp)
  have r : ContDiffAt ℝ ∞ (road f o) (Ax.polar x) :=
    (f.cap_cd (by rwa [Ax.srad_shiftT, Ax.srad_polar d])
      (by rw [Ax.srad_shiftT, Ax.srad_polar d]; exact d.1)).comp _ (Ax.contDiff_shiftT o).contDiffAt
  rw [jacmat_comp (r.differentiableAt (by simp)) (p x),
    jacmat_comp (p _) ((warp_cd f o h).differentiableAt (by simp)),
    warp_jac f o h, Ax.jacmat_polar, Ax.jacmat_polar] at u
  change pull _ (pull (jacmat (road f o) _) (g _)) = _
  rw [← pull_mul, u, pull_mul, road_polar f o d]
  rfl

variable {f o}

theorem polJ_cd (x) : ContDiffAt ℝ ∞ Ax.polarJac x := by
  rw [← funext Ax.jacmat_polar]
  exact (Ax.contDiff_polar (k:=∞)).contDiffAt.jacmat (by simp)

theorem pull_cd {j g : Wine} (a : ContDiffAt ℝ ∞ j x) (b : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun y => pull (j y) (g y)) x :=
  (a.matrix_transpose.matrix_mul b).matrix_mul a

theorem act_cd (h : 2 * f.mass < x 2) {g : Wine}
    (a : ContDiffAt ℝ ∞ g (Ax.polar (warp f o x))) : ContDiffAt ℝ ∞ (act f o g) x := by
  have w := warp_cd f o h
  refine pull_cd ((w.jacmat (by simp)).congr_of_eventuallyEq ?_)
    ((pull_cd (polJ_cd _) (a.comp _ Ax.contDiff_polar.contDiffAt)).comp x w)
  exact ((continuous_apply _).continuousAt.eventually (lt_mem_nhds h)).mono
    fun _ h => (warp_jac f o h).symm

structure Edge (x : V 4) : Prop where
  dom : x ∈ Ax.polarDom
  r : x 2 ∈ Set.Ioo 2.98 3.02

theorem Edge.near (e : Edge x) : ∀ᶠ y in 𝓝 x, Edge y := by
  filter_upwards [Ax.isOpen_polarDom.mem_nhds e.dom,
    (continuous_apply _).continuousAt (isOpen_Ioo.mem_nhds e.r)] using fun _ d r => ⟨d, r⟩

theorem Edge.unit (e : Edge x) : IsUnit (Ax.polarJac x).det := by
  rw [← Ax.jacmat_polar]; exact isUnit_iff_ne_zero.mpr (Ax.det_polar_ne e.dom)

abbrev neutral : HarborClock := ⟨1, 0, 1⟩

theorem Edge.big (e : Edge x) : 2 * neutral.mass < x 2 :=
  lt_trans (show 2 * (1 : ℝ) < 2.98 by norm_num) e.r.1

theorem Edge.outer (e : Edge x) (a) : Kerr.rplus a < x 2 :=
  (Kerr.rplus_le a).trans_lt ((by norm_num : (2 : ℝ) < 2.98).trans e.r.1)

variable [UIdx]

/-- Normalized witnesses for Matches. -/
structure Enter (f : HarborClock) (o : ℝ) (g : Wine) (k : KCore) (a : Wine) : Prop where
  good : f.Good
  offset : |o| ≤ (m ^ 2)⁻¹
  actual (x : V 4) : Edge x → 2 * f.mass < x 2 → pol a x = act f o g x
  ref (x : V 4) : Edge x → pol k.g x = act neutral 0 (Kerr.bl holeSpin) x

variable {g a : Wine} {k : KCore}

private theorem pol_map {f : HarborClock} {o} (e : Edge x) (h : 2 * f.mass < x 2)
    (p : a (Ax.polar x) = Coord.pullback (road f o) g (Ax.polar x)) :
    pol a x = act f o g x :=
  Eq.trans (congrArg (pull (Ax.polarJac x)) p) (road_pull f o e.dom h g)

theorem enter (h : Matches g k a) : ∃ f o, Enter f o g k a := by
  obtain ⟨f, o, good, offset, law⟩ := h
  have cut {x} (e : Edge x) := law (Ax.polar x)
    (by rw [Ax.srad_polar e.dom]; exact e.r.1.le)
    (by rw [Ax.srad_polar e.dom]; exact e.r.2.le)
  refine ⟨f, o, good, offset, fun _ e b => ?_, fun _ e => ?_⟩
  · exact pol_map e b (cut e).1
  · refine pol_map e e.big ?_
    have r : road neutral 0 = neutral.cap := by rw [road, funext Ax.shiftT_zero]; rfl
    rewrite [r]
    exact (cut e).2

theorem co (J A : RM) (u : IsUnit J.det) (v) :
    bil (pull J A)⁻¹ (Jᵀ *ᵥ v) (Jᵀ *ᵥ v) = bil A⁻¹ v v := by
  rw [pull_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev, bil,
    Matrix.mulVec_mulVec, mul_assoc, mul_assoc,
    Matrix.nonsing_inv_mul _ (by simpa using u), mul_one,
    Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, ← mul_assoc, Matrix.mul_nonsing_inv _ u, one_mul, bil]

def flip : RM := flap 1 0 2

theorem flip_unit : IsUnit flip.det := by
  have e (v) : flip *ᵥ v = vec4 (-v 0 + -(2 * v 2)) (v 1) (v 2) (v 3) := by
    apply ext4 <;> simp [flip, flap, Matrix.mulVec, dotProduct, rows4_apply, Fin.sum_univ_four]
  have p : flip * flip = 1 := by
    apply Matrix.mulVec_injective
    funext v
    rw [← Matrix.mulVec_mulVec, e, e, Matrix.one_mulVec]
    exact ext4 (by simp) rfl rfl rfl
  exact .of_mul_eq_one _ (by rw [← Matrix.det_mul, p, Matrix.det_one])

def ray (v : ℝ) := vec4 v 1 0 0

theorem psi_pull (v) : ![-v, 1, -2 * v, 0] = flipᵀ *ᵥ ray v := by
  apply ext4 <;> simp [flip, flap, ray, Matrix.mulVec, dotProduct, rows4_apply, Fin.sum_univ_four]

theorem ray_length (a v) (r : x 2 = 3) (y : x 3 = 0) :
    bil (Kerr.polarInvBL a x) (ray v) (ray v) = -poly 3 a v / (3 * Kerr.delta a 3) := by
  simp [Kerr.polarInvBL, Kerr.sigmaPolar, r, y, bil, Kerr.polarMatrix, ray,
    Matrix.mulVec, dotProduct, rows4_apply, Fin.sum_univ_four]
  unfold poly
  ring

theorem Enter.quad (h : Enter f o g k a) (ha : |holeSpin| < 1) (b)
    (r : x 2 = 3) (y : x 3 = 0) :
    quadratic (realPitch b) k.g x = residual b := by
  have d : Edge x :=
    ⟨⟨by rw [r]; norm_num, by rw [y, abs_zero]; positivity⟩, by rw [r]; constructor <;> norm_num⟩
  have u : jac neutral x = flip := by norm_num [jac, slope, neutral, r, flip]
  have p : warp neutral 0 x ∈ Ax.polarDom := d.dom
  simp only [quadratic]
  rw [psi_pull, pol_eq, h.ref x d, act, u, co _ _ flip_unit, ← pol_eq,
    Kerr.pullback_bl ha p (d.outer _), Kerr.inv_polarBL ha p (d.outer _)]
  exact ray_length _ _ r y

def target (f : HarborClock) (o : ℝ) (g : Wine) :=
  act f o g - act neutral 0 (Kerr.bl holeSpin)

theorem Enter.pol (h : Enter f o g k a) (e : Edge x) (m : 2 * f.mass < x 2) :
    (a - k.g) ∘ Ax.polar =ᶠ[𝓝 x]
      fun y => pull (Ax.polarJac y)⁻¹ (target f o g y) := by
  filter_upwards [e.near, (continuous_apply _).continuousAt (lt_mem_nhds m)] with y d r
  rw [target, Pi.sub_apply, ← h.actual y d r, ← h.ref y d,
    Raw.pol, Raw.pol, ← map_sub, ← pull_mul, Matrix.mul_nonsing_inv _ d.unit, pull_one]; rfl

theorem target_cd (e : Edge x) (m : 2 * f.mass < x 2) (ha : |holeSpin| < 1)
    (b : ContDiffAt ℝ ∞ g (Ax.polar (warp f o x))) :
    ContDiffAt ℝ ∞ (target f o g) x := by
  have d : warp neutral 0 x ∈ Ax.polarDom := e.dom
  refine (act_cd m b).sub (act_cd e.big ?_)
  have r := Kerr.contDiffAt_bl (p := Ax.polar (warp neutral 0 x)) ha (by
    rw [Ax.srad_polar d]; exact e.outer _)
  exact (r.comp _ (contDiffAt_const.prodMk contDiffAt_id)).of_le le_top

end Raw

/-! ## K geometry -/

abbrev wiggle : ℝ := tall - s 330

structure Gear where
  a : K
  b : K
  μ : K
  offset : K
  ratio : Price (s 510) (a - 1)
  speed : Price (s 510) b
  mass : Price wiggle (μ - 1)

namespace Gear

variable (c : Gear) {f : Hy HarborClock} {o : Hy ℝ}

def plain : Gear := ⟨1, 0, 1, 0, by simp, .zero, by simp⟩

structure ReadsGear (f : Hy HarborClock) (o : Hy ℝ) : Prop where
  a : Reads c.a f.a
  b : Reads c.b f.b
  μ : Reads c.μ f.mass
  offset : Reads c.offset o

theorem standard : plain.ReadsGear Raw.neutral 0 :=
  ⟨.one, .zero, .one, .zero⟩

theorem pocket {x : Hy ℝ} {p : ℝ} (h : Ev (|x| ≤ d ^ p)) :
    ∃ z : K, Price p z ∧ Reads z x := by
  have m : Moderate x :=
    .trans (.of_abs_le (h.mono fun h => h.trans (le_abs_self _))) (mon_reads p).moderate
  exact ⟨_, (Price.mon p).of_abs_le ((m.reads.abs.le (mon_reads p) h).trans
    (le_abs_self _)), m.reads⟩

theorem exists_gear (h : Ev f.Good) (ho : Ev (|o| ≤ (m ^ 2)⁻¹)) :
    ∃ c : Gear, c.ReadsGear f o := by
  obtain ⟨a, ha, ra⟩ := pocket (p := s 510) (x := f.a - 1) (h.mono fun h => h.ratio)
  obtain ⟨b, hb, rb⟩ := pocket (p := s 510) (x := f.b) (h.mono fun h => h.speed)
  obtain ⟨μ, hμ, rμ⟩ := pocket (p := wiggle) (x := f.mass - 1) (h.mono fun h => h.mass.trans_eq (by
    rw [money, wiggle, sub_eq_add_neg, Real.rpow_add d_pos]; rfl))
  let v : ℝ := s 800
  obtain ⟨u, _, ru⟩ := pocket (p:=-(v + v)) (x := o) (ho.mono fun h => h.trans_eq (by
    rw [Real.rpow_neg d_pos.le, Real.rpow_add d_pos, sq]; rfl))
  refine ⟨⟨a + 1, b, μ + 1, u, by simpa, hb, by simpa⟩, ?_, rb, ?_, ru⟩
  · simpa using ra.add .one
  · simpa using rμ.add .one

theorem aP : Price 0 c.a := by zprice [c.ratio]
theorem bP : Price 0 c.b := by zprice [c.speed]
theorem mSh : Shadows c.μ 1 := shift_sh .one (by zprice [c.mass])

abbrev BandR := Span 2.98 3.02

variable {r : K} {q q' : KV 4}

theorem big (h : BandR r) : 2 * c.μ < r :=
  let ⟨_, a, b⟩ := h
  ((Shadows.ofNat 2).mul c.mSh).lt b ((by norm_num : (2 : ℝ) * 1 < 2.98).trans_le a.1)

theorem den (h : BandR r) : ExactPrice 0 (r - 2 * c.μ) :=
  let ⟨_, a, b⟩ := h
  (b.sub ((Shadows.ofNat 2).mul c.mSh)).exactPrice (by linarith only [a.1])

def arg (r : K) := r / 2 - c.μ

theorem ash (h : BandR r) : ∃ x : ℝ, Shadows (c.arg r) x ∧ x ≠ 0 :=
  let ⟨_, a, b⟩ := h
  ⟨_, (b.div (.ofNat 2) (by norm_num)).sub c.mSh, by linarith only [a.1]⟩

theorem argP (h : BandR r) : ExactPrice 0 (c.arg r) :=
  let ⟨_, k, n⟩ := c.ash h; k.exactPrice n

def log (r : K) := 2 * c.μ * K.log (c.arg r)

def t (q : KV 4) := c.a * (-(q 0 + c.offset) - c.log (q 2))

def warp (q : KV 4) : KV 4 := vec4 (c.t q) (q 1 + c.b * c.t q) (q 2) (q 3)

def jac (q : KV 4) := flap c.a c.b (slope c.μ (q 2))

theorem deck (h : Deck q) : Deck (c.warp q) := ⟨h.r, h.y⟩

theorem draw_log {x} (h : Shadows r x) (n : x ≠ 0) :
    DrawsAt K.log Real.log r := by
  refine drawsAt_iff.mpr ⟨0, fun _ d _ k => ?_⟩
  have b := shift_sh h d
  exact ⟨k.log (b.exactPrice n).ne_zero, .of_near (contDiffAt_id.log n) (b.tendsto k)⟩

namespace ReadsGear
variable {c}

theorem tD (g : c.ReadsGear f o) (h : Deck q) :
    DrawsAt c.t (Raw.t f o) q :=
  let ⟨_, b, n⟩ := c.ash h.r
  (DrawsAt.const g.a).mul (((proj q 0).add (.const g.offset)).neg.sub
    ((DrawsAt.const ((Reads.ofNat 2).mul g.μ)).mul
      ((draw_log b n).comp (f := fun q : KV 4 => c.arg (q 2)) (a := q)
        (((proj q 2).div (.const (.ofNat 2)) (by norm_num)).sub
        (.const g.μ)))))

theorem draw (g : c.ReadsGear f o) (h : Deck q) :
    DrawsAt c.warp (Raw.warp f o) q :=
  .pi (four (g.tD h) ((proj q 1).add ((DrawsAt.const g.b).mul (g.tD h))) (proj q 2) (proj q 3))

theorem jacD (g : c.ReadsGear f o) (h : Deck q) :
    DrawsAt c.jac (Raw.jac f) q :=
  let m := DrawsAt.const (a := q) ((Reads.ofNat 2).mul g.μ)
  let r := m.div ((proj q 2).sub m) (c.den h.r).ne_zero
  let d := DrawsAt.const (a := q) g.a.neg
  let b := DrawsAt.const (a := q) g.b
  .matrix (four (four d .zero (d.mul r) .zero)
    (four (b.mul d) .one (b.mul (d.mul r)) .zero)
    (four .zero .zero .one .zero)
    (four .zero .zero .zero .one))

end ReadsGear

theorem reads : ∃ f o, c.ReadsGear f o :=
  ⟨⟨rep c.a, rep c.b, rep c.μ⟩, rep c.offset, .rep _, .rep _, .rep _, .rep _⟩

def region : Set (KV 4) := {q | Deck q}

theorem jacL : LiftsOn c.jac region :=
  let ⟨_, _, g⟩ := c.reads
  ⟨_, modelsOn_of_drawsAt (fun _ h => g.jacD h)⟩

theorem tL : LiftsOn c.t region :=
  let ⟨_, _, g⟩ := c.reads
  ⟨_, modelsOn_of_drawsAt (fun _ h => g.tD h)⟩

theorem logH (h : BandR r) : Hol c.log (disc 0 r) := by
  have a : Hol c.arg (disc 0 r) := by
    unfold arg
    simp only [div_eq_mul_inv]
    exact (Hol.id.mul (.const _)).sub (.const _)
  refine (Hol.const _).mul ((hol_log (c.argP h).low).comp a (fun x d => ?_))
  rw [mem_disc, arg, arg, sub_sub_sub_cancel_right, ← sub_div]
  zprice [d]

theorem logP (r) : Price 0 (c.log r) := by
  unfold log; zprice [c.mSh.price, Price.log (c.arg r)]

theorem tH (h : Deck q) : Hol c.t (disc 0 q) :=
  (Hol.const _).mul (((Hol.id.apply 0).add (.const _)).neg.sub
    ((c.logH h.r).comp (Hol.id.apply 2) (fun _ d => (mem_disc.mp d).apply 2)))

theorem warpH (h : Deck q) : Hol c.warp (disc 0 q) :=
  hol_pi_iff.mpr (four (c.tH h) ((Hol.id.apply 1).add ((Hol.const _).mul (c.tH h)))
    (Hol.id.apply 2) (Hol.id.apply 3))

theorem sends (h : Deck q) (d : q' ∈ disc 0 q) : c.warp q' ∈ disc 0 (c.warp q) := by
  have a (i) : High 0 (q' i - q i) := (mem_disc.mp d).apply i
  have b := (c.logH h.r).high_sub_disc (fun _ _ => c.logP _) (a 2) mem_disc_self (a 2)
  have p : High 0 (c.t q' - c.t q) := by
    rw [t, t, ← mul_sub, sub_sub_sub_comm, ← neg_sub', add_sub_add_right_eq_sub]
    zprice [c.aP, a 0, b]
  refine high_pi_iff.mpr (four p ?_ (a 2) (a 3))
  simp only [Pi.sub_apply, warp, vec4_1, add_sub_add_comm, ← mul_sub]
  zprice [p, a 1, c.bP]

theorem slopeP (h : BandR r) : Price 0 (slope c.μ r) := by
  unfold slope; zprice [c.den h, c.mSh.price]

theorem jacP (h : Deck q) : Price 0 (c.jac q) :=
  let d := c.aP.neg
  let e : Price 0 (-c.a * slope c.μ (q 2)) := by simpa using d.mul (c.slopeP h.r)
  four (four d .zero e .zero)
    (four ((c.bP.mul d).mono (by simp)) .one ((c.bP.mul e).mono (by simp)) .zero)
    (four .zero .zero .one .zero)
    (four .zero .zero .zero .one)

theorem jacH (h : Deck q) : Hol c.jac (disc 0 q) := by
  let k (z : K) : Hol (fun _ => z) (disc 0 q) := .const _
  have m : Hol (fun q => -c.a * slope c.μ (q 2)) (disc 0 q) :=
    (k _).mul ((k _).div ((Hol.id.apply 2).sub (k _)) (fun _ d => c.den (h.ball d).r))
  exact hol_matrix_iffZ.mpr (four (four (k (-c.a)) (k 0) m (k 0))
    (four (k (c.b * -c.a)) (k 1) ((k c.b).mul m) (k 0))
    (four (k 0) (k 0) (k 1) (k 0))
    (four (k 0) (k 0) (k 0) (k 1)))

theorem ReadsGear.stable {c : Gear} (g : c.ReadsGear f o) (h : Deck q) :
    Stable q c.warp c.jac (Raw.warp f o) (Raw.jac f) :=
  ⟨c.warpH h, fun _ => c.sends h, ⟨c.jacH h, fun _ d => c.jacP (h.ball d)⟩,
    g.draw h, g.jacD h⟩

theorem slopeErr (h : BandR r) :
    Price wiggle (slope c.μ r - slope plain.μ r) := by
  rw [slope, slope, div_sub_div _ _ (c.den h).ne_zero (plain.den h).ne_zero,
    show 2 * c.μ * (r - 2 * plain.μ) - (r - 2 * c.μ) * (2 * plain.μ) = 2 * r * (c.μ - 1) by
      unfold plain; dsimp; ring]
  zprice [c.den h, plain.den h, Span.price h, c.mass]

theorem jacErr (h : Deck q) : Price wiggle (c.jac q - plain.jac q) := by
  have a : Price wiggle (-c.a - -1) := by rw [← neg_sub']; zprice [c.ratio]
  have d : Price wiggle (-c.a * slope c.μ (q 2) - -1 * slope plain.μ (q 2)) := by
    rw [← sub_add_sub_cancel _ (-1 * slope c.μ (q 2)), ← sub_mul, ← mul_sub]
    zprice [a, c.slopeP h.r, c.slopeErr h.r]
  have k (x : K) : Price wiggle (x - x) := by simp
  have f (x y : K) (hx : Price 0 x) : Price wiggle (c.b * x - 0 * y) := by
    rw [zero_mul, sub_zero]; zprice [hx, c.speed]
  exact four (four a (k 0) d (k 0))
    (four (f _ _ c.aP.neg) (k 1) (f _ _ (c.jacP h 0 2)) (k 0))
    (four (k 0) (k 0) (k 1) (k 0))
    (four (k 0) (k 0) (k 0) (k 1))

theorem slopeNear (h : BandR r) (m : Price sVal (r - 3)) :
    Price sVal (slope c.μ r - 2) := by
  rw [slope, div_sub' (c.den h).ne_zero,
    show 2 * c.μ - (r - 2 * c.μ) * 2 = 6 * (c.μ - 1) - 2 * (r - 3) by ring]
  zprice [m, c.mass, c.den h]

theorem logDiff (h : BandR r) (v) : difZ c.log r v = slope c.μ r * v := by
  have a := ((HasDifZ.id (x := r) (v := v)).div (.const 2) (by norm_num)).sub (.const c.μ)
  refine ((HasDifZ.const (2 * c.μ)).mul (a.log (c.argP h).ne_zero)).difZ.trans ?_
  rw [show r / 2 - c.μ = (r - 2 * c.μ) / 2 by ring, slope, div_div_eq_mul_div]
  ring

end Gear

/-! ## Hard polar amplitudes -/

abbrev leak : ℝ := s 320
abbrev width : ℝ := hVal + leak

namespace Gear

variable (c : Gear)

theorem curl {r u} (h : BandR r) (m : Price sVal (r - 3)) (d : Price width (u - r)) :
    Price (sVal + width) (c.log u - c.log r - 2 * (u - r)) := by
  have a := (c.logH h).price_sub_difZ_disc (fun _ _ => c.logP _) (by zprice [d]) d
  rw [c.logDiff h] at a
  rw [← sub_add_sub_cancel _ (slope c.μ r * (u - r)), ← sub_mul]
  zprice [a, d, c.slopeNear h m]

variable {j : Center} (w : Stave j)
variable {q q' : KV 4}

/-- Remainder of each basic phase after dropping Seed's linear carrier. -/
def shift (b : Bool) (q : KV 4) :=
  ((w.σ (finger b)) + axial j (finger b) * c.b) * c.t q +
    axial j (finger b) * pitch b * (q 0 + 2 * q 2 - 9)

theorem law (b q) : axial j (finger b) * signal b q + c.shift w b q =
    (2 * K.pi) * w.play (c.warp q) (finger b) := by
  simp only [signal, shift, Stave.play, warp, vec4_0, vec4_1]
  rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) piExact.ne_zero)]
  ring

def slow (b : Bool) :=
  (w.σ (finger b) + axial j (finger b) * c.b) * c.a - axial j (finger b) * pitch b

theorem slowP (b) : Price (nVal + tall) (c.slow w b) := by
  let i := finger b
  rw [show c.slow w b = w.σ i * (c.a - 1) + (w.σ i + axial j i * Atlas.omega i)
    + axial j i * c.b * c.a by unfold slow pitch i; ring]
  zprice [c.ratio, c.aP, c.speed, w.sigmaDiff i, w.sigmaP i, Round.axial_exact j i]

theorem short (h : Deck q) (m : Price sVal (q 2 - 3)) (d : q' ∈ tray leak width q) (b) :
    High 0 (c.shift w b q' - c.shift w b q) := by
  have r : Price width (q' 2 - q 2) := (d 2).price
  have l := c.curl h.r m r
  have u : Price width (c.log (q' 2) - c.log (q 2)) := by zprice [l, r]
  have p : Price leak (q' 0 - q 0) := (d 0).price
  rw [show c.shift w b q' - c.shift w b q =
    -(c.slow w b) * ((q' 0 - q 0) + (c.log (q' 2) - c.log (q 2))) -
    axial j (finger b) * pitch b * (c.log (q' 2) - c.log (q 2) - 2 * (q' 2 - q 2)) by
      unfold shift slow t; ring]
  zprice [l, u, p, c.slowP w b, Round.axial_exact j (finger b), pitchP b]

def tone (k : Note) (q : KV 4) := KC.phase (∑ b, k (finger b) * c.shift w b q)

theorem hardSub : tray leak width q ⊆ disc 0 q := tray_disc (by zprice []) (by zprice [])

theorem toneH (h : Deck q) (m : Price sVal (q 2 - 3)) (k) :
    Hol (c.tone w k) (tray leak width q) := by
  have a (b) : Hol (c.shift w b) (disc 0 q) :=
    ((Hol.const _).mul (c.tH h)).add ((Hol.const _).mul
      (((Hol.id.apply 0).add ((Hol.const _).mul (Hol.id.apply 2))).sub (.const _)))
  refine (hol_phase (∑ b, k (finger b) * c.shift w b q)).comp
    (.sum fun b _ => (Hol.const _).mul ((a b).mono hardSub)) (fun _ d => ?_)
  rw [mem_disc, ← Finset.sum_sub_distrib]
  refine .sum fun b _ => ?_
  rw [← mul_sub]
  zprice [(Price.intCast _ : Price 0 (k (finger b) : K)), c.short w h m d b]

theorem toneL (k) : LiftsOn (c.tone w k) region :=
  .phase (.sum fun _ _ => (LiftsOn.const _).mul
    (((LiftsOn.const _).mul c.tL).add ((LiftsOn.const _).mul
      (((LiftsOn.id.apply 0).add ((LiftsOn.const _).mul (LiftsOn.id.apply 2))).sub (.const _)))))

def shell (k) (q) := dye (c.jac q) (c.tone w k q • w.mask k q)

theorem shellL (k) : LiftsOn (c.shell w k) region :=
  dyeL c.jacL ((c.toneL w k).smul ((w.maskLifts k).mono (Set.subset_univ _)))

theorem shell_size {k} (n : c.shell w k q ≠ 0) : Price sVal (gap q) :=
  w.maskSize (by intro e; apply n; rw [shell, e, smul_zero, dye_zero])

theorem shell_zero : c.shell w 0 = 0 := by
  funext q; rw [shell, w.maskZero, smul_zero, dye_zero]; rfl

theorem shellP (h : Deck q) {k p} (hp : Price p (w.mask k q)) :
    Price p (c.shell w k q) := by
  have a : Price 0 (c.tone w k q) := .phase _
  exact dyeP (c.jacP h) ((a.smul hp).mono (by simp))

theorem shellH (h : Deck q) (k) : Hol (c.shell w k) (tray leak width q) := by
  by_cases m : Price sVal (q 2 - 3)
  · exact dyeH ((c.jacH h).mono hardSub) (shadeH (c.toneH w h m k)
      ((w.maskHol q k).mono (tray_anti (by zprice []) (by zprice []))))
  refine (Hol.const 0).congr fun u d => Eq.symm ?_
  by_contra a
  have g := (price_gap.mp (c.shell_size w a)).1
  have p : High width (u 2 - q 2) := d 2
  apply m
  rw [show q 2 - 3 = (u 2 - 3) - (u 2 - q 2) by ring]
  zprice [p, g]

def reset {F : Type} [Zero F] (q : Fin 4 → F) := vec4 (q 0) 0 (q 2) (q 3)

theorem shell_reset (q k) : c.shell w k (reset q) = c.shell w k q := by
  rw [shell, w.maskSame (show bot2 (reset q) = bot2 q from rfl)]; rfl

theorem voice (k q) :
    pale (carrier (code j k) q • c.shell w k q) = pull (c.jac q)
      (pale (waveZ (castFreq k) (w.play (c.warp q)) • w.mask k (c.warp q))) := by
  rw [shell, shade_dye, pale_dye, smul_smul, tone, compatible w _ (c.warp q) _ _
    (fun b => c.law w b q), w.maskSame (show bot2 q = bot2 (c.warp q) from rfl)]

def act (F : Flask) (q) := pull (c.jac q) (cross F (c.warp q))

theorem pitched (h : Deck q) :
    Price (s 510) (c.act w.hard q -
      ∑ k ∈ w.keys, pale (carrier (code j k) q • c.shell w k q)) := by
  simp only [voice, act, ← map_sum (pull _), ← map_sub]
  exact pullP (c.jacP h) (w.masked (c.deck h))

end Gear

abbrev Key := Σ _ : Center, Note

def key (k : Key) := code k.1 k.2
def Tin.keys (t : Tin) := Finset.univ.sigma (fun j => (t.stave j).keys)
def Tin.charges (t : Tin) := t.keys.image key

namespace Gear

variable (c : Gear) (t : Tin)
variable {q : KV 4} {l : Charge}

def amp (l : Charge) (q) :=
  ∑ k ∈ t.keys with key k = l, c.shell (t.stave k.1) k.2 q

theorem ampH (h : Deck q) (l) : Hol (c.amp t l) (tray leak width q) :=
  .sum fun _ _ => c.shellH _ h _

theorem ampL (l) : LiftsOn (c.amp t l) region :=
  .sum fun _ _ => c.shellL _ _

theorem ampP (h : Deck q) (l) : Price tall (c.amp t l q) :=
  .sum fun _ _ => c.shellP _ h (Stave.maskP _ _ _)

theorem mixP (h : Deck q) (m : Mixed l) : Price (3 * hVal) (c.amp t l q) :=
  .sum fun _ k => c.shellP _ h
    (Stave.maskMix _ (codeMixed ((Finset.mem_filter.mp k).2.symm ▸ m)) _)

theorem amp_zero (q) : c.amp t 0 q = 0 :=
  Finset.sum_eq_zero fun _ k => by rw [codeZero (Finset.mem_filter.mp k).2, c.shell_zero]; rfl

theorem amp_reset (q l) : c.amp t l (reset q) = c.amp t l q := by
  simp only [amp, shell_reset]

theorem amp_quiet (n : ¬ Price sVal (gap q)) (l) : c.amp t l q = 0 :=
  Finset.sum_eq_zero fun _ _ => by_contra fun m => n (c.shell_size _ m)

def song (q) := ∑ l ∈ t.charges, pale (carrier l q • c.amp t l q)

theorem pitchedAll (h : Deck q) :
    Price (s 510) ((∑ j, c.act (t.stave j).hard q) - c.song t q) := by
  let f := fun (l) (k : Key) => pale (carrier l q • c.shell (t.stave k.1) k.2 q)
  have e : c.song t q = ∑ k ∈ t.keys, f (key k) k := by
    refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to (g := key)
      (t := t.charges) (fun _ m => Finset.mem_image_of_mem key m) _)
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [amp, Finset.smul_sum, map_sum]
    exact Finset.sum_congr rfl fun _ k => by rw [(Finset.mem_filter.mp k).2]
  rw [e, Tin.keys, Finset.sum_sigma, ← Finset.sum_sub_distrib]
  exact .sum fun _ _ => c.pitched _ h

theorem songH (h : Deck q) :
    Hol (c.song t) (disc (s 480) q) :=
  .sum fun _ _ => (shadeH (carrierHol _ _)
    ((c.ampH t h _).mono (disc_tray (by zprice []) (by zprice [])))).linear _

theorem hardH (h : Deck q) {j} (w : Stave j) :
    Hol (c.act w.hard) (disc (s 480) q) := by
  obtain ⟨_, _, g⟩ := c.reads
  have p : (0 : ℝ) ≤ s 480 := by zprice []
  exact pullH ((c.jacH h).mono (disc_anti p))
    ((w.hol (c.deck h)).comp ((c.warpH h).mono (disc_anti p)) (fun _ d =>
      disc_tray (by zprice []) (by zprice []) ((g.stable h).sends p d)))

/-! ## Polar soft part and total symbolic error -/

/-- The soft field contribution and the pure clock correction,
both toric before undoing the polar frame. -/
def soft (q) :=
  pull (c.jac q) (cross t.n.soft q) +
    (pull (c.jac q) (cross base q) - pull (plain.jac q) (cross base q))

theorem pullL {F J : Flask} (h : LiftsOn J region) (a : LiftsOn F region) :
    LiftsOn (fun q => pull (J q) (F q)) region :=
  ((h.linear (Matrix.transposeLinearEquiv _ _ K K).toLinearMap).mul a).mul h

theorem crossL {F : Flask} (h : LiftsOn F {X | Yard X}) : LiftsOn (cross F) region :=
  pullL ⟨_, modelsOn_of_drawsAt (fun q _ => drawJac q)⟩
    (h.comp ⟨_, modelsOn_of_drawsAt (fun q _ => drawPol q)⟩ (fun _ h => Deck.yard h))

theorem softL : LiftsOn (c.soft t) region :=
  let k := crossL (F := base) ⟨_, modelsOn_of_drawsAt (fun _ h => Yard.draw h)⟩
  (pullL c.jacL (crossL t.n.lifts)).add ((pullL c.jacL k).sub (pullL plain.jacL k))

theorem softH (h : Deck q) {p} (hp : 0 ≤ p) (hr : p < sVal → Low p (gap q)) :
    Hol (c.soft t) (tray leak (p + leak) q) := by
  have d : tray leak (p + leak) q ⊆ disc 0 q := tray_disc (by zprice []) (by zprice [hp])
  have k : Hol (cross base) (disc 0 q) :=
    pullH h.stable.clean.hol (h.yard.strip.hol.comp h.stable.hol h.stable.maps)
  exact (pullH ((c.jacH h).mono d)
    ((t.n.crossHol h hp hr).mono (tray_anti (by zprice []) (by zprice [])))).add
    (((pullH (c.jacH h) k).sub (pullH (plain.jacH h) k)).mono d)

theorem pullDiff {i j A : KM} (hi : Price 0 i) (hj : Price 0 j)
    (he : Price wiggle (i - j)) (a : Price 0 A) :
    Price wiggle (pull i A - pull j A) := by
  rw [pull_eq, pull_eq, ← sub_add_sub_cancel _ (jᵀ * A * i), ← sub_mul, ← sub_mul,
    ← Matrix.transpose_sub, ← mul_sub]
  have u : Price 0 jᵀ := fun _ _ => hj _ _
  have v : Price wiggle (i - j)ᵀ := fun _ _ => he _ _
  exact .add (((v.mul a).mul hi).mono (by simp)) (((u.mul a).mul he).mono (by simp))

theorem softP (h : Deck q) : Price wiggle (c.soft t q) :=
  .add ((pullP (c.jacP h) (pullP h.priceJ
    ((t.n.clear _ h.yard).value _ mem_disc_self))).mono (by zprice []))
    (pullDiff (c.jacP h) (plain.jacP h) (c.jacErr h)
      (pullP h.priceJ (h.yard.strip.value _ mem_disc_self)))

theorem toric : ∀ X, Yard X → ToricAt base X := fun _ => Yard.toric

theorem reset_deck (h : Deck q) : Deck (reset q) := ⟨h.r, h.y⟩

theorem soft_reset (h : Deck q) : c.soft t (reset q) = c.soft t q := by
  rw [soft, soft, cross_floor t.n.toric (reset_deck h), cross_floor toric (reset_deck h),
    cross_floor t.n.toric h, cross_floor toric h]; rfl

theorem act_same {F} (s : ∀ X, Yard X → ToricAt F X) (h : Deck q) :
    c.act F q = pull (c.jac q) (cross F q) := by
  rw [act, cross_floor s (c.deck h), cross_floor s h]; rfl

def target := c.act t.world - plain.act base

theorem target_eq (h : Deck q) : c.target t q =
    c.soft t q + ∑ j, c.act (t.stave j).hard q := by
  have e : c.act t.world q = c.act base q +
      (c.act t.n.soft q + ∑ j, c.act (t.stave j).hard q) := by
    simp only [Tin.world, act, cross, Pi.add_apply, Finset.sum_apply, map_add, map_sum]
  rw [target, Pi.sub_apply, e, c.act_same toric h, c.act_same t.n.toric h,
    plain.act_same toric h, soft]
  abel

theorem error (h : Deck q) : Haze (c.target t - (c.soft t + c.song t)) q := by
  let F (q) := ∑ j, c.act (t.stave j).hard q
  have n : Hol F (disc (s 480) q) := .sum fun _ _ => c.hardH h _
  have a : Haze (F - c.song t) q := .first ⟨n.sub (c.songH t h), fun _ d =>
    c.pitchedAll t (h.ball (disc_anti (by zprice []) d))⟩
  exact a.congr ⟨0, fun _ d => by
    simp only [Set.mem_ofPred, F, Pi.sub_apply, Pi.add_apply, c.target_eq t (h.ball d),
      add_sub_add_left_eq_sub]⟩

end Gear

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Barrel.Shop
