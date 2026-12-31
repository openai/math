module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth.API
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth.Readout
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Color
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary.Stress
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary.ReductionLength
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.AxisSplits
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary.ReductionOverlap
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary.ReductionPowerReg
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Lift
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.IsTurn.TurnWave
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RF.Fixed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSymm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.PairRapid

/-!
# Wave profiles

Matrix symbols for the noise and both kinds of readout.

* `Doublet.pigment`: the power symbol of a doublet of polarization
  carriers, used as the common noise throughout.
* `dataSymbol`: make the ADM perturbations. Includes a family of
  directional gain modifications for constraint control.
* `launchSymbol`: principal output of any matching launch, for
  `Screen.seedable`.

This is all calculated on the symbol level; see Birth for realization.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Reduction SmoothBranching.CEFE.Wave Pack SmoothBranching.DeckStat SmoothBranching.Micro SmoothBranching.Ultra SmoothBranching.Stat SmoothBranching.Stat.Rf _root_.Filter
open scoped _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

variable {Y : Mfd 3} [Pack Y]

/-!
## Constraint balance on each mailbox

Apply Gauss–Codazzi on the initial slice of the Einstein gas solution;
the bill paid by its residual is the dose in `Rh`.
-/

@[expose] public section

open Pack SmoothBranching.DeckStat SmoothBranching.DeckStat.Rh SmoothBranching.Coord SmoothBranching.Constraint SmoothBranching.Micro SmoothBranching.CEFE SmoothBranching.Bichar MeasureTheory _root_.Set

def Folio.Balance (f : Folio Y) : Prop :=
  ∀ ⦃i : Disk Y⦄ ⦃x⦄, x ∈ disk i 0.52 →
    Res 0 f.base x = dose (fst f.base x) (fun η => f.gas (x, η))

lemma Folio.Balance.dry {f : Folio Y} (h : f.Balance) : f.Dry := by
  intro i x hx e
  rw [h hx]
  simp [dose, e]

variable (a : Auxiliary Y) {D : Set Y}

lemma well [SecondAPI] (hd : IsOpen D) (hf : a.fuel ⊆ D) : (a.folio D).Well where
  valid := (Lift.proper_base a).valid
  per := (Lift.proper_base a).per
  cd := (Lift.proper_base a).cd
  consistent := by
    intro i j x h
    obtain ⟨k, _, _, g⟩ := h.lift (by norm_num)
    have e := a.data_cross g 0
    rw [move_grid, jmat_per, a.data_per, a.data_per] at e
    exact Prod.mk.inj e.symm
  gas_per η x k := congrFun (a.f_per 0 x k) η
  gas_cd := a.f_cd.comp ((contDiff_const.tx contDiff_fst).prodMk contDiff_snd)
  gas_consistent h := (a.f_overlap (t := 0) (h.mono (by norm_num))).symm
  band :=
    let ⟨_, _, b, e⟩ := a.band
    ⟨_, _, b, fun _ => e _ _⟩
  nn z := a.nonneg (by simp) _
  openD := hd
  contained := by
    refine subset_trans (closure_mono ?_) hf
    rintro _ ⟨i, x, η, hx, rfl, hn⟩
    have g := disk_target (by norm_num) hx
    refine ⟨i, (patch i).map_target g, η, ?_⟩
    rw [(patch i).right_inv g]
    exact hn

lemma Folio.Well.band_at {f : Folio Y} (h : f.Well) (x) :
    Band (fun η => f.gas (x, η)) where
  clear _ _ := (h.gas_cd.continuous.comp
    (continuous_const.prodMk continuous_id)).continuousAt
  hard := by
    obtain ⟨b, c, hb, e⟩ := h.band
    refine ⟨b, √(↑(3:ℕ)) * c, hb, fun η hn => ?_⟩
    exact ⟨(e (x, η) hn).1.trans (norm_le_rad η),
      (rad_le _).trans (mul_le_mul_of_nonneg_left (e (x, η) hn).2 (Real.sqrt_nonneg _))⟩

variable [Plane.API]

lemma balance [SecondAPI] [InitialAPI] : (a.folio D).Balance := by
  intro i x hx
  have hz : tx 0 x ∈ box i := ⟨by simp, by rw [sp_tx]; exact disk_target (by norm_num) hx⟩
  have g := a.sliced (tx 0 x)
  have r := a.G_regular (tx 0 x)
  change Constraint.Res 0 (sliceData a.G 0) x = _
  rw [← vat_charge (validAt_sliceData (r.of_le (by decide)) g),
    charge_sliceData (r.of_le (by decide)) g, mul_zero, zero_smul, sub_zero,
    a.einstein hz]
  let G := a.G (tx 0 x)
  let L := (F.Lin.cl (vat_linear (sliceMetric G))).comp (send (sliceCoframe G))
  change L (stress _ _) = dose (sliceMetric (a.G (tx 0 x))) _
  rw [stress, ← L.integral_comp_comm (a.integrable_stress _)]
  refine integral_congr_ae (.of_forall fun η => ?_)
  dsimp only
  rw [vol_frame g, den_eq g, div_eq_mul_inv, map_smul, mul_smul, rate, ← vat_wave g]
  rfl

end

@[expose] public section

structure Setting (Y : Mfd 3) [Pack Y] where
  a : Auxiliary Y
  D : Set Y

def Setting.f (d : Setting Y) := d.a.folio d.D

/-- Fixed setup for the data construction. -/
structure Backdrop (Y : Mfd 3) [Pack Y] extends Setting Y where
  good : toSetting.f.Well
  balance : toSetting.f.Balance
  g : V 3 → ℝ
  guard : Sweep.Guard toSetting.f g

namespace Backdrop
variable (d : Backdrop Y)

def h (x : V 3) := Constraint.fst d.f.base x

lemma h_pos (x) : (d.h x).PosDef := d.good.valid.2 x
lemma h_cd : ContDiff ℝ ∞ d.h := d.good.cd.fst
lemma h_per : TPer d.h := fun x k => congrArg Prod.fst (d.good.per x k)

end Backdrop
end

/-!
## Polarization doublet

Take two copies of the real polarization slots for our noise
bundle. At each frequency encode both sheets there, interchanged
by conjugation and frequency reversal. The carriers include a
length factor, to place our noise at high-field (first-derivative)
scale. Thus we can interpolate an operator on the noise directly
from its two responses, of degree one higher.
-/

section

public abbrev PolIx := Idx Pol
public abbrev NoiseIx := Idx (Pol × Pol)

namespace Doublet

def iSign (σ : Bool) : ℂ := if σ then Complex.I else -Complex.I

variable (a : Auxiliary Y)

public abbrev bundle : PBun Y NoiseIx := a.bundle (Pol × Pol)

def injection (σ : Bool) : MatC Pol (Pol × Pol) :=
  inLeft Pol Pol + iSign σ • inRight Pol Pol

def projection (σ : Bool) : MatC (Pol × Pol) Pol :=
  (2⁻¹ : ℂ) • (mFst Pol Pol - iSign σ • mSnd Pol Pol)

/-- Carrier symbol from polarization to doublet. -/
def carrier (σ : Bool) (z : PS 3) : Matrix NoiseIx PolIx ℂ :=
  a.length z • injection σ

lemma diag (σ τ) [DecidableEq PolIx] :
    projection σ * injection τ = if σ = τ then 1 else 0 := by
  rw [projection, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul]
  simp only [injection, Matrix.mul_add, Matrix.mul_smul, mFst_left, mFst_right,
    mSnd_left, mSnd_right, smul_zero, add_zero, zero_add, smul_smul]
  have h : iSign σ * iSign τ = if σ = τ then -1 else 1 := by
    cases σ <;> cases τ <;> simp [iSign]
  rw [h]
  split
  · rw [neg_one_smul, sub_neg_eq_add]
    module
  · rw [one_smul, sub_self, smul_zero]

lemma spans [DecidableEq NoiseIx] :
    injection true * projection true + injection false * projection false = 1 := by
  simp only [injection, projection, iSign, Bool.false_eq_true, ↓reduceIte,
    Matrix.mul_smul, Matrix.mul_sub,
    Matrix.add_mul, Matrix.smul_mul, smul_add, smul_sub, smul_smul]
  refine Eq.trans ?_ (left_right Pol Pol)
  match_scalars <;> ring_nf
  simp

variable {J : Type} {z : PS 3}

/-- Both carriers together span. -/
lemma ext (hz : z.2 ≠ 0) {A B : Matrix J NoiseIx ℂ}
    (e : ∀ σ, A * carrier a σ z = B * carrier a σ z) : A = B := by
  classical
  have h (σ) : A * injection σ = B * injection σ := by
    simpa [carrier, Matrix.mul_smul, (a.lengthOK.pos _ hz).ne'] using e σ
  rw [← Matrix.mul_one A, ← Matrix.mul_one B, ← spans]
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, h]

lemma carrier_rev (z : PS 3) (σ) :
    carrier a (!σ) (z.1, -z.2) = (carrier a σ z).map conj := by
  have e : a.length (z.1, -z.2) = a.length z := by simp only [Auxiliary.length, a.ξ_neg, eucl_neg]
  rw [carrier, e]
  ext
  have h : conj (iSign σ) = iSign (!σ) := by cases σ <;> simp [iSign]
  simp [carrier, injection, h, inLeft, inRight, mtx]

lemma carrier_synced (σ) :
    Synced 0.7 (a.bundle Pol) (bundle a) (carrier a σ) := by
  intro i j z h _
  rw [carrier, carrier, a.length_jump (h.mono (by norm_num)), Matrix.mul_smul, Matrix.smul_mul]
  unfold bundle injection
  rw [a.cmat_bundle, a.cmat_bundle]
  refine congrArg (_ • ·) (enc_ext fun v => ?_)
  simp only [← Matrix.mulVec_mulVec, mtx_enc (rotate _).isLinear,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
    inLeft_enc, inRight_enc, rotate_prod, map_zero]

variable (T : Bool → MSym 3 PolIx J)

/-- Symbol interpolating the two responses. -/
def symbol : MSym 3 NoiseIx J :=
  fun z => (a.length z)⁻¹ • ∑ σ, T σ z * projection σ

lemma interp (hz : z.2 ≠ 0) (σ) :
    symbol a T z * carrier a σ z = T σ z := by
  classical
  rw [symbol, carrier, Matrix.smul_mul, Matrix.mul_smul,
    inv_smul_smul₀ (a.lengthOK.pos _ hz).ne', Matrix.sum_mul]
  cases σ <;> simp [Matrix.mul_assoc, diag]

variable [Fintype J]

lemma synced {G : PBun Y J}
    (h : ∀ σ, Synced 0.7 (a.bundle Pol) G (T σ)) :
    Synced 0.7 (bundle a) G (symbol a T) := by
  intro i j z ho hz
  refine ext a (jumpP_ne i j hz) fun σ => ?_
  rw [Matrix.mul_assoc, interp a T (jumpP_ne i j hz), Matrix.mul_assoc, carrier_synced a σ ho hz,
    ← Matrix.mul_assoc, interp a T hz, h σ ho hz]

lemma wave (d : ℝ)
    (hc : ∀ σ ⦃z : PS 3⦄, z.2 ≠ 0 → ContDiffAt ℝ ∞ (T σ) z)
    (hp : ∀ σ ξ, ξ ≠ 0 → TPer fun x => T σ (x, ξ))
    (hs : ∀ σ (z : PS 3), z.2 ≠ 0 → ∀ r : ℝ, 0 < r →
      T σ (z.1, r • z.2) = r ^ (d + 1) • T σ z)
    (hr : ∀ σ (z : PS 3), z.2 ≠ 0 → T (!σ) (z.1, -z.2) = (T σ z).map conj) :
    WaveSymbol d (symbol a T) where
  good := RF.homGood_of_fixed (f := fun _ => symbol a T)
    (fun z hz => by
      refine ContDiffAt.comp (g := symbol a T) z ?_ contDiffAt_snd
      refine ((a.lengthOK.smooth _ hz).inv (a.lengthOK.pos _ hz).ne').smul (.sum fun σ _ => ?_)
      refine contDiffAt_pi.mpr fun j => contDiffAt_pi.mpr fun i => ?_
      simp only [Matrix.mul_apply]
      exact .sum fun l _ =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp (hc σ hz) j) l).mul contDiffAt_const)
    (fun _ ξ hξ x k => by simp only [symbol, hp _ _ hξ x k, a.lengthOK.per _ hξ x k])
    (fun _ x ξ hξ r h => by
      simp only [symbol, hs _ (x, ξ) hξ r h, a.lengthOK.hom _ _ hξ r h, Matrix.smul_mul,
        ← Finset.smul_sum, smul_smul, Real.rpow_add h, Real.rpow_one]
      congr 1
      field_simp)
    0 (fun _ _ _ _ _ _ => rfl)
  parity x ξ hξ := by
    change ∀ j i, symbol a T (x, -ξ) j i = (symbol a T (x, ξ)).map conj j i
    refine Matrix.ext_iff.mpr (ext a (z := (x, -ξ)) (neg_ne_zero.mpr hξ) ?_)
    intro σ
    rw [interp a T (neg_ne_zero.mpr hξ), ← Bool.not_not σ, hr _ (x, ξ) hξ,
      carrier_rev a (x, ξ), ← Matrix.map_mul, interp a T hξ]

end Doublet
end

/-! ## Doublet power and its factorization -/

public abbrev ModeIx := Bool × PolIx

namespace Doublet

open scoped ComplexOrder

variable (a : Auxiliary Y)

/-- Doublet amplitude at profile frequency. -/
public def atom (σ : Bool) (z : PS 3) (v : Pol) := carrier a σ z *ᵥ enc v

lemma atom_unit (σ z) (j : PolIx) :
    atom a σ z (unitV j) = (carrier a σ z).col j := by
  classical
  simp [atom, enc_unitV]

public lemma line_ext {z : PS 3} (hz : z.2 ≠ 0) {u v : NoiseIx → ℂ}
    (e : ∀ σ j, u ⬝ᵥ atom a σ z (unitV j) = v ⬝ᵥ atom a σ z (unitV j)) : u = v := by
  simp only [atom_unit] at e
  have h : Matrix.of (fun _ : Unit => u) = Matrix.of (fun _ => v) :=
    ext a hz (fun σ => Matrix.ext fun _ j => e σ j)
  exact congrArg (· ()) h

public def ink (σ : Bool) (z : PS 3) := a.price σ 0 z / Rh.cell

def transfer (σ : Bool) (_ : ℝ) := carrier a σ
def power (σ : Bool) := a.shade (transfer a) σ 0

lemma reversed (σ) (z : PS 3) :
    power a (!σ) (z.1, -z.2) = (power a σ z).map conj := by
  simp only [power, Auxiliary.shade, a.price_reverse, transfer, carrier_rev a z]
  ext
  simp [Matrix.mul_apply]

variable [Freq]
local notation "N" => Freq.N

/-- Actual-frequency power for the doublet. -/
public def pigment : Rh.Spect NoiseIx :=
  qsum (a.scaledPower (transfer a) N) 0

lemma pigment_eq [UIdx] (z) :
    pigment a z = ∑ σ, power a σ (z.1, N⁻¹ • z.2) :=
  Finset.sum_apply z Finset.univ (fun σ => a.scaledPower (transfer a) N σ 0)

omit [Freq] in
public lemma bool_sum_not {E : Type} [AddCommMonoid E] (f : Bool → E) :
    ∑ σ, f (!σ) = ∑ σ, f σ := by simp [add_comm]

public theorem paintable : Paintable (bundle a) (pigment a) where
  rapid := by
    refine RapidSym.sum (s := Finset.univ) (f := fun σ => a.scaledPower (transfer a) N σ 0)
      fun σ _ => ?_
    refine (a.shade_profile σ (transfer a) ?_ ?_ (fun _ _ _ => rfl)).rapid.at_time 0
    · intro t z hz
      exact ((a.lengthOK.smooth z hz).comp (t, z) contDiffAt_snd).smul
        (contDiffAt_const (c := injection σ))
    · intro _ ξ x k
      simp only [transfer, carrier, Auxiliary.length, a.ξ_per x k]
  band := by
    obtain ⟨_, B, hb, h⟩ := a.scaledPower_band (transfer a)
    refine ⟨_, B, hb, h.mono fun g z hz => ?_⟩
    rw [pigment_eq] at hz
    obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
    exact g σ 0 z hσ
  pos := .of_forall fun z => by
    rw [pigment_eq]
    exact Matrix.posSemidef_sum _ fun σ _ =>
      (Matrix.posSemidef_self_mul_conjTranspose _).smul (a.price_nonneg σ (by simp) _)
  reality := .of_forall fun x ξ i j => by
    rw [pigment_eq, pigment_eq, ← bool_sum_not]
    simp only [smul_neg, reversed a _ (x, N⁻¹ • ξ),
      Matrix.sum_apply, Matrix.map_apply, map_sum]
  sync := Freq.huge.pos.mono fun hn =>
    a.scaledPower_synced 0 (by norm_num) (carrier_synced a) hn.ne'

public lemma factorization :
    Ev (∀ x η s t,
      pigment a (x, N • η) s t =
        Rh.cell • ∑ j : ModeIx,
          ink a j.1 (x, η) • Rh.entry s t (atom a j.1 (x, η) (unitV j.2))) := by
  have hc : Rh.cell ≠ 0 := by unfold Rh.cell; positivity
  filter_upwards [Freq.huge.pos] with _ hn x η s t
  rw [pigment_eq, Fintype.sum_prod_type, Finset.smul_sum, Matrix.sum_apply]
  simp only [inv_smul_smul₀ hn.ne', atom_unit, ← Finset.smul_sum, smul_smul, ink,
    mul_div_cancel₀ _ hc]
  rfl

public lemma far :
    Ev (∀ σ z, ink a σ z ≠ 0 → 2 ≤ eucl (N • z.2)) := by
  obtain ⟨b, _, hb, h⟩ := a.price_ann
  filter_upwards [Freq.huge.pos, Freq.huge.const_lt (2/b), h] with _ hn hl g σ z hz
  have hp : a.price σ 0 z ≠ 0 := fun e => hz (by rw [ink, e, zero_div])
  refine ((div_lt_iff₀' hb).mp hl).le.trans (g σ 0 (z.1, N • z.2) ?_).1
  simpa only [inv_smul_smul₀ hn.ne']

end Doublet

open Doublet

public lemma Backdrop.ink_eq [Plane.API] (d : Backdrop Y) (σ x η) :
    ink d.a σ (x, η) = Rh.seat (d.h x) (fun k => d.f.gas (x, k)) (!σ) η := by
  let k := Rh.rev (!σ) η
  have e : d.a.price σ 0 (x, η) = d.a.price true 0 (x, k) := by
    cases σ
    · exact (d.a.price_reverse false 0 (x, η)).symm
    · rfl
  have g := d.a.sliced (tx 0 x)
  rw [ink, e, d.a.price_eq, Rh.vol_frame g, Rh.den_eq g, Rh.cell,
    mul_div_cancel_left₀ _ (by positivity)]
  rfl

/-!
## ADM profiles

For each of two components (metric, second form) interpolate
a symbol on the doublet. This produces waves in frame components;
a final deterministic pointwise operation `crop` converts to
coordinate components (and takes care of symmetry and spatial cutoff).
Allow a scalar gain on the polarization inputs, depending on position
and frequency direction.
-/

public structure Gain (G : PS 3 → ℝ) : Prop where
  cd {z : PS 3} : z.2 ≠ 0 → ContDiffAt ℝ ∞ G z
  per (η) : TPer (fun x => G (x, η))
  hom {r : ℝ} : 0 < r → ∀ x η, G (x, r • η) = G (x, η)

public lemma gain_one : Gain 1 :=
  ⟨fun _ => contDiffAt_const, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- The outgoing frequency a carrier refers to. -/
@[expose] public def face (σ : Bool) (z : PS 3) : PS 3 :=
  (z.1, Rh.rev (!σ) z.2)

@[expose] public def order (k : Bool) : ℝ := if k then 0 else -1

@[expose] public def fieldPhase (k : Bool) : ℂ := if k then Complex.I else 1

namespace Backdrop
variable (d : Backdrop Y)

def coeff (G : PS 3 → ℝ) (k σ : Bool) (z : PS 3) : ℝ :=
  G (face σ z) * if k then phaseSign σ * d.a.length z / 2 else 1

public def frameAmp (G : PS 3 → ℝ) (k σ : Bool) (z : PS 3) (v : Pol) : PolIx → ℝ :=
  d.coeff G k σ z • coords (Plane.TT (d.h z.1) z.2 v)

def frameTarget (G : PS 3 → ℝ) (k σ : Bool) : MSym 3 PolIx PolIx :=
  fun z => fieldPhase k • d.coeff G k σ z • mtx (Plane.TT (d.h z.1) z.2)

public def dataSymbol (G : PS 3 → ℝ) (k : Bool) : MSym 3 NoiseIx PolIx :=
  symbol d.a (d.frameTarget G k)

section
variable [LiftAPI]

public lemma data_response (G) (k σ) {z : PS 3} (hz : z.2 ≠ 0) (v) :
    d.dataSymbol G k z *ᵥ atom d.a σ z v =
      fieldPhase k • toC (d.frameAmp G k σ z v) := by
  rw [atom, Matrix.mulVec_mulVec, dataSymbol, interp _ _ hz, frameTarget,
    Matrix.smul_mulVec, Matrix.smul_mulVec, mtx_enc (Plane.linear_TT ..), frameAmp, map_smul]
  rfl

public lemma data_wave {G} (h : Gain G) (k) :
    WaveSymbol (order k) (d.dataSymbol G k) := by
  apply wave
  · intro σ z hz
    have g := (h.cd (z := face σ z) (Rh.rev_ne _ hz)).comp (f := face σ) z (by
      cases σ
      · exact contDiffAt_fst.prodMk contDiffAt_snd.neg
      · exact contDiffAt_id)
    have b : ContDiffAt ℝ ∞ (d.coeff G k σ) z := by
      cases k
      · exact g.mul contDiffAt_const
      · exact g.mul ((contDiffAt_const.mul (d.a.lengthOK.smooth _ hz)).div_const _)
    unfold frameTarget
    refine contDiffAt_const.fun_smul (b.fun_smul (cd_mtx fun v => ?_))
    exact (Plane.cd_TT (d.h_pos _) hz v).comp (f := fun z => (d.h z.1, z.2, v)) z
      ((d.h_cd.comp contDiff_fst).prodMk (contDiff_snd.prodMk contDiff_const)).contDiffAt
  · intro σ η hη x k
    simp only [frameTarget, coeff, face, h.per _ x k, d.h_per x k, d.a.lengthOK.per _ hη x k]
  · intro σ z hz r hr
    have b : d.coeff G k σ (z.1, r • z.2) = r ^ (order k + 1) * d.coeff G k σ z := by
      have e : Rh.rev (!σ) (r • z.2) = r • Rh.rev (!σ) z.2 := by cases σ <;> simp [Rh.rev]
      simp only [coeff, face, e, h.hom hr, d.a.lengthOK.hom _ _ hz r hr]
      cases k <;> simp [order]
      ring
    simp only [frameTarget, b, Plane.TT_smul _ _ hr]
    rw [smul_comm _ (fieldPhase k), smul_smul _ (d.coeff ..)]
  · intro σ z hz
    have e : face (!σ) (z.1, -z.2) = face σ z := by cases σ <;> simp [face, Rh.rev]
    have s : phaseSign (!σ) = -(phaseSign σ) := by cases σ <;> simp [phaseSign]
    simp only [frameTarget, Plane.TT_neg, coeff, e, s, d.a.lengthOK.even _ _ hz]
    ext i j
    have v := Matrix.ext_iff.mpr (mtx_real (Plane.TT (d.h z.1) z.2)) i j
    rw [Matrix.map_apply] at v
    cases k <;> simp [fieldPhase, neg_div, map_ofNat, v]

end

lemma co (x η) : Plane.co (d.h x) η = d.a.ξ x η := Lift.co ..

lemma length_eq (z : PS 3) : Plane.size (d.h z.1) z.2 = d.a.length z := by
  rw [Plane.size, d.co, Rh.rad_eq]; rfl

lemma normal (z : PS 3) :
    Plane.normal (d.h z.1) z.2 = (d.a.length z)⁻¹ • d.a.ξ z.1 z.2 := by
  rw [Plane.normal, d.co, dir, Rh.rad_eq]; rfl

public lemma data_synced [LiftAPI] (k) :
    Synced 0.7 (bundle d.a) (d.a.bundle Pol) (d.dataSymbol 1 k) := by
  apply Doublet.synced
  intro σ i j z ho _
  have g : Overlap i j 1 z.1 := ho.mono (by norm_num)
  rw [d.a.cmat_bundle, frameTarget, frameTarget]
  simp only [Matrix.mul_smul, Matrix.smul_mul, coeff, Pi.one_apply, d.a.length_jump g]
  congr 2
  rw [mtx_mul (rotate _).isLinear, mtx_mul (Plane.linear_TT ..)]
  refine congrArg mtx (funext fun v => ?_)
  rw [Plane.TT, Plane.TT, (d.a.rot_overlap g).rotate_tt, d.normal, d.normal,
    d.a.length_jump g, map_smul, d.a.ξ_overlap g]

/-! ### Coordinate perturbations -/

def sym : Pol →ₗ[ℝ] Mat 3 3 := symmMat.toLinearMap.comp (Matrix.ofLinearEquiv ℝ).toLinearMap

lemma sym_def (v) : sym v = symmMat (Matrix.of v) := rfl

lemma sym_rotate (R v) : sym (rotate R v) = pull (sym v) Rᵀ := by
  rw [sym_def, sym_def, ← rotate_of3, rotate_mat3, symmMat_apply, symmMat_apply,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, smul_pull, add_pull]
  unfold pull
  rw [Matrix.transpose_transpose, mul_assoc R (Matrix.of v)ᵀ]

public def crop (x : V 3) : (PolIx → ℝ) →L[ℝ] Mat 3 3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => d.g x • pull (sym (coords.symm u)) (d.a.F x)
    map_add' := fun _ _ => by rw [map_add, map_add, add_pull, smul_add]
    map_smul' := fun _ _ => by rw [map_smul, map_smul, smul_pull, smul_comm]; rfl
  }

lemma crop_apply (x u) :
    d.crop x u = d.g x • pull (sym (coords.symm u)) (d.a.F x) := rfl

public lemma crop_cd : ContDiff ℝ ∞ d.crop :=
  contDiff_iff_contDiffAt.mpr fun _ => Plane.cd_clm fun u => by
    simp only [crop_apply]
    exact (d.guard.cd.fun_smul (contDiff_const.pull d.a.F_cd)).contDiffAt

public lemma crop_per : TPer d.crop := by
  intro x k
  ext1 u
  rw [crop_apply, crop_apply, d.guard.per, d.a.F_per]

public lemma crop_symm (x u) : (d.crop x u).IsSymm := by
  rw [crop_apply, sym_def]; exact ((isSymm_symmMat _).pull _).smul _

public lemma crop_zero {x} (h : d.g x = 0) (u) : d.crop x u = 0 := by
  rw [crop_apply, h, zero_smul]

public lemma crop_move {i j : Disk Y} {x} (h : Overlap i j 0.8 x) (u) :
    pull (d.crop (move i j x) u) (jmat i j x) =
      d.crop x ((d.a.bundle Pol).mat i j x *ᵥ u) := by
  obtain ⟨v, rfl⟩ := (coords (E := Pol)).surjective u
  have e : (d.a.bundle Pol).mat i j x *ᵥ coords v = coords (rotate (d.a.rot i j x) v) :=
    mtx_coords (rotate _).isLinear _
  rw [e, crop_apply, crop_apply, coords.symm_apply_apply, coords.symm_apply_apply,
    d.guard.sync h, smul_pull, sym_rotate, ← pull_mul, ← pull_mul,
    d.a.F_move (h.mono (by norm_num))]

open SmoothBranching.DeckStat.Rh

@[expose] public def note (σ : Bool) (v : Pol) : Note := ⟨!σ, v, 0⟩

/-- ADM amplitude pair (without i). -/
@[expose] public def adm (G : PS 3 → ℝ) (σ : Bool) (z : PS 3) (v : Pol) : Stack :=
  (d.g z.1 * G (face σ z)) • (note σ v).forms (d.h z.1) z.2

lemma note_forms (σ z v) :
    (note σ v).forms (d.h z.1) z.2 =
      let w := Plane.transv (d.h z.1) z.2 v
      (w, (phaseSign σ * d.a.length z / 2) • w) := by
  let η := rev (!σ) z.2
  change (Plane.ac (d.h z.1) η v 0, rev (!σ) (Plane.bc (d.h z.1) η v 0)) = _
  simp only [Plane.ac, Plane.bc, show sp (0 : V 4) = 0 from rfl,
    Matrix.mulVec_zero, Pi.zero_apply, zero_smul, Matrix.vecMulVec_zero,
    Matrix.zero_vecMulVec, add_zero, ← d.length_eq]
  cases σ <;> simp [η, rev, phaseSign, Plane.size_neg, Plane.transv, Plane.TT_neg, neg_div]

lemma frame_cropped (G k σ z v) :
    d.crop z.1 (d.frameAmp G k σ z v) =
      d.coeff G k σ z • d.g z.1 • Plane.transv (d.h z.1) z.2 v := by
  rw [frameAmp, map_smul, crop_apply, coords.symm_apply_apply, sym_def, symmMat_apply,
    Plane.transv, show cholesky (d.h z.1) = _ from Lift.chol ..]

public lemma adm_eq (G σ z v) :
    d.adm G σ z v =
      (d.crop z.1 (d.frameAmp G false σ z v),
        d.crop z.1 (d.frameAmp G true σ z v)) := by
  rw [adm, d.note_forms, Prod.smul_mk, d.frame_cropped, d.frame_cropped]
  simp only [coeff, Bool.false_eq_true, ↓reduceIte, mul_one, smul_smul]
  congr 2 <;> ring

end Backdrop

/-!
## Launch

The unmodified perturbations have positive-branch amplitude
the guarded TT wave. Hence feed the matching lift, with that
same guard, into the doublet interpolation. This yields a single
symbol realizing the launch everywhere (not just on the support
of the power; needed for marking).
-/

namespace Braid
variable {L H : Type} [Fintype L] [Fintype H]

lemma osc (s : Braid I L H) (x η a b) :
    s.oscillation x η a b =
      s.top₁ (x, η) *ᵥ toC (s.lowBeam x a) +
        Complex.I • (s.top₀ (x, η) *ᵥ toC (s.highBeam x η a b)) := rfl

lemma oscillation_smul (s : Braid I L H) (x η a b) (r : ℝ) :
    s.oscillation x η (r • a) (r • b) = r • s.oscillation x η a b := by
  have e : s.highBeam x η (r • a) (r • b) = r • s.highBeam x η a b := by
    rw [highBeam, highBeam, ← map_smul]
    exact congrArg _ (Prod.ext (Prod.ext (smul_zero _).symm rfl) (funext fun _ =>
      smul_comm _ _ _))
  rw [osc, osc, e, lowBeam, lowBeam, map_smul, map_smul, map_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, smul_add, smul_comm Complex.I r]

lemma oscillation_reverse {s : Braid I L H} (h : s.Tame) (x) {η} (hn : η ≠ 0) (a b) :
    s.oscillation x η a (-b) = star (s.oscillation x (-η) a b) := by
  have e : s.highBeam x η a (-b) = -s.highBeam x (-η) a b := by
    rw [highBeam, highBeam, ← map_neg]
    exact congrArg _ (Prod.ext (Prod.ext (neg_zero.symm) rfl) (funext fun _ => by simp))
  ext
  simp [oscillation, e, Matrix.mulVec, dotProduct,
    h.op₁.principal.parity x η hn, h.op₀.principal.parity x η hn]

end Braid

namespace Backdrop

variable (d : Backdrop Y)

def launchTarget (σ : Bool) : MSym 3 PolIx I :=
  fun z => d.g z.1 • d.a.lift σ 0 z

public def launchSymbol : MSym 3 NoiseIx I :=
  symbol d.a d.launchTarget

variable [PrimitivesAPI]

public lemma launch_wave : WaveSymbol 0 d.launchSymbol := by
  apply wave
  · intro σ z hz
    exact (d.guard.cd.comp contDiff_fst).contDiffAt.smul
      ((d.a.lift_cd σ 0 hz).comp (f := fun z => (0, z)) z
        (contDiffAt_const.prodMk contDiffAt_id))
  · intro σ η _ x k
    simp only [launchTarget, d.guard.per x k, Auxiliary.lift, d.a.eval_per _ 0 η x k]
  · intro σ z hz r hr
    simp only [launchTarget, d.a.lift_scale σ 0 hr hz, zero_add, Real.rpow_one]
    exact smul_comm ..
  · intro σ z hz
    ext
    simp [launchTarget, d.a.lift_reverse σ 0 hz]

public lemma launch_synced :
    Synced 0.7 (bundle d.a) (d.a.bundle State) d.launchSymbol := by
  apply Doublet.synced
  intro σ i j z ho hz
  rw [launchTarget, launchTarget, Matrix.mul_smul, Matrix.smul_mul, jumpP_fst,
    d.guard.sync (ho.mono (by norm_num)), d.a.lift_synced σ 0 (by norm_num) ho hz]

public lemma launch_response {L H : Type} [Fintype L] [Fintype H] {s : Braid I L H}
    (h : s.Tame) (e : s.Matches d.a d.D) (σ) {z : PS 3} (hz : z.2 ≠ 0) (v) :
    d.launchSymbol z *ᵥ atom d.a σ z v =
      s.oscillation z.1 z.2 (d.adm 1 σ z v).1 (d.adm 1 σ z v).2 := by
  rw [launchSymbol, atom, Matrix.mulVec_mulVec, interp _ _ hz, launchTarget,
    Matrix.smul_mulVec, Auxiliary.lift, Auxiliary.eval, sing_enc, adm, Pi.one_apply, mul_one,
    Prod.smul_fst, Prod.smul_snd, s.oscillation_smul]
  congr 1
  cases σ
  · refine Eq.trans ?_ (Braid.oscillation_reverse h z.1 hz
      (Plane.ac (d.h z.1) (-z.2) v 0) (Plane.bc (d.h z.1) (-z.2) v 0)).symm
    change _ = star (s.front (d.a.folio d.D) z.1 (-z.2) v)
    rw [e _ (neg_ne_zero.mpr hz), d.a.ξ_neg,
      show true = !false from rfl, (d.a.gauge 0 hz).song_reverse, star_star]
  · exact (e _ hz v).symm

lemma power_branch (σ) {z : PS 3} {i : Disk Y} (hx : z.1 ∈ orbit i 0.6)
    {r : ℝ} (hr : 0 < r) :
    let A := d.launchSymbol z
    A * power d.a σ (z.1, r • z.2) * Aᴴ = d.a.shade d.a.lift σ 0 (z.1, r • z.2) := by
  let p : PS 3 := (z.1, r • z.2)
  dsimp only
  rw [power, Auxiliary.shade, Auxiliary.shade, Matrix.mul_smul, Matrix.smul_mul]
  by_cases h : d.a.price σ 0 p = 0
  · rw [h, zero_smul, zero_smul]
  have hp : p.2 ≠ 0 := d.a.price_ne_freq σ h
  have hg : d.f.gas (p.1, phaseSign σ • p.2) ≠ 0 := d.a.price_ne_support σ 0 h
  have e : d.g p.1 = 1 := d.guard.one (orbit_mono (by norm_num) hx) hg
  have g := d.launch_wave.hom z.1 z.2 (right_ne_zero_of_smul hp) hr
  rw [Real.rpow_zero, one_smul, Prod.mk.eta] at g
  rw [← Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.conjTranspose_mul, ← g, launchSymbol,
    transfer, interp _ _ hp, launchTarget, e, one_smul]

public theorem launch_power [Freq] :
    Ev (∀ (i : Disk Y) (z : PS 3), z.1 ∈ orbit i 0.6 →
      d.launchSymbol z * pigment d.a z * (d.launchSymbol z)ᴴ =
        qsum (d.a.q Freq.N) 0 z) := by
  filter_upwards [Freq.huge.pos] with _ hn i z hx
  rw [pigment_eq, Matrix.mul_sum, Matrix.sum_mul, qsum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun σ _ => d.power_branch σ hx (inv_pos.mpr hn)

end Backdrop

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Birth
