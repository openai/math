module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal.Hour
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.ParcelBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.CauchySlice
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ShellWave
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.WaveLimit
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Shell.ShellAPI
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.CalcArrayCalc

/-!
# Indicial approximation on a cold shell

We use the aligned, scaled wave operator comparison in the regular hearth
geometry. No plotting here. Complex pulses treated by splitting components.
On the comoving profiles of interest even the leading angular part counts
as error; we're left with the indicial transport acting on a longitudinal
derivative:

```
(∂t − axial) ∂z
```

The pricing is simple: charge the fast-time cap on all derivatives,
still gain a power better than `K^toll`.

For flash applications we want

* for the extra field: this indicial approximation;
* for the beam: the ramp commutator, which moreover vanishes *exactly*
  off the ramp interval (important for afterslot damping).

Main results:

* `Cold.recoil_law`: leading formula for the flash (beam of given message,
  plus a given extra field), suitable for designing the responder
  (`Undertow`).
* `spark_cp`: `CPAt` with improved amplitude for the nominal spark
  (for `Moor`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal

set_option autoImplicit false

noncomputable section
open scoped Dominance EvRW PD Price

open Packet ER Packet.Pour Stitch Wedge Function Filter Topology Set Gauge
open scoped Accelerate FastAdditive FastComplex

variable [Epoch]

@[expose] public section

/-- At such depth and comoving point we get the indicial approximation. -/
structure Cold (i : ℋ BID) (x : ℋ (X 4)) : Prop where
  hi : K.Bd (-0.1 * p) ((birth i).d (x 0))
  space : K.Bd 0 (X.tail x)

/-- Convenient crude cost, on the fast-time scale even in space. -/
abbrev Capped {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℋ (X 4 → E)) (x : ℋ (X 4)) (A : ℋ ℝ) :=
  K.g.Sym ⊤ f x (fun _ => fastT) A

variable [Cur]

/-- Cross coefficient of the indicial approximation (before depth scaling). -/
def cross (t : ℝ) := Source.crossCoeff (hearth.pole t)

/-- Indicial matrix as CLM. -/
def axial (t : ℝ) : Ten ℝ →L[ℝ] Ten ℝ := hearth.conductor.axialE t

/-- Indicial operator. -/
def aft (u : CLight) (y : X 4) : Ten ℂ :=
  pd 0 (pd 1 u) y - chord (axial (y 0)) (pd 1 u y)

end

variable {i : ℋ BID} {x : ℋ (X 4)} {A B : ℋ ℝ}

/-! ## Comparing to the indicial approximation

Use `WaveLimit` (`WaveInput.leading`) and transfer back and complexify.
`yaw` is the real form of `aft`, `rind` the indicial matrix.
-/

namespace Cold

section
variable [Cur]

def yaw (u : TenF) (y : X 4) : Ten ℝ :=
  pd 0 (pd 1 u) y - axial (y 0) (pd 1 u y)

def rind (t : ℝ) := Source.indicial rates (hearth.pole t)

end

variable [Ladder]

public theorem fast_lo : K.g.Dom (1 : ℋ ℝ) fastT :=
  Dom.trans (by unfold spokes; dominance only) spokes_fast

variable [Loom]

section
open VacuumCollapse.Extensions
variable (t : ℋ ℝ)

/-- Arbitrary-time access to the shell comparison, by choosing an auxiliary depth. -/
theorem nest :
    Braised (fun _ : X 2 => hearth) 0 RI 1
      (t + Real.log K.val / rates.κ) (X.cons t 0) := by
  refine Loom.kiln.braised (hearth_light t) (show K.Bd 0 (0 : ℋ (X 3)) from ?_) ?_
  · dominance only
  intro h
  simp only [X.cons_zero, depth] at h
  have he : Ev (Real.exp (rates.κ * (t - (t + Real.log K.val / rates.κ))) = K.val⁻¹) := by
    have hk := Loom.rates_good.pos.ne'
    evt []
    have hp := K.pos
    rw [← Real.exp_log hp, Real.log_exp, ← Real.exp_neg]
    congr 1
    field_simp; ring
  dominance only [h, he]

public theorem cross_pos : Ev (0 < cross t) :=
  ((nest t).wave.positive (nest t).ok).1.mono fun h => h.1

public theorem cross_lo : K.g.Dom (1 : ℋ ℝ) (cross t) := by
  have h : ordinary.Dom (1 : ℋ ℝ) (cross t) :=
    ((nest t).wave.positive (nest t).ok).2.1
  dominance only [h]

public theorem cross_sym : K.g.Sym ⊤ cross t (fun _ => H.val) 1 :=
  ((nest t).wave.cross (nest t).ok).comp ((Fits.const 0).prodMk Fits.id)

theorem rind_sym : K.g.Sym ⊤ rind t (fun _ => H.val) 1 :=
  ((nest t).wave.indicial (nest t).ok).comp ((Fits.const 0).prodMk Fits.id)

public theorem axial_sym : K.g.Sym ⊤ axial t (fun _ => H.val) 1 :=
  (rind_sym t).clm Matrix.mulVecRealCLM

end

section
variable (d : Cold i x)
include d

theorem shell :
    Braised (fun _ : X 2 => hearth) 0 RI 1 (birth i).center x :=
  Loom.kiln.braised (hearth_light _) d.space (by
    intro h
    change K.Lo 0 ((birth i).d (x 0)) at h
    dominance only [d.hi, h])

omit [Loom] in
theorem saving {r : ℝ} (hr : 0.3 * α ≤ r) :
    K.g.Dom ((birth i).d (x 0) ^ r) (K.val ^ (-0.03 * α * p)) := by
  dominance only [d.hi, d_pos (birth i) (x 0), hr]

theorem shell_gain :
    K.g.Dom ((birth i).d (x 0) ^ shellGain rates) (K.val ^ (-0.03 * α * p)) := by
  have h : |αs rates 0 - α| < α ^ 3 := by
    rw [αs_eq]
    exact Loom.rates_good.near 0
  apply d.saving
  unfold shellGain
  price! only [(abs_lt.mp h).1]

theorem aligns : Ev (hearth.Connects ((birth i).com x)) :=
  ((Loom.kiln.hot (hearth_light (x 0))).spot (x := (birth i).com x)
    (.all rfl) (com_bay d.space d.hi).wick).connects.mono fun h => h.self_of_nhds

theorem real_residual {u : ℋ TenF} (hu : Capped (u ∘ front i) x A) :
    K.g.Dom ((birth i).d (x 0) • hearth.fr.linF hearth.g u (front i x)
      - cross (x 0) • yaw (u ∘ front i) x) (A * K.val ^ (-0.02 * α * p)) := by
  let T := braise (0 : ℋ (X 2)) 1 (birth i).center x
  have cost : ∀ j, T.G.Dom (T.costs j) (Sum.elim T.pc (fun _ => fastT) j)
    | .inl _ => .refl
    | .inr _ => show K.g.Dom H.val fastT from by unfold fastT; dominance only
  have h := (d.shell.wave.leading d.shell.ok rfl le_rfl cost (fun _ => .refl)
    (u := fun _ => u ∘ hearth.chart) (Shell.sym_lift hu)).val
  refine ((cross_sym (x 0)).val.smul h).trans ?_ |>.congr ?_
  · change K.g.Dom (1 * (A * fastT ^ 2 * ((birth i).d (x 0)) ^ shellGain rates)) _
    unfold fastT
    dominance only [d.shell_gain]
  · -- Undo alignment and move the longitudinal derivative to the right.
    evt [uc_of_front hu.uc 2 le_top, d.aligns,
        hu.uc 2 le_top, (rind_sym (x 0)).uc 1 le_top, cross_pos (x 0)]
      with hu' hc hu hr hp
    change cross (x 0) • (((birth i).d (x 0) / cross (x 0)) •
      (_ - _) - Shell.leadingOp rind (u ∘ front i) x) = _
    rw [smul_sub, Shell.leadingOp_eq hu hr, smul_smul, mul_div_cancel₀ _ hp.ne']
    exact congrArg (fun z => _ • z - _) (hc _ hu').symm

end

omit [Epoch] [Ladder] [Loom] in
public theorem split_dom {z : ℋ (Ten ℂ)} (hr : K.g.Dom (reCLM z) A) (hi : K.g.Dom (imCLM z) A) :
    K.g.Dom z A := by
  refine Dom.pi fun j => ?_
  have h₁ := (hr.clm (.proj j)).clm Complex.ofRealCLM
  have h₂ := (hi.clm (.proj j)).clm ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I)
  exact (h₁.add h₂).congr (.all (Complex.re_add_im (z j)))

section
omit [Ladder] [Loom]
variable [Cur] {u : CLight} {x : X 4}

theorem project_aft (P : Ten ℂ →L[ℝ] Ten ℝ)
    (c : ∀ L v, P (chord L v) = L (P v)) (hu : CAt 2 u x) :
    P (aft u x) = yaw (P ∘ u) x := by
  unfold aft yaw
  rw [map_sub, c]
  exact congrArg₂ (· - ·) (pds_clm P [0, 1] hu).symm
    (congrArg _ (pd_clm 1 P (hu.diff (by decide))).symm)

end

variable {u : ℋ CLight}

/-- Indicial approximation of L on capped complex profiles. -/
public theorem residual (d : Cold i x) (hu : Capped (u ∘ front i) x A) :
    K.g.Dom ((birth i).d (x 0) • hearth.L u (front i x)
      - cross (x 0) • aft (u ∘ front i) x) (A * K.val ^ (-0.02 * α * p)) := by
  apply split_dom
  · refine (d.real_residual (u := reCLM ∘ u) (hu.clm reCLM)).congr ?_
    evt [hu.uc 2 le_top] with h
    rw [map_sub, map_smul, map_smul, project_aft reCLM (fun _ _ => re_chord) h]
    rfl
  · refine (d.real_residual (u := imCLM ∘ u) (hu.clm imCLM)).congr ?_
    evt [hu.uc 2 le_top] with h
    rw [map_sub, map_smul, map_smul, project_aft imCLM (fun _ _ => im_chord) h]
    rfl

end Cold

/-! ## Ramp commutator -/

public theorem aft_smul [Cur] {x : X 4} {r : ℝ → ℝ} {u : CLight}
    (hr : CAt 2 r (x 0)) (hu : CAt 2 u x) :
    aft (fun y => r (y 0) • u y) x =
      deriv r (x 0) • pd 1 u x + r (x 0) • aft u x := by
  unfold aft
  pdiff
  simp [smul_sub, add_sub_assoc, show pd () r = deriv r from rfl]

theorem ramp_der_bound (b : ℋ Birth) (t : ℋ ℝ) : K.g.Dom (deriv b.ramp t) 1 :=
  ((ramp_slow b t).pd () (l := ⊤) le_top).val.trans
    (by change K.g.Dom (1 * 1 : ℋ ℝ) _; dominance only)

namespace Cold

variable [Ladder]
variable {u : ℋ CLight}

theorem ramp_cap (hu : Capped u x A) (b : ℋ Birth) : Capped (ramped b u) x A := by
  have h : K.g.Drift ⊤ (fun y => y 0) x (fun _ => fastT) 1 :=
    Drift.coord_self (x := x) 0 (by dominance only [fast_lo])
  have s := (ramp_slow b _).comp (x := x) (f := fun y => y 0) h.fits_one
  exact (s.smul hu).mono (by dominance only)

variable [Loom]

/-- Apply indicial approximation to both terms of the ramp commutator. -/
theorem cutback_approx (d : Cold i x) (hu : Capped (u ∘ front i) x A) :
    K.g.Dom ((birth i).d (x 0) • cutback hearth (birth i) u (front i x) -
      cross (x 0) • (deriv (birth i).ramp (x 0) • pd 1 (u ∘ front i) x))
      (A * K.val ^ (-0.02 * α * p)) := by
  refine ((d.residual (u := ramped (birth i) u) (ramp_cap hu (birth i))).sub
    (((ramp_slow (birth i) (x 0)).val.smul (d.residual hu)).trans (by dominance only))).congr ?_
  evt [hu.uc 2 le_top] with h
  rw [show aft (ramped (birth i) u ∘ front i) x = _ from
    aft_smul ((ramp_sm (birth i) _).lower le_top) h]
  simp only [cutback, Pi.sub_apply]
  rw [show ramped (birth i) (hearth.L u) (front i x) =
    (birth i).ramp (x 0) • hearth.L u (front i x) from rfl]
  rw [smul_add, smul_sub, smul_sub,
    smul_comm (cross _) ((birth i).ramp _), smul_comm ((birth i).ramp _) ((birth i).d _)]
  simp only [Function.comp_def]
  abel

theorem cutback_bound (d : Cold i x) (hu : Capped (u ∘ front i) x A) :
    K.g.Dom ((birth i).d (x 0) • cutback hearth (birth i) u (front i x)) (A * fastT) := by
  have hp := (cross_sym (x 0)).val.smul ((ramp_der_bound (birth i) (x 0)).smul
    (hu.pd 1 (l := ⊤) le_top).val)
  refine (((d.cutback_approx hu).trans ?_).add (hp.trans ?_)).congr
    (.all (sub_add_cancel ..))
  · dominance only [fast_lo]
  · dominance only

end Cold

/-! ## Flash at hearth -/

@[expose] public section
variable [Cur]

/-- Scaling (`depth^m`). -/
def flag (i : BID) (t : ℝ) := (birth i).d t ^ Source.m rates

/-- Full beam at hearth. -/
def mast (i : BID) (μ : CMsg) := hearth.beam (birth i).center μ

/-- Leading comoving term of the beam divided by `flag`. -/
def sail (i : BID) (μ : CMsg) := hearth.leading (birth i).center μ

/-- Slot ramp interval. -/
def launch (i : BID) := Icc (birth i).slot ((birth i).slot + 1)

/-- Flash at hearth with given message and extra (both extra and output comoving). -/
def recoil (i : BID) (μ : CMsg) (g : CLight) :=
  hearth.flash (birth i) μ (g ∘ rear i) ∘ front i

end

public theorem flag_pos [Cur] (i : BID) (t : ℝ) : 0 < flag i t :=
  Real.rpow_pos_of_pos (Real.exp_pos _) _

public theorem flag_sym (i : ℋ BID) (t : ℋ ℝ) : K.g.Sym ⊤ (flag i) t 1 (flag i t) :=
  sym_depth K.g rates (birth i).center t _

public theorem flag_uc [Cur] (i : BID) (t : ℝ) : CAt ⊤ (flag i) t := by
  unfold flag Birth.d
  simp only [depth_rpow]
  unfold CAt
  fun_prop

theorem recoil_zero [Cur] (i : BID) (μ : CMsg) :
    recoil i μ 0 = cutback hearth (birth i) (mast i μ) ∘ front i :=
  funext fun _ => flash_dry _ _ _ .rfl

theorem derivative_off [Cur] {t : ℝ} {j : BID} (ht : t ∉ launch j) :
    deriv (birth j).ramp t = 0 := by
  rcases ramp_flat ht with h | h <;> rw [h.deriv_eq, deriv_const]

namespace Cold
variable [Ladder]

theorem tax (P : ℋ Parcel) : K.g.Dom P.tax (K.val ^ z) := by
  have h := cheap_post P
  unfold freight purse at h
  dominance only [h]

theorem cap_static {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {P : ℋ Parcel}
    {f : ℋ (X 4 → G)}
    (hf : K.g.Sym ⊤ (fun y : X 2 × X 4 => f y.2) (0, x)
      (Sum.elim 1 (X.cons RI fun _ => P.cost RI)) A) :
    Capped f x A := by
  refine (hf.comp ((Fits.const 0).prodMk Fits.id)).cost fun j => ?_
  induction j using Fin.cases with
  | zero => exact (meter ri_ok).2.trans spokes_fast
  | succ _ => exact (cost_spokes ri_ok _).trans spokes_fast

omit [Epoch] [Ladder] in
theorem slice_lag {f g : CLight} {r : ℝ → ℝ} {x : X 4}
    (hf : CAt 1 f x) (hg : CAt 1 (fun y => r (y 0) • f y - g y) x) :
    pd 1 (fun y => r (y 0) • f y - g y) x =
      r (x 0) • pd 1 f x - pd 0 (Wave.slice g (x 0)) (X.tail x) := by
  obtain ⟨t, z, rfl⟩ : ∃ t z, X.cons t z = x := ⟨_, _, X.cons_tail _⟩
  simp only [X.tail_cons, X.cons_zero]
  let u := fun y => r (y 0) • f y - g y
  let L := r t • ContinuousLinearMap.id ℝ (Ten ℂ)
  have e : Wave.slice g t = fun y => L (Wave.slice f t y) - Wave.slice u t y :=
    funext fun _ => (sub_sub_cancel ..).symm
  have F := (Wave.cAt_slice hf).diff1
  have H : DifferentiableAt ℝ (fun y => L (Wave.slice f t y)) z := L.differentiableAt.comp z F
  rw [e, pd_sub 0 H (Wave.cAt_slice hg).diff1, pd_clm 0 L F,
    Wave.pd_slice 0 hf.diff1, Wave.pd_slice 0 hg.diff1]
  exact (sub_sub_cancel ..).symm

variable [Loom] {μ : ℋ CMsg} (d : Cold i x) (hi : Born i)
variable (hμ : Stitch.Put (birth i).parcel μ A)
include d hi hμ

theorem raw :
    Blazing (fun _ : X 2 => hearth) 0 RI 1 (birth i).parcel
      (fun _ => μ) A (birth i).center x :=
  Loom.blaze.blazing (Loom.roster.proper hi).shape (put_const hμ) (hearth_light _)
    (d.hi.mono (by price only)) d.space

theorem mast_cap :
    Capped (mast i μ ∘ front i) x (flag i (x 0) * K.val ^ z * A) :=
  (cap_static (f := mast i μ ∘ front i) (d.raw hi hμ).size).mono
    ((Dom.refl.mul (tax _)).mul .refl)

theorem lead_cap :
    Capped (fun y => (flag i (y 0))⁻¹ • (mast i μ ∘ front i) y - sail i μ y)
      x (K.val ^ (-0.03 * α * p) * K.val ^ z * A) := by
  have hd : ¬ K.Lo 0 ((birth i).d (x 0)) := by intro h; dominance only [h, d.hi]
  apply (cap_static (f := fun y =>
    (flag i (y 0))⁻¹ • mast i μ (front i y) - sail i μ y) ((d.raw hi hμ).lead hd)).mono
  exact ((d.saving le_rfl).mul (tax _)).mul .refl

/-- Use just leading profile within the commutator approximation. -/
theorem sail_cutback (hslot : Ev (x 0 ∈ launch i) → K.g.Dom A B) :
    K.g.Dom
      ((birth i).d (x 0) • cutback hearth (birth i) (mast i μ) (front i x) -
        cross (x 0) • deriv (birth i).ramp (x 0) • flag i (x 0) •
          pd 0 (Wave.slice (sail i μ) (x 0)) (X.tail x))
      (flag i (x 0) * B * K.val ^ (-0.01 * α * p)) := by
  by_cases ht : Ev (x 0 ∈ launch i)
  · have hb := hslot ht
    have hu := d.mast_cap hi hμ
    -- Commutator error, plus the derivative of the lag of the beam
    -- behind its leading profile, scaled.
    have err := ((d.lead_cap hi hμ).pd 1 (l := ⊤) le_top).val
    have lag := (cross_sym (x 0)).val.smul ((ramp_der_bound (birth i) (x 0)).smul
      ((flag_sym i (x 0)).val.smul err))
    refine (((d.cutback_approx hu).trans ?_).add (lag.trans ?_)).congr ?_
    · dominance only [hb]
    · unfold fastT
      dominance only [hb]
    · evt [hu.uc 1 le_top, (d.lead_cap hi hμ).uc 1 le_top] with hm hs
      rw [slice_lag (r := fun t => (flag i t)⁻¹) hm hs, smul_sub,
        smul_inv_smul₀ (flag_pos _ _).ne', smul_sub, smul_sub]
      abel
  · refine Dom.zero.congr ?_
    evt [Ev.not_iff.mpr ht] with ht
    rw [cutback_off (x := front i x) _ _ ht, derivative_off ht]
    simp

/-- Leading flash formula at hearth.

`g` is the comoving extra displacement, `μ` the message. Applying
`cutback_approx` we can use *just* the leading profile of the beam
(the derivative in z, written as a spatial `pd` on the time slice).
The message size need only be controlled in terms of `B` during
the ramp, thanks to exact localization of the commutator.
-/
public theorem recoil_law (hslot : Ev (x 0 ∈ launch i) → K.g.Dom A B)
    {g : ℋ CLight} (hg : Capped g x (flag i (x 0) * B)) :
    K.g.Dom
      ((birth i).d (x 0) • recoil i μ g x -
        cross (x 0) • (aft g x +
          deriv (birth i).ramp (x 0) • flag i (x 0) •
            pd 0 (Wave.slice (sail i μ) (x 0)) (X.tail x)))
      (flag i (x 0) * B * K.val ^ (-0.01 * α * p)) := by
  have e : Ev ((g ∘ rear i) ∘ front i = g) := by
    evt [rear_front] with he
    funext y
    simp [he]
  have hg' : Capped ((g ∘ rear i) ∘ front i) x (flag i (x 0) * B) :=
    hg.congr (e.mono fun h => Eventually.of_forall (congrFun h))
  have hr := d.residual hg'
  evrw [e] at hr
  refine ((hr.trans ?_).add (d.sail_cutback hi hμ hslot)).congr ?_
  · dominance only
  · have hf := ramp_cap (d.mast_cap hi hμ) (birth i)
    evt [uc_of_front (f := ramped (birth i) (mast i μ)) hf.uc 2 le_top,
        uc_of_front hg'.uc 2 le_top] with hf hg
    have hs : recoil i μ g x = cutback hearth (birth i) (mast i μ) (front i x) +
        hearth.L (g ∘ rear i) (front i x) :=
      flash_both hf hg
    rw [hs, smul_add, smul_add]
    abel

end Cold

/-! ## The nominal spark -/

variable [Ladder] [Loom]

public theorem nominal_fuel (hi : Born i) : Fuel 0 RI i (still i) :=
  ⟨nominal ri_ok i hi, hi, .zero⟩

public theorem nominal_put (hi : Born i) :
    Put (birth i).parcel (letter i) freight :=
  (nominal_fuel hi).msg.1

omit [Ladder] [Loom] in
public theorem spark_slot [Cur] (i : BID) (x : X 4) (hx : spark i x ≠ 0) :
    x 0 ∈ launch i := by
  by_contra ht
  apply hx
  exact (congrFun (recoil_zero i (letter i)) x).trans
    (cutback_off (x := front i x) _ _ ht)

theorem spark_val (hi : Born i) (d : Cold i x) :
    K.g.Dom (spark i x)
      ((birth i).d (x 0) ^ (Source.m rates - 1) * K.val ^ (10 * z)) := by
  have h := d.cutback_bound (d.mast_cap hi (nominal_put hi))
  have e : Ev (spark i x = cutback hearth (birth i) (mast i (letter i)) (front i x)) :=
    .all (congrFun (recoil_zero ..) _)
  evrw [← e] at h
  unfold flag freight fastT at h
  dominance only [h, d_pos (birth i) (x 0)]

public theorem cold_chunk (hi : Born i) (ht : Ev (x 0 ∈ chunk (birth i)))
    (hx : Ev (X.tail x ∈ (birth i).parcel.box)) :
    Cold i x :=
  ⟨(Hour.of_span (nominal_fuel hi) (ht.mono (fun h => chunk_span _ h))).hi,
    (Loom.roster.proper hi).shape.box_size hx⟩

/-- Sharp enough CP estimate for the nominal dock. -/
public theorem spark_cp (hi : Born i) {a : ℝ} (ha : 10 * z ≤ a) :
    CPAt (birth i) (Source.m rates - 1) (fun _ => K.val ^ a) (spark i) := by
  have h := Hour.rolls (nominal_fuel hi) [] (by simp)
  simp only [List.length_nil, pow_zero, one_mul] at h
  refine h.renew_slot (Loom.roster.proper hi).shape (.all fun x h => spark_slot i x h)
    fun x t hx => ?_
  have ht : Ev (x 0 ∈ chunk (birth i)) := by
    evt [t, long hi] with t l; constructor <;> linarith only [t.1, t.2, l]
  exact (spark_val hi (cold_chunk hi ht hx)).trans (by dominance only [ha])

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Coal
