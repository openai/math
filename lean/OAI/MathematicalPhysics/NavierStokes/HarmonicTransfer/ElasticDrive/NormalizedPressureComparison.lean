module

public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.NormalizedBoreMismatch
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.WSharp
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Flat.Statement
public import OAI.Analysis.AsymptoticField.FourierTransform.Inversion
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ElasticDrive.PsiKin
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tactic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Asymptotic.FastRig
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CarrierEstimatesAndLabelSeparation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Pulse
import OAI.Analysis.AsymptoticField.Ultrametric
import OAI.Analysis.AsymptoticField.FourierTransform.Multiplier

/-!
# Normalized pressure comparison

At a fixed K label, to the required precision:

* `dip = car * flatPot F`, where `car` is the negative time derivative
  multiplier;
* hence `Imp dip = pivot * red red F` by impedance approximation;
* but `red F = car * N` by kinematic condition.
* Thus `Imp dip = -K * red N`.

Combining with the prescribed pressure part and undoing reduction
(an isometry here) gives our comparison.
-/

open OAI.Analysis.AsymptoticField.FourierTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.ElasticDrive
open Analysis.AsymptoticField Set Packet Frozen
open scoped FastPack
open ContinuousLinearMap renaming map_add → ladd, map_sub → lsub

variable [Scale] {μ : Bool} {w : Width} {s : State} {l : Label}

open BoreBounds

/-! ## Isometry -/

namespace BoreBounds.Edge

variable [Vacuum] (e : Edge w s)
include e

lemma red_psi : red s.psi = impOp s.mismatch := by
  rw [State.psi, red_impOp, red_rawK e.mismatch.good.macro, e.kp]

lemma psi_good : Good w s.psi :=
  good_impOp e.mismatch.good.rawK

lemma norm_psi : ‖s.psi‖ = ‖s.mismatch‖ := by
  rw [← e.psi_good.macro.z.norm_red (State.kp_psi s), e.red_psi,
    norm_impOp e.mismatch.good.macro.z e.kp]

end BoreBounds.Edge

namespace BoreBounds

/-!
## Error bookkeeping at K

We compare packet expressions at one label, in startup weight.
Convective differentiation can be replaced by its time carrier
multiplier through the required accuracy.
-/

/-- Comparison with the specified accuracy and startup weight at one label. -/
def Close (l : Label) (r : ℝ) (f g : Skt) : Prop :=
  ∀ x ∈ slab.dom, ‖(f - g) l x‖ ≤ (tWeight x).eval l * r

namespace Close

variable {r r' : ℝ} {f g h p : Skt}

lemma over (h : WOver (f - g) tWeight univ (.const r)) (l) : Close l r f g := by
  intro x hx
  have hx' := h x hx trivial l
  rwa [Cost.eval_const] at hx'

lemma mono (a : Close l r f g) (hr : r ≤ r') : Close l r' f g :=
  fun x hx => (a x hx).trans
    (mul_le_mul_of_nonneg_left hr ((tWeight _).nonneg_eval _))

lemma congr_l (a : Close l r f g) (he : (h - p) l = (f - g) l) : Close l r h p := by
  unfold Close; rw [he]; exact a

lemma symm (a : Close l r f g) : Close l r g f := by
  intro x hx
  exact um_symm (a x hx)

lemma trans (a : Close l r f g) (b : Close l r g h) : Close l r f h := by
  intro x hx
  exact um_trans (a x hx) (b x hx)

lemma smul (a : Close l r f g) (c : 𝓒) : Close l (‖c‖ * r) (c • f) (c • g) := by
  intro x hx
  rw [← smul_sub, Pack.smul_apply, TrigonometricField.smul_apply, norm_smul, mul_left_comm _ ‖c‖]
  exact mul_le_mul_of_nonneg_left (a x hx) (norm_nonneg _)

lemma norm (a : Close l r f g) (hr : 0 ≤ r) : ‖f l - g l‖ ≤ r :=
  TrigonometricField.norm_le fun x hx => (a x hx).trans
    (mul_le_of_le_one_left hr ((tWeight _).eval_le _))

lemma line : Close l r f g ↔
    ∀ t ∈ timeTile.dom, ∀ z, ‖(f - g) l (t, z)‖ ≤ (rampWeight t).eval l * r :=
  ⟨fun h _ ht _ => h _ (slab_mem.mpr ht),
   fun h x hx => h _ (slab_mem.mp hx) x.2⟩

lemma red_iff (hl : l.isK) (hf : Macro w f) (hg : Macro w g) :
    Close l r (red f) (red g) ↔ Close l r f g := by
  rw [line, line, ← ContinuousLinearMap.map_sub]
  exact forall_congr' fun _ => forall_congr' fun ht =>
    (hf.sub hg).z.red_line (nonzero_κ w hl.not_low) ht _

lemma imp_iff (hl : l.isK) (hf : Macro w f) (hg : Macro w g) :
    Close l r (impOp f) (impOp g) ↔ Close l r f g := by
  rw [line, line, ← ContinuousLinearMap.map_sub]
  exact forall_congr' fun _ => forall_congr' fun ht =>
    impOp_line (hf.sub hg).wide.z hl ht _

end Close

def car (l : Label) : 𝓒 := cI * Label.ω l

lemma norm_car {l} (hl : Label.isK l) : ‖car l‖ = ‖K‖ := by
  rw [car, norm_mul, norm_cI, norm_algebraMap', hl.norm_ω, one_mul]

lemma linearErr_pos : 0 < linearErr := by tfast

lemma cv_close {w : Width} {f : Skt} (hl : l.isK)
    (hs : Macro w f) (hf : WOver f tWeight univ njCost) :
    Close l linearErr (-cv f) (car l • f) := by
  apply Close.trans (g := -dt f)
  · intro x hx
    rw [cv, show ∀ a b : Skt, -(a + b) - -a = -b from fun a b => by abel]
    have h := ((hf.dz hs.wide.z).smul U).neg x hx trivial l
    rw [Cost.eval_k _ hl] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by tfast) ((tWeight _).nonneg_eval _))
  · apply Close.symm
    intro x hx
    rw [sub_neg_eq_add, add_comm]
    have h := hf.dt_add hs.wide.t hx trivial l
    rw [Cost.eval_k _ hl, mul_left_comm] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by tfast) ((tWeight _).nonneg_eval _))

lemma Raw.dip_car [Vacuum] [ExteriorPotential.API] [ExteriorPotential.WSharpAPI]
    (h : Raw μ w s) (hl : l.isK) :
    Close l linearErr s.dip (car l • flat s) :=
  (Close.over (by rw [sub_neg_eq_add]; exact h.linearize) l).trans
    (cv_close hl h.flatMacro h.flat_bound)

/-!
## Undoing interior potential on a K packet

The impedance normalizer multiplied by the flat potential amounts to
`K / ω²` times twice reduction. Indeed the interior DtN is undone by
the Neumann solver; and our affine approximation to normalized DtN
is accurate to essentially three inverse powers of K throughout the
spectral window of the label.
-/

section
open Label

def redSig (l : Label) (ξ : 𝓡) : 𝓒 :=
  if m l = 0 then (cr l)⁻¹ * (cI * ξ) else 1

def flatSig [ExRad] (l : Label) (ξ : 𝓡) : 𝓒 :=
  ((cr l)⁻¹) ^ 2 * Flat.wall .inner ExRad.R ExteriorPotential.Λ (m l) ξ

def factor (l : Label) := K / ω l ^ 2

variable {t ξ : 𝓡} {p : Skt}

lemma cut (hb : ‖ξ - k l‖ ≤ 1) : ccut ExteriorPotential.Λ ξ = 1 := by
  apply ccut_eq_one_of_lt (cpowN_pos _)
  rw [← sub_add_cancel ξ (k l)]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt (max_lt
    (hb.trans_lt (by tfast)) ((norm_k_le _).trans_lt (by tfast)))

lemma dtn [ExRad] (hb : ‖ξ - k l‖ ≤ 1) :
    (Flat.imp (m l) ξ : 𝓒) * flatSig l ξ = redSig l ξ ^ 2 := by
  rw [flatSig, Flat.wall, cut hb, one_mul, mul_left_comm,
    ← map_mul, Flat.imp_mul_wallSym, redSig]
  split
  · rw [map_neg, map_pow, mul_pow, mul_pow, cI_sq, neg_one_mul]
  · next hm =>
      have h : cr l = 1 := by simp [cr, hm]
      rw [h, map_one, inv_one, one_pow, one_mul]

open Spin

lemma red_spec (hp : Macro .wide p) (hl : l.isK) (ht : t ∈ timeTile.dom) :
    sProbe t l ξ (red p) = redSig l ξ * sProbe t l ξ p := by
  rw [sProbe_apply, red_apply, redSig, sProbe_apply]
  split
  · rw [mul_assoc, map_smul, probe_dz ht _ _ (hp.kTest hl ht)]
    rfl
  · rw [one_mul]

lemma flat_spec [Vacuum] [ExRad] [ExteriorPotential.MulAPI]
    (ht : t ∈ timeTile.dom) (h : Test (fun z => p l (t, z))) :
    cft (fun z => ExteriorPotential.flatPot .inner p l (t, z)) ξ =
      flatSig l ξ * cft (fun z => p l (t, z)) ξ := by
  have hw := Flat.test_wall ExteriorPotential.good .inner (m l)
  have he : (fun z => ExteriorPotential.flatPot .inner p l (t, z)) =
      ((cr l)⁻¹) ^ 2 • cmul (Flat.wall .inner ExRad.R ExteriorPotential.Λ (m l))
        (fun z => p l (t, z)) :=
    funext (ExteriorPotential.flatPot_apply .inner p l ht)
  rw [he, cft_smul (hw.cmul h).whole, cft_cmul hw h.whole, Pi.smul_apply, smul_eq_mul,
    Pi.mul_apply, ← mul_assoc]
  rfl

def DtError (l : Label) (ξ : 𝓡) :=
  impA l ξ - factor l * Flat.imp (m l) ξ

lemma dt_error (hl : l.isK) (hb : ‖ξ - k l‖ ≤ 1) :
    ‖DtError l ξ‖ ≤ ‖D‖ / ‖K‖ ^ 3 := by
  have hx := um_trans (hb.trans (show 1 ≤ ‖D‖ by tfast)) (norm_k_sub_ω_le l)
  exact impA_approx hl hx (Flat.imp_high _ _)

variable [Vacuum] [ExRad] [ExteriorPotential.MulAPI]

lemma undo_flat (hl : l.isK) (ht : t ∈ timeTile.dom)
    {f : Skt} (he : p = ExteriorPotential.flatPot .inner f)
    (hp : Macro .wide p) (hf : Macro .wide f)
    {M : ℝ} (hm : ∀ z, ‖p l (t, z)‖ ≤ M) (z) :
    ‖(impOp p - factor l • red (red f)) l (t, z)‖ ≤
      ‖D‖ / ‖K‖ ^ 3 * (‖B‖ / ‖K‖ * M) := by
  apply probe_inv (((macro_impOp hp).sub (hf.red.red.smul _)).kTest hl ht) l ht _ z
  intro ξ hb
  have P := hp.kTest hl ht
  have F := hf.kTest hl ht
  have hξ : sProbe t l ξ p = flatSig l ξ * sProbe t l ξ f := by
    rw [sProbe_apply, probe_eq ht _ _ P, sProbe_apply, probe_eq ht _ _ F, he,
      flat_spec ht F.test, mul_left_comm]
  have hr : sProbe t l ξ (red (red f)) = (Flat.imp (m l) ξ : 𝓒) * sProbe t l ξ p := by
    rw [red_spec hf.red hl ht, red_spec hf hl ht, hξ, ← mul_assoc, ← sq, ← dtn hb, mul_assoc]
  rw [← sProbe_apply, map_sub, probe_imp hp hl ht, LinearMapClass.map_smul_of_tower, hr,
    Algebra.smul_def, ← mul_assoc, ← sub_mul, ← map_mul, ← map_sub, norm_mul, norm_algebraMap',
    sProbe_apply, probe_eq ht _ _ P, norm_mul, norm_wave, one_mul]
  exact mul_le_mul (dt_error hl hb) (P.bound hm _) (norm_nonneg _) (by positivity)

end

/-! ## Assembly on K -/

def pivot (l : Label) : 𝓒 := car l * factor l

lemma norm_pivot (hl : l.isK) : ‖pivot l‖ = 1 := by
  rw [pivot, factor, norm_mul, norm_car hl, norm_algebraMap',
    norm_div, norm_pow, hl.norm_ω, ← mul_div_assoc, ← sq]
  exact div_self (show 0 < ‖K‖ ^ 2 by tfast).ne'

lemma pivot_car (hl : l.isK) : pivot l * car l = -(K : 𝓒) := by
  have hω : (Label.ω l : 𝓒) ≠ 0 := by
    apply norm_pos_iff.mp
    rw [norm_algebraMap', hl.norm_ω]
    tfast
  rw [pivot, factor, mul_right_comm, ← sq, car, map_div₀, map_pow, mul_pow,
    cI_sq, neg_one_mul, neg_mul, mul_div_cancel₀ _ (pow_ne_zero 2 hω)]

variable [Vacuum] [ExteriorPotential.API]
  [ExteriorPotential.WSharpAPI] [ExRad] [ExteriorPotential.MulAPI]
abbrev undoErr := ‖D‖ / ‖K‖ ^ 3 * (‖B‖ / ‖K‖ * njCost.k)

lemma Raw.undo (h : Raw μ w s) (hl : l.isK) :
    Close l undoErr (impOp (flat s)) (factor l • red (red s.iF)) := by
  rw [Close.line]
  intro t ht z
  let W := (rampWeight t).eval l
  have hm z' : ‖flat s l (t, z')‖ ≤ W * njCost.k := by
    rw [← Cost.eval_k _ hl]
    exact h.flat_bound _ (slab_mem.mpr ht) trivial l
  exact (undo_flat hl ht rfl h.flatMacro.wide h.iF.good.macro.wide hm z).trans_eq
    (by rw [mul_left_comm _ W, mul_left_comm _ W])

lemma Raw.imp_dip (h : Raw μ w s) (hl : l.isK) :
    Close l linearErr (impOp s.dip) (pivot l • red (red s.iF)) := by
  have a := (Close.imp_iff hl h.dip_good.macro
    (h.flatMacro.csmul (car l))).mpr (h.dip_car hl)
  rw [ContinuousLinearMap.map_smul] at a
  rw [pivot, mul_smul, algebraMap_smul]
  exact a.trans (((h.undo hl).smul _).mono (by rw [norm_car hl]; tfast))

end BoreBounds

namespace State.Core

variable [Elastic] [DirectMap] [CoreLaw] (h : s.Core μ w)
include h

lemma kin_car (hl : l.isK) :
    Close l linearErr (red s.iF) (car l • s.N) := by
  have hk : Close l (Real.exp (-20)) (red s.iF) (cv s.diY) :=
    fun _ hx => h.kin_high_pt _ hl.not_low hx
  refine (hk.mono (by tfast)).trans (Close.trans ?_
    (cv_close hl h.raw.N.good.macro h.raw.N.bound))
  refine Close.over ?_ _
  rw [diY, cv_sub, sub_neg_eq_add, sub_add_cancel]
  have hf := h.raw.inp.feed
  exact (cv_rough hf.good.iY.macro hf.bounds.iY (Real.exp_pos _).le).mono (by cost_le)

lemma kin_pivot (hl : l.isK) :
    Close l linearErr (pivot l • red (red s.iF)) (-(K • red s.N)) := by
  have h' := ((Close.red_iff hl h.raw.iF.good.macro.red
    (h.raw.N.good.macro.csmul (car l))).mpr (h.kin_car hl)).smul (pivot l)
  rwa [norm_pivot hl, one_mul, ContinuousLinearMap.map_smul, smul_smul,
    pivot_car hl, neg_smul, algebraMap_smul] at h'

variable [Vacuum] [ExteriorPotential.API]
  [ExteriorPotential.WSharpAPI] [ExRad] [ExteriorPotential.MulAPI]
lemma psi_close (hl : l.isK) :
    Close l linearErr (s.psi) (impOp s.Pk + K • kp s.N) := by
  have hp : Macro w s.Pk := h.raw.inp.Pk.macro
  refine (Close.red_iff hl h.raw.edge.psi_good.macro
    ((macro_impOp hp).add (h.raw.N.good.macro.kp.smul _))).mp ?_
  rw [h.raw.edge.red_psi, mismatch_eq, lsub, ladd, red_impOp,
    LinearMapClass.map_smul_of_tower, red_kp]
  apply ((h.raw.imp_dip hl).trans (h.kin_pivot hl)).symm.congr_l
  rw [sub_add_eq_sub_sub, sub_right_comm _ (impOp (kp s.dip)), sub_self]
  simp only [zero_sub, Pack.sub_apply, Pack.neg_apply, Pack.smul_apply, impOp_coeff,
    kp_apply, ite_eq_left hl]
  rw [sub_eq_add_neg, add_comm, ← sub_eq_add_neg]

lemma psi_approx : WOver (s.psi - (impOp s.Pk + K • kp s.N))
    tWeight univ (.const linearErr) := by
  intro x hx _ l
  rw [Cost.eval_const]
  by_cases hl : l.isK
  · exact h.psi_close hl x hx
  · rw [Pack.sub_apply, kp_off (State.kp_psi _) hl, Pack.add_apply,
      kp_off (impOp_kp _) hl, Pack.smul_apply, kp_off (kp_kp _) hl, smul_zero,
      zero_add, sub_self, TrigonometricField.zero_apply, norm_zero]
    exact mul_nonneg ((tWeight _).nonneg_eval _) linearErr_pos.le

end State.Core

/-!
## Plate geometry

On K packets, after pressure matching, axial velocity tracks prescribed
pressure and inner displacement is it divided by wavenumber (absolute
value).
-/

namespace BoreBounds

abbrev highErr := ‖A‖ * Real.exp (-0.1)

private lemma normK {f : Skt} {c} (h : WOver f tWeight univ c) {l} (hl : Label.isK l) :
    ‖f l‖ ≤ c.k := by
  exact TrigonometricField.norm_le fun x hx => (h.plain x hx trivial).k hl

/-! ### Velocity -/

lemma κ_sub_time (l) : ‖cI * Width.wide.κ l - car l‖ ≤ ‖D‖ := by
  rw [car, ← mul_sub, norm_mul, norm_cI, one_mul, ← map_sub, norm_algebraMap']
  exact Width.wide.norm_κ_sub_ω l

lemma dz_car {f : Skt} (hs : Macro .wide f) (hf : ‖f l‖ ≤ njCost.k) :
    ‖dz f l - car l • f l‖ ≤ highErr := by
  apply um_trans (y := (cI * Width.wide.κ l) • f l)
  · have h := (hs.z l).norm_dz_sub
    rw [Width.zMax, one_mul] at h
    exact h.trans (hf.trans (by tfast))
  · rw [← sub_smul, norm_smul]
    exact (mul_le_mul (κ_sub_time l) hf (norm_nonneg _) (norm_nonneg _)).trans (by tfast)

namespace Raw
variable [Vacuum] [ExteriorPotential.WSharpAPI] (h : Raw μ w s)
include h

lemma flat_angle (l : Label) (hl : l.isK) :
    ‖ExteriorPotential.flatVel .inner s.iF .a l‖ ≤ ‖A‖ * Real.exp (-0.13) :=
  (normK h.flat_bound.da hl).trans (by tfast)

lemma flat_axial [ExteriorPotential.API] {M : ℝ}
    (hm : ‖s.mismatch‖ ≤ M) (hM : highErr ≤ M)
    (l : Label) (hl : l.isK) :
    ‖ExteriorPotential.flatVel .inner s.iF .z l - s.Pk l‖ ≤ M := by
  have hs := h.flatMacro.wide
  have hp : Macro .wide s.Pk := h.inp.Pk.macro.wide
  change ‖(gz (flat s) - s.Pk) l‖ ≤ _
  rw [← (hs.gz.sub hp).z.norm_red_coeff hl.not_low, lsub, red_gz, Pack.sub_apply]
  apply um_trans (y := s.dip l)
  · refine le_trans (um_trans (dz_car hs (normK h.flat_bound hl)) ?_) hM
    exact ((h.dip_car hl).symm.norm linearErr_pos.le).trans (by tfast)
  · rw [norm_sub_rev]
    have ht := (s.mismatch.norm_apply_le l).trans hm
    rwa [mismatch_eq, Pack.sub_apply, kp_apply, ite_eq_left hl] at ht

end Raw

/-! ### Area -/

namespace Raw

variable (h : Raw μ w s)
include h

lemma heightFeed (hl : l.isK) : ‖K • (s.iY l + s.N l)‖ ≤ highErr := by
  classical
  rw [State.iY, State.diY, Pack.add_apply, Pack.smul_apply,
    Pack.one_apply, ite_eq_right hl.ne_zero.symm,
    smul_zero, zero_add, Pack.sub_apply, sub_add_cancel, norm_smul]
  exact (mul_le_mul_of_nonneg_left (normK h.inp.feed.bounds.iY hl)
    (norm_nonneg _)).trans (by tfast)

lemma heightPk (hl : l.isK) :
    ‖impOp s.Pk l - (absFreq l)⁻¹ • s.Pk l‖ ≤ highErr := by
  rw [inv_absFreq]
  exact (impOp_approx h.inp.Pk.macro.z hl).trans
    ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (normK h.inp.pk_le hl)
      (norm_nonneg _)) (norm_nonneg _)).trans (by tfast))

lemma height (hl : l.isK) {M} (hM : highErr ≤ M)
    (h' : ‖impOp s.Pk l + K • s.N l‖ ≤ M) :
    ‖(absFreq l * K) • s.iY l - s.Pk l‖ ≤ M := by
  have hs := um_sub
    (um_add ((h.heightFeed hl).trans hM) ((h.heightPk hl).trans hM)) h'
  rw [smul_add] at hs
  rw [mul_smul]
  conv_lhs => rhs; rhs; rw [← smul_inv_smul₀ (absFreq_ne_zero hl) (s.Pk l)]
  rw [← smul_sub, norm_smul, norm_absFreq hl, one_mul]
  refine le_trans (le_of_eq (congrArg norm ?_)) hs
  abel

end Raw
end BoreBounds

variable [Elastic] [DirectMap] [CoreLaw]
variable [Vacuum] [ExteriorPotential.API]
  [ExteriorPotential.WSharpAPI] [ExRad] [ExteriorPotential.MulAPI]
lemma State.Core.high (h : s.Core μ w) {M}
    (hm : ‖s.mismatch‖ ≤ M) (hM : highErr ≤ M) : High s M where
  yK l hl := by
    rw [← absFreq_eq]
    refine h.raw.height hl hM ?_
    have hp := (h.psi_close hl).symm.norm linearErr_pos.le
    rw [Pack.add_apply, Pack.smul_apply, kp_apply, ite_eq_left hl] at hp
    refine um_pass (hp.trans ((show _ ≤ highErr by tfast).trans hM)) ?_
    exact (s.psi.norm_apply_le l).trans (by rwa [h.raw.edge.norm_psi])
  vxK := h.raw.flat_axial hm hM
  vaK := h.raw.flat_angle

end HarmonicTransfer.ElasticDrive

/-! ## Conclusion -/

namespace HarmonicTransfer.ElasticDrive

open Analysis.AsymptoticField Packet Frozen
open BoreBounds
open scoped FastPack

public theorem buildPsi :
    WStep (ExteriorPotential.API ExteriorPotential.WSharpAPI ExteriorPotential.MulAPI CoreLaw)
      (: BoreAfter) := by
  filter_upwards with _
  intros
  exact {
    rig := fun μ w => (Asymptotic.RigOn.pmap (rig_rawK w) impOp).comp
      (State.rig_mismatch fun _ hs => (State.Core.raw hs).edge.valid)
      (fun _ hs => (State.Core.raw hs).edge.mismatch.good.macro)
    good := fun hs => hs.raw.edge.psi_good
    approx := fun hs => hs.psi_approx
    norm := fun hs => hs.raw.edge.norm_psi.symm
    pitch_zero := fun hs =>
      pitch_zero_impOp hs.raw.edge.mismatch.good.rawK.macro.wide.z (kp_rawK _)
    kin := fun hs => hs.kin
    y_low := fun hs => hs.y_low
    f_low := fun hs => hs.f_low
    kin_high := fun hs => hs.kin_high
    low := fun hs => hs.low
    high := fun hs _ h hM => hs.high h hM
  }

end HarmonicTransfer.ElasticDrive

end

end OAI.MathematicalPhysics.NavierStokes
