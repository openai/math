module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Macro
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Hold
public import OAI.Analysis.AsymptoticField.Integral
public import OAI.Analysis.AsymptoticField.Tropical.NormRules
import OAI.Analysis.VectorCalculus.RayIntegrals

/-!
# Retarded axial sweeps

Paper II (especially A15; the packet sweeps used on detuned streams).

`InverseSweeps.op d` solves
`∂t u + d ∂z u = f`
by retarded integration. Here the speed `d` is a stationary rate plus,
optionally, the rectified slow-lane plate drift. We only use the inverse
equation on sources vanishing at early times; we extend the operator to the
whole space for convenience. It acts label by label via `InverseSweeps.fld d`.

This file presents our operators and results.

* Stationary rate (`Flat`): raw bounds and ray identity. See
  `Ray` for `Flat.law` and `Flat.formula`.
* Detuned positive speed plus drift (`OK`): symbol and differentiated
  bounds (without the big sweeping cost). See `Zero` for `OK.law`.

Also, we get started on the proofs: algebra of transport, geometry of rays
and axial shifts.
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.InverseSweeps

open Analysis.AsymptoticField Set Filter Topology
open scoped FastPack

variable [Scale] {X : Type} {X₀ : ℕ → Type} [Model X X₀]
  [NormedAddCommGroup X] [NormedSpace 𝓡 X] {b : Tile X}

section
variable [Frame X]

/-! ## Speeds -/

/-- Stationary axial speed (can depend on parameters). -/
structure Flat (p : TrigonometricField b) : Prop where
  real : star p = p
  dt : TrigonometricField.dt p = 0
  dz : TrigonometricField.dz p = 0
  small : ∀ v ∈ b.cap, ‖TrigonometricField.pd v p‖ < (‖emissionTimescale‖ * ‖K‖)⁻¹

/-- Detuned positive speed. -/
structure Speed (p : TrigonometricField b) : Prop extends Flat p where
  nonneg : ∀ x ∈ b.dom, 0 ≤ cre (p x)
  away : ∀ x ∈ b.dom, cre (p x) ∉ Icc (3 / 4) (9 / 4)
  lower : ∀ x ∈ b.dom, ‖U‖ ≤ ‖p x‖

/-- Allowed rectified plate drift (possibly zero). -/
structure Drift (j : TrigonometricField b) : Prop where
  real : star j = j
  nonneg : ∀ x ∈ b.dom, 0 ≤ cre (j x)
  pre : j.Silent
  bound : ‖j‖ ≤ ‖U‖ * ‖kd‖
  support : ∀ x ∈ b.dom, ‖B‖ < ‖Frame.z x‖ → j x = 0
  small : ∀ v ∈ b.cap, ‖TrigonometricField.pd v j‖ < (‖emissionTimescale‖ * ‖K‖)⁻¹
  t : TrigonometricField.Rate Frame.et (fun _ => ‖emissionTimescale‖⁻¹) j
  zL : TrigonometricField.Rate Frame.ez (fun _ => ‖L‖⁻¹) j
  dt_plate : ∀ x ∈ b.dom, ¬Era (Frame.t x) → TrigonometricField.dt j x = 0

/-- Full axial speed `d`, corresponding to stationary speed `p`. -/
structure OK (p d : TrigonometricField b) : Prop extends Speed p where
  drift : Drift (d - p)

open TrigonometricField in
lemma Drift.zero : Drift (0 : TrigonometricField b) where
  real := star_zero _
  nonneg _ _ := by rw [TrigonometricField.zero_apply, map_zero]
  pre := Silent.zero
  bound := by trop []
  support _ _ _ := rfl
  small _ _ := by rw [map_zero]; trop []
  t := .zero
  zL := .zero
  dt_plate _ _ _ := by rw [map_zero, TrigonometricField.zero_apply]

open TrigonometricField in
lemma speed_U : Speed (const U : TrigonometricField b) where
  real := TrigonometricField.ext fun _ _ => by simp
  dt := pd_const ..
  dz := pd_const ..
  small _ _ := by rw [pd_const]; trop []
  nonneg _ _ := by simpa using (cpowN_pos Ex.U).le
  away _ _ := by
    have he : cre (U : 𝓒) = U := by simp
    rw [const_apply, he]
    intro h
    have hn := norm_mono (by norm_num) h.1
    have hh : ‖U‖ < ‖(3 : 𝓡) / 4‖ := by trop []
    exact hh.not_ge hn
  lower _ _ := by rw [const_apply, norm_algebraMap']

theorem Speed.static {p : TrigonometricField b} (h : Speed p) : OK p p :=
  ⟨h, by rw [sub_self]; exact Drift.zero⟩

theorem Speed.make {p j : TrigonometricField b} (h : Speed p) (hj : Drift j) : OK p (p + j) :=
  ⟨h, by simpa using hj⟩

/-! ## Sweeping operators -/

/-- Besides silence (zero near the start), we use a slightly weaker
vanishing condition. It's more easily preserved through approximation
as we can cut off at a fixed early time. -/
def Still (f : TrigonometricField b) : Prop := ∀ x ∈ b.dom, Plain (Frame.t x) → f x = 0

lemma _root_.OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TrigonometricField.Silent.still
    {f : TrigonometricField b} (hf : f.Silent) : Still f :=
  fun _ hx h => hf _ hx h.early

/-- Material derivative on fields. -/
def adv (d : TrigonometricField b) : TrigonometricField b →L[𝓒] TrigonometricField b :=
  TrigonometricField.dt + (ContinuousLinearMap.mul 𝓒 _ d).comp TrigonometricField.dz

/-- Two-sided inverse property. -/
structure Solves (d : TrigonometricField b)
    (L : TrigonometricField b →L[𝓒] TrigonometricField b) : Prop where
  norm (f) : ‖L f‖ ≤ ‖emissionTimescale‖ * ‖f‖
  star_eq (f) : star (L f) = L (star f)
  still {f} : Still f → Still (L f)
  pre {f} : f.Silent → (L f).Silent
  adv_apply {f} : Still f → adv d (L f) = f
  adv_left {f} : Still f → L (adv d f) = f

open Classical in
/-- Fix an inverse; its values on still inputs are unique. -/
def fld (d : TrigonometricField b) : TrigonometricField b →L[𝓒] TrigonometricField b :=
  if h : ∃ L, Solves d L then h.choose else 0

/-- Sweep each coefficient. -/
def op (d : TrigonometricField b) : Packet b →L[𝓒] Packet b := Pack.map (fld d)

@[simp] lemma op_apply (d : TrigonometricField b) (f : Packet b) (i) : op d f i = fld d (f i) := rfl

lemma da_op (d : TrigonometricField b) (f : Packet b) : Packet.da (op d f) = op d (Packet.da f) :=
  Packet.da_map (fld d) f

lemma op_part (d : TrigonometricField b) (p : Label → Prop) (f : Packet b) :
    op d (f.part p) = (op d f).part p :=
  Pack.map_part ..

/-! ## Statements of the main results -/

/-- Basic specification, available with flat or drifted speed. -/
structure Law (d : TrigonometricField b) : Prop where
  solves : Solves d (fld d)
  norm (f) : ‖op d f‖ ≤ ‖emissionTimescale‖ * ‖f‖
  star_eq (f) : star (op d f) = op d (star f)
  silent {f} : Packet.Silent f → (op d f).Silent
  right {f} : Packet.Silent f →
    Packet.dt (op d f) + Pack.single 0 d * Packet.dz (op d f) = f
  left {f} : Packet.Silent f →
    op d (Packet.dt f + Pack.single 0 d * Packet.dz f) = f
  dz_bound {f} : Packet.Silent f → ‖Packet.dz (op d f)‖ ≤ ‖emissionTimescale‖ * ‖Packet.dz f‖
  mul {f} (a : TrigonometricField b) : TrigonometricField.dt a =
    0 → TrigonometricField.dz a = 0 → Packet.Silent f →
    op d (Pack.single 0 a * f) = Pack.single 0 a * op d f

open HarmonicTransfer.Frame in
/-- Ray through `x`, parametrized by time. -/
def ray (p : TrigonometricField b) (x : X) (s : 𝓡) : X :=
  x + (s - t x) • et + ((s - t x) * cre (p x)) • ez

/-- Additional properties at stationary speed. -/
structure FlatLaw (p : TrigonometricField b) : Prop extends Law p where
  dz {f} : Packet.Silent f → Packet.dz (op p f) = op p (Packet.dz f)
  ray_bound {f} (hf : Still f) {x} (hx : x ∈ b.dom) (hp : 1 ≤ ‖p x‖)
      {M : ℝ} (hM : 0 ≤ M)
      (h : ∀ s ∈ Icc Time.start (Frame.t x),
        min ‖emissionTimescale‖ ‖Frame.z (ray p x s)‖ * ‖f (ray p x s)‖ ≤ M) :
    ‖fld p f x‖ ≤ M

/-- Sharp sweep properties for pure packets. -/
structure OKLaw (p d : TrigonometricField b) : Prop extends Law d where
  good {f} : Packet.Good .narrow f → (op d f).Good .narrow

  pdz {f} : Packet.Macro .narrow f → Packet.Silent f →
    ‖Pack.single 0 p * Packet.dz (op d f)‖ ≤ (‖emissionTimescale‖ * ‖sig‖) * ‖f‖
  pda {f} : Packet.Macro .narrow f → Packet.Silent f →
    ‖Pack.single 0 p * Packet.da (op d f)‖ ≤ (‖emissionTimescale‖ * ‖sig‖) * ‖f‖

  high {f} : Packet.Macro .narrow f → Packet.Silent f → (∀ i, Label.low i → f i = 0) →
    ‖op d f‖ ≤ ‖f‖
  high_dz {f} : Packet.Macro .narrow f → Packet.Silent f → (∀ i, Label.low i → f i = 0) →
    ‖Packet.dz (op d f)‖ ≤ ‖f‖

end

open HarmonicTransfer.Frame TrigonometricField

variable {f g : TrigonometricField b} {x : X} {s : 𝓡}

/-! ## Elementary relations -/

lemma norm_cre_eq (h : star f = f) (x : X) : ‖cre (f x)‖ = ‖f x‖ := by
  rw [← norm_algebraMap' 𝓒, ofReal_cre_apply h]

lemma pd_real (h : star f = f) (v : X) : star (pd v f) = pd v f := by rw [← pd_star, h]

variable [Frame X] {p d : TrigonometricField b}

theorem adv_eq (d f : TrigonometricField b) : adv d f = dt f + d * dz f := rfl

theorem adv_mul (d f g : TrigonometricField b) :
    adv d (f * g) = adv d f * g + f * adv d g := by
  simp only [adv_eq, dt, dz, pd_mul, mul_add, add_mul]
  rw [add_add_add_comm, ← mul_assoc, mul_left_comm d f]

theorem adv_pd (d : TrigonometricField b) (v : X) (f : TrigonometricField b) :
    adv d (pd v f) = pd v (adv d f) - pd v d * dz f := by
  rw [adv_eq, adv_eq, map_add, pd_mul, pd_comm et v, pd_comm ez v, add_sub_assoc,
    add_sub_cancel_left]

namespace Still

lemma zero : Still (0 : TrigonometricField b) := fun _ _ _ => rfl

private lemma off (hf : Still f) : ZeroOn {x | Plain (t x)} f := hf

lemma add (hf : Still f) (hg : Still g) : Still (f + g) := hf.off.add hg

lemma sub (hf : Still f) (hg : Still g) : Still (f - g) := hf.off.sub hg

lemma mul (hf : Still f) (g : TrigonometricField b) : Still (g * f) := hf.off.mul_left g

lemma pd (hf : Still f) (v : X) : Still (pd v f) :=
  hf.off.pd (isOpen_Iio.preimage t.continuous) _

lemma pdn (hf : Still f) (v : X) (n : ℕ) : Still (pdn v n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [pdn_succ']; exact ih.pd v

lemma adv (hf : Still f) (d : TrigonometricField b) : Still (adv d f) :=
  (hf.pd et).add ((hf.pd ez).mul d)

end Still

namespace Solves

variable {L : TrigonometricField b →L[𝓒] TrigonometricField b} (h : Solves d L)
include h

theorem fld : Solves d (fld d) := by
  have ex : ∃ L, Solves d L := ⟨L, h⟩
  rw [InverseSweeps.fld, dite_eq_left ex]
  exact ex.choose_spec

theorem eq_of (hg : Still g) (he : adv d g = f) : L f = g := he ▸ h.adv_left hg

theorem bound (hg : Still g) : ‖g‖ ≤ ‖emissionTimescale‖ * ‖adv d g‖ :=
  (congrArg Norm.norm (h.adv_left hg).symm).trans_le (h.norm _)

theorem pd_apply (v : X) (hf : Still f) : pd v (L f) = L (pd v f - pd v d * dz (L f)) := by
  refine (h.eq_of ((h.still hf).pd v) ?_).symm
  rw [adv_pd, h.adv_apply hf]

theorem pd_comm {v : X} (hd : pd v d = 0) (hf : Still f) : pd v (L f) = L (pd v f) := by
  rw [h.pd_apply v hf, hd, zero_mul, sub_zero]

theorem dz_bound (hd : ‖emissionTimescale‖ * ‖dz d‖ < 1) (hf : Still f) :
    ‖dz (L f)‖ ≤ ‖emissionTimescale‖ * ‖dz f‖ := by
  have hb := h.bound ((h.still hf).pd ez)
  rw [adv_pd, h.adv_apply hf] at hb
  trop [hd, hb]

theorem mul (hg : adv d g = 0) (hf : Still f) : L (g * f) = g * L f := by
  apply h.eq_of ((h.still hf).mul g)
  rw [adv_mul, hg, zero_mul, zero_add, h.adv_apply hf]

end Solves

lemma Solves.law (h : Solves d (InverseSweeps.fld d))
    (hd : ‖emissionTimescale‖ * ‖dz d‖ < 1) : Law d where
  solves := h
  norm f := Pack.norm_le fun i =>
    (h.norm _).trans (mul_le_mul_of_nonneg_left (f.norm_apply_le i) (norm_nonneg _))
  star_eq f := by
    refine Pack.ext fun i => ?_
    rw [Pack.star_apply, op_apply, op_apply, Pack.star_apply, h.star_eq]
  silent hf i := h.pre (hf i)
  right hf := by
    refine Pack.ext fun i => ?_
    rw [Pack.add_apply, Pack.single_mul_apply, sub_zero]
    exact h.adv_apply (hf i).still
  left hf := by
    refine Pack.ext fun i => ?_
    rw [op_apply, Pack.add_apply, Pack.single_mul_apply, sub_zero]
    exact h.adv_left (hf i).still
  dz_bound {f} hf := Pack.norm_le fun i =>
    (h.dz_bound hd (hf i).still).trans
      (mul_le_mul_of_nonneg_left ((Packet.dz f).norm_apply_le i) (norm_nonneg _))
  mul a ht hz hf := by
    refine Pack.ext fun i => ?_
    rw [op_apply, Pack.single_mul_apply, Pack.single_mul_apply, sub_zero]
    exact h.mul (by rw [adv_eq, ht, hz, mul_zero, add_zero]) (hf i).still

/-! ## Rays -/

@[simp]
lemma t_ray (p : TrigonometricField b) (x : X) (s) : t (ray p x s) = s := by simp [ray]

lemma z_ray (p : TrigonometricField b) (x : X) (s) :
    z (ray p x s) = z x + (s - t x) * cre (p x) := by simp [ray]

@[simp]
lemma ray_self (p : TrigonometricField b) (x : X) : ray p x (t x) = x := by simp [ray]

omit [Frame X] in
lemma line_bound (f : TrigonometricField b) (x v : X) {a b' : 𝓡}
    (h : ∀ s ∈ uIcc a b', x + s • v ∈ b.dom) :
    ‖f (x + b' • v) - f (x + a • v)‖ ≤ ‖b' - a‖ * ‖pd v f‖ := by
  let := b.model
  have hn : NearlyInternalOn (fun s => f (x + s • v)) (uIcc a b') :=
    f.reg.ni.comp (by fun_prop) (fun _ hs => h _ hs)
  exact hn.norm_sub_le'
    (fun s hs => (f.along (hasDerivAt_add_smul s x v) (h s hs)).hasDerivWithinAt)
    (fun _ _ => norm_apply_le _ _)

omit [Frame X] in
private lemma line_constant {v : X} (hd : pd v f = 0)
    (h : ∀ r ∈ uIcc 0 s, x + r • v ∈ b.dom) :
    f (x + s • v) = f x := by
  simpa [hd, sub_eq_zero] using line_bound f x v h

variable [Panel b]

lemma ray_mem (p : TrigonometricField b) (hx : x ∈ b.dom)
    (hs : s ∈ timeTile.dom) : ray p x s ∈ b.dom :=
  Panel.step_ez_mem (Panel.setT_dom hx hs) _

lemma Flat.add_et (hp : Flat p) (hx : x ∈ b.dom) (hs : x + s • et ∈ b.dom) :
    p (x + s • et) = p x := by
  have h₀ : t x + 0 ∈ timeTile.dom := by simpa using Panel.t_dom hx
  have h₁ : t x + s ∈ timeTile.dom := by simpa using Panel.t_dom hs
  have hm : Monotone (t x + ·) := fun _ _ h => add_le_add le_rfl h
  exact line_constant hp.dt fun _ hr =>
    Panel.step_et_mem hx (Time.ordConnected.uIcc_subset h₀ h₁ (hm.mapsTo_uIcc hr))

lemma Flat.add_ez (hp : Flat p) (hx : x ∈ b.dom) (s : 𝓡) : p (x + s • ez) = p x :=
  line_constant hp.dz fun r _ => Panel.step_ez_mem hx r

lemma Flat.on_ray (hp : Flat p) (hx : x ∈ b.dom) (hs : s ∈ timeTile.dom) :
    p (ray p x s) = p x := by
  have hx' : x + (s - t x) • et ∈ b.dom := Panel.setT_dom hx hs
  exact (hp.add_ez hx' _).trans (hp.add_et hx hx')

lemma Flat.ray_ray (hp : Flat p) (hx : x ∈ b.dom) (hs : s ∈ timeTile.dom) (r) :
    ray p (ray p x s) r = ray p x r := by
  rw [ray, hp.on_ray hx hs, t_ray, ray, ray, add_right_comm _ (_ • ez) (_ • et)]
  simp only [add_assoc]
  rw [← add_smul, ← add_mul, ← add_assoc (_ • et), ← add_smul, add_comm (s - t x),
    sub_add_sub_cancel]

lemma ray_ni (p f : TrigonometricField b) (hx : x ∈ b.dom) :
    NearlyInternalOn (fun r => f (ray p x r)) timeTile.dom := by
  let := b.model
  refine f.reg.ni.comp ?_ (fun _ hr => ray_mem p hx hr)
  unfold ray
  fun_prop

lemma Flat.ray_deriv (hp : Flat p) (f : TrigonometricField b)
    (hx : x ∈ b.dom) (hs : s ∈ timeTile.dom) :
    HasDerivAt (fun r => f (ray p x r)) (adv p f (ray p x s)) s := by
  have hd := (hasDerivAt_id' s).sub_const (t x)
  have hr : HasDerivAt (ray p x) (et + cre (p x) • ez) s := by
    simpa only [one_smul, one_mul] using! ((hd.smul_const et).const_add x).add
      ((hd.mul_const (cre (p x))).smul_const ez)
  have h := f.along hr (ray_mem p hx hs)
  rw [pd_add_dir, pd_smul_dir, TrigonometricField.add_apply,
    TrigonometricField.smul_apply, Algebra.smul_def,
    ofReal_cre_apply hp.real] at h
  rw [adv_eq, TrigonometricField.add_apply, TrigonometricField.mul_apply, hp.on_ray hx hs]
  exact h

lemma Flat.by_ray (hp : Flat p) (hf : Still f) (hx : x ∈ b.dom) :
    f x = intervalIntegral Time.start (t x) (fun s => adv p f (ray p x s)) := by
  rw [intervalIntegral_eq_sub_of_deriv Time.ordConnected (ray_ni p f hx)
      (fun _ => hp.ray_deriv f hx) Time.start_mem (Panel.t_dom hx),
    ray_self, hf _ (ray_mem p hx Time.start_mem) (by rw [t_ray]; exact plain_start), sub_zero]

lemma Flat.adv_of_formula (hp : Flat p)
    (h : ∀ x ∈ b.dom, g x = intervalIntegral Time.start (t x) (fun s => f (ray p x s))) :
    adv p g = f := by
  refine TrigonometricField.ext fun x hx => ?_
  have ht := Panel.t_dom hx
  have hn := timeTile.isOpen.mem_nhds ht
  have h₁ := hp.ray_deriv g hx ht
  have h₂ : HasDerivAt (fun r => g (ray p x r)) (f (ray p x (t x))) (t x) := by
    have hc := hasDerivWithinAt_intervalIntegral Time.ordConnected (ray_ni p f hx) Time.start_mem ht
    refine (hc.hasDerivAt hn).congr_of_eventuallyEq ?_
    filter_upwards [hn] with r hr
    rw [h _ (ray_mem p hx hr), t_ray]
    simp only [hp.ray_ray hx hr]
  simpa only [ray_self] using h₁.unique h₂

/-! ## Adding shifts to jets -/

lemma add_et_cap {v : X} (hv : v ∈ b.cap) (hs : ‖s‖ ≤ ‖K‖⁻¹) : v + s • et ∈ b.cap := by
  have hm : ‖t v + s‖ ≤ ‖K‖⁻¹ := by trop [Panel.t_cap hv, hs]
  simpa [setT] using Panel.setT_cap hv hm

lemma add_ez_cap {v : X} (hv : v ∈ b.cap) (hs : ‖s‖ ≤ ‖K‖⁻¹) : v + s • ez ∈ b.cap := by
  have hm : ‖z v + s‖ ≤ ‖K‖⁻¹ := by trop [Panel.z_cap hv, hs]
  simpa [setZ] using Panel.setZ_cap hv hm

omit [Frame X] [Panel b] in
lemma jet_cre (hx : x ∈ b.dom) {r : ℝ} (hr : 0 ≤ r) (h : ∀ v ∈ b.cap, ‖pd v f‖ ≤ r) :
    PositiveOrderJetBound b.cap (fun y => cre (f y)) x {s | ‖s‖ ≤ r} := by
  have h' : JetBound b.cap (f - const (f x) : TrigonometricField b) x r :=
    jet_of_pd hx (by simpa) (fun v hv => by simpa using h v hv)
  simpa only [TrigonometricField.sub_apply, const_apply, map_sub, sub_add_cancel] using
    h'.cre.map.add_const (cre (f x))

omit [Frame X] [Panel b] in
lemma jet_shift {φ : X → X} {a : X → 𝓡} {v : X} (hφ : PositiveOrderJetBound b.cap φ x b.cap)
    (ha : PositiveOrderJetBound b.cap a x timeTile.cap)
    (hv : ∀ {w : X} {s : 𝓡}, w ∈ b.cap → ‖s‖ ≤ ‖K‖⁻¹ → w + s • v ∈ b.cap) :
    PositiveOrderJetBound b.cap (fun y => φ y + a y • v) x b.cap := by
  let := b.model
  let A := ContinuousLinearMap.toSpanSingleton 𝓡 v
  refine hφ.add (ha.clm A (mapsTo_image A timeTile.cap)) ?_
  rintro w hw _ ⟨s, hs, rfl⟩
  exact hv hw hs

/-! ## Small derivatives -/

omit [Panel b] in
lemma norm_pd_ez (f : TrigonometricField b) :
    ‖dz f‖ = ‖K‖ * ‖pd (K⁻¹ • ez) f‖ := by
  rw [pd_smul_dir, norm_smul, norm_inv]
  change ‖pd ez f‖ = _
  trop []

lemma dz_small (h : ∀ v ∈ b.cap, ‖pd v f‖ < (‖emissionTimescale‖ * ‖K‖)⁻¹) :
    ‖emissionTimescale‖ * ‖dz f‖ < 1 := by
  rw [norm_pd_ez]
  trop [h _ (Panel.ez_cap (norm_inv K).le)]

lemma OK.dz_small (h : OK p d) : ‖emissionTimescale‖ * ‖dz d‖ < 1 := by
  simpa only [map_sub, h.dz, sub_zero] using InverseSweeps.dz_small h.drift.small

end HarmonicTransfer.InverseSweeps

end

end OAI.MathematicalPhysics.NavierStokes
