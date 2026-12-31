module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtension.CylinderSelfPotential
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ExteriorPotential.WSharp
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Flat.Statement
public import OAI.Analysis.AsymptoticField.FourierTransform.Inversion
public import OAI.MathematicalPhysics.NavierStokes.Singularities.Assembly.Notation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.PhysicalExtension.PropertiesOfSingleCylinderHarmonic
import OAI.Analysis.AsymptoticField.Derivative
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Envelopes

/-!
# Through operator and probes

We install `CylinderSelfPotential.lean` (`Laws`) and `../ReadingJetsThroughBore.lean` (`MetersLaw`) in a single
step for Paper II. At root all observations here are of *physical* velocity
(for the self-field, not including background velocity); we build the
potential and probes from the same one-mode extensions.

## One-mode probes

Given radial velocity at radius-one in an angular mode `m`, we can
observe any jet lane at the axis by an explicit axial Fourier multiplier.
The input to this map is unscaled (in mode zero use the *axial primitive*
of radial velocity). We define probes in physical space and prove properties by symbol calculus.
-/

open OAI.Analysis.AsymptoticField.FourierTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.PhysicalExtension

open Analysis.AsymptoticField Set Filter TrigonometricField
open scoped Topology FastCol FastPack

open Axial (lslice_line)

lemma lslice_star [Scale] {τ : Tile 𝓡} {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] {b : Tile X}
      (f : TrigonometricField (τ.prod b)) (t : 𝓡) :
    lslice t (star f) = star (lslice t f) := rfl

namespace Meter

variable [Scale] [ExRad]

variable {d : ℕ}

abbrev tap (m : ℤ) := symAmp .inner m 0

def lead (l : ObsKey d) (m : ℤ) : 𝓒 :=
  factor l m * m.natAbs.factorial

/-- Full probe symbol. -/
def symbol (l : ObsKey d) (m : ℤ) (k : 𝓡) : 𝓒 :=
  lead l m * diffSym (order l m.natAbs) (tap m) k

def diag (n : ℕ) (k : 𝓡) : 𝓒 := n.factorial * tap n k

theorem symbol_tri (l : ObsKey d) {m : ℤ} (h : l.mode < m.natAbs) (k : 𝓡) :
    symbol l m k = 0 := by
  rw [symbol, lead, factor_tri l h, zero_mul, zero_mul]

theorem symbol_diag (l : ObsKey d) (k : 𝓡) :
    symbol l l.mode k =
      diag l.mode k * (cI * k) ^ l.k * (if l.i = 1 then cI else 1) := by
  rw [symbol, lead, diffSym, factor_diag, Int.natAbs_natCast, order_diag, diag]
  ac_rfl

omit [ExRad] in
theorem norm_lead (l : ObsKey d) (m : ℤ) : ‖lead l m‖ ≤ 1 := by
  rw [lead, norm_mul, norm_natCast_col (Nat.factorial_ne_zero _), mul_one]
  exact norm_factor l m

theorem norm_diag (n : ℕ) (k : ℝ) : ‖diag n (fixed k)‖ = 1 := by
  rw [diag, norm_mul, norm_natCast_col (Nat.factorial_ne_zero _), one_mul]
  exact Flat.norm_amp_axis ExteriorPotential.good _ k

theorem symbol_zero (l : ObsKey d) :
    symbol l 0 0 = if l.i = 2 ∧ l.k = 0 then -2 else 0 := by
  have ho : order l (Int.natAbs 0) = l.p + l.k := by simp [order, add_right_comm l.p]
  rw [symbol, lead, diffSym, map_zero, mul_zero, ho]
  by_cases h : l.p + l.k = 0
  · obtain ⟨hp, hk⟩ := Nat.add_eq_zero_iff.mp h
    rw [h, pow_zero, one_mul, tap, symAmp,
      Flat.amp_stream_zero ExteriorPotential.good ExteriorPotential.good.axis,
        factor, ObsKey.mode, hp]
    by_cases hi : l.i = 2
    · simp [hi, hk, wt_diag]
    · simp [hi, wt_one]
  · rw [zero_pow h, zero_mul, mul_zero, ite_eq_right]
    rintro ⟨hi, hk⟩
    exact h (by rw [l.axial hi, hk])

theorem test (l : ObsKey d) (m : ℤ) : Test (symbol l m) :=
  (test_diffSym (order l m.natAbs) (amp_test m zero_strip)).const_mul _

theorem vanishes (l : ObsKey d) (m : ℤ) {k : 𝓡} (hk : 1 < ‖k‖) : symbol l m k = 0 := by
  rw [symbol, diffSym, tap, symAmp,
    Flat.amp_eq_zero ExteriorPotential.good _ ExteriorPotential.good.axis (by norm_num) hk,
      mul_zero, mul_zero]

theorem jet (l : ObsKey d) (m : ℤ) (k : 𝓡) :
    JetBound {v | ‖v‖ ≤ max 1 ‖k‖} (symbol l m) k 1 := by
  by_cases hk : ‖k‖ ≤ 1
  · rw [max_eq_left hk]
    let P : Set 𝓡 := {v | ‖v‖ ≤ 1}
    have hi : JetBound P (fun x => x) k 1 := .id hk fun _ hv => hv
    have he : PositiveOrderJetBound P (fun x => (0, x)) k (P ×ˢ P) :=
      .prod (.const _ (show ‖(0 : 𝓡)‖ ≤ 1 by simp)) hi.map
    have ha : JetBound P (tap m) k 1 := (Flat.cjet_amp_axis ExteriorPotential.good m k).comp he
    have hz := ((JetBound.const cI).mul hi.ofReal).pow (order l m.natAbs)
    exact ((JetBound.const _).mul (hz.mul ha)).mono
      (by rw [norm_cI, mul_one, mul_one, one_pow, mul_one]; exact norm_lead l m)
  · refine ((JetBound.const 0).mono (by simp)).congr ?_
    exact (continuous_norm.continuousAt.eventually (lt_mem_nhds (lt_of_not_ge hk))).mono
      fun _ hh => vanishes l m hh

theorem band (l : ObsKey d) (m : ℤ) : Band (symbol l m) 1 :=
  ⟨1, fun k => (jet l m k).mono_set fun v (hv : ‖v‖ * 1 ≤ 1) =>
    le_max_of_le_left (by rwa [mul_one] at hv)⟩

theorem norm_cmul (l : ObsKey d) (m : ℤ) {f : 𝓡 → 𝓒} (hf : Regular f)
    {A : ℝ} (h : ∀ z : 𝓡, ‖z‖ ≤ 1 → ‖f z‖ ≤ A) :
    ‖cmul (symbol l m) f 0‖ ≤ A := by
  rw [← one_mul A]
  refine norm_cmul_le_local (test l m) hf (band l m) zero_le_one ?_ ?_
  · exact fun k => (jet l m k).mono_set fun v (hv : ‖v‖ ≤ ‖k‖) => le_max_of_le_right hv
  · simpa only [sub_zero] using h

/-! ## Continuous linear probes on fields -/

lemma liftable_pdn (v : AsymptoticVector3) (n : ℕ) :
    Liftable (pdn (b := cartTile .inner) v n) := by
  induction n with
  | zero => exact .id
  | succ n ih =>
    have e : ⇑(pdn (b := cartTile .inner) v (n + 1)) = _ := funext (pdn_succ v n)
    rw [e]
    exact ih.comp (.pd v)

variable (l : ObsKey d) (m : ℤ)

def lane : TrigonometricField zTile →L[𝓒] TrigonometricField (cartTile .inner) :=
  pdn (asymptoticUnitVec 2) l.k ∘L pdn (asymptoticUnitVec 0) l.p ∘L speed .inner m l.i

lemma lane_liftable : Liftable (lane l m) :=
  (liftable_pdn _ _).comp ((liftable_pdn _ _).comp (speed_liftable _ _ _))

/-- The probe operator. -/
def eval : TrigonometricField slab →L[𝓒] TrigonometricField timeTile :=
  slice 0 ∘L (lane_liftable l m).lift

theorem pd_eval (f : TrigonometricField slab) : pd 1 (eval l m f) = eval l m (pd (1, 0) f) := by
  simp only [eval, ContinuousLinearMap.comp_apply, pd_slice, Liftable.lift_dt]

theorem eval_moment (f : TrigonometricField slab) {t} (ht : t ∈ timeTile.dom) :
    eval l m f t = moment l.p l.k (speed .inner m l.i (lslice t f)) := by
  rw [eval, ContinuousLinearMap.comp_apply, slice_apply _ cart_zero_mem ht,
    ← lslice_apply _ ht cart_zero_mem, Liftable.lslice_lift _ _ ht]
  rfl

theorem eval_star (f : TrigonometricField slab) :
    eval l m (star f) = star (eval l (-m) f) := by
  refine TrigonometricField.ext fun t ht => ?_
  rw [eval_moment _ _ _ ht, TrigonometricField.star_apply, eval_moment _ _ _ ht,
      lslice_star,
      show speed .inner m l.i (star (lslice t f)) = star (speed .inner (-m) l.i (lslice t f)) by
        rw [← speed_star_field, neg_neg]]
  simp only [moment, ContinuousLinearMap.comp_apply, pdn_star]
  rfl

theorem eval_zero (f : TrigonometricField slab) {t} (ht : t ∈ timeTile.dom)
    (hf : Carrier (lslice t f)) :
    eval l m f t = 0 := by
  have h : cmul (tap m) (lslice t f) = fun _ => 0 := by
    funext z
    rw [tap, ← amp_apply _ _ zero_strip]
    exact amp_remote hf zero_strip (.inl (by norm_num)) m z
  rw [eval_moment _ _ _ ht, moment_single, h, cds_zero, mul_zero]

theorem eval_apply (f : TrigonometricField slab) {t} (ht : t ∈ timeTile.dom) :
    eval l m f t = cmul (symbol l m) (lslice t f) 0 := by
  have htap := amp_test m zero_strip
  rw [eval_moment _ _ _ ht, moment_single, cds_cmul_diff _ htap (lslice t f).reg]
  exact (congrFun (smul_cmul (test_diffSym _ htap) (lslice t f).reg (lead l m)) 0).symm

theorem eval_local {t} (ht : t ∈ timeTile.dom) {f : TrigonometricField slab} {A : ℝ}
    (h : ∀ z : 𝓡, ‖z‖ ≤ 1 → ‖f (t, z)‖ ≤ A) : ‖eval l m f t‖ ≤ A := by
  rw [eval_apply _ _ _ ht]
  exact norm_cmul _ _ (lslice t f).reg (fun z hz => by rw [lslice_line _ ht]; exact h z hz)

theorem norm_eval (f : TrigonometricField slab) : ‖eval l m f‖ ≤ ‖f‖ :=
  norm_le fun _ ht => eval_local _ _ ht (fun _ _ => norm_apply_le _ _)

theorem eval_approx {t} (ht : t ∈ timeTile.dom) {f : TrigonometricField slab}
    {k : 𝓡} {c : 𝓒} {A : ℝ}
    (h : ∀ z : 𝓡, ‖z‖ ≤ 1 → ‖f (t, z) - wave (k * z) * c‖ ≤ A) :
    ‖eval l m f t - symbol l m k * c‖ ≤ A := by
  let g := fun z => wave (k * z)
  have hg : Regular g := ((RegularOn.const k).mul .id).wave
  have hc : Regular (c • g) := (RegularOn.const c).mul hg
  have e : cmul (symbol l m) (c • g) 0 = symbol l m k * c := by
    rw [cmul_smul (test l m) hg, Pi.smul_apply, smul_eq_mul,
        cmul_wave (test l m), mul_zero, wave_zero, mul_one, mul_comm]
  rw [eval_apply _ _ _ ht, ← e, ← Pi.sub_apply,
      ← cmul_sub (test l m) (lslice t f).reg hc]
  refine norm_cmul _ _ ((lslice t f).reg.sub hc) (fun z hz => ?_)
  rw [Pi.smul_apply, smul_eq_mul, mul_comm c, lslice_line _ ht]
  exact h z hz

/-!
## Packet probes

Sum the one-mode probes and verify compatibility with carrier classes.
Non-low labels are invisible because of their high axial frequencies.
-/

theorem eval_high {w : Width} {i : Label} (hi : ¬i.low)
    {f : TrigonometricField slab} (hf : TrigonometricField.ZSlow w i f) : eval l m f = 0 := by
  refine TrigonometricField.ext fun t ht => eval_zero _ _ _ ht ?_
  rw [lslice_line _ ht]
  exact Carrier.of_ZSlow ht hi hf

def packet : Skt →L[𝓒] Packet timeTile :=
  Pack.diag (fun i => eval l (Label.m i)) zero_le_one fun _ _ => by
    rw [one_mul]
    exact norm_eval _ _ _

def read : Skt →L[𝓒] TrigonometricField timeTile :=
  Pack.totalL 𝓒 ∘L packet l

theorem norm_read (f : Skt) : ‖read l f‖ ≤ ‖f‖ :=
  (Pack.norm_total_le (packet l f)).trans (Pack.norm_le fun i =>
    (norm_eval _ _ _).trans (Pack.norm_apply_le f i))

theorem read_hasSum (f : Skt) :
    HasSum (fun i => eval l (Label.m i) (f i)) (read l f) :=
  (Pack.summable (packet l f)).hasSum

theorem read_star (f : Skt) :
    read l (star f) = star (read l f) := by
  have e : packet l (star f) = star (packet l f) := by
    refine Pack.ext fun i => ?_
    change eval _ _ (star (f (-i))) = star (eval l (Label.m (-i)) (f (-i)))
    rw [eval_star, map_neg Label.m]
  exact (congrArg Pack.total e).trans (Pack.total_star _)

theorem read_rate {w : Width} {f : Skt} (hf : f.Macro w) :
    TrigonometricField.Rate 1 (fun _ => w.tRate) (read l f) := by
  rw [← (read_hasSum l f).tsum_eq]
  refine tsum_induction .zero (fun _ _ => Rate.add)
    (TrigonometricField.isClosed_rate (Time.rateOK (Time.le_sig.trans w.sig_le_tRate))) fun i => ?_
  by_cases hi : i.low
  · have ht := hf.t i
    rw [TrigonometricField.TSlow, TrigonometricField.tenv_zero_freq hi.ω_eq] at ht
    exact ht.map_const _ 1 (pd_eval _ _)
  · rw [eval_high l _ hi (hf.z i)]
    exact .zero

local instance meters : Meters where
  probe := eval
  probeSym := symbol
  probeDiag := diag
  readProbe := read

theorem law : MetersLaw where
  probe_high := eval_high
  probe_local := eval_local
  probe_approx := eval_approx
  norm_probeSym_le := fun l m k => (jet l m k).norm
  probeSym_tri := symbol_tri
  probeSym_diag := symbol_diag
  probeSym_zero := symbol_zero
  norm_probeDiag := norm_diag
  readProbe_hasSum := read_hasSum
  readProbe_rate := read_rate
  readProbe_star := read_star
  norm_readProbe_le := norm_read

lemma moment_probe (f : TrigonometricField slab) {t} (ht : t ∈ timeTile.dom) :
    moment l.p l.k (speed .inner m l.i (lslice t f)) = probe l m f t :=
  (eval_moment _ _ _ ht).symm

end Meter

/-!
## Packet extension

Lift the spatial potentials and speeds through time, then sum the
harmonics. We identify both cylinder traces and axis diagnostics by
passing to the individual modes.
-/

open ExteriorPotential
open Packet (red relax eval)
open SpaceNotation

namespace Assemble

variable [Scale] {τ : Tile 𝓡} {t : 𝓡} {s : Side}

lemma sum_apply {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] {b : Tile X}
    {f : Label → TrigonometricField b} {g : TrigonometricField b} (h : HasSum f g) (x : X) :
    HasSum (fun i => f i x) (g x) :=
  (evL (b := b) x).hasSum h

lemma reduce (P : Sheet τ) (i : Label) (t : 𝓡) :
    flux i.m (lslice t (P i)) = i.cr • lslice t (red P i) := by
  rw [Packet.red_apply, flux_apply]
  split
  · rw [pd_lslice, map_smul, smul_inv_smul₀ (Label.cr_ne i)]
    rfl
  · rename_i h
    rw [show i.cr = 1 by simp [Label.cr, h], one_smul]

lemma relaxed (g : Sheet τ) (i : Label) (t : 𝓡) :
    flux i.m (lslice t (relax g i)) = lslice t (red g i) := by
  rw [Packet.relax_apply, map_smul, map_smul, reduce, inv_smul_smul₀ (Label.cr_ne i)]

variable [ExRad]

def packet (s : Side) : (Sheet τ × Sheet τ) →L[𝓒] Packet (τ.prod (cartTile s)) :=
  ContinuousLinearMap.coprod
    (Pack.diag (fun i : Label => (relative_liftable s i.m).lift)
      (Real.exp_pos 1).le (fun i =>
        Liftable.norm_lift (relative_liftable s i.m) (Real.exp_pos 1).le (norm_relative s i.m))
      ∘L relax)
    (Pack.diag (fun i : Label => (line_liftable s).lift) zero_le_one
      (fun i => Liftable.norm_lift (line_liftable s) zero_le_one (fun f => by
        rw [one_mul]; exact norm_pull_le _ _)))

local instance operator : Operator where
  bulk s := Pack.totalL 𝓒 ∘L packet s
  bulkSpeed m j := (speed_liftable .inner m j).lift

lemma packet_eq (s : Side) (g P : Sheet τ) (i : Label) :
    packet s (g, P) i = (relative_liftable s i.m).lift (relax g i) +
      (line_liftable s).lift (P i) := rfl

lemma packet_sum (s : Side) (g P : Sheet τ) : HasSum (packet s (g, P)) (bulk s (g, P)) :=
  (packet s (g, P)).summable.hasSum

lemma slice_packet (ht : t ∈ τ.dom) (s : Side) (g P : Sheet τ) (i : Label) :
    lslice t (packet s (g, P) i) =
      total s i.m (lslice t (relax g i)) (lslice t (P i)) := by
  rw [packet_eq, map_add, Liftable.lslice_lift _ _ ht, Liftable.lslice_lift _ _ ht, total]

lemma slice_speed (ht : t ∈ τ.dom) (m j) (f : TrigonometricField (τ.prod zTile)) :
    lslice t (bulkSpeed m j f) = speed .inner m j (lslice t f) :=
  Liftable.lslice_lift _ f ht

lemma speed_apply (ht : t ∈ τ.dom) (m j) (f : TrigonometricField (τ.prod zTile)) {x}
    (hx : x ∈ (cartTile .inner).dom) :
    bulkSpeed m j f (t, x) = speed .inner m j (lslice t f) x := by
  rw [← lslice_apply _ ht hx, slice_speed ht]

variable (t) in
def potential (s : Side) (g P : Sheet τ) : TrigonometricField (cartTile s) :=
  lslice t (bulk s (g, P))

lemma potential_apply (ht : t ∈ τ.dom) (g P : Sheet τ) {x} (hx : x ∈ (cartTile s).dom) :
    potential t s g P x = bulk s (g, P) (t, x) := lslice_apply _ ht hx

lemma potential_germ (ht : t ∈ τ.dom) (g P : Sheet τ) {x} (hx : x ∈ (cartTile s).dom) :
    potential t s g P =ᶠ[𝓝 x] (fun x => bulk s (g, P) (t, x)) :=
  eventually_of_mem ((cartTile s).isOpen.mem_nhds hx) fun _ hy => potential_apply ht g P hy

lemma grad_eq (ht : t ∈ τ.dom) (g P : Sheet τ) {x} (hx : x ∈ (cartTile s).dom) (j) :
    cgrad univ (fun x => bulk s (g, P) (t, x)) x j = pd
      (asymptoticUnitVec j) (potential t s g P) x := by
  exact cgrad_eq _ hx (potential_germ ht g P hx) j

/-- Pointwise-in-time, the packet is summable even with the field norm. -/
lemma potential_sum (ht : t ∈ τ.dom) (s : Side) (g P : Sheet τ) :
    HasSum (fun i : Label => total s i.m (lslice t (relax g i)) (lslice t (P i)))
      (potential t s g P) :=
  ((lslice t).hasSum (packet_sum s g P)).congr_fun fun i => (slice_packet ht s g P i).symm

lemma point_sum (ht : t ∈ τ.dom) (g P : Sheet τ) {x} (hx : x ∈ (cartTile s).dom) :
    HasSum (fun i : Label => total s i.m (lslice t (relax g i)) (lslice t (P i)) x)
      (bulk s (g, P) (t, x)) := by
  rw [← potential_apply ht g P hx]
  exact sum_apply (potential_sum ht s g P) x

lemma bulk_sub (s : Side) {τ' : Tile 𝓡} {t' : 𝓡} (ht : t ∈ τ.dom) (ht' : t' ∈ τ'.dom)
    {g P : Sheet τ} {g' P' : Sheet τ'} {A : ℝ}
    (hg : ∀ i z, ‖g i (t, z) - g' i (t', z)‖ ≤ A)
    (hP : ∀ i z, ‖P i (t, z) - P' i (t', z)‖ ≤ A)
    {x} (hx : x ∈ (cartTile s).dom) :
    ‖bulk s (g, P) (t, x) - bulk s (g', P') (t', x)‖ ≤ Real.exp 1 * A := by
  rw [← ((point_sum ht g P hx).sub (point_sum ht' g' P' hx)).tsum_eq]
  refine IsUltrametricDist.norm_tsum_le_of_forall_le fun i => ?_
  rw [← TrigonometricField.sub_apply, total, total, add_sub_add_comm, ← map_sub, ← map_sub]
  have slice_bound {u : Sheet τ} {u' : Sheet τ'}
      (h : ∀ z, ‖u i (t, z) - u' i (t', z)‖ ≤ A) :
      ‖lslice t (u i) - lslice t' (u' i)‖ ≤ A := by
    refine norm_le fun z _ => ?_
    rw [TrigonometricField.sub_apply, lslice_line _ ht, lslice_line _ ht']
    exact h z
  refine (norm_apply_le _ _).trans (um_add ?_ ?_)
  · refine (norm_relative ..).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    rw [Packet.relax_apply, Packet.relax_apply, map_smul, map_smul, ← smul_sub]
    exact um_smul_left (Label.norm_inv_cr_le i) (slice_bound (hg i))
  · refine ((norm_pull_le ..).trans (slice_bound (hP i))).trans ?_
    exact le_mul_of_one_le_left ((norm_nonneg _).trans (hP i 0)) (Real.one_le_exp zero_le_one)

lemma norm_bulk (s : Side) (g P : Sheet τ) :
    ‖bulk s (g, P)‖ ≤ Real.exp 1 * max ‖g‖ ‖P‖ := by
  refine norm_le fun (t, x) hx => ?_
  have hh : bulk s (0, 0) = (0 : TrigonometricField (τ.prod (cartTile s))) := map_zero _
  rw [← sub_zero (bulk s (g, P) (t, x)), ← TrigonometricField.zero_apply (b := τ.prod _) (t, x), ← hh]
  refine bulk_sub s hx.1 hx.1 (fun i z => ?_) (fun i z => ?_) hx.2
  · rw [Pack.zero_apply, TrigonometricField.zero_apply, sub_zero]
    exact le_max_of_le_left (Packet.norm_at_le ..)
  · rw [Pack.zero_apply, TrigonometricField.zero_apply, sub_zero]
    exact le_max_of_le_right (Packet.norm_at_le ..)

lemma bulk_conj (s : Side) (g P : Sheet τ) :
    bulk s (star g, star P) = star (bulk s (g, P)) := by
  have h : packet s (star g, star P) = star (packet s (g, P)) := by
    refine Pack.ext fun i => ext_lslice fun t ht => ?_
    rw [Pack.star_apply, lslice_star, slice_packet ht, slice_packet ht,
        Packet.relax_star, Pack.star_apply, Pack.star_apply, lslice_star, lslice_star,
        show i.m = -(-i).m by rw [map_neg, neg_neg],
        total, relative_star, line_star, ← star_add, total]
  exact (congrArg Pack.total h).trans (Pack.total_star _)

lemma bulk_time (s : Side) (g P : Sheet τ) :
    bulk s (Packet.dt g, Packet.dt P) = pd (1, 0) (bulk s (g, P)) := by
  refine (packet_sum ..).unique (((pd (1, 0)).hasSum (packet_sum s g P)).congr_fun fun i => ?_)
  rw [packet_eq, packet_eq, Packet.dt, ← Packet.pd_relax, Packet.pd_apply, Packet.pd_apply, map_add,
      ← Liftable.lift_dt, ← Liftable.lift_dt]
  rfl

/-! ## Compatibility -/

lemma neumann (ht : t ∈ τ.dom) (s : Side) (g P : Sheet τ) (z θ : 𝓡) :
    dilate (fun x => bulk s (g, P) (t, x)) (polar z θ (1 / 2)) = eval (t, z) θ (red g) := by
  let x := polar z θ (1 / 2)
  have hx : x ∈ (cartTile s).dom := polar_mem (half_mem_strip _) (by norm_num) ..
  rw [dilate, grad_eq ht g P hx, grad_eq ht g P hx]
  have h := potential_sum ht s g P
  refine ((sum_apply ((DX).hasSum h) x).mul_left _ |>.add
    ((sum_apply ((DY).hasSum h) x).mul_left _)).unique
    ((Packet.hasSum_eval (t, z) θ (red g)).congr_fun fun i => ?_)
  have hh := total_neumann s i.m (lslice t (relax g i)) (lslice t (P i)) z θ
  rw [relaxed, lslice_line (red g i) ht, dilation_apply _ hx] at hh
  exact hh

variable [Vacuum] [MulAPI] {g P : Sheet τ}

/-- Flat compatibility embeds both carrier rescalings. -/
lemma join (ht : t ∈ τ.dom) (h : Compatible s t g P) (i : Label) :
    Joined s i.m (lslice t (relax g i)) (lslice t (P i)) := by
  have hf : ⇑(lslice t (relax g i)) = i.cr⁻¹ • ⇑(lslice t (g i)) := by
    rw [Packet.relax_apply, map_smul]
    rfl
  have hm : Test (symWall s i.m) := Flat.test_wall ExteriorPotential.good s i.m
  rw [Joined, reduce, hf, cmul_smul hm (lslice t (g i)).reg]
  funext z
  rw [TrigonometricField.smul_apply, lslice_apply _ ht (show z ∈ zTile.dom from trivial), h i z,
      flatPot_apply s g i ht, Pi.smul_apply,
      lslice_line _ ht, smul_eq_mul, smul_eq_mul, ← mul_assoc, sq, ← mul_assoc i.cr,
      mul_inv_cancel₀ (Label.cr_ne i), one_mul]

lemma harmonic (ht : t ∈ τ.dom) (h : Compatible s t g P) {x} (hx : x ∈ (cartTile s).dom) :
    clap univ (fun x => bulk s (g, P) (t, x)) x = 0 := by
  have hl : lap (potential t s g P) = 0 :=
    (lap.hasSum (potential_sum ht s g P)).unique
      (hasSum_zero.congr_fun fun i => (join ht h i).lap_zero)
  rw [← lap_apply _ hx (potential_germ ht g P hx), hl, TrigonometricField.zero_apply]

lemma patch (ht : t ∈ τ.dom) (h : Compatible s t g P) (z : 𝓡) :
    Patch t z P (red g) (fun x => bulk s (g, P) (t, x)) := by
  have hb : box z ⊆ (cartTile s).dom := fun _ hx => collar_subset s hx.2
  refine {
    reg := ((potential t s g P).reg.mono hb).congr fun _ hx => (potential_apply ht g P (hb hx)).symm
    jets := ⟨_, fun _ hx =>
      ((potential t s g P).jet (hb hx)).congr (potential_germ ht g P (hb hx)).symm⟩
    harm := fun _ hx => harmonic ht h (hb hx)
    dirichlet := ?_
    neumann := fun q θ _ => neumann ht s g P q θ
  }
  intro q θ _
  have hx := polar_mem (half_mem_strip s) (by norm_num) q θ
  refine (point_sum ht g P hx).unique ((Packet.hasSum_eval (t, q) θ P).congr_fun fun i => ?_)
  rw [(join ht h i).dirichlet, lslice_line _ ht]

lemma support (ht : t ∈ τ.dom) (h : Compatible s t g P)
    (high : ∀ i, Carrier (fun z => g i (t, z)))
    {M : ℝ} (hM : 1 ≤ M)
    (hs : ∀ i z, M < ‖z‖ → g i (t, z) = 0 ∧ P i (t, z) = 0)
    {x} (hx : x ∈ (cartTile s).dom)
    (hfar : M < ‖x 2‖ ∨ area x ≤ 1 / 4 ∨ 1 ≤ area x) :
    bulk s (g, P) (t, x) = 0 := by
  refine (point_sum ht g P hx).unique (hasSum_zero.congr_fun fun i =>
    (join ht h i).support ?_ hM (fun z hz => ?_) (fun z hz => ?_) hx hfar)
  · rw [lslice_line _ ht, Packet.relax_apply]
    exact (high i).const_mul i.cr⁻¹
  · rw [lslice_apply _ ht (show z ∈ zTile.dom from trivial),
      Packet.relax_apply, TrigonometricField.smul_apply,
        (hs i z hz).1, smul_zero]
  · rw [lslice_apply _ ht (show z ∈ zTile.dom from trivial), (hs i z hz).2]

lemma sum_grad (ht : t ∈ τ.dom) (h : Compatible s t g P) (j) :
    HasSum (fun i : Label => speed s i.m j (lslice t (supply s g i)))
      (pd (asymptoticUnitVec j) (potential t s g P)) := by
  refine ((pd (asymptoticUnitVec j)).hasSum (potential_sum ht s g P)).congr_fun fun i => ?_
  rw [(join ht h i).grad]
  cases s with
  | inner => rfl
  | outer => rw [feed, relaxed, supply]

attribute [local instance] Meter.meters Meter.law

/-- Jets in the rate-controlled packet class. Relaxation rescaling on
high modes does not affect the answer: those modes are invisible anyway. -/
lemma observation (ht : t ∈ τ.dom) (h : Compatible .inner t g P)
    {f : Skt} {w : Width} (hf : Packet.ZSlow w f)
    {t' : 𝓡} (ht' : t' ∈ timeTile.dom)
    (hg : ∀ i z, g i (t, z) = f i (t', z)) {d : ℕ} (l : ObsKey d) :
    observe d (cgrad univ (fun x => bulk .inner (g, P) (t, x))) 0 l = readProbe l f t' := by
  rw [observe_eq_moment (fun j => pd (asymptoticUnitVec j) (potential t .inner g P)) (by
    filter_upwards [(cartTile .inner).isOpen.mem_nhds cart_zero_mem] with _ hx
    exact funext (grad_eq ht g P hx))]
  refine ((moment l.p l.k).hasSum (sum_grad ht h l.i)).unique
    ((sum_apply (readProbe_hasSum l f) t').congr_fun fun i => ?_)
  have he : lslice t (g i) = lslice t' (f i) := by
    apply DFunLike.coe_injective
    rw [lslice_line _ ht, lslice_line _ ht']
    exact funext (hg i)
  rw [supply, Packet.relax_apply, map_smul, he, map_smul, map_smul, Meter.moment_probe l _ _ ht']
  by_cases hi : i.low
  · rw [hi.cr_eq, inv_one, one_smul]
  · rw [probe_high l _ hi (hf i), TrigonometricField.zero_apply, smul_zero]

theorem laws : Laws where
  norm_bulk_le := norm_bulk
  bulk_sub_le s _ _ _ _ ht ht' := bulk_sub s ht ht'
  bulk_star := bulk_conj
  bulk_dt := bulk_time
  bulk_harmonic ht _ _ _ h := harmonic ht h
  bulk_patch ht _ _ _ h := patch ht h
  bulk_observe ht _ _ h := observation ht h
  bulk_support ht _ _ _ h := support ht h
  grad_bound {τ t} ht {s g P} h {A} hg hd {x} hx := by
    have ha := (norm_nonneg _).trans (hg 0 0)
    refine (pi_norm_le_iff_of_nonneg ha).mpr fun j => ?_
    rw [grad_eq ht _ _ hx]
    refine (norm_apply_le ..).trans ?_
    rw [← (sum_grad ht h j).tsum_eq]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le fun i => ?_
    have hh : max ‖lslice t (supply s g i)‖ ‖pd 1 (lslice t (supply s g i))‖ ≤ A := by
      rw [pd_lslice]
      exact max_le (norm_le fun z _ => by rw [lslice_line _ ht]; exact hg i z)
        (norm_le fun z _ => by rw [lslice_line _ ht]; exact hd i z)
    exact (lossless ..).trans hh
  norm_speed_le m j f :=
    Liftable.norm_lift (speed_liftable _ m j) (Real.exp_pos _).le (norm_speed _ m j) f
  speed_star m j f := ext_lslice fun _ ht => by
    rw [lslice_star, slice_speed ht, slice_speed ht, lslice_star, ← speed_star_field, neg_neg]
  speed_div m f := ext_lslice fun _ ht => by
    rw [map_zero, Fin.sum_univ_three, map_add, map_add, ← pd_lslice, ← pd_lslice, ← pd_lslice,
        slice_speed ht, slice_speed ht, slice_speed ht, single_div]
  speed_symm m i j f := ext_lslice fun _ ht => by
    rw [← pd_lslice, ← pd_lslice, slice_speed ht, slice_speed ht, single_curl]
  speed_shape m j f _ ht _ hx := by
    rw [speed_apply ht _ _ _ hx, single_shape _ _ hx, lslice_line _ ht]
  speed_observe m f {t} ht {_} l :=
    (observe_eq_moment (fun j => speed .inner m j (lslice t f))
      (eventually_of_mem ((cartTile .inner).isOpen.mem_nhds cart_zero_mem)
        (fun _ hx => funext fun _ => speed_apply ht _ _ _ hx)) l).trans
      (Meter.moment_probe l m f ht)
  speed_sum ht _ _ h _ hx j := by
    rw [grad_eq ht _ _ hx]
    exact (sum_apply (sum_grad ht h j) _).congr_fun fun _ => speed_apply ht _ _ _ hx

end Assemble

public theorem selfStep :
    WStep (ExteriorPotential.MulAPI) (Meters MetersLaw Operator : Laws) := by
  filter_upwards with p
  intros
  exact ⟨Meter.meters, Meter.law, Assemble.operator, Assemble.laws⟩

end HarmonicTransfer.PhysicalExtension

end

end OAI.MathematicalPhysics.NavierStokes
