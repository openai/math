module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIVSpaceComm
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para.Reader
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Pump
import Mathlib.Tactic.ScopedNS
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# The operator transport calculation

For our version of ADS. We estimate the transport
defect with the free generator (including the spatial lower-order
correction). Working in each wide anchor, there is cancellation
between the time derivative and a first correction from spatial
composition — exactly the Poisson transport law. The correction
survives because of scalar block structure at top order; there
is no need to track subprincipal symbols of the operators.

We will give the estimate globally; also some easy bounds on
the observables themselves. The contribution from the phase
is estimated separately (second half of the file):

* Treat one phase piece at a time; both products in the commutator
  can use the exact observable anchor at the phase frequency.
* A phase placed near a focus can have large Lipschitz cost, but the
  tag estimates on our order-one observables let us trade back this
  cost near the spatial support of the phase.
* We charge the defect to a simple clock, using one spike per piece
  for the inverse-radius costs, in the high-frequency regime.
* In the lower-frequency regime the phase terms are negligible by
  frequency support and time tails.

Finally we sum pieces and assemble all the transport estimates
(`Marker`) for use in solving for the wave.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

section
open scoped RealArith Ultra.Auction

open Micro hiding zoom
open RM Ultra Years Lamp Cups Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Action
open Action.Harness (sliceLower)
open scoped Tariff

section

/-! ## Exact anchors -/

/-- Hold signs fixed and change frequency by a bounded factor. -/
def Slim (X : Tool) : Prop :=
  ∀ j i, X.get j i ≠ 0 → j.2.1 = i.2.1 ∧
    slam j.1 ≤ 128 * slam i.1 ∧ slam i.1 ≤ 128 * slam j.1

theorem slim_narrow {X} (h : Harness.SliceNarrow X) : Slim X := by
  intro j i e
  obtain ⟨s, g⟩ := h e
  obtain ⟨g₁, g₂⟩ := abs_le.mp g
  exact ⟨s, by linarith only [g₁, g₂], by linarith only [g₁, g₂]⟩

/-- Put on signs so the principal symbol matches `flowHam`. -/
def signed (X : Tool) : Tool := Complex.I • motor X

theorem signed_get (X : Tool) (j i) :
    (signed X).get j i = j.2.1.val * X.get j i := by
  rw [signed, MatOp.smul_get, motor, turn, MatOp.diag_mul_get, twist,
    smul_eq_mul, ← mul_assoc, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

theorem Slim.sign {X} (h : Slim X) : Slim (signed X) :=
  fun j i e => h _ _ (fun z => e (by rw [signed_get, z, mul_zero]))

theorem Slim.anchor {X} (h : Slim X) (p) : Slim (anchor X p) :=
  fun j i e => h _ _ (fun z => e (by rw [anchor_get, z, zero_mul]))

theorem OnRim.slim [Request] [Design] [Moment] [Tempo] {hot t X}
    (h : OnRim hot t X) : Slim X :=
  fun j i e => let ⟨_, _, l, r, s⟩ := h j i e; ⟨s, l, r⟩

private theorem in_wide {p : ℝ} (hp : 0 < p) {x}
    (hl : p ≤ 256*x) (hr : x ≤ 256*p) : x ∈ Icc (p/2^100) (p*2^100) := by
  constructor <;> linarith only [hp, hl, hr]

/-- The contribution of one generator term to the defect,
inputting the signed Hamiltonian `U`. -/
def swing (U X : Tool) : Tool := Complex.I • (U ⊚ X - X ⊚ U)

theorem swing_signed (H X : Tool) :
    swing (signed H) X = X ⊚ motor H - motor H ⊚ X := by
  rw [swing, signed, MatOp.smul_mul, MatOp.mul_smul, ← smul_sub, smul_smul,
    Complex.I_mul_I, neg_smul, one_smul, neg_sub]

section
variable {p : ℝ} {i : Slot} (hp : 0 < p) (hi : slam i.1 ∈ Icc (p/2) (2*p))
include hp hi

private theorem col_anchor (Y : Tool) (j) : (anchor Y p).get j i = Y.get j i :=
  anchor_col Y hp j i (in_wide hp (by rarith [hi.1, hp]) (by rarith [hi.2, hp]))

private theorem mul_anchor (X : Tool) {Y} (h : Slim Y) (j) :
    (anchor X p ⊚ anchor Y p).get j i = (X ⊚ Y).get j i := by
  have e : (anchor Y p).col i = Y.col i := funext (col_anchor hp hi Y)
  rw [MatOp.mul_get, e, anchor_ap, MatOp.mul_get]
  · exact hp
  intro k hk
  obtain ⟨_, f, g⟩ := h _ _ hk
  exact in_wide hp (by rarith [hi.1, g]) (by rarith [hi.2, f])

private theorem swing_anchor {U X} (g : Slim U) (h : Slim X) (j) :
    (swing (anchor U p) (anchor X p)).get j i = (swing U X).get j i := by
  simp only [swing, MatOp.smul_get, MatOp.sub_get]
  rw [mul_anchor hp hi _ h, mul_anchor hp hi _ g]

end

/-- Input restricted to a dyadic annulus. -/
def annular (X : Tool) (p : ℝ) : Tool := X ⊚ ringOp ann p

theorem annular_get (X : Tool) (p) (j i) :
    (annular X p).get j i = X.get j i * ann (slam i.1/p) := MatOp.mul_diag_get ..

theorem annular_eq [Null.CutAPI] {X Y : Tool} {p : ℝ} (hp : 0 < p)
    (h : ∀ i, slam i.1 ∈ Icc (p/2) (2*p) → ∀ j, X.get j i = Y.get j i) :
    annular X p = annular Y p := by
  refine MatOp.ext fun j i => ?_
  rw [annular_get, annular_get]
  by_cases g : ann (slam i.1/p) = 0
  · simp [g]
  have r := ann_support g
  rw [h]
  exact ⟨by rarith [(le_div_iff₀ hp).mp r.1], (div_le_iff₀ hp).mp r.2⟩

/-! ## The free defect -/

section
variable [UIdx] [Kit] [Harness.Lower]

/-- Transport defect for the free generator. -/
def skid (t : ℝ) (X Y : Tool) : Tool :=
  Y + swing (signed (sliceH t)) X - swing (signed (sliceLower t)) X

theorem defect_split [Press] (v : Veil) (X Y : ℝ → Tool) (t : ℝ) :
    defect (gen v) X Y t = skid t (X t) (Y t) - swing (signed (v.space t)) (X t) := by
  simp only [skid, defect, gen, forceOp, swing_signed, motor, MatOp.mul_sub, MatOp.sub_mul]
  abel

end

/-! ## The signed Hamiltonians in anchor form -/

abbrev WaveMat := Matrix WaveIx WaveIx ℂ

private def polarity (j i : WaveIx) : ℂ :=
  if j.1 = i.1 then j.1.val else 0

/-- Insert sign and discard off-block entries. -/
private def polar (m : WaveMat) : WaveMat :=
  Matrix.of fun j i => polarity j i * m j i

private theorem polar_snap [HPeriod] [SnapAPI]
    {A p : Hy ℝ} {k : ℕ} {X : Hy Tool} {s : Hy SignSym}
    (h : Snap .space .base A p 1 1024 k (anchor X p) s) (hs : Ev (Slim X)) :
    Snap .space .base A p 1 1024 k (anchor (signed X) p) (fun x ξ => polar (s x ξ)) := by
  refine (Snap.cell_iff (by decide)).mpr fun j i => ?_
  have g := ((Snap.cell_iff (by decide)).mp h j i).smul (c := polarity j i) (.const _)
  simp only [one_mul] at g
  refine g.congr (hs.mono fun w => MatOp.ext fun k l => ?_) (.of_forall rfl)
  change polarity j i * (anchor X p).get (k.1, j) (l.1, i) =
    (anchor (signed X) p).get (k.1, j) (l.1, i)
  rw [anchor_get, anchor_get, signed_get, mul_assoc]
  by_cases v : X.get (k.1, j) (l.1, i) = 0
  · rw [v, zero_mul, mul_zero, mul_zero]
  · exact congrArg (· * _) (ite_eq_left (w _ _ v).1)

private theorem polar_comm (m : WaveMat) (χ) (a : Mark) (p x ξ) :
    polar m * focus χ a p x ξ = focus χ a p x ξ * polar m := by
  rw [focus, mul_smul_comm, smul_mul_assoc, zoom]
  refine congrArg (_ • ·) (Matrix.ext fun j i => ?_)
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, polar, Matrix.of_apply, polarity]
  split
  · rename_i e; rw [e]; exact mul_comm ..
  · rw [zero_mul, mul_zero, zero_mul]

section
variable [Request] [Design] [Scene]

def stream [WGeo.Yard] [UIdx] (t p : ℝ) (x : S3) (ξ : V 3) : WaveMat :=
  plate (rad ξ) • flowHam t p x ξ

private theorem polar_ham [UIdx] [Stage] [WGeo.Yard]
    (hb : ∀ z, bothMetric z = WGeo.Yard.dome z)
    (t p : ℝ) (x ξ) :
    polar (ringSym plate p (fun x => Harness.ham (t, x)) x ξ) = stream t p x ξ := by
  refine Matrix.ext fun j i => ?_
  rw [polar, Matrix.of_apply, ringSym, Matrix.smul_apply, mul_smul_comm, stream, Matrix.smul_apply]
  congr 1
  rw [Harness.ham, hb, flowHam, senseDiag]
  by_cases e : j = i
  · subst i
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, WGeo.Ray.Ham,
      Complex.ofReal_mul, polarity, ite_eq_left rfl]
  · rw [Matrix.diagonal_apply_ne _ e, Matrix.diagonal_apply_ne _ e, mul_zero]

variable [Kit]

theorem slim_H [Stage] [Harness.Path] (t : Hy ℝ) : Ev (Slim (sliceH t)) :=
  Harness.Path.tension.regular.mono fun h => slim_narrow (h.snarrow t)

theorem slim_lower [Harness.Lower] [Harness.Precise] (t : Hy ℝ) :
    Ev (Slim (sliceLower t)) :=
  Harness.Precise.regular.mono fun h => slim_narrow (h.snarrow t)

variable [SpatAPI] [SnapAPI] {p : Hy ℝ}

theorem stream_snap [Stage] [Harness.Path] [WGeo.Yard] [Soft.Geo.Match]
    (t : Hy ℝ) (hp : Ev (1 ≤ p)) :
    Snap .space .base p p 1 1024 2 (anchor (signed (sliceH t)) p) (stream t p) := by
  have h := (Harness.Path.tension.roll t).right plate_cut hp 1024
  simp only [one_mul, Real.rpow_one] at h
  exact (polar_snap h (slim_H t)).congr (.of_forall rfl)
    (Soft.Geo.Match.both.mono fun e => funext₂ (polar_ham e t p))

private theorem lower_snap [Harness.Lower] [Harness.Precise] (t : Hy ℝ) (hp : Ev (1 ≤ p)) :
    ∃ s : Hy SignSym, Snap .space .base 1 p 1 1024 1 (anchor (signed (sliceLower t)) p)
      (fun x ξ => polar (s x ξ)) := by
  obtain ⟨_, a⟩ := Harness.Precise.roll
  have h := (a t).right plate_cut hp 1024
  simp only [one_mul, Real.rpow_zero] at h
  exact ⟨_, polar_snap h (slim_lower t)⟩

end

/-! ## Poisson transport on the annulus -/

section
open Topology Filter
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Mul E]

private theorem poisson_congr {ξ : V 3} {a b a' b' : S3 → V 3 → E}
    (ha : ∀ x, a x =ᶠ[𝓝 ξ] a' x)
    (hb : ∀ x, b x =ᶠ[𝓝 ξ] b' x) (x : S3) :
    spatialPoisson a b x ξ = spatialPoisson a' b' x ξ := by
  simp only [spatialPoisson, pd, (ha x).fderiv_eq, (hb x).fderiv_eq,
    show ∀ x, a x ξ = a' x ξ from fun x => (ha x).eq_of_nhds,
    show ∀ x, b x ξ = b' x ξ from fun x => (hb x).eq_of_nhds]

end

variable [Request] [Design] [Scene]

section
variable [UIdx] [WGeo.Yard]

/-- Principal term from the Hamiltonian's contribution to the defect. -/
def resonance (t p : ℝ) (a : Mark) : SignSym :=
  Complex.I • (Complex.I * p)⁻¹ • spatialPoisson (stream t p) (focus plate a p)

open Filter Topology

private theorem resonance_eq [Pace] {hot} {a da}
    (h : RayLaw hot a da) {t p} (ht : t ∈ hours) (hp : 1 ≤ p)
    (x : S3) {ξ} (w : rad ξ ∈ Icc (1/2) 2) :
    focus plate (da t) p x ξ + resonance t p (a t) x ξ = 0 := by
  have n : ξ ≠ 0 := by
    intro e; rw [e, rad_zero] at w; norm_num at w

  have near : ∀ᶠ ζ in 𝓝 ξ, plate (rad ζ) = 1 := by
    have a : (1:ℝ)/2^200 < 1/2 := by norm_num
    have b : (2:ℝ) < 2^200 := by norm_num
    exact (continuous_rad.continuousAt.eventually
      (Icc_mem_nhds (a.trans_le w.1) (w.2.trans_lt b))).mono fun _ => plate_one
  have he : spatialPoisson (stream t p) (focus plate (a t) p) x ξ =
      (-p) • zoom (da t) p x ξ := by
    rw [← h.transport t ht x ξ n p hp]
    apply poisson_congr
    · exact fun _ => near.mono (fun _ e => by rw [stream, e, one_smul])
    · exact fun _ => near.mono (fun _ e => by rw [focus, e, one_smul])
  have f : Complex.I * ((Complex.I * p)⁻¹ * (-p : ℂ)) = -1 := by
    have v : (p:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le hp).ne'
    rw [mul_neg, mul_neg, mul_left_comm, inv_mul_cancel₀ (mul_ne_zero Complex.I_ne_zero v)]
  simp only [resonance, Pi.smul_apply, he]
  rw [focus, near.self_of_nhds, one_smul, ← Complex.coe_smul (-p),
    Complex.ofReal_neg, smul_smul _ (-p : ℂ), smul_smul, f, neg_one_smul, add_neg_cancel]

end

/-! ## Single-frequency estimates -/

section
variable {t p : Hy ℝ} {X : Hy Tool} {a : Hy Mark} {A : Hy ℝ}

section
variable [SnapAPI] [SpatAPI] [Kit]

private theorem lower_swing [Harness.Lower] [Harness.Precise] (hp : Ev (1 ≤ p))
    (h : Snap .space .base A p 1 4096 2 X (focus plate a p)) (t : Hy ℝ) :
    Snap .space .base A p 1 512 1 (swing (anchor (signed (sliceLower t)) p) X) 0 := by
  obtain ⟨_, g⟩ := lower_snap t hp
  have s : Snap .space .base A p 1 576 1 X (focus plate a p) :=
    h.adjust hp .rfl .rfl (by decide) (by decide)
  have b := g.lower hp (show 576 ≤ 1024 by decide)
  have l := Snap.mul (n := 512) b s (.one hp)
  have r := Snap.mul (n := 512) s b (.one hp)
  simp only [one_mul] at l
  simp only [mul_one] at r
  have w := (l.sub r (by decide)).smul (c := Complex.I) (.const _)
  simp only [one_mul] at w
  refine w.congr (.of_forall rfl) (.of_forall (funext₂ fun _ _ => ?_))
  simp only [Pi.smul_apply, Pi.sub_apply]
  rw [polar_comm, sub_self, smul_zero]
  rfl

variable [Stage] [Harness.Path] [WGeo.Yard] [Soft.Geo.Match]

private theorem ham_swing (hp : Ev (1 ≤ p))
    (h : Snap .space .base A p 1 4096 2 X (focus plate a p)) (hs : Ev (Slim X)) (t : Hy ℝ) :
    Snap .space .base A p 1 512 1 (swing (anchor (signed (sliceH t)) p) X)
      (resonance t p a) := by
  suffices c : Snap .space .base (p*A*(1/p)) p 1 512 1
      (anchor (signed (sliceH t)) p ⊚ X - X ⊚ anchor (signed (sliceH t)) p)
      ((Complex.I * p)⁻¹ • spatialPoisson (stream t p) (focus plate a p)) by
    refine (c.smul (c := Complex.I) (.const _)).mono (same_fee (hp.mono fun hp => ?_))
    rw [one_mul, mul_comm p, mul_assoc, one_div, mul_inv_cancel₀
      (zero_lt_one.trans_le hp).ne', mul_one]
  refine Snap.comm_index Prod.fst ((stream_snap t hp).lower hp (by decide))
    (h.lower hp (by decide)) (.one hp) ?_ ?_ ?_
  · exact .of_forall fun _ _ _ _ e => ⟨by
      rw [stream, flowHam, Matrix.smul_apply, Matrix.diagonal_apply_ne _ e, smul_zero],
      focus_off _ _ _ _ _ _ _ e⟩
  · exact .of_forall fun _ _ _ _ e => ⟨by
      simp only [stream, flowHam, Matrix.smul_apply, Matrix.diagonal_apply_eq, e],
      focus_diag _ _ _ _ _ _ _ e⟩
  · filter_upwards [hs, slim_H t] with _ g h j i e
    exact ⟨not_ne_iff.mp (fun w => e ((h.sign.anchor p) j i w).1),
      not_ne_iff.mp (fun w => e (g j i w).1)⟩

end

section
variable [SnapAPI] [SpatAPI] [Null.CutAPI] {s : Hy SignSym} (hp : Ev (1 ≤ p))
include hp

private theorem annular_snap (h : Snap .space .base A p 1 512 1 X s) :
    Snap .space .base A p 1 448 1 (annular X p) (fun x ξ => ann (rad ξ) • s x ξ) := by
  have g := Snap.mul (n := 448) h (ann_cut.snap hp _) (.one hp)
  simp only [mul_one, mul_smul_comm] at g
  exact g

variable [KernelAPI]

private theorem annular_gain (h : Snap .space .base A p 1 512 1 X s)
    (hs : Ev (∀ x ξ, rad ξ ∈ Icc (1/2) 2 → s x ξ = 0)) :
    OMB .base 1 1 (annular X p) (A * (1/p)) := by
  have g : Snap .space .base A p 1 448 1 (annular X p) 0 := by
    refine (annular_snap hp h).congr (.of_forall rfl) (hs.mono fun hs => funext₂ fun x ξ => ?_)
    exact smul_eq_zero.mpr (or_iff_not_imp_left.mpr fun e => hs x ξ (ann_support e))
  exact (g.gain (n := 432) (.one hp)).omb (hp.mono (zero_lt_one.trans_le)) (by decide)

end

section

variable [SnapAPI] [SpatAPI] [KernelAPI] [Null.CutAPI]
  [Pace] {hot thick : Bool} {r : ℝ}

theorem Face.annular_bound (h : Face hot thick r 2 t X a) (hp : Ev (1 ≤ p)) :
    OMB .base 1 1 (annular X p) (cost thick r p) := by
  have hp' := hp.mono (zero_lt_one.trans_le)
  have g := annular_snap hp ((h.snap hp).adjust hp .rfl .rfl (by decide) (by decide))
  exact (g.swift.omb hp' (by decide)).congr (hp'.mono fun hp =>
    annular_eq hp (fun _ hi => col_anchor hp hi X))

variable [Kit] [Stage] [Harness.Path] [Harness.Lower] [Harness.Precise]
  [WGeo.Yard] [Soft.Geo.Match]
  {U V : Hy (ℝ → Tool)} {a da : Hy (ℝ → Mark)}

/-- Main single-frequency result on the free defect. -/
theorem Stamp.skid_slice (h : Stamp hot thick r U V a da)
    (ht : Ev (t ∈ hours)) (hp : Ev (1 ≤ p)) :
    OMB .base 1 1 (annular (skid t (U t) (V t)) p) (cost thick r p * (1/p)) := by
  have x := (h.face ht).snap hp
  have y := (h.face' ht).snap hp
  have xs := (h.face ht).support.mono OnRim.slim
  have g := ((y.lower hp (by decide)).add
    (ham_swing hp x (xs.mono fun h => h.anchor p) t) (by decide)).sub
      (lower_swing hp x t) (by decide)
  refine (annular_gain hp g ?_).congr ?_

  · filter_upwards [h.law, ht, hp] with _ g ht hp x ξ w
    rw [sub_zero]
    exact resonance_eq g ht hp x w
  · filter_upwards [xs, hp, slim_H t, slim_lower t] with _ s hp l r
    have p0 := zero_lt_one.trans_le hp
    refine annular_eq p0 (fun _ hi _ => ?_)
    simp only [skid, MatOp.sub_get, MatOp.add_get]
    rw [col_anchor p0 hi, swing_anchor p0 hi l.sign s, swing_anchor p0 hi r.sign s]

end

/-! ## Restoring the operator -/

section
omit [Request] [Design] [Scene]
variable {b : Budget} {ι : Type} [Nonempty ι]

theorem omb_uniform (s : Hy (ι → Prop)) (f : Hy (ι → Tool)) (g : Hy (ι → ℝ))
    (h : ∀ i : Hy ι, Ev (s i) → OMB b 1 1 (f i) (g i)) :
    ∃ C : Hy ℝ, C ≲[b] 1 ∧ Ev (0 < C) ∧
      Ev (∀ i, s i → MBd 1 1 (f i) (C * |g i|)) :=
  (opGauge_evValid 1 1).uniform s (fun i => (f i).run) g h

private theorem sum_bound {s : Hy (Finset ι)} {f : Hy (ι → Tool)}
    (hs : (↑s.card) ≲[b] 1)
    (h : ∀ i : Hy ι, Ev (i ∈ s) → OMB b 1 1 (f i) A) :
    OMB b 1 1 (∑ i ∈ s, f i) A := by
  obtain ⟨C, b, _, g⟩ := omb_uniform (fun i => i ∈ s) f (fun _ => A) h
  refine ⟨s.card * (C * |A|), ?_, ?_⟩
  · exact g.mono fun g => show MBd .. from
      (by simpa only [Finset.sum_const, nsmul_eq_mul] using MBd.sum g)
  · simpa only [one_mul] using hs.mul (GRel.scale b A)

end

section
variable [UIdx]

/-- Support of the input frequencies in a wide common strip. -/
def Grooved (hot : Bool) (X : Tool) : Prop :=
  ∀ j i, X.get j i ≠ 0 → slam i.1 ∈ Icc (lo hot / 256) (256 * m⁻¹ ^ 2)

variable {hot : Bool}

private theorem Grooved.restore [Null.CutAPI] {X} (h : Grooved hot X)
    (w : 2^100 * m⁻¹ ^ 2 ≤ Null.overflow/2) :
    ∑ p ∈ Null.dyads, annular X p = X := by
  refine MatOp.ext fun j i => ?_
  simp only [MatOp.sum_get, annular_get, ← Finset.mul_sum, ← Complex.ofReal_sum]
  by_cases e : X.get j i = 0
  · rw [e, zero_mul]
  rw [ann_sum, Complex.ofReal_one, mul_one]
  refine ⟨one_le_slam _, (h j i e).2.trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (by norm_num : (256:ℝ) ≤ 2^100)
    (sq_nonneg _)).trans w

private theorem Grooved.zone [Null.CutAPI] {X} (h : Grooved hot X)
    {p : ℝ} (hp : 0 < p) (hz : annular X p ≠ 0) :
    lo hot ≤ 512*p ∧ p ≤ 512*m⁻¹^2 := by
  contrapose! hz
  refine MatOp.ext fun j i => not_ne_iff.mp fun e => ?_
  rw [annular_get, MatOp.zero_get, mul_ne_zero_iff, Complex.ofReal_ne_zero] at e
  obtain ⟨l, r⟩ := h j i e.1
  have a := ann_support e.2
  have b := (le_div_iff₀ hp).mp a.1
  have c := (div_le_iff₀ hp).mp a.2
  exact (not_lt.mpr (by rarith [b, r])) (hz (by rarith [l, c]))

private theorem Grooved.add {X Y} (h : Grooved hot X) (g : Grooved hot Y) :
    Grooved hot (X + Y) := by
  intro j i e
  rw [MatOp.add_get] at e
  by_cases f : X.get j i = 0
  · rw [f, zero_add] at e; exact g _ _ e
  exact h _ _ f

private theorem Grooved.neg {X} (h : Grooved hot X) : Grooved hot (-X) :=
  fun _ _ e => h _ _ (fun z => e (by rw [MatOp.neg_get, z, neg_zero]))

variable [Pace] {X : Tool} {s : ℝ}
  (h : OnRim hot s X) (r : BandRoom hot) (hs : s ∈ hours)
include h r hs

private theorem OnRim.grooved : Grooved hot X := by
  intro j i e
  obtain ⟨l, u⟩ := track_upper r hs (h j i e).2.1
  exact ⟨by rarith [l, r.low], by rarith [u, sq_nonneg m⁻¹]⟩

private theorem OnRim.grooved_swing {H} (g : Slim H) : Grooved hot (swing H X) := by
  intro j i e
  by_cases f : (H ⊚ X).get j i = 0
  · have y : (X ⊚ H).get j i ≠ 0 :=
      fun z => e (by rw [swing, MatOp.smul_get, MatOp.sub_get, f, z, sub_self, smul_zero])
    obtain ⟨k, x, z⟩ := Null.exists_of_mul_ne y
    obtain ⟨l, u⟩ := track_upper r hs (h _ _ x).2.1
    obtain ⟨_, a, b⟩ := g _ _ z
    exact ⟨by rarith [l, r.low, a], by rarith [b, u, sq_nonneg m⁻¹]⟩
  obtain ⟨_, _, x⟩ := Null.exists_of_mul_ne f
  exact h.grooved r hs _ _ x

end

variable {hot thick : Bool} {r : ℝ}
variable [Sparse] [Null.CutAPI] [Null.DyadAPI]

private theorem restore (h : Ev (Grooved hot X))
    (g : ∀ p : Hy ℝ, Ev (1 ≤ p) → Ev (lo hot ≤ 512*p ∧ p ≤ 512*m⁻¹^2) →
      OMB .base 1 1 (annular X p) A) : OMB faint 1 1 X A := by
  refine (sum_bound (f := fun p => annular X p) Null.dyads_card
    (fun p hp => ?_)).congr ((h.and overflow_room).mono fun w => w.1.restore w.2)
  by_cases e : Ev (annular X p ≠ 0)
  · have php := hp.mono fun hp => (Null.dyads_size hp).1
    refine (g p php ?_).mono (Budget.base_le _)
    filter_upwards [h, e, php] with _ h e p
    exact h.zone (zero_lt_one.trans_le p) e
  exact RMB.zero.congr ((ev_not.mpr e).mono fun e => (not_ne_iff.mp e).symm)

variable [Pace] [Timing] [SnapAPI] [KernelAPI] [SpatAPI]

theorem Face.bound (h : Face hot thick r 2 t X a) :
    OMB faint 1 1 X (cost thick r (m⁻¹^2)) := by
  refine restore (hot := hot) ?_
    (fun p hp hz => (h.annular_bound hp).trans (.mul .rfl ?_))
  · filter_upwards [h.support, bandRoom hot, h.hour] with _ g r ht
    exact g.grooved r ht
  · cases thick
    · exact .rfl
    · exact .trans (.of_le (hp.mono (zero_le_one.trans)) hz.right)
        (Budget.of_bound _ (.const_mul _ .rfl))

section
variable [Kit] [Stage] [Harness.Path] [Harness.Lower] [Harness.Precise]
  [WGeo.Yard] [Soft.Geo.Match] {U V : Hy (ℝ → Tool)} {a da : Hy (ℝ → Mark)}

/-- Global bound on the free defect. -/
theorem Stamp.skid_bound (h : Stamp hot thick r U V a da) (ht : Ev (t ∈ hours)) :
    OMB faint 1 1 (skid t (U t) (V t)) (cost thick r (lo hot) * (1/lo hot)) := by
  refine restore (hot := hot) ?_
    (fun p hp hz => (h.skid_slice ht hp).trans ?_)
  · filter_upwards [(h.face ht).support, (h.face' ht).support, ht,
      bandRoom hot, slim_H t, slim_lower t] with _ g g' ht r x y
    rw [skid, sub_eq_add_neg]
    exact ((g'.grooved r ht).add (g.grooved_swing r ht x.sign)).add
      (g.grooved_swing r ht y.sign).neg

  · have hp' := hp.mono (zero_lt_one.trans_le)
    simp only [cost, mul_assoc]
    apply Budget.Bound.mul .rfl
    cases thick
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      refine .trans (.of_le (hp'.mono fun hp => by positivity) ?_)
        (Budget.of_bound _ (.const_mul 512 .rfl))
      filter_upwards [hp', hz] with _ hp hz
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hp (lo_pos hot), one_mul]
      exact hz.1
    · exact same_fee (hp'.mono fun hp => by
        simp only [↓reduceIte, one_div, mul_inv_cancel₀ hp.ne', mul_inv_cancel₀ (lo_pos hot).ne'])

end

end
end

/-! ## The allowances -/

variable [Request] [Design]

/-- Which observables to charge. -/
inductive Count : Bool → Bool → ℝ → Prop
  | angle (hot) : Count hot false angleRate
  | bin : Count true false binRate
  | distance (hot) : Count hot true Optic.tau

section
variable [Moment]

def peak (hot : Bool) := if hot then m⁻¹ * N ^ (-0.98 : ℝ) else 1

def chargeRate (hot thick : Bool) := if thick then zfee hot else fee hot

def phaseRate (hot : Bool) := if hot then N ^ (0.03 : ℝ) else 1

/-- Depth loss in the symbol costs, without a factor of frequency. -/
def loss (r : ℝ) := N ^ (10 ^ 9 * r)

theorem peak_pos (hot) : 0 < peak hot := by
  rw [peak]
  split
  · exact mul_pos (inv_pos.mpr m_pos) (Real.rpow_pos_of_pos N_pos _)
  exact zero_lt_one

theorem chargeRate_pos (hot thick) : 0 < chargeRate hot thick := by
  rw [chargeRate]
  split
  · exact zfee_pos _
  exact fee_pos _

theorem phaseRate_pos (hot) : 0 < phaseRate hot := by
  rw [phaseRate]
  split
  · exact Real.rpow_pos_of_pos N_pos _
  exact zero_lt_one

theorem loss_pos (r) : 0 < loss r := Real.rpow_pos_of_pos N_pos _

end

open scoped Years.TimePrice
attribute [local price_rule peak] peak_pos
attribute [local price_rule chargeRate] chargeRate_pos
attribute [local price_rule phaseRate] phaseRate_pos
attribute [local price_rule loss] loss_pos

variable [Scene] {hot thick : Bool} {r : ℝ}

section
variable [Sparse]

theorem pay_clock (hot) :
    Ev (1 ≤ peak hot ∧ fee hot ≤ phaseRate hot ∧ 1 ≤ phaseRate hot ∧
      phaseRate hot * Real.sqrt (peak hot) ≤ budget hot) := by
  cases hot <;>
    simp only [peak, phaseRate, budget, lo, fee, launchError, Bool.false_eq_true, ↓reduceIte] <;>
      price []

theorem coarse_chargeRate (hot thick) : 1 ≲[coarse] chargeRate hot thick := by
  cases thick <;> cases hot <;>
    simp only [chargeRate, zfee, fee, launchError, Bool.false_eq_true, ↓reduceIte] <;> price [huge.same_poly.1]

theorem Count.small (h : Count hot thick r) :
    Ev (loss r ≤ N ^ (0.0001 : ℝ)) := by
  cases h <;> simp only [loss, angleRate, binRate, Optic.tau] <;> price []

theorem Count.free (h : Count hot thick r) :
    cost thick r (lo hot) * (1 / lo hot) ≲[faint] chargeRate hot thick := by
  cases h <;> try cases hot
  all_goals
    simp only [chargeRate, cost, zfee, fee, lo, angleRate, binRate, Optic.tau, launchError,
      Bool.false_eq_true, ↓reduceIte]
    price []

end

/-! ## A clock paying for active phases

We use a single time-dependent cost for the defect, Integrable
with small mass, but which can afford inverse-radius costs near
the central times in the high-frequency case. This is important
also for spacetime L² estimates from the evolution.
-/

open MeasureTheory

variable [Pace]

section
variable [UIdx]

/-- Interval supporting one spike. -/
private def bed (v : PartVeil) :=
  Icc (fold v.tc - 2*v.R) (fold v.tc + 2*v.R)

private def spike (hot : Bool) (v : PartVeil) : ℝ → ℝ :=
  (bed v).indicator (fun _ => if hot then v.R⁻¹ else 0)

/-- Baseline 1 plus the spikes. -/
private def meter (hot : Bool) : Veil → ℝ → ℝ
  | [] => 1
  | w :: v => spike hot w + meter hot v

/-- Internal bounds on the clock. -/
private structure MeterOK (hot : Bool) (v : Veil) : Prop where
  low (t : ℝ) : 1 ≤ meter hot v t
  spike (t : ℝ) (w : PartVeil) (hw : w ∈ v) : Para.spike hot w t ≤ meter hot v t
  high (t : ℝ) : meter hot v t ≤ 1 + v.length * peak hot
  int : IntegrableOn (meter hot v) hours
  mass : ∫ t in hours, meter hot v t ≤ 2*noon + 4*v.length

private theorem meter_ok (hn : 0 ≤ noon) (v : Veil)
    (h : ∀ w ∈ v, 0 < w.R ∧ w.R⁻¹ ≤ peak true) : MeterOK hot v := by
  have c (z : ℝ) : IntegrableOn (fun _ => z) hours :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  induction v with
  | nil =>
    refine ⟨fun _ => le_rfl, by simp, by simp [meter], c 1, ?_⟩
    simp [meter, hours, Real.volume_real_Icc, hn]
  | cons w v ih =>
    have m := ih fun z hz => h z (List.mem_cons_of_mem w hz)
    obtain ⟨wp, wq⟩ := h w List.mem_cons_self
    have g (t) : spike hot w t ∈ Icc 0 (peak hot) := by
      have z := left_mem_Icc.mpr (peak_pos hot).le
      rw [spike, indicator]
      split
      · cases hot
        · exact z
        · exact ⟨(inv_pos.mpr wp).le, wq⟩
      · exact z
    have iw : IntegrableOn (spike hot w) hours := (c _).indicator measurableSet_Icc
    refine ⟨fun t => (m.low t).trans (le_add_of_nonneg_left (g t).1), ?_, ?_, iw.add m.int, ?_⟩
    · intro t z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact le_add_of_nonneg_right (zero_le_one.trans (m.low t))
      · exact (m.spike t z hz).trans (le_add_of_nonneg_left (g t).1)
    · intro t
      rw [meter, Pi.add_apply, List.length_cons, Nat.cast_add, Nat.cast_one]
      rarith [(g t).2, m.high t]

    · have mw : (∫ t in hours, spike hot w t) ≤ 4 := by
        rw [spike, bed, setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul]
        split
        · rw [← div_eq_mul_inv, div_le_iff₀ wp]
          apply (measureReal_mono inter_subset_right
            isCompact_Icc.measure_lt_top.ne).trans
          rw [Real.volume_real_Icc]; exact max_le (by rarith) (by positivity)
        · norm_num
      rw [meter, integral_add' iw m.int, List.length_cons, Nat.cast_add, Nat.cast_one]
      rarith [mw, m.mass]

private theorem MeterOK.near (r : Wrap) {v w t} (m : MeterOK true v)
    (hw : w ∈ v) (hR : w.R ≤ 1) (ht : t ∈ hours) (hn : arc t w.tc ≤ 2*w.R) :
    w.R⁻¹ ≤ meter true v t := by
  rw [arc_comm, arc] at hn
  obtain ⟨lo, hi⟩ := abs_le.mp hn
  have b : |fold (w.tc-t) + t| < Yperiod / 2 := by
    rw [abs_lt]
    constructor <;> rarith [lo, hi, hR, ht.1, ht.2, r.late, r.room]
  have f := fold_self b
  rw [fold_fold_add, sub_add_cancel] at f
  have h : t ∈ bed w := by
    rw [bed, f]
    exact ⟨by rarith [hi], by rarith [lo]⟩
  have g := m.spike t w hw
  rw [Para.spike, indicator_of_mem h] at g
  exact g

end

variable [Sparse] [Timing]
  {v : Hy Veil} {w : Hy PartVeil} {t : Hy ℝ}

private theorem pay (hm : Ev (MeterOK hot v)) (hl : (↑v.length) ≲[faint] 1)
    {x : Hy Signal} (hx : Ev (Narrow hours x))
    {a : Hy ℝ} (ha : Ev (0 ≤ a))
    (h : ∀ t : Hy ℝ, Ev (t ∈ hours) →
      wnorm 1 (x t) ≲[faint] a * meter hot v t) :
    Cost a (a * Real.sqrt (peak hot)) x := by
  obtain ⟨C, hc, Cp, g⟩ := GRel.uniform (fun t => t ∈ hours) (fun t => wnorm 1 (x t))
    (fun t => a * meter hot v t) h
  have b : Ev (mass hours x ≤ C*a * (2*noon + 4*v.length) ∧
      bulk hours x ^ 2 ≤ C*a * (1+v.length * peak hot) * mass hours x) := by
    filter_upwards [hx, hm, Cp, g, wrap, ha] with _ hx m cp g r ha
    have d := mul_nonneg cp.le ha
    have f (t) (ht : t ∈ hours) : wnorm 1 (x t) ≤ C*a * meter hot v t := by
      have e := g t ht
      rw [abs_of_nonneg (mul_nonneg ha (zero_le_one.trans (m.low t))), ← mul_assoc] at e
      exact (le_abs_self _).trans e
    have l := hx.mass_bound r.window (m.int.const_mul (C*a)) f
    rw [integral_const_mul] at l
    exact ⟨l.trans (mul_le_mul_of_nonneg_left m.mass d), hx.bulk_sq_bound r.window
      (fun t ht => (f t ht).trans (mul_le_mul_of_nonneg_left (m.high t) d))⟩

  have bm := Budget.Bound.of_le (b := faint) (.of_forall (mass_nonneg ..)) b.left
  have bs := Budget.Bound.of_le (b := faint) (.of_forall (sq_nonneg _)) b.right
  have pk := (pay_clock hot).left
  exact ⟨hx, by aprice [bm, hc, hl, noon_sub], by aprice [bs, bm, hc, hl, noon_sub, pk]⟩

variable [Span]

/-! ## A piece at full horizon -/

structure Stick (w : Hy PartVeil) : Prop where
  full : Ev (tT = fullT)
  basic : PartVeil.Basic w
  placed : PartVeil.Placed w

/-- Allowed enlargement for the tag radius near a focus. -/
private def slack [UIdx] := N ^ (0.002 : ℝ)

attribute [local price_def] slack

section Stick

variable (h : Stick w)
include h

private theorem Stick.room :
    Ev (1 ≤ w.p ∧ w.R⁻¹ ≤ peak true ∧ Optic.A ≤ w.R * slack ∧ 1 ≤ w.p * w.R) := by
  have := good h.full
  simp only [peak, ↓reduceIte]
  have a : Ev (1 ≤ w.p ∧ 1 ≤ w.p * w.R) := by
    price [h.basic.p_pos, h.basic.R_pos, h.basic.high, h.basic.R_le]
  have low : N ≲[faint] P w.tc * w.R := h.placed.R_low
  refine a.left.and (ev_and.mpr ⟨?_, ev_and.mpr ⟨?_, a.right⟩⟩)
  all_goals price [h.basic.R_pos, low,
    (Timing.envelope w.tc).left, (Timing.envelope w.tc).right.left]

private theorem Stick.chilly (ht : Ev (t ∈ hours)) (hn : Ev (arc t w.tc ≤ 2*w.R)) :
    Ev (∀ z ∈ track false (10^6) t, z < w.p/32) := by
  have := good h.full
  have near : Ev (|foldTime (t-w.tc)| ≤ d ^ (-4:ℝ)) := by
    change Ev (arc t w.tc ≤ _)
    price [hn, h.basic.R_pos, h.basic.R_le]
  have f : Ev (P t = N ^ b * m⁻¹ * Real.exp (-sigma*t)) :=
    (ht.and (slope h.full)).mono fun ⟨e, g⟩ =>
      g t ⟨by rarith [e.1], by rarith [e.1, e.2]⟩

  have hi : Ev (10^6 * Optic.weHigh false * Real.exp (-sigma*t) < w.p/32) := by
    simp only [Optic.weHigh, Bool.false_eq_true, ↓reduceIte]
    have pos : Ev (0 < Real.exp (-sigma*t)) := .of_forall (Real.exp_pos _)
    price [pos, f, (Timing.drift t w.tc near).left, h.placed.p_low,
      (Timing.envelope t).left, (Timing.envelope w.tc).left, h.basic.p_pos]
  exact hi.mono fun g _ hz => hz.2.trans_lt g

end Stick

section
omit [Pace] [Sparse] [Timing] [Span]

private abbrev Paid (X : Hy Tool) (A : Hy ℝ) := OMB faint 1 1 X A
private abbrev RoughCost (X : Hy Tool) := OMB coarse 1 1 X 1
private abbrev Dust (X : Hy Tool) := RMB coarse.Little 1 1 X 1

private theorem dusty {X : Hy Tool} {A : Hy ℝ}
    (h : Dust X) (hA : 1 ≲[coarse] A) : Paid X A := by
  obtain ⟨t, g, b⟩ := h.trans hA
  exact ⟨t, g, by aprice [b]⟩

private theorem roughCost {X : Hy Tool} {A : Hy ℝ}
    (h : Paid X A) (hA : A ≲[coarse] 1) : RoughCost X :=
  (h.mono (Budget.subpow_le_poly ..)).trans hA

end

/-! ## Contribution of the phase

We handle the commutator and also charge the left action of the
phase on order-zero observables. The analysis is by pieces of
the phase, each at a frequency scale and near a given central time.
We will use the observable's exact anchor to handle both
compositions within this one scale.
-/

def interaction (W X : Tool) := W ⊚ X - X ⊚ W

section
omit [Sparse] [Timing] [Span]
variable [Press] [UIdx]

private theorem interactions_equal (w : PartVeil) (hp : 0 < w.p)
    {U} (h : Rim hot U) (g : Press.Rules) {s} (hs : s ∈ hours) :
    interaction (w.space s) (anchor (U s) w.p) = interaction (w.space s) (U s) := by
  have f {z} (hz : z ∈ Icc (w.p/32) (32*w.p)) := in_wide (x := z) hp
    (by rarith [hz.1, hp]) (by rarith [hz.2, hp])
  unfold interaction
  refine congrArg₂ _ (h.mul_anchor hs hp _ (fun _ _ e =>
    f (g.piece_space _ _ e).band_in)) (MatOp.ext fun _ _ => ?_)
  rw [MatOp.mul_get, MatOp.mul_get, anchor_ap _ hp]
  exact fun _ e => f (g.piece_space _ _ e).band_out

private theorem products_zero {w : PartVeil} {s X} (h : OnRim false s X) (g : Press.Rules)
    (sep : ∀ z ∈ track false (10^6) s, z < w.p/32) :
    interaction (w.space s) X = 0 ∧ w.space s ⊚ X = 0 := by
  have l : w.space s ⊚ X = 0 := by
    refine MatOp.ext fun _ _ => not_ne_iff.mp fun e => ?_
    obtain ⟨_, e, f⟩ := Null.exists_of_mul_ne e
    exact (sep _ (h _ _ f).1).not_ge (g.piece_space _ _ e).band_in.1

  have r : X ⊚ w.space s = 0 := by
    refine MatOp.ext fun _ _ => not_ne_iff.mp fun e => ?_
    obtain ⟨_, f, e⟩ := Null.exists_of_mul_ne e
    exact (sep _ (h _ _ f).2.1).not_ge (g.piece_space _ _ e).band_out.1
  exact ⟨by rw [interaction, l, r, sub_self], l⟩

end

variable [Press] [PressAPI]

section
variable [BaseAPI] [TimeAPI]

omit [Timing] [TimeAPI] in
private theorem Stick.uncovered (h : Stick w) (t : Hy ℝ) :
    Dust ((1 - tagOp (w.R * slack)) ⊚ w.space t) ∧
    Dust (w.space t ⊚ (1 - tagOp (w.R * slack))) := by
  simp only [tagOp]
  simp_rw [← sscalarOp_one, ← map_sub]
  have rpos : Ev (0 < w.R * slack) := by price [h.basic.R_pos]
  apply PressAPI.placed_space h.basic h.placed
  · exact rpos.mono fun h =>
      (continuous_one.sub (Complex.continuous_ofReal.comp (weight_continuous h))).measurable
  · filter_upwards [rpos] with _ hp x
    rw [Pi.sub_apply, Pi.one_apply, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by rarith [weight_le hp x], by rarith [weight_pos hp x]⟩
  · have s : Ev (w.R * N ^ (0.001 : ℝ) ≤ w.R * slack) := by price [h.basic.R_pos]
    filter_upwards [rpos, s] with _ hp s x hx
    rw [Pi.sub_apply, Pi.one_apply, weight_eq hp (hx.trans s), Complex.ofReal_one, sub_self]

omit [Timing] in
private theorem Stick.excess (h : Stick w) (t : Hy ℝ) {X : Hy Tool} (g : RoughCost X) :
    let T : Hy Tool := tagOp (w.R * slack)
    Dust (interaction (w.space t) X -
      (w.space t ⊚ (T ⊚ X) - (X ⊚ T) ⊚ w.space t)) := by
  intro T
  have f := ((h.uncovered t).2.mul g).sub (g.mul_right (h.uncovered t).1)
  simp only [mul_one] at f
  refine f.congr ?_
  filter_upwards [PressAPI.rules] with _ a
  have lt := a.local_piece w
  rw [(lt.slice_rowFin t).mul_assoc, ← (lt.slice_colFin t).mul_assoc]
  simp only [MatOp.sub_mul, MatOp.one_mul, MatOp.mul_sub, MatOp.mul_one,
    interaction, T]
  abel

end

/-! ### Single-scale phase commutator

We allow two representatives, with the same principal. They
can have the tag on different sides. -/

section
variable (h : Stick w)
include h

omit [Sparse] [Timing] in
private theorem Stick.bound (t : Hy ℝ) :
    Paid (w.space t) (N ^ (0.01 : ℝ) / w.R) :=
  RMB.of_mbd ((PressAPI.bound_space h.basic).mono fun g => g _)

omit [PressAPI] [Press] in
private theorem Stick.range : SnapRange faint w.p w.R⁻¹ :=
  ⟨h.room.left, (h.basic.R_pos.and h.basic.R_le).mono fun g => (one_le_inv₀ g.1).mpr g.2,
    by aprice [h.basic.R_pos, h.basic.p_pos, h.room.right.right.right]⟩

variable [SnapAPI] [KernelAPI] [PressSpaceComm]
  {X Y : Hy Tool} {z : Hy SignSym} {A : Hy ℝ}

private theorem Stick.cross (t : Hy ℝ) (hA : Ev (0 ≤ A))
    (hx : Snap .space faint A w.p w.R⁻¹ 256 1 X z)
    (hy : Snap .space faint A w.p w.R⁻¹ 256 1 Y z)
    (hz : Ev (∀ x ξ j i, z x ξ j i ≠ 0 → j.1 = i.1)) :
    Paid (w.space t ⊚ X - Y ⊚ w.space t)
      (A / w.R * (N ^ (0.05 : ℝ) / (w.p * w.R))) := by
  have l := PressSpaceComm.comm h.basic t hA hx hz
  have d := hx.sub hy (by decide)
  simp only [sub_self] at d

  have b := ((d.gain (n := 240) h.range).omb h.basic.p_pos (by decide)).mul (h.bound t)
  refine (l.add (b.trans ?_)).congr (.of_forall (by intro; rw [MatOp.sub_mul]; abel))
  simp only [div_eq_mul_inv, mul_assoc]
  apply Budget.Bound.mul .rfl
  price [h.basic.p_pos, h.basic.R_pos]

end

section
omit [PressAPI] [Press] [Timing]
variable (h : Stick w) (k : Count true thick r)
include h k

private theorem Stick.pay_standard
    (hwide : thick = true → Ev (1 ≤ w.R * slack)) :
    cost thick r w.p / w.R * (N ^ (0.05 : ℝ) / (w.p * w.R)) ≲[faint]
      chargeRate true thick * w.R⁻¹ := by
  unfold cost
  change loss r * _ / _ * _ ≲[faint] _
  cases thick <;>
    simp only [chargeRate, fee, zfee, Bool.false_eq_true, ↓reduceIte]
  · price [k.small, h.basic.high, h.basic.R_pos, h.basic.p_pos]
  · price [k.small, hwide rfl, h.basic.R_pos, h.basic.p_pos]

private theorem Stick.pay_tagged (e : thick = true) :
    cost thick r w.p * (w.R * slack) / w.R * (N ^ (0.05 : ℝ) / (w.p * w.R)) ≲[faint]
      chargeRate true thick * w.R⁻¹ := by
  subst thick
  unfold cost
  change loss r * _ * _ / _ * _ ≲[faint] _
  simp only [chargeRate, zfee, ↓reduceIte]
  price [k.small, h.basic.R_pos, h.basic.p_pos]

end

omit [Press] [PressAPI] [Pace] [Timing] [Span] in
private theorem coarse_cost (k : Count hot thick r) {p : Hy ℝ} (hp : p ≲[coarse] 1) :
    cost thick r p ≲[coarse] 1 := by
  change loss r * _ ≲[coarse] 1
  have g : loss r ≲[coarse] 1 := by price [k.small, huge.same_poly.1]
  have f : (if thick then p else 1) ≲[coarse] 1 := by cases thick; exact .rfl; exact hp
  simpa only [one_mul] using g.mul f

variable [SnapAPI] [KernelAPI] [PressSpaceComm] [WGeo.Yard]
  {U V : Hy (ℝ → Tool)} {a da : Hy (ℝ → Mark)}

section

variable (s : Stamp true thick r U V a da) (k : Count true thick r)
  (ht : Ev (t ∈ hours)) (h : Stick w)
include s k ht h

private theorem hot_standard (hwide : thick = true → Ev (1 ≤ w.R * slack)) :
    Paid (interaction (w.space t) (anchor (U t) w.p)) (chargeRate true thick * w.R⁻¹) := by
  have x := ((s.face ht).snap h.range.hp).mono_budget (Budget.base_le faint)
  have y := x.adjust h.range.hp .rfl (.of_le (.of_forall zero_le_one) h.range.hr)
    (show 256 ≤ 4096 by decide) (show 1 ≤ 2 by decide)
  refine (h.cross t ?_ y y ?_).trans (h.pay_standard k hwide)
  · filter_upwards [h.basic.p_pos] with _ hp
    exact mul_nonneg (loss_pos r).le (by split <;> positivity)
  · exact .of_forall fun _ _ _ _ e =>
      congrArg Prod.fst (not_ne_iff.mp (fun d => e (focus_off _ _ _ _ _ _ _ d)))

private theorem hot_tagged [BaseAPI] [TimeAPI] (e : thick = true)
    (hpole : Ev (byPole t w.p (w.R * slack))) :
    Paid (interaction (w.space t) (anchor (U t) w.p)) (chargeRate true thick * w.R⁻¹) := by
  have x := (s.face ht).snap h.range.hp
  have xc := roughCost ((x.swift.omb h.basic.p_pos (by decide)).mono (Budget.base_le _))
    (coarse_cost k h.basic.p_poly)
  have wc : 1 ≲[coarse] w.R⁻¹ :=
    .of_le (.of_forall zero_le_one) h.range.hr
  have z := (coarse_chargeRate true thick).mul wc
  simp only [one_mul] at z
  have d := dusty (h.excess t xc) z
  obtain ⟨l, u⟩ := s.tagged e ht h.range.hp hpole
  have rt : (w.R * slack)⁻¹ ≲[.base] w.R⁻¹ := by price [h.basic.R_pos]
  refine (d.add ((h.cross t ?_
      ((l.adjust h.range.hp .rfl rt (by decide) le_rfl).mono_budget (Budget.base_le _))
      ((u.adjust h.range.hp .rfl rt (by decide) le_rfl).mono_budget (Budget.base_le _))
      ?_).trans (h.pay_tagged k e))).congr (.of_forall <| sub_add_cancel ..)
  · filter_upwards [h.basic.p_pos, pole_pos hpole] with _ hp hr
    exact mul_nonneg (mul_nonneg (loss_pos r).le (by split <;> positivity)) hr.le
  · exact .of_forall fun _ _ _ _ e => congrArg Prod.fst (not_ne_iff.mp
      (fun f => e (by beta_reduce; rw [Pi.smul_apply, Matrix.smul_apply, focus_off _ _ _ _ _ _ _ f, smul_zero])))

private theorem hot_active [BaseAPI] [TimeAPI]
    (hw : |Real.sin t| ≲[faint] w.R) :
    Paid (interaction (w.space t) (U t)) (chargeRate true thick * w.R⁻¹) := by
  refine RMB.congr (T := interaction (w.space t) (anchor (U t) w.p)) ?_ ?_
  · by_cases e : thick = true → Ev (1 ≤ w.R * slack)
    · exact hot_standard s k ht h e
    obtain ⟨e, n⟩ := Classical.not_imp.mp e
    refine hot_tagged s k ht h e (ev_and.mpr ⟨?_, ev_and.mpr
      ⟨(ev_not.mpr n).mono le_of_not_ge, ev_and.mpr ⟨h.room.right.right.left, ?_⟩⟩⟩)
    · price [h.basic.p_pos, h.basic.R_pos, h.room.right.right.right]
    · price [hw, h.basic.R_pos]
  · filter_upwards [h.basic.p_pos, s.rim, PressAPI.rules, ht] with _ hp r g ht
    exact interactions_equal w hp r g ht

end

variable [BaseAPI] [TimeAPI] [SpatAPI] [Null.CutAPI] [Null.DyadAPI]

private theorem piece_phase (s : Stamp hot thick r U V a da) (k : Count hot thick r)
    (ht : Ev (t ∈ hours)) (hm : Ev (MeterOK hot v))
    (hw : Ev (w ∈ v)) (h : Stick w) :
    Paid (interaction (w.space t) (U t)) (chargeRate hot thick * meter hot v t) ∧
    (thick = false → Paid (w.space t ⊚ U t) (phaseRate hot * meter hot v t)) := by
  have b := (s.face ht).bound
  by_cases dust : Dust (w.space t)
  · have u := roughCost b (coarse_cost k (by price [huge.same_poly.1]))
    have c : 1 ≲[coarse] meter hot v t :=
      .of_le (.of_forall zero_le_one) (hm.mono fun m => m.low t)
    have y := dust.mul u
    have x := y.sub (u.mul_right dust)
    simp only [one_mul] at x y
    have e : 1 ≲[coarse] phaseRate hot := .of_le (.of_forall zero_le_one)
      (pay_clock hot).right.right.left
    exact ⟨dusty x (by simpa only [one_mul] using (coarse_chargeRate hot thick).mul c),
      fun _ => dusty y (by simpa only [one_mul] using e.mul c)⟩
  have near : Ev (arc t w.tc ≤ 2*w.R) := by
    by_contra z
    exact dust (PressAPI.far h.basic ((ev_not.mpr z).mono le_of_not_ge))
  cases hot

  · have f : Ev (interaction (w.space t) (U t) = 0 ∧ w.space t ⊚ U t = 0) := by
      filter_upwards [(s.face ht).support, PressAPI.rules, h.chilly ht near] with _ u g z
      exact products_zero u g z
    exact ⟨RMB.zero.congr (f.left.mono Eq.symm), fun _ => RMB.zero.congr (f.right.mono Eq.symm)⟩
  · have sin : |Real.sin t| ≲[faint] w.R :=
      not_not.mp (fun n => dust (PressAPI.placed_tail h.basic h.placed n))
    have c : w.R⁻¹ ≲[faint] meter true v t := by
      refine .of_le (h.basic.R_pos.mono fun e => (inv_pos.mpr e).le) ?_
      filter_upwards [hm, wrap, hw, h.basic.R_le, ht, near] with _ m r i g l n
      exact m.near r i g l n
    refine ⟨(hot_active s k ht h sin).trans (.mul .rfl c), fun e => ((h.bound t).mul b).trans ?_⟩
    subst thick
    change _ * (loss r * 1) ≲[faint] _
    simp only [phaseRate, ↓reduceIte]
    price [k.small, c, h.basic.R_pos]

end

section

open Micro hiding zoom
open RM Ultra Years Lamp Cups Set
open scoped ContDiff Matrix Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Action

/-! ## Assembly of the estimates -/

private theorem slim_swing {X : Tool} (s : Slim X) (W : Tool) :
    swing (signed W) X = -motor (interaction W X) := by
  have c : X ⊚ turn = turn ⊚ X := by
    refine MatOp.ext fun j i => ?_
    rw [turn, MatOp.diag_mul_get, MatOp.mul_diag_get, mul_comm]
    by_cases e : X.get j i = 0
    · rw [e, mul_zero, mul_zero]
    rw [(s j i e).1]
  unfold turn at c
  rw [swing_signed, interaction, motor, motor,
    turn, ← MatOp.mul_diag_assoc, c, MatOp.diag_mul_assoc, MatOp.diag_mul_assoc,
    MatOp.mul_sub, neg_sub]

variable [Request] [Design] [Scene]

private theorem paid_motor {X : Hy Tool} {A : Hy ℝ} (h : Paid X A) : Paid (motor X) A := by
  have g : Paid turn 1 :=
    RMB.of_mbd (.of_forall (MBd.diag (by norm_num) (fun i => by simp [twist_norm])))
  have y := g.mul h
  simp only [one_mul] at y
  exact y

variable [Press] {v : Hy Veil}

omit [Request] [Design] [Scene] in
private theorem total_bound [UIdx] {t : ℝ} {f : Tool → Tool} (he : f 0 = 0)
    (hf : ∀ X Y, f (X + Y) = f X + f Y)
    (v : Veil) {b : ℝ} (h : ∀ w ∈ v, MBd 1 1 (f (w.space t)) b) :
    MBd 1 1 (f (v.space t)) (v.length * b) := by
  induction v with
  | nil =>
    rw [Veil.space_nil, Pi.zero_apply, he, List.length_nil, Nat.cast_zero, zero_mul]
    exact MBd.zero
  | cons w v ih =>
    rw [Veil.space_cons, Pi.add_apply, hf, List.length_cons, Nat.cast_add, Nat.cast_one,
      add_comm _ (1 : ℝ), add_mul, one_mul]
    exact (h w List.mem_cons_self).add (ih fun z hz => h z (List.mem_cons_of_mem w hz))

private theorem total_paid (hv : Veil.Basic v)
    (t : Hy ℝ) (f : Hy (Tool → Tool)) (he : Ev (f 0 = 0))
    (hf : Ev (∀ X Y, f (X + Y) = f X + f Y))
    {A : Hy ℝ} (h : ∀ w : Hy PartVeil, Ev (w ∈ v) → Paid (f (w.space t)) A) :
    Paid (f (v.space t)) A := by
  obtain ⟨C, b, _, g⟩ := omb_uniform (fun w => w ∈ v) (fun w => f (w.space t)) (fun _ => A) h

  refine ⟨v.length * (C * |A|), ?_, ?_⟩
  · filter_upwards [he, hf, g] with _ e a b
    exact total_bound e a v b
  · simpa only [one_mul] using hv.length.mul (GRel.scale b A)

variable [Pace] [WGeo.Yard] [Cups] [Span]
  {hot thick : Bool} {φ : Hy Signal} {q : Hy ℝ} (h : Fire hot v φ q)
include h

private theorem stick (w : Hy PartVeil) (hw : Ev (w ∈ v)) : Stick w :=
  ⟨h.full, h.basic.pieces w hw, h.placed w hw⟩

variable [Sparse] [Timing]

private theorem paying : Ev (MeterOK hot v) := by
  have g : Ev (∀ w ∈ v, 0 < w.R ∧ w.R⁻¹ ≤ peak true) := ev_forall.mpr fun w =>
    ev_imp.mpr fun hw =>
      ((stick h w hw).basic.R_pos.and (stick h w hw).room.right.left)
  exact ((noon_long 0).and g).mono fun f => meter_ok f.1 _ f.2

variable [SnapAPI] [KernelAPI] [SpatAPI] [BaseAPI] [TimeAPI]
  [PressAPI] [PressSpaceComm] [Null.CutAPI] [Null.DyadAPI]
  {r : ℝ} {U V : Hy (ℝ → Tool)} {a da : Hy (ℝ → Mark)} {x : Hy Signal}

private theorem phase_source (s : Stamp hot false r U V a da) (k : Count hot false r)
    (hx : Calm x) :
    bulk hours (tested v.space (tested U x)) ≲[faint] budget hot := by
  have b := paying h
  have narrow : Ev (Narrow hours (tested v.space (tested U x))) := by
    filter_upwards [PressAPI.rules, s.probe, hx.narrow] with _ g p y
    exact (loc_columns (g.localTime v)).act (p.columns.act y)
  refine (pay b h.basic.length narrow (.of_forall (phaseRate_pos hot).le) ?_).spill.trans
    (.of_le (.of_forall (mul_nonneg (phaseRate_pos _).le (Real.sqrt_nonneg _)))
      (pay_clock hot).right.right.right)
  intro t ht
  have cost : Paid (v.space t ⊚ U t) (phaseRate hot * meter hot v t) :=
    total_paid h.basic t (fun W => W ⊚ U t) (.of_forall (MatOp.zero_mul _))
      (.of_forall (fun _ _ => MatOp.add_mul ..))
      (fun w hw => (piece_phase s k ht b hw (stick h w hw)).2 rfl)
  have f := (hx.narrow.and ht).mono (fun g => g.1.fin g.2)
  have y : OBall faint 1 (x t) 1 := RBall.iff.mpr ⟨f.mono (fun j => j.fits _), hx.at_time t ht⟩
  exact ((cost.ap_one y).congr (f.mono fun j => MatOp.mul_ap_finSupp j _ _)).norm

variable [Kit] [Stage] [Harness.Path] [Harness.Lower] [Harness.Precise]
  [Soft.Geo.Match] [JointAPI]

private theorem defect_cost (s : Stamp hot thick r U V a da) (k : Count hot thick r)
    (hx : Calm x) :
    Cost (chargeRate hot thick) (chargeRate hot thick * Real.sqrt (peak hot))
      (tested (defect (gen v) U V) x) := by
  have b := paying h
  apply pay b h.basic.length _ (.of_forall (chargeRate_pos _ _).le)
  · intro t ht
    have low : 1 ≲[faint] meter hot v t := .of_le (.of_forall zero_le_one)
      (b.mono fun g => g.low t)
    have c := (s.skid_bound ht).trans k.free
    have f := total_paid h.basic t (fun W => interaction W (U t))
      (.of_forall (by intro; rw [interaction, MatOp.zero_mul, MatOp.mul_zero, sub_self]))
      (.of_forall (by intro _ X Y; rw [interaction, MatOp.add_mul, MatOp.mul_add,
        interaction, interaction]; abel))
      (fun w hw => (piece_phase s k ht b hw (stick h w hw)).1)
    have g : Paid (defect (gen v) U V t) (chargeRate hot thick * meter hot v t) := by
      refine ((c.trans ?_).sub (paid_motor f).neg).congr ?_
      · simpa only [mul_one] using
          (Budget.Bound.rfl (x := chargeRate hot thick)).mul low
      · filter_upwards [(s.face ht).support] with _ e
        rw [defect_split, slim_swing e.slim]
    exact (g.ap_one (RBall.iff.mpr
      ⟨(hx.narrow.and ht).mono (fun g => g.1.fits g.2), hx.at_time t ht⟩)).norm

  · filter_upwards [powered h.scalar h.mirror, s.probe, hx.narrow, wrap] with _ g p y r
    exact ((g.cell arena_finite r.window).defect_columns p).act y

variable [StampAPI]

private theorem charged (l : Lens hot false r a) (k : Count hot false r) :
    Charged hot v (fun t => reader (a t)) := by
  obtain ⟨_, _, s⟩ := StampAPI.stamp l
  refine ⟨_, s.probe, fun x hx => ?_⟩
  have g := defect_cost h s k hx
  refine ⟨g.narrow, g.bite, g.spill.trans (.of_le
    (.of_forall (mul_nonneg (fee_pos hot).le (Real.sqrt_nonneg _))) ?_)⟩
  exact (pay_clock hot).mono fun w =>
    (mul_le_mul_of_nonneg_right w.2.1 (Real.sqrt_nonneg _)).trans w.2.2.2

private theorem all_charges [LensAPI] : Charges hot v where
  angle _ hf := charged h (LensAPI.j _ _ hf) (.angle hot)
  bin e _ hf := by subst hot; exact charged h (LensAPI.y _ hf) .bin
  z _ _ := by
    obtain ⟨_, _, s⟩ := StampAPI.stamp (LensAPI.z hot _ _)
    exact ⟨_, s.probe, fun _ hx => (defect_cost h s (.distance _) hx).bite⟩
  cover _ hx := by
    obtain ⟨_, _, s⟩ := StampAPI.stamp (LensAPI.j hot _ spice_one)
    exact phase_source h s (.angle _) hx

open scoped Tariff Years.TimePrice

omit h [Span] in
theorem provideMarker [LensAPI] : Marker where
  charge h := all_charges h
  bin _ hf := by
    obtain ⟨_, _, s⟩ := StampAPI.stamp (LensAPI.y _ hf)
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    obtain ⟨b, g, c⟩ := (s.face ht).bound
    change b ≲[faint] loss binRate * 1 at c
    have low := Count.bin.small
    have pos : Ev (0 < loss binRate) := .of_forall (loss_pos _)
    have e : Ev (b ≤ N ^ (0.001 : ℝ)) := by price [c, low, pos]
    exact (g.and e).mono fun x => MBd.mono x.1 x.2

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Para.provideMarker

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Para
