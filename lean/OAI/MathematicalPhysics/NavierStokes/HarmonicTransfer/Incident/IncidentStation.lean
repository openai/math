module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AirFieldsOfIncidentPotential
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Incident.IncidentProfiles
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.EmissionCurve.VacuumColumns
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.LayerPotential.LayerPotentialPotential
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChordNormsInAxialCoordinates
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.GapPlatform
import OAI.Analysis.VectorCalculus.Basic
import OAI.Analysis.VectorCalculus.RayIntegrals

/-!
# Sampling incident fields on the rail

* Finite angular spectrum of `sample`; a tiled field with this property
  is trigonometric.
* Harmonicity on the collar, and jet estimates at physical widths.
* `Records`: realizing these samples on a field tile, and getting
  vacuum columns.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.Harmonic.SolidHarmonic OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] noncomputable section

namespace HarmonicTransfer.Incident

open Analysis.AsymptoticField Slot Set
open scoped Matrix Matrix.Norms.Elementwise FastCol

/-!
## Banded orbits give trigonometric fields

We check a field's trigonometricity along a translation-invariant coordinate,
from its pointwise restrictions (common finite bandwidth). For fields, split off
modes by taking combinations of translations, avoiding separate regularity
and jet checks for each mode.
-/

section
open scoped FastPack

variable [Scale]

/-- Span of the integer modes in s. -/
def waveSpan (s : Finset ℤ) : Submodule 𝓒 (𝓡 → 𝓒) :=
  Submodule.span 𝓒 ((fun k : ℤ => fun t : 𝓡 => wave (k * t)) '' s)

variable {s : Finset ℤ}

theorem wave_mem {k} (hk : k ∈ s) :
    (fun t => wave (k * t)) ∈ waveSpan s :=
  Submodule.subset_span ⟨k, hk, rfl⟩

theorem erase {f} (h : f ∈ waveSpan s) (a : 𝓡) (k : ℤ) :
    (fun t => f (t + a) - wave (k * a) * f t) ∈ waveSpan (s.erase k) := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l, hl, rfl⟩ := hf
    have e t : wave (l * (t + a)) - wave (k * a) * wave (l * t)
        = (wave (l * a) - wave (k * a)) * wave (l * t) := by
      rw [mul_add, wave_add, sub_mul, mul_comm]
    simp_rw [e]
    by_cases h : l = k
    · simp only [h, sub_self, zero_mul]; exact zero_mem _
    · exact (waveSpan _).smul_mem _ (wave_mem (Finset.mem_erase.mpr ⟨h, hl⟩))
  | zero =>
    simp only [Pi.zero_apply, mul_zero, sub_zero]; exact zero_mem _
  | add _ _ _ _ h g =>
    simp only [Pi.add_apply, mul_add, add_sub_add_comm]
    exact add_mem h g
  | smul z _ _ h =>
    simp only [Pi.smul_apply, mul_smul_comm, ← smul_sub]
    exact (waveSpan _).smul_mem z h

theorem single {f} (h : f ∈ waveSpan s) {k : ℤ}
    (hk : ∀ l ∈ s, ∀ t, wave (k * t) = wave (l * t)) (t) :
    f t = wave (k * t) * f 0 := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨l, hl, rfl⟩ := hf
    simp [hk l hl]
  | zero => simp
  | add _ _ _ _ h g => rw [Pi.add_apply, Pi.add_apply, h, g, mul_add]
  | smul _ _ _ h => rw [Pi.smul_apply, Pi.smul_apply, h, mul_smul_comm]

section
variable {X : Type} {X₀ : ℕ → Type}
  [Model X X₀] [NormedAddCommGroup X] [NormedSpace 𝓡 X]
  {b : Tile X} {f : TrigonometricField b} {v : X}

theorem trig_of_waveSpan
    (hs : ∀ x ∈ b.dom, (fun t : 𝓡 => f (x + t • v)) ∈ waveSpan s)
    (hv : ∀ t : 𝓡, MapsTo (· + t • v) b.dom b.dom) : TrigonometricField.Trig v f := by
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    by_cases h : ∃ k : ℤ, ∀ l ∈ s, ∀ t, wave (k * t) = wave (l * t)
    · obtain ⟨k, hk⟩ := h
      exact TrigonometricField.Mode.trig (k := k) fun x hx t _ => by
        simpa using single (hs x hx) hk t
    -- Otherwise translate to cancel one mode.
    push Not at h
    obtain ⟨k, hk, -⟩ := h 0
    obtain ⟨l, hl, a, ha⟩ := h k
    have m : b.Maps b (· + a • v) := .affine (.id ..) _ (hv a) (fun _ => id)
    let g := TrigonometricField.pull m f
    have d i (hi : i ∈ s) : TrigonometricField.Trig v (g - wave (i * a) • f) := by
      refine ih _ (Finset.erase_ssubset hi) fun x hx => ?_
      convert erase (hs x hx) a i using 1
      funext t
      rw [TrigonometricField.sub_apply, TrigonometricField.smul_apply,
        smul_eq_mul, TrigonometricField.pull_apply _ _ (hv t hx),
        add_assoc, add_smul]
    have sub := (d l hl).sub (d k hk)
    rw [sub_sub_sub_cancel_left, ← sub_smul] at sub
    simpa only [inv_smul_smul₀ (sub_ne_zero.mpr ha)] using
      sub.smul (wave (k * a) - wave (l * a))⁻¹

end

/-- Integer angular frequencies through degree n. -/
def waveBand (n : ℕ) := waveSpan (Finset.Icc (-(n : ℤ)) n)

variable {m n : ℕ}

theorem band_mul : waveBand m * waveBand n ≤ waveBand (m + n) := by
  unfold waveBand waveSpan
  rw [Submodule.span_mul_span]
  apply Submodule.span_mono
  rintro _ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
  refine ⟨i + j, ?_, ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj ⊢
    omega
  · funext t
    simp only [Pi.mul_apply, Int.cast_add, add_mul, wave_add]

/-- Real trigonometric polynomial of degree at most n. -/
def Band (n : ℕ) (f : 𝓡 → 𝓡) : Prop :=
  (fun t => (f t : 𝓒)) ∈ waveBand n

namespace Band

variable {f g : 𝓡 → 𝓡}

theorem mono (hf : Band m f) (h : m ≤ n) : Band n f :=
  Submodule.span_mono (image_mono (by
    intro i hi; simp only [Finset.mem_coe, Finset.mem_Icc] at hi ⊢; omega)) hf

theorem add (hf : Band n f) (hg : Band n g) : Band n (fun t => f t + g t) := by
  simp only [Band, map_add]
  exact (waveBand _).add_mem hf hg

theorem sub (hf : Band n f) (hg : Band n g) : Band n (fun t => f t - g t) := by
  simp only [Band, map_sub]
  exact (waveBand _).sub_mem hf hg

theorem mul (hf : Band m f) (hg : Band n g) : Band (m + n) (fun t => f t * g t) := by
  simp only [Band, map_mul]
  exact band_mul (Submodule.mul_mem_mul hf hg)

theorem const_mul (hf : Band n f) (a : 𝓡) : Band n (fun t => a * f t) := by
  simp only [Band, map_mul]
  exact (waveBand _).smul_mem (a : 𝓒) hf

theorem const (a : 𝓡) : Band n (fun _ => a) := by
  have h : Band n (fun _ => 1) := by
    simpa [Band, waveBand] using wave_mem (s := Finset.Icc (-(n : ℤ)) n) (k := 0) (by simp)
  simpa only [mul_one] using h.const_mul a

theorem sum {ι : Type*} [Fintype ι] {f : ι → 𝓡 → 𝓡} (hf : ∀ i, Band n (f i)) :
    Band n (fun t => ∑ i, f i t) := by
  unfold Band
  convert (waveBand _).sum_mem (t := Finset.univ) (fun i _ => hf i) using 1
  funext t
  rw [map_sum, Finset.sum_apply]

theorem prod {f : Fin n → 𝓡 → 𝓡} (hf : ∀ i, Band 1 (f i)) :
    Band n (fun t => ∏ i, f i t) := by
  induction n with
  | zero => simp; exact const _
  | succ n ih =>
    simp_rw [Fin.prod_univ_castSucc]
    exact (ih fun i => hf i.castSucc).mul (hf _)

theorem trig (a : 𝓡) :
    Band 1 (fun t => ccos (a + t)) ∧ Band 1 (fun t => csin (a + t)) := by
  have step (k : ℤ) (hk : k ∈ Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ)) :
      (fun t => wave (k * (a + t))) ∈ waveBand 1 := by
    simp_rw [mul_add, wave_add]
    exact (waveBand 1).smul_mem _ (wave_mem hk)
  have p := step 1 (by simp)
  have m := step (-1) (by simp)
  simp only [Int.cast_one, Int.cast_neg, neg_mul, one_mul] at p m
  have h (z : 𝓒) : Band 1 (fun t => cre (z * wave (a + t))) := by
    simp only [Band, cre_eq_half, star_mul', star_wave, div_eq_inv_mul]
    let W := waveBand 1
    exact W.smul_mem (2 : 𝓒)⁻¹ (W.add_mem (W.smul_mem z p) (W.smul_mem (star z) m))
  constructor
  · simpa only [one_mul, ccos] using h 1
  · simpa [csin, cre_mul] using h (-cI)

open Filter Topology

/-- Differentiate a family of trig polys, using pointwise convergence
and closedness of the fixed finite-dimensional space. -/
theorem deriv {F : 𝓡 → 𝓡 → 𝓡} {a : 𝓡}
    (h : ∀ x, Band n (F x)) (hd : ∀ t, HasDerivAt (fun x => F x t) (f t) a) :
    Band n f := by
  let g x t := (x - a)⁻¹ * (F x t - F a t)
  have hg x : Band n (g x) := ((h x).sub (h a)).const_mul _
  have : FiniteDimensional 𝓒 (waveBand n) :=
    FiniteDimensional.span_of_finite _ (Finset.finite_toSet _ |>.image _)
  have ht : Tendsto (fun x t => (g x t : 𝓒)) (𝓝[≠] a) (𝓝 (fun t => (f t : 𝓒))) :=
    tendsto_pi_nhds.mpr fun t =>
      ((continuous_algebraMap ..).tendsto _).comp (hd t).tendsto_slope
  exact (waveBand n).closed_of_finiteDimensional.mem_of_tendsto ht (.of_forall hg)

end Band

end

/-!
## Finite bandwidth of incident potentials

Restricted to a rotation orbit, the sum-of-solid-harmonics
description is just a sum of Cartesian monomials of bounded degree;
all radial factors are constant there.
-/

section
variable [Scale] {d : ℕ}

/-! ### Coordinate expansion over the column field -/

def readEntry (i : Fin (d + 1)) (σ : Fin (i.val + 1) → Fin 3) : VJet d →L[ℝ] ℝ :=
  (Solid.applyL (fun k => unitVec (σ k))).comp (.proj i)

omit [Scale] in
theorem expand_solid (i : Fin (d + 1)) (j : VJet d) (x : R3) :
    Solid.evalL x (j i) = ∑ σ, readEntry i σ j * ∏ k, x (σ k) := by
  let B := (j i).tensor
  have h := B.map_sum (fun _ k => x k • (unitVec k : R3))
  simp only [sum_unitVec] at h
  refine h.trans (Finset.sum_congr rfl fun σ _ => ?_)
  rw [B.map_smul_univ (fun k => x (σ k)), mul_comm]
  rfl

def portion (i : Fin (d + 1)) (j : Col (VJet d)) (x : AsymptoticVector3) : 𝓡 :=
  ∑ σ, actCLM _ _ (fixed (readEntry i σ)) j * ∏ k, x (σ k)

variable {j' : ℕ → VJet d} {x' : ℕ → R3} {j : Col (VJet d)} {x : AsymptoticVector3}

theorem represents_term (hj : Represents j' j) (hx : VRep x' x) (i) :
    Represents (fun n => Solid.evalL (x' n) (j' n i)) (portion i j x) := by
  simp_rw [expand_solid]
  exact Represents.sum (fun σ => (Represents.actCLM _ (represents_fixed (readEntry i σ)) hj).mul
    (Represents.finsetProd (fun k => hx.comp (σ k)) _)) _

section
variable [VJet.ColPotential]

theorem expand_regular : VJet.cpotential j x = ∑ i, portion i j x := by
  obtain ⟨x', hx⟩ := VRep.exists_rep x
  obtain ⟨j', hj⟩ := exists_represents j
  apply (VJet.represents_cpotential hj hx).eq
  simp only [VJet.potential, VJet.potentialL, sum_apply]
  exact Represents.sum (represents_term hj hx) _

theorem expand_exterior :
    VJet.couterPotential j x =
      ∑ i : Fin (d + 1), (csqrt (x ⬝ᵥ x))⁻¹ ^ (2 * (i.val + 1) + 1) * portion i j x := by
  by_cases h : x = 0
  · simp [h, VJet.couterPotential]
  obtain ⟨x', hx⟩ := VRep.exists_rep x
  obtain ⟨j', hj⟩ := exists_represents j
  apply (VJet.represents_couterPotential hj hx h).eq
  have hr : Represents (fun n => ‖x' n‖) (csqrt (x ⬝ᵥ x)) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hx.norm_sq.csqrt
  have hr' := hr.inv (csqrt_pos.mpr (asymptoticVector_dot_self_pos h)).ne'
  simp only [VJet.outerPotential, VJet.outerPotentialL, sum_apply]
  exact Represents.sum (fun i : Fin (d + 1) =>
    (hr'.pow (2 * (i.val + 1) + 1)).mul (represents_term hj hx i)) _

end

/-! ### Bandwidth on a rotational orbit -/

open FiberEquations

theorem cart_sq (a) (u : Trip 𝓡) :
    Trip.cart a u ⬝ᵥ Trip.cart a u = u.r * u.r + u.z * u.z + u.a * u.a := by
  rw [Trip.cart_dot, Trip.cyl_cart]

variable (a : 𝓡) (u : Trip 𝓡)

theorem coord (i) : Band 1 (fun t => Trip.cart (a + t) u i) := by
  obtain ⟨hc, hs⟩ := Band.trig a
  fin_cases i <;> simp [Trip.cart]
  · simp_rw [mul_comm _ u.r, mul_comm _ u.a]
    exact (hc.const_mul _).sub (hs.const_mul _)
  · simp_rw [mul_comm _ u.r, mul_comm _ u.a]
    exact (hs.const_mul _).add (hc.const_mul _)
  · exact .const _

theorem band_piece (i : Fin (d + 1)) :
    Band (d + 1) (fun t => portion i j (Trip.cart (a + t) u)) :=
  Band.sum fun σ => ((Band.prod fun k => coord a u (σ k)).const_mul _).mono i.isLt

theorem rel_cart (s) :
    rel s (Trip.cart a u) = Trip.cart a (u + (0, s * U, 0)) := by
  rw [rel, Trip.cart_add]
  congr 1
  funext i
  fin_cases i <;> simp [Trip.cart, asymptoticUnitVec, Trip.r, Trip.z, Trip.a]

theorem band_veil [Params] [VJet.ColPotential] (s) (j k : Col (VJet d)) :
    Band (d + 1) (fun t => veil s j k (Trip.cart (a + t) u)) := by
  simp only [veil, lum, shade, rel_cart, ← Trip.cart_smul,
    bump, rCut, expand_regular, expand_exterior, cart_sq]
  exact (((Band.sum (band_piece _ _)).const_mul _).const_mul _).add
    (((Band.sum fun i => (band_piece _ _ i).const_mul _).const_mul _).const_mul _)

end

/-!
## Angular spectrum of incident velocity

For the potential use what was just proved via solid harmonics.
To get a velocity component, differentiate along a Cartesian line
that rotates *with* the point. Thus for the **cylindrical** velocity
components we can use the same frequency bound.
-/

section
open FiberEquations

variable [Scale] [Params] [VJet.ColPotential] {d : ℕ} (m : Profile d)

theorem band_cart (i : Air.Key) (t a : 𝓡) (u : Trip 𝓡) :
    Band (d + 1) (fun r =>
      let x := Trip.cart (a + r) u
      i.get (Air.cyl (a + r) (m.φ t x) (cgrad univ (m.φ t) x))) := by
  let p v r := Trip.cart (a + r) v
  let w r := Trip.cyl (a + r) (cgrad univ (m.φ t) (p u r))
  have pot v : Band (d + 1) (fun r => m.φ t (p v r)) :=
    band_veil a v _ _ _
  have hdiff : Differentiable 𝓡 (m.φ t) :=
    differentiableOn_univ.mp (regular_slice t (m.j t) (m.k t)).diff
  have dir (v : Trip 𝓡) :
      Band (d + 1) (fun r => v.r * (w r).r + v.z * (w r).z + v.a * (w r).a) := by
    refine Band.deriv (a := 0) (fun s => pot (u + s • v)) fun r => ?_
    have dg : HasDerivAt (fun s : 𝓡 => p (u + s • v) r) (p v r) 0 := by
      simp only [p, Trip.cart_add, Trip.cart_smul]
      exact hasDerivAt_add_smul ..
    refine ((hdiff _).hasFDerivAt.comp_hasDerivAt _ dg).congr_deriv ?_
    unfold w p
    rw [zero_smul, add_zero, ← Trip.cart_dot, cgrad_dotProduct, dirDerivWithin, fderivWithin_univ]
  cases i with
  | pot => exact pot _
  | r =>
    change Band _ (fun r => (w r).r)
    simpa [Trip.r, Trip.z, Trip.a] using dir (1, 0, 0)
  | z =>
    change Band _ (fun r => (w r).z)
    simpa [Trip.r, Trip.z, Trip.a] using dir (0, 1, 0)
  | a =>
    change Band _ (fun r => (w r).a)
    simpa [Trip.r, Trip.z, Trip.a] using dir (0, 0, 1)

variable [EmissionCurve]

open EmissionCurve

/-- Samples on rail circles (any height). -/
theorem band_sample (i : Air.Key) (t x a h : 𝓡) :
    (fun r => i.get (sample m.φ t x (a + r) h)) ∈ waveBand (d + 1) := by
  let q := meridian x h
  let u : Trip 𝓡 := (q.1, q.2, 0)
  have e (b) : chart ![x, b, h] = Trip.cart b u := by
    simp [chart, u, q, Trip.cart, Trip.r, Trip.a, Trip.z, mul_comm]
  simp only [sample, e, Air.Key.via]
  exact band_cart m i t a u

end

public section

open Function (uncurry)
open FiberEquations

/-!
## Harmonic germs at reference rail points
-/

section
open EmissionCurve

variable [Scale] [Params] [EmissionCurve] [EmissionCurve.Props] {y : AsymptoticVector3}

/-- Clearance at a station. Independent of angle and height throughout
the collar: revolve the meridian around the axis and use height small. -/
abbrev clearance (t x : 𝓡) := max ‖r x‖ ‖z x + U * t‖

theorem clearance_eq (hy : ‖y 2‖ < 1) (t) :
    clearance t (y 0) = ‖rel t (chart y)‖ := by
  let x := y 0
  let center := ((0 : 𝓡), -(U * t))
  have e : MovingLoop.rev (y 1) center = -((t * U) • asymptoticUnitVec 2 : AsymptoticVector3) := by
    rw [mul_comm t]
    funext i; fin_cases i <;> simp [MovingLoop.rev, center, asymptoticUnitVec]
  change _ = ‖MovingLoop.rev (y 1) (meridian x (y 2)) + _‖
  rw [← sub_neg_eq_add, ← e, MovingLoop.norm_rev_sub, meridian, add_sub_right_comm]
  have d : ‖pos x - center‖ = clearance t x := by
    simp [Prod.norm_def, pos, center, clearance]
  have unit : ‖nu x‖ ≤ 1 := max_le (jet_nr x).norm (jet_nz x).norm
  have one : 1 ≤ clearance t x := le_max_of_le_left (one_le_r x)
  trop [d, unit, one, hy]

variable [FarApart] [VJet.ColPotential] [VJet.ColFunctions]

theorem Profile.harmonic {d} (m : Profile d) (hy : ‖y 2‖ < 1) (t) :
    LayerPotential.HarmonicAt id (m.φ t) (vel m.φ t) (chart y) := by
  have h : 1 ≤ clearance t (y 0) := le_max_of_le_left (one_le_r _)
  rw [clearance_eq hy] at h
  exact (pair_veil (m.j t) (m.k t)
    (Or.inr ((Track.size y hy).trans_lt (by tfast)))
    (Or.inr (lt_of_lt_of_le (by tfast) h))).harmonic

end

/-!
## Rail sample calculus

At each rail point one can use the physical width
`R ≥ ‖r‖`, up to the size of the regular region. For points
where the exterior field is present we'll choose also
`R ≤ ‖rel‖`. The angular and height coordinate directions
can then be unit, and the meridian coordinate cap is
`min span R`. Time width remains explicit.
-/

section
open EmissionCurve

variable [Scale] [Params] [EmissionCurve]
variable {p : Sheet} {D : Set Sheet} {A R : ℝ}
variable [EmissionCurve.Props]

private theorem z_map (x) (h : 1 ≤ R) :
    PositiveOrderJetBound (dirs (min span R)) z x (dirs R) := by
  have hs : 0 < span := zero_lt_one.trans_le ((one_le_r x).trans (r_le _))
  have g := (jet_z x).map.shrink_ball (e := min span R / span) (by trop) (by trop)
  rw [div_mul_cancel₀ _ hs.ne'] at g
  exact g.mono (fun _ hu => le_trans hu (min_le_right span R))

variable {x a h : Sheet → 𝓡}

private theorem chart_map (hr : ‖r (x p)‖ ≤ R)
    (hx : PositiveOrderJetBound D x p (dirs (min span R)))
    (ha : PositiveOrderJetBound D a p (dirs 1)) (hh : JetBound D h p 1) :
    PositiveOrderJetBound D (fun q => chart ![x q, a q, h q]) p (dirs R) := by
  have h1 := (one_le_r _).trans hr
  have hx' : PositiveOrderJetBound D x p cap :=
    hx.mono (fun _ hu => le_trans hu (min_le_left span R))
  have hw := (cjet_wave _).comp ha
  have radius : JetBound D (fun q => r (x q) + h q * nr (x q)) p R :=
    (((jet_r _).comp hx').add (hh.mul_one_left ((jet_nr _).comp hx'))).mono (max_le hr h1)
  have plus : ∀ u ∈ (dirs R : Set 𝓡), ∀ v ∈ dirs R, u + v ∈ dirs R :=
    fun _ hu _ hv => (IsUltrametricDist.norm_add_le_max ..).trans (max_le hu hv)
  have axial : PositiveOrderJetBound D (fun q => z (x q) + h q * nz (x q)) p (dirs R) := by
    have b := (hh.mul_one_left ((jet_nz _).comp hx')).mono h1
    exact ((z_map _ h1).comp hx plus).add b.map plus
  refine (PositiveOrderJetBound.pi (R := fun _ => dirs R) ?_).mono
    (fun _ => (pi_norm_le_iff_of_nonneg (zero_le_one.trans h1)).mpr)
  intro i
  fin_cases i <;> simp [chart, meridian, pos, nu, ccos, csin]
  · exact (radius.mul_one_right hw.cre).map
  · exact (radius.mul_one_right hw.cim).map
  · exact axial

open scoped Topology

variable {τ : ℝ} {d : ℕ} {m : Profile d}

/-- Physical widths `τ,R`, amplitude `A` of the ports,
at a time and a rail meridian point (all angles and heights). -/
structure Access (m : Profile d) (t x : 𝓡) (τ R A : ℝ) : Prop where
  time : 0 ≤ τ
  wide : ‖r x‖ ≤ R
  region : R ≤ ‖Nscl‖
  reg : JetBound (dirs τ) m.j t A
  ext : m.k =ᶠ[𝓝 t] (fun _ => 0) ∨
    JetBound (dirs τ) m.k t A ∧ max R (τ * ‖U‖) ≤ clearance t x

omit [Params] [EmissionCurve.Props] in
private theorem sample_key (i : Air.Key) (φ : 𝓡 → AsymptoticVector3 → 𝓡)
    (t x a h) :
    i.get (sample φ t x a h) =
      let q := (t, chart ![x, a, h])
      ((i.get (Air.cyl a (uncurry φ q) (uncurry (vel φ) q)) : 𝓡) : 𝓒) :=
  i.via _ _

/-- Pay one inverse width for a velocity component. -/
def price (i : Air.Key) (R A : ℝ) := if i = .pot then A else A / R

omit [Scale] [Params] [EmissionCurve] [Props] in
private theorem price_le (i : Air.Key) (h : 1 ≤ R) (hA : 0 ≤ A) : price i R A ≤ A := by
  unfold price
  split
  · exact le_rfl
  · exact div_le_self hA h

variable [FarApart] [VJet.ColPotential]

def Row.dirs (r : Row) (τ R : ℝ) : Set Sheet :=
  {v | ‖r.t v‖ ≤ τ ∧ ‖r.x v‖ ≤ min span R ∧ ‖r.a v‖ ≤ 1 ∧ ‖r.h v‖ ≤ 1}

variable {b : Row}

theorem Access.jet (hm : Access m (b.t p) (b.x p) τ R A)
    (hs : ‖b.h p‖ < Column.reach) (h : D ⊆ b.dirs τ R) (i : Air.Key) :
    JetBound D (b.read m i) p (price i R A) := by
  have h0 : 0 ≤ min span R := le_min (by unfold span; positivity)
    ((norm_nonneg _).trans hm.wide)
  have self : PositiveOrderJetBound D (fun q => q) p (b.dirs τ R) :=
    .id (by
      simp only [Row.dirs, mem_ofPred_eq, map_zero, norm_zero]
      exact ⟨hm.time, h0, zero_le_one, zero_le_one⟩) h
  have ht : PositiveOrderJetBound D b.t p (dirs τ) := self.clm _ fun _ v => v.1
  have hx : PositiveOrderJetBound D b.x p (dirs (min span R)) := self.clm _ fun _ v => v.2.1
  have ha : PositiveOrderJetBound D b.a p (dirs 1) := self.clm _ fun _ v => v.2.2.1
  have hh : PositiveOrderJetBound D b.h p (dirs 1) := self.clm _ fun _ v => v.2.2.2
  let y q := chart ![b.x q, b.a q, b.h q]
  have hh' := hs.trans Column.reach_lt_one
  have hy : PositiveOrderJetBound D y p (dirs R) :=
    chart_map hm.wide hx ha (hh.cjet hh'.le)
  have hr : 0 < R := zero_lt_one.trans_le ((one_le_r _).trans hm.wide)
  have hp : JetBound (dirs τ ×ˢ dirs R) (uncurry m.φ) (b.t p, y p) A := by
    refine Profile.jet _ hm.time hr.le hm.region hm.reg (hm.ext.imp_right ?_)
    have e : clearance (b.t p) (b.x p) = ‖rel (b.t p) (y p)‖ :=
      clearance_eq (y := ![b.x p, b.a p, b.h p]) hh' _
    exact fun ⟨k, w⟩ => ⟨k, w.trans (le_max_of_le_right e.le)⟩
  have w := (jet_vel hm.time hr hp).comp (f := fun q => (b.t q, y q)) (ht.prod hy)
  have tr := (cjet_wave _).comp ha
  unfold Row.read
  simp only [sample_key]
  apply JetBound.ofReal
  cases i
  · exact hp.comp (f := fun q => (b.t q, y q)) (ht.prod hy)
  · exact (tr.cre.mul_one_left (w.apply 0)).add_same (tr.cim.mul_one_left (w.apply 1))
  · exact w.apply 2
  · exact (tr.cim.neg.mul_one_left (w.apply 0)).add_same (tr.cre.mul_one_left (w.apply 1))

theorem Access.jet_all (hm : Access m (b.t p) (b.x p) τ R A)
    (hh : ‖b.h p‖ < Column.reach) (h : D ⊆ b.dirs τ R) (i : Air.Key) :
    JetBound D (b.read m i) p A :=
  (hm.jet hh h i).mono (price_le i ((one_le_r _).trans hm.wide) hm.reg.nonneg)

omit [FarApart] in
private theorem Row.reg {s : Set 𝓡} (ht : MapsTo b.t D s)
    (hj : RegularOn m.j s) (hk : RegularOn m.k s) (i : Air.Key) :
    RegularOn (b.read m i) D := by
  let y q := chart ![b.x q, b.a q, b.h q]
  have cl (L : Sheet →L[𝓡] 𝓡) : RegularOn L D := RegularOn.id.clm L
  have hy : RegularOn y D := by
    apply Track.reg.after
    refine RegularOn.pi fun i => ?_
    fin_cases i
    · exact cl b.x
    · exact cl b.a
    · exact cl b.h
  have map : MapsTo (fun q => (b.t q, y q)) D (s ×ˢ univ) := fun _ h => ⟨ht h, trivial⟩
  have hp := Profile.regularOn_φ hj hk
  have w := (regularOn_vel hp).comp ((cl b.t).prod hy) map
  have tr := (cl b.a).wave
  unfold read
  simp only [sample_key]
  apply RegularOn.ofReal
  cases i
  · exact hp.comp ((cl b.t).prod hy) map
  · exact (tr.cre.mul (w.apply 0)).add (tr.cim.mul (w.apply 1))
  · exact w.apply 2
  · exact (tr.cim.neg.mul (w.apply 0)).add (tr.cre.mul (w.apply 1))

omit [FarApart] [Props] in
private theorem Profile.disc_sample {m : 𝓡 → Profile d} {t : 𝓡}
    (hj : Disc (fun z => (m z).j t)) (hk : Disc (fun z => (m z).k t)) (x a h) (i : Air.Key) :
    Disc (fun z => i.get (sample (m z).φ t x a h)) := by
  let y := chart ![x, a, h]
  have hp y : Disc (fun z => (m z).φ t y) := disc_veil _ hj hk y
  have w : Disc (fun z => vel (m z).φ t y) :=
    disc_cgrad hp (fun _ _ => regular_slice _ _ _) y
  simp only [sample_key]
  refine Disc.map ?_ (algebraMapCLM 𝓡 𝓒)
  cases i
  · exact hp y
  · exact ((Disc.const _).mul (w.apply 0)).add ((Disc.const _).mul (w.apply 1))
  · exact w.apply 2
  · exact ((Disc.const _).mul (w.apply 0)).add ((Disc.const _).mul (w.apply 1))

end

/-!
## Realization on a field tile

Package intermediate scalar fields, one per component of
the vacuum state. The packet construction in Feedback uses a transposed
field tile (angle coordinate last).
-/

section
open EmissionCurve
open scoped FastPack Topology

variable [Scale]

section Samples

variable [EmissionCurve] {φ ψ : 𝓡 → AsymptoticVector3 → 𝓡} {t : 𝓡}

theorem sample_congr (hs : φ t = ψ t) (x a h) :
    sample φ t x a h = sample ψ t x a h := by
  simp only [sample, hs]

theorem sample_blank (hs : φ t = 0) (x a h) :
    sample φ t x a h = 0 := by
  have hg : cgrad univ (φ t) = 0 := by
    rw [hs]
    exact funext (cgrad_const _ _)
  unfold sample
  rw [hg, hs]
  simp [Air.cyl, Air.via, Trip.via, Trip.cyl, Air.φ, Air.v,
    Air.mk, Trip.mk, Trip.r, Trip.z, Trip.a]

theorem sample_period [Params] [Props] (t x a h) :
    sample φ t (x + per) a h = sample φ t x a h := by
  have e : chart ![x + per, a, h] = chart ![x, a, h] := by
    simp [chart, meridian, pos, nu, periodic_r x, periodic_z x, periodic_nr x, periodic_nz x]
  simp only [sample, e]

end Samples

variable [Params] [EmissionCurve] {d : ℕ}

theorem Profile.germ [Props] [FarApart] [VJet.ColPotential] [VJet.ColFunctions]
    (m : Profile d) (t : 𝓡) {g : AsymptoticVector3 → Air 𝓒}
      {y : AsymptoticVector3} (hy : ‖y 2‖ < Column.reach)
    (hg : ∀ᶠ z in 𝓝 y, g z = sample m.φ t (z 0) (z 1) (z 2)) : RealGerm g y := by
  have p : RegularAt (m.φ t) (chart y) :=
    (regular_slice _ _ _).regAt Filter.univ_mem
  refine ⟨_, _, (m.harmonic (hy.trans Column.reach_lt_one) t).comp (f := chart)
    RegularAt.id p p.cgrad (Track.reg.regAt Filter.univ_mem), ?_⟩
  filter_upwards [hg] with z hz
  have e : ![z 0, z 1, z 2] = z := by funext i; fin_cases i <;> rfl
  rw [hz, sample, e]
  rfl

/-- Compatibility with tile. -/
structure Records (b : Tile Sheet) (r : Row) (m : Profile d) : Prop where
  fits (i : Air.Key) : b.Fits (r.read m i)

namespace Records

variable {b : Tile Sheet} {r : Row} {m : Profile d} {p : Sheet}

theorem apply (hf : Records b r m) (hp : p ∈ b.dom) (i : Air.Key) :
    (i.get (fields b r m)) p = i.get (sample m.φ (r.t p) (r.x p) (r.a p) (r.h p)) := by
  have e : i.get (fields b r m) = TrigonometricField.build b (r.read m i) := by cases i <;> rfl
  rw [e]
  exact TrigonometricField.build_apply (hf.fits i) hp

theorem jet (hf : Records b r m) (hp : p ∈ b.dom) (i) {D A}
    (h : JetBound D (r.read m i) p A) :
      JetBound D (i.get (fields b r m) : TrigonometricField b) p A :=
  h.congr (Filter.eventually_of_mem (b.isOpen.mem_nhds hp) (fun _ hq => hf.apply hq i))

theorem real (hf : Records b r m) (i : Air.Key) :
    star (i.get (fields b r m)) = i.get (fields b r m) := by
  refine TrigonometricField.ext fun p hp => ?_
  rw [TrigonometricField.star_apply, hf.apply hp, sample, Air.Key.via]
  simp

variable [VJet.ColPotential]

theorem of_regular [Props] {s : Set 𝓡}
    (ht : MapsTo r.t b.dom s)
    (hj : RegularOn m.j s) (hk : RegularOn m.k s) (A)
    (h : ∀ p ∈ b.dom, ∀ i, JetBound b.cap (r.read m i) p A) : Records b r m :=
  ⟨fun i => ⟨Row.reg ht hj hk i, A, fun p hp => h p hp i⟩⟩

theorem trig (hf : Records b r m) {v : Sheet}
    (h : r.t v = 0 ∧ r.x v = 0 ∧ r.a v = 1 ∧ r.h v = 0)
    (hv : ∀ t : 𝓡, MapsTo (· + t • v) b.dom b.dom) (i : Air.Key) :
    TrigonometricField.Trig v (i.get (fields b r m)) := by
  refine trig_of_waveSpan (s := Finset.Icc (-((d + 1 : ℕ) : ℤ)) (d + 1 : ℕ)) ?_ hv
  intro p hp
  have e (t : 𝓡) : i.get (fields b r m) (p + t • v) =
      i.get (sample m.φ (r.t p) (r.x p) (r.a p + t) (r.h p)) := by
    rw [hf.apply (hv t hp)]
    simp [h]
  simp only [e]
  exact band_sample m i _ _ _ _

theorem disc {m : 𝓡 → Profile d} (hf : ∀ z, ‖z‖ < 1 → Records b r (m z))
    (hd : ∀ t, Disc (fun z => (m z).j t) ∧ Disc (fun z => (m z).k t)) (i : Air.Key) :
    Disc (fun z => i.get (fields b r (m z))) :=
  TrigonometricField.disc_iff.mpr fun _ hp =>
    (Profile.disc_sample (hd _).1 (hd _).2 _ _ _ i).congr
      fun z hz => ((hf z hz).apply hp i).symm

end Records

/-! ### Physical fields -/

variable {b : Tile ((𝓡 × 𝓡) × 𝓡)} {m : Profile d}

theorem disc_air [VJet.ColPotential] {m : 𝓡 → Profile d}
    (hf : ∀ z, ‖z‖ < 1 → Records b.sky face (m z))
    (hd : ∀ t, Disc (fun z => (m z).j t) ∧ Disc (fun z => (m z).k t)) :
    Disc (fun z => air b (m z)) := by
  refine Air.Key.disc_of_get fun i => ?_
  exact Records.disc hf hd i

theorem Records.eval (hf : Records b.sky face m) {t x a h}
    (hp : (((t, x), a), h) ∈ b.sky.dom) :
    (air b m).via (fun f => f (((t, x), a), h)) = sample m.φ t x a h := by
  refine Air.Key.ext fun i => ?_
  rw [Air.Key.via]
  exact hf.apply hp i

variable [Props] [FarApart] [VJet.ColPotential] [VJet.ColFunctions]

theorem Records.good [EmissionCurve.Fits b] (hf : Records b.sky face m)
    (ha : ∀ p ∈ b.dom, ∀ a, (p.1, a) ∈ b.dom) :
    Good b m := by
  let v : Sheet := ((0, 1), 0)
  have trig (i : Air.Key) : TrigonometricField.Trig v (i.get (air b m)) := by
    refine hf.trig ⟨rfl, rfl, rfl, rfl⟩ ?_ i
    rintro t ⟨⟨p, a⟩, h⟩ hp
    have e : ((p, a), h) + t • v = ((p, a + t), h) := by simp [v]
    dsimp only
    rw [e]
    exact ⟨ha _ hp.1 _, hp.2⟩
  refine ⟨Air.Key.ext ?_, Air.Key.all_of_get ?_,
    Air.Key.all_of_get trig, hf.eval, ?_⟩
  · intro i
    rw [← Air.Key.star_get, air, hf.real]
  · rintro i ⟨⟨⟨t, x⟩, a⟩, h⟩ hp hp'
    have e : (((t, x), a), h) + per • Frame.ez = (((t, x + per), a), h) := by
      simp [Frame.ez_prod, Frame.ez_base]
    rw [e] at hp' ⊢
    rw [air, hf.apply hp', hf.apply hp]
    exact congrArg _ (sample_period t x a h)
  · refine Bridge.fld_vacuum (Subset.refl _) fun t y hym hy => ?_
    let f (z : AsymptoticVector3) := (((t, z 0), z 1), z 2)
    have hm : f y ∈ b.sky.dom := ⟨hym, hy⟩
    refine m.germ t hy (.mono ((show Continuous f by unfold f; fun_prop).continuousAt.eventually
      (b.sky.isOpen.eventually_mem hm)) fun z hz => hf.eval hz)

end

end

end HarmonicTransfer.Incident

end

end OAI.MathematicalPhysics.NavierStokes
