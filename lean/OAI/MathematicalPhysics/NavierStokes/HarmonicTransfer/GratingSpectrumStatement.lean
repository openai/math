module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.IncomingGratingOperators
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CompactDefinition
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.VerticalPacketOperators
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.AxisymmetricTransportTypes
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ConstantHarmonicPackets
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MacroBasic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CoordinatesAcrossLayer


open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer

open Analysis.AsymptoticField
open scoped FastPack

variable [Scale]

/-! ## Operations on grating data -/

section

variable {b c : Skt} {i : Label} {w : Width}

theorem GrateShape.k_or_d (h : GrateShape w b) (hi : b i ≠ 0) :
    Label.isK i ∨ Label.isD i := by
  rcases h.modes i hi with k | rfl | rfl
  · exact Or.inl k
  · exact .inr Label.isD_plate
  · exact .inr (Label.isD_neg.mpr Label.isD_plate)

namespace Grating

private theorem cost_nonneg : 0 ≤ gratingCost := ⟨le_rfl, norm_nonneg _, norm_nonneg _⟩

theorem widen (h : Grating .narrow b) (w : Width) : Grating w b :=
  { h with «macro» := h.macro.widen }

theorem zero : Grating w 0 where
  toGrateShape := .of_K .zero (fun _ h => False.elim (h rfl))
  silent := .zero
  axis := fun _ h => False.elim (h rfl)
  window := fun _ _ _ h => False.elim (h rfl)
  size := .mono .zero cost_nonneg

omit [Scale] in
private theorem add_support {E : Type*} [AddZeroClass E] {x y : E} {P : Prop}
    (hx : x ≠ 0 → P) (hy : y ≠ 0 → P) (h : x + y ≠ 0) : P := by
  by_cases h' : x = 0
  · rw [h', zero_add] at h
    exact hy h
  exact hx h'

theorem add (h : Grating w b) (h' : Grating w c) : Grating w (b + c) where
  «macro» := h.macro.add h'.macro
  modes i := add_support (h.modes i) (h'.modes i)
  timeD i hi := by
    rw [Pack.add_apply, TrigonometricField.TSlow, map_add]
    exact TrigonometricField.Rate.add (h.timeD i hi) (h'.timeD i hi)
  rateD i hi := by
    rw [Pack.add_apply, map_add]
    exact (h.rateD i hi).add (h'.rateD i hi)
  widthD i hi x hx := add_support (h.widthD i hi x hx) (h'.widthD i hi x hx)
  silent := h.silent.add h'.silent
  window i x hx := add_support (h.window i x hx) (h'.window i x hx)
  axis i := add_support (h.axis i) (h'.axis i)
  size := h.size.add_same h'.size

theorem scale_of_size (h : Grating w b) (g : Label → 𝓒)
    (hs : Packet.WOver c tWeight Set.univ gratingCost)
    (hc : ∀ i, c i = g i • b i) : Grating w c := by
  have val i : c i ≠ 0 → b i ≠ 0 :=
    fun H hb => H (by rw [hc, hb, smul_zero])
  have point i x : c i x ≠ 0 → b i x ≠ 0 :=
    fun H hb => H (by rw [hc, TrigonometricField.smul_apply, hb, smul_zero])
  exact {
    «macro» := h.macro.coeff (fun i => ⟨_, hc i⟩)
    modes := fun i v => h.modes i (val i v)
    timeD := fun i hi => by
      rw [hc, TrigonometricField.TSlow, map_smul]
      exact TrigonometricField.Rate.smul (h.timeD i hi) _
    rateD := fun i hi => by
      rw [hc, map_smul]
      exact (h.rateD i hi).smul _
    widthD := fun i hi x hx v => h.widthD i hi x hx (point i x v)
    silent := h.silent.coeff (fun i => ⟨_, hc i⟩)
    window := fun i x hx v => h.window i x hx (point i x v)
    axis := fun i v => h.axis i (val i v)
    size := hs
  }

theorem scale (h : Grating w b) (g : Label → 𝓒) (hg : ∀ i, ‖g i‖ ≤ 1)
    (hc : ∀ i, c i = g i • b i) : Grating w c := by
  refine h.scale_of_size g ?_ hc
  intro x hx h' i
  rw [hc, TrigonometricField.smul_apply, norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hg i)).trans (h.size x hx h' i)

theorem smul (h : Grating w b) {z : 𝓒} (hz : ‖z‖ ≤ 1) : Grating w (z • b) :=
  h.scale _ (fun _ => hz) (fun _ => rfl)

theorem neg (h : Grating w b) : Grating w (-b) := by
  simpa using h.smul (z := -1) (by simp)

theorem sub (h : Grating w b) (h' : Grating w c) : Grating w (b - c) := by
  rw [sub_eq_add_neg]
  exact h.add h'.neg

theorem bound (h : Grating w b) (i : Label) : ‖b i‖ ≤ gratingCost.eval i :=
  TrigonometricField.norm_le (fun x hx => (h.size x hx (Set.mem_univ _)).plain i)

end Grating

namespace PlateB

theorem isD (h : PlateB b) (hi : b i ≠ 0) : Label.isD i := by
  rcases h.modes i hi with rfl | rfl
  · exact Label.isD_plate
  · exact Label.isD_neg.mpr Label.isD_plate

theorem grating (h : PlateB b) : Grating .narrow b where
  «macro» := h.macro
  modes i hi := .inr (h.modes i hi)
  timeD i _ := h.macro.t i
  rateD i _ := h.rate i
  widthD i _ := h.width i
  silent := h.silent
  window := h.window
  axis i hi := by rcases h.modes i hi with rfl | rfl <;> simp
  size x _ _ i := by
    by_cases hi : b i = 0
    · rw [hi, TrigonometricField.zero_apply, norm_zero]
      exact mul_nonneg (Wt.nonneg_eval _ _) (Cost.eval_nonneg Grating.cost_nonneg _)
    rw [Wt.neutral _ (Label.charge_eq_zero (h.isD hi).not_isK), Cost.eval_d _ (h.isD hi), one_mul]
    exact ((b i).norm_apply_le x).trans ((b.norm_apply_le i).trans h.norm_le)

end PlateB

end

/-! ## Compiled grating guarantees -/

section

namespace GratingSpectrum

open Classical in
/-- Cutoff radius (valuation size) for the frozen model. -/
def radius (i : Label) : ℝ :=
  if Label.isK i then Real.exp (2 * Ex.b) else Real.exp 0.2

omit [Scale] in
theorem radius_k {i : Label} (hi : Label.isK i) :
    radius i = Real.exp (2 * Ex.b) := ite_eq_left hi

omit [Scale] in
theorem radius_d {i : Label} (hi : Label.isD i) :
    radius i = Real.exp 0.2 := ite_eq_right (fun hk => hk hi.1)

/-- Gain in approximating injections by the frozen model. -/
abbrev gain : Cost where
  lo := 0
  k := Real.exp (-0.287)
  d := Real.exp (-0.7)

end GratingSpectrum

variable [GratingSpectrum]

/-- Estimates common to ideal and bed injections. -/
structure GrateInjection (w : Width) (b : Skt) (g : Qpkt) : Prop where
  compact : CompactSym w g
  norm : ∀ i, ‖g i‖ ≤ ‖B‖ * ‖b i‖
  detune : ∀ i x, x ∈ qSlab.dom → g i x ≠ 0 → GratingSpectrum.Detuning w i x.2
  width : ∀ i x, x ∈ qSlab.dom → g i x ≠ 0 → ‖Frame.z x‖ ≤ ‖emissionTimescale‖
  early : Packet.Silent b →
    ∀ i x, x ∈ qSlab.dom → Early (Frame.t x) → g i x ≠ 0 → ‖Frame.z x‖ = ‖emissionTimescale‖
  size : ∀ {c}, Packet.WOver b tWeight Set.univ c →
    Packet.WOver g pWeight Set.univ (‖B‖ • c)
  approx : ∀ {c}, Packet.WOver b tWeight Set.univ c →
    ∀ i x, x ∈ qSlab.dom → ‖Frame.z x‖ < GratingSpectrum.radius i →
      ‖g i x - frost b i x‖ ≤
        (tWeight x).eval i * (GratingSpectrum.gain.eval i * (‖B‖ * c.eval i))
  moment : ∀ {c}, Packet.WOver b tWeight Set.univ c →
    Packet.WOver (intQ g - liftY b) tWeight Set.univ (GratingSpectrum.gain.had (‖B‖ • c))

structure Compilation (w : Width) (b : Skt) : Prop where
  inject : GrateInjection w b (feed b)
  frost_compact : CompactSym w (frost b)
  frost_local : ∀ i x, x ∈ qSlab.dom → ∀ {M : ℝ}, (∀ z, ‖b i (Frame.t x, z)‖ ≤ M) →
    ‖frost b i x‖ ≤ ‖B‖ * M
  frost_detune : ∀ i x, x ∈ qSlab.dom → frost b i x ≠ 0 → GratingSpectrum.Detuning w i x.2
  frost_width : ∀ i x, x ∈ qSlab.dom → frost b i x ≠ 0 →
    ‖Frame.z x‖ ≤ GratingSpectrum.radius i
  frost_moment : intQ (frost b) = liftY b

/-- Frozen and ideal injections. Ideal: exact free transport with no
`y` dependence. Frozen: complete moment exactly the input packet
(as opposed to approximate with small relative *budget* error). -/
class GrateGood : Prop where
  compile : ∀ {w b}, GrateShape w b → Compilation w b
  feed_zero : ∀ (b : Skt) i, b i = 0 → feed b i = 0
  frost_zero : ∀ (b : Skt) i, b i = 0 → frost b i = 0
  feed_star : ∀ (b : Skt), feed (star b) = star (feed b)
  frost_star : ∀ (b : Skt), frost (star b) = star (frost b)
  feed_free : ∀ b i x, x ∈ qSlab.dom →
    Packet.dt (feed b) i x + (x.2 : 𝓒) * Packet.dz (feed b) i x = 0
  feed_rate : ∀ b i, TrigonometricField.Rate ((0, 1), 0) (fun _ => 1) (feed b i)
  feed_y : ∀ b i p y y' q, ((p, y), q) ∈ qSlab.dom → ((p, y'), q) ∈ qSlab.dom →
    feed b i ((p, y), q) = feed b i ((p, y'), q)

/-!
## The programmed launch data

Profiles for the incoming strands, in incoming-time coordinates.
-/

/-- Joint jet directions in incoming time and speed. -/
def GratingSpectrum.profileCap (w : Width) : Set (𝓡 × 𝓡) :=
  {v | ‖v‖ ≤ w.tRate⁻¹} ×ˢ {v | ‖v‖ ≤ ‖Bf‖⁻¹}

structure SpectralBounds (w : Width) (b : Skt) : Prop where
  norm : ∀ i, ‖spectra b i‖ ≤ ‖B‖ * ‖b i‖
  width : GrateWindow b → ∀ i a q, q ∈ qBand.dom → spectra b i (a, q) ≠ 0 →
    |a| ≤ 22 * emissionTimescale
  jets : (∀ i, Label.isK i → ∀ x ∈ slab.dom, b i x ≠ 0 →
      ‖Frame.z x‖ ≤ ‖Bf‖ / ‖K‖) →
    ∀ {c}, Packet.WOver b tWeight Set.univ c →
    ∀ i a q, q ∈ qBand.dom →
      JetBound (GratingSpectrum.profileCap w) (spectra b i) (a, q)
        ((rampWeight a).eval i * (‖B‖ * c.eval i))
  /-- If a coefficient is narrowly tuned, even to a different carrier. -/
  detune : ∀ i j, TrigonometricField.Rate Frame.ez (fun _ => ‖rho‖)
      (TrigonometricField.zenv .narrow j (b i)) →
    ∀ a q, q ∈ qBand.dom → spectra b i (a, q) ≠ 0 →
      ‖Label.k j * q - Label.ω i‖ ≤ ‖rho‖
  speed : ∀ i a q, q ∈ qBand.dom → spectra b i (a, q) ≠ 0 →
    GratingSpectrum.Detuning w i q

/-- Incoming profiles and their use in the ideal injection. -/
class LaunchLaw : Prop where
  bounds : ∀ {w b}, GrateShape w b → SpectralBounds w b
  zero : ∀ (b : Skt) i, b i = 0 → spectra b i = 0
  star : ∀ b, spectra (star b) = star (spectra b)
  feed_eq : ∀ b i x, x ∈ qSlab.dom →
    let a := Frame.t x - Frame.z x / x.2
    feed b i x = wave (-Label.ω i * a) * spectra b i (a, x.2)

/-!
## Background-adapted injection

Paper II A13 and A16. On the last slab the incoming chirped density at
each speed is advected by the actual quiet background velocity (`AxisymmetricTransport`),
and represented in the background material coordinate. Relative to the
free injection we use a tiny axial distortion. This plays a role in
**exact** agreement of the provisional solutions in the overlap between
the approach and emission stages.
-/

variable [AxisymmetricTransport] [Birth]

/-- Injection adjusted to the actual background. -/
class BirthLaw : Prop where
  born_eq (b : Skt) i x : x ∈ qSlab.dom →
    let a := Frame.t x - (Frame.z x + cre (AxisymmetricTransport.del .core .rc 0 x)) / x.2
    born b i x = (1 + Packet.dz (AxisymmetricTransport.del .core .rc) 0 x) *
      (wave (-Label.ω i * a) * spectra b i (a, x.2))
  zero (b : Skt) i : b i = 0 → born b i = 0
  star (b : Skt) : born (star b) = star (born b)
  cont {w b} : GrateShape w b →
    Packet.dt (born b) + Packet.dz (AxisymmetricTransport.u .core .rc * born b) = 0
  inject {w b} : GrateShape w b → GrateInjection w b (born b)
  close {w b c} : GrateShape w b → Packet.WOver b tWeight Set.univ c →
    Packet.WOver (born b - feed b) pWeight Set.univ (Real.exp (-0.99 * Ex.P) • c)

end

/-!
## Inserting an advected grating

The continuity equation is preserved by multiplying an advected density by
a profile of an advected coordinate. Used both in the approach and during
emission; see Paper II A13.
-/

namespace GratingSpectrum

open Filter Topology

local notation "Coord" => ((𝓡 × 𝓡) × 𝓡) × 𝓡

variable {x v : Coord} {p : Tile Coord}

theorem dir_lim (x v : Coord) : Tendsto (fun s : 𝓡 => x + s • v) (𝓝 0) (𝓝 x) := by
  simpa [ContinuousAt] using (dc_affine x v 0).continuousAt

theorem dir_mem (v : Coord) (hx : x ∈ p.dom) :
    ∀ᶠ s : 𝓡 in 𝓝 0, x + s • v ∈ p.dom :=
  (dir_lim x v).eventually (p.isOpen.mem_nhds hx)

theorem pd_dir (g : TrigonometricField p) (hx : x ∈ p.dom) (v) :
    HasDerivAt (fun s : 𝓡 => g (x + s • v)) (TrigonometricField.pd v g x) 0 := by
  rw [TrigonometricField.pd_apply _ _ hx, dirDerivWithin, fderivWithin_univ]
  exact (g.diff hx).hasFDerivAt.comp_hasDerivAt_of_eq 0 (dc_affine x v 0) (by simp)

theorem q_fixed (hv : v.2 = 0) (x : Coord) (s : 𝓡) : (x + s • v).2 = x.2 := by simp [hv]

variable {U S : TrigonometricField p}

private theorem material (hx : x ∈ p.dom) (g : TrigonometricField p) {r : 𝓡} (hr : (r : 𝓒) = U x) :
    HasDerivAt (fun s : 𝓡 => g (x + s • (Frame.et + r • Frame.ez)))
      (TrigonometricField.dt g x + U x * TrigonometricField.dz g x) 0 := by
  have h := pd_dir g hx (Frame.et + r • Frame.ez)
  rw [TrigonometricField.pd_add_dir, TrigonometricField.pd_smul_dir,
    TrigonometricField.add_apply, TrigonometricField.smul_apply,
    Algebra.smul_def r (_ : 𝓒), hr] at h
  exact h

private theorem dz_mul (g h : TrigonometricField p) :
    TrigonometricField.dz (g * h) = TrigonometricField.dz g * h +
      g * TrigonometricField.dz h := TrigonometricField.pd_mul ..

private theorem jac_mat (hS : TrigonometricField.dt S +
    U * TrigonometricField.dz S = -U) (x : Coord) :
    TrigonometricField.dt (TrigonometricField.dz S) x + U x *
      TrigonometricField.dz (TrigonometricField.dz S) x =
      -(TrigonometricField.dz U x) * (1 + TrigonometricField.dz S x) := by
  have h := congrArg TrigonometricField.dz hS
  have hc : TrigonometricField.dz (TrigonometricField.dt S) = TrigonometricField.dt
    (TrigonometricField.dz S) := TrigonometricField.pd_comm ..
  rw [map_add, map_neg, hc, dz_mul] at h
  rw [add_left_comm] at h
  rw [mul_add, mul_one, neg_mul, ← sub_eq_add_neg]
  exact eq_sub_of_add_eq' (DFunLike.congr_fun h x)

private theorem along (hS : TrigonometricField.dt S + U * TrigonometricField.dz S = -U)
    (hx : x ∈ p.dom) {r : 𝓡} (hr : (r : 𝓒) = U x) {g : TrigonometricField p}
    (F : 𝓡 → 𝓒) (hF : Differentiable 𝓡 F)
    (h : ∀ᶠ y in 𝓝 x, y.1.2 = x.1.2 → y.2 = x.2 →
      g y = (1 + TrigonometricField.dz S y) * F (Frame.z y + cre (S y))) :
    TrigonometricField.dt g x + TrigonometricField.dz (U * g) x = 0 := by
  rw [dz_mul, TrigonometricField.add_apply, TrigonometricField.mul_apply,
    TrigonometricField.mul_apply, add_left_comm]
  suffices TrigonometricField.dt g x + U x *
    TrigonometricField.dz g x = -(TrigonometricField.dz U x) * g x by
    rw [this, neg_mul, add_neg_cancel]
  -- Differentiate the product along a lane tangent at x.
  let v : Coord := Frame.et + r • Frame.ez
  apply (material hx g hr).unique
  have hv : v.2 = 0 := by
    change 0 + r • (0 : 𝓡) = 0
    simp
  have hz := Frame.z.hasFDerivAt.comp_hasDerivAt (0 : 𝓡) (dc_affine x v 0)
  have hd := cre.hasFDerivAt.comp_hasDerivAt (0 : 𝓡) (material hx S hr)
  let C (s : 𝓡) := Frame.z (x + s • v) + cre (S (x + s • v))
  have hvz : Frame.z v = r := by
    rw [map_add, Frame.z_et, map_smul, Frame.z_ez, smul_eq_mul, mul_one, zero_add]
  have e : TrigonometricField.dt S x + U x *
    TrigonometricField.dz S x = -U x := DFunLike.congr_fun hS x
  have hc : HasDerivAt C 0 0 := by
    apply (hz.add hd).congr_deriv
    rw [hvz, e, ← hr, map_neg, cre_ofReal, add_neg_cancel]
  have h0 := ((material hx (TrigonometricField.dz S) hr).const_add 1).mul
    ((hF _).hasFDerivAt.comp_hasDerivAt _ hc)
  refine (h0.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [map_zero, mul_zero, add_zero, jac_mat hS,
      show (F ∘ C) 0 = F (Frame.z x + cre (S x)) by simp only [C, Function.comp_apply,
        zero_smul, add_zero],
      mul_assoc, ← h.self_of_nhds rfl rfl]
  filter_upwards [(dir_lim x v).eventually h] with s hs
  exact hs (by simp [v, Frame.et_prod, Frame.ez_prod]) (q_fixed hv x s)

section
variable {g u σ : Packet p}

/-- Continuity equation starting with an advected coordinate
`z + σ` and a density equal, locally in each lane, to data in
that coordinate times Jacobian. -/
theorem along_lane (hu : Packet.Single u) (hσ : Packet.dt σ + u * Packet.dz σ = -u)
    (h : ∀ i x, x ∈ p.dom → ∃ F : 𝓡 → 𝓒, Differentiable 𝓡 F ∧
      ∀ᶠ y in 𝓝 x, y.1.2 = x.1.2 → y.2 = x.2 →
        g i y = (1 + Packet.dz σ 0 y) * F (Frame.z y + cre (σ 0 y))) :
    Packet.dt g + Packet.dz (u * g) = 0 := by
  apply Pack.ext; intro i
  apply TrigonometricField.ext; intro x hx
  change TrigonometricField.dt (g i) x + TrigonometricField.dz ((u * g) i) x = 0
  rw [hu.sole.mul_apply]
  have hσ' := DFunLike.congr_fun hσ 0
  rw [Pack.add_apply, hu.sole.mul_apply] at hσ'
  obtain ⟨F, hF, hg⟩ := h i x hx
  exact along (S := σ 0) hσ' hx (hu.cre_eq x) F hF hg

end

variable [GratingSpectrum] {g u σ δ : Packet p} {o : 𝓡}

/-- Profile in the material coordinate, multiplied by the Jacobian. -/
def ride (b : Skt) (o : 𝓡) (σ : Packet p) (i : Label) (x : Coord) : 𝓒 :=
  let a := o - (Frame.z x + cre (σ 0 x)) / x.2
  (1 + Packet.dz σ 0 x) * (wave (-Label.ω i * a) * spectra b i (a, x.2))

/-- A grating follows the continuity equation if near each point it
has the ride formula or is zero. -/
theorem continuity (hu : Packet.Single u) (hσ : Packet.dt σ + u * Packet.dz σ = -u)
    (o : 𝓡) (b : Skt) (hq : ∀ x ∈ p.dom, x.2 ∈ qBand.dom)
    (h : ∀ i x, x ∈ p.dom →
      (∀ᶠ y in 𝓝 x, g i y = 0) ∨ (∀ᶠ y in 𝓝 x, g i y = ride b o σ i y)) :
    Packet.dt g + Packet.dz (u * g) = 0 := by
  apply along_lane hu hσ
  intro i x hx
  rcases h i x hx with he | he
  · refine ⟨fun _ => 0, differentiable_const _, ?_⟩
    filter_upwards [he] with y hy _ _
    rw [hy, mul_zero]
  let a (s : 𝓡) := o - s / x.2
  let F (s : 𝓡) := wave (-Label.ω i * a s) * spectra b i (a s, x.2)
  refine ⟨F, ?_, ?_⟩
  · intro s
    have ha : DifferentiableAt 𝓡 a s :=
      (differentiableAt_id.div_const _).const_sub _
    exact ((hasDerivAt_wave _).differentiableAt.comp s (ha.const_mul _)).mul
      (((spectra b i).diff (show (a s, x.2) ∈ _ from ⟨trivial, hq x hx⟩)).comp s
        (ha.prodMk (differentiableAt_const _)))
  · filter_upwards [he] with y hy _ hy'
    rw [hy, ride, hy']

/-- A local translation rule to coordinates where the free flight
`(o-t)q` has been taken out of the axial shift. -/
theorem ride_eq (hx : x ∈ p.dom) (hq : x.2 ∈ qBand.dom)
    (he : ∀ᶠ y in 𝓝 x, σ 0 y = (((o - Frame.t y) * y.2 : 𝓡) : 𝓒) + δ 0 y)
    (b i) :
    ride b o σ i x =
      let a := Frame.t x - (Frame.z x + cre (δ 0 x)) / x.2
      (1 + Packet.dz δ 0 x) * (wave (-Label.ω i * a) * spectra b i (a, x.2)) := by
  have hz : Packet.dz σ 0 x = Packet.dz δ 0 x := by
    apply (pd_dir (σ 0) hx Frame.ez).unique
    refine ((pd_dir (δ 0) hx Frame.ez).const_add
      (((o - Frame.t x) * x.2 : 𝓡) : 𝓒)).congr_of_eventuallyEq ?_
    filter_upwards [(dir_lim x Frame.ez).eventually he] with s hs
    rw [hs, q_fixed rfl, map_add, map_smul, Frame.t_ez, smul_zero, add_zero]
  have ha : o - (Frame.z x + cre (σ 0 x)) / x.2 =
      Frame.t x - (Frame.z x + cre (δ 0 x)) / x.2 := by
    rw [he.self_of_nhds, map_add, cre_ofReal, add_left_comm, add_div,
      mul_div_cancel_right₀ _ (qBand.ne hq)]
    abel
  rw [ride, ha, hz]

end GratingSpectrum

end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
