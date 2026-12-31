module

public import OAI.MathematicalPhysics.NavierStokes.StableCascade.DeletionAnchor
public import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.Geometry
public import OAI.Analysis.AsymptoticField.SpatialIntegral.Basic
import OAI.MathematicalPhysics.NavierStokes.StableCascade.SensingAperture.SpatialJetAndRateCalculus
import OAI.Analysis.AsymptoticField.Piola
import OAI.Analysis.AsymptoticField.SpatialIntegral.Param
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Length

/-!
# Cartridge: direct marker field calculus

IV §CA.3. Directed emission between an emitter and a receiver.
This file: the spatial calculator and price tickets. Field
`emit` (`beta` in the experiment with clock-rate factor) is
only consumed on the cell buffer, with the kernel separated
on the emitting support for such evaluations.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SpatialIntegral
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

/-!
## Marker frames

Elementary geometry of the affine bookings at markers through the aperture.
Position, frame, drift in cell coordinates, noise.
-/

namespace StableCascade.SensingAperture.Cues

open Analysis.AsymptoticField HarmonicTransfer ChronologicalExpansion Deletion Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] {C : SimultaneousObservation.Params} (c : Cues C)

lemma label_regular (z) : Regular (c.label z) :=
  (.add (.const _) (.mulVec (.const _) .id))

lemma label_jac (z u) : jacobianWithin univ (c.label z) u = c.lin := by
  simpa only [sub_zero] using! jacobianWithin_affine c.lin 0 z u

lemma point_regular (l z t) : Regular (c.point l z t) :=
  (l.regular_place z t).comp (c.label_regular z) (mapsTo_univ _ _)

variable [Params] [FarApart] {c} {z u v : AsymptoticVector3} {t t' : 𝓡}

namespace Caps
variable (hc : c.Caps)
include hc

lemma H_ne : c.H ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans_le hc.lower)

lemma det_lin : c.lin.det = c.H ^ 3 := by
  rw [Matrix.det_smul_of_tower, hc.det, Fintype.card_fin, smul_eq_mul, mul_one]

lemma lin_bound : ‖c.lin‖ ≤ ‖c.H‖ * Q 2 := by trop [hc.norm]

lemma unit_lin : IsUnit c.lin.det := by rw [hc.det_lin]; exact (hc.H_ne.isUnit).pow _

lemma lin_inv_bound : ‖c.lin⁻¹‖ ≤ ‖c.H‖⁻¹ * Q 4 := by
  apply (norm_inv_matrix_le _).trans
  rw [hc.det_lin]
  trop [hc.lin_bound, hc.lower]

lemma label_bound (hu : u ∈ ChronologicalExpansion.buffer) : ‖c.label z u - z‖ ≤ ‖c.H‖ * Q 3 := by
  rw [label, add_sub_cancel_left]
  trop [hc.lin_bound, show ‖u‖ < wickRadius 0.30 from hu]

lemma label_patch (hu : u ∈ ChronologicalExpansion.buffer) : c.label z u ∈ patch z :=
  (hc.label_bound hu).trans (by trop [hc.upper])

lemma label_jet (hu : u ∈ ChronologicalExpansion.buffer) :
    PositiveOrderJetBound pitch (c.label z) u rays := by
  have h := JetBound.id (show ‖u‖ ≤ wickRadius 0.30 from hu.le)
    (fun _ (hv : _ ∈ pitch) => le_trans hv (by trop []))
  have b : ‖c.lin‖ * wickRadius 0.30 ≤ Q (-10) := by trop [hc.lin_bound, hc.upper]
  exact (((JetBound.const c.lin).mulVec h).mono b).map.const_add z

/-- Converting a solenoidal field from labels to cell units. -/
lemma label_sol {f : AsymptoticVector3 → AsymptoticVector3} (hf : RegularAt f (c.label z u))
    (h : (jacobianWithin univ f (c.label z u)).trace = 0) :
    (jacobianWithin univ (fun u' => c.lin⁻¹ *ᵥ f (c.label z u')) u).trace = 0 := by
  have g := (c.label_regular z).regAt (x := u) Filter.univ_mem
  change (jacobianWithin univ ((fun y => c.lin⁻¹ *ᵥ y) ∘ f ∘ _) _).trace = 0
  rw [jacobianWithin_comp₂ ((RegularAt.const _).mulVec .id) hf g, label_jac, jacobianWithin_mulVec_id,
    Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hc.unit_lin, one_mul, h]

variable {l : Lease} (hl : l.Valid)
include hl

section
variable (hz : z ∈ a.domain) (ht : t ∈ times)
include hz ht

/-! Time-increment drift translated to cell coordinates. -/

section
variable (ht' : t' ∈ times)
include ht'

lemma drift_reg : RegularOn (drift c l z t t') ChronologicalExpansion.buffer :=
  have h := (hl.reg_drift _ hz _ ht _ ht').comp ((c.label_regular z).mono (subset_univ _))
    fun _ => hc.label_patch
  .prod (.mulVec (.const _) h.fst) (.mulVec (.const _) h.snd)

lemma drift_sol (hu : u ∈ ChronologicalExpansion.buffer) : Sol (drift c l z t t') u :=
  have k := (hl.jet_drift _ hz _ ht _ ht' _ (hc.label_patch hu)).reg
  have s := hl.sol_drift _ hz _ ht _ ht' _ (hc.label_patch hu)
  have v := hc.label_sol k.fst s.base
  have w := hc.label_sol k.snd s.variation
  show Sol (fun y => (c.lin⁻¹ *ᵥ (l.drift z t t' (c.label z y)).1,
    c.lin⁻¹ *ᵥ (l.drift z t t' (c.label z y)).2)) u from ⟨v, w⟩

lemma drift_jet (hu : u ∈ ChronologicalExpansion.buffer) :
    JetBound pitch (drift c l z t t') u (SensingAperture.V 0.66668 * ‖t' - t‖) := by
  have h := (hl.jet_drift _ hz _ ht _ ht' _ (hc.label_patch hu)).comp (hc.label_jet hu)
  refine (JetBound.prod ((JetBound.const c.lin⁻¹).mulVec h.fst)
    ((JetBound.const c.lin⁻¹).mulVec h.snd)).mono ?_
  trop [hc.lin_inv_bound, hc.lower]

lemma drift_gas : Gas (drift c l z t t') :=
  ⟨⟨(hc.drift_reg hl hz ht ht').fst, _, fun _ hu => (hc.drift_jet hl hz ht ht' hu).fst⟩,
   ⟨(hc.drift_reg hl hz ht ht').snd, _, fun _ hu => (hc.drift_jet hl hz ht ht' hu).snd⟩⟩

lemma drift_price : Price gauge (drift c l z t t') (SensingAperture.V 0.66668 * ‖t' - t‖) :=
  fun _ hu => (dm_mono (by trop [] : gauge ≤ 1) _).trans
    ((dm_one _).le.trans (hc.drift_jet hl hz ht ht' (tight_subset_buffer hu)).norm)

end

/-! Frame for cell→physical (in aperture ambient units). -/

lemma det_frame : (c.frame l z t).det = c.H ^ 3 := by
  rw [frame, Matrix.det_mul, hl.det z hz _ ht, one_mul, hc.det_lin]

lemma unit_frame : IsUnit (c.frame l z t).det := by
  rw [hc.det_frame hl hz ht]; exact hc.H_ne.isUnit.pow _

lemma frame_bound : ‖c.frame l z t‖ ≤ ‖c.H‖ * Q 6 := by
  unfold frame
  trop [hc.lin_bound, hl.jac_bound ht hz]

lemma frame_lip (ht' : t' ∈ times) :
    ‖c.frame l z t' - c.frame l z t‖ ≤ ‖c.H‖ * Q 6 * ‖t' - t‖ := by
  rw [frame, frame, ← sub_mul]
  trop [hc.lin_bound, hl.jac_lip ht ht' hz]

lemma frame_inv_bound : ‖(c.frame l z t)⁻¹‖ ≤ ‖c.H‖⁻¹ * Q 12 := by
  apply (norm_inv_matrix_le _).trans
  rw [hc.det_frame hl hz ht]
  trop [hc.frame_bound hl hz ht, hc.lower]

lemma frame_inv_lip (ht' : t' ∈ times) :
    ‖(c.frame l z t')⁻¹ - (c.frame l z t)⁻¹‖ ≤ ‖c.H‖⁻¹ * Q 30 * ‖t' - t‖ := by
  have e {s} (hs : s ∈ times) : IsUnit (c.frame l z s) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (hc.unit_frame hl hz hs)
  rw [norm_sub_rev, Matrix.inv_sub_inv (iff_of_true (e ht) (e ht'))]
  trop [hc.frame_inv_bound hl hz ht, hc.frame_inv_bound hl hz ht',
    hc.frame_lip hl hz ht ht', hc.lower]

lemma point_dist (hu : u ∈ ChronologicalExpansion.buffer) :
    ‖c.point l z t u - l.X t z‖ ≤ ‖c.H‖ * Q 7 := by
  rw [point_eq, add_sub_cancel_left]
  trop [hc.frame_bound hl hz ht, show ‖u‖ < wickRadius 0.30 from hu]

lemma point_lip (ht' : t' ∈ times) (hu : u ∈ ChronologicalExpansion.buffer) :
    ‖c.point l z t' u - c.point l z t u‖ ≤ Q 2 * ‖t' - t‖ := by
  rw [point_eq, point_eq, add_sub_add_comm, ← Matrix.sub_mulVec]
  have h := (hl.rate_X.lip t ht t' ht' z hz).norm
  rw [Pi.sub_apply] at h
  trop [h, hc.frame_lip hl hz ht ht', show ‖u‖ < wickRadius 0.30 from hu, hc.upper]

lemma point_jet (hu : u ∈ ChronologicalExpansion.buffer) :
    PositiveOrderJetBound pitch (c.point l z t) u {v | ‖v‖ ≤ Q (-4)} := by
  have h := JetBound.id (show ‖u‖ ≤ wickRadius 0.30 from hu.le)
    (fun _ (hv : _ ∈ pitch) => le_trans hv (by trop []))
  rw [funext (point_eq c l z t)]
  refine (((JetBound.const _).mulVec h).mono ?_).map.const_add _
  trop [hc.frame_bound hl hz ht, hc.upper]

end

lemma point_apart (i j) (ht : t ∈ times) (hu : u ∈ ChronologicalExpansion.buffer)
    (hv : v ∈ ChronologicalExpansion.buffer) :
    Q (-4) ≤ ‖c.point l (c.rx i) t u - c.point l (c.tx j) t v‖ := by
  have rx := hc.domain_rx i
  have tx := hc.domain_tx j
  have e (a b x y : AsymptoticVector3) : x - y = (a - b) - ((a - x) - (b - y)) := by abel
  have g := hl.lower t ht _ rx _ tx
  rw [e (c.point l (c.rx i) t u) (c.point l (c.tx j) t v) (l.X _ _)] at g
  trop [g, hc.apart i j, hc.point_dist hl rx ht hu, hc.point_dist hl tx ht hv, hc.upper]

end Caps

variable {l : Lease}

variable {α : Type} {α₀ : RepresentativeSequence Type} [Model α α₀]
  {s : α → 𝓡} {x y : α → AsymptoticVector3} {S : Set α}

variable (c)

lemma frame_ni (hl : l.Valid) (hx : NearlyInternalOn x S) (hs : NearlyInternalOn s S)
    (hX : MapsTo x S a.domain) (hS : MapsTo s S times) :
    NearlyInternalOn (fun i => c.frame l (x i) (s i)) S :=
  (hl.jac_ni.comp (hs.prod hx) fun _ hi => ⟨hS hi, hX hi⟩).matMul (.const _)

lemma point_ni (hl : l.Valid) (hx : NearlyInternalOn x S)
    (hs : NearlyInternalOn s S) (hy : NearlyInternalOn y S)
    (hX : MapsTo x S a.domain) (hS : MapsTo s S times) :
    NearlyInternalOn (fun i => c.point l (x i) (s i) (y i)) S := by
  simp only [point_eq]
  exact (hl.ni_X.comp (hs.prod hx) fun _ hi => ⟨hS hi, hX hi⟩).add
    ((c.frame_ni hl hx hs hX hS).mulVec hy)

namespace Caps
variable {c} (hc : c.Caps) (hl : l.Valid)
include hc hl

lemma frame_inv_ni (hx : NearlyInternalOn x S) (hs : NearlyInternalOn s S)
    (hX : MapsTo x S a.domain) (hS : MapsTo s S times) :
    NearlyInternalOn (fun i => (c.frame l (x i) (s i))⁻¹) S :=
  (c.frame_ni hl hx hs hX hS).matInv fun _ hi => (hc.unit_frame hl (hX hi) (hS hi)).ne_zero

variable {γ : 𝓡} (hg : ‖γ‖ ≤ SensingAperture.V (-1.999))
include hg

lemma noise_lip (hz : z ∈ a.domain) (ht : t ∈ times) (ht' : t' ∈ times) :
    ‖noise c l γ z t' - noise c l γ z t‖ ≤ SensingAperture.V (-0.665) * ‖t' - t‖ := by
  let A := (c.frame l z t)⁻¹
  let B := (c.frame l z t')⁻¹
  let m := fun X : AsymptoticMatrix3 => γ • (X * Xᵀ)
  have e : m B - m A = γ • ((B - A) * Bᵀ + A * (B - A)ᵀ) := by
    unfold m
    rw [← smul_sub, Matrix.transpose_sub, sub_mul, mul_sub, sub_add_sub_cancel]
  change ‖(m B - m A, _ • m B - _ • m A)‖ ≤ _
  rw [← sub_add_sub_cancel (l.clock t' • m B) (l.clock t' • m A),
    ← smul_sub (l.clock t'), ← sub_smul, e]
  dsimp only [m, A, B]
  trop [hg, hc.frame_inv_bound hl hz ht, hc.frame_inv_bound hl hz ht', hc.lower,
    hl.norm_clock t' ht', hl.lip_clock t ht t' ht', hc.frame_inv_lip hl hz ht ht']

end Caps
end StableCascade.SensingAperture.Cues

/-! ## Direct marker emission -/

namespace StableCascade.Deletion
open Analysis.AsymptoticField HarmonicTransfer TwoRegionControl ChronologicalExpansion
open SensingAperture Set Function
open scoped FastCol Matrix Matrix.Norms.Elementwise

variable [Scale] [Params]

/-! ## Parameter integral inside a cell -/

lemma pitch_buffer : JetThick ChronologicalExpansion.buffer pitch := by
  intro x hx v hv t ht
  have g : 1 < wickRadius 0.30 := by
    simpa [wickRadius] using wickRadius_mono (by norm_num : (0 : ℝ) < 0.30)
  change ‖x + t • v‖ < _
  trop [show ‖x‖ < _ from hx, show ‖v‖ ≤ 1 from hv, ht, g]

/-- Integrate over cell coordinates with a second cell variable
as parameter. The jet regularity needed for differentiation
under the integral follows here from joint NI and the given
uniform jet bound (since the buffer is pitch-thick). -/
lemma cell_integral {f : AsymptoticVector3 → AsymptoticVector3 → AsymptoticVector3} {A : ℝ}
    (hn : NearlyInternalOn (uncurry f) (ChronologicalExpansion.buffer ×ˢ univ))
    (hr : ∀ v, RegularOn (fun u => f u v) ChronologicalExpansion.buffer)
    (hs : ∀ v ∉ tight, ∀ u, f u v = 0)
    (hj : ∀ v, ∀ u ∈ ChronologicalExpansion.buffer, JetBound pitch (fun x => f x v) u A) :
    RegularOn (fun x => spaceIntegral (f x)) ChronologicalExpansion.buffer ∧
      ∀ u ∈ ChronologicalExpansion.buffer,
        JetBound pitch (fun x => spaceIntegral (f x)) u (wickRadius 0.25 ^ 3 * A) := by
  have hcd := hn.cds_cjet (fun v _ => hr v) buffer_open pitch_mem pitch_buffer (fun v _ => hj v)
  have hu : UniformSupportOn (uncurry f) ChronologicalExpansion.buffer :=
    ⟨_, fun _ _ v hv => hs v hv.not_ge _⟩
  obtain ⟨hreg, hsift⟩ := regularOn_spaceIntegral (.of_isOpen buffer_open)
    buffer_open.uniqueDiffOn hr
    (fun vs => (hcd vs).congr fun _ hp => cds_of_mem_nhds (buffer_open.mem_nhds hp.1) _) hu
  refine ⟨hreg, fun u gu => ⟨hreg.regAt (buffer_open.mem_nhds gu), fun vs gv => ?_⟩⟩
  have e := hsift u gu vs
  simp only [cds_of_mem_nhds (buffer_open.mem_nhds gu)] at e
  rw [e]
  refine norm_spaceIntegral_le
    ((hcd vs).comp ((NearlyInternalOn.const u).prod .id) (fun _ hv => ⟨gu, hv⟩))
    (Real.exp_pos _).le (fun v hv => ?_) (fun v => (hj v u gu).bound _ gv)
  rw [funext (hs v hv.not_ge)]
  exact norm_le_zero_iff.mp (((JetBound.const _).bound _ gv).trans (norm_zero.le))

variable {α : Type} {α₀ : RepresentativeSequence Type} [Model α α₀] {S : Set α}

omit [Params] [Scale] in
lemma addCoord {β γ : Type} {β₀ γ₀ : RepresentativeSequence Type} [Model β β₀] [Model γ γ₀]
    {T : Set γ} {f : α → β} (h : NearlyInternalOn f S) :
    NearlyInternalOn (fun p => f p.1) (S ×ˢ T) :=
  h.comp NearlyInternalOn.id.fst fun _ hp => hp.1

/-- Smoke family with uniform jet bound on the whole buffer. -/
structure Cloud (X : α → Flame) (S : Set α) (A : ℝ) : Prop where
  reg : ∀ ⦃a⦄, a ∈ S → RegularOn (X a) ChronologicalExpansion.buffer
  jet : ∀ ⦃a⦄, a ∈ S → ∀ u ∈ ChronologicalExpansion.buffer, JetBound pitch (X a) u A
  ni : NearlyInternalOn (uncurry X) (S ×ˢ ChronologicalExpansion.buffer)

section
variable {C : SimultaneousObservation.Params} {c : Cues C} {l : Lease}

lemma density_out {i j t Z u v} (hz : Wick Z) (hv : v ∉ tight) :
    emitDensity c l i j t Z u v = 0 := by
  simp [emitDensity, hz.out hv]

variable [FarApart] (hc : c.Caps) (hl : l.Valid)

include hc hl

lemma point_sub_ne {u v t} (i j) (ht : t ∈ times)
    (hu : u ∈ ChronologicalExpansion.buffer) (hv : v ∈ ChronologicalExpansion.buffer) :
    c.point l (c.rx i) t u - c.point l (c.tx j) t v ≠ 0 :=
  norm_pos_iff.mp ((Real.exp_pos _).trans_le (hc.point_apart hl i j ht hu hv))

/-! ## Families -/

section Family
variable {i : α → Ultra C.Row} {j : α → Ultra C.ColIx}
  {t : α → 𝓡} {Z : α → Plume} {u : α → AsymptoticVector3}
variable (hi : NearlyInternalOn i S) (hj : NearlyInternalOn j S)
  (ht : NearlyInternalOn t S) (hm : MapsTo t S times)
  (hz : ∀ a ∈ S, Wick (Z a)) (hn : NearlyInternalOn (uncurry Z) (S ×ˢ univ))
include hi hj ht hm hz hn

lemma density_ni (hu : NearlyInternalOn u S) (hb : MapsTo u S ChronologicalExpansion.buffer) :
    NearlyInternalOn (uncurry fun a => emitDensity c l (i a)
      (j a) (t a) (Z a) (u a)) (S ×ˢ univ) := by
  refine ni_extend ?_ fun a ha _ hv => density_out (hz a ha) hv
  have nr := c.point_ni hl (hc.ni_rx.after hi) ht hu (fun _ _ => hc.domain_rx _) hm
  have nj := hc.ni_tx.after hj
  have nf := c.frame_ni hl nj ht (fun _ _ => hc.domain_tx _) hm
  have ng := c.point_ni hl (addCoord (T := ChronologicalExpansion.buffer) nj)
    (addCoord ht) NearlyInternalOn.id.snd
    (fun _ _ => hc.domain_tx _) (fun _ hp => hm hp.1)
  have reg : RegularOn colForce {x | x ≠ 0} := reg_colForce .id fun _ h => h
  have nd := reg.ni.comp ((addCoord nr).sub ng)
    (fun _ hp => point_sub_ne hc hl _ _ (hm hp.1) (hb hp.1) hp.2)
  exact ((addCoord nf).mulVec (hn.mono (prod_mono_right (subset_univ _)))).cross nd

lemma emit_ni (hu : NearlyInternalOn u S) (hb : MapsTo u S ChronologicalExpansion.buffer) :
    NearlyInternalOn (fun a => emit c l (i a) (j a) (t a) (Z a) (u a)) S := by
  have nf := hc.frame_inv_ni hl (hc.ni_rx.after hi) ht (fun _ _ => hc.domain_rx _) hm
  have g := NearlyInternalOn.spaceIntegral (density_ni hc hl hi hj ht hm hz hn hu hb)
    (f := fun a => emitDensity c l (i a) (j a) (t a) (Z a) (u a))
    ⟨_, fun a ha _ hv => density_out (hz a ha) hv.not_ge⟩
  exact (NearlyInternalOn.const _).smul (nf.mulVec g)

end Family

/-! ## One emission -/

section One
variable (i : Ultra C.Row) (j : Ultra C.ColIx)
  {t : 𝓡} (ht : t ∈ times) {Z : Plume} (hz : Wick Z)
include ht hz

lemma density_joint : NearlyInternalOn (uncurry (emitDensity c l i j t Z))
    (ChronologicalExpansion.buffer ×ˢ univ) :=
  density_ni hc hl (.const i) (.const j) (.const t) (fun _ _ => ht)
    (fun _ _ => hz) (hz.reg.ni.after NearlyInternalOn.id.snd) NearlyInternalOn.id (mapsTo_id _)

-- Factor NI curry through a generic lemma to avoid expensive defeq.
omit hc hl ht hz [FarApart] in
private lemma slice {f : AsymptoticVector3 → AsymptoticVector3 → AsymptoticVector3}
    (h : NearlyInternalOn (uncurry f) (ChronologicalExpansion.buffer ×ˢ univ))
    {u} (hu : u ∈ ChronologicalExpansion.buffer) (hs : ∀ v ∉ tight, f u v = 0) : Spaceable (f u) :=
  ⟨h.comp ((NearlyInternalOn.const u).prod .id) (fun _ hv => ⟨hu, hv⟩),
    _, fun _ hv => hs _ hv.not_ge⟩

lemma density_spaceable {u} (hu : u ∈ ChronologicalExpansion.buffer) :
    Spaceable (emitDensity c l i j t Z u) :=
  slice (density_joint hc hl i j ht hz) hu (fun _ => density_out hz)

lemma density_reg (v) :
    RegularOn (fun u => emitDensity c l i j t Z u v) ChronologicalExpansion.buffer := by
  by_cases hv : v ∈ tight
  · exact (RegularOn.const _).cross (reg_colForce
      (((c.point_regular l (c.rx i) t).mono (subset_univ _)).sub (.const _))
      (fun _ hu => point_sub_ne hc hl _ _ ht hu (tight_subset_buffer hv)))
  · exact (RegularOn.const 0).congr fun _ _ => density_out hz hv

variable {A : ℝ} (ha : WickBound Z A)
include ha

lemma density_jet (v) {u} (hu : u ∈ ChronologicalExpansion.buffer) :
    JetBound pitch (fun u => emitDensity c l i j t Z u v) u (A * Q 10) := by
  by_cases hv : v ∈ tight
  · have hv' := tight_subset_buffer hv
    have h := point_sub_ne hc hl i j ht hu hv'
    have g := (hc.point_jet hl (hc.domain_rx i) ht hu).sub_const (c.point l (c.tx j) t v)
    have b := hc.point_apart hl i j ht hu hv'
    have r := jetNorm_colForce ((g.mono fun _ hx => le_trans hx b).cjet le_rfl) h le_rfl
    refine ((JetBound.const _).cross r).mono ?_
    trop [hc.frame_bound hl (hc.domain_tx j) ht, hc.upper, ha v hv, b]
  · rw [show (fun u => emitDensity c l i j t Z u v) = fun _ => 0 from
      funext fun _ => density_out hz hv]
    exact (JetBound.const _).mono (norm_zero.trans_le (mul_nonneg ha.nonneg (Real.exp_pos _).le))

/-- A tight bound on the emitter gives a whole-buffer jet bound
on the field at the receiver. -/
lemma emission : RegularOn (emit c l i j t Z) ChronologicalExpansion.buffer ∧
    ∀ u ∈ ChronologicalExpansion.buffer, JetBound pitch
      (emit c l i j t Z) u (SensingAperture.V 2 * A) := by
  obtain ⟨r, k⟩ := cell_integral (density_joint hc hl i j ht hz) (density_reg hc hl i j ht hz)
    (fun _ hv _ => density_out hz hv)
    (fun v _ => density_jet hc hl i j ht hz ha v)
  refine ⟨(RegularOn.const _).smul ((RegularOn.const _).mulVec r), fun u hu => ?_⟩
  refine ((JetBound.const _).smul ((JetBound.const _).mulVec (k u hu))).mono ?_
  trop [hc.frame_inv_bound hl (hc.domain_rx i) ht, hc.lower, ha.nonneg]

omit ha

variable {u : AsymptoticVector3} (hu : u ∈ ChronologicalExpansion.buffer)
include hu

lemma emit_sub {Y} (hy : Wick Y) :
    emit c l i j t (Z - Y) u = emit c l i j t Z u - emit c l i j t Y u := by
  have e : emitDensity c l i j t (Z - Y) u =
      fun v => emitDensity c l i j t Z u v - emitDensity c l i j t Y u v :=
    funext fun v => by simp only [emitDensity, Pi.sub_apply, Matrix.mulVec_sub,
      map_sub, LinearMap.sub_apply]
  unfold emit; rw [e, spaceIntegral_sub (density_spaceable hc hl i j ht hz hu)
    (density_spaceable hc hl i j ht hy hu), Matrix.mulVec_sub, smul_sub]

lemma emit_smul (a : 𝓡) :
    emit c l i j t (a • Z) u = a • emit c l i j t Z u := by
  have e : emitDensity c l i j t (a • Z) u =
      fun v => a • emitDensity c l i j t Z u v :=
    funext fun v => by simp [emitDensity, Matrix.mulVec_smul]
  unfold emit; rw [e, spaceIntegral_smul (density_spaceable hc hl i j ht hz hu),
    Matrix.mulVec_smul, smul_comm]

end One

/-! ## Dual -/

section Dual

variable (i : Ultra C.Row) (j : Ultra C.ColIx) {t : 𝓡}
variable (ht : t ∈ times) {X : Flame} (hx : Lit X)
include ht hx

lemma beta_sub {Y} (hy : Lit Y) :
    EqOn (beta c l i j t (X - Y))
      (beta c l i j t X - beta c l i j t Y) ChronologicalExpansion.buffer := by
  intro u hu
  have hs := emit_sub hc hl i j ht hx.stem hu hy.stem
  have ht := emit_sub hc hl i j ht hx.tip hu hy.tip
  simp only [beta, light, show stem (X - Y) = stem X - stem Y from rfl,
    show tip (X - Y) = tip X - tip Y from rfl,
    Pi.add_apply, Pi.smul_apply, Pi.sub_apply, hs, ht, Prod.mk_sub_mk]
  rw [smul_sub, sub_add_sub_comm]

lemma beta_smul (a : 𝓡) :
    EqOn (beta c l i j t (a • X)) (a • beta c l i j t X) ChronologicalExpansion.buffer := by
  intro u hu
  have hs := emit_smul hc hl i j ht hx.stem hu a
  have ht := emit_smul hc hl i j ht hx.tip hu a
  simp only [beta, light, stem_smul, tip_smul,
    Pi.add_apply, Pi.smul_apply, hs, ht, Prod.smul_mk]
  rw [smul_add, smul_comm (l.clock t)]

lemma beta_ticket {A} (h : Price 1 X A) :
    RegularOn (beta c l i j t X) ChronologicalExpansion.buffer ∧
    ∀ u ∈ ChronologicalExpansion.buffer, JetBound pitch
      (beta c l i j t X) u (SensingAperture.V 3 * A) := by
  obtain ⟨rs, hs⟩ := emission hc hl i j ht hx.stem h.stem
  obtain ⟨rv, hv⟩ := emission hc hl i j ht hx.tip (h.tip zero_lt_one)
  refine ⟨rs.prod (rv.add ((RegularOn.const _).smul rs)), fun u hu => ?_⟩
  refine ((hs u hu).prod ((hv u hu).add ((JetBound.const _).smul (hs u hu)))).mono ?_
  trop [hl.norm_clock t ht, h.nonneg]

end Dual

/-! ## Coherence across bookings with a common frame -/

omit hc hl [FarApart] [Params] in
lemma emit_congr {m : Lease} (h : m.X = l.X) : emit c m = emit c l := by
  unfold emit emitDensity Cues.point Lease.place Cues.frame Lease.jac
  rw [h]

omit hc hl [FarApart] [Params] in
lemma beta_congr {m : Lease} (h : m.X = l.X) {t} (h' : m.clock t = l.clock t) (i j) :
    beta c m i j t = beta c l i j t := by
  unfold beta; rw [emit_congr h, h']

/-- Smoke from any Lantern of emitters. The booking lease can vary;
but keep the aperture chart fixed and sample the clock variation
jointly nearly internally. -/
lemma beta_cloud {i : α → Ultra C.Row} {j : α → Ultra C.ColIx}
    {t : α → 𝓡} {X : α → Flame} {m : α → Lease}
    (hi : NearlyInternalOn i S) (hj : NearlyInternalOn j S)
    (ht : NearlyInternalOn t S) (hm : MapsTo t S times)
    (hx : Lantern X S) {A} (hp : ∀ a ∈ S, Price 1 (X a) A)
    (hv : ∀ a ∈ S, (m a).Valid) (he : ∀ a ∈ S, (m a).X = l.X)
    (hk : NearlyInternalOn (fun a => (m a).clock (t a)) S) :
    Cloud (fun a => beta c (m a) (i a) (j a) (t a) (X a)) S (SensingAperture.V 3 * A) where
  reg a ha := (beta_ticket hc (hv a ha) _ _ (hm ha) (hx.lit ha) (hp a ha)).1
  jet a ha := (beta_ticket hc (hv a ha) _ _ (hm ha) (hx.lit ha) (hp a ha)).2
  ni := by
    have q {Z : α → Plume} (h : WickFamily Z S) :
        NearlyInternalOn (fun p => emit c (m p.1) (i p.1) (j p.1) (t p.1) (Z p.1) p.2)
          (S ×ˢ ChronologicalExpansion.buffer) :=
      (emit_ni hc hl (addCoord hi) (addCoord hj) (addCoord ht) (fun _ hp => hm hp.1)
        (fun p hp => h.wick hp.1)
        (h.ni.comp (NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd)
          (fun _ hp => ⟨hp.1.1, hp.2⟩))
        NearlyInternalOn.id.snd (fun _ hp => hp.2)).congr (fun p hp => by rw [emit_congr (he _ hp.1)])
    exact ((q hx.stem).prod ((q hx.tip).add ((addCoord hk).smul (q hx.stem)))).congr
      (fun _ _ => rfl)

end

end StableCascade.Deletion

end

end OAI.MathematicalPhysics.NavierStokes
