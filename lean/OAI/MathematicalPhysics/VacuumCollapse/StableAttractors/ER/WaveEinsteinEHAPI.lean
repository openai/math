module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinNumerator
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAccel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinEH
public import Mathlib.RingTheory.Derivation.Basic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Lift -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools -- internal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinFieldAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffDet -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffIdentities

-- internal

/-!
# Variational identities

First variation on differential rings, and second variation (formal
self-adjointness through Einstein–Hilbert) also on actual fields.

Our Hilbert density is minus the scalar curvature times volume;
the resulting flux is built from δΓ. The common calculation for
both variations is `divergence_flux`: contract δRic with an
upper tensor density; up to a divergence one gets a term factoring
through that density's covariant derivative.
* Taking the density to be volume times inverse metric kills the
  latter term. This isolates the Euler-Lagrange part of the Hilbert
  variation (`eh_variation`, the variation realized as another
  derivation).
* Taking it to be a variation of that density yields the Green
  identity by antisymmetrizing two variations (`eh_green`).
  Here the cross terms cancel by the algebraic `EH.cross`.
* We then convert the Green identity to wave variables and
  transfer it to fields via `Lift`. We can postpone dealing
  with the actual field of volume densities until the very last
  lemma — one reason for the form of our calculations.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

open scoped PolyRel.Tactic Tensor

namespace Raw

variable {R : Type} [CommRing R] [Algebra ℚ R]
    {g u : Ten R}

/-! ## Density -/

lemma deriv_det (δ : Derivation ℚ R R) (hu : IsInv g u) :
    δ (det g) = det g * tr u (δ ∘ g) := /-impl-/
  Diff.deriv_metric_det δ hu.pair

lemma diff_det {ι : Type} (D : Diff ι R) (i : ι) (hu : IsInv g u) :
    D i (det g) = det g * tr u (D i ∘ g) := /-impl-/
  deriv_det (D.derivation i) hu

lemma deriv_dens (δ : Derivation ℚ R R) (hu : IsInv g u)
    {ρ c : R} (hq : ρ^2 = c * det g) (hc : δ c = 0) (hr : IsUnit ρ) :
    δ ρ = ρ * half * tr u (δ ∘ g) := /-impl-/ by
  have h := congrArg δ hq
  rw [pow_two, Derivation.leibniz, Derivation.leibniz, hc, deriv_det δ hu] at h
  apply hr.mul_right_inj.mp
  ein_tensor with [h, hq]

lemma diff_dens {ι : Type} (D : Diff ι R) (i : ι) (hu : IsInv g u)
    {ρ c : R} (hq : ρ^2 = c * det g) (hc : D i c = 0) (hr : IsUnit ρ) :
    D i ρ = ρ * half * tr u (D i ∘ g) := /-impl-/
  deriv_dens (D.derivation i) hu hq hc hr

/-! ## Flux -/

namespace EH

/-- Trace, on connection-shaped tensors. -/
@[expose] def beta (A : Four (Ten R)) : Four R :=
  fun i => ∑ j, unpack (A j) j i

/-- The EH flux, as a bilinear pairing of the inverse metric
with the variation of the connection. -/
@[expose] def flux (M : Ten R) (A : Four (Ten R)) : Four R :=
  mv M (beta A) - (fun i => tr M (A i))

/-- Connection correction, with sign and weight for transporting an
upper-upper tensor density of weight 1. -/
@[expose] def transport (Γ : Four (Ten R)) (M : Ten R) : Four (Ten R) :=
  fun i => beta Γ i • M -
    (2 : R) • pack (fun a b => ∑ j, unpack (Γ a) i j * unpack M j b)

/-- Variation of densitized inverse metric, divided by volume density. -/
@[expose] def varDensity (u h : Ten R) : Ten R :=
  (half * tr u h) • u - raiseBoth u h

lemma cross (u : Ten R) (A B : Four (Ten R)) :
    ∑ i, flux (transport A u i) B i = ∑ i, flux (transport B u i) A i := /-impl-/ by
  ein_tensor [flux, beta, transport, mv, tr]

/-- Mixed second variation of Γ is symmetric. -/
lemma mixed (u : Ten R) (p : Four (Ten R)) (h : Ten R) (dh : Four (Ten R))
    (k : Ten R) (dk : Four (Ten R)) :
    (fun i => getVar (deltaGamma (withU u h) (fun i => withVar (p i) (dh i))
      (withVar k 0) (fun i => withVar (dk i) 0) i)) =
    (fun i => getVar (deltaGamma (withU u k) (fun i => withVar (p i) (dk i))
      (withVar h 0) (fun i => withVar (dh i) 0) i)) := /-impl-/ by
  ein_dual [deltaGamma, gamma_pair, raiseBoth_pair, withU]

lemma fluxVariation (u : Ten R) (p : Four (Ten R)) (h : Ten R) (dh : Four (Ten R))
    (k : Ten R) (dk : Four (Ten R)) :
    ehFluxVariation u p h dh k dk =
      flux (varDensity u h) (deltaGamma u p k dk) +
      flux u (fun i => getVar (deltaGamma (withU u h) (fun i => withVar (p i) (dh i))
        (withVar k 0) (fun i => withVar (dk i) 0) i)) := /-impl-/ by
  have fst (i : Fin 4) :
      (fun j => (deltaGamma (withU u h) (fun i => withVar (p i) (dh i))
        (withVar k 0) (fun i => withVar (dk i) 0) i j).fst) = deltaGamma u p k dk i := by
    funext j
    polyfst
  ein_dual [ehFluxVariation, ehFlux, varDensity, flux, beta, mv, tr, withU] with [fst]

end EH
open EH

/-- First-order representation of the second flux. -/
lemma current_eq (u : Ten R) (p : Four (Ten R)) (h : Ten R) (dh : Four (Ten R))
    (k : Ten R) (dk : Four (Ten R)) :
    ehCurrent u p h dh k dk =
      flux (varDensity u h) (deltaGamma u p k dk) -
      flux (varDensity u k) (deltaGamma u p h dh) := /-impl-/ by
  rw [ehCurrent, fluxVariation, fluxVariation, mixed, add_sub_add_right_eq_sub]

/-! ## Divergence of the flux -/

variable (D : Diff (Fin 4) R) (hu : IsInv g u)

include hu

namespace EH

/-- Log derivative of volume. -/
@[expose] def theta (u : Ten R) (p : Four (Ten R)) : Four R :=
  fun i => half * tr u (p i)

omit hu in
lemma deltaGamma_eq (g u : Ten R) (h : Ten R) (i : Fin 4) :
    unpack (deltaGamma u (d4 D g) h (d4 D h) i) =
      D.dChrist (unpack g) (unpack u) (unpack h) i := /-impl-/ by
  ein_tensor [deltaGamma, gamma_pair, raiseBoth_pair, d4, Diff.dChrist, Diff.christ, Diff.dInv]

lemma transport_u (i : Fin 4) :
    d4 D u i + theta u (d4 D g) i • u = transport (gamma u (d4 D g)) u i := /-impl-/ by
  rw [hu.d4_inv]
  ein_tensor [theta, tr, raiseBoth_pair, transport, beta, gamma_pair]

lemma transport_var (h : Ten R) (i : Fin 4) :
    d4 D (varDensity u h) i + theta u (d4 D g) i • varDensity u h =
      transport (gamma u (d4 D g)) (varDensity u h) i +
      transport (deltaGamma u (d4 D g) h (d4 D h)) u i := /-impl-/ by
  ein_diff [theta, tr, varDensity, raiseBoth_pair, transport, beta, gamma_pair, deltaGamma, d4]
    with [hu.d4_inv D]

omit hu in
/-- Palatini divergence contraction with an upper tensor density,
modulo its transport defect. M and E represent those two quantities
with a volume density factor stripped. The `theta` terms take care
of differentiating that implicit factor. -/
lemma divergence_flux (M : Ten R) (E : Four (Ten R))
    (hM : ∀ i, d4 D M i + theta u (d4 D g) i • M =
      transport (gamma u (d4 D g)) M i + E i) (h : Ten R) :
    let A := deltaGamma u (d4 D g) h (d4 D h)
    (∑ i, (D i (flux M A i) + theta u (d4 D g) i * flux M A i - flux (E i) A i)) =
      - Diff.trace (unpack M) (D.dRic (unpack g) (unpack u) (unpack h)) := /-impl-/ by
  dsimp only
  unfold Diff.dRic Diff.dCurvature
  simp only [← deltaGamma_eq, ← christ_eq]
  ein_diff [flux, beta, transport, mv, tr, d4, Diff.trace] with [hM]

lemma div_ehFlux (h : Ten R) :
    let J := ehFlux u (d4 D g) h (d4 D h)
    ∑ i, (D i (J i) + theta u (d4 D g) i * J i) =
      - Diff.trace (unpack u) (D.dRic (unpack g) (unpack u) (unpack h)) := /-impl-/ by
  simpa only [Pi.zero_apply,
    show ∀ A, flux (0 : Ten R) A = 0 by ein_tensor [flux, mv, tr], sub_zero] using!
    divergence_flux D u 0 (fun i => by rw [transport_u D hu]; exact (add_zero _).symm) h

lemma derivation_ric (δ : Derivation ℚ R R) (comm : ∀ i x, δ (D i x) = D i (δ x)) (i k : Fin 4) :
    δ (D.ric (unpack g) (unpack u) i k) =
    D.dRic (unpack g) (unpack u) (unpack (δ ∘ g)) i k := /-impl-/ by
  have e (a b c : Fin 4) :
      δ (D.christ (unpack g) (unpack u) a b c) =
      D.dChrist (unpack g) (unpack u) (unpack (δ ∘ g)) a b c := by
    ein_tensor +defeq [Diff.dChrist, Diff.christ, map_sum, map_add, map_sub, Derivation.leibniz,
      Derivation.map_algebraMap, comm, Function.comp_apply]
      with [Diff.deriv_metric_inv δ hu.pair]
  ein_tensor [Diff.ric, Diff.dRic, Diff.curvature, Diff.dCurvature, map_sum, map_add, map_sub,
    Derivation.leibniz, comm, e]

end EH

/-! ## Variational identities -/

/-- Einstein-Hilbert variation using an additional derivation. -/
lemma eh_variation (δ : Derivation ℚ R R)
    (comm : ∀ i x, δ (D i x) = D i (δ x))
    (ρ : R) (hD : ∀ i, D i ρ = ρ * half * tr u (d4 D g i))
    (hδ : δ ρ = ρ * half * tr u (δ ∘ g)) :
    let p := d4 D g
    let h := δ ∘ g
    let r := ric u p (dd4 D g)
    δ (-ρ * tr u r) =
      ρ * pair u h (rev g u r) +
        ∑ i, D i (ρ * ehFlux u p h (d4 D h) i) := /-impl-/ by
  dsimp only
  have e (i k : Fin 4) :
      δ (unpack (ric u (d4 D g) (dd4 D g)) i k) =
      D.dRic (unpack g) (unpack u) (unpack (δ ∘ g)) i k := by
    rw [Raw.ric_eq D hu]; exact derivation_ric D hu δ comm i k
  ein_diff [tr, pair, rev, raiseBoth_pair, map_sum, map_neg, Derivation.leibniz, hD, hδ, theta,
    Diff.trace, Diff.dInv, Function.comp_apply] with
    [div_ehFlux D hu (δ ∘ g), hu, e, Diff.deriv_metric_inv δ hu.pair]

/-- Green identity off shell; θ absorbs volume. -/
lemma eh_green (h k : Ten R) :
    let E := pack (D.ein (unpack g) (unpack u))
    let E' (l : Ten R) := pack (D.dEin (unpack g) (unpack u) (unpack l))
    let J := ehCurrent u (d4 D g) h (d4 D h) k (d4 D k)
    ∑ i, (D i (J i) + theta u (d4 D g) i * J i) =
      pair u h (E' k) - pair u k (E' h) -
      half * (tr u h * pair u k E - tr u k * pair u h E) := /-impl-/ by
  dsimp only
  rw [current_eq]
  have a := divergence_flux D _ _ (transport_var D hu h) k
  have b := divergence_flux D _ _ (transport_var D hu k) h
  ein_diff [pair, raiseBoth_pair, tr, varDensity, Diff.ein, Diff.dEin, Diff.dScal, Diff.dInv,
    Diff.trace] with [a, b, hu,
      cross u (deltaGamma u (d4 D g) h (d4 D h)) (deltaGamma u (d4 D g) k (d4 D k))]

lemma eh_symmetry (hvac : D.ein (unpack g) (unpack u) = 0)
    (h k : Ten R) (ρ : R) (hD : ∀ i, D i ρ = ρ * half * tr u (d4 D g i)) :
    let E' (l : Ten R) := pack (D.dEin (unpack g) (unpack u) (unpack l))
    ρ * (pair u h (E' k) - pair u k (E' h)) =
      ∑ i, D i (ρ * ehCurrent u (d4 D g) h (d4 D h) k (d4 D k) i) := /-impl-/ by
  dsimp only
  have e := eh_green D hu h k
  dsimp only at e
  rw [hvac] at e
  have z (h : Ten R) : pair u h (pack 0) = 0 := by ein_tensor [pair, tr]
  ein_diff [theta, tr, hD, z] with [e]

/-! ## Wave variables -/

omit hu in
lemma current_scale {s t : R} (hst : s * t = 1)
    (u : Ten R) (p : Four (Ten R)) (h : Ten R) (dh : Four (Ten R))
    (k : Ten R) (dk : Four (Ten R)) :
    ehCurrent (t • u) (s • p) (s • h) (s • dh) (s • k) (s • dk) =
    t • ehCurrent u p h dh k dk := /-impl-/ by
  have e (h : Ten R) (dh : Four (Ten R)) :
      deltaGamma (t • u) (s • p) (s • h) (s • dh) = deltaGamma u p h dh := by
    ein_tensor [deltaGamma, gamma_pair, raiseBoth_pair] with [hst]
  rw [current_eq, current_eq, e, e]
  ein_tensor [varDensity, tr, raiseBoth_pair, flux, mv] with [hst]

omit hu in
/-- Pass to rescaled variables (σ positive square-scale, or
more generally just obeying the scaling axioms). -/
lemma eh_green_scaled {j : Inp R} (hj : j.Exact D) (hi : IsInv j.g u)
    {σ τ : R} (hs : j.Scaled D σ τ) (h k : Ten R) :
    let E := j.ein u
    let E' (l : Ten R) := j.linEin u (Inp.metricInput D l)
    let J := physCurrent j.g u j.p j.z h (d4 D h) k (d4 D k)
    ∑ i, (D i (J i) + (theta u j.p i + 2 * j.z i) * J i) =
      pair u h (E' k) - pair u k (E' h) -
      half * (tr u h * pair u k E - tr u k * pair u h E) := /-impl-/ by
  have e := eh_green D (Inp.Exact.physInv hi hs) (σ • h) (σ • k)
  dsimp only at e ⊢
  rw [← hj.ein_eq hi hs, ← hj.linEin_metric hi hs, ← hj.linEin_metric hi hs,
    pack_unpack, pack_unpack, pack_unpack, hj.d_phys hs] at e
  have dh (l : Ten R) :
      d4 D (σ • l) = σ • physD l (d4 D l) j.z := by
    ein_diff [d4, physD] with [hs.grad]
  rw [dh, dh, current_scale hs.mul] at e
  have θ (i : Fin 4) :
      theta (τ • u) (σ • physD j.g j.p j.z) i = theta u j.p i + 4 * j.z i := by
    ein_tensor [theta, tr, physD] with [hs.mul, hi]
  simp only [θ] at e
  have dt (i : Fin 4) : σ * D i τ = -(2 * j.z i) := by
    ein_diff with [congrArg (D i) hs.mul, hs.grad, hs.mul]
  convert congrArg (σ * ·) e using 1
  · ein_diff [physCurrent] with [hs.mul, dt]
  · ein_tensor [pair, tr, raiseBoth_pair] with [hs.mul]

end Raw

/-! ## Field identities -/

open Raw Raw.EH

variable {g h k : TenF} {ell : ScalF} {x : X 4}

lemma currentPhys_cAt {m : ℕ∞}
    (hg : CAt (m+1) g x) (hd : Mat.det (unpack (g x)) ≠ 0)
    (he : CAt (m+1) ell x)
    (hh : CAt (m+1) h x) (hk : CAt (m+1) k x) :
    CAt m (currentPhys ell g h k) x := /-impl-/ by
  have g0 := hg.lower le_self_add
  delta currentPhys
  polysmooth
  · exact ((invTen_cAt hd).lower le_top).chain g0
  · exact grad4_cAt hg
  · exact grad4_cAt he
  · exact hh.lower le_self_add
  · exact grad4_cAt hh
  · exact hk.lower le_self_add
  · exact grad4_cAt hk

lemma greenRaw
    (hg : CAt 2 g x) (hd : Mat.det (unpack (g x)) ≠ 0)
    (he : CAt 2 ell x)
    (hh : CAt 2 h x) (hk : CAt 2 k x) :
    let u := invTen (g x)
    let J := currentPhys ell g h k
    let E := einPhys ell g x
    ∑ i, (pd i (fun y => J y i) x +
        (theta u (grad4 g x) i + 2 * grad4 ell x i) * J x i) =
      pair u (h x) (linEinPhys ell g k x) -
      pair u (k x) (linEinPhys ell g h x) -
      half * (tr u (h x) * pair u (k x) E - tr u (k x) * pair u (h x) E) := /-impl-/
  open Lift in by
    obtain ⟨j, σ, τ, hj, hs, _⟩ := Fits.scaledLift hg (Frozen.ofScale_a (k := 1) he) he .rfl
    obtain ⟨u, hu, mu⟩ := hj.inverse hd
    obtain ⟨H, mh⟩ := lift0 hh
    obtain ⟨K, mk⟩ := lift0 hk
    have mj := hj.slots
    have mg := hj.metric
    have mp := hj.grad
    have mz : ∀ i, (P x).rel 1 (fun y => grad4 ell y i) (j.z i) :=
      fun i => hj.aux (.z i)
    have grad := @grad_rel x
    have J : ∀ i, (P x).rel 1 (fun y => currentPhys ell g h k y i)
        (physCurrent j.g u j.p j.z H (d4 D H) K (d4 D K) i) := by
      delta currentPhys
      polyrel
    have dJ : ∀ i, (P x).rel 2 (pd i (fun y => currentPhys ell g h k y i))
        (D i (physCurrent j.g u j.p j.z H (d4 D H) K (d4 D K) i)) := by
      intro i
      exact match2 (((Match.m1 (J i) le_rfl).pd i (l := 0) le_rfl).val)
    dsimp only
    apply transfer_scalar (x := x) (eh_green_scaled D hj.exact hu hs H K)
    · delta theta
      polyrel
    · have slots := @metricSlots x
      simp only [linEinPhys, Frozen.linEin, Frozen.varEin, einPhys, Frozen.ein, u_input]
      polyrel

/-- At vacuum, the Green form of the physical linearization is
a divergence. -/
lemma greenPhys
    (hg : CAt 2 g x) (hd : Mat.det (unpack (g x)) ≠ 0)
    (he : CAt 2 ell x) (hvac : einPhys ell g x = 0)
    (hh : CAt 2 h x) (hk : CAt 2 k x) :
    let ρ := fun y => density (g y) * Real.exp (2 * ell y)
    let u := invTen (g x)
    ρ x * (pair u (h x) (linEinPhys ell g k x) -
           pair u (k x) (linEinPhys ell g h x)) =
      ∑ i, pd i (fun y => ρ y * currentPhys ell g h k y i) x := /-impl-/ by
  intro ρ u
  let J := currentPhys ell g h k
  have g1 := hg.lower (show (1 : ℕ∞) ≤ 2 by decide)
  have e1 := he.lower (show (1 : ℕ∞) ≤ 2 by decide)
  have sd := ((density_cAt hd).lower le_top).chain g1
  have se : CAt 1 (fun y => Real.exp (2 * ell y)) x := (contDiffAt_const.mul e1).exp
  have sr : CAt 1 ρ x := sd.mul se
  have dj : CAt 1 J x := currentPhys_cAt hg hd he hh hk
  have gr := greenRaw hg hd he hh hk
  have z (l) : pair u l (einPhys ell g x) = 0 := by rw [hvac]; ein_tensor [pair, tr]
  dsimp only at gr
  rw [z, z, mul_zero, mul_zero, sub_self, mul_zero, sub_zero] at gr
  rw [← gr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have ji := CAt.pi_iff.mp dj i
  rw [pd_mul i sr.diff1 ji.diff1]
  have dr : pd i ρ x = ρ x * (theta u (grad4 g x) i + 2 * grad4 ell x i) := by
    rw [pd_mul i sd.diff1 se.diff1, pd_exp2 e1, pd_chain i ((density_cAt hd).diff le_top) g1.diff1,
      fderiv_density hd]
    unfold theta u grad4
    ring
  rw [dr]
  ring

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
