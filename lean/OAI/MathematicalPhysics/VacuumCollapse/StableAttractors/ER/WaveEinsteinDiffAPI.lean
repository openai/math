module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAccel
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondBeatDual
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinAlgebraAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffVariation -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffIdentities -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Diff.GeoTensorDiffDual -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Tensor -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SixthStowPack

-- internal

/-!
# Differential ring identities (V A2, E1)

Physical curvature and gauge on exact jets. We show the two auxiliary
wave equations from Input intertwine the reduced equation with
the generator J and constraint C (see in particular `xAux_eq`,
`cAux_eq`, `bianchi`, `linF_J`, `cAux_linC`). For curvature we identify
our jet formulas with the invariant `Diff` operations on the
*physical* metric, and linearize this identification via dual numbers.

For principal and subprincipal symbols see SymbolAPI.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER

set_option autoImplicit false

open scoped Tensor

open Raw

variable {R : Type} [CommRing R]
    {D : Diff (Fin 4) R} {g u : Ten R}

lemma Raw.IsInv.pair (hu : IsInv g u) :
    Diff.Pair (unpack g) (unpack u) := /-impl-/
  ⟨unpack_swap _, unpack_swap _, hu⟩

namespace Inp

lemma exact_metricInput (D : Diff (Fin 4) R) (g : Ten R) :
    (metricInput D g).Exact D := /-impl-/ by
  refine ⟨rfl, rfl, ?_⟩
  change 0 = d4 D 0
  funext i a; exact (D.zero i).symm

lemma metricInput_g (D : Diff (Fin 4) R) (g : Ten R) :
    (metricInput D g).g = g := rfl

lemma metricInput_p (D : Diff (Fin 4) R) (g : Ten R) :
    (metricInput D g).p = d4 D g := rfl

lemma metricInput_a (D : Diff (Fin 4) R) (g : Ten R) :
    (metricInput D g).a = 0 := rfl

lemma metricInput_z (D : Diff (Fin 4) R) (g : Ten R) :
    (metricInput D g).z = 0 := rfl

lemma metricInput_lam (D : Diff (Fin 4) R) (g : Ten R) :
    (metricInput D g).lam = 0 := rfl

lemma metricInput_f (D : Diff (Fin 4) R) (g : Ten R) :
    (metricInput D g).f = 0 := rfl

variable [Algebra ℚ R] {j : Inp R} {σ τ : R}

lemma Scaled.closed (hs : j.Scaled D σ τ) : D.IsClosed j.z := /-impl-/ by
  intro i k
  apply (IsUnit.of_mul_eq_one _ hs.mul).mul_left_cancel
  ein_diff [hs.grad] with [D.swap i k σ]

end Inp

variable [Algebra ℚ R]

lemma Raw.christ_eq (D : Diff (Fin 4) R) (g u : Ten R) (k : Fin 4) :
    unpack (gamma u (d4 D g) k) = D.christ (unpack g) (unpack u) k := /-impl-/ by
  ein_tensor [gamma, d4, Diff.christ]

lemma Raw.IsInv.d4_inv (hu : IsInv g u) (D : Diff (Fin 4) R) (i : Fin 4) :
    d4 D u i = -raiseBoth u (d4 D g i) := /-impl-/ by
  ein_tensor [d4, raiseBoth_pair, Diff.derivation_apply, Diff.dInv]
    with [Diff.deriv_metric_inv (D.derivation i) hu.pair]

lemma Raw.ric_eq (D : Diff (Fin 4) R) (hu : IsInv g u) :
    unpack (Raw.ric u (d4 D g) (dd4 D g)) = D.ric (unpack g) (unpack u) := /-impl-/ by
  have sw i j k l := D.swap i j (unpack g k l)
  ein_diff [ric, quadratic, dLorenz, lorenz, wave, raiseBoth_pair, gamma_pair, d4, dd4,
    Diff.ric, Diff.curvature, Diff.christ] with [hu.d4_inv D, sw]

lemma Raw.deltaB_zero (g u : Ten R) (a : Aux R) (h : Ten R) (δa : Aux R) :
    deltaB g u a h δa 0 0 = 0 := /-impl-/ by
  have h0 (ι : Type) : withVar (0 : ι → R) 0 = 0 := rfl
  unfold deltaB
  simp only [Pi.zero_apply, h0]
  rw [show B _ _ _ 0 (fun _ => 0) = 0 by ein_tensor [B, symMul, rev, tr]]
  rfl

lemma Raw.snd_B (g u : Ten R) (a : Aux R) (h : Ten R) (δa : Aux R)
    (c c' : Four R) (dc dc' : Four (Four R)) :
    getVar (B (withVar g h) (withU u h) (withVar a δa) (withVar c c')
      (fun i => withVar (dc i) (dc' i))) =
    deltaB g u a h δa c dc + B g u a c' dc' := /-impl-/ by
  ein_dual [deltaB, B, withU, symMul, mv, rev, tr, T, conn]

lemma Inp.linC_expand {j : Inp R} (hu : IsInv j.g u) (δ : Inp R) :
    j.linC u δ =
    lorenz u δ.p - lorenz (raiseBoth u δ.g) j.p -
      mv δ.g (gSourceUpper u j.a) +
      mv j.g (fun k => tr (raiseBoth u δ.g) (conn j.a k)) +
      gSource j.g u δ.a - (2 : R) • δ.z := /-impl-/ by
  unfold linC Inp.C
  rw [Raw.C_expand (show IsInv (Inp.g (withVar j δ)) _ from hu.withVar δ.g)]
  ein_dual [lorenz, gSource, mv, gSourceUpper, tr, conn, T, b, withU,
    g, p, z, a, data, Data.a, Raw.z]

namespace Inp.Exact

variable {j δ : Inp R} {r σ τ : R}

/-! ## Off-shell identities: no scale representative σ needed -/

section OffShell
open scoped PolyRel.Tactic

section
omit [Algebra ℚ R]

variable (hj : j.Exact D)
include hj

lemma Dp (i k : Fin 4) :
    d4 D (j.p k) i = j.q i k := /-impl-/ by
  rw [hj.p, hj.q]; rfl

lemma Dz :
    d4 D j.z = j.dz := /-impl-/ by
  unfold Inp.dz; rw [hj.da]; rfl

lemma onDual (hδ : δ.Exact D) : Inp.Exact (withVar j δ) D.onDual := /-impl-/ by
  constructor
  · funext i k
    apply TrivSqZeroExt.ext
    · exact congrFun (congrFun hj.p i) k
    · exact congrFun (congrFun hδ.p i) k
  · funext i l k
    apply TrivSqZeroExt.ext
    · exact congrFun (congrFun (congrFun hj.q i) l) k
    · exact congrFun (congrFun (congrFun hδ.q i) l) k
  · funext i k
    apply TrivSqZeroExt.ext
    · exact congrFun (congrFun hj.da i) k
    · exact congrFun (congrFun hδ.da i) k

end

variable (hj : j.Exact D) (hu : IsInv j.g u)
include hj hu

lemma dC_eq :
    j.dC u = d4 D (j.C u) := /-impl-/ by
  unfold Inp.dC Inp.C Raw.dC Raw.C
  rw [hj.p, hj.q, hj.da]
  ein_diff [dLorenz, lorenz, physDDlow, physD, dGSource, gSource, mv, gSourceUpper,
    tr, raiseBoth_pair, Raw.z, b, conn, T, d4, dd4] with [hu.d4_inv D, hu]

lemma stress_eq :
    j.stress u = j.ein u + j.lam • j.g + j.B D u (j.C u) - j.f := /-impl-/ by
  rw [Inp.B, ← hj.dC_eq hu]; rfl

lemma linStress_eq (hδ : δ.Exact D) :
    j.linStress u δ =
      j.linEin u δ + j.lam • δ.g + δ.lam • j.g +
      deltaB j.g u j.a δ.g δ.a (j.C u) (d4 D (j.C u)) +
      j.B D u (j.linC u δ) - δ.f := /-impl-/ by
  have hc : Inp.C (withVar j δ) (withU u δ.g) = withVar (j.C u) (j.linC u δ) := by
    funext i
    apply TrivSqZeroExt.ext
    · rw [Tensor.fst_withVar]
      polyfst
    · rw [Tensor.snd_withVar]
      rfl
  rw [linStress, (hj.onDual hδ).stress_eq (hu.withVar δ.g), hc]
  have hb (c k) :
      getVar (Inp.B (withVar j δ) D.onDual (withU u δ.g) (withVar c k)) =
        deltaB j.g u j.a δ.g δ.a c (d4 D c) + j.B D u k :=
    snd_B _ _ _ _ _ _ _ _ _
  ein_dual [linEin, lam, f, g, data, Data.lam, Data.f] with [hb (j.C u) (j.linC u δ)]

/-- The X-wave is C'J (up to normalization). -/
lemma xAux_eq (hz : D.IsClosed j.z) (r : R) (v : Four R) :
    j.xAux D u r v = r • mv u (j.linC u (metricInput D (j.J D v))) := /-impl-/ by
  have sw i k l m := D.swap i k (unpack j.g l m)
  have sv i k l := D.swap i k (v l)
  unfold xAux xF xLow
  congr 1
  rw [linC_expand hu, hj.dC_eq hu]
  unfold Inp.C Inp.J
  rw [Raw.C_expand hu, hj.p, hj.da]
  rw [metricInput_p, metricInput_g, metricInput_a, metricInput_z]
  ein_diff [wave, xFirst, xPot, gSourceUpper, gSource, mv, tr, b, T, conn, z, Raw.z,
    d4, dd4, lorenz, raiseBoth_pair, Raw.J, physD] with [hu, hu.d4_inv D, sw, sv, hz]

lemma divergence_rev (h : Ten R) :
    j.divergence D u (rev j.g u h) =
      lorenz u (d4 D h) - mv h (trConn u j.a (j.C u)) := /-impl-/ by
  unfold divergence Inp.C Gamma
  rw [show trConn _ _ (Raw.C _ _ j.p _) =
    fun k => tr u (gamma u (physD j.g j.p j.z) k) from funext (trConn_C hu j.p j.a), hj.p]
  ein_diff [Raw.div, lorenz, rev, tr, gamma_pair, mv, physD, d4, raiseBoth_pair]
    with [hu, hu.d4_inv D]

omit hj hu in
lemma divergence_sub (h k : Ten R) :
    j.divergence D u (h-k) = j.divergence D u h - j.divergence D u k := /-impl-/ by
  ein_diff [divergence, Raw.div, d4]

omit hj hu in
lemma divergence_zero : j.divergence D u 0 = 0 := /-impl-/ by
  rw [← sub_self (0 : Ten R), divergence_sub, sub_self]

omit hj hu in
lemma B_zero : j.B D u 0 = 0 := /-impl-/ by
  ein_diff [Inp.B, Raw.B, d4, symMul, rev, tr]

/-- The constraint wave is the divergence of B (up to normalization). -/
lemma cAux_eq (r : R) (c : Four R) :
    j.cAux D u r c = (-2 * r) • j.divergence D u (j.B D u c) := /-impl-/ by
  have sw i k l := D.swap i k (c l)
  have ht : (fun k => tr u (j.Gamma u k)) = trConn u j.a (j.C u) :=
    (funext (trConn_C hu j.p j.a)).symm
  unfold cAux cF cLow Inp.B Raw.B
  rw [divergence_sub, hj.divergence_rev hu]
  unfold cPot divergence Gamma
  unfold Gamma at ht
  rw [hj.p] at ht
  rw [hj.p, hj.da]
  ein_diff [Raw.div, wave, cFirst, lorenz, connAct, tr, mv, symMul, d4, dd4, conn, T, z]
    with [hu, ht, sw]

end OffShell

local notation "G" => unpack (σ • j.g)
local notation "U" => unpack (τ • u)

/-! ## Comparison to the physical geometry -/

section Physical

variable (hj : j.Exact D) (hu : IsInv j.g u) (hs : j.Scaled D σ τ)
include hj hu hs

omit hj in
lemma physInv : IsInv (σ • j.g) (τ • u) := /-impl-/ by
  ein_tensor with [hs.mul, hu]

omit hu in
lemma d_phys :
    d4 D (σ • j.g) = σ • physD j.g j.p j.z := /-impl-/ by
  rw [hj.p]
  ein_diff [d4, physD] with [hs.grad]

omit hu in
lemma dd_phys :
    dd4 D (σ • j.g) = σ • (j.q + physDDlow j.g j.p j.z j.dz) := /-impl-/ by
  rw [hj.p, hj.q, ← hj.Dz]
  ein_diff [d4, dd4, physDDlow, physD, hs.grad]

-- hu is harmless here and in J_eq; keep for API uniformity.

set_option linter.unusedSectionVars false in
lemma Gamma_eq (k : Fin 4) :
    unpack (j.Gamma u k) = D.christ G U k := /-impl-/ by
  rw [← Raw.christ_eq, hj.d_phys hs]
  ein_tensor [Gamma, gamma_pair] with [hs.mul]

lemma ric_eq :
    unpack (Raw.ricPhys j.g u j.p j.q j.z j.dz) = D.ric G U := /-impl-/ by
  rw [← Raw.ric_eq D (physInv hu hs), hj.d_phys hs, hj.dd_phys hs]
  unfold ricPhys
  generalize physD j.g j.p j.z = p, j.q + _ = q
  unfold ric quadratic
  rw [show gamma (τ • u) (σ • p) = gamma u p by
    ein_tensor [gamma_pair] with [hs.mul]]
  ein_tensor [lorenz, dLorenz, raiseBoth_pair, wave] with [hs.mul]

lemma ein_eq :
    unpack (j.ein u) = D.ein G U := /-impl-/ by
  unfold Diff.ein Diff.scal
  rw [← hj.ric_eq hu hs]
  ein_tensor [ein, Raw.einPhys, rev, tr, Diff.trace, z, dz] with [hs.mul]

set_option linter.unusedSectionVars false in
lemma J_eq (v : Four R) :
    unpack (σ • j.J D v) = D.lie v G := /-impl-/ by
  rw [Inp.J, hj.p]
  ein_diff [Diff.lie, Raw.J, mv, physD, d4] with [hs.grad]

lemma divergence_eq (f : Ten R) :
    j.divergence D u f = σ • D.div2 G U (unpack f) := /-impl-/ by
  unfold Diff.div2 Diff.nabla2
  simp only [← hj.Gamma_eq hu hs]
  ein_tensor [divergence, Raw.div, d4] with [hs.mul]

set_option backward.isDefEq.respectTransparency.types false in
/-- Variation of the Einstein tensor, allowing a variation l of the log-scale. -/
lemma linEin_eq (hδ : δ.Exact D) (l : R) (hz : δ.z = fun i => D i l) :
    unpack (j.linEin u δ) =
      D.dEin G U (unpack (σ • (δ.g + (2*l) • j.g))) := /-impl-/ by
  let s : DualNumber R := (σ, 2*l*σ)
  let t : DualNumber R := (τ, -(2*l*τ))
  -- Lift both Exact and Scaled, apply ein_eq, and project to ε.
  have sc : Inp.Scaled (withVar j δ) D.onDual s t := by
    constructor
    · refine TrivSqZeroExt.ext hs.mul ?_
      ein_dual [s, t]
    · intro i
      refine TrivSqZeroExt.ext (hs.grad i) ?_
      change D i (2*l*σ) = (2 * withVar j.z δ.z i * s).snd
      ein_diff [s] with [hs.grad, hz]
  let h := σ • (δ.g + (2*l) • j.g)
  have g2 : unpack (s • Inp.g (withVar j δ)) = Diff.dual2 G (unpack h) := by
    funext i k
    apply TrivSqZeroExt.ext
    · rfl
    · ein_dual [Diff.dual2, g, h, s]
  have hp := (physInv (j := withVar j δ) (hu.withVar δ.g) sc).pair
  rw [g2] at hp
  have u2 := hp.unique ((physInv hu hs).pair.dual (unpack_swap h))
  have e := (hj.onDual hδ).ein_eq (hu.withVar δ.g) sc
  rw [g2, u2, Diff.ein_dual] at e
  exact congrArg (fun m i k => (m i k).snd) e

lemma linEin_metric (h : Ten R) :
    unpack (j.linEin u (metricInput D h)) = D.dEin G U (unpack (σ • h)) := /-impl-/ by
  rw [hj.linEin_eq hu hs (exact_metricInput D h) 0 (by
    funext i; exact (D.zero _).symm), metricInput_g, mul_zero, zero_smul, add_zero]

lemma linEin_J (v : Four R) :
    unpack (j.linEin u (metricInput D (j.J D v))) =
      D.lie v (unpack (j.ein u)) := /-impl-/ by
  rw [hj.linEin_metric hu hs, hj.J_eq hu hs, hj.ein_eq hu hs]
  exact D.dEin_lie (physInv hu hs).pair v

lemma divergence_ein : j.divergence D u (j.ein u) = 0 := /-impl-/ by
  rw [hj.divergence_eq hu hs, hj.ein_eq hu hs, D.div2_ein (physInv hu hs).pair, smul_zero]

variable (hl : ∀ i, D i j.lam = 2 * j.z i * j.lam)
include hl

omit hj hu in
lemma const_lam (i : Fin 4) : D i (τ * j.lam) = 0 := /-impl-/ by
  apply (IsUnit.of_mul_eq_one _ hs.mul).mul_left_cancel
  ein_diff [hl, hs.grad] with [congrArg (D i) hs.mul]

omit hj hu hl in
lemma lam_mul (h : Ten R) :
    unpack (j.lam • h) = (τ * j.lam) • unpack (σ • h) := /-impl-/ by
  ein_tensor with [hs.mul]

lemma div_ein_add : j.divergence D u (j.ein u + j.lam • j.g) = 0 := /-impl-/ by
  rw [hj.divergence_eq hu hs, unpack_add, hj.ein_eq hu hs, lam_mul hs,
    D.div2_ein_add (physInv hu hs).pair (const_lam hs hl), smul_zero]

/-- Off-shell intertwining by C, from Bianchi. -/
lemma bianchi (r : R) :
    j.cAux D u r (j.C u) =
      (-2 * r) • j.divergence D u (j.stress u + j.f) := /-impl-/ by
  have e : j.B D u (j.C u) = (j.stress u + j.f) - (j.ein u + j.lam • j.g) := by
    rw [hj.stress_eq hu, sub_add_cancel, add_sub_cancel_left]
  rw [hj.cAux_eq hu, e, divergence_sub, hj.div_ein_add hu hs hl, sub_zero]

lemma cAux_of_solution (hr : unpack u 0 0 * r = 1)
    (hF : j.F u r = 0) (hf : j.f = 0) :
    j.cAux D u r (j.C u) = 0 := /-impl-/ by
  rw [hj.bianchi hu hs hl, (F_zero_iff hu hr).mp hF, hf, add_zero, divergence_zero, smul_zero]

end Physical

/-! ## Consequences at vacuum -/

variable (hj : j.Exact D) (hu : IsInv j.g u) (hs : j.Scaled D σ τ)
    (hr : unpack u 0 0 * r = 1)
    (hF : j.F u r = 0) (hC : j.C u = 0) (hf : j.f = 0)
include hj hu hs hr hF hC hf

omit hs in
lemma vacuum : j.ein u + j.lam • j.g = 0 := /-impl-/ by
  have H := (F_zero_iff hu hr).mp hF
  rwa [hj.stress_eq hu, hC, B_zero, hf, add_zero, sub_zero] at H

lemma ein_vacuum : D.ein G U + (τ*j.lam) • G = 0 := /-impl-/ by
  rw [← lam_mul hs, ← hj.ein_eq hu hs, ← unpack_add, hj.vacuum hu hr hF hC hf]
  rfl

lemma ric_vacuum : D.ric G U = unpack (j.lam • j.g) := /-impl-/ by
  rw [← hj.ric_eq hu hs]
  have he := hj.vacuum hu hr hF hC hf
  unfold ein Raw.einPhys at he
  rw [← hu.rev_rev (Raw.ricPhys _ _ _ _ _ _), eq_neg_of_add_eq_zero_left he]
  ein_tensor [rev, tr] with [hu]

omit hs hf in
lemma linF_metric (h : Ten R) :
    j.linF u r (metricInput D h) =
    stressToF j.g u r (j.linEin u (metricInput D h) + j.lam • h +
      j.B D u (j.linC u (metricInput D h))) := /-impl-/ by
  rw [linF_eq_of_solution hu hr hF, hj.linStress_eq hu (exact_metricInput D h),
    metricInput_lam, metricInput_f, metricInput_g, hC,
    show d4 D (0 : Four R) = 0 by ein_diff [d4],
    deltaB_zero, zero_smul, add_zero, add_zero, sub_zero]

lemma rev_linEin (h : Ten R) :
    unpack (rev j.g u (j.linEin u (metricInput D h) + j.lam • h)) =
    D.dRic G U (unpack (σ • h)) - unpack (j.lam • h) := /-impl-/ by
  have he := hj.linEin_metric hu hs h
  unfold Diff.dEin Diff.dScal Diff.scal at he
  rw [hj.ric_vacuum hu hs hr hF hC hf] at he
  ein_tensor [rev, tr, Diff.trace, Diff.dInv] with [hu, hs.mul, he]

lemma linF_vacuum (h : Ten R) :
    j.linF u r (metricInput D h) =
      (-2 * r) •
        (pack (D.dRic G U (unpack (σ • h))) - j.lam • h +
          rev j.g u (j.B D u (j.linC u (metricInput D h)))) := /-impl-/ by
  rw [hj.linF_metric hu hr hF hC, stressToF, (rev_linear _ _).map_add]
  rw [← pack_unpack (rev _ _ _), hj.rev_linEin hu hs hr hF hC hf, pack_sub, pack_unpack]

variable (hl : ∀ i, D i j.lam = 2 * j.z i * j.lam)
include hl

/-- At vacuum, J sends X-solutions to solutions of the linearized equation. -/
lemma linF_J {v : Four R} (hv : j.xAux D u r v = 0) :
    j.linF u r (metricInput D (j.J D v)) = 0 := /-impl-/ by
  have hc : j.linC u (metricInput D (j.J D v)) = 0 := by
    rw [hj.xAux_eq hu hs.closed] at hv
    rw [← hu.mv_mv (j.linC u _), ← one_smul R (mv u _), ← hr, mul_smul, hv, smul_zero]
    ein_tensor [mv]
  rw [hj.linF_metric hu hr hF hC, hc, B_zero, add_zero]
  suffices j.linEin u (metricInput D (j.J D v)) + j.lam • j.J D v = 0 by
    rw [this, (stressToF_linear ..).map_zero]
  apply unpack_injective
  rw [unpack_add, lam_mul hs, hj.J_eq hu hs, hj.linEin_J hu hs, hj.ein_eq hu hs,
    eq_neg_of_add_eq_zero_left (hj.ein_vacuum hu hs hr hF hC hf)]
  ein_diff [Diff.lie] with [const_lam hs hl]

/-- At vacuum, C' sends linearized solutions to constraint-wave solutions. -/
lemma cAux_linC {h : Ten R} (hh : j.linF u r (metricInput D h) = 0) :
    j.cAux D u r (j.linC u (metricInput D h)) = 0 := /-impl-/ by
  let M := j.linEin u (metricInput D h) + j.lam • h
  have z : j.B D u (j.linC u (metricInput D h)) = 0 - M := by
    rw [eq_sub_iff_add_eq', ← stressToF_left hu hr (_ + _)]
    rw [hj.linF_metric hu hr hF hC] at hh
    unfold M
    rw [hh, (FToStress_linear ..).map_zero]
  rw [hj.cAux_eq hu, z, divergence_sub, divergence_zero]
  suffices j.divergence D u M = 0 by rw [this, sub_self, smul_zero]
  unfold M
  rw [hj.divergence_eq hu hs, unpack_add, hj.linEin_metric hu hs, lam_mul hs,
    D.dEin_bianchi_add (physInv hu hs).pair (unpack_swap _) (const_lam hs hl),
    hj.ein_vacuum hu hs hr hF hC hf]
  ein_diff [Diff.dDiv2, Diff.nabla2]

end Inp.Exact

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER
