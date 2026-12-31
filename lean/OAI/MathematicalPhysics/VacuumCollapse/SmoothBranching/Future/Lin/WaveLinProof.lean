module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Lin.WaveLinRealize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Linearization of the reduced Einstein equations

Provides `Realize`. The lower-order terms are defined by differentiating the frozen
operator (varying the first jet, holding second derivatives fixed). For compatibility,
we pass to the limit in the constraint wave equation. Smooth convergence
of residual difference quotients follows first (even near points where the residual
does not vanish, needed for nonlinear stability). Near the region of vanishing residual,
this convergence plus the homogeneous-linear form of the constraint wave equation
lets us pass to the limit without differentiating its coefficients.

To make formal transport solutions usable without tracking symmetry everywhere,
the linearization is slightly modified off symmetric tensors. Wave operator corrections
and the entire gauge operator are precomposed with symmetrization; this ensures the gauge operator
is invariant while the wave operator commutes with symmetrizing. The Bianchi identity
then holds identically for arbitrary perturbations when one symmetrizes the wave source
on its RHS. Outside the region of vanishing residual this identity holds trivially
for perturbations supported in that region.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Lin

set_option autoImplicit false
noncomputable section
open scoped Extensions.Matrix

open Matrix Filter Set
open scoped Topology ContDiff Matrix.Norms.Elementwise

sb_fix_matrix
open scoped FastInstances FastInstances.Elementwise

section
namespace Impl
open SmoothBranching.Extensions
open PDE

local notation "M" => Mat 4 4
local notation "X" => V 4

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {t : ι → ℝ}

section

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {f : ι → E → F} {g v : E → F} {x : E}

theorem addPert (hf : TendsCAt ∞ l f g x) (ht : Tendsto t l (𝓝 0))
    (hv : ContDiffAt ℝ ∞ v x) :
    TendsCAt ∞ l (fun i y => f i y + t i • v y) g x := by
  simpa only [zero_smul, add_zero] using hf.add ((tendsCAt_const ht).smul hv.tendsCAt)

/-- Differentiating only in the second variable. -/
theorem partialSlope [CompleteSpace G] {Φ : ι → E × F → G} {Φ₀ : E × F → G}
    (hf : TendsCAt ∞ l f g x) (ht : Tendsto t l (𝓝 0)) (hne : ∀ᶠ i in l, t i ≠ 0)
    (hv : ContDiffAt ℝ ∞ v x) (hΦ : TendsCAt ∞ l Φ Φ₀ (x, g x)) :
    TendsCAt ∞ l
      (fun i y => (t i)⁻¹ • (Φ i (y, f i y + t i • v y) - Φ i (y, f i y)))
      (fun y => fderiv ℝ (fun e => Φ₀ (y, e)) (g y) (v y)) x := by
  have hd : TendsCAt ∞ l
      (fun i y => (t i)⁻¹ • ((y, f i y + t i • v y) - (y, f i y)))
      (fun y => (0, v y)) x := by
    refine (tendsCAt_fixed.prodMk hv.tendsCAt).congr ?_ (EventuallyEq.refl _ _)
    filter_upwards [tendsto_fst.eventually hne] with ⟨i, y⟩ hi
    simp [Prod.mk_sub_mk, inv_smul_smul₀ hi]
  refine ((tendsCAt_id.prodMk hf).smul_sub_post (tendsCAt_id.prodMk (addPert hf ht hv))
    hd hΦ (by simp) (by simp)).congr (Eventually.of_forall fun _ => rfl) ?_
  have hxy := continuousAt_id.prodMk hf.contDiffAt.continuousAt
  filter_upwards [hxy.eventually (hΦ.eventually_differentiableAt₀ (by simp))] with y hy
  exact (DFunLike.congr_fun (fderiv_slice2 hy) (v y)).symm

end

abbrev Jet (E : Type) := E × (Fin 4 → E)

def jet (u : X → E) (x : X) : Jet E := (u x, grad u x)

variable {I : Set ℝ} {K : Set X} {x : X}

section
variable {u : X → E} {f : ι → X → E}

theorem jetS (hI : IsOpen I) (hu : S I K u) : S I K (jet u) :=
  hu.prodMk (hu.grad hI)

theorem pdT (hu : TendsCAt ∞ l f u x) (j : Fin 4) :
    TendsCAt ∞ l (fun i => pd j (f i)) (pd j u) x :=
  (hu.fderiv_right (by simp)).clm_apply tendsCAt_fixed

theorem jetT (hu : TendsCAt ∞ l f u x) : TendsCAt ∞ l (fun i => jet (f i)) (jet u) x :=
  hu.prodMk (TendsCAt.pi (pdT hu))

theorem waveT {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {a : ι → D → M} {a₀ : D → M} {p : D → X} {d : D}
    (ha : TendsCAt ∞ l a a₀ d) (hp : ContDiffAt ℝ ∞ p d)
    (hu : TendsCAt ∞ l f u (p d)) :
    TendsCAt ∞ l (fun i y => wavePrincipal (a i y) (f i) (p y))
      (fun y => wavePrincipal (a₀ y) u (p y)) d :=
  TendsCAt.sum fun j _ => TendsCAt.sum fun k _ =>
    ((ha.apply j).apply k).smul (hp.tendsCAt.andThen (pdT (pdT hu k) j))

end

/-- Standing hypotheses on a background; parameter `Λ` included for inference. -/
structure Background (Λ : ℝ) (I : Set ℝ) (σ : X → Ein.Settings) (g : X → M) : Prop where
  hI : IsOpen I
  hσ : S I univ σ
  hg : S I univ g
  hs : ∀ x ∈ slab I, (g x).IsSymm
  hd : ∀ x ∈ slab I, (g x).det ≠ 0

attribute [local irreducible] Ein.PΛ Ein.gaugeBase Ein.Q

/-- Evaluate the residual, freezing the second derivatives of the metric. -/
def Z (Λ : ℝ) (σ : X → Ein.Settings) (g : X → M) (x : X) (z : Jet M) : M × X :=
  (wavePrincipal z.1⁻¹ g x - Ein.PΛ Λ (σ x) (grad σ x) z.1 z.2, Ein.gauge (σ x) z.1 z.2)

def dZ (Λ : ℝ) (σ : X → Ein.Settings) (g : X → M) (x : X) :=
  fderiv ℝ (Z Λ σ g x) (jet g x)

variable {Λ : ℝ} {σ : X → Ein.Settings} {g : X → M} (H : Background Λ I σ g)
include H

theorem ZT {ĝ : ι → X → M} (hx : x ∈ slab I) (hg : TendsCAt ∞ l ĝ g x) :
    TendsCAt ∞ l (fun i p => Z Λ σ (ĝ i) p.1 p.2)
      (fun p => Z Λ σ g p.1 p.2) ((x, jet g x) : X × Jet M) := by
  let z := (x, jet g x)
  have s := (H.hσ.contDiffAt H.hI hx).comp z contDiffAt_fst
  have ds := ((H.hσ.grad H.hI).contDiffAt H.hI hx).comp z contDiffAt_fst
  have f : ContDiffAt ℝ ∞ Prod.snd z := contDiffAt_snd
  have d : z.2.1.det ≠ 0 := H.hd x hx
  have hw := waveT ((f.fst.matrix_inv d).tendsCAt) contDiffAt_fst hg
  exact (hw.sub (Ein.PΛ_cd Λ s ds f.fst f.snd d).tendsCAt).prodMk
    (Ein.gauge_cd s f.fst f.snd d).tendsCAt

theorem Zcd (hx : x ∈ slab I) :
    ContDiffAt ℝ ∞ (fun p => Z Λ σ g p.1 p.2) ((x, jet g x) : X × Jet M) :=
  (ZT H hx ((H.hg.contDiffAt H.hI hx).tendsCAt (l := pure ()))).contDiffAt

theorem Zd (hx : x ∈ slab I) : DifferentiableAt ℝ (Z Λ σ g x) (jet g x) :=
  ((Zcd H hx).differentiableAt (by simp)).comp _ (differentiableAt_const x |>.prodMk
    differentiableAt_id)

theorem dZS : S I univ (dZ Λ σ g) := by
  have hj := jetS H.hI H.hg
  refine S.mk_univ (fun x hx => ContDiffAt.contDiffWithinAt ?_) (PerOn.mk ?_)
  · exact ContDiffAt.fderiv (f := Z Λ σ g) (Zcd H hx) (hj.contDiffAt H.hI hx) (by simp)
  · intro x hx n
    have hz : Z Λ σ g (x + latt4 n) = Z Λ σ g x := by
      funext z
      unfold Z
      rw [H.hσ.per.add_latt4 hx n, (H.hσ.grad H.hI).per.add_latt4 hx n]
      have hw := (H.hg.box (S.const z.1⁻¹) H.hI).per.add_latt4 hx n
      unfold box at hw
      rw [hw]
    unfold dZ
    rw [hz, hj.per.add_latt4 hx n]

omit H in
theorem c₂ {u : X → E} (hu : ContDiffAt ℝ ∞ u x) : ContDiffAt ℝ 2 u x :=
  hu.of_le (WithTop.coe_le_coe.mpr le_top)

omit H in
theorem invariant {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a b : F →L[ℝ] G) {f : E → F} {e} (hf : DifferentiableAt ℝ f e)
    (h : ∀ y, a (f y) = b (f y)) (v : E) :
    a (fderiv ℝ f e v) = b (fderiv ℝ f e v) := by
  have ha := a.hasFDerivAt.comp e hf.hasFDerivAt
  have heq : a ∘ f = b ∘ f := funext h
  rw [heq] at ha
  exact DFunLike.congr_fun (ha.unique (b.hasFDerivAt.comp e hf.hasFDerivAt)) v

theorem dZ_symm (hx : x ∈ slab I) (v : Jet M) :
    symmMat (dZ Λ σ g x v).1 = (dZ Λ σ g x v).1 := by
  let b := ContinuousLinearMap.fst ℝ M X
  refine invariant (symmMat.comp b) b (Zd H hx) ?_ v
  intro z
  change symmMat (_ - _) = _
  have heq : (fun y => symmMat (g y)) =ᶠ[𝓝 x] g :=
    ((isOpen_slab H.hI).eventually_mem hx).mono fun y hy => symmMat_of_isSymm (H.hs y hy)
  rw [map_sub, symmMat_of_isSymm (Ein.PΛ_symm ..), ← wavePrincipal_clm _ _
    (c₂ (H.hg.contDiffAt H.hI hx)), wavePrincipal_congr _ heq]
  rfl

omit H in
theorem affineDir {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a : F →L[ℝ] G) {f : E → F} {e} (hf : DifferentiableAt ℝ f e) (v : E) (w : G)
    (h : ∀ t : ℝ, a (f (e + t • v)) = a (f e) + t • w) :
    a (fderiv ℝ f e v) = w := by
  have line {X' : Type} [NormedAddCommGroup X'] [NormedSpace ℝ X'] (x y : X') :
      HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
    exact ((ContinuousLinearMap.toSpanSingleton ℝ y).hasFDerivAt.const_add x)
  have hd := a.hasFDerivAt.comp e hf.hasFDerivAt
  have hm := hd.comp_hasDerivAt_of_eq 0 (line e v) (by simp)
  rw [show (a ∘ f) ∘ (fun t : ℝ => e + t • v) = _ from funext h] at hm
  exact hm.unique (line _ _)

theorem dZ_gauge (hx : x ∈ slab I) (v : Fin 4 → M) :
    (dZ Λ σ g x (0, v)).2 = Ein.gaugePrincipal (g x) v := by
  refine affineDir (ContinuousLinearMap.snd ℝ M X) (Zd H hx) (0, v) _ ?_
  intro t
  change Ein.gauge (σ x) (g x + t • 0) (grad g x + t • v) =
    Ein.gauge (σ x) (g x) (grad g x) + _
  rw [smul_zero, add_zero]
  unfold Ein.gauge
  rw [(Ein.gaugePrincipal_linear _).map_add, (Ein.gaugePrincipal_linear _).map_smul,
    add_right_comm]

omit H in
theorem gaugeSymbol {g m : M} (hg : g.IsSymm) (hm : m.IsSymm) (ξ : X) :
    Ein.gaugePrincipal g (fun i => ξ i • m) =
      m *ᵥ (g⁻¹ *ᵥ ξ) - ((g⁻¹ * m).trace / 2) • ξ := by
  funext i
  simp only [Ein.gaugePrincipal, Pi.sub_apply, Pi.smul_apply, Matrix.smul_apply, mulVec,
    dotProduct, trace, diag_apply, Matrix.mul_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hg.inv.apply a b, hm.apply b i]
    ring
  · simp only [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hm.apply a b]
    ring

/-! ## Building the linear operators -/

omit H
section
open ContinuousLinearMap

def symJet : Jet M →L[ℝ] Jet M :=
  symmMat.prodMap (pi fun i => symmMat.comp (ContinuousLinearMap.proj i))

theorem symJet_jet {u : X → M} (hu : ContDiffAt ℝ ∞ u x) :
    symJet (jet u x) = jet (fun y => symmMat (u y)) x := by
  rw [jet, jet, grad_clm _ (hu.differentiableAt (by simp))]
  rfl

theorem symJet_twice (z : Jet M) : symJet (symJet z) = symJet z :=
  Prod.ext (symmMat_symmMat _) (funext fun _ => symmMat_symmMat _)

def lin (Λ : ℝ) (σ : X → Ein.Settings) (g : X → M) (x : X) :=
  (dZ Λ σ g x).comp symJet

def rhs (σ : X → Ein.Settings) (g : X → M) (x : X) :=
  Ein.Q (σ x) (grad σ x) (g x) (grad g x)

def pack (Λ : ℝ) (σ : X → Ein.Settings) (g : X → M) : Pack where
  L := ⟨fun x => (fst ℝ _ _).comp (lin Λ σ g x)⟩
  G := ⟨fun x => (snd ℝ _ _).comp (lin Λ σ g x)⟩
  Q := ⟨fun x => -(rhs σ g x).comp (inl ℝ _ _)⟩
  B := ⟨fun x => (rhs σ g x).comp (inr ℝ _ _)⟩

theorem wave_eq (u : X → M) :
    (pack Λ σ g).L.wave g⁻¹ u x =
      wavePrincipal (g x)⁻¹ u x + (dZ Λ σ g x (symJet (jet u x))).1 := rfl

theorem act_eq (u : X → M) :
    (pack Λ σ g).G.act u x = (dZ Λ σ g x (symJet (jet u x))).2 := rfl

theorem composeS {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a : X → F →L[ℝ] G} {b : X → E →L[ℝ] F}
    (ha : S I univ a) (hb : S I univ b) :
    S I univ (fun x => (a x).comp (b x)) :=
  S.mk_univ (ha.cd.clm_comp hb.cd) (ha.per.comp₂ hb.per (fun f g => f.comp g))

include H

theorem rhsS : S I univ (rhs σ g) := by
  have ds := H.hσ.grad H.hI
  have dg := H.hg.grad H.hI
  refine S.mk_univ (fun x hx => ?_) (PerOn.mk fun x hx n => ?_)
  · exact (Ein.Q_cd (H.hσ.contDiffAt H.hI hx) (ds.contDiffAt H.hI hx)
      (H.hg.contDiffAt H.hI hx) (dg.contDiffAt H.hI hx) (H.hd x hx)).contDiffWithinAt
  · unfold rhs
    rw [H.hσ.per.add_latt4 hx, ds.per.add_latt4 hx, H.hg.per.add_latt4 hx, dg.per.add_latt4 hx]

theorem linS : S I univ (lin Λ σ g) :=
  composeS (dZS H) (S.const symJet)

theorem LS : (pack Λ σ g).L.Smooth I :=
  composeS (S.const (fst ℝ M X)) (linS H)

theorem GS : (pack Λ σ g).G.Smooth I :=
  composeS (S.const (snd ℝ M X)) (linS H)

theorem QS : (pack Λ σ g).Q.Smooth I :=
  (composeS (rhsS H) (S.const (inl ℝ _ _))).neg

theorem BS : (pack Λ σ g).B.Smooth I :=
  composeS (rhsS H) (S.const (inr ℝ _ _))

end

include H

theorem symbol (hx : x ∈ slab I) (ξ : X) (m : M) :
    (pack Λ σ g).G.symbol x ξ m =
      symmMat m *ᵥ ((g x)⁻¹ *ᵥ ξ) - (((g x)⁻¹ * symmMat m).trace / 2) • ξ := by
  change (dZ Λ σ g x (symJet (0, fun i => ξ i • m))).2 = _
  have hz : symJet (0, fun i => ξ i • m) = (0, fun i => ξ i • symmMat m) :=
    Prod.ext (map_zero symmMat) (funext fun _ => map_smul symmMat _ _)
  rw [hz, dZ_gauge H hx, gaugeSymbol (H.hs x hx) (isSymm_symmMat _)]

variable {u : X → M}

theorem wave_symm (hu : S I K u) (hx : x ∈ slab I) :
    (pack Λ σ g).L.wave g⁻¹ (fun y => symmMat (u y)) x =
      symmMat ((pack Λ σ g).L.wave g⁻¹ u x) := by
  have h := hu.contDiffAt H.hI hx
  rw [wave_eq, wave_eq, ← symJet_jet h, symJet_twice, map_add, dZ_symm H hx,
    wavePrincipal_clm _ _ (c₂ h)]

theorem act_symm (hu : S I K u) (hx : x ∈ slab I) :
    (pack Λ σ g).G.act (fun y => symmMat (u y)) x = (pack Λ σ g).G.act u x := by
  rw [act_eq, act_eq, ← symJet_jet (hu.contDiffAt H.hI hx), symJet_twice]

attribute [local irreducible] dZ pack

/-! ## Secant identity -/

theorem symJet_fixed (hu : S I K u) (hs : ∀ x ∈ slab I, (u x).IsSymm) (hx : x ∈ slab I) :
    symJet (jet u x) = jet u x := by
  have heq : (fun y => symmMat (u y)) =ᶠ[𝓝 x] u :=
    ((isOpen_slab H.hI).eventually_mem hx).mono fun y hy => symmMat_of_isSymm (hs y hy)
  rw [symJet_jet (hu.contDiffAt H.hI hx)]
  exact Prod.ext heq.eq_of_nhds (grad_congr heq)

omit H in
theorem residual_slope (hg : ContDiffAt ℝ 2 g x) (hu : ContDiffAt ℝ 2 u x)
    {r : ℝ} (hr : r ≠ 0) :
    r⁻¹ • (residual Λ σ (g + r • u) x - residual Λ σ g x) =
      (wavePrincipal ((g + r • u) x)⁻¹ u x, 0) +
        r⁻¹ • (Z Λ σ g x (jet g x + r • jet u x) - Z Λ σ g x (jet g x)) := by
  have hs : ContDiffAt ℝ 2 (fun y => r • u y) x := (contDiffAt_const (c := r)).smul hu
  have hz : grad (g + r • u) x = grad g x + r • grad u x :=
    (grad_add (hg.differentiableAt (by decide)) (hs.differentiableAt (by decide))).trans
      (congrArg _ (grad_const_smul ..))
  have hw : wavePrincipal ((g + r • u) x)⁻¹ (g + r • u) x =
      wavePrincipal ((g + r • u) x)⁻¹ g x + r • wavePrincipal ((g + r • u) x)⁻¹ u x :=
    (wavePrincipal_add _ hg hs).trans (congrArg _ (wavePrincipal_const_smul ..))
  have hid : residual Λ σ (g + r • u) x =
      r • (wavePrincipal ((g + r • u) x)⁻¹ u x, 0) + Z Λ σ g x (jet g x + r • jet u x) := by
    unfold residual Ein.C
    rw [Ein.FΛ_wave]
    rw [hw, hz, add_comm _ (r • _), add_sub_assoc]
    simp only [Prod.smul_mk, smul_zero, Z, Prod.mk_add_mk, zero_add]
    rfl
  rw [hid, show residual Λ σ g x = Z Λ σ g x (jet g x) by unfold residual; rw [Ein.FΛ_wave]; rfl,
    add_sub_assoc, smul_add, inv_smul_smul₀ hr]

theorem pair_eq (hu : S I K u) (hs : ∀ x ∈ slab I, (u x).IsSymm) (hx : x ∈ slab I) :
    (wavePrincipal (g x)⁻¹ u x, 0) + dZ Λ σ g x (jet u x) =
      ((pack Λ σ g).L.wave g⁻¹ u x, (pack Λ σ g).G.act u x) := by
  rw [wave_eq, act_eq, symJet_fixed H hu hs hx]
  exact Prod.ext rfl (zero_add _)

theorem secant : (pack Λ σ g).Secant I K Λ σ g := by
  intro ι l t ĝ h hg ht hne hh hs x hx
  have h₁ := partialSlope (jetT (hg x hx)) ht hne
    ((jetS H.hI hh).contDiffAt H.hI hx) (ZT H hx (hg x hx))
  have hd := hh.contDiffAt H.hI hx
  have ha := (addPert (hg x hx) ht hd).post (contDiffAt_matrix_inv (H.hd x hx))
  have h₂ := waveT ha contDiffAt_id hd.tendsCAt
  refine ((h₂.prodMk (tendsCAt_fixed (c := (0 : X)))).add h₁).congr ?_ ?_
  · have he : ∀ᶠ z in l ×ˢ 𝓝 x, ContDiffAt ℝ 2 (ĝ z.1) z.2 :=
      (hg x hx).eventually_contDiffAt (WithTop.coe_le_coe.mpr le_top) (by simp)
    filter_upwards [tendsto_fst.eventually hne, he,
      tendsto_snd.eventually ((isOpen_slab H.hI).eventually_mem hx)] with z hz hg' hz'
    exact (residual_slope hg' (c₂ (hh.contDiffAt H.hI hz')) hz).symm
  · filter_upwards [(isOpen_slab H.hI).eventually_mem hx] with y hy
    have he := pair_eq H hh hs hy
    unfold dZ at he
    exact he

/-! ## Bianchi identity -/

/-- The propagation identity at `x`. -/
def Compatible (σ : X → Ein.Settings) (g : X → M) (x : X)
    (f : X → M) (c : X → X) : Prop :=
  wavePrincipal (g x)⁻¹ c x = rhs σ g x (jet c x, jet f x)

omit H in
theorem jet_smul (r : ℝ) (f : X → E) :
    jet (fun y => r • f y) x = r • jet f x :=
  Prod.ext rfl (grad_const_smul ..)

omit H in
theorem Compatible.smul {f : X → M} {c : X → X} (hc : Compatible σ g x f c)
    (r : ℝ) :
    Compatible σ g x (fun y => r • f y) (fun y => r • c y) := by
  unfold Compatible at *
  rw [jet_smul, jet_smul, wavePrincipal_const_smul, hc, ← map_smul]
  rfl

omit H in
theorem Compatible.wave {f : X → M} {c : X → X} (hc : Compatible σ g x f c) :
    (pack Λ σ g).Q.wave g⁻¹ c x = (pack Λ σ g).B.act f x := by
  have he : (jet c x, jet f x) = (0, jet f x) + (jet c x, 0) :=
    (Prod.ext (zero_add _) (add_zero _)).symm
  unfold Compatible at hc
  unfold pack
  change wavePrincipal (g x)⁻¹ c x + -rhs σ g x (jet c x, 0) =
    rhs σ g x (0, jet f x)
  rw [hc, he, map_add, add_neg_cancel_right]

theorem compatible_limit [l.NeBot] (hx : x ∈ slab I)
    {ĝ : ι → X → M} {f : X → M} {c : X → X} {f' : ι → X → M} {c' : ι → X → X}
    (hg : TendsCAt ∞ l ĝ g x) (hf : TendsCAt ∞ l f' f x) (hc : TendsCAt ∞ l c' c x)
    (he : ∀ᶠ i in l, Compatible σ (ĝ i) x (f' i) (c' i)) :
    Compatible σ g x f c := by
  have hr : Tendsto (fun i => rhs σ (ĝ i) x) l (𝓝 (rhs σ g x)) := by
    have hd : ContDiffAt ℝ ∞ (fun z : Jet M =>
        Ein.Q (σ x) (grad σ x) z.1 z.2) (jet g x) :=
      Ein.Q_cd contDiffAt_const contDiffAt_const contDiffAt_fst contDiffAt_snd (H.hd x hx)
    exact hd.continuousAt.tendsto.comp ((jetT hg).tendsto_apply tendsto_const_nhds)
  have h₁ := (waveT (hg.post (contDiffAt_matrix_inv (H.hd x hx))) contDiffAt_id
    hc).tendsto_apply tendsto_const_nhds
  have h₂ := ((tendsCAt_const hr).clm_apply ((jetT hc).prodMk (jetT hf))).tendsto_apply
    tendsto_const_nhds
  exact tendsto_nhds_unique_of_eventuallyEq h₁ h₂ he

variable [Ein.Reduction]

theorem compatible_near (hu : S I K u) (hs : ∀ x ∈ slab I, (u x).IsSymm)
    (hx : x ∈ slab I) (hvan : ∀ᶠ y in 𝓝 x, Ein.FΛ Λ σ g y = 0 ∧ Ein.C σ g y = 0) :
    Compatible σ g x ((pack Λ σ g).L.wave g⁻¹ u) ((pack Λ σ g).G.act u) := by
  let l := 𝓝[≠] (0 : ℝ)
  let ĝ (t : ℝ) := g + t • u
  have ht : Tendsto (fun t => t) l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hg₀ : TendsCOn ∞ l (fun _ => g) g (slab I) :=
    fun _ hy => (H.hg.contDiffAt H.hI hy).tendsCAt
  have hg : TendsCAt ∞ l ĝ g x := addPert (hg₀ x hx) ht (hu.contDiffAt H.hI hx)
  have hp : TendsCAt ∞ l (fun t y => t⁻¹ • residual Λ σ (ĝ t) y)
      (fun y => ((pack Λ σ g).L.wave g⁻¹ u y, (pack Λ σ g).G.act u y)) x := by
    refine (secant H hg₀ ht self_mem_nhdsWithin hu hs x hx).congr ?_ (EventuallyEq.refl _ _)
    filter_upwards [tendsto_snd.eventually hvan] with ⟨t, y⟩ hy
    have hr : residual Λ σ g y = 0 := Prod.ext hy.1 hy.2
    change t⁻¹ • (residual Λ σ (ĝ t) y - residual Λ σ g y) = t⁻¹ • residual Λ σ (ĝ t) y
    rw [hr, sub_zero]
  refine compatible_limit H hx hg hp.fst hp.snd ?_
  have hd := continuous_id.matrix_det.continuousAt.eventually_ne (H.hd x hx)
  filter_upwards [(hg.tendsto_apply tendsto_const_nhds).eventually hd] with t ht'
  refine Compatible.smul (f := Ein.FΛ Λ σ (ĝ t)) (c := Ein.C σ (ĝ t)) ?_ t⁻¹
  have hĝ : ContDiffAt ℝ ∞ (ĝ t) x := (H.hg.contDiffAt H.hI hx).add
    ((contDiffAt_const (c := t)).smul (hu.contDiffAt H.hI hx))
  refine Ein.box_CΛ Λ (c₂ (H.hσ.contDiffAt H.hI hx))
    ⟨hĝ.of_le (WithTop.coe_le_coe.mpr le_top), ?_, ht'⟩
  filter_upwards [(isOpen_slab H.hI).eventually_mem hx] with y hy
  exact (H.hs y hy).add ((hs y hy).smul t)

theorem good (hv : ∀ x ∈ slab I, x ∈ K → ∀ᶠ y in 𝓝 x, Ein.FΛ Λ σ g y = 0 ∧ Ein.C σ g y = 0) :
    (pack Λ σ g).Good I K g where
  L_S := LS H
  G_S := GS H
  Q_S := QS H
  B_S := BS H
  symbol := symbol H
  wave_symm {u} hu {x} hx := wave_symm H hu hx
  act_symm {u} hu {x} hx := act_symm H hu hx
  bianchi {u} hu {x} hx := by
    have hm := S.const (I := I) (symmMat (ι := Fin 4))
    by_cases hk : x ∈ K
    · have hw : S I K (fun y => symmMat (u y)) :=
        hm.clm_apply hu
      have he := (compatible_near H hw (fun _ _ => isSymm_symmMat _) hx (hv x hx hk)).wave (Λ := Λ)
      refine (First.wave_congr _ _ ?_).trans (he.trans (First.act_congr _ ?_))
      · exact ((isOpen_slab H.hI).eventually_mem hx).mono fun _ hy => (act_symm H hu hy).symm
      · exact ((isOpen_slab H.hI).eventually_mem hx).mono fun _ hy => wave_symm H hu hy
    · have hi : S I univ g⁻¹ := H.hg.comp (g := (·⁻¹)) fun y hy =>
        contDiffAt_matrix_inv (H.hd y hy)
      have hl := (QS H).wave ((GS H).act hu H.hI) hi H.hI
      have hr := (BS H).act (hm.clm_apply ((LS H).wave hu hi H.hI)) H.hI
      exact (hl.eq_zero hx hk).trans (hr.eq_zero hx hk).symm

end Impl
end

section
open PDE

public theorem makeRealize [Ein.Reduction] : Realize where
  realize {I K Λ σ g} hI hσ hg hs hd hv := by
    have H : Impl.Background Λ _ _ _ := ⟨hI, hσ, hg, hs, hd⟩
    exact ⟨_, Impl.good H hv, Impl.secant H⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Future.Lin.makeRealize

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Lin
