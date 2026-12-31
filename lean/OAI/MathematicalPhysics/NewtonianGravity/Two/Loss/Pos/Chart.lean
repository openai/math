module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Gate.PosSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Pos.Vertical
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Hol.Odd
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Mel.Spec
import OAI.MathematicalPhysics.NewtonianGravity.AutoDiff
import OAI.MathematicalPhysics.NewtonianGravity.VectorTactic.Vector
import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Pos

open Mel Hol Filter Topology
open scoped FastNormed FastBox Matrix.Norms.Operator ContDiff

/-! ## Canonical changes of coordinates -/

@[expose] public section
open ContinuousLinearMap Symp

/-- Map on collinear points. -/
def footprint (U : JSect → JSect) (z : Plane) : Plane :=
  (U (onCol z)).2.2

/-- Canonical change of section coordinates, from loss coordinates.
Scale K accounts for units; preserves collinear locus. -/
structure Canonical (K : ℝ) (U : JSect → JSect) (z : Plane) : Prop where
  ne : K ≠ 0
  smooth : ContDiffAt ℝ 7 U (onCol z)
  spin : ∀ᶠ x in 𝓝 (onCol z), (U x).1 = K * x.1
  symp : ∀ᶠ x in 𝓝 (onCol z),
    Preserves (K • Ω) (portForm 2) (leafD (Prod.snd ∘ U) x)
  col : ∀ᶠ a in 𝓝 z, projOdd (U (onCol a)) = 0

variable {K : ℝ} {U W : JSect → JSect} {z : Plane}

/-! ## Pointwise canonical derivative -/

private def leaf (L : JSect →L[ℝ] JSect) : Sect →L[ℝ] Sect :=
  snd .. ∘L L ∘L inr ..

private structure FramesD (K : ℝ) (L : JSect →L[ℝ] JSect) : Prop where
  spin (v) : (L v).1 = K * v.1
  symp : Preserves (K • Ω) (portForm 2) (leaf L)

variable {L : JSect →L[ℝ] JSect}

private lemma FramesD.apply_leaf (h : FramesD K L) (v : Sect) :
    L (0, v) = (0, leaf L v) :=
  Prod.ext ((h.spin _).trans (mul_zero _)) rfl

private lemma half_ne : -(2 : ℝ)⁻¹ ≠ 0 :=
  neg_ne_zero.mpr (inv_ne_zero two_ne_zero)

private lemma symp_Ω : IsSymp Ω :=
  (isSymp_canon ℝ).prodForm ((isSymp_canon ℝ).smul half_ne)

private lemma FramesD.invertible (h : FramesD K L) (hK : K ≠ 0) : L.IsInvertible := by
  refine isInvertible_of_injective ((injective_iff_map_eq_zero L).mpr ?_) rfl
  rintro ⟨j, v⟩ hv
  obtain rfl : j = 0 :=
    (mul_eq_zero.mp ((h.spin _).symm.trans (congrArg Prod.fst hv))).resolve_left hK
  have hs := h.symp.injective (symp_Ω.smul hK)
  exact Prod.ext rfl (hs ((congrArg Prod.snd hv).trans (map_zero (leaf L)).symm))

private lemma leaf_eq {x} (h : DifferentiableAt ℝ U x) :
    leafD (Prod.snd ∘ U) x = leaf (fderiv ℝ U x) := by
  apply ContinuousLinearMap.ext
  intro v
  exact (leafD_apply h.snd v).trans (DFunLike.congr_fun h.hasFDerivAt.snd.fderiv _)

namespace Canonical

variable (h : Canonical K U z)
include h

lemma eventually : ∀ᶠ a in 𝓝 z, Canonical K U a := by
  have hc := onCol.continuous.tendsto z
  filter_upwards [hc.eventually (h.smooth.eventually (by decide)),
      hc.eventually h.spin.eventually_nhds, hc.eventually h.symp.eventually_nhds,
      h.col.eventually_nhds] with a h₁ h₂ h₃ h₄
  exact ⟨h.ne, h₁, h₂, h₃, h₄⟩

lemma apply_col : U (onCol z) = onCol (footprint U z) :=
  Prod.ext (congrArg (Prod.fst (α := ℝ) (β := Plane)) h.col.self_of_nhds)
    (Prod.ext (congrArg Prod.snd h.col.self_of_nhds) rfl)

lemma smooth_footprint : ContDiffAt ℝ 6 (footprint U) z :=
  (h.smooth.comp _ onCol.contDiff.contDiffAt).snd.snd.of_le (by decide)

private lemma diff : DifferentiableAt ℝ U (onCol z) :=
  h.smooth.differentiableAt (by decide)

private lemma frames_eventually :
    ∀ᶠ x in 𝓝 (onCol z), DifferentiableAt ℝ U x ∧ FramesD K (fderiv ℝ U x) := by
  filter_upwards [h.smooth.eventually (by decide), h.spin.eventually_nhds,
      h.symp] with x hd hs hsymp
  have hd' := hd.differentiableAt (by decide)
  refine ⟨hd', ?_, leaf_eq hd' ▸ hsymp⟩
  exact DFunLike.congr_fun (hd'.hasFDerivAt.fst.unique
    ((K • fst ℝ ℝ Sect).hasFDerivAt.congr_of_eventuallyEq hs))

private lemma framed : FramesD K (fderiv ℝ U (onCol z)) :=
  h.frames_eventually.self_of_nhds.2

lemma footprint_open : 𝓝 (footprint U z) ≤ Filter.map (footprint U) (𝓝 z) := by
  have hd := h.smooth_footprint.hasStrictFDerivAt (by decide)
  have hi : (fderiv ℝ (footprint U) z).IsInvertible := by
    have he := (h.diff.hasFDerivAt.comp z onCol.hasFDerivAt).unique
      ((onCol.hasFDerivAt.comp z hd.hasFDerivAt).congr_of_eventuallyEq
        (h.eventually.mono fun _ h => h.apply_col))
    refine isInvertible_of_injective (fun v w hw => ?_) rfl
    have hv : onCol v = onCol w := by
      apply (h.framed.invertible h.ne).injective
      exact (DFunLike.congr_fun he v).trans
        ((congrArg onCol hw).trans (DFunLike.congr_fun he w).symm)
    exact congrArg (fun x : JSect => x.2.2) hv
  obtain ⟨_, e⟩ := hi
  rw [← e] at hd
  exact hd.map_nhds_eq_of_equiv.ge

private lemma triangular : Triangular (fderiv ℝ U (onCol z)) :=
  triangular_oddD h.diff h.col

private lemma surjective : Function.Surjective (act (oddD U z)) := by
  intro v
  obtain ⟨w, hw⟩ := (h.framed.invertible h.ne).surjective (inclOdd v)
  exact ⟨projOdd w, (h.triangular.proj w).symm.trans (congrArg projOdd hw)⟩

private lemma unit : UnitMat (oddD U z) := by
  refine ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_surjective_iff_isUnit.mp ?_)).ne_zero
  intro x
  obtain ⟨y, rfl⟩ := column.surjective x
  obtain ⟨w, rfl⟩ := h.surjective y
  exact ⟨column w, (column_act _ w).symm⟩

private lemma oddSpin : HasSpin (oddD U z) K := by
  intro v
  rw [act_oddD]
  exact h.framed.spin _

end Canonical

/-! ## Field of a Hamiltonian in loss coordinates -/

private def musical : (JSect →L[ℝ] ℝ) →L[ℝ] JSect :=
  inr .. ∘L Ω.inverse ∘L precomp ℝ (inr ℝ ℝ Sect)

private lemma musical_apply (a : JSect →L[ℝ] ℝ) :
    musical a = (0, (a el, -a eθ), -2 * a ef, 2 * a eτ) := by
  let b : Sect →L[ℝ] ℝ := a ∘L inr ..
  refine Prod.ext rfl ?_
  change Ω.inverse b = _
  rw [Ω, inverse_prodForm (isSymp_canon ℝ) ((isSymp_canon ℝ).smul half_ne),
    (isSymp_canon ℝ).inverse_smul half_ne, inv_neg, inv_inv, smul_apply,
    inverse_canon_real, inverse_canon_real]
  exact Prod.ext rfl (Prod.ext rfl (neg_mul_neg _ _))

private def field (F : JSect → ℝ) (x : JSect) : JSect :=
  musical (fderiv ℝ F x)

/-- Longitudinal part of the field on collinearity. -/
def drift (F : JSect → ℝ) (z : Plane) : Plane :=
  (-2 * fderiv ℝ F (onCol z) ef, 2 * readJet F (onCol z) .τ)

variable {F : JSect → ℝ}

private lemma derivative_field (h : ContDiffAt ℝ 2 F (onCol z)) :
    HasFDerivAt (field F) (musical ∘L fderiv ℝ (fderiv ℝ F) (onCol z)) (onCol z) :=
  musical.hasFDerivAt.comp _
    ((h.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt

private lemma bend_hessian (H : Bil JSect) (hs : H el eθ = H eθ el) :
    oddBlock (musical ∘L H) = LieCoords.shape (-H eθ eθ) (H eθ el)
      (H el el) (H ej el) (-H ej eθ) := by
  apply act_ext
  rintro ⟨j, x, y⟩
  rw [act_oddBlock, comp_apply, musical_apply, act_coords]
  change ((0 : ℝ), H (j, (x, y), 0) el, -H (j, (x, y), 0) eθ) =
    (0 * x + 0 * y + 0 * j,
     H eθ el * x + H el el * y + H ej el * j,
     -H eθ eθ * x + -H eθ el * y + -H ej eθ * j)
  unfold ej eθ el at *
  vector [hs]

private lemma bend_field (h : ContDiffAt ℝ 2 F (onCol z)) :
    oddD (field F) z = bend (readJet F (onCol z)) := by
  rw [oddD, (derivative_field h).fderiv]
  exact bend_hessian _ ((h.isSymmSndFDerivAt minSmoothness_of_isRCLikeNormedField.le).eq _ _)

/-- If V keeps the outgoing odd coordinates stationary, differentiation in
an odd direction gives the bending relation. -/
private lemma response {V : JSect → JSect} {v : Plane}
    (h : ContDiffAt ℝ 2 W (onCol z)) (hV : DifferentiableAt ℝ V (onCol z))
    (ht : Triangular (fderiv ℝ W (onCol z))) (he : V (onCol z) = onCol v)
    (hz : ∀ᶠ x in 𝓝 (onCol z), projOdd (fderiv ℝ W x (V x)) = 0) :
    fderiv ℝ (oddD W) z v = -(oddD W z * oddD V z) := by
  have hD := ((h.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  have heq : fderiv ℝ (oddD W) z v = oddBlock (fderiv ℝ (fderiv ℝ W) (onCol z) (onCol v)) :=
    (AutoDiff.FD.const_clm oddBlock (.compDiff hD (.const_clm onCol .id) rfl)).eqn
  refine heq.trans ?_
  apply eq_neg_of_add_eq_zero_left
  rw [oddD, oddD, ← oddBlock_comp ht, ← oddBlock.map_add]
  apply act_ext
  intro w
  rw [act_oddBlock, act.map_zero, zero_apply, add_apply]
  have hsym := (h.isSymmSndFDerivAt minSmoothness_of_isRCLikeNormedField.le).eq
  rw [← he, hsym]
  have hd := AutoDiff.diffEq ℝ hz (inclOdd w)
  fd [hD, hV] at hd
  exact hd

/-! ## Outgoing binding as Hamiltonian -/

private lemma phase (r : ℝ) (w : Sect) :
    portForm 2 (0, 0, -r) w = r * w.2.1 := by
  rw [portForm, prodForm_apply]
  change centerForm 2 0 w.1 + canon ℝ (0, -r) w.2 = _
  rw [map_zero, zero_apply, zero_add, canon_real_apply]
  change 0 * _ - w.2.1 * -r = _
  rw [zero_mul, mul_neg, zero_sub, neg_neg, mul_comm]

private lemma FramesD.phase (h : FramesD K L) (hK : K ≠ 0) (a : JSect →L[ℝ] ℝ)
    {c : ℝ} (ha : ∀ v, a v = c * (L v).2.2.1) :
    L (musical a) = (0, 0, 0, -(K * c)) := by
  let b := a ∘L inr ℝ ℝ Sect
  change L (0, Ω.inverse b) = _
  rw [h.apply_leaf]
  refine Prod.ext rfl ((isSymp_portForm 2).ext_right (fun w => ?_))
  obtain ⟨u, rfl⟩ := (h.symp.isInvertible (symp_Ω.smul hK)).surjective w
  change portForm 2 (leaf L (Ω.inverse b)) _ = portForm 2 (0, 0, -(K * c)) _
  rw [Pos.phase, h.symp, smul_apply, symp_Ω.apply_inverse, smul_apply, mul_assoc]
  change K * a (0, u) = _
  rw [ha, h.apply_leaf]

/-- Twice the outgoing binding as a function in loss coordinates. -/
def binding (K : ℝ) (W : JSect → JSect) (x : JSect) : ℝ :=
  (K / (W x).2.2.1) ^ 2

private lemma binding_derivative {x} (hd : DifferentiableAt ℝ W x)
    (hn : (W x).2.2.1 ≠ 0) (K : ℝ) :
    ∃ c, ∀ v, fderiv ℝ (binding K W) x v = c * (fderiv ℝ W x v).2.2.1 := by
  have hb : DifferentiableAt ℝ (fun y => (K / y) ^ 2) (W x).2.2.1 :=
    ((contDiffAt_const.div contDiffAt_id hn).pow _).differentiableAt one_ne_zero
  have h := hb.hasDerivAt.hasFDerivAt.comp (f := fun u => (W u).2.2.1) x
    hd.hasFDerivAt.snd.snd.fst
  exact ⟨_, fun v => (DFunLike.congr_fun h.fderiv v).trans (mul_comm _ _)⟩

private lemma Canonical.response {y : Plane → ℝ}
    (h : Canonical K W z) (hy : ∀ᶠ a in 𝓝 z, y a = (W (onCol a)).2.2.1)
    (hn : y z ≠ 0) (hf : fderiv ℝ (binding K W) (onCol z) ef ≠ 0) :
    let V := drift (binding K W) z
    let t := readJet (binding K W) (onCol z)
    dy y z ≠ 0 ∧ fderiv ℝ y z V = 0 ∧
      fderiv ℝ (oddD W) z V = -(oddD W z * bend t) := by
  let F := binding K W
  let X := field F
  intro V t
  rw [hy.self_of_nhds] at hn
  have hF : ContDiffAt ℝ 2 F (onCol z) :=
    (contDiffAt_const.div (h.smooth.of_le (by decide)).snd.snd.fst hn).pow _
  -- The field pushes forward to the phase direction.
  have push : ∀ᶠ x in 𝓝 (onCol z), projOdd (fderiv ℝ W x (X x)) = 0 ∧
      (fderiv ℝ W x (X x)).2.2.1 = 0 := by
    filter_upwards [h.frames_eventually, h.smooth.continuousAt.snd.snd.fst.eventually_ne hn]
      with x hx hne
    obtain ⟨_, hb⟩ := binding_derivative hx.1 hne K
    have hp : fderiv ℝ W x (X x) = _ := hx.2.phase h.ne _ hb
    rw [hp]
    exact ⟨rfl, rfl⟩
  have here := push.self_of_nhds
  -- At the collinear point the field itself is longitudinal.
  have hzero : projOdd (X (onCol z)) = 0 := by
    have hi : Function.Injective (act (oddD W z)) :=
      (LinearMap.injective_iff_surjective (f := (act (oddD W z)).toLinearMap)).mpr h.surjective
    exact hi ((h.triangular.proj _).symm.trans (here.1.trans (map_zero _).symm))
  have hv : X (onCol z) = onCol V := by
    calc
      _ = onCol (X (onCol z)).2.2 := by
        simpa only [hzero, map_zero, zero_add] using (odd_add_col (X (onCol z))).symm
      _ = _ := congrArg (fun x : JSect => onCol x.2.2) (musical_apply _)
  have hd := ((h.diff.hasFDerivAt.comp z onCol.hasFDerivAt).snd.snd.fst.congr_of_eventuallyEq hy)
  have he (v) : fderiv ℝ y z v = (fderiv ℝ W (onCol z) (onCol v)).2.2.1 :=
    DFunLike.congr_fun hd.fderiv v
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨_, hb⟩ := binding_derivative h.diff hn K
    rw [hb] at hf
    rw [dy, he]
    exact right_ne_zero_of_mul hf
  · rw [he, ← hv]
    exact here.2
  · show _ = -(_ * bend (readJet F _))
    rw [← bend_field hF]
    exact Pos.response (h.smooth.of_le (by decide))
      (derivative_field hF).differentiableAt h.triangular hv (push.mono fun _ h => h.1)

/-! ## Frame factors -/

/-- Frame from the incoming end to loss coordinates. -/
def pullFrame (U : JSect → JSect) (I : Plane → Mat) (z : Plane) : Mat :=
  (I (footprint U z) * oddD U z)⁻¹

lemma Canonical.incoming {I : Plane → Mat} (h : Canonical K U z)
    (hd : AnalyticAt ℝ I (footprint U z)) (hs : Special (I (footprint U z))) :
    ContDiffAt ℝ 6 (pullFrame U I) z ∧ UnitMat (pullFrame U I z) ∧
      HasSpin (pullFrame U I z) K⁻¹ := by
  have hu := hs.unit.mul h.unit
  have hp := hs.spin.mul h.oddSpin
  rw [one_mul] at hp
  refine ⟨hu.contDiff_inv (f := fun a => I (footprint U a) * oddD U a) ?_, hu.inv, hp.inv hu⟩
  exact (hd.contDiffAt.comp _ h.smooth_footprint).mul (contDiff_oddD h.smooth le_rfl)

variable {g : JSect → Sect}

private lemma compose_leaf {x} (hd : DifferentiableAt ℝ U x)
    (h : FramesD K (fderiv ℝ U x)) (hg : DifferentiableAt ℝ g (U x)) :
    leafD (Prod.snd ∘ keepSpin g ∘ U) x = leafD g (U x) ∘L leaf (fderiv ℝ U x) := by
  apply ContinuousLinearMap.ext
  intro v
  change leafD (g ∘ U) x v = _
  rw [leafD_apply (hg.comp x hd), fderiv_comp x hg hd, comp_apply,
    h.apply_leaf, comp_apply, leafD_apply hg]

open Gate Euler

variable {m : Wedge} {D M : Wall} {mid : JSect → Triple.RPt 2} {A : Atlas} {I O : Plane → Mat}

private lemma Canonical.terminal (h : Canonical K U z)
    (hg : Terminal m D M mid O (footprint U z) g) :
    Canonical K (keepSpin g ∘ U) z := by
  have ha : ContDiffAt ℝ 7 g (U (onCol z)) :=
    h.apply_col.symm ▸ hg.analytic.contDiffAt
  refine ⟨h.ne, (contDiff_keepSpin ha).comp _ h.smooth, h.spin, ?_, ?_⟩
  · have hc := h.smooth.continuousAt
    filter_upwards [h.frames_eventually, hc.eventually (ha.eventually (by decide)),
        hc.eventually (h.apply_col.symm ▸ hg.canonical)] with x hx hx' hs
    rw [compose_leaf hx.1 hx.2 (hx'.differentiableAt (by decide))]
    exact hs.comp hx.2.symp
  · filter_upwards [h.eventually, h.smooth_footprint.continuousAt.eventually hg.collinear]
      with a ha he
    rw [Function.comp_apply, ha.apply_col]
    exact Prod.ext rfl he

private lemma Canonical.factor (h : Canonical K U z)
    (hg : Terminal m D M mid O (footprint U z) g)
    (hA : IsAtlas A) (hf : Frames m D M mid A I O)
    (hz : (1 / 2, footprint U z) ∈ A.dom) :
    ∀ᶠ a in 𝓝 z, A.tran (1 / 2) (footprint U a) =
      oddD (keepSpin g ∘ U) a * pullFrame U I a := by
  have hp := h.smooth_footprint.continuousAt
  have hc := (onCol.continuous.tendsto _).comp hp
  filter_upwards [h.eventually, hp.eventually hg.collinear.eventually_nhds,
      hp.eventually hg.odd_eq, hc.eventually hg.analytic.eventually_analyticAt,
      (tendsto_const_nhds.prodMk_nhds hp).eventually (hA.isOpen.eventually_mem hz)]
    with a ha hcol he hd hdom
  have hq := oddD_comp ha.diff ha.apply_col (diff_keepSpin hd.differentiableAt)
    (hcol.mono fun _ he => Prod.ext rfl he)
  rw [odd] at he
  rw [hf.tran hdom, hq, he, pullFrame, Matrix.mul_inv_rev, mul_assoc, ha.unit.mul_inv_cancel]

lemma Canonical.outgoing {h₀ p₀} (h : Canonical K U z)
    (hg : Terminal m D M mid O (footprint U z) g)
    (hA : IsAtlas A) (hf : Frames m D M mid A I O)
    (hz : (1 / 2, footprint U z) ∈ connectedComponentIn A.dom (h₀, p₀))
    (hy : action m D M (1 / 2) (footprint U z) ≠ 0) :
    let F := binding K (keepSpin g ∘ U)
    fderiv ℝ F (onCol z) ef ≠ 0 →
      AtEdge A (1 / 2) h₀ p₀ (footprint U) (action m D M (1 / 2) ∘ footprint U)
        (pullFrame U I) z (drift F z) (readJet F (onCol z)) := by
  intro F hn
  let W := keepSpin g ∘ U
  have hw : Canonical K W z := h.terminal hg
  have he : ∀ᶠ a in 𝓝 z, (action m D M (1 / 2) ∘ footprint U) a = (W (onCol a)).2.2.1 := by
    filter_upwards [h.eventually, h.smooth_footprint.continuousAt.eventually hg.action_eq]
      with a ha he
    change action _ _ _ _ _ = (g (U (onCol a))).2.1
    rw [ha.apply_col, he]
  obtain ⟨h₁, h₂, h₃⟩ := hw.response he hy hn
  exact ⟨hz, h₁, h₂, rfl, _, (contDiff_oddD hw.smooth (m := 6) le_rfl).differentiableAt (by decide),
    h.factor hg hA hf (connectedComponentIn_subset _ _ hz), h₃⟩

end

/-! ## Reading off leading terms from Mel -/

open Triple Real

local notation "𝓝+" => 𝓝[>] (0 : ℝ)

variable {s : Split} {m : M} {r : ℝ} {P : ℝ → Coords → Pt 2}

/-- In loss coordinates:

* at collinear states the sign of f gives a speed test;
* if F gives the correct binding readings (via the speed diagnostic) near
  each point of an arc, its jets give the critical terms.
-/
public structure Chart (s : Split) (m : M) (r : ℝ) (P : ℝ → Coords → Pt 2) : Prop where
  pos : 0 < r
  sectionAt {c x} : Good r c x → IsSectionAt s m (P c) x
  covers : Covers s m P
  detect {c z} : Good r c (onCol z) → 0 < z.2 →
    ∃ v, 0 < v ∧ Detect s m (P c (onCol z)) v
  slow {c z} : Good r c (onCol z) → z.2 < 0 →
    Slow s m (P c (onCol z))
  lead {c} {z : ℝ → Plane} {F : ℝ → Coords → ℝ} :
    ContinuousAt z 0 → (∀ f, (z f).2 = f) → Good r c (onCol (z 0)) →
    (∀ᶠ f in 𝓝+, ∀ᶠ x in 𝓝 (onCol (z f)), ∀ v, Detect s m (P c x) v → F f x = v) →
      HasLead (fun f => readJet (F f) (onCol (z f))) ∧
      Tendsto (fun f => fderiv ℝ (F f) (onCol (z f)) ef) 𝓝+ (𝓝 1)

public lemma good_eventually {c x} (h : Good r c x) : ∀ᶠ y in 𝓝 x, Good r c y :=
  (((δ c).continuous.norm.tendsto x).eventually (gt_mem_nhds h.2.2)).mono
    fun _ hy => ⟨h.1, h.2.1, hy⟩

open FP (near_pos near_zero)

/-! ## Jet arithmetic and weights -/

inductive Obs
| jet (t : FP.Test)
| slope

namespace Obs

def degree : Obs → ℕ
  | .jet t => t.deg
  | .slope => 3

def bias : Obs → ℝ
  | .jet _ => 0
  | .slope => 1

def eval : Obs → (Coords → ℝ) → Coords → ℝ
  | .jet t => fun f x => readJet f x t
  | .slope => fun f x => fderiv ℝ f x ef

variable (o : Obs) {f g : Coords → ℝ} {x : Coords}

lemma congr (h : f =ᶠ[𝓝 x] g) : o.eval f x = o.eval g x := by
  cases o
  · exact readJet_congr h _
  · exact DFunLike.congr_fun h.fderiv_eq ef

lemma add (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    o.eval (fun y => f y + g y) x = o.eval f x + o.eval g x := by
  cases o
  · exact readJet_add hf hg _
  · exact DFunLike.congr_fun (fderiv_fun_add (hf.differentiableAt (by decide))
      (hg.differentiableAt (by decide))) ef

lemma mul (k : ℝ) (hf : ContDiffAt ℝ 2 f x) :
    o.eval (fun y => k * f y) x = k * o.eval f x := by
  cases o
  · exact readJet_const_mul k hf _
  · exact DFunLike.congr_fun (fderiv_fun_const_smul (hf.differentiableAt (by decide)) k) ef

open ContinuousLinearMap

lemma linear (x) : o.eval (fun y => y.2.2.2) x = o.bias := by
  cases o
  · exact readJet_binding ..
  · let L : Coords →L[ℝ] ℝ := snd .. ∘L snd .. ∘L snd ..
    exact DFunLike.congr_fun (L.fderiv (x := x)) ef

lemma scale {e : ℝ} (he : e ≠ 0) (hf : ContDiffAt ℝ 2 f (δ e x)) :
    e ^ 5 * o.eval (fun y => f (δ e y)) x = e ^ o.degree * o.eval f (δ e x) := by
  cases o with
  | jet t =>
    have hd : 5 + (t.deg - 5) = (jet t).degree := by cases t <;> rfl
    simp only [eval]
    rw [readJet_scale hf, ← mul_assoc, ← pow_add, hd]
  | slope =>
    change _ * fderiv ℝ (f ∘ δ e) x ef = _
    rw [((hf.differentiableAt (by decide)).hasFDerivAt.comp x (δ e).hasFDerivAt).fderiv,
      comp_apply, δ_ef, map_smul, smul_eq_mul, show 5 = 3 + 2 from rfl, pow_add,
      mul_assoc, mul_inv_cancel_left₀ (pow_ne_zero _ he)]
    rfl

def profile (G : Res → ℝ) (a : Res) : ℝ :=
  o.eval (fun y => G (a.1, a.2.1, y)) a.2.2

lemma smooth_profile {G} {a : Res} (h : ContDiffAt ℝ 15 G a) :
    ContDiffAt ℝ 5 (o.profile G) a := by
  let j := fun x : Res => x.2.2
  let g := fun (x : Res) (y : Coords) => G (x.1, x.2.1, y)
  have hg : ContDiffAt ℝ 15 (Function.uncurry g) (a, j a) :=
    h.comp (f := fun x => (x.1.1, x.1.2.1, x.2)) (a, j a)
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.fst.prodMk contDiffAt_snd))
  have hj : ContDiffAt ℝ 5 j a := contDiffAt_snd.snd
  cases o
  · exact contDiffAt_readJet hg hj (by decide) _
  · exact (hg.fderiv hj (by decide)).clm_apply contDiffAt_const

/-- Evaluate a measured jet using the expansion at a single scale. -/
lemma measure {A C H : Res → ℝ} {e} (he : e ≠ 0) :
    let z := δ e x
    let a : Res := (e, e * log e, z)
    ContDiffAt ℝ 15 A a → ContDiffAt ℝ 15 C a → ContDiffAt ℝ 15 H a →
    (∀ᶠ y in 𝓝 x, f y = expansion A C H e (δ e y)) →
    (o.eval f x - o.bias) / e ^ o.degree =
      log e * o.profile A a + o.profile C a + o.profile H a := by
  intro z a hA hC hH heq
  let i := fun y : Coords => (e, e * log e, y)
  have smooth {G : Res → ℝ} (h : ContDiffAt ℝ 15 G a) : ContDiffAt ℝ 2 (fun y => G (i y)) z :=
    (h.of_le (by decide)).comp (f := i) z
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  let g y := log e * A (i y) + C (i y) + H (i y)
  have h₁ := (contDiffAt_const (c := log e)).mul (smooth hA)
  have h₂ := h₁.add (smooth hC)
  have hg : ContDiffAt ℝ 2 g z := h₂.add (smooth hH)
  have h₃ : ContDiffAt ℝ 2 (fun y => g (δ e y)) x := hg.comp x (δ e).contDiff.contDiffAt
  have hf : f =ᶠ[𝓝 x] fun y => y.2.2.2 + e ^ 5 * g (δ e y) := by
    filter_upwards [heq] with y hy
    rw [hy]
    exact congrArg₂ (· + ·) (mul_inv_cancel_left₀ (pow_ne_zero 2 he) y.2.2.2) rfl
  rw [o.congr hf, o.add contDiffAt_snd.snd.snd (contDiffAt_const.mul h₃),
    o.linear, add_sub_cancel_left, o.mul _ h₃, o.scale he hg,
    mul_div_cancel_left₀ _ (pow_ne_zero _ he)]
  change o.eval g z = _
  unfold g
  rw [o.add h₂ (smooth hH), o.add h₁ (smooth hC), o.mul _ (smooth hA)]
  rfl

end Obs

/-! ## Approach to a point on the resolved face -/

lemma log_linear : Tendsto (fun e => log e * e) 𝓝+ (𝓝 0) := by
  simpa only [rpow_one] using tendsto_log_mul_rpow_nhdsGT_zero zero_lt_one

lemma cube_zero : Tendsto (fun e => e ^ 3) 𝓝+ (𝓝 0) :=
  FP.tendstoEnd (near_zero.pow 3) (zero_pow (by decide))

lemma log_cube : Tendsto (fun e => log e * e ^ 3) 𝓝+ (𝓝 0) := by
  simpa only [rpow_natCast] using tendsto_log_mul_rpow_nhdsGT_zero
    (Nat.cast_pos.mpr (by decide : 0 < (3 : ℕ)))

lemma log_square : Tendsto (fun e => log e * (e * log e)) 𝓝+ (𝓝 0) := by
  have h := tendsto_log_mul_rpow_nhdsGT_zero (half_pos zero_lt_one)
  refine (FP.tendstoEnd (h.mul h) (mul_zero _)).congr' ?_
  filter_upwards [near_pos] with e he
  rw [← sqrt_eq_rpow, mul_mul_mul_comm, mul_self_sqrt he.le, mul_assoc, mul_comm _ e]

def face (b : ℝ) : Res := (0, 0, col 0 b)

/-- Resolved coordinates along an arc at f = e²b. -/
def track (z : ℝ → Plane) (b e : ℝ) : Res :=
  (e, e * log e, δ e (onCol (z (e ^ 2 * b))))

lemma face_smooth : ContDiffAt ℝ 5 face 0 :=
  contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_const.prodMk
    (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))))

variable {b : ℝ} {z : ℝ → Plane}

lemma zoom (hb : 0 < b) : Tendsto (fun e => e ^ 2 * b) 𝓝+ 𝓝+ :=
  tendsto_nhdsWithin_iff.mpr
    ⟨FP.tendstoEnd ((near_zero.pow 2).mul_const b) (by rw [pow_two, zero_mul, zero_mul]),
      near_pos.mono fun _ h => mul_pos (pow_pos h _) hb⟩

lemma follows (hb : 0 < b) (hz : ContinuousAt z 0) (hi : ∀ f, (z f).2 = f) :
    Tendsto (track z b) 𝓝+ (𝓝 (face b)) ∧
      Tendsto (fun e => log e • (track z b e - face b)) 𝓝+ (𝓝 0) := by
  have hz' := hz.fst.tendsto.comp ((zoom hb).mono_right nhdsWithin_le_nhds)
  let d (e : ℝ) := col (z (e ^ 2 * b)).1 0
  have hd : Tendsto d 𝓝+ (𝓝 (col (z 0).1 0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (hz'.prodMk_nhds tendsto_const_nhds))
  have he : ∀ᶠ e in 𝓝+, track z b e - face b = (e, e * log e, e ^ 3 • d e) := by
    filter_upwards [near_pos] with e hp
    change (e, e * log e, δ e (col _ _)) - (0, 0, col 0 b) = _
    rw [δ_col, hi, inv_mul_cancel_left₀ (pow_ne_zero _ hp.ne')]
    simp only [col, Prod.mk_sub_mk, sub_self, sub_zero, d, Prod.smul_mk, smul_zero]
    rfl
  constructor
  · rw [← tendsto_sub_nhds_zero_iff]
    exact (near_zero.prodMk_nhds ((log_linear.congr fun _ => mul_comm ..).prodMk_nhds
      (FP.tendstoEnd (cube_zero.smul hd) (zero_smul ..)))).congr'
        (he.mono fun _ h => h.symm)
  · refine (log_linear.prodMk_nhds (log_square.prodMk_nhds
      (FP.tendstoEnd (log_cube.smul hd) (zero_smul ..)))).congr' ?_
    filter_upwards [he] with e h
    rw [h, ← smul_smul]
    rfl

lemma follows_log {g : Res → ℝ}
    (hb : 0 < b) (hz : ContinuousAt z 0) (hi : ∀ f, (z f).2 = f)
    (hg : ContDiffAt ℝ 5 g (face b)) :
    Tendsto (fun e => log e * (g (track z b e) - g (face b))) 𝓝+ (𝓝 0) := by
  obtain ⟨ht, ht'⟩ := follows hb hz hi
  have hd := (hg.differentiableAt (by decide)).hasFDerivAt
  simpa only [map_zero, add_sub_cancel, smul_eq_mul] using hd.hasFDerivWithinAt.lim
    (tendsto_sub_nhds_zero_iff.mpr ht) (.of_forall fun _ => Set.mem_univ _) ht'

/-! ## The arc consequence -/

variable {A C : Res → ℝ} {B c : ℝ} {F : ℝ → Coords → ℝ}

section
variable (hb : 0 < b) (hz : ContinuousAt z 0) (hi : ∀ f, (z f).2 = f)
include hb hz hi

lemma fit {H} (hA : ContDiffAt ℝ 15 A (face b)) (hC : ContDiffAt ℝ 15 C (face b))
    (hH : ContDiffAt ℝ 15 H (face b))
    (he : ∀ᶠ e in 𝓝+, ∀ᶠ x in 𝓝 (onCol (z (e ^ 2 * b))),
      F (e ^ 2 * b) x = expansion A C H e (δ e x))
    (o : Obs) :
    Tendsto (fun e =>
      (o.eval (F (e ^ 2 * b)) (onCol (z (e ^ 2 * b))) - o.bias) / e ^ o.degree
        - o.profile A (face b) * log e)
      𝓝+ (𝓝 (o.profile C (face b) + o.profile H (face b))) := by
  have ht := (follows hb hz hi).1
  have htA := follows_log hb hz hi (o.smooth_profile hA)
  have htC := (o.smooth_profile hC).continuousAt.tendsto.comp ht
  have htH := (o.smooth_profile hH).continuousAt.tendsto.comp ht
  refine (FP.tendstoEnd (htA.add (htC.add htH)) (zero_add _)).congr' ?_
  filter_upwards [he, near_pos, ht.eventually (hA.eventually (by decide)),
      ht.eventually (hC.eventually (by decide)), ht.eventually (hH.eventually (by decide))]
    with e hf hp ha hc hh
  rw [o.measure hp.ne' ha hc hh hf, mul_sub, sub_add_eq_add_sub,
    mul_comm (o.profile _ _) (log e), ← add_assoc]
  rfl

lemma arc_eq (hg : Good r c (onCol (z 0)))
    (hr : ∀ᶠ f in 𝓝+, ∀ᶠ x in 𝓝 (onCol (z f)),
      ∀ v, Detect s m (P c x) v → F f x = v)
    {G : ℝ → Coords → ℝ}
    (hG : ∀ᶠ ey in 𝓝 ((0 : ℝ), col 0 b), 0 < ey.1 →
      Earlier r ey.1 ey.2 (fun d x => Detect s m (P d x) (G ey.1 ey.2))) :
    ∀ᶠ e in 𝓝+, ∀ᶠ x in 𝓝 (onCol (z (e ^ 2 * b))), F (e ^ 2 * b) x = G e (δ e x) := by
  have ht := (follows hb hz hi).1
  have ht' := near_zero.prodMk_nhds ((continuous_snd.snd.tendsto _).comp ht)
  have hz' := (onCol.continuous.tendsto _).comp (hz.tendsto.comp
    ((zoom hb).mono_right nhdsWithin_le_nhds))
  have he : Tendsto (fun e => 2 * e) 𝓝+ (𝓝 0) :=
    FP.tendstoEnd (near_zero.const_mul _) (mul_zero _)
  filter_upwards [near_pos, he.eventually (gt_mem_nhds hg.1),
      hz'.eventually (good_eventually hg), (zoom hb).eventually hr,
      ht'.eventually hG.eventually_nhds]
    with e hp hlt hgood hr' hdet
  have hd := (tendsto_const_nhds (x := e)).prodMk_nhds
    ((δ e).continuous.tendsto (onCol (z (e ^ 2 * b))))
  filter_upwards [good_eventually hgood, hr', hd.eventually hdet] with x hx hx' hx''
  exact hx' _ (hx'' hp _ _ hlt hx rfl)
end

lemma slope_limit {g : ℝ → ℝ} (hb : 0 < b) {a d}
    (h : Tendsto (fun e => (g (e ^ 2 * b) - 1) / e ^ 3 - a * log e) 𝓝+ (𝓝 d)) :
    Tendsto g 𝓝+ (𝓝 1) := by
  have ht : Tendsto (fun e => g (e ^ 2 * b)) 𝓝+ (𝓝 1) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine (FP.tendstoEnd ((h.mul cube_zero).add (log_cube.const_mul a))
      (by rw [mul_zero, mul_zero, add_zero])).congr' ?_
    filter_upwards [near_pos] with e hp
    rw [sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ hp.ne'), ← mul_assoc, sub_add_cancel]
  have hs : Tendsto (fun f => √(f / b)) 𝓝+ 𝓝+ :=
    tendsto_nhdsWithin_iff.mpr ⟨FP.tendstoEnd ((near_zero.div_const b).sqrt)
      (by rw [zero_div, sqrt_zero]),
      near_pos.mono fun _ h => sqrt_pos_of_pos (div_pos h hb)⟩
  refine (ht.comp hs).congr' ?_
  filter_upwards [near_pos] with f hf
  rw [Function.comp_apply, sq_sqrt (div_pos hf hb).le, div_mul_cancel₀ _ hb.ne']

lemma expansion_lead (fp : FP.Spec)
    (he : Expands s m r P B A C)
    (hz : ContinuousAt z 0) (hi : ∀ f, (z f).2 = f) (hg : Good r c (onCol (z 0)))
    (hr : ∀ᶠ f in 𝓝+, ∀ᶠ x in 𝓝 (onCol (z f)),
      ∀ v, Detect s m (P c x) v → F f x = v) :
    HasLead (fun f => readJet (F f) (onCol (z f))) ∧
    Tendsto (fun f => fderiv ℝ (F f) (onCol (z f)) ef) 𝓝+ (𝓝 1) := by
  let T f := readJet (F f) (onCol (z f))
  let J t G b := (Obs.jet t).profile G (face b)
  have ht : ∀ᶠ b in 𝓝+,
      (∀ t : FP.Test, Tendsto (fun e => T (e ^ 2 * b) t / e ^ t.deg - J t A b * log e) 𝓝+
        (𝓝 (J t C b + B * leading t b))) ∧
      Tendsto (fun f => fderiv ℝ (F f) (onCol (z f)) ef) 𝓝+ (𝓝 1) := by
    have hb := face_smooth.continuousAt.tendsto.comp near_zero
    filter_upwards [near_pos, he.pos, hb.eventually (he.smoothA.eventually (by decide)),
        hb.eventually (he.smoothC.eventually (by decide))]
      with b hp h ha hc
    obtain ⟨H, hh, hj, hdet⟩ := h
    have hd := fit hp hz hi ha hc hh (arc_eq hp hz hi hg hr
      (hdet.mono fun _ h hp => (h hp).2))
    refine ⟨fun t => ?_, slope_limit hp (hd .slope)⟩
    rw [← hj]
    refine (hd (.jet t)).congr fun e => ?_
    rw [Obs.bias, sub_zero]; rfl
  obtain ⟨k, hk, hs⟩ := fp
  refine ⟨⟨_, scale_critical hk he.multiplier, fun t => ?_⟩, ht.exists.choose_spec.2⟩
  have hA : ContDiffAt ℝ 5 (J t A) 0 :=
    ((Obs.jet t).smooth_profile he.smoothA).comp (f := face) 0 face_smooth
  have hC : ContDiffAt ℝ 5 (J t C) 0 :=
    ((Obs.jet t).smooth_profile he.smoothC).comp (f := face) 0 face_smooth
  exact FP.matching (by cases t <;> decide) hA ((hs t).affine hC B)
    (ht.mono fun _ h => h.1 t)

/-! ## Collinear side tests -/

lemma good_mono {ρ x} (h : Good ρ c x) (hr : ρ < r) : Good r c x :=
  ⟨h.1, h.2.1.trans hr, h.2.2.trans hr⟩

lemma side_test (hr : 0 < r) {R : ℝ → Coords → Prop} (hb : b ≠ 0)
    (h : ∀ᶠ p in 𝓝 ((0 : ℝ), col 0 b), 0 < p.1 → Earlier r p.1 p.2 R) :
    ∀ᶠ ρ in 𝓝+, ∀ c z, Good ρ c (onCol z) → 0 < z.2 / b → R c (onCol z) := by
  -- Start with small c and small c-scaled coordinates w. For matching
  -- sign, take ratio d so that δ d normalizes w's binding coordinate to b.
  let d (p : ℝ × Coords) := √(p.2.2.2.2 / b)
  let probe (p : ℝ × Coords) := (d p * p.1, col (d p ^ 3 * p.2.2.2.1) b)
  have hd : Tendsto d (𝓝 0) (𝓝 0) :=
    FP.tendstoEnd (((continuous_snd.snd.snd.snd.tendsto _).div_const _).sqrt)
      (by change √(0 / b) = _; rw [zero_div, sqrt_zero])
  have hd' : Tendsto (fun p => 2 * d p) (𝓝 0) (𝓝 0) :=
    FP.tendstoEnd (hd.const_mul 2) (mul_zero _)
  have hp : Tendsto probe (𝓝 0) (𝓝 (0, col 0 b)) :=
    (FP.tendstoEnd (hd.mul (continuous_fst.tendsto _)) (zero_mul _)).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
        ((FP.tendstoEnd ((hd.pow 3).mul (continuous_snd.snd.snd.fst.tendsto _))
          (mul_zero _)).prodMk_nhds tendsto_const_nhds)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp
    ((hp.eventually h).and (hd'.eventually (gt_mem_nhds zero_lt_one)))
  filter_upwards [near_zero.eventually (gt_mem_nhds hr),
      near_zero.eventually (gt_mem_nhds hε)]
    with ρ hρ hρε c z hg hz
  let τ := c ^ 3 * z.1
  let f := (c ^ 2)⁻¹ * z.2
  let p := (c, col τ f)
  have he : δ c (onCol z) = col τ f := δ_col ..
  have hpε : p ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
    change max ‖c‖ ‖col τ f‖ < ε
    rw [Real.norm_of_nonneg hg.1.le, ← he]
    exact (max_lt hg.2.1 hg.2.2).trans hρε
  have hpos : 0 < f / b := by
    unfold f; rw [mul_div_assoc]
    exact mul_pos (inv_pos.mpr (pow_pos hg.1 _)) hz
  have hdp : 0 < d p := sqrt_pos_of_pos hpos
  obtain ⟨ha, hsmall⟩ := hball hpε
  have hlt : 2 * (d p * c) < c := by
    rw [← mul_assoc]
    exact (mul_lt_mul_of_pos_right hsmall hg.1).trans_eq (one_mul _)
  refine ha (mul_pos hdp hg.1) c (onCol z) hlt (good_mono hg hρ) ?_
  change δ (d p * c) _ = col (d p ^ 3 * τ) b
  have hn : (d p ^ 2)⁻¹ * f = b := by
    have e : d p ^ 2 * b = f := by
      rw [show d p ^ 2 = f / b from sq_sqrt hpos.le, div_mul_cancel₀ _ hb]
    exact (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hdp.ne')).mpr e.symm
  rw [δ_mul, he, δ_col, hn]

public lemma chart (fp : FP.Spec) (mel : Mel.Spec) (s : Split) (m : M) (hm : Mass.Pos m) :
    ∃ r P, Chart s m r P := by
  obtain ⟨r, P, hr, hs, hc, B, A, C, he⟩ := mel s m hm
  obtain ⟨b, hb, ⟨_, -, -, hp⟩, hn⟩ := (near_pos.and (he.pos.and he.neg)).exists
  have hpos := side_test (R := fun c x => ∃ v, 0 < v ∧ Detect s m (P c x) v) hr hb.ne'
    (hp.mono fun _ h hu c x hlt hg hscale =>
      ⟨_, (h hu).1, (h hu).2 c x hlt hg hscale⟩)
  have hneg := side_test hr (neg_ne_zero.mpr hb.ne') hn
  obtain ⟨ρ, hρ, hρr, h₁, h₂⟩ := (near_pos.and
    ((near_zero.eventually (gt_mem_nhds hr)).and (hpos.and hneg))).exists
  exact ⟨ρ, P, hρ, fun hg => hs _ _ (good_mono hg hρr), hc,
    fun hg hf => h₁ _ _ hg (div_pos hf hb),
    fun hg hf => h₂ _ _ hg (div_pos_of_neg_of_neg hf (neg_neg_of_pos hb)),
    fun hz hi hg => expansion_lead fp he hz hi (good_mono hg hρr)⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Loss.Pos
