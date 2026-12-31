module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp.FourthEngineJetDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinCoeff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Auer
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinInputCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinPolyRaw
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.PolyRel.WaveEinsteinPolyTools -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Regular expressions for local equations

On good input jets, all the local expressions for F, C, Einstein residuals
and wave coefficients used in Part IV can be computed by ring operations
and reciprocals on two metric expressions. This is closed under derivatives
of arbitrary order on the jet space; uniform bounds on spacetime derivatives
will follow by simple algebra.

Cf. ETests, EHits, EIClose, EEngine. Also for analytic dependence.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section
open ER.Extensions
open scoped PolyRel.Tactic

open Filter Topology

public section
open scoped Est

variable {ι F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Regular vector-valued expression (for use in finite dimensions). -/
@[expose] def VReg (f : Inp ℝ → F) : Prop :=
  ∀ L : F →L[ℝ] ℝ, Regular (fun j => L (f j))

namespace VReg

variable {f g : Inp ℝ → F}

theorem congr (hf : VReg f) (he : ∀ j, Good j → f j = g j) : VReg g :=
  fun L => (hf L).congr fun j hj => congrArg L (he j hj)

theorem clm (hf : VReg f) (L : F →L[ℝ] G) : VReg (fun j => L (f j)) :=
  fun M => hf (M.comp L)

theorem add (hf : VReg f) (hg : VReg g) : VReg (fun j => f j + g j) :=
  fun L => ((hf L).add (hg L)).congr fun _ _ => (map_add L _ _).symm

theorem const (c : F) : VReg (fun _ => c) :=
  fun _ => .const _

theorem sum (s : Finset ι) {v : ι → Inp ℝ → F}
    (hv : ∀ i, VReg (v i)) : VReg (fun j => ∑ i ∈ s, v i j) := by
  simpa only [Finset.sum_fn] using
    Finset.sum_induction v (s := s) VReg (fun _ _ => add) (const 0) (fun i _ => hv i)

theorem prodMk (hf : VReg f) {g : Inp ℝ → G} (hg : VReg g) :
    VReg (fun j => (f j, g j)) :=
  ((hf.clm (.inl ℝ F G)).add (hg.clm (.inr ℝ F G))).congr fun _ _ =>
    Prod.ext (add_zero _) (zero_add _)

theorem pi [Fintype ι] {f : Inp ℝ → ι → F}
    (hf : ∀ i, VReg (fun j => f j i)) : VReg f := by
  classical
  exact (sum .univ (fun i => (hf i).clm (.single ℝ (fun _ => F) i))).congr fun j _ =>
    Finset.univ_sum_single (f j)

theorem eval {f : Inp ℝ → F →L[ℝ] G} (hf : VReg f) (x : F) :
    VReg (fun j => f j x) :=
  hf.clm (ContinuousLinearMap.apply ℝ G x)

theorem of_eval [FiniteDimensional ℝ F] {f : Inp ℝ → F →L[ℝ] G}
    (hf : ∀ x, VReg (fun j => f j x)) : VReg f := by
  let L := ContinuousLinearMap.smulRightL ℝ F G
  refine (sum .univ (fun i => (hf (Auer.basis F i)).clm (L (Auer.proj F i)))).congr fun j _ => ?_
  ext x
  rw [sum_apply]
  change ∑ i, Auer.proj F i x • f j (Auer.basis F i) = f j x
  simp_rw [← map_smul (f j), ← map_sum]
  simp only [← Auer.incl_apply, Auer.sum]

theorem regular {f : Inp ℝ → ℝ} (hf : VReg f) : Regular f :=
  hf (.id ℝ ℝ)

end VReg

theorem Regular.vReg {f : Inp ℝ → ℝ} (hf : Regular f) : VReg f := by
  intro L
  exact (hf.mul (.const (L 1))).congr fun j _ => by
    simpa only [smul_eq_mul, mul_one] using (map_smul L (f j) 1).symm

theorem vreg_id : VReg (fun j => j) :=
  VReg.pi (fun i => (Regular.slot i).vReg)

private theorem fixed_den {v : Inp ℝ → Inp ℝ} (he : ∀ j, (v j).g = j.g)
    {f} (hf : f = detG ∨ f = uTime) (j) : f (v j) = f j := by
  rcases hf with rfl | rfl
  · rw [detG, detG, he]
  · unfold uTime u
    rw [he]

theorem Regular.comp {v : Inp ℝ → Inp ℝ} {f} (hf : Regular f)
    (hv : VReg v) (he : ∀ j, (v j).g = j.g) :
    Regular (fun j => f (v j)) := by
  induction hf with
  | const => exact .const _
  | slot i => exact hv (ContinuousLinearMap.proj i)
  | add _ _ h k => exact h.add k
  | mul _ _ h k => exact h.mul k
  | inv r e =>
    exact (r.inv e).congr fun j _ => congrArg Inv.inv (fixed_den he e j).symm
  | congr _ eq h =>
    exact h.congr fun j hj => eq (v j) (by
      rw [Good, fixed_den he (.inl rfl), fixed_den he (.inr rfl)]
      exact hj)

theorem VReg.comp
    {v : Inp ℝ → Inp ℝ} {f : Inp ℝ → F} (hf : VReg f)
    (hv : VReg v) (he : ∀ j, (v j).g = j.g) :
    VReg (fun j => f (v j)) :=
  fun L => (hf L).comp hv he

/-! ## Smoothness and jet-space derivatives -/

namespace Regular

variable {f : Inp ℝ → ℝ} {j : Inp ℝ}

theorem ne_of_inv (he : f = detG ∨ f = uTime) (hj : j.Good) :
    f j ≠ 0 :=
  he.elim (fun e => e.symm ▸ hj.1) (fun e => e.symm ▸ hj.2)

private theorem good_nhds (hj : j.Good) : ∀ᶠ z in 𝓝 j, Good z := /-impl-/
  good_eventually hj

theorem cAt (hf : Regular f) (hj : j.Good) : CAt ⊤ f j := by
  induction hf with
  | const => est
  | slot => est
  | add _ _ h g => exact h.add g
  | mul _ _ h g => exact h.mul g
  | inv _ he h => exact h.inv (ne_of_inv he hj)
  | congr _ he h =>
    exact h.congr_of_eventuallyEq ((good_nhds hj).mono fun z hz => (he z hz).symm)

theorem diff (hf : Regular f) (hj : j.Good) : DifferentiableAt ℝ f j :=
  (hf.cAt hj).diff le_top

theorem dir (hf : Regular f) (v : Inp ℝ) : Regular (fun j => fderiv ℝ f j v) := by
  induction hf with
  | const c =>
    simp only [fderiv_fun_const]
    exact const _
  | slot i =>
    let L : Inp ℝ →L[ℝ] ℝ := ContinuousLinearMap.proj i
    exact (const (v i)).congr fun j _ => by
      change L v = fderiv ℝ L j v
      rw [L.fderiv]
  | add f g h k =>
    exact (h.add k).congr fun j hj => by
      rw [fderiv_fun_add (f.diff hj) (g.diff hj)]
      rfl
  | mul f g h k =>
    exact ((f.mul k).add (g.mul h)).congr fun j hj => by
      rw [fderiv_fun_mul (f.diff hj) (g.diff hj)]
      rfl
  | @inv f hf he h =>
    have i := hf.inv he
    exact (((const (-1)).mul (i.mul i)).mul h).congr fun j hj => by
      change _ = fderiv ℝ ((fun y => y⁻¹) ∘ f) j v
      rw [((hasDerivAt_inv (ne_of_inv he hj)).comp_hasFDerivAt j
        (hf.diff hj).hasFDerivAt).fderiv]
      simp [pow_two, mul_comm]
  | @congr f g _ he h =>
    exact h.congr fun j hj => by
      have e : f =ᶠ[𝓝 j] g := (good_nhds hj).mono fun z hz => he z hz
      rw [e.fderiv_eq]

end Regular

namespace VReg

variable [FiniteDimensional ℝ F] {f : Inp ℝ → F}

theorem cAt (hf : VReg f) {j : Inp ℝ} (hj : j.Good) : CAt ⊤ f j := by
  have a (i) : CAt ⊤ (fun j => Auer.proj F i (f j)) j :=
    (hf _).cAt hj
  have b : CAt ⊤ (fun j => ∑ i, Auer.incl F i (Auer.proj F i (f j))) j := by est
  simpa only [Auer.sum] using b

theorem fderiv (hf : VReg f) : VReg (fderiv ℝ f) := by
  refine of_eval fun v L => ((hf L).dir v).congr fun j hj => ?_
  exact DFunLike.congr_fun (L.hasFDerivAt.comp j
    ((hf.cAt hj).diff le_top).hasFDerivAt).fderiv v

end VReg

end -- public section

/-! ## Regularity proofs

Use `*.polyrel` lemmas explicitly with `P`, which only cares about the left family.
In these applications:

* binder(s) for degrees, set to zero;
* then for each polynomial input, a triple: family, dummy zero, regularity proof;
* finally component indices.
-/

private def P : PolyRel (Inp ℝ) ℝ ℝ where
  rel _ f _ := Regular f
  zero _ := .const _
  rat _ := .const _
  add := Regular.add
  mul := Regular.mul

public theorem Regular.neg {f} (hf : Regular f) : Regular (fun j => -f j) :=
  ((Regular.const (-1)).mul hf).congr fun _ _ => neg_one_mul _

public theorem regular_detG : Regular detG :=
  Raw.det.polyrel P g 0 (fun i => Regular.slot (.g i))

public theorem regular_invMat (i k : Fin 4) :
    Regular (fun j => Mat.inv (unpack j.g) i k) := by
  let m : Inp ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
    fun j => Mat.toMatrix (unpack j.g)
  have h : Regular (fun j => (m j).adjugate i k) :=
    Matrix.adjugate.polyrel P m 0 (fun i k => Regular.slot (.g s(i, k))) i k
  refine ((regular_detG.inv (.inl rfl)).mul h).congr fun j _ => ?_
  change _ = (m j)⁻¹ i k
  rw [Matrix.inv_def, Ring.inverse_eq_inv]
  rfl

public theorem regular_u (i : IdS) : Regular (fun j => j.u i) :=
  pack.polyrel P 0 (fun j => Mat.inv (unpack j.g)) 0 regular_invMat i

public theorem vreg_u : VReg u :=
  VReg.pi (fun i => (regular_u i).vReg)

public theorem regular_uTime : Regular uTime :=
  regular_u s(0, 0)

public theorem regular_r : Regular r :=
  regular_uTime.inv (.inr rfl)

private theorem r_eq (j : Inp ℝ) : j.r = (Mat.inv (unpack j.g) 0 0)⁻¹ := by
  change (unpack (pack _) 0 0)⁻¹ = _
  rw [unpack_pack, mul_add, ← add_mul, half_add_half, one_mul]

public theorem regular_localF (i) : Regular (fun j => localF j i) :=
  F.polyrel P 0 0 id 0 Regular.slot u 0 regular_u r 0 regular_r i

public theorem regular_localC (i) : Regular (fun j => localC j i) :=
  C.polyrel P 0 id 0 Regular.slot u 0 regular_u i

public theorem regular_localEin (i) : Regular (fun j => localEin j i) :=
  ein.polyrel P 0 id 0 Regular.slot u 0 regular_u i

private theorem regular_dC (i k) : Regular (fun j => dC j j.u i k) :=
  dC.polyrel P 0 id 0 Regular.slot u 0 regular_u i k

public theorem vreg_localF : VReg localF :=
  VReg.pi (fun i => (regular_localF i).vReg)

public theorem vreg_localC : VReg localC :=
  VReg.pi (fun i => (regular_localC i).vReg)

public theorem vreg_localEin : VReg localEin :=
  VReg.pi (fun i => (regular_localEin i).vReg)

public theorem vreg_hessF : VReg hessF :=
  vreg_localF.fderiv.fderiv

public theorem vreg_hessC : VReg hessC :=
  vreg_localC.fderiv.fderiv

/-! ## Wave coefficients -/

private theorem vreg_wp_aux (i k) :
    VReg (fun j => -(Mat.inv (unpack j.g) i k) / Mat.inv (unpack j.g) 0 0) :=
  ((regular_invMat i k).neg.mul regular_r).vReg.congr fun j _ => by
    rw [div_eq_mul_inv, r_eq]

public theorem vreg_wp : VReg (fun j => wp j.g) := by
  unfold wp Wave.wpOf Mat.shift
  refine VReg.prodMk ?_ ?_
  · exact .pi fun i => .pi fun k => vreg_wp_aux i.succ k.succ
  · exact .pi fun k => vreg_wp_aux 0 k.succ

private theorem vreg_mkCoeff {ι : Type} [Fintype ι] [DecidableEq ι]
    {first : Inp ℝ → Four (ι → ℝ) → ι → ℝ}
    {pot : Inp ℝ → (ι → ℝ) → ι → ℝ}
    (hf : ∀ d i, Regular (fun j => first j d i))
    (hp : ∀ d i, Regular (fun j => pot j d i)) :
    VReg (fun j => mkCoeff j.g (first j) (pot j)) := by
  refine VReg.prodMk vreg_wp (VReg.pi fun k => .pi fun i => .pi fun j => ?_)
  cases k with
  | none => exact (hp _ _).vReg
  | some _ => exact (hf _ _).vReg

private theorem rg (i) : Regular (fun j => j.g i) := .slot _
private theorem rp (i k) : Regular (fun j => j.p i k) := .slot _
private theorem ra (i) : Regular (fun j => j.a i) := .slot _
private theorem rda (i k) : Regular (fun j => j.da i k) := .slot _

public theorem vreg_eCoeff : VReg eCoeff := by
  unfold eCoeff
  refine vreg_mkCoeff (fun d i => Regular.mul regular_r.neg ?_) (fun d i => Regular.neg ?_)
  · exact Raw.eFirst.polyrel P 0 0
      g 0 rg u 0 regular_u p 0 rp a 0 ra (fun _ => d) 0 (fun _ _ => Regular.const _) i
  · exact linF.polyrel P 0 0
      id 0 Regular.slot u 0 regular_u r 0 regular_r
      (fun _ => mk d 0 0 0) 0 (fun _ => Regular.const _) i

public theorem vreg_xCoeffWith {w : Inp ℝ → X 4} {dw : Inp ℝ → Mat 4}
    (hw : ∀ i, Regular (fun j => w j i))
    (hdw : ∀ i k, Regular (fun j => dw j i k)) :
    VReg (fun j => j.xCoeffWith (w j) (dw j)) := by
  unfold xCoeffWith
  refine vreg_mkCoeff
    (fun d i => Regular.mul regular_r.neg ?_)
    (fun d i => Regular.mul regular_r.neg ?_)
  · exact Raw.xFirst.polyrel P 0 0 u 0 regular_u a 0 ra w 0 hw
      (fun _ => d) 0 (fun _ _ => Regular.const _) i
  · exact Raw.xPot.polyrel P 0 0 u 0 regular_u a 0 ra da 0 rda dw 0 hdw
      (fun _ => d) 0 (fun _ => Regular.const _) i

public theorem vreg_xCoeff : VReg xCoeff :=
  vreg_xCoeffWith regular_localC regular_dC

public theorem vreg_cCoeffWith {w : Inp ℝ → X 4}
    (hw : ∀ i, Regular (fun j => w j i)) :
    VReg (fun j => j.cCoeffWith (w j)) := by
  unfold cCoeffWith
  refine vreg_mkCoeff
    (fun d i => Regular.mul regular_r.neg ?_)
    (fun d i => Regular.mul regular_r.neg ?_)
  · exact Raw.cFirst.polyrel P 0 0 g 0 rg u 0 regular_u a 0 ra w 0 hw
      (fun _ => d) 0 (fun _ _ => Regular.const _) i
  · exact Raw.cPot.polyrel P 0 0 g 0 rg u 0 regular_u p 0 rp a 0 ra da 0 rda
      (fun _ => d) 0 (fun _ => Regular.const _) i

public theorem vreg_cCoeff : VReg cCoeff :=
  vreg_cCoeffWith regular_localC

/-! ## Divergence -/

/-- Divergence term with acceleration normalization. -/
public def divForm (j : Inp ℝ) : (Ten ℝ × Four (Ten ℝ)) →L[ℝ] X 4 := /-impl-/
  (IsLinearMap.mk' (fun y =>
    (2*j.r) • Raw.div j.u (Raw.gamma j.u (Raw.physD j.g j.p j.z)) y.1 y.2)
    (by polylinear)).toContinuousLinearMap

public theorem divForm_apply (j : Inp ℝ) (y : Ten ℝ × Four (Ten ℝ)) :
    j.divForm y =
      (2*j.r) • Raw.div j.u (Raw.gamma j.u (Raw.physD j.g j.p j.z)) y.1 y.2 := /-impl-/ by
  unfold divForm
  rfl

public theorem vreg_divForm : VReg divForm := by
  refine VReg.of_eval fun y => ?_
  simp_rw [divForm_apply]
  refine VReg.pi fun i => (Regular.mul ((Regular.const _).mul regular_r) ?_).vReg
  exact Raw.div.polyrel P 0 0 0 u 0 regular_u
    _ 0 (Raw.gamma.polyrel P 0 0 u 0 regular_u _ 0 (
        Raw.physD.polyrel P 0 0 g 0 rg p 0 rp z 0 (fun _ => Regular.slot _)))
    (fun _ => y.1) 0 (fun _ => Regular.const _)
    (fun _ => y.2) 0 (fun _ _ => Regular.const _) i

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Inp
