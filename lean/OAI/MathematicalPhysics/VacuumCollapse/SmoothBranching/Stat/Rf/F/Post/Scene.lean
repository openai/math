module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Charge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Reply
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Canvas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.EvolutionAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.ODE.Gronwall

/-!
# Classical part of return

## Charge-energy argument for return

On one fixed torus and time slab. The application is to restore the geometric equations
from an evolution with gauge and constraint additions as in Rf2. The full residue
projects to the spatial constraints (here called *charge*) and their complementary
components (*flux*). Compatibility gives an equation for time derivative of charge:
linear lower order in the full residue, plus principal term (spatial derivatives of flux).
The subsidiary system closes when flux can be recovered from charge. In the application
this recovery is nonlocal.

For zero propagation it suffices to pay for each block on each spatial slice:
control the flux by charge in L², and bound above the L² test of the principal term
against charge. This is `return_zero`; it is a classical energy argument with no need for
moderation of constants.

Also here: spacetime/slab and spatial regularity (`Reg`, `Field`), periodic lifts to
the universal cover. Differentiation under the spatial integral.

## Geometric return, classical part

Fields on one torus slab: the geometric side of RfF. We decorate a canvas with actual
increments of Low and HighFields, getting a `Scene`. This determines the full physical
fields, in particular:

* the Cartan split fields `u`;
* an auxiliary potential and current: for the latter we ask for a reply given the
  perturbed coframe, prescribed tensor, momentum and spatial gradient of the potential.

`Ready n`: regularity, validity of background and auxiliary response law, spacelike
slicing. At this stage there is no evolution hypothesis. Evaluate the actual residual
and the output charges `P`, `Q`. These charges omit the effect of time derivatives of
increments; we compute the discrepancies, which are key to the geometric interpretation
of the nonlocal evolution.

In the same spirit, `Ready.lives` says that the two auxiliary equations as treated in
the analytic evolution (potential and momentum time derivatives) restore exact conservation
(still with cutoff). Next if the bottom is correct and we have certain closeness,
then on the guard, where the prescribed tensor vanishes, the potential satisfies a
homogeneous wave equation. It vanishes there along with the current. This absence near
scale zeros justifies dropping the cutoff. Thus we have full compatibility.

Finally `Scene.Aligned.zero`, `exact_guard`, `norm_guard`: the subsidiary argument
restoring the full Cartan equations. As in Rf2 this uses compatibility and estimates
(no quantitative bounds on the constants needed) on static constraint additions.
Here we specify precisely the estimates that suffice for residue evolution,
see `Charged` and `Paid`. These estimates will subsequently be met thanks to the
particular extension off constraints in the analytic evolution.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Post

set_option autoImplicit false

@[expose] public section
noncomputable section
open SmoothBranching.Extensions

section

open MeasureTheory _root_.Filter Micro
open scoped Topology _root_.ContDiff
open scoped FastInstances FastInstances.Normed

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {ι : Type} [Fintype ι]

/-! ## Fields, slice regularity -/

abbrev span := Set.Icc (0 : ℝ) 1
abbrev sheet := {z : V 4 | z 0 ∈ span}

/-- Slice; reducible. -/
abbrev cut {α : Type*} (u : V 4 → α) (t : ℝ) (x : V 3) := u (tx t x)

/-- Regular periodic spatial field -/
structure Field (k : ℕ∞ω) (f : V 3 → X) : Prop where
  per : TPer f
  cd : ContDiff ℝ k f

/-- Periodic spacetime field with regularity through the slab -/
structure Reg (k : ℕ∞ω) (u : V 4 → X) : Prop where
  per (t) : TPer (cut u t)
  cd {z} : z ∈ sheet → ContDiffAt ℝ k u z

section
variable {k l : ℕ∞ω} {u : V 4 → X} {t : ℝ}

theorem Reg.slice (hu : Reg k u) (ht : t ∈ span) : Field k (cut u t) where
  per := hu.per _
  cd := contDiff_iff_contDiffAt.mpr fun _ => (hu.cd (z := tx t _) ht).comp _
    (contDiffAt_const.tx contDiffAt_id)

lemma Reg.mono (hu : Reg k u) (h : l ≤ k) : Reg l u :=
  ⟨hu.per, fun hz => (hu.cd hz).of_le h⟩

lemma Reg.mapAt (hu : Reg k u) {φ : X → Y}
    (h : ∀ z ∈ sheet, ContDiffAt ℝ k φ (u z)) :
    Reg k (fun z => φ (u z)) :=
  ⟨fun t x n => congrArg φ (hu.per t x n), fun hz => (h _ hz).comp _ (hu.cd hz)⟩

lemma Reg.map (hu : Reg k u) {φ : X → Y} (h : ContDiff ℝ k φ) :
    Reg k (fun z => φ (u z)) :=
  hu.mapAt fun _ _ => h.contDiffAt

lemma Reg.cl (hu : Reg k u) (φ : X →L[ℝ] Y) : Reg k (fun z => φ (u z)) :=
  hu.map φ.contDiff

lemma Reg.prod (hu : Reg k u) {v : V 4 → Y} (hv : Reg k v) :
    Reg k (fun z => (u z, v z)) :=
  ⟨fun t x n => Prod.ext (hu.per t x n) (hv.per t x n),
    fun hz => (hu.cd hz).prodMk (hv.cd hz)⟩

lemma Reg.add (hu : Reg k u) {v : V 4 → X} (hv : Reg k v) :
    Reg k (fun z => u z + v z) :=
  (hu.prod hv).map (contDiff_fst.add contDiff_snd)

lemma Reg.sub (hu : Reg k u) {v : V 4 → X} (hv : Reg k v) :
    Reg k (fun z => u z - v z) :=
  (hu.prod hv).map (contDiff_fst.sub contDiff_snd)

lemma Reg.pi {f : V 4 → ι → X}
    (hf : ∀ i, Reg k (fun z => f z i)) : Reg k f :=
  ⟨fun t x n => funext fun i => (hf i).per t x n,
    fun hz => contDiffAt_pi.mpr fun i => (hf i).cd hz⟩

lemma per_field {α : Type*} {u : V 4 → α}
    (hu : ∀ t, TPer (cut u t)) (n : Λ 3) :
    (fun z => u (z + tx 0 (grid n))) = u := by
  apply funext; intro z
  rw [← tx_sp z, ← tx_add, add_zero]
  exact hu _ _ n

lemma Reg.pd (hu : Reg k u) (i : Fin 4) (h : l + 1 ≤ k) : Reg l (pd i u) where
  cd hz := (hu.cd hz).pd i h
  per t x n := by
    unfold cut SmoothBranching.pd
    have e : tx t (x + grid n) = tx t x + tx 0 (grid n) := by rw [← tx_add, add_zero]
    rw [e, ← fderiv_comp_add_right, per_field hu.per]

end

section
variable {k l : ℕ∞ω} {u : V 3 → X}

lemma Field.mono (hu : Field k u) (h : l ≤ k) : Field l u :=
  ⟨hu.per, hu.cd.of_le h⟩

lemma Field.mapAt (hu : Field k u) {φ : X → Y}
    (h : ∀ z, ContDiffAt ℝ k φ (u z)) :
    Field k (fun z => φ (u z)) :=
  ⟨fun x n => congrArg φ (hu.per x n), contDiff_iff_contDiffAt.mpr fun _ =>
    (h _).comp _ hu.cd.contDiffAt⟩

lemma Field.map (hu : Field k u) {φ : X → Y} (h : ContDiff ℝ k φ) :
    Field k (fun z => φ (u z)) :=
  hu.mapAt fun _ => h.contDiffAt

lemma Field.cl (hu : Field k u) (φ : X →L[ℝ] Y) : Field k (fun z => φ (u z)) :=
  hu.map φ.contDiff

lemma Field.prod (hu : Field k u) {v : V 3 → Y} (hv : Field k v) :
    Field k (fun z => (u z, v z)) :=
  ⟨fun x n => Prod.ext (hu.per x n) (hv.per x n),
    hu.cd.prodMk hv.cd⟩

lemma Field.add (hu : Field k u) {v : V 3 → X} (hv : Field k v) :
    Field k (fun z => u z + v z) :=
  (hu.prod hv).map (contDiff_fst.add contDiff_snd)

lemma Field.sub (hu : Field k u) {v : V 3 → X} (hv : Field k v) :
    Field k (fun z => u z - v z) :=
  (hu.prod hv).map (contDiff_fst.sub contDiff_snd)

lemma Field.neg (hu : Field k u) : Field k (fun z => -u z) :=
  hu.map contDiff_id.neg

lemma Field.pd (hu : Field k u) (i : Fin 3) (h : l + 1 ≤ k) : Field l (pd i u) where
  cd := hu.cd.pd i h
  per x n := by
    have e : (fun y => u (y + grid n)) = u := funext fun y => hu.per y n
    unfold SmoothBranching.pd
    rw [← fderiv_comp_add_right, e]

lemma Field.cont (hu : Field k u) : Continuous u := hu.cd.continuous
lemma Field.diff (hu : Field k u) (h : k ≠ 0) : Differentiable ℝ u := hu.cd.differentiable h

end

/-! ## Differentiation under the spatial integral -/

private abbrev cell := Set.Icc (0 : V 3) 1

private theorem ae_cell : ∀ᵐ x ∂tvol, x ∈ cell := ae_restrict_mem isCompact_Icc.measurableSet

omit [NormedSpace ℝ X] in
private theorem cint {f : V 3 → X} (h : Continuous f) : Integrable f tvol :=
  h.continuousOn.integrableOn_compact isCompact_Icc

lemma under_integral {f : V 4 → X} {t : ℝ}
    (h : ∀ x, ContDiffAt ℝ 1 f (tx t x)) :
    (∀ᶠ s in 𝓝 t, Integrable (cut f s) tvol) ∧
    HasDerivAt (fun s => ∫ x, f (tx s x) ∂tvol) (∫ x, pd 0 f (tx t x) ∂tvol) t := by
  have ct : Continuous (fun p : ℝ × V 3 => tx p.1 p.2) :=
    continuous_fst.tx continuous_snd
  have : ∀ᶠ s in 𝓝 t, ∀ x ∈ cell, ContDiffAt ℝ 1 f (tx s x) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun x _ =>
      ct.continuousAt.eventually ((h x).eventually (by decide))
  obtain ⟨K, hc, ht, hs⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr this)
  rw [mem_interior_iff_mem_nhds] at ht
  replace hs := hs.trans interior_subset
  have hi : ∀ᶠ s in 𝓝 t, Integrable (cut f s) tvol :=
    Filter.eventually_of_mem ht fun s hK =>
      ContinuousOn.integrableOn_compact isCompact_Icc fun x hx =>
        ((hs hK x hx).continuousAt.comp
          (continuousAt_const.tx continuousAt_id)).continuousWithinAt
  have hd : ContinuousOn (fun p => pd 0 f (tx p.1 p.2)) (K ×ˢ cell) :=
    fun _ hp =>
      (((hs hp.1 _ hp.2).pd (m := 0) 0 (by decide)).continuousAt.comp
        (f := fun p : ℝ × V 3 => tx p.1 p.2) ct.continuousAt).continuousWithinAt
  have hd' : Integrable (cut (pd 0 f) t) tvol :=
    ContinuousOn.integrableOn_compact isCompact_Icc (hd.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨mem_of_mem_nhds ht, hx⟩))
  obtain ⟨C, hC⟩ := (hc.prod isCompact_Icc).exists_bound_of_continuousOn hd
  exact ⟨hi, (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := cut (pd 0 f)) ht
    (hi.mono fun _ hi => hi.aestronglyMeasurable) hi.self_of_nhds hd'.aestronglyMeasurable
    (ae_cell.mono fun x hx s hK => hC (s, x) ⟨hK, hx⟩)
    (cint (f := fun _ => C) continuous_const)
    (ae_cell.mono fun _ hx _ hK =>
      hasDerivAt_tx_left ((hs hK _ hx).differentiableAt (by decide)))).2⟩

/-! ## Positive forms -/

structure Form (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  op : X →L[ℝ] X →L[ℝ] ℝ
  symm (x y : X) : op x y = op y x
  nn (x : X) : 0 ≤ op x x
  pd {x : X} : op x x = 0 → x = 0

namespace Form
variable (p : Form X) (q : Form Y)

def real : Form ℝ where
  op := .mul ℝ ℝ
  symm := mul_comm
  nn := mul_self_nonneg
  pd := mul_self_eq_zero.mp

def pull (L : Y →L[ℝ] X) (h : Function.Injective L) : Form Y where
  op := p.op.bilinearComp L L
  symm _ _ := p.symm _ _
  nn _ := p.nn _
  pd e := h ((p.pd e).trans (map_zero L).symm)

def prod : Form (X × Y) where
  op := p.op.bilinearComp (.fst ..) (.fst ..) + q.op.bilinearComp (.snd ..) (.snd ..)
  symm _ _ := congrArg₂ (·+·) (p.symm _ _) (q.symm _ _)
  nn _ := add_nonneg (p.nn _) (q.nn _)
  pd {z} e := by
    have h := (add_eq_zero_iff_of_nonneg (p.nn z.1) (q.nn z.2)).mp e
    exact Prod.ext (p.pd h.1) (q.pd h.2)

def piOp : (ι → X) →L[ℝ] (ι → X) →L[ℝ] ℝ :=
  ∑ i, p.op.bilinearComp (.proj i) (.proj i)

lemma piOp_app (x y : ι → X) : p.piOp x y = ∑ i, p.op (x i) (y i) := by
  simp only [piOp, sum_apply]; rfl

def pi : Form (ι → X) where
  op := p.piOp
  symm x y := by
    rw [piOp_app, piOp_app]
    exact Finset.sum_congr rfl fun _ _ => p.symm _ _
  nn x := by rw [piOp_app]; exact Finset.sum_nonneg fun _ _ => p.nn _
  pd {x} e := funext fun i => p.pd <|
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => p.nn (x j))).mp
      ((p.piOp_app x x).symm.trans e) i (Finset.mem_univ _)

theorem pi_app (x y : ι → X) : p.pi.op x y = ∑ i, p.op (x i) (y i) := p.piOp_app x y

def test (f g : V 3 → X) := ∫ x, p.op (f x) (g x) ∂tvol

abbrev energy (f : V 3 → X) := p.test f f

lemma energy_nn (f) : 0 ≤ p.energy f := integral_nonneg fun _ => p.nn _

lemma energy_zero : p.energy (fun _ => 0) = 0 := by simp [energy, test]

lemma integral {f g : V 3 → X} (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun x => p.op (f x) (g x)) tvol :=
  cint ((p.op.continuous.comp hf).clm_apply hg)

lemma prod_test {f g : V 3 → X} {a b : V 3 → Y}
    (hf : Continuous f) (hg : Continuous g) (ha : Continuous a) (hb : Continuous b) :
    (p.prod q).test (fun x => (f x, a x)) (fun x => (g x, b x)) =
      p.test f g + q.test a b :=
  integral_add (p.integral hf hg) (q.integral ha hb)

lemma pi_test {f g : V 3 → ι → X} (hf : Continuous f) (hg : Continuous g) :
    p.pi.test f g = ∑ i, p.test (fun x => f x i) (fun x => g x i) := by
  simp only [test, pi_app]
  exact integral_finsetSum _ fun _ _ =>
    p.integral ((continuous_apply _).comp hf) ((continuous_apply _).comp hg)

lemma deriv {f : V 4 → X} (hf : Reg 1 f) {t} (ht : t ∈ span) :
    HasDerivAt (fun s => p.energy (cut f s))
      (2 * p.test (cut f t) (cut (SmoothBranching.pd 0 f) t)) t := by
  let g (z) := p.op (f z) (f z)
  have hg x : ContDiffAt ℝ 1 g (tx t x) :=
    (p.op.contDiff.contDiffAt.comp _ (hf.cd ht)).clm_apply (hf.cd ht)
  have de x : SmoothBranching.pd 0 g (tx t x) = 2 * p.op (f (tx t x)) (SmoothBranching.pd 0 f (tx t x)) := by
    have dx := (hf.cd (z := tx t x) ht).differentiableAt (by decide)
    unfold g
    have dp : DifferentiableAt ℝ (fun y => p.op (f y)) (tx t x) :=
      p.op.differentiableAt.comp _ dx
    rw [pd_clm_apply dp dx, pd_clm_comp _ dx, p.symm, two_mul]
  have hd := (under_integral hg).2
  simp only [de, integral_const_mul] at hd
  exact hd

end Form

/-- Estimated a block: `z` charge, `f` flux, `j` principal term in charge
evolution. One constant suffices (it need not have any quantitative bound). -/
structure Paid (p : Form X) (q : Form Y) (C : ℝ)
    (z : V 3 → X) (f : V 3 → Y) (j : V 3 → X) : Prop where
  cz : Continuous z
  cf : Continuous f
  cj : Continuous j
  flux : q.energy f ≤ C * p.energy z
  top : p.test z j ≤ C * p.energy z

namespace Paid

variable {p : Form X} {q : Form Y} {C : ℝ} {z : V 3 → X} {f : V 3 → Y} {j : V 3 → X}

theorem mono {C'} (h : Paid p q C z f j) (hc : C ≤ C') :
    Paid p q C' z f j :=
  have he := mul_le_mul_of_nonneg_right hc (p.energy_nn z)
  ⟨h.cz, h.cf, h.cj, h.flux.trans he, h.top.trans he⟩

section
variable {X' : Type} [NormedAddCommGroup X'] [NormedSpace ℝ X']
  {Y' : Type} [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
variable {p' : Form X'} {q' : Form Y'} {z' : V 3 → X'} {f' : V 3 → Y'} {j' : V 3 → X'}

theorem prod (h : Paid p q C z f j) (h' : Paid p' q' C z' f' j') :
    Paid (p.prod p') (q.prod q') C
      (fun x => (z x, z' x)) (fun x => (f x, f' x)) (fun x => (j x, j' x)) where
  cz := h.cz.prodMk h'.cz
  cf := h.cf.prodMk h'.cf
  cj := h.cj.prodMk h'.cj
  flux := by
    rw [Form.energy, q.prod_test q' h.cf h.cf h'.cf h'.cf,
      Form.energy, p.prod_test p' h.cz h.cz h'.cz h'.cz, mul_add]
    exact add_le_add h.flux h'.flux
  top := by
    rw [p.prod_test p' h.cz h.cj h'.cz h'.cj,
      Form.energy, p.prod_test p' h.cz h.cz h'.cz h'.cz, mul_add]
    exact add_le_add h.top h'.top

end

private theorem growth (h : Paid p q C z f j) {dt : V 3 → X} (hd : Continuous dt)
    {K : ℝ} (hk : 0 ≤ K)
    (lower : ∀ x ∈ cell, p.op (z x) (dt x - j x) ≤
      K * (p.op (z x) (z x) + q.op (f x) (f x))) :
    p.test z dt ≤ (C + K*(1+C)) * p.energy z := by
  have zz := p.integral h.cz h.cz
  have ff := q.integral h.cf h.cf
  calc
    _ ≤ p.test z j + K * (p.energy z + q.energy f) := by
      unfold Form.energy Form.test
      have hi := (zz.add ff).const_mul K
      simp only [Pi.add_apply] at hi
      rw [← integral_add zz ff, ← integral_const_mul,
        ← integral_add (p.integral h.cz h.cj) hi]
      apply integral_mono_ae (p.integral h.cz hd)
        ((p.integral h.cz h.cj).add hi)
      filter_upwards [ae_cell] with x hx
      have hl := lower x hx
      rw [map_sub] at hl
      exact sub_le_iff_le_add'.mp hl
    _ ≤ C * p.energy z + K * (p.energy z + C * p.energy z) :=
      add_le_add h.top (mul_le_mul_of_nonneg_left (add_le_add le_rfl h.flux) hk)
    _ = _ := by ring

end Paid

/-! ## Gronwall -/

section

variable {R : Type} [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]

/-- Absorb coupling terms into energy. -/
theorem compact_lower {S : Type} [TopologicalSpace S]
    {K : Set S} (hk : IsCompact K) (q : Form R)
    {g : S → R → ℝ} (cont : ContinuousOn (Function.uncurry g) (K ×ˢ Set.univ))
    (hom : ∀ x ∈ K, ∀ (a : ℝ) r, g x (a • r) = a^2 * g x r) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x ∈ K, ∀ r, g x r ≤ D * q.op r r := by
  let T := Metric.sphere (0 : R) 1
  have qp {r} (hr : r ∈ T) : 0 < q.op r r := (q.nn _).lt_of_ne' fun h => by
    rw [q.pd h] at hr
    simp [T] at hr
  have ct : ContinuousOn (fun z => g z.1 z.2 / q.op z.2 z.2) (K ×ˢ T) :=
    (cont.mono (fun _ h => ⟨h.1, trivial⟩)).div
      (((q.op.continuous.comp continuous_snd).clm_apply continuous_snd).continuousOn)
      (fun _ h => (qp h.2).ne')
  obtain ⟨C, hc⟩ := (hk.prod (isCompact_sphere ..)).exists_bound_of_continuousOn ct
  refine ⟨max C 0, le_max_right .., fun x hx r => ?_⟩
  by_cases hr : r = 0
  · have : g x 0 = 0 := by simpa using hom x hx 0 r
    simp [hr, this]
  let v := ‖r‖⁻¹ • r
  have hp : 0 < ‖r‖ := norm_pos_iff.mpr hr
  have hv : v ∈ T := by
    apply mem_sphere_zero_iff_norm.mpr
    simp [v, norm_smul, hp.ne']
  have e : r = ‖r‖ • v := (smul_inv_smul₀ hp.ne' r).symm
  have b : g x v ≤ max C 0 * q.op v v :=
    (div_le_iff₀ (qp hv)).mp
      (((le_abs_self _).trans (hc (x, v) ⟨hx, hv⟩)).trans (le_max_left ..))
  rw [e, hom x hx, map_smul, map_smul q.op, smul_apply,
    smul_eq_mul, smul_eq_mul, ← mul_assoc ‖r‖, ← sq, mul_left_comm (max C 0)]
  exact mul_le_mul_of_nonneg_left b (sq_nonneg _)

private theorem gronwall {e d : ℝ → ℝ} {K : ℝ}
    (hd : ∀ t ∈ span, HasDerivAt e (d t) t) (h0 : e 0 ≤ 0)
    (hb : ∀ t ∈ span, d t ≤ K * e t) (t) (ht : t ∈ span) : e t ≤ 0 := by
  rw [← gronwallBound_ε0_δ0 K (t-0)]
  refine le_gronwallBound_of_liminf_deriv_right_le (f' := d)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt) ?_ h0 ?_ t ht
  · exact fun _ hs _ hr =>
      (hd _ ⟨hs.1, hs.2.le⟩).hasDerivWithinAt.liminf_right_slope_le hr
  · intro x hx; rw [add_zero]; exact hb x ⟨hx.1, hx.2.le⟩

private theorem of_energy (p : Form X) {f : V 3 → X} (hf : Field 1 f)
    (he : p.energy f ≤ 0) (x) : f x = 0 := by
  have ae := (integral_eq_zero_iff_of_nonneg (fun _ => p.nn _) (p.integral hf.cont hf.cont)).mp
    (he.antisymm (p.energy_nn _))
  have ha : f =ᵐ[volume.restrict cell] 0 := ae.mono fun _ h => p.pd h
  have hc : cell ⊆ closure (interior cell) := by
    rw [cell, ← Set.pi_univ_Icc, interior_pi_set Set.finite_univ, closure_pi_set]
    exact fun _ hx i hi =>
      (closure_interior_Icc (zero_ne_one' ℝ)).symm.subset (hx i hi)
  have eq := Measure.eqOn_of_ae_eq ha hf.cont.continuousOn continuousOn_const hc
  let k : Λ 3 := fun i => ⌊x i⌋
  have hx : x - grid k ∈ cell :=
    ⟨fun i => Int.fract_nonneg (x i), fun i => (Int.fract_lt_one (x i)).le⟩
  simpa only [sub_add_cancel, Pi.zero_apply] using (hf.per (x-grid k) k).trans (eq hx)

/-- Abstract return: the full residue `r` projects to charge and flux; if
the charge is initially zero, the evolution has continuous linear source, and
the flux estimate and principal test hold on each slice, then the full
residue is zero throughout the slab. -/
theorem return_zero
    (Z : R →L[ℝ] X) (F : R →L[ℝ] Y)
    (hi : Function.Injective (fun r => (Z r, F r)))
    {r : V 4 → R} (hr : Reg 1 r)
    (h0 : ∀ x, Z (r (tx 0 x)) = 0)
    {B : V 4 → R →L[ℝ] X} (hb : ContinuousOn B sheet)
    {j : ℝ → V 3 → X}
    (eqn : ∀ t ∈ span, ∀ x, Z (pd 0 r (tx t x)) - j t x =
      B (tx t x) (r (tx t x)))
    {p : Form X} {q : Form Y} {C : ℝ}
    (hp : ∀ t ∈ span, Paid p q C
      (fun x => Z (r (tx t x))) (fun x => F (r (tx t x))) (j t))
    {w : V 4} (hw : w ∈ sheet) : r w = 0 := by
  let z y := Z (r y)
  let f y := F (r y)
  have hz : Reg 1 z := hr.cl Z
  have hf : Reg 1 f := hr.cl F
  let cell4 := Set.image (fun p : ℝ × V 3 => tx p.1 p.2) (span ×ˢ cell)
  have hc : IsCompact cell4 :=
    (isCompact_Icc.prod isCompact_Icc).image (continuous_fst.tx continuous_snd)
  have cb : ContinuousOn B cell4 := hb.mono (by rintro _ ⟨_, hs, rfl⟩; exact hs.1)
  obtain ⟨D, hD, hL⟩ := compact_lower hc ((p.prod q).pull (Z.prod F) hi)
    (g := fun y v => p.op (Z v) (B y v))
    (((p.op.continuous.comp (Z.continuous.comp continuous_snd))).continuousOn.clm_apply
      ((cb.comp continuousOn_fst (fun _ hs => hs.1)).clm_apply continuousOn_snd))
    (fun y _ a v => by
      rw [map_smul, map_smul (B y), map_smul, map_smul p.op, smul_apply,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq])
  have bot : p.energy (cut z 0) ≤ 0 := by
    rw [show cut z 0 = _ from funext h0, p.energy_zero]
  have low t (ht : t ∈ span) := (hp t ht).growth
    (((hz.pd 0 (l := 0) (by decide)).slice ht).cont) hD
    (fun x hx => by
      have eq : cut (pd 0 z) t x - j t x = B (tx t x) (r (tx t x)) := by
        rw [cut, show pd 0 z (tx t x) = Z (pd 0 r (tx t x)) from
          pd_clm_comp Z ((hr.cd ht).differentiableAt (by decide))]
        exact eqn t ht x
      rw [eq]
      exact hL _ ⟨(t, x), ⟨ht, hx⟩, rfl⟩ (r (tx t x)))
  have ez : p.energy (cut z (w 0)) ≤ 0 := gronwall
    (fun _ ht => p.deriv hz ht) bot
    (fun t ht => (mul_le_mul_of_nonneg_left (low t ht) (by norm_num : (0:ℝ) ≤ 2)).trans
      (mul_assoc ..).symm.le)
    _ hw
  have ef : q.energy (cut f (w 0)) ≤ 0 := calc
    _ ≤ C * p.energy (cut z (w 0)) := (hp _ hw).flux
    _ ≤ 0 := by rw [ez.antisymm (p.energy_nn _), mul_zero]
  rw [← tx_sp w]
  apply hi
  exact Prod.ext
    ((of_energy p (hz.slice hw) ez (sp w)).trans (map_zero Z).symm)
    ((of_energy q (hf.slice hw) ef (sp w)).trans (map_zero F).symm)

end

end

open scoped VacuumCollapse.Extensions.Matrix PolyFamily VRing

open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open CEFE Micro
open scoped FastFD
open _root_.Filter

open DeckStat

variable {k l : ℕ∞ω} {z : V 4}

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem n_inf {n : ℕ} : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

lemma unique_sheet : UniqueDiffOn ℝ sheet := by
  apply uniqueDiffOn_convex
  · exact fun _ hx _ hy _ _ ha hb he => convex_Icc (𝕜 := ℝ) 0 1 hx hy ha hb he
  · exact ⟨fun _ => 1/2, mem_interior_iff_mem_nhds.mpr
      ((continuous_apply 0).continuousAt (Icc_mem_nhds (by norm_num) (by norm_num)))⟩

lemma parts_congr_sheet {f g : V 4 → X} (hz : z ∈ sheet)
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z)
    (e : f =ᶠ[𝓝[sheet] z] g) : parts f z = parts g z := by
  unfold parts pd
  rw [← fderivWithin_eq_fderiv (unique_sheet _ hz) hf,
    ← fderivWithin_eq_fderiv (unique_sheet _ hz) hg, e.fderivWithin_eq (e.self_of_nhdsWithin hz)]

lemma Reg.parts {u : V 4 → X} (h : Reg k u) (hl : l + 1 ≤ k) : Reg l (parts u) :=
  Reg.pi fun i => h.pd i hl

lemma Reg.lin [FiniteDimensional ℝ X] {u : V 4 → X} (h : Reg k u)
    {f : X → Y} (hf : Lin f) : Reg k (fun z => f (u z)) := h.cl hf.cl

lemma Field.lin [FiniteDimensional ℝ X] {u : V 3 → X} (h : Field k u)
    {f : X → Y} (hf : Lin f) : Field k (fun z => f (u z)) := h.cl hf.cl

end

lemma Reg.splitD {u : V 4 → Split} (h : Reg k u) (hl : l + 1 ≤ k) : Reg l (splitD u) :=
  (h.parts hl).lin (plin% ofPartials)

lemma reg_residue {u : V 4 → Split} {Y : V 4 → Current}
    (h : Reg k u) (hy : Reg l Y) (hl : l + 1 ≤ k) :
    Reg l (fun z => resAt u z (Y z)) :=
  ((h.mono ((le_self_add (a := l) (b := (1:ℕ∞ω))).trans hl)).prod
    ((h.splitD hl).prod hy)).map (φ := fun x => x.1.res x.2.1 x.2.2) (by poly_fam)

/-! ## Scene -/

structure Scene where
  r : Reply
  c : Canvas
  l : V 4 → Low
  h : V 4 → HighFields

namespace Scene
variable (s : Scene)

def u (z : V 4) := (s.c.base z).perturb (s.l z) (s.h z)
def g (z : V 4) := metric (s.u z).cof
def potential (z : V 4) := (s.l z).potential

def dl := parts s.l
def dh := parts s.h
def mid (z : V 4) : Mid := (tail (s.dl z), s.h z)
def input (z : V 4) : In₁ := ((s.l z, s.mid z), tail (s.dh z))
def outputs (z : V 4) := s.c.chargeAt s.r.resp z (s.input z)
def P (z : V 4) := (s.outputs z).1
def Q (z : V 4) := (s.outputs z).2
def ask (z : V 4) := (s.c.base z).actualRequest (s.mid z)
def reply (z : V 4) := s.r.resp (s.u z).cof (s.ask z)
def Y (z : V 4) := (s.reply z).2
def trace (z : V 4) := traceTerm (s.c.base z) (s.u z) (s.Y z)
def forced (z : V 4) := (s.c.base z).forcing (s.u z) (s.Y z)
def baseForced (z : V 4) := (s.c.base z).forcing (s.c.bg z).toSplit (s.c.aux z)
def residue (z : V 4) := resAt s.u z (s.Y z)

/-- Residue omitting temporal derivatives of increments. -/
def omitD (z : V 4) := s.c.bgD z + partialIncr (tail (s.dl z)) (tail (s.dh z))
def omitR (z : V 4) := (s.u z).res (s.omitD z) (s.Y z)

lemma P_eq (z) : s.P z =
    ((s.omitR z).E, (s.omitR z).F, (s.reply z).1, s.Y z - s.c.aux z) := rfl

lemma Q_eq (z) : s.Q z =
    ((s.omitR z).G, extractBoth (s.u z).cof (s.omitR z).H, s.forced z - s.baseForced z) := rfl

structure Ready (n : ℕ) : Prop where
  law : s.r.Law
  base : Reg (n+1) s.c.base
  regular {z : V 4} : z ∈ sheet → (s.c.base z).Regular
  effective {z : V 4} : z ∈ sheet → s.c.Effective s.r.resp z
  low : Reg (n+1) s.l
  high : Reg (n+1) s.h
  frame {z : V 4} : z ∈ sheet → TimeFrame (s.u z).cof

/-- Exact auxiliary equations on slab (with safe trace cutoff). -/
structure Lives : Prop where
  pot {z : V 4} : z ∈ sheet → pd 0 s.potential z = (s.reply z).1
  cons {z : V 4} : z ∈ sheet →
    consError (s.u z).I (s.u z).A (s.Y z) (s.trace z) (d₃ (parts s.Y z)) = 0

structure Starts (b : Slab.Bottom) : Prop where
  init (x) : (s.u (tx 0 x)).spatial = b.sp x
  pot (x) : s.potential (tx 0 x) = 0
  mom (x) : s.Y (tx 0 x) 0 = b.mom x

variable {s} {n : ℕ}

namespace Ready
variable (hs : s.Ready n)
include hs

lemma mono {m : ℕ} (h : m ≤ n) : s.Ready m :=
  have p : (m:ℕ∞ω) + 1 ≤ (n:ℕ∞ω) + 1 := by exact_mod_cast Nat.add_le_add_right h 1
  ⟨hs.law, hs.base.mono p, hs.regular, hs.effective, hs.low.mono p, hs.high.mono p, hs.frame⟩

lemma bg_reg : Reg (n+1) (fun z => (s.c.bg z).toSplit) :=
  (hs.base.lin Backdrop.lin_bg).map (φ := Raw.toSplit) (by poly_fam)

lemma aux_reg : Reg (n+1) s.c.aux := hs.base.lin Backdrop.lin_aux

lemma u_reg : Reg (n+1) s.u :=
  hs.bg_reg.add ((hs.low.prod hs.high).lin
    (plin% (fun p : Low × HighFields => fieldSplit p.1 p.2)))

lemma cof_reg : Reg (n+1) (fun z => (s.u z).cof) := hs.u_reg.lin (plin% Split.cof)

lemma g_reg : Reg (n+1) s.g := hs.cof_reg.map (φ := metric) (by poly_fam)

lemma pot_reg : Reg (n+1) s.potential := hs.low.lin (plin% Low.potential)

lemma dl_reg : Reg n s.dl := hs.low.parts le_rfl
lemma dh_reg : Reg n s.dh := hs.high.parts le_rfl

lemma mid_reg : Reg n s.mid :=
  (hs.dl_reg.lin (plin% (fun p : Frm Low => tail p))).prod (hs.high.mono le_self_add)

lemma ask_reg : Reg n s.ask :=
  ((hs.base.mono le_self_add).prod hs.mid_reg).lin
    (plin% (fun p : Backdrop × Mid => p.1.actualRequest p.2))

lemma reply_reg : Reg n s.reply :=
  ((hs.cof_reg.mono le_self_add).prod hs.ask_reg).mapAt
    (φ := fun p => s.r.resp p.1 p.2) (fun _ hz =>
      (hs.law.cd _ (hs.frame hz)).of_le n_inf)

lemma Y_reg : Reg n s.Y := hs.reply_reg.lin lin_snd
lemma residue_reg : Reg n s.residue := reg_residue hs.u_reg hs.Y_reg le_rfl

lemma omitD_reg : Reg n s.omitD :=
  (hs.bg_reg.splitD le_rfl).add ((hs.dl_reg.prod hs.dh_reg).map
    (φ := fun p => partialIncr (tail p.1) (tail p.2)) (by poly_fam))

lemma omitR_reg : Reg n s.omitR :=
  ((hs.u_reg.mono le_self_add).prod (hs.omitD_reg.prod hs.Y_reg)).map
    (φ := fun p => p.1.res p.2.1 p.2.2) (by poly_fam)

lemma P_reg : Reg n s.P := by
  rw [funext s.P_eq]
  exact (hs.omitR_reg.lin (plin% Res.E)).prod ((hs.omitR_reg.lin (plin% Res.F)).prod
    ((hs.reply_reg.lin lin_fst).prod (hs.Y_reg.sub (hs.aux_reg.mono le_self_add))))

end Ready

/-! ## Lower terms in the conservation law -/

def source (p : ℝ × Split) (Y : Current) :=
  consError p.2.I p.2.A Y (p.1 * traceSource p.2.e Y) 0

lemma source_lin (p) : Lin (source p) := plin% (source p)

def sourceCL (p : ℝ × Split) : Current →L[ℝ] V 4 := (source_lin p).cl

lemma sourceCD : ContDiff ℝ k sourceCL := by
  apply contDiff_clm_apply_iff.mpr
  intro y
  change ContDiff ℝ k (fun p => source p y)
  poly_fam

def forcingCL (b : Backdrop) (u : Split) : Current →L[ℝ] V 4 :=
  sourceCL (safeInv b.threshold u.I.Ω, u)

lemma forcingCD {p : Backdrop × Split} (h : 0 < p.1.threshold) :
    ContDiffAt ℝ ∞ (fun x : Backdrop × Split => forcingCL x.1 x.2) p :=
  sourceCD.contDiffAt.comp p
    ((cd_safeInv (x := p) (r := fun x => x.1.threshold) (Ω := fun x => x.2.I.Ω)
      (by poly_fam) (by poly_fam) h).prodMk contDiffAt_snd)

def terms (s : Scene) (z : V 4) : Current →L[ℝ] V 4 :=
  forcingCL (s.c.base z) (s.u z)

namespace Ready
variable (hs : s.Ready n)
include hs

lemma forceCL_reg {u : V 4 → Split} (hu : Reg (n+1) u) :
    Reg n (fun z => forcingCL (s.c.base z) (u z)) :=
  ((hs.base.prod hu).mono le_self_add).mapAt
    (φ := fun p => forcingCL p.1 p.2) fun _ hz =>
      (forcingCD (hs.regular hz).threshold).of_le n_inf

lemma terms_reg : Reg n s.terms := hs.forceCL_reg hs.u_reg

lemma forced_reg : Reg n s.forced :=
  (hs.terms_reg.prod hs.Y_reg).map (contDiff_fst.clm_apply contDiff_snd)

lemma baseForced_reg : Reg n s.baseForced :=
  ((hs.forceCL_reg hs.bg_reg).prod (hs.aux_reg.mono le_self_add)).map
    (contDiff_fst.clm_apply contDiff_snd)

lemma Q_reg [MaxwellAPI] : Reg n s.Q := by
  rw [funext s.Q_eq]
  have hr := (hs.omitR_reg.lin (plin% Res.G))
  have hm := ((hs.cof_reg.mono le_self_add).prod (hs.omitR_reg.lin (plin% Res.H))).mapAt
    (φ := fun p => extractBoth p.1 p.2) (fun _ hz =>
      cd_extractBoth contDiffAt_fst contDiffAt_snd (hs.frame hz))
  exact hr.prod (hm.prod (hs.forced_reg.sub hs.baseForced_reg))

lemma low_diff (hz : z ∈ sheet) : DifferentiableAt ℝ s.l z :=
  ((hs.mono (Nat.zero_le _)).low.cd hz).differentiableAt (by decide)

lemma high_diff (hz : z ∈ sheet) : DifferentiableAt ℝ s.h z :=
  ((hs.mono (Nat.zero_le _)).high.cd hz).differentiableAt (by decide)

end Ready

/-! ## Restoring omitted temporal derivatives -/

def state (s : Scene) (z : V 4) : State := ((s.l z).spatial, (s.h z).spatial)
def temp (s : Scene) (z : V 4) : State := ((s.dl z 0).spatial, (s.dh z 0).spatial)

private def principalD (w : State) : SplitD :=
  (CEFE.join w.1.I 0, (w.1.U, 0), CEFE.join 0 (-w.2.b), (w.2.a, 0))

private def principal (e : Frm (V 4)) (d : SplitD) : Res :=
  (d.dI, d.dU, d.db, hWedge e d.da)

private lemma res_add (w : Split) (d₁ d₂ : SplitD) (Y : Current) :
    w.res (d₁ + d₂) Y = principal w.e d₁ + w.res d₂ Y := by
  have h : Lin (hWedge w.e) := plin% (hWedge w.e)
  refine Prod.ext (add_assoc ..) (Prod.ext (add_assoc ..) (Prod.ext (add_assoc ..) ?_))
  change hWedge _ (d₁.da + d₂.da + _) - _ =
    hWedge _ d₁.da + (hWedge _ (d₂.da + _) - _)
  rw [add_assoc, h.map_add, add_sub_assoc]

private lemma temporalD (a : Low) (b : HighFields) :
    ofPartials (CEFE.join (fieldSplit a b) 0) = principalD (a.spatial, b.spatial) := by
  vring

private lemma join_add {X : Type} [AddZeroClass X] (f : Frm X) :
    f = CEFE.join (f 0) 0 + CEFE.join 0 (tail f) := by
  funext i
  fin_cases i
  · exact (add_zero _).symm
  all_goals exact (zero_add _).symm

private lemma pd_both
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {u : V 4 → X} {v : V 4 → Y} {f : X × Y → Z} (h : Lin f)
    (du : DifferentiableAt ℝ u z) (dv : DifferentiableAt ℝ v z) (i) :
    pd i (fun z => f (u z, v z)) z = f (pd i u z, pd i v z) := by
  rw [← pd_prodMk du dv]
  exact pd_clm_comp h.cl (du.prodMk dv)

namespace Ready
variable (hs : s.Ready n)
include hs

omit hs in
private lemma lin_state : Lin (fun p : Low × HighFields => (p.1.spatial, p.2.spatial)) :=
  plin% (fun p : Low × HighFields => (p.1.spatial, p.2.spatial))

lemma state_reg : Reg (n+1) s.state := (hs.low.prod hs.high).lin lin_state

lemma temp_reg : Reg n s.temp :=
  ((hs.dl_reg.lin (lin_eval 0)).prod (hs.dh_reg.lin (lin_eval 0))).lin lin_state

lemma pd_state (hz : z ∈ sheet) : pd 0 s.state z = s.temp z :=
  pd_both lin_state (hs.low_diff hz) (hs.high_diff hz) 0

private lemma restoreD (hz : z ∈ sheet) :
    splitD s.u z = principalD (s.temp z) + s.omitD z := by
  let bg y := (s.c.bg y).toSplit
  let L (p : Low × HighFields) := fieldSplit p.1 p.2
  have hL : Lin L := plin% (fun p : Low × HighFields => fieldSplit p.1 p.2)
  let p i := L (s.dl z i, s.dh z i)
  have e : parts s.u z = parts bg z + p := by
    have hx : DifferentiableAt ℝ bg z :=
      ((hs.mono (Nat.zero_le _)).bg_reg.cd hz).differentiableAt (by decide)
    have hy : DifferentiableAt ℝ (fun y => L (s.l y, s.h y)) z :=
      hL.cl.differentiableAt.comp z ((hs.low_diff hz).prodMk (hs.high_diff hz))
    exact funext fun i => (pd_add hx hy).trans
      (congrArg _ (pd_both hL (hs.low_diff hz) (hs.high_diff hz) i))
  have ha : Lin ofPartials := plin% ofPartials
  rw [splitD, e, join_add p, ha.map_add, ha.map_add, add_left_comm]
  have tempEq : ofPartials (CEFE.join (p 0) 0) = principalD (s.temp z) :=
    temporalD (s.dl z 0) (s.dh z 0)
  have pe : ofPartials (CEFE.join 0 (tail p)) =
      partialIncr (tail (s.dl z)) (tail (s.dh z)) := rfl
  have bgEq : ofPartials (parts bg z) = s.c.bgD z := rfl
  rw [tempEq, pe, bgEq, omitD]

end Ready

/-- The charges in `P`, `Q` omitted the temporal derivatives of increments.
They were precisely chosen so these derivatives plug back in as follows. -/
structure Fixes (m : Mat 4 4) (v : Res) (w : State) (p : Out₁) (q : Out₀) : Prop where
  E0 : v.E 0 = w.1.I + p.E 0
  Es : tail v.E = tail p.E
  Fm : v.F.1 = w.1.U + p.F.1
  Fs : v.F.2 = p.F.2
  Gt : tail v.G = -w.2.b + tail q.G
  G0 : v.G 0 = q.G 0
  He : extract m v.H = w.2.a + q.ea
  H0 : v.H 0 = q.hp

private lemma hw_time_zero (e : Frm (V 4)) (a : MaxA) :
    hWedge e (a, 0) 0 = 0 := by vring

private lemma tail_join {X : Type} (x : X) (y : Sp3 X) : tail (CEFE.join x y) = y := by
  funext i; fin_cases i <;> rfl

private lemma tail_add {X : Type} [Add X] (f g : Frm X) :
    tail (f + g) = tail f + tail g := rfl

lemma Ready.fixes [MaxwellAPI] (hs : s.Ready n) (hz : z ∈ sheet) :
    Fixes (s.u z).cof (s.residue z) (s.temp z) (s.P z) (s.Q z) := by
  have e : s.residue z = principal (s.u z).e (principalD (s.temp z)) + s.omitR z := by
    rw [residue, resAt, hs.restoreD hz, res_add]; rfl
  rw [e, P_eq, Q_eq]
  have hf := hs.frame hz
  generalize s.temp z = w, s.u z = u, s.omitR z = v at *
  constructor
  · rfl
  · change tail (CEFE.join w.1.I 0 + v.E) = tail v.E
    rw [tail_add, tail_join, zero_add]
  · rfl
  · exact zero_add _
  · change tail (CEFE.join 0 (-w.2.b) + v.G) = -w.2.b + tail v.G
    rw [tail_add, tail_join]
  · exact zero_add _
  · change extract u.cof (hWedge (colegs u.cof) (w.2.a, 0) + v.H) =
      w.2.a + extract u.cof v.H
    rw [(lin_extract _).map_add, extract_dt hf]
  · change hWedge u.e (w.2.a, 0) 0 + v.H 0 = v.H 0
    rw [hw_time_zero, zero_add]

/-! ## Restoring conservation -/

namespace Ready

variable (hs : s.Ready n)
include hs

lemma symmetric (hz : z ∈ sheet) :
    asymSource (s.u z).e (s.Y z) = 0 :=
  hs.law.symmetric (hs.frame hz) (q := s.ask z) (hs.regular hz).symmetric

lemma momentum (hz : z ∈ sheet) :
    s.Y z 0 = s.c.aux z 0 + (s.h z).momentum :=
  hs.law.momentum (hs.frame hz) (s.ask z)

lemma pot_temp (hz : z ∈ sheet) :
    pd 0 s.potential z = (s.temp z).1.potential :=
  pd_clm_comp (Lin.cl (plin% Low.potential)) (hs.low_diff hz)

lemma ask_eq (hz : z ∈ sheet) :
    s.ask z = ((s.c.base z).B, tail (parts s.potential z), s.Y z 0) :=
  Prod.ext rfl (Prod.ext
    (funext fun _ => (pd_clm_comp (Lin.cl (plin% Low.potential)) (hs.low_diff hz)).symm)
    (hs.momentum hz).symm)

end Ready

end Scene

section
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma divergenceParts {f : V 4 → Frm X} (d : DifferentiableAt ℝ f z) :
    d₃ (parts f z) = ∑ i, pd i (fun y => f y i) z := by
  simp_rw [show ∀ i, pd i (fun y => f y i) z = parts f z i i
    from fun i => pd_clm_comp (ContinuousLinearMap.proj i) d]
  rw [Fin.sum_univ_four]
  rfl
end

namespace Scene
variable {s : Scene}

private lemma cons_add (i : Tcr) (a : Frm TAlg) (y : Current) (c : ℝ) (d : V 4) :
    consError i a y c d = d + consError i a y c 0 := by
  rw [consError, consError, zero_add, add_assoc]

namespace Ready

variable (hs : s.Ready 1)
include hs

private lemma flux_dt (hz : z ∈ sheet) :
    pd 0 (fun y => (s.P y).flux 0) z = (s.temp z).2.momentum := by
  let M := Lin.cl (plin% HighFields.momentum)
  let f y := (s.P y).flux 0
  have hf : DifferentiableAt ℝ f z :=
    ((hs.P_reg.lin (plin% (fun p : Out₁ => p.flux 0))).cd hz).differentiableAt (by decide)
  have e : f =ᶠ[𝓝[sheet] z] (fun y => M (s.h y)) := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    change s.Y y 0 - s.c.aux y 0 = (s.h y).momentum
    rw [hs.momentum hy, add_sub_cancel_left]
  exact (congrFun (parts_congr_sheet hz hf (M.differentiableAt.comp
    _ (hs.high_diff hz)) e) 0).trans (pd_clm_comp M (hs.high_diff hz))

private lemma divergence (hz : z ∈ sheet) :
    d₃ (parts s.Y z) = d₃ (parts s.c.aux z) +
      ((s.temp z).2.momentum +
        ∑ i : Fin 3, pd i.succ (fun y => tail (s.P y).flux i) z) := by
  let f y := (s.P y).flux
  have hd : DifferentiableAt ℝ f z :=
    ((hs.P_reg.lin (plin% Out₁.flux)).cd hz).differentiableAt (by decide)
  have e : s.Y = fun y => s.c.aux y + f y :=
    funext fun _ => (add_sub_cancel ..).symm
  have pa : parts s.Y z = parts s.c.aux z + parts f z := by
    rw [e]
    exact funext fun _ => pd_add ((hs.aux_reg.cd hz).differentiableAt (by decide)) hd
  have lin : Lin (d₃ (α := V 4)) := plin% (d₃ (α := V 4))
  rw [pa, lin.map_add, divergenceParts hd, Fin.sum_univ_succ, ← hs.flux_dt hz]
  rfl

theorem lives
    (pot : ∀ z ∈ sheet, (s.temp z).1.potential = (s.P z).potential)
    (mom : ∀ z ∈ sheet, (s.temp z).2.momentum =
      -(s.Q z).force - ∑ i : Fin 3, pd i.succ (fun y => tail (s.P y).flux i) z) :
    s.Lives where
  pot hz := (hs.pot_temp hz).trans (pot _ hz)
  cons {z} hz := by
    rw [cons_add, hs.divergence hz, mom z hz, sub_add_cancel]
    have bi := (hs.effective hz).conservation
    rw [cons_add] at bi
    have A : (s.c.bg z).toSplit.A = (s.c.bg z).A := by
      generalize s.c.bg z = x
      vring
    rw [← A] at bi
    change _ + -(s.forced z - s.baseForced z) + s.forced z = 0
    rw [neg_sub, add_assoc, sub_add_cancel]
    exact bi

end Ready

/-! ## Principal symbol and wave operator

The second-order equation used for propagation of absence has wave principal symbol
after multiplication by `factor`. Polarize to read this on second derivatives.
-/

section

private lemma polar
    (A B : V 4 → V 4 → V 4)
    (lA : ∀ x, Lin (A x)) (rA : ∀ y, Lin (fun x => A x y))
    (lB : ∀ x, Lin (B x)) (rB : ∀ y, Lin (fun x => B x y))
    (e : ∀ x, A x x = B x x) (x y) :
    A x y + A y x = B x y + B y x := by
  have h := e (x+y)
  rw [(rA _).map_add, (rB _).map_add,
    (lA _).map_add, (lA _).map_add, (lB _).map_add, (lB _).map_add, e, e] at h
  rw [← add_assoc, ← add_assoc _ (B y x)] at h
  have h' := add_right_cancel h
  rw [add_assoc, add_assoc] at h'
  exact add_left_cancel h'

private lemma contract4_single (f : Current) (i : Fin 4) :
    contract4 (Pi.single i 1) f = f i := by
  unfold contract4
  rw [show sum4 (α := V 4) = (fun f => ∑ j, f j)
    from funext fun _ => (Fin.sum_univ_four _).symm]
  simp [Pi.single_apply]

private lemma bil_single (g : Mat 4 4) (i j) :
    bil g (Pi.single i 1) (Pi.single j 1) = g i j := by
  simp [bil]

private lemma polar_right
    (J : Frm (V 4) →L[ℝ] Current) (T : V 4 →L[ℝ] V 4) (G : Mat 4 4)
    (h : ∀ k w, T (contract4 k (J (long4 k w))) = bil G k k • w)
    (w : V 4) (i j) :
    T (J (long4 (Pi.single j 1) w) i) + T (J (long4 (Pi.single i 1) w) j) =
      G i j • w + G j i • w := by
  have a (x : V 4) : Lin (fun y => T (contract4 x (J (long4 y w)))) :=
    Lin.comp T.isLinear (Lin.comp (plin% (contract4 (E := V 4) x))
      (Lin.comp J.isLinear (plin% (fun y => long4 y w))))
  have b (y : V 4) : Lin (fun x => T (contract4 x (J (long4 y w)))) :=
    Lin.comp T.isLinear (plin% (fun x => contract4 x (J (long4 y w))))
  have e := polar (fun x y => T (contract4 x (J (long4 y w))))
    (fun x y => bil G x y • w) a b
    (fun x => plin% (fun y => bil G x y • w))
    (fun y => plin% (fun x => bil G x y • w))
    (fun _ => h _ _) (Pi.single i 1) (Pi.single j 1)
  rw [contract4_single, contract4_single, bil_single, bil_single] at e
  exact e

private lemma sum_symm (a b : Fin 4 → Fin 4 → V 4)
    (e : ∀ i j, a i j + a j i = b i j + b j i) :
    ∑ i, ∑ j, a i j = ∑ i, ∑ j, b i j := by
  apply smul_right_injective _ (by norm_num : (2:ℝ) ≠ 0)
  suffices p : ∑ i, ∑ j, (a i j + a j i) = ∑ i, ∑ j, (b i j + b j i) by
    simp only [Finset.sum_add_distrib] at p
    rw [← Finset.sum_comm (f := a), ← Finset.sum_comm (f := b)] at p
    simpa only [two_smul] using p
  simp only [e]

private lemma sum_long (q : Frm (V 4)) : ∑ j, long4 (Pi.single j 1) (q j) = q := by
  funext i
  simp [Finset.sum_apply, long4, Pi.single_apply]

private lemma wave_of_reduce
    (J : Frm (V 4) →L[ℝ] Current) (T : V 4 →L[ℝ] V 4) (G : Mat 4 4)
    (h : ∀ k w, T (contract4 k (J (long4 k w))) = bil G k k • w)
    {u : V 4 → V 4} (du : ContDiffAt ℝ 2 u z) :
    T (d₃ (fun i => J (pd i (parts u) z))) = wavePrincipal G u z := by
  have eq i : pd i (parts u) z = fun j => pd i (pd j u) z :=
    pd_pi (fun j => ((du.pd (m := 1) j (by decide)).differentiableAt (by decide)))
  have e i : pd i (parts u) z =
      ∑ j, long4 (Pi.single j 1) (pd i (pd j u) z) :=
    (eq i).trans (sum_long _).symm
  have eqSum (f : Frm (V 4)) : sum4 f = ∑ i, f i := (Fin.sum_univ_four _).symm
  simp only [d₃, eqSum, e, map_sum, Finset.sum_apply, wavePrincipal]
  apply sum_symm
  intro i j
  rw [pd_comm du j i]
  exact polar_right J T G h _ i j

end

/-! ## Absence of auxiliary source -/

section
variable (s)

def J (z : V 4) := s.r.principal (s.u z).cof
def T (z : V 4) := s.r.factor (s.u z).cof

def lowerWave (z : V 4) : Frm (V 4) →L[ℝ] V 4 :=
  -(s.T z).comp ((s.terms z).comp (s.J z) +
    ∑ i, (ContinuousLinearMap.proj i).comp (pd i s.J z))

lemma lowerWave_apply (w : Frm (V 4)) :
    s.lowerWave z w = -s.T z (s.terms z (s.J z w) + d₃ (fun i => pd i s.J z w)) := by
  rw [lowerWave, Fin.sum_univ_four]
  rfl

variable {s} (hs : s.Ready 1)
include hs

lemma J_cd (hz : z ∈ sheet) : ContDiffAt ℝ 1 s.J z :=
  ((hs.law.cd_principal _ (hs.frame hz)).of_le (by decide)).comp
    (n := 1) (f := fun y => (s.u y).cof) _ ((hs.cof_reg.cd hz).of_le (by decide))

lemma lowerWave_cont (hz : z ∈ sheet) : ContinuousAt s.lowerWave z := by
  have hT : ContinuousAt s.T z :=
    (hs.law.cd_factor _ (hs.frame hz)).continuousAt.comp
      (f := fun y => (s.u y).cof) (hs.cof_reg.cd hz).continuousAt
  have hJ := J_cd hs hz
  have hS : ContinuousAt
      (fun y => ∑ i, (ContinuousLinearMap.proj i).comp (pd i s.J y)) z := by
    apply tendsto_finsetSum
    exact fun i _ => continuousAt_const.clm_comp (hJ.pd (m := 0) i (by decide)).continuousAt
  exact (hT.clm_comp (((hs.terms_reg.cd hz).continuousAt.clm_comp
    hJ.continuousAt).add hS)).neg

variable (hl : s.Lives)
include hl

private lemma absent (hz : z ∈ sheet) (h : (s.c.base z).B = 0) :
    s.Y z = s.J z (parts s.potential z) := by
  have eq := hs.ask_eq hz
  rw [h] at eq
  have reply : (pd 0 s.potential z, s.Y z) =
      s.r.resp (s.u z).cof (0, tail (parts s.potential z), s.Y z 0) := by
    rw [hl.pot hz, ← eq]; rfl
  have a := hs.law.absent (hs.frame hz) (s.Y z 0) (tail (parts s.potential z))
  rw [← reply] at a
  have e : CEFE.join (pd 0 s.potential z) (tail (parts s.potential z)) =
      parts s.potential z := by
    funext i; fin_cases i <;> rfl
  exact a.trans (congrArg (s.J z) e)

private lemma wave (hz : z ∈ sheet)
    (h : (fun y => (s.c.base y).B) =ᶠ[𝓝 z] 0) :
    wavePrincipal (s.g z)⁻¹ s.potential z = s.lowerWave z (parts s.potential z) := by
  let w := parts s.potential
  let a i := pd i s.J z (w z)
  let b i := s.J z (pd i w z)
  have e : s.Y =ᶠ[𝓝[sheet] z] (fun y => s.J y (w y)) := by
    filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds] with y hy h
    exact absent hs hl hy h
  have du : ContDiffAt ℝ 2 s.potential z := hs.pot_reg.cd hz
  have dw : DifferentiableAt ℝ w z := (cd_parts (k := 1) du).differentiableAt (by decide)
  have dj := (J_cd hs hz).differentiableAt (by decide)
  have dy : parts s.Y z = a + b :=
    (parts_congr_sheet hz ((hs.Y_reg.cd hz).differentiableAt (by decide))
      (dj.clm_apply dw) e).trans (funext fun _ => pd_clm_apply dj dw)
  have lin : Lin (d₃ (α := V 4)) := plin% (d₃ (α := V 4))
  have cs := hl.cons hz
  rw [cons_add] at cs
  change d₃ (parts s.Y z) + s.terms z (s.Y z) = 0 at cs
  rw [dy, lin.map_add, e.self_of_nhdsWithin hz] at cs
  have eb : d₃ b = -(s.terms z (s.J z (w z)) + d₃ a) := eq_neg_of_add_eq_zero_left <| by
    rw [← add_assoc, add_comm _ (d₃ a), ← add_assoc]; exact cs
  have ew : s.T z (d₃ b) = wavePrincipal (s.g z)⁻¹ s.potential z :=
    wave_of_reduce _ _ _ (hs.law.reduce (hs.frame hz)) du
  rw [← ew, eb, map_neg, lowerWave_apply]

private lemma bot_jet {b : Slab.Bottom} (hi : s.Starts b) (x)
    (hm : b.mom x = 0) (ha : (s.c.base (tx 0 x)).B = 0) :
    s.potential (tx 0 x) = 0 ∧ grad s.potential (tx 0 x) = 0 := by
  refine ⟨hi.pot _, ?_⟩
  have hx : tx 0 x ∈ sheet := Set.left_mem_Icc.mpr zero_le_one
  have et : tail (parts s.potential (tx 0 x)) = 0 := by
    funext i
    have e := pd_tx_right ((hs.pot_reg.cd hx).differentiableAt (by decide)) i
    rw [funext hi.pot] at e
    exact e.symm.trans (by simp [pd])
  have zero : s.ask (tx 0 x) = 0 := by
    rw [hs.ask_eq hx, et, ha, hi.mom _, hm]
    rfl
  have e0 : pd 0 s.potential (tx 0 x) = 0 := by
    rw [hl.pot hx, reply, zero, (hs.law.lin _).zero]; rfl
  exact funext <| Fin.cases e0 (congrFun et)

end

/-- Fit and closeness to effective fields, including compatibility at the bottom. -/
structure Aligned (s : Scene) (f : Slab) (δ : ℝ) (b : Slab.Bottom) : Prop where
  slab : f.Good 1 δ
  fit : s.c.Fits f δ s.c.long
  init : f.Initial b 1
  start : s.Starts b
  dist {z : V 4} : z ∈ sheet → dist (f.g z) (s.g z) < δ
  omega {z : V 4} : z ∈ sheet → |f.Ω z - (s.u z).I.Ω| ≤ δ / 2

namespace Aligned
variable {f : Slab} {δ : ℝ} {b : Slab.Bottom}
    (h : s.Aligned f δ b) (hs : s.Ready 1)
include h hs

theorem depends :
    PDE.Depends s.g f.guard {z | z 0 = 0} := by
  refine PDE.Depends.compact h.slab.compact 0 fun p hp => ?_
  have hz : p ∈ sheet := h.slab.sub hp
  rcases hz.1.eq_or_lt with e | t
  · exact .inr e.symm
  · exact .inl (.inl ⟨t, h.slab.step s.g hp t (sliced (hs.frame hz)) (h.dist hz)⟩)

variable [PDE.FinitePropagation] (hl : s.Lives)
include hl

theorem support (hz : z ∈ f.guard) : s.Y z = 0 := by
  have he := h.fit.safe hz
  rw [absent hs hl (h.slab.sub hz) he.self_of_nhds]
  suffices p : s.potential z = 0 ∧ grad s.potential z = 0 by
    rw [show parts s.potential z = 0 from p.2, map_zero]
  refine PDE.Depends.zero (c := fun y => ‖s.lowerWave y‖) (h.depends hs)
    (fun _ hy => (hs.g_reg.cd (h.slab.sub hy)).of_le (by decide))
    (fun _ hy => sliced (hs.frame (h.slab.sub hy)))
    (fun _ hy => hs.pot_reg.cd (h.slab.sub hy))
    (fun _ hy => (lowerWave_cont hs (h.slab.sub hy)).norm.continuousWithinAt) ?_ ?_ z hz
  · intro y hy
    rw [wave hs hl (h.slab.sub hy) (h.fit.safe hy)]
    exact ((s.lowerWave y).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (le_max_right ..) (norm_nonneg _))
  · rintro y ⟨hy, e : y 0 = 0⟩
    rw [← tx_sp y, e] at hy ⊢
    exact bot_jet hs hl h.start _ (h.init.zero hy).self_of_nhds (h.fit.safe hy).self_of_nhds

theorem low (hz : z ∈ sheet) (w : |(s.u z).I.Ω| < (s.c.base z).threshold) :
    s.Y z = 0 := by
  rw [h.fit.threshold] at w
  have a : |f.Ω z| ≤ δ := calc
    _ ≤ |f.Ω z - (s.u z).I.Ω| + |(s.u z).I.Ω| := by
      simpa using abs_add_le (f.Ω z - (s.u z).I.Ω) (s.u z).I.Ω
    _ ≤ _ := (add_le_add (h.omega hz) w.le).trans (add_halves δ).le
  rw [← tx_sp z] at a ⊢
  obtain ⟨n, hn⟩ := h.slab.low hz a
  exact (hs.Y_reg.per _ _ n).symm.trans (h.support hs hl hn)

theorem src (hz : z ∈ sheet) : srcErrAt (s.u z).I (s.u z).A s.Y z (s.trace z) = 0 := by
  rw [srcErrAt, srcErr, Split.legs_A]
  refine Prod.ext (hs.symmetric hz) (Prod.ext (sub_eq_zero.mpr ?_) (hl.cons hz))
  rw [trace, traceTerm]
  rcases lt_or_ge |(s.u z).I.Ω| (s.c.base z).threshold with w | w
  · rw [h.low hs hl hz w, (Lin.zero (plin% (traceSource (s.u z).e))), mul_zero, mul_zero]
  · have t := (hs.regular hz).threshold
    rw [safeInv_ok t w, mul_inv_cancel_left₀ (abs_pos.mp (t.trans_le w))]

end Aligned

end Scene

/-! ## The subsidiary system -/

section
variable {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]

/-- Charge evolution principal operator with constant coefficients `A i`,
applied to the flux. -/
def rhs (A : Fin 3 → X → Y) (f : V 3 → X) (x : V 3) :=
  ∑ i, A i (pd i f x)

end

section

def alongE (i : Fin 3) : Tcr → Sp3 Tcr := long3 (Pi.single i 1)
def alongF (i : Fin 3) : Sp3 TAlg → Sp3 TAlg := cross3 (Pi.single i 1)
def alongD {X : Type} [Neg X] (i : Fin 3) (u : Sp3 X) := -u i

def ze (r : Res) := tail r.E
def zf (r : Res) := r.F.2
def zg (r : Res) := r.G 0
def zh (r : Res) := r.H 0

def fe (r : Res) := r.E 0
def ff (r : Res) := r.F.1
def fg (r : Res) := tail r.G
def fh (r : Res) := tail r.H

abbrev Flux := Tcr × Sp3 TAlg × Sp3 LorAlg × Sp3 HP
def flux (r : Res) : Flux := (fe r, ff r, fg r, fh r)

lemma lin_ze : Lin ze := plin% ze
lemma lin_zf : Lin zf := plin% zf
lemma lin_zg : Lin zg := plin% zg
lemma lin_zh : Lin zh := plin% zh
lemma lin_fe : Lin fe := plin% fe
lemma lin_ff : Lin ff := plin% ff
lemma lin_fg : Lin fg := plin% fg
lemma lin_fh : Lin fh := plin% fh
lemma lin_flux : Lin flux := plin% flux

def principalRHS (r : V 3 → Res) (x : V 3) : ResSp :=
  (rhs alongE (fun y => fe (r y)) x, rhs alongF (fun y => ff (r y)) x,
    rhs alongD (fun y => fg (r y)) x, rhs alongD (fun y => fh (r y)) x)

private def select (r : DivRes) : ResSp :=
  (r.dE.1, -tail r.dF, r.dG, r.dH)

private lemma principal_id (p : Frm Res) :
    (p 0).spatial - (show ResSp from ((∑ i : Fin 3, alongE i (fe (p i.succ))),
      (∑ i : Fin 3, alongF i (ff (p i.succ))),
      (∑ i : Fin 3, alongD i (fg (p i.succ))),
      (∑ i : Fin 3, alongD i (fh (p i.succ)))))
      = select (divOf p) := by
  simp only [Fin.sum_univ_three]
  vring

private lemma rhs_slice {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    {r : V 4 → Res} {t : ℝ} {x : V 3} (d : DifferentiableAt ℝ r (tx t x))
    (A : Fin 3 → X → Y) {f : Res → X} (l : Lin f) :
    rhs A (fun y => f (cut r t y)) x =
      ∑ i : Fin 3, A i (f (parts r (tx t x) i.succ)) := by
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (A i) ((pd_tx_right (l.cl.differentiableAt.comp _ d) _).trans
    (pd_clm_comp l.cl d))

private lemma principal_slice {r : V 4 → Res} {t : ℝ} {x : V 3}
    (d : DifferentiableAt ℝ r (tx t x)) :
    (pd 0 r (tx t x)).spatial - principalRHS (cut r t) x =
      select (divRes r (tx t x)) := by
  rw [principalRHS, rhs_slice d _ lin_fe, rhs_slice d _ lin_ff,
    rhs_slice d _ lin_fg, rhs_slice d _ lin_fh]
  exact principal_id (parts r (tx t x))

private lemma charge_flux_inj : Function.Injective (fun r => (r.spatial, flux r)) := by
  let L (p : ResSp × Flux) : Res :=
    (CEFE.join p.2.1 p.1.1, (p.2.2.1, p.1.2.1),
      CEFE.join p.1.2.2.1 p.2.2.2.1, CEFE.join p.1.2.2.2 p.2.2.2.2)
  exact Function.LeftInverse.injective (g := L) fun w => by unfold L; vring

/-- Subsidiary estimates required on the residual slices. -/
def Charged (r : V 4 → Res) : Prop :=
  ∃ (p : Form ResSp) (q : Form Flux) (C : ℝ), ∀ t ∈ span,
    Paid p q C (fun x => (cut r t x).spatial) (fun x => flux (cut r t x))
      (principalRHS (cut r t))

namespace Scene

private def lowerRes (s : Scene) (z : V 4) : Res →L[ℝ] ResSp :=
  (Lin.cl (plin% select)).comp
    (((s.u z).divCL (splitD s.u z).da (s.Y z)).comp (ContinuousLinearMap.inl ..))

variable {s : Scene}

private lemma lowerRes_cont (hs : s.Ready 1) (hz : z ∈ sheet) :
    ContinuousAt s.lowerRes z := by
  have da := ((hs.u_reg.splitD (l := 1) (by decide)).lin (plin% SplitD.da))
  have h : ContinuousAt (fun y => (s.u y, (splitD s.u y).da, s.Y y)) z :=
    (hs.u_reg.cd hz).continuousAt.prodMk (((da.prod hs.Y_reg).cd hz).continuousAt)
  exact continuousAt_const.clm_comp
    ((((Split.cd_divCL 0).continuous.continuousAt).comp h).clm_comp continuousAt_const)

namespace Aligned

variable [DivAPI] [EvolutionAPI] {f : Slab} {δ : ℝ} {b : Slab.Bottom}
    (h : s.Aligned f δ b) (hs : s.Ready 1)
include h hs

lemma bot_cons (x) : (s.residue (tx 0 x)).spatial = 0 := by
  have du (y) : ContDiffAt ℝ 2 s.u (tx 0 y) :=
    hs.u_reg.cd (Set.left_mem_Icc.mpr zero_le_one)
  apply (res_sp_zero_iff (du x) _).mpr
  have e (y) : (raw s.u (tx 0 y)).spatial = rawSpAt b.sp y := by
    rw [raw_spatial ((du y).differentiableAt (by decide)), funext h.start.init]
  rw [funext e, h.start.mom]
  exact h.init.cons x

variable [PDE.FinitePropagation] (hl : s.Lives)
include hl

theorem zero (ests : Charged s.residue) (hz : z ∈ sheet) : s.residue z = 0 := by
  obtain ⟨p, q, C, hc⟩ := ests
  refine return_zero (Lin.cl (plin% Res.spatial)) lin_flux.cl charge_flux_inj
    hs.residue_reg (h.bot_cons hs)
    (B := s.lowerRes) (fun _ hy => (lowerRes_cont hs hy).continuousWithinAt)
    ?_ hc hz
  intro t ht x
  have hx : tx t x ∈ sheet := ht
  refine (principal_slice ((hs.residue_reg.cd hx).differentiableAt (by decide))).trans ?_
  unfold residue
  rw [DivAPI.div_split (hs.u_reg.cd hx)
    ((hs.Y_reg.cd hx).differentiableAt (by decide)) (s.trace (tx t x)), h.src hs hl hx]
  rfl

theorem exact_guard (ests : Charged s.residue) (hz : z ∈ f.guard) :
    resAt s.u z 0 = 0 := by
  rw [← h.support hs hl hz]
  exact h.zero hs hl ests (h.slab.sub hz)

theorem norm_guard (ests : Charged s.residue) (hz : z ∈ f.guard) :
    (s.u z).I.dot (s.u z).I = 0 := by
  refine EvolutionAPI.restore_norm (u := s.u) (Y := fun _ => 0)
    (h.depends hs) (fun _ hy => (hs.u_reg.cd (h.slab.sub hy)).of_le (by decide))
    (fun _ hy => hs.frame (h.slab.sub hy))
    (fun _ => h.exact_guard hs hl ests) ?_ _ hz
  rintro y ⟨-, e : y 0 = 0⟩
  rw [← tx_sp y, e]
  have i := congrArg SplitSp.I (h.start.init (sp y))
  change (s.u _).I = _ at i
  rw [i]
  exact h.init.norm _

end Aligned

end Scene

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.F.Post
