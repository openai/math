module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.RoofQual
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.StabRegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm.FloorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.ClipRad
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.WiringGauge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.StabPBInfill
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
import Mathlib.Analysis.Convex.Measure
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stabilization and transpose: implementation

For III.G1 of *Radiation and prescribed singular sets...*.
The interface is `FloorAPI`. The proof falls into four parts:

1. Slab flux pairing of comparison waves (`green`).
2. Implementation within the core evolution engine (`green_seam`).
3. Forward stabilization (`play_zero`, `tune_zero`).
4. Backward stabilization (`back_zero`).

## Slab flux pairing

Here we integrate
uncurried fields on the time-space period (`tile`), with `cube` the centered
closed spatial cube. Classical fields on the slab always have two-sided jets.

* `Reg`, `int_div`, `int_ibp`: divergence theorem with spatial periodicity,
  and IBP for reciprocal endpoint twists.
* `div_flux`: pointwise local current giving the transpose; bilinear (not
  sesquilinear). We first form the principal momentum `a ∂u`.
* `int_act_flip`: the displacement sensor transpose. On the period slab,
  feedback acts exactly as a finite sum of rank-one operators.
* `green`: the full pairing identity. The seam term `charge` in Cauchy
  data is computed below it. This will give a transpose relation directly
  usable with classical solutions and their Cauchy data, without negative
  order estimates. Orientation: u forward, v backward, each solved using
  its own *increasing* slab time; thus we pair u(t) with v(P−t).
* We collect related facts about FIR feedback and integrals on the tile:
  regularity even through seams, the agreement of our complex channel
  formula with the half-window sensing convention of the real
  evolution engine, and L² prices for readings.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm

set_option autoImplicit false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Ha Ground WJ MeasureTheory _root_.Set

open scoped _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
open scoped FastInstances.Normed
open scoped _root_.ContDiff ENat

sb_fix_matrix

namespace Floor
open Stab.Laser

abbrev tile (P : ℝ) := txProd (Icc 0 P) cube

variable {P : ℝ}

/-! ### Regularity and slab integration -/

theorem compact : IsCompact (tile P) :=
  isCompact_txProd isCompact_Icc (isCompact_closedBall _ _)

theorem meas : MeasurableSet (tile P) :=
  compact.measurableSet

section
variable {k l : ℕ∞ω} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : V 4 → E} {h : V 4 → F}

/-- Regular on a closed slab (two-sided). -/
structure Reg (P : ℝ) (k : ℕ∞ω) (f : V 4 → E) : Prop where
  cd : ∀ {x}, x 0 ∈ Icc 0 P → ContDiffAt ℝ k f x
  per : PDE.PerOn (Ioo 0 P) f

namespace Reg

theorem of_le (hf : Reg P k f) (hk : l ≤ k) : Reg P l f :=
  ⟨fun hx => (hf.cd hx).of_le hk, hf.per⟩

theorem int (hf : Reg P k f) : IntegrableOn f (tile P) :=
  ContinuousOn.integrableOn_compact compact fun _ hz =>
    (hf.cd hz.1).continuousAt.continuousWithinAt

theorem diff (hf : Reg P k f) (hk : k ≠ 0) {x} (hx : x 0 ∈ Icc 0 P) :
    DifferentiableAt ℝ f x :=
  (hf.cd hx).differentiableAt hk

theorem prod (hf : Reg P k f) (hh : Reg P k h) :
    Reg P k (fun z => (f z, h z)) :=
  ⟨fun hx => (hf.cd hx).prodMk (hh.cd hx), hf.per.comp₂ hh.per Prod.mk⟩

theorem comp {G : E → F} (hf : Reg P k f) (hG : ContDiff ℝ k G) :
    Reg P k (fun z => G (f z)) :=
  ⟨fun hx => hG.contDiffAt.comp _ (hf.cd hx), hf.per.comp G⟩

protected theorem sub (hf : Reg P k f) (hg : Reg P k g) :
    Reg P k (fun z => f z - g z) :=
  ⟨fun hx => (hf.cd hx).sub (hg.cd hx), hf.per.sub hg.per⟩

theorem pd_reg (hf : Reg P (k + 1) f) (i) : Reg P k (pd i f) :=
  ⟨fun hx => (hf.cd hx).pd i le_rfl, hf.per.pd isOpen_Ioo i⟩

theorem of_profile {k : ℕ∞} {u : Ground E} (hu : Profile k u) : Reg P k u.uncurry where
  cd _ := hu.cd.contDiffAt
  per := by
    intro t _ x n
    simp only [PDE.slice, uncurry_tx]
    exact hu.per _ _ _

theorem cd_space (hf : Reg P k f) {t} (ht : t ∈ Icc 0 P) :
    ContDiff ℝ k (fun x => f (tx t x)) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (hf.cd (x := tx t x) (by simpa)).comp _ (contDiff_const.tx contDiff_id).contDiffAt

variable [CompleteSpace E]

theorem int_dt (hf : Reg P 1 f) (hP : 0 ≤ P) :
    (∫ z in tile P, pd 0 f z) =
      (∫ x in cube, f (tx P x)) - ∫ x in cube, f (tx 0 x) := by
  have hd : Reg P 0 (pd 0 f) := hf.pd_reg _
  have hi (t) (ht : t ∈ Icc 0 P) : IntegrableOn (fun x => f (tx t x)) cube :=
    (hf.cd_space ht).continuous.continuousOn.integrableOn_compact (isCompact_closedBall ..)
  rw [integral_txProd hd.int, integral_integral_swap,
      ← integral_sub (hi P ⟨hP, le_rfl⟩) (hi 0 ⟨le_rfl, hP⟩)]
  · refine integral_congr_ae (.of_forall fun y => ?_)
    dsimp only
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hP]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => f (tx t y)) ?_ ?_
    · rw [uIcc_of_le hP]
      exact fun t ht => hasDerivAt_tx_left (hf.diff one_ne_zero (by simpa))
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hP]
      exact fun t ht => ((hd.cd (x := tx t y) (by simpa)).continuousAt.comp
        (f := fun t => tx t y) (continuous_id.tx continuous_const).continuousAt).continuousWithinAt
  · exact (measure_txProd _ _).integrable_comp_of_integrable hd.int

omit [CompleteSpace E] in
theorem int_dx (hf : Reg P 1 f) (i : Fin 3) :
    (∫ z in tile P, pd i.succ f z) = 0 := by
  rw [integral_txProd (hf.pd_reg (k := 0) _).int, integral_Icc_eq_integral_Ioo]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro t ht
  have ht' := Ioo_subset_Icc_self ht
  have hp : Micro.TPer (fun x => f (tx t x)) := hf.per t ht
  rw [← hp.integral_pd (hf.cd_space ht') i, ← (hp.pd i).integral_closedBall 0]
  exact integral_congr_ae (.of_forall fun y =>
    (pd_tx_right (hf.diff one_ne_zero (by simpa)) i).symm)

theorem int_pd_zero (hf : Reg P 1 f) (hP : 0 ≤ P)
    (hb : ∀ x, f (tx P x) = f (tx 0 x)) (i) :
    (∫ z in tile P, pd i f z) = 0 := by
  cases i using Fin.cases with
  | zero => simp_rw [hf.int_dt hP, hb, sub_self]
  | succ i => exact hf.int_dx i

end Reg

theorem int_div [CompleteSpace E] {j : Fin 4 → V 4 → E}
    (hj : ∀ i, Reg P 1 (j i)) (hP : 0 ≤ P) :
    (∫ z in tile P, ∑ i, pd i (j i) z) =
      (∫ x in cube, j 0 (tx P x)) - ∫ x in cube, j 0 (tx 0 x) := by
  rw [integral_finsetSum _ (fun i _ => ((hj i).pd_reg (k := 0) i).int), Fin.sum_univ_succ,
    Finset.sum_eq_zero (fun i _ => (hj _).int_dx i), add_zero, (hj 0).int_dt hP]

end

variable {I : Type} [Fintype I] {k : ℕ∞ω} {u v : V 4 → I → ℂ}
  {x : V 4}

theorem Reg.bilin {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : V 4 → E} {g : V 4 → F}
    (hf : Reg P k f) (hg : Reg P k g) (B : E →L[ℝ] F →L[ℝ] G) :
    Reg P k (fun x => B (f x) (g x)) :=
  (hf.prod hg).comp ((B.contDiff.comp contDiff_fst).clm_apply contDiff_snd)

def dotL : (I → ℂ) →L[ℝ] (I → ℂ) →L[ℝ] ℂ :=
  bundle₂ dotProduct add_dotProduct (fun _ _ _ => smul_dotProduct ..)
    dotProduct_add (fun _ _ _ => dotProduct_smul ..)

theorem pd_dot (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) {i} :
    pd i (fun x => u x ⬝ᵥ v x) x = pd i u x ⬝ᵥ v x + u x ⬝ᵥ pd i v x :=
  pd_bilinear dotL hu hv

theorem Reg.dot (hu : Reg P k u) (hv : Reg P k v) :
    Reg P k (fun x => u x ⬝ᵥ v x) :=
  hu.bilin hv dotL

theorem int_ibp (hu : Reg P 1 u) (hv : Reg P 1 v) (hP : 0 ≤ P)
    (hb : ∀ x, u (tx P x) ⬝ᵥ v (tx P x) = u (tx 0 x) ⬝ᵥ v (tx 0 x)) (i) :
    (∫ x in tile P, u x ⬝ᵥ pd i v x) = -(∫ x in tile P, pd i u x ⬝ᵥ v x) := by
  rw [eq_neg_iff_add_eq_zero, add_comm, ← (hu.dot hv).int_pd_zero hP hb i,
    ← integral_add
      ((hu.pd_reg (k := 0) i).dot (hv.of_le (by decide))).int
      ((hu.of_le (by decide)).dot (hv.pd_reg (k := 0) i)).int]
  exact setIntegral_congr_fun meas fun x hx =>
    (pd_dot (hu.diff one_ne_zero hx.1) (hv.diff one_ne_zero hx.1)).symm

/-! ### Principal momentum and matrix action -/

def principal (i : Fin 4) :
    Mat 4 4 →L[ℝ] (Fin 4 → I → ℂ) →L[ℝ] (I → ℂ) :=
  bundle₂ (fun a v => ∑ j, a i j • v j)
    (by intros; simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib])
    (by intros; simp only [Matrix.smul_apply, smul_assoc, Finset.smul_sum])
    (by intros; simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib])
    (fun a r v => by simp only [Pi.smul_apply, smul_comm _ r, Finset.smul_sum])

theorem principal_apply (i) (a) (v : Fin 4 → I → ℂ) :
    principal i a v = ∑ j, a i j • v j := rfl

theorem principal_symm {a : Mat 4 4} (ha : a.IsSymm) (p q : Fin 4 → I → ℂ) :
    ∑ i, p i ⬝ᵥ principal i a q = ∑ i, q i ⬝ᵥ principal i a p := by
  simp_rw [principal_apply, dotProduct_sum, dotProduct_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ha.apply, dotProduct_comm]

def mv : Matrix I I ℝ →L[ℝ] (I → ℂ) →L[ℝ] (I → ℂ) :=
  bundle₂ (fun a v => a.map Complex.ofReal *ᵥ v)
    (by intros; rw [Matrix.map_add _ Complex.ofReal_add, Matrix.add_mulVec])
    (by intros; rw [Matrix.map_smul, Matrix.smul_mulVec]; simp)
    (fun _ _ _ => Matrix.mulVec_add ..)
    (fun _ _ _ => Matrix.mulVec_smul ..)

theorem mv_apply (a : Matrix I I ℝ) (v) : mv a v = a.map Complex.ofReal *ᵥ v := rfl

theorem mv_one [DecidableEq I] (v : I → ℂ) : mv 1 v = v := by
  rw [mv_apply, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.one_mulVec]

theorem mv_transpose (a : Matrix I I ℝ) (p q) :
    p ⬝ᵥ mv aᵀ q = q ⬝ᵥ mv a p := by
  rw [mv_apply, mv_apply, Matrix.transpose_map, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose, dotProduct_comm]

theorem Reg.grad_reg (hu : Reg P (k + 1) u) : Reg P k (grad u) where
  cd hx := contDiffAt_pi.mpr fun i => (hu.pd_reg i).cd hx
  per := PDE.PerOn.pi fun i => (hu.pd_reg i).per

def momentum (a : Ground (Mat 4 4)) (u : V 4 → I → ℂ) (i : Fin 4) (x : V 4) :=
  principal i (a.uncurry x) (grad u x)

theorem Reg.momentum {a} (hu : Reg P (k + 1) u) (ha : Reg P k a.uncurry) (i) :
    Reg P k (momentum a u i) :=
  ha.bilin hu.grad_reg (principal i)

theorem div_momentum {a : Ground (Mat 4 4)} (ha : DifferentiableAt ℝ a.uncurry x)
    (hu : ContDiffAt ℝ 2 u x) :
    ∑ i, pd i (momentum a u i) x = (∑ j, (divA a).uncurry x j • pd j u x) +
      boxJet (a.uncurry x) (hess u x) := by
  have hg := (j1_cd hu (m := 1) (by decide)).snd.differentiableAt one_ne_zero
  change DifferentiableAt ℝ (grad u) x at hg
  unfold momentum
  simp_rw [pd_bilinear _ ha hg, principal_apply, Finset.sum_add_distrib]
  rw [Finset.sum_comm, hess_grad hu]
  have hd j : (divA a).uncurry x j = ∑ i, pd i a.uncurry x i j := by
    rw [uncurry_apply, divA, tx_sp]
  simp_rw [hd, Finset.sum_smul]
  rfl

def drift (q : DivLC I) (u : V 4 → I → ℂ) (i : Fin 4) (x : V 4) :=
  mv (q.b.uncurry x i) (u x)

variable {q : DivLC I}

theorem Reg.drift (hu : Reg P k u) (hb : Reg P k q.b.uncurry) (i) :
    Reg P k (drift q u i) :=
  (hb.comp (contDiff_apply ..)).bilin hu mv

theorem div_drift (hb : DifferentiableAt ℝ q.b.uncurry x)
    (hu : DifferentiableAt ℝ u x) :
    ∑ i, pd i (drift q u i) x =
      mv (q.divB.uncurry x) (u x) + ∑ i, mv (q.b.uncurry x i) (pd i u x) := by
  have hd (i) : DifferentiableAt ℝ (fun x => q.b.uncurry x i) x :=
    differentiableAt_pi.mp hb i
  have he : q.divB.uncurry x = ∑ i, pd i q.b.uncurry x i := by
    rw [uncurry_apply, DivLC.divB, tx_sp]
  unfold drift
  simp_rw [pd_bilinear _ (hd _) hu, pd_apply hb,
    Finset.sum_add_distrib, he, map_sum, sum_apply]

section
variable [DecidableEq I]

def wave (q : DivLC I) : (V 4 → I → ℂ) → (V 4 → I → ℂ) :=
  wc (fun z => (q.lc.uncurry z).toComplex)

theorem wave_div (ha : DifferentiableAt ℝ q.a.uncurry x) (hu : ContDiffAt ℝ 2 u x) :
    wave q u x = -((∑ i, pd i (momentum q.a u i) x) +
      ((∑ i, mv (q.b.uncurry x i) (pd i u x)) + mv (q.c.uncurry x) (u x))) := by
  change -(boxJet (q.a.uncurry x) (hess u x) +
    ((∑ i, mv (q.b.uncurry x i + (divA q.a).uncurry x i • 1) (pd i u x)) +
     mv (q.c.uncurry x) (u x))) = _
  simp_rw [map_add, map_smul, add_apply, smul_apply,
    mv_one, Finset.sum_add_distrib, div_momentum ha hu]
  abel

end

/-! ### Divergence identity -/

def flux (q : DivLC I) (u v : V 4 → I → ℂ) (i : Fin 4) (x : V 4) : ℂ :=
  u x ⬝ᵥ momentum q.a v i x - v x ⬝ᵥ momentum q.a u i x - v x ⬝ᵥ drift q u i x

section
variable (hu : Reg P 2 u) (hv : Reg P 2 v)
  (ha : Reg P 1 q.a.uncurry) (hb : Reg P 1 q.b.uncurry)
include hu hv ha hb

theorem flux_reg (i) : Reg P 1 (flux q u v i) := by
  have du : Reg P 1 u := hu.of_le (by decide)
  have dv : Reg P 1 v := hv.of_le (by decide)
  exact ((du.dot (hv.momentum ha i)).sub (dv.dot (hu.momentum ha i))).sub
    (dv.dot (du.drift hb i))

theorem pd_flux (hx : x 0 ∈ Icc 0 P) (i) :
    pd i (flux q u v i) x =
      (pd i u x ⬝ᵥ momentum q.a v i x + u x ⬝ᵥ pd i (momentum q.a v i) x) -
      (pd i v x ⬝ᵥ momentum q.a u i x + v x ⬝ᵥ pd i (momentum q.a u i) x) -
      (pd i v x ⬝ᵥ drift q u i x + v x ⬝ᵥ pd i (drift q u i) x) := by
  have du : Reg P 1 u := hu.of_le (by decide)
  have dv : Reg P 1 v := hv.of_le (by decide)
  have r := hu.momentum ha i
  have s := hv.momentum ha i
  have t := du.drift hb i
  have D {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : V 4 → E} (h : Reg P 1 f) :
      DifferentiableAt ℝ f x := h.diff one_ne_zero hx
  unfold flux
  rw [pd_fun_sub (D ((du.dot s).sub (dv.dot r))) (D (dv.dot t)),
      pd_fun_sub (D (du.dot s)) (D (dv.dot r))]
  rw [pd_dot (D du) (D s), pd_dot (D dv) (D r), pd_dot (D dv) (D t)]

theorem div_flux [DecidableEq I] (hx : x 0 ∈ Icc 0 P) (hs : (q.a.uncurry x).IsSymm) :
    ∑ i, pd i (flux q u v i) x =
      v x ⬝ᵥ wave q u x - u x ⬝ᵥ wave q.adj v x := by
  have cross :
      ∑ i, pd i u x ⬝ᵥ momentum q.a v i x =
      ∑ i, pd i v x ⬝ᵥ momentum q.a u i x :=
    principal_symm hs (grad u x) (grad v x)
  simp_rw [pd_flux hu hv ha hb hx, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    cross, add_sub_add_left_eq_sub, ← dotProduct_sum,
    div_drift (hb.diff one_ne_zero hx) (hu.diff (by decide) hx)]
  rw [wave_div (ha.diff one_ne_zero hx) (hu.cd hx),
    wave_div (q := q.adj) (ha.diff one_ne_zero hx) (hv.cd hx)]
  have da : q.adj.a = q.a := rfl
  have db i : q.adj.b.uncurry x i = -(q.b.uncurry x i)ᵀ := rfl
  have dc : q.adj.c.uncurry x = (q.c.uncurry x - q.divB.uncurry x)ᵀ := rfl
  simp only [da, db, dc, dotProduct_neg, dotProduct_sum, dotProduct_add,
    map_neg, neg_apply, mv_transpose, map_sub, sub_apply, dotProduct_sub,
    Finset.sum_neg_distrib, drift]
  abel

end

/-! ### Reversal -/

theorem rev_mem {t} (ht : t ∈ Icc 0 P) : P - t ∈ Icc 0 P :=
  ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

theorem revT_mem (hx : x 0 ∈ Icc 0 P) : revT P x 0 ∈ Icc 0 P := by
  rw [revT, tx_zero]
  exact rev_mem hx

theorem maps_revT : MapsTo (revT P) (tile P) (tile P) :=
  fun _ hx => tx_mem_txProd.mpr ⟨rev_mem hx.1, hx.2⟩

theorem Reg.rev {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} (hf : Reg P k f) : Reg P k (f ∘ revT P) where
  cd hx := (hf.cd (revT_mem hx)).comp _ (contDiff_revT _).contDiffAt
  per := by
    intro t ht x m
    simp only [PDE.slice, Function.comp_apply, revT_tx]
    exact hf.per (P - t) ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩ _ _

section
variable [DecidableEq I]

theorem wave_eq : wave q u x =
    -(boxJet (q.lc.uncurry x).a (hess u x) +
      ((∑ i, mv ((q.lc.uncurry x).b i) (pd i u x)) +
        mv (q.lc.uncurry x).c (u x))) := rfl

theorem wave_rev (hq : q.Nice P 1) (hu : ContDiffAt ℝ 2 u (revT P x)) :
    wave q (u ∘ revT P) x = wave q.flip u (revT P x) := by
  have e : q.lc (-(P - x 0)) (sp x) = q.lc.uncurry x := by
    rw [neg_sub, hq.periodic_lc.sub_eq]; rfl
  have ha i j : (q.flip.lc.uncurry (revT P x)).a i j =
      (q.lc.uncurry x).a i j * (revSign i * revSign j) := by
    rw [revT, uncurry_tx, ← e, mul_comm]
    rfl
  have hb i : (q.flip.lc.uncurry (revT P x)).b i =
      revSign i • (q.lc.uncurry x).b i := by
    rw [revT, uncurry_tx, ← e]
    exact DivLC.flip_lc_b ((hq.profileA.cd.differentiable (by decide)) _) i
  have hc : (q.flip.lc.uncurry (revT P x)).c = (q.lc.uncurry x).c := by
    rw [revT, uncurry_tx, ← e]; rfl
  simp_rw [wave_eq, boxJet, ha, hb, hc, hess_revT _ _ hu, mul_smul,
    pd_revT _ (hu.differentiableAt (by decide)), map_smul, smul_apply]
  rfl

/-- Local part of Green's formula with both time faces retained. -/
theorem green_local (hq : q.Nice P 2)
    (hs : ∀ x, (q.a.uncurry x).IsSymm) (hP : 0 ≤ P)
    (hu : Reg P 2 u) (hv : Reg P 2 v) :
    (∫ x in tile P, v (revT P x) ⬝ᵥ wave q u x -
      u x ⬝ᵥ wave q.back v (revT P x)) =
      (∫ y in cube, flux q u (v ∘ revT P) 0 (tx P y)) -
        ∫ y in cube, flux q u (v ∘ revT P) 0 (tx 0 y) := by
  have nh : q.Nice P 1 := hq.of_le (by decide)
  have ha : Reg P 1 q.a.uncurry := Reg.of_profile nh.profileA
  have hb : Reg P 1 q.b.uncurry := Reg.of_profile nh.profileB
  rw [← int_div (flux_reg hu hv.rev ha hb) hP]
  refine setIntegral_congr_fun meas fun x hx => ?_
  rw [div_flux hu hv.rev ha hb hx.1 (hs _),
    wave_rev hq.adj (hv.cd (revT_mem hx.1))]
  rfl

end

protected theorem Reg.jet (hu : Reg P 2 u) :
    Reg P 0 (WJ.j2 u) where
  cd hx := j2_cd (hu.cd hx) (by decide)
  per := by
    have hgrad : Reg P 1 (grad u) := hu.grad_reg
    have hh : PDE.PerOn (Ioo 0 P) (hess u) :=
      PDE.PerOn.pi fun i => PDE.PerOn.pi fun j =>
        ((hu.pd_reg (k := 1) j).pd_reg (k := 0) i).per
    exact (hu.per.comp₂ hgrad.per Prod.mk).comp₂ hh Prod.mk

protected theorem Reg.wave [DecidableEq I] (hu : Reg P 2 u) (hq : q.Nice P 1) :
    Reg P 0 (wave q u) := by
  have hl : Reg P 0 q.lc.uncurry :=
    Reg.of_profile (k := 0) hq.profile_lc
  exact ((hl.comp (toComplexL (I := I)).contDiff).prod hu.jet).comp LC.resid_cd

/-! ### Pairing of feedback channels -/

open _root_.Filter
open scoped Topology

variable {d : FIR I} {l : ℕ∞}

def liftC : (I → ℝ) →L[ℝ] (I → ℂ) :=
  .pi fun i => Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)

/-- Near the slab the actuator uses only that slab's coefficients. -/
theorem act_loc (hd : d.Nice P l) (hP : 0 < P) (w : Ground (I → ℂ)) (n : ℤ)
    {x : V 4} (hx : x 0 ∈ Icc (n * P) (n * P + P)) :
    (d.act P w).uncurry =ᶠ[𝓝 x] fun y =>
      ∑ i ∈ Finset.range d.count, d.reading P w n i • liftC ((d.sender i).uncurry y) := by
  have term : ∀ᶠ t in 𝓝 (x 0), ∀ i ∈ Finset.range d.count,
      slabNo P t = n ∨ d.sender i t = 0 := by
    rw [eventually_all_finset]
    intro i _
    obtain ⟨pad, hp, hl⟩ := hd.late i
    rcases hx.2.eq_or_lt with h|h
    · have ht : x 0 ∈ first P (n + 1) := by
        rw [h, first, Int.cast_add, Int.cast_one, add_mul, one_mul]
        exact ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩
      exact (hl.eventually_zero_of_first hP hp ht).mono fun _ hz => Or.inr hz
    rcases hx.1.eq_or_lt with h'|h'
    · have ht : x 0 ∈ first P n := by
        rw [← h']
        exact ⟨le_rfl, le_add_of_nonneg_right (by positivity)⟩
      exact (hl.eventually_zero_of_first hP hp ht).mono fun _ hz => Or.inr hz
    · filter_upwards [Ioo_mem_nhds h' h] with t ht using
        Or.inl ((slabNo_eq_iff hP).mpr ⟨ht.1.le, ht.2⟩)
  filter_upwards [(continuous_apply 0).continuousAt.eventually term] with y hy
  rw [uncurry_apply, FIR.act]
  refine Finset.sum_congr rfl fun i hi => ?_
  change (_ : ℂ) • liftC (d.sender i (y 0) (sp y)) = (_ : ℂ) • liftC (d.sender i (y 0) (sp y))
  rcases hy i hi with hz|hz
  · rw [hz]
  · simp only [hz, Pi.zero_apply, map_zero, smul_zero]

theorem act_zero (hd : d.Nice P l) (hP : 0 < P) (w : Ground (I → ℂ))
    {x : V 4} (hx : x 0 ∈ Icc 0 P) :
    (d.act P w).uncurry x =
      ∑ i ∈ Finset.range d.count, d.reading P w 0 i • liftC ((d.sender i).uncurry x) :=
  (act_loc hd hP w 0 (x := x) (by simpa)).eq_of_nhds

theorem act_cd (hd : d.Nice P l) (hP : 0 < P) (w : Ground (I → ℂ))
    {x : V 4} (hs : ∀ i, ContDiffAt ℝ k (d.sender i).uncurry x) :
    ContDiffAt ℝ k (d.act P w).uncurry x := by
  apply ContDiffAt.congr_of_eventuallyEq _ (act_loc hd hP w (slabNo P (x 0))
    ⟨slabNo_le hP _, (lt_slabNo_add hP _).le⟩)
  apply ContDiffAt.sum
  intro i _
  have h := (liftC (I := I)).contDiff.contDiffAt.comp x (hs i)
  exact contDiffAt_const.smul (𝕜' := ℂ) h

theorem act_profile (hd : d.Nice P l) (hP : 0 < P) (w : Ground (I → ℂ)) :
    Profile l (d.act P w) where
  cd := contDiff_iff_contDiffAt.mpr fun _ => act_cd hd hP w fun i =>
    (hd.profileSender i).cd.contDiffAt
  per := by
    intro t x n
    unfold FIR.act
    exact Finset.sum_congr rfl fun i _ => by rw [(hd.profileSender i).per t x n]

theorem revT_revT (P : ℝ) (x) : revT P (revT P x) = x := by
  simp [revT]

theorem int_revT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} (hf : Reg P k f) (hP : 0 ≤ P) :
    (∫ z in tile P, f (revT P z)) = ∫ z in tile P, f z := by
  change (∫ z in tile P, (f ∘ revT P) z) = _
  rw [integral_txProd hf.rev.int, integral_txProd hf.int]
  simp_rw [Function.comp_apply, revT_tx, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hP]
  simpa only [sub_self, sub_zero] using
    (intervalIntegral.integral_comp_sub_left (a := 0) (b := P)
      (fun t => ∫ x in cube, f (tx t x)) P)

theorem sense_integrable (hd : d.Nice P l) {T} (hT : IsCompact T)
    {w : Ground (I → ℂ)} (hw : ContinuousOn w.uncurry (txProd T cube)) (i) :
    IntegrableOn (fun z => liftC ((d.sensor i).uncurry z) ⬝ᵥ w.uncurry z) (txProd T cube) :=
  ((dotL.continuous.comp (liftC.continuous.comp
    (hd.profileSensor i).cd.continuous)).continuousOn.clm_apply
    hw).integrableOn_compact (isCompact_txProd hT isCompact_cube)

theorem reading_zero (hd : d.Nice P 0) {w : Ground (I → ℂ)}
    (hw : ContinuousOn w.uncurry (tile P)) (i) :
    d.reading P w 0 i = ∫ z in tile P, liftC ((d.sensor i).uncurry z) ⬝ᵥ w.uncurry z := by
  rw [integral_txProd (sense_integrable hd isCompact_Icc hw i)]
  simp_rw [uncurry_tx, FIR.reading, Int.cast_zero, zero_mul, zero_add]
  rfl

theorem int_act (hd : d.Nice P 0) (hP : 0 < P) (w : Ground (I → ℂ))
    {v : Ground (I → ℂ)} (hv : Reg P 0 v.uncurry) :
    (∫ z in tile P, v.uncurry (revT P z) ⬝ᵥ (d.act P w).uncurry z) =
      ∑ i ∈ Finset.range d.count, d.reading P w 0 i * d.back.reading P v 0 i := by
  have hc : ContinuousOn v.uncurry (tile P) := fun _ hz =>
    (hv.cd hz.1).continuousAt.continuousWithinAt
  let F (i) (z) := v.uncurry (revT P z) ⬝ᵥ liftC ((d.sender i).uncurry z)
  have r i : Reg P 0 (F i) := hv.rev.dot
    ((Reg.of_profile (P := P) (hd.profileSender i)).comp (liftC (I := I)).contDiff)
  have eval i : (∫ z in tile P, F i z) = d.back.reading P v 0 i := by
    rw [← int_revT (r i) hP.le, reading_zero (hd.back hP) hc]
    apply setIntegral_congr_fun meas
    intro z _
    dsimp only [F]
    rw [revT_revT, dotProduct_comm, revT, uncurry_tx]
    rw [sub_eq_add_neg, add_comm, hd.periodicSender i]
    rfl
  calc
    _ = ∫ z in tile P, ∑ i ∈ Finset.range d.count, d.reading P w 0 i * F i z := by
      apply setIntegral_congr_fun meas
      intro z hz
      simp_rw [act_zero hd hP w hz.1, dotProduct_sum, dotProduct_smul]
      rfl
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => (r i).int.const_mul _)]
      simp_rw [integral_const_mul, eval]

theorem int_act_flip (hd : d.Nice P 0) (hP : 0 < P)
    {w v : Ground (I → ℂ)} (hw : Reg P 0 w.uncurry) (hv : Reg P 0 v.uncurry) :
    (∫ z in tile P, v.uncurry (revT P z) ⬝ᵥ (d.act P w).uncurry z) =
    (∫ z in tile P, w.uncurry z ⬝ᵥ (d.back.act P v).uncurry (revT P z)) := by
  have r : Reg P 0 (d.back.act P v).uncurry :=
    Reg.of_profile (act_profile (hd.back hP) hP v)
  change _ = ∫ z in tile P, w.uncurry z ⬝ᵥ ((d.back.act P v).uncurry ∘ revT P) z
  rw [int_act hd hP w hv, ← int_revT (hw.dot r.rev) hP.le]
  simp_rw [Function.comp_apply, revT_revT]
  have e : d.back.back = d := by
    cases d; simp [FIR.back]
  rw [int_act (hd.back hP) hP v hw, e]
  exact Finset.sum_congr rfl (fun i _ => mul_comm ..)

/-- Two-face Green formula, pairing a field with the reversal of another.
The fields needn't be Floquet or satisfy support conditions. `L` and `M`
record the full operator applied to those fields. -/
theorem green [DecidableEq I] (hq : q.Nice P 2) (hd : d.Nice P 0)
    (hs : ∀ x, (q.a.uncurry x).IsSymm) (hP : 0 < P)
    {u v : Ground (I → ℂ)} (hu : Reg P 2 u.uncurry) (hv : Reg P 2 v.uncurry)
    {L M : V 4 → I → ℂ}
    (hL : ∀ x ∈ tile P, L x = wave q u.uncurry x + (d.act P u).uncurry x)
    (hM : ∀ x ∈ tile P, M x = wave q.back v.uncurry x + (d.back.act P v).uncurry x) :
    (∫ x in tile P, v.uncurry (revT P x) ⬝ᵥ L x) -
    (∫ x in tile P, u.uncurry x ⬝ᵥ M (revT P x)) =
      (∫ y in cube, flux q u.uncurry (v.uncurry ∘ revT P) 0 (tx P y)) -
        ∫ y in cube, flux q u.uncurry (v.uncurry ∘ revT P) 0 (tx 0 y) := by
  have a : Reg P 0 u.uncurry := hu.of_le (by decide)
  have b : Reg P 0 (fun z => v.uncurry (revT P z)) :=
    hv.rev.of_le (by decide)
  have lu := (b.dot (hu.wave (hq.of_le (by decide)))).int
  have mv' := (a.dot (hv.wave hq.back).rev).int
  have du := (b.dot (Reg.of_profile (act_profile hd hP u))).int
  have dv := (a.dot (Reg.of_profile (act_profile (hd.back hP) hP v)).rev).int
  simp only [Function.comp_apply] at mv' dv
  rw [← green_local hq hs hP.le hu hv, integral_sub lu mv']
  have e := int_act_flip hd hP a (hv.of_le (by decide))
  conv_rhs => rw [← add_sub_add_right_eq_sub _ _ (∫ z in tile P,
    v.uncurry (revT P z) ⬝ᵥ (d.act P u).uncurry z)]
  congr 1
  · rw [← integral_add lu du]
    exact setIntegral_congr_fun meas fun x hx => by rw [hL x hx, dotProduct_add]
  · rw [e, ← integral_add mv' dv]
    exact setIntegral_congr_fun meas fun x hx => by rw [hM _ (maps_revT hx), dotProduct_add]

/-! ### Seam charge -/

def turn (D : Fin 4 → I → ℂ) (i) := revSign i • D i

/-- Seam charge density as function of two Cauchy jets, the second recorded in the
other time orientation. -/
def charge (q : DivLC I) (x : V 3) (U V : Jet1 (I → ℂ)) : ℂ :=
  U.1 ⬝ᵥ principal 0 (q.a 0 x) (turn V.2) -
  V.1 ⬝ᵥ principal 0 (q.a 0 x) U.2 -
  V.1 ⬝ᵥ mv (q.b 0 x 0) U.1

theorem flux_seam {t} (ht : t = 0 ∨ t = P) (hP : 0 ≤ P)
    (hq : q.Nice P l) (hv : Reg P 1 v) (u) (x) :
    flux q u (v ∘ revT P) 0 (tx t x) =
      charge q x (WJ.j1 u (tx t x)) (WJ.j1 v (tx (P - t) x)) := by
  have hm : t ∈ Icc 0 P := ht.elim (fun h => h.symm ▸ ⟨le_rfl, hP⟩) (fun h => h.symm ▸ ⟨hP, le_rfl⟩)
  have rg : grad (v ∘ revT P) (tx t x) = turn (grad v (revT P (tx t x))) :=
    funext fun i => pd_revT i (hv.diff one_ne_zero (revT_mem (by simpa)))
  have ab : q.a t = q.a 0 ∧ q.b t = q.b 0 := by
    rcases ht with rfl|rfl
    · exact ⟨rfl, rfl⟩
    · simpa using And.intro (hq.periodicA 0) (hq.periodicB 0)
  simp only [flux, momentum, drift, uncurry_tx, rg, Function.comp_apply, revT_tx,
    charge, WJ.j1, ab.left, ab.right]

theorem principal_smul (a : Mat 4 4) (v : Fin 4 → I → ℂ) (c : ℂ) :
    principal 0 a (c • v) = c • principal 0 a v := by
  simp only [principal_apply, Finset.smul_sum, Pi.smul_apply, smul_comm _ c]

theorem charge_smul (q : DivLC I) (x) (c : ℂ) (U V) :
    charge q x (c • U) V = c • charge q x U V := by
  simp only [charge, Prod.smul_fst, Prod.smul_snd, principal_smul, mv_apply,
    Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_sub]

theorem charge_smul' (q : DivLC I) (x) (c : ℂ) (U V) :
    charge q x U (c • V) = c • charge q x U V := by
  have ts : turn (c • V.2) = c • turn V.2 :=
    funext fun i => smul_comm (revSign i) c (V.2 i)
  simp only [charge, Prod.smul_fst, Prod.smul_snd, ts, principal_smul, dotProduct_smul,
    smul_dotProduct, smul_sub]

@[simp] theorem charge_zero (q : DivLC I) (x V) : charge q x 0 V = 0 := by
  simpa using charge_smul q x 0 0 V

theorem continuous_charge (hq : q.Nice P l) :
    Continuous (fun p : V 3 × Jet1 (I → ℂ) × Jet1 (I → ℂ) =>
      charge q p.1 p.2.1 p.2.2) := by
  have ha : Continuous (q.a 0) := by
    rw [← curry_uncurry (f := q.a)]
    exact hq.profileA.cd.continuous.comp (continuous_const.tx continuous_id)
  have hb : Continuous (fun x => q.b 0 x 0) := by
    rw [← curry_uncurry q.b]
    exact (continuous_apply _).comp
      (hq.profileB.cd.continuous.comp (continuous_const.tx continuous_id))
  have t : Continuous (turn (I := I)) :=
    continuous_pi fun i => (continuous_apply i).const_smul (revSign i)
  unfold charge
  fun_prop

theorem bound_charge (hq : q.Nice P l) (B : ℝ) :
    ∃ C, ∀ (a : ℝ), 0 < a → ∀ x ∈ cube, ∀ U V,
      ‖U‖ ≤ a → ‖V‖ ≤ B → ‖charge q x U V‖ ≤ a * C := by
  obtain ⟨C, hC⟩ := ((show IsCompact cube from isCompact_closedBall ..).prod
    ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 B))).exists_bound_of_continuousOn
    (continuous_charge hq).continuousOn
  refine ⟨C, fun a ha x hx U V hU hV => ?_⟩
  have hd : ‖(a : ℂ)⁻¹ • U‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le,
      inv_mul_le_iff₀ ha, mul_one]
    exact hU
  have ht : ‖charge q x ((a : ℂ)⁻¹ • U) V‖ ≤ C :=
    hC (x, _, V) ⟨hx, mem_closedBall_zero_iff.mpr hd, mem_closedBall_zero_iff.mpr hV⟩
  rwa [charge_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le,
    inv_mul_le_iff₀ ha] at ht

theorem principal_rest {a : Mat 4 4} (ha : a 0 0 = -1)
    {D : Fin 4 → I → ℂ} (hs : ∀ i : Fin 3, D i.succ = 0) :
    principal 0 a D = -(D 0) := by
  rw [principal_apply, Fin.sum_univ_succ, ha, neg_one_smul]
  simp only [hs, smul_zero, Finset.sum_const_zero, add_zero]

theorem charge_rest {x : V 3} (ha : q.a 0 x 0 0 = -1)
    {U : Jet1 (I → ℂ)} (hu : U.1 = 0) (hs : ∀ i : Fin 3, U.2 i.succ = 0)
    (V) :
    charge q x U V = V.1 ⬝ᵥ U.2 0 := by
  simp [charge, hu, principal_rest ha hs]

theorem charge_rest' {x : V 3} (ha : q.a 0 x 0 0 = -1)
    (U) {V : Jet1 (I → ℂ)} (hv : V.1 = 0) (hs : ∀ i : Fin 3, V.2 i.succ = 0) :
    charge q x U V = U.1 ⬝ᵥ V.2 0 := by
  have ht : ∀ i : Fin 3, turn V.2 i.succ = 0 := fun i => by rw [turn, hs, smul_zero]
  rw [charge, hv, zero_dotProduct, zero_dotProduct, sub_zero, sub_zero, principal_rest ha ht]
  simp [turn, revSign]

/-! ### Agreement with real machine feedback -/

theorem first_reading (hd : d.Nice P l) (hP : 0 < P) (w : Ground (I → ℂ)) (n i) :
    d.reading P w n i =
      ∫ t in first P n, ∫ x in cube, liftC (d.sensor i t x) ⬝ᵥ w t x := by
  change (∫ t in Icc _ _, ∫ x in cube, liftC (d.sensor i t x) ⬝ᵥ w t x) = _
  rw [integral_Icc_eq_integral_Ico]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ico
    (fun t ht => ⟨ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩) ?_
  rintro t ⟨ht, hn⟩
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x _
  have e : d.sensor i t x = 0 := by
    by_contra h
    obtain ⟨p, hp, he⟩ := hd.early i
    have ht' := (he t x h).2
    rw [(slabNo_eq_iff hP).mpr ht] at ht'
    exact hn ⟨ht.1, by linarith⟩
  rw [e, map_zero, zero_dotProduct]

theorem project_dot (L : ℂ →L[ℝ] ℝ) (a : I → ℝ) (b : I → ℂ) :
    L (liftC a ⬝ᵥ b) = a ⬝ᵥ (L ∘ b) := by
  change L (∑ i, (a i) • b i) = ∑ i, a i • L (b i)
  simp_rw [map_sum, map_smul]

theorem project_reading (hd : d.Nice P l) (hP : 0 < P)
    {w : Ground (I → ℂ)} (L : ℂ →L[ℝ] ℝ) (n i)
    (hw : ContinuousOn w.uncurry (txProd (first P n) cube)) :
    L (d.reading P w n i) =
      (d.toDelay P).readings (fun t x => L ∘ w t x) n i := by
  let f := fun z => liftC ((d.sensor i).uncurry z) ⬝ᵥ w.uncurry z
  have hi : IntegrableOn f (txProd (first P n) cube) :=
    sense_integrable hd isCompact_Icc hw i
  have e : d.reading P w n i = ∫ z in txProd (first P n) cube, f z := by
    rw [first_reading hd hP, integral_txProd hi]
    simp only [f, uncurry_tx]
  rw [e, ← L.integral_comp_comm hi, integral_txProd (L.integrable_comp hi)]
  simp_rw [f, uncurry_tx, project_dot]
  simp [Delay.readings, sample, FIR.toDelay, Delay.dot, Ground.j1]

theorem project_act (hd : d.Nice P l) (hP : 0 < P)
    {w : Ground (I → ℂ)} (L : ℂ →L[ℝ] ℝ) (t x)
    (hw : P / 2 < t - slabNo P t * P →
      ContinuousOn w.uncurry (txProd (first P (slabNo P t)) cube)) :
    L ∘ d.act P w t x = (d.toDelay P).act (fun r y => L ∘ w r y) t x := by
  funext j
  rw [Function.comp_apply, FIR.act, Delay.act, push, Finset.sum_apply, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change L (_ * (d.sender i t x j : ℂ)) = _ * d.sender i t x j
  by_cases h : d.sender i t x = 0
  · simp [h]
  obtain ⟨p, hp, hl⟩ := hd.late i
  have hr := project_reading hd hP L _ i (hw (hl.lt hp h))
  change L (d.reading P w (slabNo P t) i * _) =
    (d.toDelay P).readings _ (slabNo P t) i * _
  rw [mul_comm, ← hr, mul_comm _ (d.sender i t x j)]
  exact L.map_smul _ _

/-! ### Translation and sensor price -/

theorem reading_shift (hd : d.Nice P l) {w : Ground (I → ℂ)} {z : ℂ}
    (hw : ∀ t x, w (t+P) x = z • w t x) (n i) :
    d.reading P w (n+1) i = z * d.reading P w n i := by
  rw [FIR.reading, ← (measurePreserving_add_right volume P).setIntegral_preimage_emb
    (Homeomorph.addRight _).measurableEmbedding, preimage_add_const_Icc,
    Int.cast_add, Int.cast_one, add_mul, one_mul, add_sub_cancel_right, add_sub_cancel_right]
  simp_rw [hw, hd.periodicSensor i (_), dotProduct_smul, smul_eq_mul, integral_const_mul]
  rfl

theorem act_shift (hd : d.Nice P l) (hP : 0 < P) {w : Ground (I → ℂ)} {z : ℂ}
    (hw : ∀ t x, w (t+P) x = z • w t x) (t x) :
    d.act P w (t+P) x = z • d.act P w t x := by
  have h : slabNo P (t+P) = slabNo P t + 1 := by simpa using slabNo_add hP t 1
  rw [FIR.act, FIR.act, h, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [reading_shift hd hw, hd.periodicSender i, mul_smul]

theorem volume_real_tile (hP : 0 ≤ P) : volume.real (tile P) = P := by
  rw [measureReal_def, ← (volume_tx 3).measure_preimage meas.nullMeasurableSet,
    preimage_txProd, Measure.volume_eq_prod, Measure.prod_prod, volume_cube,
    mul_one, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hP]

def cost (I : Type) [Fintype I] (P C : ℝ) (u : V 4 → I → ℂ) : ℝ :=
  Fintype.card I * C * (√P * √(∫ x in tile P, ‖u x‖ ^ 2))

theorem int_norm_le (hP : 0 ≤ P) (hu : ContinuousOn u (tile P)) :
    (∫ x in tile P, ‖u x‖) ≤ √P * √(∫ x in tile P, ‖u x‖ ^ 2) := by
  have : IsFiniteMeasure (volume.restrict (tile P)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact compact.measure_lt_top⟩
  obtain ⟨A, hb⟩ := compact.exists_bound_of_continuousOn hu
  have hm : MemLp u (ENNReal.ofReal 2) (volume.restrict (tile P)) :=
    .of_bound (hu.integrableOn_compact compact).aestronglyMeasurable A
      ((ae_restrict_mem meas).mono hb)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (.of_forall fun _ => zero_le_one) (.of_forall fun _ => norm_nonneg _)
    (memLp_const (1 : ℝ)) hm.norm
  simpa only [one_mul, Real.rpow_two, one_pow, setIntegral_const, smul_eq_mul, mul_one,
    volume_real_tile hP, Real.sqrt_eq_rpow] using h

theorem cost_nonneg {C} (hC : 0 ≤ C) : 0 ≤ cost I P C u := by
  unfold cost
  positivity

theorem norm_liftC (a : I → ℝ) : ‖liftC a‖ ≤ ‖a‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
    (Complex.norm_real (a i)).le.trans (norm_le_pi_norm a i)

theorem price (hd : d.Nice P 0) (hP : 0 ≤ P)
    {w : Ground (I → ℂ)} (hw : ContinuousOn w.uncurry (tile P))
    {C} (hb : d.Bounded C) (i) :
    ‖d.reading P w 0 i‖ ≤ cost I P C w.uncurry := by
  have hC := hb.nonneg
  rw [reading_zero hd hw, cost]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (int_norm_le hP hw) (by positivity))
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le ((hw.norm.integrableOn_compact compact).const_mul _)
    (.of_forall fun x => ?_)
  rw [dotProduct, mul_assoc, ← nsmul_eq_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ (fun j _ => ?_))
  rw [norm_mul]
  gcongr
  · exact ((norm_le_pi_norm _ _).trans (norm_liftC _)).trans (hb.sensor ..)
  · exact norm_le_pi_norm _ _

theorem price_act (hd : d.Nice P 0) (hP : 0 < P)
    {w : Ground (I → ℂ)} (hw : ContinuousOn w.uncurry (tile P))
    {C} (hb : d.Bounded C) (hx : x 0 ∈ Icc 0 P) :
    ‖(d.act P w).uncurry x‖ ≤ C * (cost I P C w.uncurry * C) := by
  rw [act_zero hd hP w hx]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb.count
    (mul_nonneg (cost_nonneg hb.nonneg) hb.nonneg))
  refine ((norm_sum_le _ _).trans
    (Finset.sum_le_card_nsmul _ _ (cost I P C w.uncurry * C) (fun i _ => ?_))).trans_eq ?_
  · rw [norm_smul]
    exact mul_le_mul (price hd hP.le hw hb i)
      ((norm_liftC _).trans (hb.sender ..)) (norm_nonneg _) (cost_nonneg hb.nonneg)
  · rw [Finset.card_range, nsmul_eq_mul]

end Floor

namespace Floor
open scoped FilterAll
open _root_.Filter Stab.Laser
open scoped Topology

variable {r P : ℝ} {X : Set (V 3)}

variable {I : Type} [Fintype I]
variable {c : Shop} {l : Machine I} {α : ℝ}

/-! ## Implementation on wave machines

A `Machine` in this file is generally a `mach`, so its
instantaneous part is local. Although the pairing concerns
a forward and a backward problem, both machines are always evolved
in their own increasing time.

We first supply the hypotheses needed by the core wave theory with
the chosen delay (and the delay-part proximity hypothesis for low-order
stability). For example, sender fields need uniform spatial Sobolev
estimates: `profile_WS` uses the regularity embeddings in the core.
-/

/-! ### Delay regularity -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem profile_WS [RegAPI] {f : Ground E} {n : ℕ}
    (h : Profile (n+1) f) (hp : Function.Periodic f P) (hP : 0 < P)
    (hr : r ≤ n) : ∀ᶠ C in atTop, WS r 0 univ f C := by
  have hf : Profile ↑(n+1 : ℕ) f := by simpa
  obtain ⟨B, hb⟩ := hf.iso hp hP
  obtain ⟨C, -, hc⟩ := Iso_tri (E := E) n
  have ht := hc hb (fun t _ => h.per t)
  filter_upwards [eventually_ge_atTop (C * B)] with _ hd
  exact WS_valid.mono (Tri_ws ht (by simpa) (Nat.zero_le _)) hd

variable {d : FIR I}

theorem delay_regular [RegAPI] {n : ℕ} (hP : 0 < P)
    (h : d.Nice P (n+1)) (hr : r ≤ n) (hs : ∀ i t, c.Safe t (d.sender i t)) :
    ∀ᶠ C in atTop, (d.toDelay P).Regular c r univ C := by
  have ev : ∀ᶠ C in atTop, ∀ i : Fin d.count,
      WS 0 0 univ ((d.toDelay P).sensor i) C ∧ WS (r+1-1) 0 univ (d.sender i) C :=
    eventually_all.mpr fun i =>
      (profile_WS (h.profileDelay i) (h.periodicDelay i) hP (by positivity)).and
        (profile_WS (h.profileSender i) (h.periodicSender i) hP (by simpa))
  filter_upwards [ev, eventually_ge_atTop (d.count : ℝ)] with C hc hcc
  refine ⟨hcc, fun _ => ⟨hP, h.timed⟩, fun i hi => (hc ⟨i, hi⟩).1,
    fun i _ => (h.profileDelay i).cd.continuous.continuousOn, fun i hi =>
      ⟨fun t _ => hs i t, ?_, (hc ⟨i, hi⟩).2⟩⟩
  apply Continuous.continuousOn
  change Continuous (d.sender i)
  refine continuous_pi fun x => ?_
  simpa only [Function.comp_def, uncurry_tx] using
    (h.profileSender i).cd.continuous.comp (continuous_id'.tx (continuous_const (y := x)))

theorem post [RegAPI] {n : ℕ} (hl : l.Post c P r)
    (h : d.Nice P (n+1)) (hr : r ≤ n)
    (hs : ∀ i t, c.Safe t (d.sender i t)) :
    {l with delay := d.toDelay P}.Post c P r := by
  have hP := zero_lt_one.trans_le hl.period
  refine ⟨hl.period, hl.bare, ⟨hl.periodic.lc, hl.periodic.pulse, ?_⟩,
    hl.periodic_shop, ?_, hl.regular⟩
  · exact ⟨fun _ => ⟨1, by simp [FIR.toDelay]⟩,
      fun i _ => h.periodicDelay i, fun i _ => h.periodicSender i⟩
  obtain ⟨B, hb⟩ := hl.ready
  obtain ⟨C, hc, hcb⟩ := ((delay_regular hP h hr hs).and (eventually_ge_atTop B)).exists
  exact ⟨C, { hb.inc hcb with delay := hc }⟩

open Ultra

omit [FiniteDimensional ℝ E] in
theorem ws0_of_bound {f : Ground E} {k : ℕ∞}
    (hf : Profile k f) (hb : ∀ t x, ‖f t x‖ ≤ r) :
    WS 0 0 univ f r := by
  rw [WS_zero_iff, Micro.sob_zero]
  refine ⟨(norm_nonneg _).trans (hb 0 0), fun t _ => Micro.torBall_of_bound (hf.per t) ?_ (hb t)⟩
  simpa only [Function.comp_def, uncurry_tx] using
    hf.cd.continuous.comp ((continuous_const (y := t)).tx continuous_id')

theorem closer {d' : Hy (FIR I)} {ε : Hy ℝ} {k : ℕ∞}
    (hd : d.Nice P k) (hd' : Ev (d'.Nice P k))
    (hc : Ev (d.Close d' ε)) (he : ε ≺ 1) :
    (d.toDelay P).Closer (d'.toDelay P) 0 univ where
  layout := hc.mono fun h => ⟨h.count, fun _ => rfl⟩
  sensor i _ := by
    refine ⟨ε, ?_, Budget.little_base.mpr he.little⟩
    filter_upwards [hd', hc] with _ hg h
    apply ws0_of_bound ((hg.profileDelay i).sub (hd.profileDelay i))
    intro t x
    have b := h.sensor i t x
    simpa [FIR.toDelay, Prod.norm_def] using b
  sender i _ := ⟨ε,
    filter_all _ => ws0_of_bound (((¡hd').profileSender i).sub (hd.profileSender i))
      ((¡hc).sender i), Budget.little_base.mpr he.little⟩

variable {R : ℝ} {L : Ground (LC I ℝ)} {back : Bool}

theorem sender_in (hd : d.Firm R P) (i : ℕ) : InBall R (d.sender i) := by
  intro t x hx
  by_contra hn
  obtain ⟨k, hk⟩ := cube_shift x
  have hv : d.sender i t (x + Micro.grid k) ≠ 0 := by
    rwa [(hd.nice.profileSender i).per]
  have hr := (hd.held.sender i (tx_mem_footprint hk hv)).1
  rw [sp_tx] at hr
  exact hx ⟨k, hr.le⟩

theorem act_in (hd : d.Firm R P) (u) : InBall R (d.act P u) := by
  intro t x hx
  unfold FIR.act
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [sender_in hd i t x hx, show Complex.ofReal ∘ (0 : I → ℝ) = 0 from
    funext fun _ => Complex.ofReal_zero, smul_zero]

section

variable [RegAPI] [GeometryAPI]

theorem post_high (hl : Coast back R P L) (hd : d.Firm R P) (hr : Machine.threshold ≤ r)
    {k : ℕ} (hk : r + 1 ≤ k) (hs : L.Class k univ) (hn : d.Nice P k) :
    (mach L (d.toDelay P)).Post (shop back R) P r := by
  cases k with
  | zero => unfold Machine.threshold at hr; push_cast at hk; linarith
  | succ n =>
    push_cast at hn
    refine post (hl.post_high hr hk hs) hn (by push_cast at hk; linarith) fun i t x hx => ?_
    cases back
    · exact sender_in hd i t x hx
    · exact hx.elim

theorem post_firm (hl : Coast back R P L) (hd : d.Firm R P) :
    (mach L (d.toDelay P)).Post (shop back R) P Machine.threshold :=
  post_high hl hd le_rfl (by norm_num [Machine.threshold, base]) hl.smooth hd.nice

end

/-! ### Price -/

variable {u v : Ground (I → ℂ)} {C D : ℝ} {k : ℕ∞}

theorem cell_cont (hu : u.Class 0 (Icc 0 P)) :
    ContinuousOn u.uncurry (cell P) :=
  fun _ hx => (hu.at hx.1).continuousAt.continuousWithinAt

theorem cost_eq :
    cost I P C u.uncurry = Fintype.card I * C * (√P * dn (cell P) 1 u.uncurry) := by
  simp only [dn, Pi.one_apply, one_mul]
  rfl

theorem act_price (hd : d.Nice P k) (hP : 0 < P) (hb : d.Bounded C) (hu : u.Class 0 (Icc 0 P))
    (t) (ht : t ∈ Icc 0 P) (x) :
    ‖d.act P u t x‖ ≤ (Fintype.card I * √P * C^3) * dn (cell P) 1 u.uncurry := by
  rw [← uncurry_tx (d.act P u)]
  refine (price_act (hd.of_le bot_le) hP (cell_cont hu) hb (by simpa)).trans_eq ?_
  rw [cost_eq]; ring

theorem act_iso (hd : d.Nice P k) (hP : 0 < P) (hb : d.Bounded C) {m : ℕ}
    (hs : ∀ i, Iso m (Icc 0 P) (d.sender i) D)
    (hu : u.Class 0 (Icc 0 P)) :
    Iso m (Icc 0 P) (d.act P u)
      ((Fintype.card I * √P * C^2 * D) * dn (cell P) 1 u.uncurry) := by
  have hf i : Iso m (Icc 0 P) (fun t x => d.reading P u 0 i • liftC (d.sender i t x))
      (cost I P C u.uncurry * D) := by
    refine Iso_valid.mono (Iso_clm (hs i) (d.reading P u 0 i • liftC))
      (mul_le_mul_of_nonneg_right ?_ (hs i).1)
    refine le_trans ?_ (price (hd.of_le bot_le) hP.le (cell_cont hu) hb i)
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    rw [smul_apply, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_liftC _) (norm_nonneg _)
  refine Iso_valid.mono (Iso_congr
    (Iso_valid.sum (t := Finset.range d.count) (fun i _ => hf i)) ?_) ?_
  · intro t ht
    funext x
    rw [Finset.sum_apply, Finset.sum_apply]
    simpa only [uncurry_tx] using (act_zero hd hP u (x := tx t x) (by simpa)).symm
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hb.count
      (mul_nonneg (cost_nonneg hb.nonneg) (hs 0).1)).trans_eq ?_
    rw [cost_eq]; ring

/-! ### Operator formula

Complexification of machine residual on a slab, or on all of spacetime,
via real probes. This must also work at slab endpoints. When the actuator
may be firing, the reading about to be used is in a half-window lying
entirely in the slab. -/

section
variable [RegAPI] [RunAPI]

theorem op_apply (hd : d.Nice P 1) (hP : 0 < P) {T : Set ℝ} (hu : u.Class 2 T)
    (hT : T = univ ∨ T = Icc 0 P) :
    EqOn (op L (d.toDelay P) u) (wcC L u + d.act P u) T := by
  let c := bshop 0
  obtain ⟨C, hc⟩ := (delay_regular hP (n := 0) (by simpa using hd) le_rfl (c := c)
    (fun _ _ _ h => h.elim)).exists
  have hw : (d.toDelay P).Window T := by
    rcases hT with rfl | rfl
    · exact hc.window_univ
    · exact Delay.window_Icc Delay.aligned_zero
  intro t ht
  funext x
  refine project_ext fun w => ?_
  change pairing (op L (d.toDelay P) u) w t x = project w
    ((L t x).toComplex.resid (u.j2 t x) + d.act P u t x)
  rw [pairing_op, RunAPI.op_eq (hc.mono (subset_univ T)) hw (Class_pairing hu w) ht,
    map_add, project_resid, ← j2_pairing hu w ht x]
  change (Micro.WaveChoice.actual.op L (pairing u w) t x +
    (0 : He.Damp).op 0 (pairing u w) t x + (d.toDelay P).act (pairing u w) t x) = _
  rw [Micro.WaveChoice.op_actual, He.Damp.op_off, Pi.zero_apply, Pi.zero_apply, add_zero]
  congr 1
  let J : ℂ →L[ℝ] ℝ := (Complex.reLm ∘ₗ LinearMap.mulLeft ℝ w).toContinuousLinearMap
  refine (project_act hd hP J _ _ ?_).symm
  intro hm y hy
  refine (hu.at ?_).continuousAt.continuousWithinAt
  rcases hT with rfl | rfl
  · trivial
  · have hn : 0 ≤ slabNo P t := Int.floor_nonneg.mpr (div_nonneg ht.1 hP.le)
    exact ⟨(mul_nonneg (Int.cast_nonneg hn) hP.le).trans hy.1.1,
      hy.1.2.trans ((le_of_lt (lt_sub_iff_add_lt'.mp hm)).trans ht.2)⟩

end

/-! ### Green formula in machine notation

We deduce the formula including the seam contributions; then we show
these cancel in the case of twisted waves. For the stability transfer
we will instead use the seam contributions to relate Cauchy pairs. -/

variable {q : DivLC I} {z : ℂ}

theorem seam_twist {F : Type} [SMul ℂ F] {w : Ground F}
    (hw : Twist P z w) (x) : w P x = z • w 0 x := by
  simpa using congrFun (hw 0) x

theorem reg {m : ℕ} {T} (hu : u.Class m T) (hp : u.Per T) (h : Icc 0 P ⊆ T) :
    Reg P m u.uncurry where
  cd hx := hu.at (h hx)
  per := by
    intro t ht x n
    simp only [PDE.slice, uncurry_tx]
    exact hp t (h (Ioo_subset_Icc_self ht)) x n

theorem slab_ibp (hP : 0 < P) (hz : z ≠ 0)
    (hu : u.Class 1 univ) (pu : u.Per univ) (tu : Twist P z u)
    (hv : v.Class 1 univ) (pv : v.Per univ) (tv : Twist P z⁻¹ v) (i) :
    (∫ x in cell P, u.uncurry x ⬝ᵥ pd i v.uncurry x) =
      -(∫ x in cell P, pd i u.uncurry x ⬝ᵥ v.uncurry x) := by
  refine int_ibp (reg hu pu (subset_univ _)) (reg hv pv (subset_univ _)) hP.le (fun x => ?_) i
  simp only [uncurry_tx]
  rw [seam_twist tu, seam_twist tv, smul_dotProduct, dotProduct_smul,
    smul_smul, mul_inv_cancel₀ hz, one_smul]

theorem jet1 (t x) : WJ.j1 u.uncurry (tx t x) = u.j1 t x := by
  simp only [WJ.j1, uncurry_tx]; rfl

section

variable [DecidableEq I] [RegAPI] [RunAPI]

theorem green_input (hd : d.Nice P 1) (hP : 0 < P) {T}
    (hu : u.Class 2 T) (h : Icc 0 P ⊆ T) (x) (hx : x ∈ tile P) :
    (op q.lc (d.toDelay P) u).uncurry x =
      wave q u.uncurry x + (d.act P u).uncurry x := by
  change op _ _ _ (x 0) (sp x) = _
  rw [op_apply hd hP (hu.mono h) (.inr rfl) hx.1, Pi.add_apply, Pi.add_apply]
  simp [wcC, wave, wc, Ground.j2, WJ.j2, Ground.j1, WJ.j1, Ground.uncurry]

def seam (q : DivLC I) (U V : V 3 → Jet1 (I → ℂ)) :=
  ∫ x in cube, charge q x (U x) (V x)

theorem green_seam (hq : q.Nice P 2) (hs : ∀ t x, (q.a t x).IsSymm)
    (hd : d.Nice P 1) (hP : 0 < P) {T} (h : Icc 0 P ⊆ T)
    (hu : u.Class 2 T) (pu : u.Per T)
    (hv : v.Class 2 T) (pv : v.Per T) :
    (∫ x in cell P, v.uncurry (revT P x) ⬝ᵥ (op q.lc (d.toDelay P) u).uncurry x) -
      (∫ x in cell P, u.uncurry x ⬝ᵥ (op q.back.lc (d.back.toDelay P) v).uncurry (revT P x)) =
      seam q (u.j1 P) (v.j1 0) - seam q (u.j1 0) (v.j1 P) := by
  have hv' : Reg P 1 v.uncurry := (reg hv pv h).of_le (by norm_num)
  refine (green hq (hd.of_le bot_le) (fun _ => hs _ _) hP (reg hu pu h) (reg hv pv h)
    (green_input hd hP hu h) (green_input (hd.back hP) hP hv h)).trans ?_
  simp only [flux_seam (.inr rfl) hP.le hq hv', flux_seam (.inl rfl) hP.le hq hv',
    jet1, sub_self, sub_zero, seam]

theorem slab_green (hq : q.Nice P 2) (hs : ∀ t x, (q.a t x).IsSymm)
    (hd : d.Nice P 1) (hP : 0 < P)
    (hu : u.Class 2 univ) (pu : u.Per univ) (tu : Twist P z u)
    (hv : v.Class 2 univ) (pv : v.Per univ) (tv : Twist P z v) :
    (∫ x in cell P, v.uncurry (revT P x) ⬝ᵥ (op q.lc (d.toDelay P) u).uncurry x) =
      ∫ x in cell P, u.uncurry x ⬝ᵥ (op q.back.lc (d.back.toDelay P) v).uncurry (revT P x) := by
  rw [← sub_eq_zero, green_seam hq hs hd hP (subset_univ _) hu pu hv pv, sub_eq_zero]
  unfold seam
  refine setIntegral_congr_fun isCompact_cube.measurableSet fun x _ => ?_
  rw [seam_twist tu.j1, seam_twist tv.j1, charge_smul, charge_smul']

end

/-! ## Forward stabilization

We want to apply the core `FeedbackAPI` with sensor region `actRegion`.
* Sensor detection here does not require any derivative sampling; we
  test displacement by bump functions, then wrap them periodically.
* The unrestricted class of possible senders also fulfills `Play`
  by a smooth approximation argument.
* We use the expanding case (`Clear`), via a propagation argument
  in the shell between sensor zone and chamber rim.
* Finally we assemble the application to the empty-delay machine. This
  eliminates past histories; `zero_of_suppress` arranges passage to
  `Machine.Zero`, needed to invoke grid stability.
-/

/-! ### Geometry of the sensor region -/

theorem open_rad : IsOpen {x : V 4 | rad (sp x) < r} :=
  isOpen_lt (continuous_rad.comp continuous_sp) continuous_const

theorem open_region (hX : X.Finite) : IsOpen (actRegion r X) :=
  open_rad.sdiff (hX.isClosed.preimage continuous_sp)

theorem null_lines (hX : X.Finite) : volume (sp ⁻¹' X) = 0 := by
  rw [← (volume_tx 3).measure_preimage (hX.measurableSet.preimage
    continuous_sp.measurable).nullMeasurableSet]
  have h : txCLE 3 ⁻¹' (sp ⁻¹' X) = univ ×ˢ X := by ext; simp [txCLE_apply]
  rw [h, Measure.volume_eq_prod, Measure.prod_prod, hX.measure_zero, mul_zero]

theorem null_region (hX : X.Finite) : volume (frontier (actRegion r X)) = 0 := by
  have c : ConvexOn ℝ univ (fun x : V 4 => rad (sp x)) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
    refine (rad_add_le (a • sp x) (b • sp y)).trans_eq ?_
    rw [rad_smul, rad_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    rfl
  have c' : Convex ℝ {x : V 4 | rad (sp x) < r} := by
    simpa using c.convex_lt r
  apply null_frontier_inter (c'.addHaar_frontier volume) (s' := (sp ⁻¹' X)ᶜ)
  rw [frontier_compl]
  exact measure_mono_null (hX.isClosed.preimage continuous_sp).frontier_subset (null_lines hX)

theorem outside_region (hX : X.Finite) {x} (hx : x ∉ closure (actRegion r X)) :
    r ≤ rad (sp x) := by
  by_contra! hz
  have s : IsOpen ({z : V 4 | rad (sp z) < r} \ closure (actRegion r X)) :=
    open_rad.sdiff isClosed_closure
  refine (s.measure_pos volume ⟨x, hz, hx⟩).ne' (measure_mono_null ?_ (null_lines hX))
  exact fun y ⟨hy, hn⟩ => not_not.mp fun h => hn (subset_closure ⟨hy, h⟩)

/-! ### Local tests -/

theorem continuousOn_dot {E : Type*} [TopologicalSpace E] {s} {f g : E → I → ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun x => f x ⬝ᵥ g x) s :=
  continuousOn_finsetSum _ fun i _ =>
    ((continuous_apply i).comp_continuousOn hf).mul ((continuous_apply i).comp_continuousOn hg)

/-- Pointwise detection by tests localized near a point. -/
theorem detect {n : ℕ} {K U : Set (V n)} (hK : IsCompact K)
    {x : V n} (hx : K ∈ 𝓝 x) (hx' : U ∈ 𝓝 x)
    {w : V n → I → ℝ} (hw : ContinuousOn w K)
    (h : ∀ f : V n → I → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ U →
      (∫ y in K, f y ⬝ᵥ w y) = 0) :
    w x = 0 := by
  by_contra hn
  have p : 0 < w x ⬝ᵥ w x :=
    lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm
      (dotProduct_self_eq_zero.not.mpr hn))
  have c : ContinuousAt (fun y => w x ⬝ᵥ w y) x :=
    (continuousOn_dot continuousOn_const hw).continuousAt hx
  obtain ⟨g, hs, hc, hd, hr, hg⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    (inter_mem hx' (c (lt_mem_nhds p)))
  let f := fun y => g y • w x
  have hf : ContDiff ℝ ∞ f := hd.smul contDiff_const
  have p' (y) : 0 ≤ f y ⬝ᵥ w y := by
    rw [show f y = g y • w x from rfl, smul_dotProduct, smul_eq_mul]
    by_cases hgy : g y = 0
    · rw [hgy, zero_mul]
    · exact mul_nonneg (hr (mem_range_self y)).1
        (le_of_lt (hs (subset_tsupport g hgy)).2)
  have p0 : f x ⬝ᵥ w x ≠ 0 := by simpa [f, hg] using p.ne'
  have cf := continuousOn_dot hf.continuous.continuousOn hw
  refine (h f hf hc.smul_right
    ((tsupport_smul_subset_left _ _).trans (hs.trans inter_subset_left))).not_gt ?_
  rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall p') (cf.integrableOn_compact hK)]
  exact volume.measure_pos_of_mem_nhds (inter_mem ((cf.continuousAt hx).eventually_ne p0) hx)

structure WireAt (P : ℝ) (Ω : Set (V 4)) (k : ℕ∞) (g : Ground (I → ℝ)) : Prop where
  profile : Profile k g
  periodic : Function.Periodic g P
  support : footprint g ⊆ Ω

theorem WireAt.zero (P Ω k) : WireAt P Ω k (0 : Ground (I → ℝ)) :=
  ⟨.zero, fun _ => rfl, by rw [footprint_zero]; exact empty_subset _⟩

theorem wire_test (hP : 0 < P) (hr : r ≤ 1/2)
    {J} (hJ : J ⊆ Ioo 0 P)
    {f : V 4 → I → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ actRegion r X ∩ {z | z 0 ∈ J}) :
    ∃ g, WireAt P (actRegion r X) ⊤ g ∧
      (∀ z ∈ footprint g, z 0 ∈ Icc 0 P → z 0 ∈ J) ∧
      ∀ z, z 0 ∈ Icc 0 P → sp z ∈ cube → g.uncurry z = f z := by
  obtain ⟨g, hg, hp, he⟩ := exists_tile hP hf hc
    (fun z hz => (norm_le_rad _).trans_lt ((hs hz).1.1.trans_le hr))
    (fun z hz => hJ (hs hz).2)
  have loc z (hz : z ∈ footprint g) (ht : z 0 ∈ Icc 0 P) : z ∈ tsupport f :=
    not_not.mp fun hn => notMem_tsupport_iff_eventuallyEq.mpr
      ((he z ht hz.2).trans (notMem_tsupport_iff_eventuallyEq.mp hn)) hz.1
  refine ⟨g, ⟨hg, hp, ?_⟩, fun z hz ht => (hs (loc z hz ht)).2,
    fun z ht hx => (he z ht hx).self_of_nhds⟩
  intro z hz
  obtain ⟨m, hm⟩ := existsUnique_add_zsmul_mem_Ico hP (z 0) 0 |>.exists
  let y := z + tx (m * P) 0
  have hy : y 0 ∈ Icc 0 P := by
    simpa [y, zsmul_eq_mul] using Ico_subset_Icc_self hm
  have hmem := (hs (loc y ((footprint_periodic hp m).mpr hz) hy)).1
  have e : sp y = sp z := by
    change sp z + sp (tx _ _) = _
    rw [sp_tx, add_zero]
  exact ⟨by rw [← e]; exact hmem.1, by rw [← e]; exact hmem.2⟩

/-! ### Unrestricted play -/

def senders (I : Type) [Fintype I] (P : ℝ) (Ω : Set (V 4)) :
    Set (Ground (I → ℝ)) :=
  {g | WireAt P Ω ⊤ g ∧ ∃ pad > 0, Late P pad g}

theorem play (hP : 0 < P) (hr : r ≤ 1/2) :
    Feedback.Play P (actRegion r X) (senders I P (actRegion r X)) where
  profile _ hg := hg.1.profile.of_le le_top
  periodic _ hg := hg.1.periodic
  support _ hg := hg.1.support
  late _ hg := hg.2
  smul a g := by
    rintro ⟨hw, p, hp, hl⟩
    have h : ∀ t x, g t x = 0 → (a • g) t x = 0 := fun t x he => by simp [he]
    refine ⟨⟨⟨?_, ?_⟩, ?_, (footprint_of_zero h).trans hw.support⟩, p, hp, hl.of_zero h⟩
    · exact hw.profile.cd.const_smul a
    · intro t x n
      simp only [Pi.smul_apply, hw.profile.per t x n]
    · intro t
      simp only [Pi.smul_apply, hw.periodic t]
  dense f hf hc hs ε hε := by
    obtain ⟨g, hg, he, hs'⟩ := hf.exists_contDiff_approx ⊤ continuous_const (fun _ => hε)
    have sub : tsupport g ⊆ tsupport f := closure_mono hs'
    obtain ⟨w, hw, hj, ht⟩ := wire_test hP hr
      (Ioo_subset_Ioo (by positivity) le_rfl) hg
      (hc.of_isClosed_subset (isClosed_tsupport _) sub) (sub.trans hs)
    refine ⟨w, ⟨hw, tile_late hP hw.profile.per hw.periodic hj⟩, fun z hz hx => ?_⟩
    rw [ht z hz hx, ← dist_eq_norm]
    exact (he z).le

/-! ### Displacement sensors -/

def readHead (g : Ground (I → ℝ)) : Ground (Jet1 (I → ℝ)) := fun t x => (g t x, 0)

def sensors (I : Type) [Fintype I] (P : ℝ) (Ω : Set (V 4)) :
    Set (Ground (Jet1 (I → ℝ))) :=
  readHead '' {g | WireAt P Ω ⊤ g ∧ ∃ pad > 0, Early P pad g}

theorem listen (hP : 0 < P) (hr : r ≤ 1/2) (hX : X.Finite) :
    Feedback.Listen P (actRegion r X) (sensors I P (actRegion r X)) where
  profile := by
    rintro _ ⟨g, ⟨hw, -⟩, rfl⟩
    exact ⟨(hw.profile.of_le le_top).cd.prodMk contDiff_const,
      fun t x n => Prod.ext (hw.profile.per t x n) rfl⟩
  periodic := by
    rintro _ ⟨g, ⟨hw, -⟩, rfl⟩ t
    funext x
    simp only [readHead, hw.periodic t]
  detect w hc _ _ hv z hz ht := by
    let J := Ioo 0 (P/2)
    let U := actRegion r X ∩ {z | z 0 ∈ J}
    let K := txProd (Icc 0 (P/2)) cube
    have un : U ∈ 𝓝 z :=
      inter_mem ((open_region hX).mem_nhds hz)
        ((continuous_apply 0).continuousAt (isOpen_Ioo.mem_nhds ht))
    have sub : U ⊆ K := fun _ h =>
      ⟨Ioo_subset_Icc_self h.2, mem_closedBall_zero_iff.mpr
        ((norm_le_rad _).trans (h.1.1.le.trans hr))⟩
    have ck : IsCompact K := isCompact_txProd isCompact_Icc isCompact_cube
    have hp : P/2 ≤ P := by linarith
    have cw : ContinuousOn w.uncurry K := fun _ hx =>
      (hc.at (Icc_subset_Icc_right hp hx.1)).continuousAt.continuousWithinAt
    refine detect ck (mem_of_superset un sub) un cw fun f hf hfc hs => ?_
    obtain ⟨g, hg, hj, he⟩ := wire_test hP hr (Ioo_subset_Ioo le_rfl hp) hf hfc hs
    have eq := hv (readHead g) ⟨g, ⟨hg, tile_early hP hg.profile.per hg.periodic hj⟩, rfl⟩
    simp only [sample, first, Int.cast_zero, zero_mul, zero_add,
      Delay.dot, readHead, Ground.j1, Pi.zero_apply, zero_dotProduct, Finset.sum_const_zero,
      add_zero] at eq
    rw [integral_txProd ((continuousOn_dot hf.continuous.continuousOn cw).integrableOn_compact ck)]
    refine Eq.trans ?_ eq
    refine setIntegral_congr_fun measurableSet_Icc fun t ht' =>
      setIntegral_congr_fun isCompact_cube.measurableSet fun x hx => ?_
    rw [← he _ (by rw [tx_zero]; exact Icc_subset_Icc_right hp ht') (by simpa),
      uncurry_tx, uncurry_tx]

/-! ### Getting firings with suppression -/

theorem tune [DecidableEq I] [FeedbackAPI]
    (hP : 0 < P) (hr : r ≤ 1/2) (hX : X.Finite) {l : Machine I} {c : Shop} {α : ℝ}
    (hb : Feedback.Board l c P α (actRegion r X))
    (hg : Feedback.Clear l c P (actRegion r X))
    {S : Set (Ground (I → ℝ))} (hp : Feedback.Play P (actRegion r X) S)
    {k : ℕ∞} (hk : ∀ s ∈ S, Profile k s) :
    ∃ d : FIR I, d.Nice P k ∧ d.Held (actRegion r X) ∧
      Feedback.Suppress l c α (d.toDelay P) ∧
      (∀ i, Profile ⊤ (d.sensor i)) ∧
      (∀ i < d.count, d.sender i ∈ S) := by
  obtain ⟨e, hspan, hin, hout, hs⟩ :=
    FeedbackAPI.tune hb (.inr hg) (listen hP hr hX) hp
  let d : FIR I :=
    ⟨e.count, fun i t x => (e.sensor i t x).1, e.sender⟩
  have zero i (hi : d.count ≤ i) : d.sensor i = 0 ∧ d.sender i = 0 :=
    ⟨funext fun t => funext fun x => by
       change (e.sensor i t x).1 = 0
       rw [(hout i hi).1]; rfl,
     (hout i hi).2⟩
  have rd i : WireAt P (actRegion r X) ⊤ (d.sensor i) ∧
      (∃ p > 0, Early P p (d.sensor i)) ∧ readHead (d.sensor i) = e.sensor i := by
    rcases lt_or_ge i e.count with hi | hi
    · obtain ⟨g, ⟨hw, he⟩, eq⟩ := (hin i hi).1
      have : d.sensor i = g := by
        funext t x
        change (e.sensor i t x).1 = _
        rw [← eq]; rfl
      rw [this]
      exact ⟨hw, he, eq⟩
    · rw [(zero i hi).1, (hout i hi).1]
      exact ⟨.zero .., ⟨1, zero_lt_one, .zero⟩, rfl⟩
  have sd i : WireAt P (actRegion r X) k (d.sender i) ∧
      (∃ p > 0, Late P p (d.sender i)) := by
    rcases lt_or_ge i e.count with hi | hi
    · have h := (hin i hi).2
      exact ⟨⟨hk _ h, hp.periodic _ h, hp.support _ h⟩, hp.late _ h⟩
    · rw [(zero i hi).2]
      exact ⟨.zero .., 1, zero_lt_one, .zero⟩
  have eq : d.toDelay P = e :=
    Delay.ext hspan.symm rfl (funext fun i => (rd i).2.2) rfl
  refine ⟨d, ?_, ⟨fun i => (rd i).1.support, fun i => (sd i).1.support⟩,
    eq.symm ▸ hs, fun i => (rd i).1.profile, fun i hi => (hin i hi).2⟩
  exact ⟨fun i => (rd i).1.profile.of_le le_top, fun i => (sd i).1.profile,
    fun i => (rd i).1.periodic, fun i => (sd i).1.periodic, fun i => (rd i).2.1,
    fun i => (sd i).2, zero⟩

theorem no_act (hl : l.NoDelay) (u : Ground (I → ℝ)) : l.delay.act u = 0 := by
  funext t x
  simp [Delay.act, push, show l.delay.count = 0 from hl]

theorem zero_of_suppress [StabilityAPI] [RunAPI] (hl : l.NoDelay) {d : Delay I}
    (hd : {l with delay := d}.Post c P r) (h : Feedback.Suppress l c α d) :
    {l with delay := d}.Zero c P 32 α := by
  refine (hd.basic.zero_iff (by norm_num) (by norm_num [Machine.threshold])).mpr ?_
  intro u hu
  have rd := hd.ready.mono (subset_univ (Iic 0))
  obtain ⟨_, hreg⟩ := id rd
  have e := rd.op_eq hreg.delay.window_Iic hu.smooth
  have : l.raw u + d.act u = {l with delay := d}.raw u := by
    unfold Machine.raw
    rw [no_act hl, add_zero]
  refine fun t ht => h u hu.smooth hu.fits ?_ hu.bound t ht
  intro s hs x hx
  change (l.raw u + d.act u) _ _ = _
  rw [this, ← e hs]
  exact hu.eqn s hs hx

/-! ### Radial clearance

For a shell point find a compact past region, by radial dependence.
Vanishing beyond the rim then gives zero data at its past boundary.
-/

def lower : LC I ℝ →L[ℝ] Jet1 (I → ℝ) →L[ℝ] (I → ℝ) :=
  bundle₂ LC.lower LC.add_lower LC.smul_lower LC.lower_add LC.lower_smul

theorem cd_metric (hl : Coast false R P L) (x) :
    ContDiffAt ℝ 1 (mach L .off).g x :=
  ((hl.high.at (z := x) (mem_univ _)).of_le (by norm_num [base])).matrix_inv
    (hl.good _ _).1.det_ne

theorem period_metric (hl : Coast false R P L) :
    Function.Periodic (mach L .off).g (tx P 0) := by
  intro x
  have hx : sp (x + tx P 0) = sp x := by
    change sp x + sp (tx P 0) = _
    rw [sp_tx, add_zero]
  have e : L.uncurry (x + tx P 0) = L.uncurry x := by
    simp only [uncurry, Pi.add_apply, tx_zero, hx, hl.time (x 0)]
  exact congrArg (fun l : LC I ℝ => l.a⁻¹) e

variable {T : Set ℝ} {w : Ground (I → ℝ)}

theorem jet_rim (hR : R ∈ Icc 0.11 0.14)
    (hw : w.Class 2 T) (hs : ∀ t ∈ T, ∀ x ∈ outer R, w t x = 0)
    {t} (ht : t ∈ interior T) {x} (hx : rad x = R) :
    w.j1 t x = 0 := by
  have hxc : x ∈ cube := mem_closedBall_zero_iff.mpr
    ((norm_le_rad _).trans ((le_of_eq hx).trans (radius_small hR).le))
  have hr : x ∈ closure (outer R) := by
    rw [mem_closure_outer (radius_pos hR) (radius_small hR), torRad_eq hxc, hx]
  refine EqOn.closure (g := fun _ => 0) ?_
    (hw.j1.space (interior_subset ht)).continuous continuous_const hr
  intro y hy
  have e : w.uncurry =ᶠ[𝓝 (tx t y)] 0 := by
    filter_upwards [(continuous_apply 0).continuousAt
        (show T ∈ 𝓝 (tx t y 0) by rw [tx_zero]; exact mem_interior_iff_mem_nhds.mp ht),
      continuous_sp.continuousAt ((tor_outer R).isOpen.mem_nhds (by simpa))]
      with z ht' hz
    exact hs _ ht' _ hz
  refine Prod.ext (hs t (interior_subset ht) y hy) (funext fun i => ?_)
  simp [Ground.j1, grad, pd, e.fderiv_eq]

theorem vanish_shell [PDE.FinitePropagation]
    (hl : Coast false R P L) (hf : Efflux (mach L .off).g (-1) (Icc r R))
    {K : Set (V 4)} (hshell : ∀ x ∈ K, rad (sp x) ∈ Icc r R)
    (hdep : PDE.Depends (mach L .off).g K {x | rad (sp x) = R})
    (ht : ∀ x ∈ K, x 0 ∈ interior T)
    (hw : w.Class 2 T) (hs : ∀ t ∈ T, ∀ x ∈ outer R, w t x = 0)
    (he : ∀ x ∈ K, (L.uncurry x).resid (WJ.j2 w.uncurry x) = 0)
    {y} (hy : y ∈ K) : w.uncurry y = 0 := by
  let c (x) := ‖lower (L.uncurry x)‖
  have hc : ContinuousOn c K := fun x _ =>
    (lower.continuous.continuousAt.comp (hl.smooth.at (mem_univ _)).continuousAt).norm
      |>.continuousWithinAt
  refine (hdep.zero (fun x _ => cd_metric hl x) (fun x hx => hf.sliced x (hshell x hx))
    (fun x hx => hw.at (interior_subset (ht x hx))) hc ?_ ?_ y hy).1
  · intro x hx
    have e : ((mach L .off).g x)⁻¹ = (L.uncurry x).a := (hl.good _ _).1.inv_inv
    have hwv : wavePrincipal (L.uncurry x).a w.uncurry x =
        -(lower (L.uncurry x)) (WJ.j1 w.uncurry x) := by
      exact eq_neg_of_add_eq_zero_left (neg_eq_zero.mp (he x hx))
    rw [e, hwv, norm_neg]
    exact (lower (L.uncurry x)).le_opNorm (WJ.j1 w.uncurry x)
  · intro x hx
    simpa [Ground.j1, uncurry, Prod.ext_iff] using
      jet_rim hl.radius hw hs (ht x hx.1) hx.2

theorem depends_shell [PanelAPI] (hl : Coast false R P L) (hr : 0 < r)
    (hf : Efflux (mach L .off).g (-1) (Icc r R)) (h : IsLowerSet T) :
    PDE.Depends (mach L .off).g
      {x | x 0 ∈ T ∧ rad (sp x) ∈ Icc r R}
      {x | rad (sp x) = R} := by
  have hj (s : ℝ) : -1 * s ∈ Icc (-R) (-r) ↔ s ∈ Icc r R := by
    simp [and_comm]
  rw [show Icc r R = {s | -1 * s ∈ Icc (-R) (-r)} from
    Set.ext fun s => (hj s).symm] at hf
  have hd := PanelAPI.depends_radial h (zero_lt_one.trans_le hl.period)
    (period_metric hl) (by norm_num)
    (fun h => by linarith [h.2])
    (fun x _ => (cd_metric hl x).continuousAt.continuousWithinAt) hf
  simp only [radialZone, hj] at hd
  simpa only [neg_one_mul, neg_inj] using hd

theorem clear_real [PanelAPI] [PDE.FinitePropagation]
    (hl : Coast false R P L) (hr : 0 < r)
    (hf : Efflux (mach L .off).g (-1) (Icc r R))
    (hw : w.Class 2 univ) (hp : w.Per univ) (hs : InBall R w)
    (he : ∀ x, rad (sp x) ∈ Icc r R →
      (L.uncurry x).resid (WJ.j2 w.uncurry x) = 0) :
    InBall r w := by
  intro t x hx
  by_cases h : x ∈ outer R
  · exact hs t x h
  obtain ⟨k, hk⟩ := not_not.mp h
  rw [← hp t (mem_univ _) x k]
  rw [← uncurry_tx w]
  refine vanish_shell hl hf ?_ (depends_shell hl hr hf (T := univ) (fun _ _ _ _ => trivial))
    (by simp) hw (fun t _ => hs t) (fun z hz => he z hz.2) ⟨trivial, ?_⟩
  · exact fun _ hz => hz.2
  rw [sp_tx]
  exact ⟨(lt_of_not_ge (fun hh => hx ⟨k, hh⟩)).le, hk⟩

theorem jet2 (w : Ground (I → ℝ)) (x) :
    WJ.j2 w.uncurry x = w.j2 (x 0) (sp x) := by
  simp [WJ.j2, WJ.j1, uncurry, Ground.j2, Ground.j1]

theorem clear [PanelAPI] [PDE.FinitePropagation]
    (hl : Coast false R P L) (hr : 0.11 ≤ r) (_ : r ≤ R)
    (hf : Efflux (mach L .off).g (-1) (Icc r R))
    (hu : u.Class 2 univ) (hp : u.Per univ) (hs : InBall R u)
    (he : ∀ t x, rad x ∈ Icc r R → wcC L u t x = 0) :
    InBall r u := by
  refine InBall.of_pairing fun a => clear_real hl (by linarith) hf (Class_pairing hu a)
    (Per_pairing hp a) (hs.pairing a) ?_
  intro x hx
  rw [jet2, j2_pairing hu _ (mem_univ _), ← project_resid]
  change project _ (wcC L u _ _) = _
  rw [he _ _ hx, map_zero]

theorem no_delay_eq {e : Delay I} (hn : (mach L e).NoDelay) : (mach L .off).op = (mach L e).op := by
  rw [(show (mach L .off).NoDelay from rfl).op_eq_now, hn.op_eq_now]
  rfl

theorem feedback_clear [PanelAPI] [PDE.FinitePropagation]
    (hl : Coast false R P L) (hr : 0 < r)
    (hf : Efflux (mach L .off).g (-1) (Icc r R))
    {e : Delay I} (hn : (mach L e).NoDelay)
    (hX : X.Finite) :
    Feedback.Clear (mach L e) (fshop R) P (actRegion r X) := by
  intro z ht hz ho
  have hs : rad (sp z) ∈ Icc r R := by
    refine ⟨outside_region hX ho, ?_⟩
    have hz' : sp z ∉ outer R := hz.2
    rwa [mem_outer, torRad_eq hz.1.1, not_lt] at hz'
  obtain ⟨K, hK, hzk, hsub, a, ha⟩ :=
    depends_shell hl hr hf (isLowerSet_Iio P) z ⟨ht.2, hs⟩
  obtain ⟨y, -, hy⟩ := hK.exists_isMinOn ⟨_, hzk⟩ (continuous_apply 0).continuousOn
  obtain ⟨n, hn'⟩ := exists_nat_gt (max 0 (-y 0))
  have hm := mul_le_mul_of_nonneg_left hl.period (Nat.cast_nonneg (α := ℝ) n)
  have htime x (hx : x ∈ K) : x 0 ∈ interior (Icc (-(n * P)) P) := by
    rw [interior_Icc]
    exact ⟨lt_of_lt_of_le (by linarith [(max_lt_iff.mp hn').2]) (hy hx), (hsub hx).1⟩
  refine ⟨n, by exact_mod_cast (max_lt_iff.mp hn').1, fun w hw => ?_⟩
  refine vanish_shell hl hf (K := K) (fun _ hx => (hsub hx).2)
    (.compact hK a ha) htime hw.smooth (fun t h => (hw.fits t h).1.2) ?_ hzk
  have eq := no_delay_eq hn
  intro x hx
  have ht' := interior_subset (htime x hx)
  rw [jet2, uncurry, ← mach_off L hw.smooth ht', eq]
  exact hw.eqn _ ht' (mem_univ _)

/-! ### Forward tuning -/

theorem cold_three [GeometryAPI] [He.RenewalAPI] [DecidableEq I]
    (hl : Coast false R P L) (h1 : Icicle false R P L 1 α)
    (h2 : Icicle false R P L 32 α) (h3 : Icicle false R P L 40 α) :
    ∃ β < α, Icicle false R P L 1 β ∧ Icicle false R P L 32 β ∧ Icicle false R P L 40 β := by
  obtain ⟨a, ha, h1⟩ := He.RenewalAPI.strict hl.period hl.post.regular h1
  obtain ⟨b, hb, h2⟩ := He.RenewalAPI.strict hl.period hl.post.regular h2
  obtain ⟨c, hc, h3⟩ := He.RenewalAPI.strict hl.period hl.post.regular h3
  exact ⟨_, max_lt (max_lt ha hb) hc, h1.mono (by simp), h2.mono (by simp), h3.mono (by simp)⟩

def emptyFIR (I : Type) : FIR I := ⟨0, 0, 0⟩

theorem empty_firm : (emptyFIR I).Firm R P where
  nice :=
    ⟨fun _ => .zero, fun _ => .zero, fun _ _ => rfl, fun _ _ => rfl,
      fun _ => ⟨1, zero_lt_one, .zero⟩, fun _ => ⟨1, zero_lt_one, .zero⟩, fun _ _ => ⟨rfl,rfl⟩⟩
  held := by constructor <;> intro i <;> simp [emptyFIR, footprint_zero]

theorem board_boot [QualAPI] (hl : Coast false R P L)
    (hw : (mach L ((emptyFIR I).toDelay P)).Sol (fshop R) 32 (Icc 0 P) 0 w) :
    w.Class 23 (Ioo 0 P) := by
  refine Class.of_le (QualAPI.boot (s := 32) (L := L) (f := 0)
    (zero_lt_one.trans_le hl.period) (by decide) hw.smooth hw.wave
    ((hl.smooth.mono (subset_univ _)).of_le (by decide)) (fun t _ => hl.per t (mem_univ _))
    (fun t _ x => (hl.good t x).2) ?_ ?_ ?_) (by decide)
  · exact fun _ _ _ => contDiffAt_const
  · exact fun _ _ _ _ => rfl
  rw [no_delay_eq (e := (emptyFIR I).toDelay P) rfl]
  exact fun t ht => funext fun x => hw.eqn t ht (mem_univ x)

section Tune

variable [DecidableEq I] [PanelAPI] [GeometryAPI] [He.RenewalAPI] [QualAPI] [RegAPI]

variable (hl : Coast false R P L) (h1 : Icicle false R P L 1 α)
    (h2 : Icicle false R P L 32 α) (h3 : Icicle false R P L 40 α)

include hl h1 h2 h3

theorem board (hr : r ≤ R) (hX : X.Finite) :
    Feedback.Board (mach L ((emptyFIR I).toDelay P)) (fshop R) P α (actRegion r X) where
  post := post_firm hl empty_firm
  accepts := ⟨_, shop_accepts (back := false) hl.radius⟩
  cold := cold_three hl h1 h2 h3
  profile :=
    ⟨contDiff_iff_contDiffAt.mpr (fun _ =>
      (hl.smooth.of_le (show 100 ≤ base by decide)).at (mem_univ _)),
      fun t => hl.per t (mem_univ _)⟩
  span := rfl
  inner _ := rfl
  boot _ := board_boot hl
  isOpen := open_region hX
  sub := by
    intro x hx
    have h : rad (sp x) ≤ R := hx.1.le.trans hr
    have hc : sp x ∈ cube := mem_closedBall_zero_iff.mpr
      ((norm_le_rad _).trans (h.trans (radius_small hl.radius).le))
    exact ⟨⟨hc, subset_closure (mem_univ _)⟩, fun he => he (subset_copies _ h)⟩
  null := null_region hX

variable [StabilityAPI] [RunAPI] [PDE.FinitePropagation] [FeedbackAPI]

theorem play_zero {S : Set (Ground (I → ℝ))}
    (h0 : 0.11 ≤ r) (hr : r ≤ R)
    (hf : Efflux (mach L .off).g (-1) (Icc r R))
    (hX : X.Finite) (hp : Feedback.Play P (actRegion r X) S)
    (hs : ∀ s ∈ S, Profile base s) :
    ∃ d : FIR I, d.Firm R P ∧ d.Held (actRegion r X) ∧
      (∀ i, Profile ⊤ (d.sensor i)) ∧
      (∀ i < d.count, d.sender i ∈ S) ∧
      (mach L (d.toDelay P)).Zero (fshop R) P 32 α := by
  obtain ⟨d, hn, hh, he, ht, hs⟩ :=
    tune (zero_lt_one.trans_le hl.period) (hr.trans (radius_small hl.radius).le) hX
      (board hl h1 h2 h3 hr hX) (feedback_clear hl (by linarith) hf rfl hX) hp hs
  have hd : d.Firm R P := ⟨hn, hh.grow hr⟩
  exact ⟨d, hd, hh, ht, hs, zero_of_suppress (d := d.toDelay P) (l := mach L _)
    (by rfl) (post_firm hl hd) he⟩

theorem tune_zero :
    ∃ d : FIR I, d.Firm R P ∧ d.Nice P ⊤ ∧
      (mach L (d.toDelay P)).Zero (fshop R) P 32 α := by
  have hf : Efflux (mach L .off).g (-1) (Icc R R) := by
    rw [Icc_self]; exact hl.flux
  obtain ⟨d, hd, -, ht, hs, hz⟩ :=
    play_zero hl h1 h2 h3 hl.radius.1 le_rfl hf finite_empty
      (play (zero_lt_one.trans_le hl.period) (radius_small hl.radius).le)
      (fun _ h => h.1.profile.of_le le_top)
  refine ⟨d, hd, { hd.nice with profileSensor := ht, profileSender := fun i => ?_ }, hz⟩
  rcases lt_or_ge i d.count with hi | hi
  · exact (hs i hi).1.profile
  · rw [(hd.nice.zero i hi).2]
    exact Profile.zero

end Tune

/-! ## Backward stabilization

### Stability transfer through the Cauchy flux

Abstractly pair a slowly bounded past history for the second cycle against a
forward vector for the first. The flux relation lets us move the interface into
the past, advancing the testing vector by the same number of cycles. -/

theorem zero_from_pairing [DecidableEq I] [StabilityAPI] [He.RenewalAPI] [RunAPI]
    (hl : l.Post c P Machine.threshold) (hc : l.Cold c P 32 0) (hz : l.Zero c P 32 0)
    {m : Machine I} {b : Shop} (F : Phase (I → ℝ) → Phase (I → ℝ) → ℂ)
    (ht : ∀ x y, (c.state 20 0).mem x → (b.state 20 0).mem y →
      F x (m.monoMap b P y) = F (l.monoMap c P x) y)
    (hb : ∀ B : ℝ, ∃ D : ℝ, ∀ x y A, Phase.gauge 32 x A → Phase.gauge 32 y B →
      ‖F x y‖ ≤ D * A)
    (hd : ∀ y, (b.state 32 0).mem y → (∀ x, (c.state 32 0).mem x → F x y = 0) → y = 0) :
    m.Zero b P 32 0 := by
  obtain ⟨β, hβ, C, hg⟩ :=
    hl.grid (by norm_num) (by norm_num [Machine.threshold]) hc hz
  refine le_bot_iff.mp ?_
  intro y hy
  rw [Submodule.mem_bot]
  obtain ⟨h, ⟨B, hb'⟩, he, rfl⟩ := (Green.mem_past Shop.state_valid).mp hy
  have hs i (hi : i ≤ 0) : b.state 32 0 (h i) B := by
    simpa [Green.weight] using hb'.2 i hi
  obtain ⟨D, hD⟩ := hb B
  refine hd _ ⟨_, hs 0 le_rfl⟩ fun x hx => ?_
  have hx' := Shop.state_mem_of_le hx (show (20 : ℝ) ≤ 32 by norm_num)
  obtain ⟨A, hA⟩ := (Shop.state_mem.mp hx).2
  have step (n : ℕ) :
      F x (h 0) = F ((l.monoMap c P ^ n) x) (h (-n)) := by
    induction n with
    | zero => rw [pow_zero, Nat.cast_zero, neg_zero]; rfl
    | succ n ih =>
      have e : h (-n) = m.monoMap b P (h (-n - 1)) :=
        sub_eq_zero.mp (congrFun he (-n))
      rw [ih, e, ht, pow_succ', Nat.cast_succ, neg_add, ← sub_eq_add_neg]
      · rfl
      · exact hl.stationary.map_pow_mem hx' n
      · exact Shop.state_mem_of_le ⟨_, hs _ (by omega)⟩ (by norm_num)
  have t : Tendsto (fun n : ℕ => Real.exp (β * (n * P))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (.const_mul_atTop_of_neg hβ
      (.atTop_mul_const hl.stationary.pos tendsto_natCast_atTop_atTop))
  have t' := (((t.const_mul C).mul_const A).const_mul D)
  simp only [mul_zero, zero_mul] at t'
  apply norm_le_zero_iff.mp
  refine ge_of_tendsto t' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [step n]
  exact hD _ _ _ (hl.stationary.power_iff.mp hg.power n hn hx' hA)
    ((hs _ (by omega)).2)

open Micro

def cauchy (X : Phase (I → ℝ)) (x : V 3) : Jet1 (I → ℂ) :=
  (liftC (X.1 x), Fin.cons (liftC (X.2 x)) (fun i => liftC (pd i X.1 x)))

def testPair (q : DivLC I) (X Y : Phase (I → ℝ)) :=
  seam q (cauchy X) (cauchy Y)

def cauchyCost : ℝ := max (embedC 3 32) (embedC 3 (32 - 1))

theorem norm_cauchy {X : Phase (I → ℝ)} {A} (h : Phase.gauge 32 X A) (x) :
    ‖cauchy X x‖ ≤ cauchyCost * A := by
  have h1 : TorBall (sob 32) X.1 A := h.1
  have hcd : ContDiff ℝ 1 X.1 := h1.contDiff (k := 1) (by norm_num)
  have hb := (norm_liftC (X.1 x)).trans ((h1.norm_le_sob (by norm_num) x).trans
    (mul_le_mul_of_nonneg_right (show embedC 3 32 ≤ cauchyCost from le_max_left ..) h1.nonneg))
  have hs {f : V 3 → I → ℝ} (hf : TorBall (sob (32 - 1)) f A) :
      ‖liftC (f x)‖ ≤ cauchyCost * A :=
    (norm_liftC _).trans ((hf.norm_le_sob (by norm_num) x).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) hf.nonneg))
  rw [cauchy, Prod.norm_def]
  refine max_le hb ((pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hb)).mpr fun i => ?_)
  cases i using Fin.cases with
  | zero => exact hs h.2
  | succ i => exact hs (h1.pd_lower hcd i)

theorem bound_pair (hq : q.Nice P 2) (B : ℝ) :
    ∃ D, ∀ X Y A, Phase.gauge 32 X A → Phase.gauge 32 Y B →
      ‖testPair q X Y‖ ≤ D * A := by
  obtain ⟨C, hc⟩ := bound_charge hq (cauchyCost * B)
  refine ⟨C * cauchyCost, fun X Y A hx hy => ?_⟩
  unfold testPair seam
  rw [mul_assoc, mul_comm, ← mul_one (cauchyCost * A * C),
    show (1 : ℝ) = volume.real cube by rw [measureReal_def, volume_cube, ENNReal.toReal_one]]
  refine norm_setIntegral_le_of_norm_le_const isCompact_cube.measure_lt_top fun x h => ?_
  rcases lt_or_eq_of_le ((norm_nonneg _).trans (norm_cauchy hx x)) with ha | ha
  · exact hc _ ha x h _ _ (norm_cauchy hx x) (norm_cauchy hy x)
  · rw [norm_le_zero_iff.mp ((norm_cauchy hx x).trans_eq ha.symm), charge_zero,
      ← ha, norm_zero, zero_mul]

/-! ### Adjoint cycle identity

Apply Green to a homogeneous solution on the slab for each machine,
lifting to complex solutions (`cup`). In the bulk pairing only the
backward operator could have error, which is exterior, while forward
displacement vanishes up to the rim from outside. The seam terms must
therefore agree at the two ends of the slab. -/

def cup (w : Ground (I → ℝ)) : Ground (I → ℂ) := fun t x => liftC (w t x)

theorem cup_class (hw : w.Class 2 T) : (cup w).Class 2 T :=
  fun t ht x => (liftC (I := I)).contDiff.contDiffAt.comp _ (hw t ht x)

theorem cup_probe (w : Ground (I → ℝ)) (z : ℂ) :
    pairing (cup w) z = z.re • w := by
  funext t x i
  change (z * (w t x i : ℂ)).re = z.re * _
  simp

theorem cup_jet (hw : w.Class 2 T) {t} (ht : t ∈ T) :
    (cup w).j1 t = cauchy (w.pair t) := by
  funext x
  have h := (hw t ht x).differentiableAt (by decide)
  refine Prod.ext rfl (funext fun i => ?_)
  refine (pd_clm_comp (i := i) liftC h).trans ?_
  cases i using Fin.cases with
  | zero =>
    have h0 := (hasDerivAt_tx_left h).deriv
    simp only [uncurry_tx] at h0
    rw [← h0]; rfl
  | succ i =>
    rw [← pd_tx_right h]
    simp only [uncurry_tx]
    rfl

theorem cup_per (hw : l.Sol c 20 T 0 w) : (cup w).Per T := by
  intro t ht x n
  obtain ⟨_, h⟩ := (Shop.state_mem.mp (hw.pair_mem ht)).2
  exact congrArg liftC (TorBall.per h.1 x n)

theorem cup_zero {e : Delay I} (hw : (mach L e).Sol c 20 T 0 w)
    {y : V 4} (ht : y 0 ∈ T) (hx : sp y ∈ c.out) :
    (op L e (cup w)).uncurry y = 0 := by
  refine project_ext fun z => ?_
  rw [map_zero, uncurry, ← pairing_project, pairing_op, cup_probe, map_smul,
    Pi.smul_apply, Pi.smul_apply, hw.eqn _ ht hx]
  exact smul_zero _

theorem cup_safe (hw : l.Sol (fshop r) 20 T 0 w)
    (hr : r ∈ Icc 0.11 0.14) {y : V 4} (ht : y 0 ∈ T) (hx : sp y ∉ ball r) :
    (cup w).uncurry y = 0 := by
  have hx' : sp y ∈ closure (outer r) := by
    rwa [mem_closure_outer (radius_pos hr) (radius_small hr), ← not_lt, ← mem_ball]
  have h : w (y 0) (sp y) = 0 :=
    EqOn.closure (g := fun _ => 0) (fun x h => (hw.fits _ ht).1.2 x h)
      (hw.smooth.space ht).continuous continuous_const hx'
  rw [uncurry, cup, h, map_zero]

theorem pair_cycle [DecidableEq I] [RegAPI] [GeometryAPI] [RunAPI]
    (hq : q.Nice P 2) (hl : Coast false r P q.lc) (hm : Coast true r P q.back.lc)
    (hd : d.Firm r P) (X Y : Phase (I → ℝ))
    (hx : ((fshop r).state 20 0).mem X) (hy : ((bshop r).state 20 0).mem Y) :
    testPair q X ((mach q.back.lc (d.back.toDelay P)).monoMap (bshop r) P Y) =
    testPair q ((mach q.lc (d.toDelay P)).monoMap (fshop r) P X) Y := by
  have hP := zero_lt_one.trans_le hl.period
  have h0 := left_mem_Icc.mpr hP.le
  have h1 := right_mem_Icc.mpr hP.le
  have rl := (post_firm hl hd).stationary.ready (a := 0) (z := P)
  have rm := (post_firm hm (hd.back hP)).stationary.ready (a := 0) (z := P)
  obtain ⟨hu, e⟩ := rl.solve hP Delay.aligned_zero hx Shop.force_valid.zero_mem
  obtain ⟨hv, e'⟩ := rm.solve hP Delay.aligned_zero hy Shop.force_valid.zero_mem
  have hs : ∀ t x, (q.a t x).IsSymm := fun t x => (hl.good t x).1.isSymm
  have G := green_seam hq hs hd.nice_one hP le_rfl
    (cup_class hu.smooth) (cup_per hu) (cup_class hv.smooth) (cup_per hv)
  rw [cup_jet hu.smooth h1, cup_jet hu.smooth h0,
    cup_jet hv.smooth h1, cup_jet hv.smooth h0, e, e',
    rl.eq_cycle hP Delay.aligned_zero hu e, rm.eq_cycle hP Delay.aligned_zero hv e'] at G
  symm
  apply sub_eq_zero.mp
  refine G.symm.trans ?_
  apply sub_eq_zero.mpr
  refine setIntegral_congr_fun (show MeasurableSet (cell P) from meas) fun y hy => ?_
  rw [cup_zero hu hy.1 (mem_univ _), dotProduct_zero]
  by_cases h : sp y ∈ ball r
  · rw [cup_zero hv (revT_mem hy.1), dotProduct_zero]
    change sp (revT P y) ∈ ball r
    rwa [revT, sp_tx]
  · rw [cup_safe hu hl.radius hy.1 h, zero_dotProduct]

/-! ### Nondegeneracy on restriction states

For restriction data, zero detection inside the ball by test fields
implies vanishing everywhere by canonicity of extension. To detect
a backward state using the seam pairing, first take a forward test state
with displacement zero and test velocity; this detects backward
displacement. Then forward displacement tests detect backward velocity.
The pointwise seam algebra behind this is `charge_rest`, `charge_rest'`. -/

theorem test_states [ParaPhysAPI] (hr : r < 1/2)
    {f : V 3 → I → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : tsupport f ⊆ {x | rad x < r}) :
    ∃ g, EqOn g f cube ∧
      ((fshop r).state 32 0).mem (0, g) ∧
      ((fshop r).state 32 0).mem (g, 0) := by
  have hz x (hx : r < ‖x‖) : f x = 0 :=
    not_not.mp fun hn =>
      ((norm_le_rad _).trans_lt (hs (subset_tsupport _ hn))).not_ge hx.le
  let g := PDE.periodize f
  have hp : TPer g := PDE.isPeriodic_periodize f
  have he : EqOn g f cube := fun _ hx =>
    PDE.periodize_eq' hr hz ((mem_closedBall_zero_iff.mp hx).trans_lt (by linarith))
  have hm := tor_mem_smooth hp (PDE.contDiff_periodize hf hr hz)
  have fit : (fshop r).Fits 0 g := by
    refine ⟨funext fun x => ?_, fun x hx => ?_⟩
    · exact (Shop.inward_univ _).eqOn_extendPhys (by norm_num) (hm 32) (mem_univ x)
    · obtain ⟨k, hk⟩ := cube_shift x
      rw [← hp x k, he hk]
      exact not_not.mp fun hn => hx ⟨k, (show rad (x + grid k) < r from
        hs (subset_tsupport _ hn)).le⟩
  refine ⟨g, he, ?_, ?_⟩
  · obtain ⟨A, ha⟩ := hm (32-1)
    exact ⟨A, ⟨Shop.fits_zero, fit⟩,
      (torGauge_valid _).mono (torGauge_valid _).zero (TorBall.nonneg ha), ha⟩
  · obtain ⟨A, ha⟩ := hm 32
    exact ⟨A, ⟨fit, Shop.fits_zero⟩, ha,
      (torGauge_valid _).mono (torGauge_valid _).zero (TorBall.nonneg ha)⟩

theorem test_ext [PanelAPI] [ParaPhysAPI]
    (hr : r ∈ Icc 0.11 0.14)
    {a : V 3 → I → ℝ} {s B} (ha : TorBall (sob s) a B) (hc : (bshop r).Canon a)
    (h : ∀ g, ((fshop r).state 32 0).mem (0, g) →
      ((fshop r).state 32 0).mem (g, 0) →
      (∫ x in cube, liftC (g x) ⬝ᵥ liftC (a x)) = 0) :
    a = 0 := by
  have hgood : (bshop r).Good := shop_good (back := true) hr
  refine hc.symm.trans (hgood.out.extendPhys_zero ha.per ha.continuous
    (copies_eqOn ha.per (fun _ _ => rfl) ?_))
  intro x hx
  have hu : {y | rad y < r} ∈ 𝓝 x := (isOpen_lt continuous_rad continuous_const).mem_nhds hx
  have hs := radius_small hr
  have hn : cube ∈ 𝓝 x :=
    mem_of_superset hu (fun y hy => mem_closedBall_zero_iff.mpr
      ((norm_le_rad _).trans (le_of_lt (lt_trans hy hs))))
  refine detect isCompact_cube hn hu ha.continuous.continuousOn fun f hf _ hf' => ?_
  obtain ⟨g, he, hg, hg'⟩ := test_states hs hf hf'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero, ← integral_complex_ofReal, ← h g hg hg']
  refine setIntegral_congr_fun isCompact_cube.measurableSet fun y hy => ?_
  rw [he hy]
  simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]; rfl

theorem rest_cauchy (g : V 3 → I → ℝ) (x) :
    (cauchy (0,g) x).1 = 0 ∧ ∀ i : Fin 3, (cauchy (0,g) x).2 i.succ = 0 := by
  simp [cauchy, pd]

theorem pair_ext [PanelAPI] [ParaPhysAPI] (hr : r ∈ Icc 0.11 0.14)
    (ha : ∀ x, q.a 0 x 0 0 = -1)
    (Y : Phase (I → ℝ)) (hy : ((bshop r).state 32 0).mem Y)
    (h : ∀ X, ((fshop r).state 32 0).mem X → testPair q X Y = 0) :
    Y = 0 := by
  rcases Y with ⟨f, g⟩
  obtain ⟨A, ⟨hf, hg⟩, hf', hg'⟩ := hy
  have ef : f = 0 := by
    refine test_ext hr hf' hf.1 (fun b h1 _ => ?_)
    refine Eq.trans ?_ (h _ h1)
    refine setIntegral_congr_fun isCompact_cube.measurableSet fun x _ => ?_
    rw [charge_rest (ha x) (rest_cauchy b x).1 (rest_cauchy b x).2,
      dotProduct_comm]
    rfl
  subst f
  refine Prod.ext rfl (test_ext hr hg' hg.1 (fun b _ h2 => ?_))
  refine Eq.trans ?_ (h _ h2)
  refine setIntegral_congr_fun isCompact_cube.measurableSet fun x _ => ?_
  rw [charge_rest' (ha x) _ (rest_cauchy g x).1 (rest_cauchy g x).2]
  rfl

theorem back_zero [StabilityAPI] [He.RenewalAPI] [RunAPI] [RegAPI] [GeometryAPI]
    [PanelAPI] [ParaPhysAPI] [DecidableEq I]
    (hq : q.Nice P 2) (hl : Coast false r P q.lc) (hm : Coast true r P q.back.lc)
    (hd : d.Firm r P) (hc : Icicle false r P q.lc 32 0)
    (hz : (mach q.lc (d.toDelay P)).Zero (fshop r) P 32 0) :
    (mach q.back.lc (d.back.toDelay P)).Zero (bshop r) P 32 0 :=
  zero_from_pairing (post_firm hl hd) hc hz (testPair q) (pair_cycle hq hl hm hd)
    (bound_pair hq) (pair_ext hl.radius (fun x => (hl.good 0 x).2))

end Floor

open Floor Micro

public theorem makeFloorAPI [PanelAPI] [GeometryAPI] [He.RenewalAPI] [QualAPI] [RegAPI]
    [StabilityAPI] [RunAPI] [PDE.FinitePropagation] [FeedbackAPI] [ParaPhysAPI] :
    FloorAPI where
  post_high hl hd hr := post_high hl hd hr
  closer hd hd' := closer hd.nice (hd'.mono fun h => h.nice)
  op_eq _ _ hd hP hu := funext fun t => op_apply hd hP hu (.inl rfl) (mem_univ t)
  slab_op_eq _ _ hd hP hu := op_apply hd hP hu (.inr rfl)
  profile := act_profile
  in_ball := act_in
  twist hd hP hu t := funext fun x =>
    act_shift hd hP (fun s y => congrFun (hu s) y) t x
  price := act_price
  iso hd hP hb := act_iso hd hP hb
  slab_ibp := slab_ibp
  slab_green := slab_green
  clear := clear
  tune hl h1 h2 h3 := tune_zero hl h1 h2 h3
  play hl h1 h2 h3 := play_zero hl h1 h2 h3
  back_zero := back_zero

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Storm.makeFloorAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Storm
