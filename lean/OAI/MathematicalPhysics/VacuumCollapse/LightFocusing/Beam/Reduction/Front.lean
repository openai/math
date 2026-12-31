module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Physical
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.GrowAPI
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.MatRoot
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.TurnForms
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Auxiliary.ReductionOverlap
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionAuxDeriv
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.AxisSplits
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Lift
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFE.CartanTransformPull
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.VRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CEFEPolynomial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSymm
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Constraint seed lift

The main result `seed_lift` constructs the launch braid: this reduces
`Grows` to the readback and propagation problem for trails starting
on certified seeds. The construction has two parts.

* Choose synchronous extension to compute exact seed values from
  any sheet and certify them geometrically.
* Express those values in triangular form for a braid; compute the
  principal front (the polarization lift).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.CEFE.Wave

namespace Lift
open SmoothBranching.Extensions
open scoped SmoothBranching.PolyFamily SmoothBranching.VRing

open _root_.Matrix SmoothBranching.Micro Birth
variable {Y : Mfd 3} [Pack Y] (b : Auxiliary Y)

/-!
## Synchronous coframe extension for given slice data

To lift ADM data to spatial Palatini values, we need only a first-order
extension in time. The synchronous coframe constructed here realizes
the given ADM data. In a fixed reference frame on each disk, we choose
its initial spatial coframe by a symmetric square root. This prescription
is smooth, equivariant for rotations of the reference frame, and reduces
to the spatial background coframe for the background data.
-/

section

open _root_.Filter
open SmoothBranching.Constraint (Pair)

/-- Linear part of the inclusion as a block. -/
def panel (F : Mat 3 3) := block F - block (0 : Mat 3 3)

lemma lin_panel : IsLinearMap ℝ panel where
  map_add X Y := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [panel]
  map_smul r X := by
    ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp [panel]

def panelL : Mat 3 3 →L[ℝ] Mat 4 4 :=
  lin_panel.mk' panel |>.toContinuousLinearMap

lemma deriv_block (B) : HasFDerivAt block panelL B := by
  have e : block = fun X => panelL X + block 0 :=
    funext fun _ => (sub_add_cancel ..).symm
  rw [e]
  exact panelL.hasFDerivAt.add_const _

lemma adapt_block {B : Mat 3 3} (h : B.det ≠ 0) : Adapt (block B) where
  det := by rwa [block_det]
  dt := by rw [← block_inv _ h]; simp [timelike, mdot, CEFE.dot, tail]; norm_num [sum3]
  hor := rfl

section Sync

variable (B K : V 3 → Mat 3 3)

def sync (z : V 4) : Mat 4 4 := block (B (sp z) + z 0 • K (sp z))

lemma sync_tx (t x) : sync B K (tx t x) = block (B x + t • K x) := rfl

lemma sync_zero (x) : sync B K (tx 0 x) = block (B x) := by simp [sync_tx]

variable {B K}

lemma cd_sync (h : ContDiff ℝ ∞ B) (g : ContDiff ℝ ∞ K) : ContDiff ℝ ∞ (sync B K) :=
  cd_block.comp ((h.comp contDiff_sp).add ((contDiff_apply ℝ ℝ 0).smul (g.comp contDiff_sp)))

variable {x : V 3}

lemma pd_sync_dt (h : DifferentiableAt ℝ (sync B K) (tx 0 x)) :
    pd 0 (sync B K) (tx 0 x) = panel (K x) := by
  have d : HasDerivAt (fun t : ℝ => B x + t • K x) (K x) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (K x)).const_add (B x)
  exact (hasDerivAt_tx_left h).unique ((deriv_block _).comp_hasDerivAt _ d)

lemma pd_sync_sp (h : DifferentiableAt ℝ (sync B K) (tx 0 x))
    (g : DifferentiableAt ℝ B x) (i) :
    pd i.succ (sync B K) (tx 0 x) = panel (pd i B x) := by
  rw [← pd_tx_right h]
  simp only [sync_zero]
  exact ((deriv_block _).comp x g.hasFDerivAt).pd

-- Torsion-free identifies the spatial boost (up to rotation in time).

lemma mixed (h : DifferentiableAt ℝ (sync B K) (tx 0 x))
    (g : DifferentiableAt ℝ B x) {a} (ht : torsionAt (sync B K) (tx 0 x) a = 0)
    (i : Fin 3) :
    (a i.succ).1 = (K x).col i + cross (a 0).2 ((B x).col i) := by
  have e := torsion_symm h ht i.succ 0
  rw [pd_sync_dt h, pd_sync_sp h g, sync_zero] at e
  replace e := congrArg tail e
  convert e using 1
  · vring
  · vring

lemma cross_skew (a b c) :
    a ⬝ᵥ cross c b + b ⬝ᵥ cross c a = 0 := by
  simp only [dotProduct, Fin.sum_univ_three]
  vring

lemma symm_data [SecondAPI] {g : V 4 → Mat 4 4} {t}
    (hg : Coord.IsMetricAt 1 g (tx t x)) : (Coord.sliceData g t x).2.IsSymm :=
  Coord.second_symm hg (contDiffAt_const.tx contDiffAt_id) _

lemma sync_second [SecondAPI] (h : ContDiff ℝ ∞ B) (g : ContDiff ℝ ∞ K)
    (hd : ∀ x, (B x).det ≠ 0) (hs : ((B x)ᵀ * K x).IsSymm) :
    (Coord.sliceData (coMetric (sync B K)) 0 x).2 = (B x)ᵀ * K x := by
  let a := spinOf (sync B K) (tx 0 x)
  have ha (y) : Adapt (sync B K (tx 0 y)) := by
    rw [sync_zero]; exact adapt_block (hd _)
  have ht := torsion_zero (ha x).det
  have cd : ContDiffAt ℝ 1 (sync B K) (tx 0 x) :=
    (cd_sync h g).contDiffAt.of_le (by decide)
  have sym := symm_data (coMetric_good cd (ha x).det)
  have e (i j) : (Coord.sliceData (coMetric (sync B K)) 0 x).2 i j =
      ((B x)ᵀ * K x) i j + (B x).col j ⬝ᵥ cross (a 0).2 ((B x).col i) := by
    have dm := cd.differentiableAt (by simp)
    rw [boost_slice dm (Eventually.of_forall ha) ht, sync_zero]
    change boostRead (legsSp _) (tail a) i j = _
    rw [boost_legsSp]
    change (B x).col j ⬝ᵥ (a i.succ).1 = _
    rw [mixed dm (h.differentiable (by simp) _) ht, dotProduct_add, hs.apply]
    rfl
  ext i j
  linarith only [sym.apply i j, hs.apply i j, e i j, e j i,
    cross_skew ((B x).col i) ((B x).col j) (a 0).2]

lemma sync_first :
    (Coord.sliceData (coMetric (sync B K)) 0 x).1 = (B x)ᵀ * B x := by
  change sliceMetric (pull _ _) = _
  rw [sync_zero]
  ext i j
  change (pull _ _) i.succ j.succ = _
  simp [pull, mul_apply, Fin.sum_univ_succ, eta]

end Sync

lemma gram_base (x) : (b.F x)ᵀ * b.F x = (base b x).1 := by
  rw [b.F_chol]; exact cholesky_spec (b.sliced _).sliceMetric_posDef

lemma legsp_adapt {m : Mat 4 4} (h : Adapt m) :
    tail (colegs m) = legsSp (sliceMetric m) := by
  ext i j
  cases j using Fin.cases
  · exact hor_zero h i
  · rfl

lemma legsp_base (x) : tail (colegs (b.e (tx 0 x))) = legsSp (b.F x) := by
  rw [legsp_adapt (b.adapt _), b.e_init]

abbrev Domain := V 3 × Mat 3 3

/-- Relative metric. Input: position and additive perturbation of the
spatial metric (coordinate components). Use symmetric part so we are
smooth on an ambient open set. -/
def rel (z : Domain) : Mat 3 3 := 1 + pull (symmMat z.2) (b.F z.1)⁻¹
def S (z : Domain) := matRoot (rel b z)
def B (z : Domain) := S b z * b.F z.1

def Safe (z : Domain) : Prop := (rel b z).PosDef

lemma cd_rel : ContDiff ℝ ∞ (rel b) := by
  have d := (b.F_cd.matrix_inv (fun _ => (b.F_pos _).ne')).comp
    (contDiff_fst (F := Mat 3 3))
  have s : ContDiff ℝ ∞ (fun z : Domain => symmMat z.2) :=
    (contDiff_const (c := (2:ℝ)⁻¹)).smul (contDiff_snd.add contDiff_snd.matrix_transpose)
  exact contDiff_const.add ((d.matrix_transpose.matrix_mul s).matrix_mul d)

lemma rel_zero (x) : rel b (x,0) = 1 := by simp [rel, pull]

lemma safe_near (x) : ∀ᶠ z in 𝓝 (x,0), Safe b z := by
  have p : (rel b (x,0)).PosDef := by rw [rel_zero]; exact PosDef.one
  refine ((cd_rel b).continuous.continuousAt.eventually p.eventually_symm).mono fun z h => h ?_
  apply Matrix.isSymm_one.add
  apply Matrix.IsSymm.pull
  exact isSymm_symmMat _

lemma S_zero (x) : S b (x,0) = 1 := by rw [S, rel_zero, matRoot_one]

lemma B_zero (x) : B b (x,0) = b.F x := by rw [B, S_zero, Matrix.one_mul]

lemma S_per (δ) : TPer (fun x => S b (x,δ)) := by
  intro x k
  simp only [S, rel, b.F_per x k]

lemma B_per (δ) : TPer (fun x => B b (x,δ)) := by
  intro x k
  simp only [B, S_per _ _ x k, b.F_per x k]

variable {b}

lemma Safe.cd_S {z} (h : Safe b z) : ContDiffAt ℝ ∞ (S b) z :=
  (matRoot_cd h).comp z (cd_rel b).contDiffAt

lemma Safe.cd_B {z} (h : Safe b z) : ContDiffAt ℝ ∞ (B b) z :=
  h.cd_S.matrix_mul (b.F_cd.comp contDiff_fst).contDiffAt

lemma Safe.det {z} (h : Safe b z) : (B b z).det ≠ 0 := by
  rw [B, det_mul]
  exact mul_ne_zero (matRoot_pos h).det_ne (b.F_pos _).ne'

variable (b)

def graph (d : Pair) (x : V 3) : Domain := (x, (d x).1 - (base b x).1)

def belt (d : Pair) := B b ∘ graph b d
def rate (d : Pair) (x : V 3) := (belt b d x)⁻¹ᵀ * (d x).2

def extension (d : Pair) := sync (belt b d) (rate b d)

lemma graph_base (x) : graph b (base b) x = (x,0) := by simp [graph]

lemma belt_base (x) : belt b (base b) x = b.F x := by
  rw [belt, Function.comp_apply, graph_base, B_zero]

variable [SecondAPI] {d : Pair}

namespace Proper

variable (h : Proper d)
include h

lemma cd_graph : ContDiff ℝ ∞ (graph b d) :=
  contDiff_id.prodMk (h.cd.fst.sub (proper_base b).cd.fst)

lemma rel_graph (x) : rel b (graph b d x) = pull (d x).1 (b.F x)⁻¹ := by
  have s := (h.valid.1 x).1.sub ((proper_base b).valid.1 x).1
  simp only [rel, graph, symmMat_of_isSymm s, sub_pull]
  have g : pull (base b x).1 (b.F x)⁻¹ = 1 := by
    have e : pull 1 (b.F x) = (base b x).1 := by rw [pull, Matrix.mul_one, gram_base]
    rw [← e, pull_pull_inv _ (b.F_pos x).ne']
  rw [g, add_sub_cancel]

lemma safe (x) : Safe b (graph b d x) := by
  rw [Safe, h.rel_graph]
  exact (h.valid.2 x).pull_of_det_ne (mat_inv_det_ne (b.F_pos _).ne')

lemma belt_det (x) : (belt b d x).det ≠ 0 := (h.safe b x).det

lemma cd_belt : ContDiff ℝ ∞ (belt b d) :=
  contDiff_iff_contDiffAt.mpr fun x => (h.safe b x).cd_B.comp x (h.cd_graph b).contDiffAt

lemma cd_rate : ContDiff ℝ ∞ (rate b d) :=
  ((h.cd_belt b).matrix_inv (h.belt_det b)).matrix_transpose.matrix_mul h.cd.snd

lemma cd_ext : ContDiff ℝ ∞ (extension b d) :=
  cd_sync (h.cd_belt b) (h.cd_rate b)

lemma adapt (x) : Adapt (extension b d (tx 0 x)) := by
  rw [extension, sync_zero]
  exact adapt_block (h.belt_det b x)

lemma per_belt : TPer (belt b d) := by
  intro x k
  simp only [belt, Function.comp_apply, graph, h.per x k, (proper_base b).per x k]
  exact B_per b _ x k

lemma per_ext (t) : TPer (fun x => extension b d (tx t x)) := by
  intro x k
  simp only [extension, sync_tx, rate, h.per_belt b x k, h.per x k]

lemma data : Coord.sliceData (coMetric (extension b d)) 0 = d := by
  funext x
  rw [extension]
  apply Prod.ext
  · rw [sync_first]
    change (S _ _ * b.F x)ᵀ * (S _ _ * b.F x) = _
    rw [S, h.rel_graph]
    exact root_gram (b.F_pos _).ne' (h.valid.2 _)
  · have e : (belt b d x)ᵀ * rate b d x = (d x).2 := by
      rw [rate, ← Matrix.mul_assoc, ← transpose_mul, mat_inv_mul (h.belt_det b x),
        transpose_one, Matrix.one_mul]
    rw [sync_second (h.cd_belt b) (h.cd_rate b) (h.belt_det b), e]
    rw [e]
    exact (h.valid.1 x).2

end Proper

omit [SecondAPI] in
lemma legsp_ext (x) :
    tail (colegs (extension b d (tx 0 x))) = legsSp (belt b d x) := by
  rw [extension, sync_zero]; rfl

-- Synchronous gauge needn't match the spacetime background, even for
-- background data; but spatial legs and spatial spin match.

lemma base_spin (x) :
    tail (spinOf (extension b (base b)) (tx 0 x)) = tail (b.γ (tx 0 x)) := by
  have h := proper_base b
  apply spin_sp_eq (b.F_pos x).ne' ((h.cd_ext b).differentiable (by simp) _)
    (b.e_cd.differentiable (by simp) _) (Eventually.of_forall (h.adapt b))
    (Eventually.of_forall fun _ => b.adapt _)
  · rw [legsp_ext, belt_base]
  · exact Eventually.of_forall fun y => by rw [legsp_ext, belt_base, legsp_base]
  · rw [h.data, show coMetric b.e = b.G from funext b.metric]
    rfl

end

/-!
## Lifting a constraint sheet to coherent seeds

We use the synchronous coframe extension to compute spatial spin
and check the Palatini constraints. For coherence, transform the
extension across charts as a coframe with an internal rotation.
Spatial spin transforms as a connection; the difference from the
background transforms tensorially.
-/

section

open Pack _root_.Filter
open SmoothBranching.Constraint (Pair)

lemma lin_legs : IsLinearMap ℝ legsSp where
  map_add X Y := by ext i j; cases j using Fin.cases <;> simp [legsSp, tail, colegs]
  map_smul r X := by ext i j; cases j using Fin.cases <;> simp [legsSp, tail, colegs]

lemma rotate_legs (R F) : rotate R (legsSp F) = legsSp (rotate R F) := by
  rw [legsSp, ← tail_rotate, rotate_colegs, rotate_mat4,
    ← block_transpose, ← block_mul, ← block_mul, rotate_mat3]
  rfl

lemma spPull_legs (F G) : spPull F (legsSp G) = legsSp (G * F) := by
  rw [legsSp, ← tail_pull₁_block, ← colegs_mul, ← block_mul]
  rfl

def lo (z : Domain) : LegSp := legsSp (S b z - 1)

def toAux (x : V 3) (a : Spin) : Spin := pull₁ (b.P x)⁻¹ a

def spatial (x : V 3) (a : Spin) : SpinSp := tail (toAux b x a)

def delta (d : Pair) (x : V 3) : Spin := spinOf (extension b d) (tx 0 x) - b.γ (tx 0 x)

/-- Spatial leg and spin differences from the background, converted to
auxiliary components. -/
def seed (d : Pair) : Bud where
  e x := lo b (graph b d x)
  a x := spatial b x (delta b d x)

lemma spatial_eq (x a) : spatial b x a = spPull (b.F x)⁻¹ (tail a) := by
  rw [spatial, toAux, b.P_inv, tail_pull₁_block]

lemma cut (d) :
    sample b (seed b d).e (seed b d).a = sap (extension b d) (spinOf (extension b d)) 0 := by
  funext x
  simp only [sample, seed, sap, lo, spPull_legs, legsp_base, legsp_ext]
  apply Prod.ext
  · dsimp only
    rw [← lin_legs.map_add, sub_mul, Matrix.one_mul, add_sub_cancel]
    rfl
  · dsimp only
    rw [spatial_eq, ← spPull_mul, mat_inv_mul (b.F_pos x).ne', spPull_one]
    exact add_sub_cancel ..

lemma lo_per (δ) : TPer (fun x => lo b (x,δ)) := by
  intro x k
  simp only [lo, S_per b δ x k]

lemma lo_zero (x) : lo b (x,0) = 0 := by
  rw [lo, S_zero, sub_self]
  exact lin_legs.map_zero

variable {b}

lemma Safe.cd_lo {z} (h : Safe b z) : ContDiffAt ℝ ∞ (lo b) z :=
  (lin_legs.mk' _).toContinuousLinearMap.contDiff.contDiffAt.comp z
    (h.cd_S.sub contDiffAt_const)

lemma cd_spatial : ContDiff ℝ ∞ (Function.uncurry (spatial b)) := by
  unfold Function.uncurry spatial toAux
  poly_fam [Auxiliary.P]
  · exact (b.P_cd.comp contDiff_fst).contDiffAt
  · exact (b.P_pos _).ne'

variable [SecondAPI] {d : Pair} {D : Set Y}

omit [SecondAPI] in
lemma of_sheet (h : Sheet (b.folio D) d) : Proper d := ⟨h.valid, h.cd, h.per⟩

lemma cert [CurvatureAPI] [CoreAPI] (h : Sheet (b.folio D) d) :
    Certified b D (sample b (seed b d).e (seed b d).a) := by
  intro i x hx
  refine ⟨d x, ?_, h.fixed hx⟩
  have p := of_sheet h
  rw [cut]
  exact sprouts_spin ((p.cd_ext b).contDiffAt) (Eventually.of_forall (p.adapt b))
    d (p.data b) h.valid (h.solved hx)

section

variable (h : Sheet (b.folio D) d) {i j : Disk Y} {x : V 3}
include h

lemma S_coh (hx : Overlap i j 0.52 x) :
    rotate (b.rot i j x) (S b (graph b d (move i j x))) = S b (graph b d x) := by
  have r := b.rot_overlap (hx.mono (by norm_num))
  simp only [S, (of_sheet h).rel_graph, rotate_mat3]
  exact root_change (b.F_pos _).ne' (b.F_pos _).ne' r.1 (b.F_cross i j x) (h.consistent hx).1

lemma belt_coh (hx : Overlap i j 0.52 x) :
    b.rot i j x * belt b d (move i j x) * jmat i j x = belt b d x := by
  have k := hx.mono (by norm_num : (0.52 : ℝ) ≤ 1)
  change _ * (S _ _ * b.F (move i j x)) * _ = S _ _ * b.F x
  rw [← S_coh h hx, rotate_mat3, Matrix.mul_assoc _ _ (b.F x), b.F_move k]
  simp only [Matrix.mul_assoc]

lemma rate_coh (hx : Overlap i j 0.52 x) :
    b.rot i j x * rate b d (move i j x) * jmat i j x = rate b d x := by
  have hd := (of_sheet h).belt_det b
  have e := inverse_basis (hd x) (hd _) (b.rot_overlap (hx.mono (by norm_num))).1 (belt_coh h hx)
  rw [rate, rate, ← (h.consistent hx).2, pull]
  rw [Matrix.mul_assoc (jmat _ _ _)ᵀ, ← Matrix.mul_assoc _ (jmat _ _ _)ᵀ,
    ← transpose_mul, ← e, transpose_mul, transpose_transpose]
  simp only [Matrix.mul_assoc]

lemma ext_coh {z} (hz : Overlap i j 0.52 (sp z)) :
    block (b.rot i j (sp z)) * extension b d (trip i j z) * jacmat (trip i j) z =
      extension b d z := by
  rw [trip_jac, ← tx_sp z, sp_tx, trip_tx, extension, sync_tx, sync_tx,
    ← block_mul, ← block_mul, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul,
    belt_coh h hz, rate_coh h hz]

lemma delta_coh (hx : Overlap i j 0.52 x) :
    (b.clutch i j).p₁ (tx 0 x) (delta b d (move i j x)) = delta b d x := by
  have hz : Overlap i j 0.52 (sp (tx 0 x)) := hx
  have k := hz.mono (by norm_num : (0.52 : ℝ) ≤ 1)
  have p := of_sheet h
  have e : spinOf (extension b d) (tx 0 x) =
      (b.clutch i j).connection (tx 0 x) (spinOf (extension b d) (trip i j (tx 0 x))) := by
    refine Clutch.spin (m := extension b d) (b.clutch_ok k)
      ((p.cd_ext b).differentiable (by simp) _) ?_ (p.adapt b x).det
      ((Auxiliary.overlap_sp hz).mono fun _ hw => (ext_coh h hw).symm)
    change (extension b d (trip i j (tx 0 x))).det ≠ 0
    rw [trip_tx]
    exact (p.adapt b _).det
  rw [delta, delta, e, b.γ_clutch k, trip_tx, Clutch.connection, Clutch.connection,
    sub_sub_sub_cancel_right]
  funext i
  rw [Pi.sub_apply, Clutch.p₁, (Cov.lin_pull₁ (E := LorAlg) _).map_sub,
    Pi.sub_apply, map_sub]
  rfl

lemma spin_coh : b.Coh 0.52 (seed b d).a := by
  intro i j x hx
  have k : Overlap i j 1 (sp (tx 0 x)) := hx.mono (by norm_num)
  rw [seed]; dsimp only
  rw [spatial, spatial, ← tail_rotate]
  congr 1
  apply pull₁_inj (b.P_pos x).ne'
  have e := b.clutch_pull₁ k (toAux b (move i j x) (delta b d (move i j x)))
  rw [trip_tx, sp_tx, sp_tx] at e
  rw [← e, toAux, pull₁_cancel (b.P_pos _).ne', delta_coh h hx,
    toAux, pull₁_cancel (b.P_pos _).ne']

lemma reg : (seed b d).Reg b := by
  have p := of_sheet h
  constructor
  · exact contDiff_iff_contDiffAt.mpr fun x => (p.safe b x).cd_lo.comp x
      (p.cd_graph b).contDiffAt
  · refine contDiff_iff_contDiffAt.mpr fun x => ?_
    have s := cd_spinOf (p.cd_ext b).contDiffAt (p.adapt b x).det
    have u : ContDiffAt ℝ ∞ (delta b d) x :=
      (s.sub b.γ_cd.contDiffAt).comp x (contDiffAt_const.tx contDiffAt_id)
    dsimp only [seed]
    have v := (cd_spatial (b := b)).contDiffAt.comp x (contDiffAt_id.prodMk u)
    simpa only [Function.comp_def, Function.uncurry, id_eq] using v
  · intro x k
    simp only [seed, graph, h.per x k, (proper_base b).per x k]
    exact lo_per b _ x k
  · intro x k
    simp only [seed, delta, spin_per (p.per_ext b) 0 x k, b.γ_per 0 x k,
      spatial_eq, b.F_per x k]
  · intro i j x hx
    have r := b.rot_overlap (hx.mono (by norm_num))
    simp only [seed, lo, rotate_legs, map_sub, S_coh h hx]
    rw [rotate_mat3, Matrix.mul_one, r.right]
  · exact spin_coh h

end

end

/-!
## Weaving Palatini seeds from ADM jets

In the synchronous extension, leg values at the slice depend only
on the spatial metric. Spin additionally depends affinely on the
second fundamental form and first derivatives of the spatial metric.
Here we write the lift in this triangular form.
-/

section

open _root_.Filter
open SmoothBranching.Constraint

-- Second fundamental form + first derivatives of `graph`.
-- On actual data, this splits as `basis` (base value) plus
-- `driver` (a linear function of jet change).

abbrev Driver := Mat 3 3 × (Fin 3 → Domain)

def basis (x : V 3) : Driver := ((base b x).2, fun i => (Pi.single i 1, 0))

def driver (j : Change.Jet) : Driver := (j.1.2, fun i => (0, j.2 i))

abbrev Velocities := Mat 3 3 × (Fin 3 → Mat 3 3)

/-- Slice time and space derivatives of spatial coframe. -/
def speed (z : Domain) (w : Driver) : Velocities :=
  ((B b z)⁻¹ᵀ * w.1, fun i => fderiv ℝ (B b) z (w.2 i))

def legJet (v : Velocities) : Frm Leg :=
  fun i => colegs (panel (CEFE.join v.1 v.2 i))

-- Torsion debt to be paid by the spin connection.

def debt (v : Velocities) : Two (V 4) := -d₁ (legJet v)

def feed (z : Domain) (w : Driver) : Spin :=
  untwist (block (B b z)) (debt (speed b z w))

lemma lin_driver : IsLinearMap ℝ driver where
  map_add _ _ := Prod.ext rfl (funext fun _ => Prod.ext (zero_add _).symm rfl)
  map_smul _ _ := Prod.ext rfl (funext fun _ => Prod.ext (smul_zero _).symm rfl)

lemma lin_speed (z) : IsLinearMap ℝ (speed b z) where
  map_add w u := Prod.ext (Matrix.mul_add ..)
    (funext fun i => map_add (fderiv ℝ (B b) z) (w.2 i) (u.2 i))
  map_smul r w := Prod.ext (Matrix.mul_smul ..)
    (funext fun i => map_smul (fderiv ℝ (B b) z) r (w.2 i))

lemma join_succ {α : Type} (u : α) (v) (i : Fin 3) : CEFE.join u v i.succ = v i :=
  congrFun (tail_join ..) i

lemma lin_legJet : IsLinearMap ℝ legJet where
  map_add x y := by
    funext i
    cases i using Fin.cases <;>
      simp only [legJet, Pi.add_apply, Prod.fst_add, Prod.snd_add, join_zero, join_succ,
        lin_panel.map_add] <;> rfl
  map_smul r x := by
    funext i
    cases i using Fin.cases <;>
      simp only [legJet, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, join_zero, join_succ,
        lin_panel.map_smul] <;> rfl

lemma lin_debt : IsLinearMap ℝ debt := by
  have d : IsLinearMap ℝ (fun u : Frm Leg => -d₁ u) := by poly_fam
  exact (IsLinearMap.comp d lin_legJet : _)

lemma lin_feed (z) : IsLinearMap ℝ (feed b z) :=
  (IsLinearMap.comp (untwist_linear (block (B b z))) (IsLinearMap.comp lin_debt (lin_speed b z)) : _)

lemma lin_spatial (x) : IsLinearMap ℝ (spatial b x) where
  map_add a c := congrArg tail ((Cov.lin_pull₁ _).map_add a c)
  map_smul r a := congrArg tail ((Cov.lin_pull₁ _).map_smul r a)

def read (x : V 3) (a : Spin) := coords (spatial b x a)

lemma lin_read (x) : IsLinearMap ℝ (read b x) :=
  (IsLinearMap.comp coords.isLinear (lin_spatial b x) : _)

def bias (z : Domain) := read b z.1 (feed b z (basis b z.1) - b.γ (tx 0 z.1))

lemma lin_lead (z) : IsLinearMap ℝ (fun j => read b z.1 (feed b z (driver j))) :=
  (IsLinearMap.comp (lin_read b z.1) (IsLinearMap.comp (lin_feed b z) lin_driver) : _)

def lead (z) := ((lin_lead b z).mk' _).toContinuousLinearMap

lemma lead_apply (z j) : lead b z j = read b z.1 (feed b z (driver j)) := rfl

variable {b}

lemma cd_feed {z} (s : Safe b z) {w} (h : ContDiffAt ℝ ∞ w z) :
    ContDiffAt ℝ ∞ (fun z => feed b z (w z)) z := by
  have v : ContDiffAt ℝ ∞ (fun z => speed b z (w z)) z :=
    ((s.cd_B.matrix_inv s.det).matrix_transpose.matrix_mul h.fst).prodMk
      (contDiffAt_pi.mpr fun i => (s.cd_B.fderiv_right le_rfl).clm_apply
        (contDiffAt_pi.mp h.snd i))
  unfold feed
  exact cd_untwist (cd_block.contDiffAt.comp z s.cd_B)
    ((adapt_block s.det).det)
    ((lin_debt.mk' _).toContinuousLinearMap.contDiff.contDiffAt.comp z v)

lemma cd_read {z : Domain} {a} (h : ContDiffAt ℝ ∞ a z) :
    ContDiffAt ℝ ∞ (fun z => read b z.1 (a z)) z := by
  have u := (cd_spatial (b := b)).contDiffAt.comp z (contDiffAt_fst.prodMk h)
  simp only [Function.comp_def, Function.uncurry] at u
  exact coords.contDiff.contDiffAt.comp z u

variable (b)

lemma cd_lead : ContDiffOn ℝ ∞ (lead b) {z | Safe b z} := by
  rw [contDiffOn_clm_apply]
  intro j
  simp only [lead_apply]
  exact fun _ s => (cd_read (cd_feed s contDiffAt_const)).contDiffWithinAt

lemma feed_per (δ) : TPer (fun x => feed b (x,δ)) := by
  intro x k
  funext w
  have e : fderiv ℝ (B b) (x + grid k, δ) = fderiv ℝ (B b) (x,δ) := by
    let v : Domain := (grid k, 0)
    have t : (fun z => B b (z + v)) = B b := by
      ext1 ⟨y,c⟩
      change B b (_, c + 0) = _
      rw [add_zero]
      exact B_per b c y k
    rw [show (x + grid k, δ) = (x,δ) + v from Prod.ext rfl (add_zero _).symm,
      ← fderiv_comp_add_right, t]
  simp only [feed, speed, B_per b δ x k, e]

lemma read_per : TPer (read b) := by
  intro x k
  funext a
  simp only [read, spatial_eq, b.F_per x k]

lemma along_lead : Along (lead b) where
  cd_near x := (safe_near b x).eventually_nhds.mono fun _ h => (cd_lead b).contDiffAt h
  per δ x k := by
    apply ContinuousLinearMap.ext
    intro j
    simp only [lead_apply, read_per b x k, feed_per b δ x k]

variable [SecondAPI]

lemma along_bias : Along (bias b) where
  cd_near x := by
    have h : ContDiff ℝ ∞ (basis b) := (proper_base b).cd.snd.prodMk contDiff_const
    exact (safe_near b x).mono fun z s => cd_read
      ((cd_feed s (h.contDiffAt.comp z contDiffAt_fst)).sub
        (b.γ_cd.contDiffAt.comp z (contDiffAt_const.tx contDiffAt_fst)))
  per δ x k := by
    simp only [bias, read_per b x k, b.γ_per 0 x k, feed_per b δ x k, basis,
      (proper_base b).per x k]

variable {d : Pair}

lemma driver_split (p : Proper d) (x) :
    basis b x + driver (Change.jet (d - base b) x) =
      ((d x).2, fun i => pd i (graph b d) x) := by
  apply Prod.ext
  · exact add_sub_cancel ..
  · funext i
    have h : DifferentiableAt ℝ (fst (d - base b)) x :=
      ((p.cd.sub (proper_base b).cd).fst.differentiable (by simp)) x
    change (Pi.single i 1 + 0, 0 + pd i (fst (d - base b)) x) =
      pd i (fun y => (id y, fst (d - base b) y)) x
    rw [pd_prodMk differentiableAt_id h, pd_id, add_zero, zero_add]

lemma feed_ext (p : Proper d) (x) :
    feed b (graph b d x) (basis b x + driver (Change.jet (d - base b) x)) =
      spinOf (extension b d) (tx 0 x) := by
  rw [driver_split b p, spin_eq (p.adapt b x).det, feed, extension, sync_zero]
  rw [debt]
  congr 3
  have dm : DifferentiableAt ℝ (sync (belt b d) (rate b d)) (tx 0 x) :=
    (p.cd_ext b).differentiable (by simp) _
  have dg := (p.cd_graph b).differentiable (by simp) x
  have ds := (p.safe b x).cd_B.differentiableAt (by simp)
  ext1 i
  rw [pd_colegs dm]
  cases i using Fin.cases with
  | zero =>
    rw [pd_sync_dt dm, legJet, join_zero]; rfl
  | succ i =>
    rw [pd_sync_sp dm (ds.comp x dg), legJet, join_succ, belt, pd_comp ds dg]; rfl

lemma high_exact (p : Proper d) (x) :
    bias b (graph b d x) + lead b (graph b d x) (Change.jet (d - base b) x) =
      coords ((seed b d).a x) := by
  rw [bias, lead_apply, ← (lin_read _ _).map_add, sub_add_eq_add_sub,
    ← (lin_feed _ _).map_add]
  rw [show (graph b d x).1 = x from rfl, feed_ext b p]
  rfl

omit [SecondAPI] in
lemma jet_zero (x) : Change.jet 0 x = 0 :=
  Prod.ext rfl (funext fun _ => pd_zero)

lemma bias_zero (x) : bias b (x,0) = 0 := by
  have h := high_exact b (proper_base b) x
  rw [graph_base, sub_self, jet_zero, map_zero, add_zero] at h
  have e : tail (delta b (base b) x) = 0 :=
    sub_eq_zero.mpr (base_spin b x)
  rw [h]
  simp [seed, spatial_eq, e]
  funext i
  simp [spPull]

def loom (L : BudLo) (H : BudHi) : Loom where
  lo z := coords (lo b z)
  bias := bias b
  lead := lead b
  op₁ := L
  op₀ := H
  top₁ z := b.length z • inLeft LegSp SpinSp
  top₀ _ := inRight LegSp SpinSp

lemma tame {L H} (s : Starter b L H) : (loom b L H).Tame where
  lo := {
    per δ x k := congrArg coords (lo_per b δ x k)
    cd_near x := (safe_near b x).mono fun z h =>
      coords.contDiff.contDiffAt.comp z h.cd_lo
  }
  lo_zero x := by simp [loom, lo_zero]
  bias := along_bias b
  lead := along_lead b
  bias_zero := bias_zero b
  op₁ := s.low
  op₀ := s.high

open Pack in
omit [SecondAPI] in
lemma store_coords {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axis E]
    (f : V 3 → E) :
    store Y f = vanalyze (fun x i => (joined (pcut Y) x * coords (f x) i : ℝ)) := by
  rw [store_eq]
  congr 1
  funext x i
  rw [Complex.ofReal_mul]
  rfl

lemma launch (p : Proper d) (D) (L H) :
    (loom b L H).launch (b.folio D) d = (seed b d).launch Y L H := by
  have e : (loom b L H).high (d - (b.folio D).base) =
      fun x => coords ((seed b d).a x) := funext (high_exact b p)
  simp only [Braid.launch, e]
  rw [Bud.launch, store_coords, store_coords]
  rfl

end

/-!
## Polarization readback for the Palatini lift

Feeding the positive-branch ADM plane profiles into the principal
seed lift gives precisely the positive song. In the synchronous
coframe, the leading coframe jet is (frequency) tensor (half TT).
Untwisting its exterior derivative gives the wave connection by
the linearized torsion equation. Returning to auxiliary components
of the background coframe does not change spatial amplitudes.
-/

section

open SmoothBranching.DeckStat SmoothBranching.Stat.Rf

variable {x η : V 3}

local notation "hm" => h b x
local notation "B₀" => b.F x
local notation "P₀" => block B₀
local notation "m₀" => b.m (tx 0 x)
local notation "ξ₀" => b.ξ x η
local notation "τ" => Plane.size hm η
local notation "ν" => Plane.normal hm η

lemma unit [FeedbackAPI] (k : η ≠ 0) : CEFE.dot ν ν = 1 := by
  rw [(sync_branch b (x := x) k).2]
  exact F.normal_unit (b.m_adapt _).toTimeFrame (b.ξ_ne x k)

lemma freq_P : Wave.freq P₀ τ ν = join τ η := by
  rw [Wave.freq, Plane.size, Plane.normal, co,
    show rad ξ₀ • join 1 (dir ξ₀) = join (rad ξ₀) (rad ξ₀ • dir ξ₀) by vring,
    pull₁_block_join, spPull_real, rad_smul_dir, b.ξ_decomp]

section Deriv

variable {H : Mat 3 3}

lemma deriv_S (s : H.IsSymm) :
    HasDerivAt (fun r : ℝ => S b (x, r • H))
      ((2:ℝ)⁻¹ • pull H B₀⁻¹) 0 := by
  have d : HasDerivAt (fun r : ℝ => rel b (x, r • H)) (pull H B₀⁻¹) 0 := by
    simp only [rel, symmMat_of_isSymm (s.smul _), smul_pull]
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (pull H B₀⁻¹)).const_add 1
  have p : (rel b (x, (0:ℝ) • H)).PosDef := by rw [zero_smul, rel_zero]; exact PosDef.one
  have g := ((matRoot_cd p).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ d
  simp only [zero_smul, rel_zero, matRoot_deriv_one] at g
  exact g

lemma slope {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ → E} {y v} {f : E → F} {w}
    (du : HasDerivAt u v 0) (e : u 0 = y)
    (df : ContDiffAt ℝ ∞ f y)
    (d : HasDerivAt (fun r => f (u r)) w 0) : fderiv ℝ f y v = w := by
  subst y
  exact (((df.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ du)).unique d

lemma line (H : Mat 3 3) : HasDerivAt (fun r : ℝ => r • H) H 0 := by
  simpa using (hasDerivAt_id' (0:ℝ)).smul_const H

lemma deriv_B (s : H.IsSymm) :
    fderiv ℝ (B b) (x,0) (0,H) = ((2:ℝ)⁻¹ • pull H B₀⁻¹) * B₀ := by
  apply slope ((hasDerivAt_const _ x).prodMk (line H)) (by simp)
    (safe_near b x).self_of_nhds.cd_B
  have d := (deriv_S b (x := x) s).matrix_mul (hasDerivAt_const _ B₀)
  rw [Matrix.mul_zero, add_zero] at d
  exact d

lemma low_slope (s : H.IsSymm) (L U) :
    (loom b L U).lowBeam x H = coords (legsSp ((2:ℝ)⁻¹ • pull H B₀⁻¹)) := by
  change fderiv ℝ (fun Δ => coords (lo b (x,Δ))) 0 H = _
  apply slope (line H) (zero_smul ..)
  · exact coords.contDiff.contDiffAt.comp 0
      ((safe_near b x).self_of_nhds.cd_lo.comp 0 (contDiffAt_const.prodMk contDiffAt_id))
  · exact coords.hasFDerivAt.comp_hasDerivAt _
      ((lin_legs.mk' _).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _
        ((deriv_S b (x := x) s).sub_const 1))

end Deriv

def width (n : V 3) (v : Pol) : Mat 3 3 := Matrix.of (tt n v)

variable [FeedbackAPI] [LiftAPI] (k : η ≠ 0) (v : Pol)
include k

local notation "ac" => Plane.ac hm η v 0
local notation "bc" => Plane.bc hm η v 0
local notation "W" => width ν v
local notation "J" => (2:ℝ)⁻¹ • W

lemma sym_W : (W).IsSymm :=
  Matrix.ext fun _ _ => (LiftAPI.isTT_tt (unit b k) v).symm ..

lemma transv_eq : Plane.transv hm η v = pull W B₀ := by
  change pull (symmMat W) _ = _
  rw [chol, symmMat_of_isSymm (sym_W b k v)]

lemma pull_ac : pull ac B₀⁻¹ = W := by
  simp only [Plane.ac, transv_eq b k, sp_zero, mulVec_zero, vecMulVec_zero,
    zero_vecMulVec, add_zero]
  rw [← pull_mul, mat_mul_inv (b.F_pos _).ne', pull_one]

lemma rate_bc : B₀⁻¹ᵀ * bc = τ • (J * B₀) := by
  simp only [Plane.bc, Pi.zero_apply, zero_smul, add_zero, transv_eq b k, pull]
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← transpose_mul, mat_mul_inv (b.F_pos _).ne', transpose_one, Matrix.one_mul,
    Matrix.smul_mul, smul_smul, div_eq_mul_inv]

lemma pol_J (m : Mat 4 4) :
    polForm m ν v = pull₁ m (colegs (panel J)) := by
  unfold polForm
  congr 1
  ext i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp [join_zero, join_succ, colegs, panel, width]
  exact (sym_W b k v).apply _ _

lemma low (L U) :
    (loom b L U).lowBeam x ac = coords (tail (pwLeg m₀ true ξ₀ v)) := by
  rw [low_slope b (Plane.ac_symm ..), pull_ac b k, pwLeg, ← (sync_branch b k).2,
    pol_J b k, tail_ident (b.m_adapt _) (b.m_init _)]
  congr 1
  ext i j
  cases j using Fin.cases <;> simp [legsSp, panel, tail, colegs]

lemma pol_P₀ : polForm P₀ ν v = colegs (panel (J * B₀)) := by
  rw [pol_J b k, ← colegs_mul]
  congr 1
  rw [panel, sub_mul, ← block_mul, ← block_mul, Matrix.zero_mul, panel]

local notation "d" => driver ((0,bc), fun i => η i • ac)

lemma wave_speed :
    speed b (x,0) d = (τ • (J * B₀), fun i => η i • (J * B₀)) := by
  simp only [speed, B_zero, driver, rate_bc b k]
  congr 1
  funext i
  rw [show ((0, η i • ac) : Domain) = η i • (0,ac) from Prod.ext (smul_zero _).symm rfl,
    map_smul, deriv_B b (Plane.ac_symm ..), pull_ac b k]

lemma wave_jet :
    legJet (speed b (x,0) d) = long4 (Wave.freq P₀ τ ν) (polForm P₀ ν v) := by
  rw [freq_P, pol_P₀ b k, wave_speed b k]
  ext1 i
  cases i using Fin.cases <;>
    simp only [legJet, long4, join_zero, join_succ, lin_panel.map_smul] <;> rfl

lemma wave_feed : feed b (x,0) d = waveA P₀ τ ν v := by
  have det : (P₀).det ≠ 0 := (b.P_pos x).ne'
  have g := LiftAPI.waveE_lift P₀ 1 τ (unit b (x := x) k) v 0
  rw [one_smul, waveE, one_smul,
    show long4 _ (0 : V 4) = 0 from funext fun _ => smul_zero _, add_zero] at g
  rw [feed, B_zero, debt, wave_jet b k]
  exact ((tors_zero_iff det ..).mp g).symm

lemma high (L U) :
    (loom b L U).highBeam x η ac bc = coords (tail (pwSpin m₀ true ξ₀ v)) := by
  change read b x (feed b (x,0) d) = _
  rw [wave_feed b k, pwSpin, ← (sync_branch b k).1, ← (sync_branch b k).2]
  have e (M : Mat 4 4) : waveA M τ ν v = pull₁ M (waveA 1 τ ν v) := by
    rw [← waveA_mul, Matrix.one_mul]
  rw [e P₀, e m₀, tail_ident (b.m_adapt _) (b.m_init _)]
  rw [read, spatial, toAux, show block B₀ = b.P x from rfl, pull₁_cancel' (b.P_pos _).ne']

-- Principal matching, positive branch.

lemma front (L U D) :
    (loom b L U).front (b.folio D) x η v = song m₀ true ξ₀ v := by
  change (loom b L U).oscillation x η ac bc = _
  rw [Braid.oscillation, low b k, high b k]
  let u := tail (pwLeg m₀ true ξ₀ v)
  let w := tail (pwSpin m₀ true ξ₀ v)
  change (eucl ξ₀ • inLeft LegSp SpinSp) *ᵥ enc u +
    Complex.I • (inRight LegSp SpinSp *ᵥ enc w) =
    enc (eucl ξ₀ • u, 0) + Complex.I • enc (0, w)
  rw [Matrix.smul_mulVec, inLeft_enc, inRight_enc, ← map_smul]
  rw [show eucl ξ₀ • (u, (0 : SpinSp)) = (eucl ξ₀ • u, 0) from Prod.ext rfl (smul_zero _)]

end

end Lift

variable [SecondAPI] [CurvatureAPI] [CoreAPI] [FeedbackAPI] [LiftAPI]

/-- Reduce `Grows` to producing the local result given a trail with
certified seed. -/
public theorem seed_lift
    {Y : Mfd 3} [Pack Y] {b : Auxiliary Y} {D : Set Y} {L : BudLo} {H : BudHi}
    {X : Vel} {A : Amp} {ε : ℝ} (starter : Starter b L H)
    (k : ∀ seed : Bud, seed.Reg b → Certified b D (sample b seed.e seed.a) →
      ∀ q : Trail, q.Good b X A ε → q.Start Y seed → LocalResult b D (q.metric b)) :
    ∃ s, Grows b D L H X A ε s := by
  refine ⟨Lift.loom b L H, Lift.tame b starter, fun x η k v => Lift.front b k v L H D, ?_⟩
  intro d sheet
  have reg := Lift.reg sheet
  exact ⟨Lift.seed b d, reg, Lift.launch b (Lift.of_sheet sheet) D L H, k _ reg (Lift.cert sheet)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
