module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.DualReciprocity
import OAI.MathematicalPhysics.VacuumCollapse.IVDualCoefficients
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ha.IVDualSchedule
import OAI.MathematicalPhysics.VacuumCollapse.IVDualReverse
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Sensor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierPeriodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CoreWave
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.IBP

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Green identity on a periodic slab

We build current certificates for the divergence calculation
(`D`, a C¹ spatially periodic function with a specified directional
derivative). This keeps the calculus and pointwise algebra independent.

Also handles a timed feedback network, with reflected read/write
windows giving transposed feedback on each constituent slab. The
silent gaps ensure regularity across slab junctions.

Main results: `fluxAPI` and `reciprocityAPI`.
-/

set_option autoImplicit false

public section
noncomputable section

section
open scoped Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.WJ Stabilization.Branching.WJ Stabilization MeasureTheory SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching

section
open SmoothBranching.Extensions

variable {T : Set ℝ} {i : Fin 4} {a b : ℝ} {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

structure D (T : Set ℝ) (i : Fin 4) (f df : Ground E) : Prop where
  cls : f.Class 1 T
  per : f.Per T
  pd_eq : ∀ t ∈ T, ∀ x, pd i f.uncurry (tx t x) = df t x

namespace D

variable {f df h dh : Ground E} {g dg : Ground F}

lemma diff (hf : D T i f df) {t} (ht : t ∈ T) (x) :
    DifferentiableAt ℝ f.uncurry (tx t x) :=
  (hf.cls t ht x).differentiableAt (by decide)

lemma auto (hf : f.Class 1 T) (hp : f.Per T) (i) :
    D T i f (fun t x => (f.j1 t x).2 i) := ⟨hf,hp,fun _ _ _ => rfl⟩

lemma map (hf : D T i f df) (L : E →L[ℝ] F) :
    D T i (fun t x => L (f t x)) (fun t x => L (df t x)) where
  cls _ ht x := L.contDiff.contDiffAt.comp _ (hf.cls _ ht x)
  per _ ht x n := congrArg L (hf.per _ ht x n)
  pd_eq _ ht x := (pd_clm_comp L (hf.diff ht x)).trans (congrArg L (hf.pd_eq _ ht x))

lemma bilin (hf : D T i f df) (hg : D T i g dg) (B : E →L[ℝ] F →L[ℝ] G) :
    D T i (fun t x => B (f t x) (g t x))
      (fun t x => B (df t x) (g t x) + B (f t x) (dg t x)) where
  cls _ ht x := (B.contDiff.contDiffAt.comp _ (hf.cls _ ht x)).clm_apply (hg.cls _ ht x)
  per t ht x n := by simp only [hf.per t ht x n, hg.per t ht x n]
  pd_eq t ht x := by
    refine (pd_bilinear B (hf.diff ht x) (hg.diff ht x)).trans ?_
    rw [uncurry_tx, uncurry_tx, hf.pd_eq t ht, hg.pd_eq t ht]

lemma add (hf : D T i f df) (hh : D T i h dh) :
    D T i (fun t x => f t x + h t x) (fun t x => df t x + dh t x) where
  cls := hf.cls.add hh.cls
  per t ht x n := by simp only [hf.per t ht x n, hh.per t ht x n]
  pd_eq t ht x := by
    refine (pd_add (hf.diff ht x) (hh.diff ht x)).trans ?_
    rw [hf.pd_eq t ht, hh.pd_eq t ht]

lemma sub (hf : D T i f df) (hh : D T i h dh) :
    D T i (fun t x => f t x - h t x) (fun t x => df t x - dh t x) where
  cls := hf.cls.sub hh.cls
  per t ht x n := by simp only [hf.per t ht x n, hh.per t ht x n]
  pd_eq t ht x := by
    refine (pd_sub (hf.diff ht x) (hh.diff ht x)).trans ?_
    rw [hf.pd_eq t ht, hh.pd_eq t ht]

lemma zero : D T i (fun _ _ => (0:E)) (fun _ _ => 0) where
  cls := .zero
  per _ _ _ _ := rfl
  pd_eq _ _ _ := by unfold pd Ground.uncurry; simp

lemma sum {J : Type*} {f df : J → Ground E} (s : Finset J)
    (hf : ∀ j, D T i (f j) (df j)) :
    D T i (fun t x => ∑ j ∈ s, f j t x) (fun t x => ∑ j ∈ s, df j t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert j s hj ih => simp only [Finset.sum_insert hj]; exact (hf j).add ih

lemma mul {f df g dg : Ground ℝ}
    (hf : D T i f df) (hg : D T i g dg) :
    D T i (fun t x => f t x * g t x)
      (fun t x => df t x * g t x + f t x * dg t x) :=
  hf.bilin hg (ContinuousLinearMap.mul ℝ ℝ)

variable {I : Type} [Fintype I] {u v du dv : Ground (I → ℝ)}
  {A dA : Ground (Matrix I I ℝ)}

lemma dot (hu : D T i u du) (hv : D T i v dv) :
    D T i (fun t x => u t x ⬝ᵥ v t x)
      (fun t x => du t x ⬝ᵥ v t x + u t x ⬝ᵥ dv t x) :=
  hu.bilin hv dotProductB

lemma mulVec (ha : D T i A dA) (hu : D T i u du) :
    D T i (fun t x => A t x *ᵥ u t x)
      (fun t x => dA t x *ᵥ u t x + A t x *ᵥ du t x) :=
  ha.bilin hu mulVecB

lemma grad (hf : f.Class 2 T) (hp : f.Per T) (hT : Span T) (i j) :
    D T i (fun t x => (f.j1 t x).2 j) (fun t x => (f.j2 t x).2 i j) where
  cls t ht x := by
    exact contDiffAt_pi.mp (hf.j1 t ht x).snd j
  per t ht x n := congrArg (fun z => z.2 j) (hp.j1 (hf.of_le (by decide)) hT t ht x n)
  pd_eq t _ x := by
    have e : Ground.uncurry (fun t x => (f.j1 t x).2 j) = pd j f.uncurry :=
      funext fun z => congrArg (pd j f.uncurry) (tx_sp z)
    rw [e]; rfl

end D

lemma integralL_brick_congr {f g : V 4 → ℝ}
    (h : ∀ t ∈ Icc a b, ∀ x, f (tx t x) = g (tx t x)) :
    integralL (volume.restrict (brick a b)) f =
      integralL (volume.restrict (brick a b)) g :=
  integralL_congr _ ((ae_restrict_mem (brick_compact a b).measurableSet).mono fun z hz => by
    rw [← tx_sp z]; exact h _ hz.1 _)

/-- Adapted from Stab.Laser.integral_slab4_currentDiv and
PRS.Outward.Storm.Floor's proof of int_div. -/
theorem divergence (hab : a ≤ b) {J dJ : Fin 4 → Ground ℝ}
    (h : ∀ i, D (Icc a b) i (J i) (dJ i)) :
    integralL (volume.restrict (brick a b)) (fun z => ∑ i, (dJ i).uncurry z) =
      integralL (volume.restrict cube) (J 0 b) -
      integralL (volume.restrict cube) (J 0 a) := by
  have hc i z (hz : z 0 ∈ Icc a b) : ContinuousAt (pd i (J i).uncurry) z :=
    (((h i).cls.at hz).pd i (m := 0) (by decide)).continuousAt
  have hi i : IntegrableOn (pd i (J i).uncurry) (brick a b) :=
    ContinuousOn.integrableOn_compact (brick_compact a b)
      (fun z hz => (hc i z hz.1).continuousWithinAt)
  have hti t (ht : t ∈ Icc a b) : IntegrableOn (J 0 t) cube :=
    ((h 0).cls.space ht).continuous.continuousOn.integrableOn_compact (isCompact_closedBall ..)
  rw [show (fun z => ∑ i, (dJ i).uncurry z) = ∑ i, (dJ i).uncurry by ext; rw [Finset.sum_apply],
    map_sum, Fin.sum_univ_succ]
  have E i : integralL (volume.restrict (brick a b)) (dJ i).uncurry =
      ∫ t in Icc a b, ∫ x in cube, pd i (J i).uncurry (tx t x) := by
    rw [← integral_brick (hi i), ← integralL_eq _ (hi i)]
    exact integralL_brick_congr fun t ht x => by rw [uncurry_tx, (h i).pd_eq t ht]
  simp only [E]
  rw [Finset.sum_eq_zero, add_zero, integral_integral_swap]
  · have ha := hti a ⟨le_rfl,hab⟩
    have hb := hti b ⟨hab,le_rfl⟩
    rw [integralL_eq _ ha, integralL_eq _ hb, ← integral_sub hb ha]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      ← uncurry_tx (J 0) b, ← uncurry_tx (J 0) a]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => (J 0).uncurry (tx t x))
    · rw [uIcc_of_le hab]
      exact fun t ht => hasDerivAt_tx_left ((h 0).diff ht x)
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      exact fun t ht => ((hc 0 (tx t x) (by simpa)).comp (f := fun t => tx t x)
        (continuous_id.tx continuous_const).continuousAt).continuousWithinAt
  · exact (Stab.Laser.measure_txProd _ _).integrable_comp_of_integrable (hi 0)
  · intro i _
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have hp := (h i.succ).per t ht
    rw [← hp.integral_pd ((h i.succ).cls.space ht) i, ← (hp.pd i).integral_closedBall 0]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simpa only [uncurry_tx] using (pd_tx_right ((h i.succ).diff ht x) i).symm

section Local

variable {I : Type} [Fintype I] {u v : Ground (I → ℝ)}

/-- Directional derivative of the current in direction `i`.
`dA i` is the derivative of the principal coefficient;
`R i` the remainder and `dR i` its directional derivative. -/
def currentD (A : Mat 4 4) (dA : Fin 4 → Mat 4 4) (R dR : Fin 4 → Matrix I I ℝ)
    (x y : Jet2 (I → ℝ)) (i : Fin 4) : ℝ :=
  (∑ j, (dA i i j * (x.1.1 ⬝ᵥ y.1.2 j - x.1.2 j ⬝ᵥ y.1.1) +
    A i j * ((x.1.2 i ⬝ᵥ y.1.2 j + x.1.1 ⬝ᵥ y.2 i j) -
             (x.2 i j ⬝ᵥ y.1.1 + x.1.2 j ⬝ᵥ y.1.2 i)))) -
  ((dR i *ᵥ x.1.1 + R i *ᵥ x.1.2 i) ⬝ᵥ y.1.1 +
    R i *ᵥ x.1.1 ⬝ᵥ y.1.2 i)

private lemma dot_mTv (x y : I → ℝ) (M : Matrix I I ℝ) :
    x ⬝ᵥ Mᵀ *ᵥ y = M *ᵥ x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

open _root_.Matrix in
lemma currentD_sum [DecidableEq I]
    (l : LC I ℝ) (dA : Fin 4 → Mat 4 4) (div : V 4) (R dR : Fin 4 → Matrix I I ℝ)
    (x y : Jet2 (I → ℝ)) (hs : l.a.IsSymm) (hd : ∀ j, div j = ∑ i, dA i i j)
    (hb : ∀ i, R i = l.b i - div i • 1) :
    (∑ i, currentD l.a dA R dR x y i) =
    l.resid x ⬝ᵥ y.1.1 - x.1.1 ⬝ᵥ LC.resid
      (l.a, fun i => (div i • 1 - R i)ᵀ, (l.c - ∑ i, dR i)ᵀ) y := by
  have hb' i : l.b i = R i + div i • 1 := by rw [hb, sub_add_cancel]
  simp only [currentD, LC.resid, LC.lower, hb']
  simp only [LC.a, LC.b, LC.c, boxJet, neg_dotProduct, dotProduct_neg,
    add_dotProduct, dotProduct_add, sum_dotProduct, dotProduct_sum, dot_mTv,
    add_mulVec, sub_mulVec, smul_mulVec, one_mulVec,
    sum_mulVec, sub_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    mul_sub, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have sum_div (f : V 4) : ∑ i, ∑ j, dA i i j * f j = ∑ j, div j * f j := by
    rw [Finset.sum_comm]; simp only [hd, Finset.sum_mul]
  have cross : (∑ i, ∑ j, l.a i j * (x.1.2 i ⬝ᵥ y.1.2 j)) =
      ∑ i, ∑ j, l.a i j * (x.1.2 j ⬝ᵥ y.1.2 i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs.apply i j]
  rw [sum_div (fun j => x.1.1 ⬝ᵥ y.1.2 j), sum_div (fun j => x.1.2 j ⬝ᵥ y.1.1), cross]
  abel

lemma spatial_eq {p : Phase (I → ℝ)} {x} (h : DifferentiableAt ℝ p.1 x) :
    LC.spatial x p = (p.1 x, Fin.cases (p.2 x) (fun i => pd i p.1 x)) := by
  unfold LC.spatial
  refine total_eq ?_ ?_ h
  · intro p q hp hq
    refine ⟨hp.add hq, Prod.ext rfl (funext fun i => ?_)⟩
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact pd_add hp hq
  · intro r p hp
    refine ⟨hp.const_smul r, Prod.ext rfl (funext fun i => ?_)⟩
    cases i using Fin.cases with
    | zero => rfl
    | succ i => exact pd_const_smul _

lemma spatial_pair (hu : u.Class 1 T) {t} (ht : t ∈ T) (x) :
    LC.spatial x (u.pair t) = u.j1 t x := by
  rw [spatial_eq (p := u.pair t) ((hu.space ht).differentiable (by decide) x)]
  refine Prod.ext rfl (funext fun i => ?_)
  rw [hu.grad ht]
  cases i using Fin.cases <;> rfl

variable [DecidableEq I] {l : Ground (LC I ℝ)}

lemma current_eq (l : Ground (LC I ℝ)) (t x i) (u v : Jet1 (I → ℝ)) :
    LC.current l t x i u v =
      (∑ j, (l t x).a i j * (u.1 ⬝ᵥ v.2 j - u.2 j ⬝ᵥ v.1)) -
      LC.remainder l t x i *ᵥ u.1 ⬝ᵥ v.1 := rfl

lemma flux_eq (l : Ground (LC I ℝ)) (t) (p q : Phase (I → ℝ)) :
    LC.flux l t p q = integralL (volume.restrict cube) fun x =>
      LC.current l t x 0 (LC.spatial x p) (LC.spatial x q) := rfl

theorem wave (h : a < b)
    (lc : l.Class 2 (Icc a b)) (lp : l.Per (Icc a b))
    (sym : ∀ t ∈ Icc a b, ∀ x, (l t x).a.IsSymm)
    (hu : u.Class 2 (Icc a b)) (up : u.Per (Icc a b))
    (hv : v.Class 2 (Icc a b)) (vp : v.Per (Icc a b)) :
    brickForm a b (LC.run l u) v = brickForm a b u (LC.run (LC.formal l) v) +
      (LC.flux l b (u.pair b) (v.pair b) - LC.flux l a (u.pair a) (v.pair a)) := by
  have hT := Span.Icc h
  have hu' := hu.of_le (by decide : 1 ≤ 2)
  have hv' := hv.of_le (by decide : 1 ≤ 2)
  have rp := (LC.skill_remainder (k := 1)).per hT lc lp
  have rc := (LC.skill_remainder (k := 1)).smooth lc
  replace lc := lc.of_le (by decide : 1 ≤ 2)
  let A : Ground (Mat 4 4) := fun t x => (l t x).a
  have ac : A.Class 1 _ := fun _ ht x => (lc _ ht x).fst
  have ap : A.Per _ := fun _ ht x n => congrArg LC.a (lp _ ht x n)
  let J (i) : Ground ℝ := fun t x => LC.current l t x i (u.j1 t x) (v.j1 t x)
  let R := LC.remainder l
  let dJ (i) : Ground ℝ := fun t x =>
    currentD (A t x) (A.j1 t x).2 (R t x) (fun k => (R.j1 t x).2 k k)
      (u.j2 t x) (v.j2 t x) i
  have hd i : D (Icc a b) i (J i) (dJ i) := by
    have du := D.auto hu' up i
    have dv := D.auto hv' vp i
    have da j := (D.auto ac ap i).map (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
    have dr := (D.auto rc rp i).map (ContinuousLinearMap.proj i)
    exact (D.sum Finset.univ (fun j => (da j).mul
      ((du.dot (D.grad hv vp hT i j)).sub ((D.grad hu up hT i j).dot dv)))).sub
      ((dr.mulVec du).dot dv)
  have flux t (ht : t ∈ Icc a b) : LC.flux l t (u.pair t) (v.pair t) =
      integralL (volume.restrict cube) (J 0 t) := by
    simp only [flux_eq, spatial_pair hu' ht, spatial_pair hv' ht]; rfl
  rw [← sub_eq_iff_eq_add', brickForm_apply, brickForm_apply, ← map_sub,
    flux _ (right_mem_Icc.mpr h.le), flux _ (left_mem_Icc.mpr h.le), ← divergence h.le hd]
  symm
  refine integralL_brick_congr fun t ht x => ?_
  simp only [Pi.sub_apply, uncurry_tx]
  exact currentD_sum (l t x) (A.j1 t x).2 (LC.divAg l t x) (R t x)
    (fun k => (R.j1 t x).2 k k) (u.j2 t x) (v.j2 t x)
    (sym t ht x) (fun _ => rfl) (fun _ => rfl)

lemma flux_periodic {P} (lp : Function.Periodic l P) :
    Function.Periodic (LC.flux l) P := by
  intro t
  refine LinearMap.ext fun p => LinearMap.ext fun q => ?_
  simp only [flux_eq, current_eq, lp t, (LC.skill_remainder (k := 0)).periodic lp t]

end Local

end

/-! ### A single feedback slab -/

open Topology Filter

variable {p pad t : ℝ} {n : ℤ} {E : Type*}

@[expose] def tick (p : ℝ) (n : ℤ) : ℝ := n * p

abbrev pane (p : ℝ) (n : ℤ) := Icc (tick p n) (tick p (n+1))

lemma tick_next (p : ℝ) (n : ℤ) : tick p (n+1) = tick p n + p := by
  simp only [tick, Int.cast_add, Int.cast_one, add_mul, one_mul]

lemma tick_strict (hp : 0 < p) : StrictMono (tick p) :=
  fun _ _ h => mul_lt_mul_of_pos_right (Int.cast_lt.mpr h) hp

lemma tick_lt (hp : 0 < p) (n : ℤ) : tick p n < tick p (n+1) :=
  tick_strict hp (by omega)

lemma slabNo_pane (hp : 0 < p) (ht : t ∈ pane p n) (ne : t ≠ tick p (n+1)) :
    slabNo p t = n := by
  rw [slabNo_eq_iff hp]
  exact ⟨ht.1, tick_next p n ▸ ht.2.lt_of_ne ne⟩

lemma slabNo_tick (hp : 0 < p) (n : ℤ) : slabNo p (tick p n) = n :=
  slabNo_pane hp (left_mem_Icc.mpr (tick_lt hp n).le) (tick_lt hp n).ne

/-- Off near any interface point. -/
@[expose] def Quiet [Zero E] (p : ℝ) (f : Ground E) : Prop :=
  ∀ n x, f.uncurry =ᶠ[𝓝 (tx (tick p n) x)] 0

section
variable [Zero E] {f : Ground E}

lemma Quiet.eq (hf : Quiet p f) (n x) : f (tick p n) x = 0 := by
  simpa only [uncurry_tx, Pi.zero_apply] using (hf n x).self_of_nhds

lemma quiet_early (hf : Early p pad f) (hp : 0 < p) (ha : 0 < pad) : Quiet p f := by
  intro n x
  apply notMem_tsupport_iff_eventuallyEq.mp
  intro hx
  have h := (hf.tsupport hp ha hx).1
  rw [tx_zero, slabNo_tick hp] at h
  unfold tick at h
  linarith only [h, hp, ha]

lemma quiet_late (hf : Late p pad f) (hp : 0 < p) (ha : 0 < pad) : Quiet p f := by
  intro n x
  apply notMem_tsupport_iff_eventuallyEq.mp
  intro hx
  have h := (hf.tsupport hp ha hx).1
  rw [tx_zero, slabNo_tick hp] at h
  unfold tick at h
  linarith only [h, hp, ha]

end

variable {I : Type} [Fintype I] {d : Delay I} {j : ℕ} {u v : Ground (I → ℝ)}

omit [Fintype I] in
lemma quiet_demod (hp : 0 < d.span) (ha : 0 < pad) (ht : d.Timed pad) (j) :
    Quiet d.span (d.demodSensor j) :=
  quiet_early (Delay.demodSensor_early (ht.sensor j) hp ha) hp ha

section
variable [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : ℕ → Ground E} {k N : ℕ} {T : Set ℝ}

lemma push_class (hp : N ≠ 0 → 0 < p) (c : ∀ i < N, (s i).Class k T)
    (h : ∀ i < N, Quiet p (s i)) (r) : (push p N s r).Class k T := by
  intro t ht x
  change ContDiffAt ℝ _ (fun z : V 4 => ∑ i ∈ Finset.range N,
    r (slabNo p (z 0)) i • (s i).uncurry z) _
  apply ContDiffAt.sum
  intro i hi
  rw [Finset.mem_range] at hi
  have hp := hp (by omega)
  refine ((c i hi _ ht x).const_smul (r (slabNo p t) i)).congr_of_eventuallyEq ?_
  rcases (slabNo_le hp t).lt_or_eq with hlt | he
  · have hc : Tendsto (fun z : V 4 => z 0) (𝓝 (tx t x)) (𝓝 t) :=
      tx_zero t x ▸ (continuous_apply 0).continuousAt
    filter_upwards [hc.eventually (eventually_slabNo hp hlt)] with z hz
    rw [hz]
  · have e : (s i).uncurry =ᶠ[𝓝 (tx t x)] 0 := by
      rw [← he]; exact h i hi _ _
    filter_upwards [e] with z hz
    rw [hz, Pi.zero_apply, smul_zero, smul_zero]

lemma push_pane (hp : 0 < p) (h : ∀ i < N, Quiet p (s i)) (r)
    (ht : t ∈ pane p n) (x) :
    push p N s r t x = ∑ i ∈ Finset.range N, r n i • s i t x := by
  unfold push
  by_cases he : t = tick p (n+1)
  · subst t
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(h i (Finset.mem_range.mp hi)).eq, smul_zero, smul_zero]
  · rw [slabNo_pane hp ht he]

end

lemma brickForm_push {N : ℕ} {s : ℕ → Ground (I → ℝ)}
    (hp : 0 < p) (h : ∀ i < N, Quiet p (s i)) (r) :
    brickForm (tick p n) (tick p (n+1)) u (push p N s r) =
      ∑ i ∈ Finset.range N, r n i * brickForm (tick p n) (tick p (n+1)) u (s i) := by
  simp only [← smul_eq_mul, ← map_smul, ← map_sum]
  refine brickForm_congr fun z hz => ?_
  simp only [Ground.uncurry, Finset.sum_apply, Pi.smul_apply]
  rw [push_pane hp h _ hz.1]

/-- Extend the read half-slab integral across the silent half. -/
lemma readings_pane (hp : 0 < d.span) (ha : 0 < pad)
    (he : Early d.span pad (d.sensor j)) :
    d.readings u n j = ∫ t in pane d.span n, ∫ x in cube,
      Delay.dot (d.sensor j t x) (u.j1 t x) := by
  symm
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (s := first d.span n) measurableSet_Icc ?_ ?_
  · apply Icc_subset_Icc le_rfl; rw [tick_next]; unfold tick; linarith only [hp]
  · intro t ht
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x _
    have : d.sensor j t x = 0 := by
      by_cases eq : t = tick d.span (n+1)
      · rw [eq, (quiet_early he hp ha).eq]
      by_contra ne
      have h := (he t x ne).2
      rw [slabNo_pane hp ht.1 eq] at h
      exact ht.2 ⟨ht.1.1, by linarith only [ha, h]⟩
    simp [this, Delay.dot]

lemma readings_form (hp : 0 < d.span) (ha : 0 < pad)
    (he : Early d.span pad (d.sensor j))
    (hc : (d.sensor j).Class 1 (pane d.span n))
    (per : (d.sensor j).Per (pane d.span n))
    (hu : u.Class 1 (pane d.span n)) (up : u.Per (pane d.span n)) :
    d.readings u n j =
      brickForm (tick d.span n) (tick d.span (n+1)) (d.demodSensor j) u := by
  let a := tick d.span n
  let b := tick d.span (n+1)
  let S := d.sensor j
  let J (i) : Ground ℝ := fun t x => (S t x).2 i ⬝ᵥ u t x
  let dJ (i) : Ground ℝ := fun t x =>
    ((S.j1 t x).2 i).2 i ⬝ᵥ u t x + (S t x).2 i ⬝ᵥ (u.j1 t x).2 i
  have hd i : D (Icc a b) i (J i) (dJ i) :=
    ((D.auto hc per i).map ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ..))).dot (D.auto hu up i)
  let f := fun z => Delay.dot (S.uncurry z) (u.j1.uncurry z)
  have fi : IntegrableOn f (brick a b) := by
    refine ContinuousOn.integrableOn_compact (brick_compact a b) (fun z hz => ?_)
    have cs := (hc.of_le (Nat.zero_le _)).at hz.1
    have cu := (hu.j1 (k := 0)).at hz.1
    suffices ContDiffAt ℝ 0 f z from this.continuousAt.continuousWithinAt
    unfold f Delay.dot
    apply ContDiffAt.add
    · exact (dotProductB.contDiff.contDiffAt.comp _ cs.fst).clm_apply cu.fst
    · refine ContDiffAt.sum fun i _ => ?_
      exact (dotProductB.contDiff.contDiffAt.comp _ (contDiffAt_pi.mp cs.snd i)).clm_apply
        (contDiffAt_pi.mp cu.snd i)
  have e : integralL (volume.restrict (brick a b)) f = d.readings u n j := by
    rw [integralL_eq _ fi, integral_brick fi, readings_pane hp ha he]
    simp only [f, uncurry_tx]; rfl
  have hj k : J 0 (tick d.span k) = 0 := by
    ext x; simp [J, S, (quiet_early he hp ha).eq]
  have div := divergence (tick_lt hp n).le hd
  rw [hj, hj, sub_self] at div
  rw [← e, brickForm_apply, ← sub_eq_zero, ← map_sub]
  refine Eq.trans ?_ div
  refine integralL_brick_congr fun t ht x => ?_
  have j0 : (u.j1 t x).1 = u t x := rfl
  simp only [f, S, Pi.sub_apply, uncurry_tx, Delay.dot, j0, Delay.demodSensor, dJ,
    sub_dotProduct, sum_dotProduct, Finset.sum_add_distrib]
  rw [add_comm, sub_sub_eq_add_sub, add_right_comm, add_sub_cancel_right, add_comm]
  rfl

lemma send_pane
    (hc : (d.sender j).Class 0 (pane d.span n)) (hv : v.Class 0 (pane d.span n)) :
    d.sendReading v n j =
      brickForm (tick d.span n) (tick d.span (n+1)) (d.sender j) v := by
  rw [brickForm_eq hc hv]
  unfold Delay.sendReading tick
  rw [Int.cast_add, Int.cast_one]

lemma feedback_pane (hp : 0 < d.span) (ha : 0 < pad) (ht : d.Timed pad)
    (sensor : ∀ i < d.count, (d.sensor i).Class 1 (pane d.span n))
    (per : ∀ i < d.count, (d.sensor i).Per (pane d.span n))
    (sender : ∀ i < d.count, (d.sender i).Class 0 (pane d.span n))
    (hu : u.Class 1 (pane d.span n)) (up : u.Per (pane d.span n))
    (hv : v.Class 0 (pane d.span n)) :
    brickForm (tick d.span n) (tick d.span (n+1)) (d.act u) v =
      brickForm (tick d.span n) (tick d.span (n+1)) u (d.formal v) := by
  unfold Delay.act Delay.formal
  rw [brickForm_comm, brickForm_push hp (fun i _ => quiet_late (ht.sender i) hp ha),
    brickForm_push hp (fun i _ => quiet_demod hp ha ht i)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [readings_form hp ha (ht.sensor i) (sensor i hi) (per i hi) hu up,
    send_pane (sender i hi) hv, mul_comm, brickForm_comm _ _ v, brickForm_comm _ _ u]

variable {a b c : ℝ}

/-- Prove a property by concatenating panes. -/
lemma stitch (P : ℝ → ℝ → Prop) (hp : 0 < p) (h : a < b)
    (ha : ∃ n : ℤ, a = n * p) (hb : ∃ n : ℤ, b = n * p)
    (unit : ∀ n, pane p n ⊆ Icc a b → P (tick p n) (tick p (n+1)))
    (step : ∀ x y z, x < y → y < z → Icc x z ⊆ Icc a b →
      P x y → P y z → P x z) : P a b := by
  obtain ⟨m, hm : a = tick p m⟩ := ha
  subst a
  have sub n (hn : m+1 ≤ n) (hb : tick p n ≤ b) : P (tick p m) (tick p n) := by
    induction n, hn using Int.leInduction with
    | base => exact unit _ (Icc_subset_Icc le_rfl hb)
    | succ n hn ih =>
      have hmn : tick p m < tick p n := tick_strict hp (by omega)
      exact step _ _ _ hmn (tick_lt hp n) (Icc_subset_Icc le_rfl hb)
        (ih ((tick_lt hp n).le.trans hb)) (unit _ (Icc_subset_Icc hmn.le hb))
  obtain ⟨n, hn : b = tick p n⟩ := hb
  subst b
  have := (tick_strict hp).lt_iff_lt.mp h
  exact sub n (by omega) le_rfl

lemma brickForm_trans {j k : ℕ} (hab : a ≤ b) (hbc : b ≤ c)
    (hu : u.Class j (Icc a c)) (hv : v.Class k (Icc a c)) :
    brickForm a c u v = brickForm a b u v + brickForm b c u v := by
  let f t := ∫ x in cube, u t x ⬝ᵥ v t x
  have h x y (xy : x ≤ y) (hs : Icc x y ⊆ Icc a c) :
      brickForm x y u v = ∫ t in x..y, f t := by
    rw [brickForm_eq (hu.mono hs) (hv.mono hs), brickPair_eq (hu.mono hs) (hv.mono hs),
      intervalIntegral.integral_of_le xy, integral_Icc_eq_integral_Ioc]
  have hi : IntegrableOn f (Icc a c) := by
    have hg : IntegrableOn (fun z => u.uncurry z ⬝ᵥ v.uncurry z) (brick a c) :=
      ContinuousOn.integrableOn_compact (brick_compact a c)
        ((dotProductB.continuous.comp_continuousOn (u_cont hu)).clm_apply (u_cont hv))
    have := ((Stab.Laser.measure_txProd _ _).integrable_comp_of_integrable hg).integral_prod_left
    simpa only [Function.comp_apply, txCLE_apply, uncurry_tx] using! this
  have hf x y (xy : x ≤ y) (hs : Icc x y ⊆ Icc a c) : IntervalIntegrable f volume x y :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le xy).mpr (hi.mono_set hs)
  have l := Icc_subset_Icc (le_refl a) hbc
  have r := Icc_subset_Icc hab (le_refl c)
  rw [h a c (hab.trans hbc) Subset.rfl, h a b hab l, h b c hbc r,
    intervalIntegral.integral_add_adjacent_intervals (hf a b hab l) (hf b c hbc r)]

/-! ### Basic regularity, and assembling the Green identity -/

structure Network (d : Delay I) (T : Set ℝ) : Prop where
  window : d.count ≠ 0 → 0 < d.span ∧ ∃ pad > 0, d.Timed pad
  sensor : ∀ i < d.count, (d.sensor i).Class 1 T
  per : ∀ i < d.count, (d.sensor i).Per T
  sender : ∀ i < d.count, (d.sender i).Class 0 T

variable {T : Set ℝ}

lemma Network.act (hd : Network d T) (u) : (d.act u).Class 0 T := by
  refine push_class (fun hn => (hd.window hn).1) hd.sender (fun i hi => ?_) _
  obtain ⟨hp, _, ha, ht⟩ := hd.window (by omega)
  exact quiet_late (ht.sender i) hp ha

lemma Network.formal (hd : Network d T) (u) : (d.formal u).Class 0 T := by
  have hf i hi := Delay.demodSensor_class (k := 0) (hd.sensor i hi)
  refine push_class (fun hn => (hd.window hn).1) hf (fun i hi => ?_) _
  obtain ⟨hp, _, ha, ht⟩ := hd.window (by omega)
  exact quiet_demod hp ha ht i

lemma feedback (h : a < b)
    (hd : Network d (Icc a b)) (left : d.Aligned a) (right : d.Aligned b)
    (hu : u.Class 1 (Icc a b)) (up : u.Per (Icc a b))
    (hv : v.Class 0 (Icc a b)) :
    brickForm a b (d.act u) v = brickForm a b u (d.formal v) := by
  by_cases hn : d.count = 0
  · have h1 : d.act u = 0 := by funext t x; simp [Delay.act, push, hn]
    have h2 : d.formal v = 0 := by funext t x; simp [Delay.formal, push, hn]
    simp [h1, h2]
  obtain ⟨hp, pad, ha, ht⟩ := hd.window hn
  refine stitch (fun x y => brickForm x y (d.act u) v = brickForm x y u (d.formal v))
    hp h (left hn) (right hn) ?_ ?_
  · exact fun n hs => feedback_pane hp ha ht (fun i hi => (hd.sensor i hi).mono hs)
      (fun i hi t hit => hd.per i hi t (hs hit)) (fun i hi => (hd.sender i hi).mono hs)
      (hu.mono hs) (fun t hit => up t (hs hit)) (hv.mono hs)
  · intro x y z xy yz hs h1 h2
    rw [brickForm_trans xy.le yz.le ((hd.act u).mono hs) (hv.mono hs),
      brickForm_trans xy.le yz.le (hu.mono hs) ((hd.formal v).mono hs), h1, h2]

variable {l : Ground (LC I ℝ)}

lemma run_class (lc : l.Class 0 T) (hu : u.Class 2 T) :
    (LC.run l u).Class 0 T := by
  intro t ht x
  have e : (LC.run l u).uncurry =
      fun z => LC.residL I ℝ (l.uncurry z) (u.j2.uncurry z) :=
    funext fun _ => (LC.residL_apply ..).symm
  rw [e]
  exact ((LC.residL I ℝ).contDiff.contDiffAt.comp _ (lc t ht x)).clm_apply (hu.j2 t ht x)

theorem fluxAPI : FluxAPI where
  flux_periodic := flux_periodic
  wave h lc lp sym hu up hv vp := by
    rw [← brickForm_eq (run_class (lc.of_le (by decide)) hu) hv,
      ← brickForm_eq hu (run_class (LC.skill_formal.smooth lc) hv)]
    exact wave h lc lp sym hu up hv vp
  feedback h window left right sensor per sender hu up hv := by
    have hd : Network _ _ := ⟨window, sensor, per, sender⟩
    rw [← brickForm_eq (hd.act _) hv, ← brickForm_eq hu (hd.formal _)]
    exact feedback h hd left right hu up hv

variable {m : Machine I} {P : ℝ}

lemma raw_eq (hc : m.choice = .actual) (hd : m.damp = 0) (u) :
    m.raw u = LC.run m.lc u + m.delay.act u := by
  have dz : (0 : He.Damp).op m.k u = 0 :=
    funext fun _ => zero_smul ℝ _
  rw [Machine.raw, hc, hd, dz, add_zero]
  exact congrArg (· + m.delay.act u)
    (funext fun t => funext fun x => Micro.WaveChoice.op_actual m.lc u t x)

lemma shiny_network (lay : m.Shiny P 2) (T) : Network m.delay T where
  window := lay.layout.schedule
  sensor i hi _ _ _ := ((lay.sensor i hi).cd.of_le (by decide)).contDiffAt
  per i hi t _ := (lay.sensor i hi).per t
  sender i hi _ _ _ := ((lay.sender i hi).cd.of_le (by decide)).contDiffAt

lemma shiny_lc (lay : m.Shiny P 2) (T) : m.lc.Class 2 T :=
  fun _ _ _ => lay.lc.cd.contDiffAt

lemma cont_raw (lay : m.Shiny P 2) (hu : u.Class 2 T) :
    (m.raw u).Class 0 T := by
  rw [raw_eq lay.layout.choice lay.layout.damp]
  exact (run_class ((shiny_lc lay _).of_le (by decide)) hu).add ((shiny_network lay _).act u)

lemma cont_formal [DecidableEq I] (lay : m.Shiny P 2) (hu : u.Class 2 T) :
    (m.formal u).Class 0 T :=
  (run_class (LC.skill_formal.smooth (shiny_lc lay _)) hu).add
    ((shiny_network lay _).formal u)

/-! ### Formal transpose versus the dual machine -/

lemma run_dual [DecidableEq I] (l : Ground (LC I ℝ)) (v : Ground (I → ℝ)) :
    (LC.run (LC.dual l) v.rev).rev = LC.run (LC.formal l) v := by
  funext t x
  simp only [rev_apply, LC.run, LC.dual, j2_rev, j1_rev, neg_neg]
  simp only [LC.resid, boxJet, LC.rev, LC.lower, revMat, LC.a, LC.b, LC.c,
    Matrix.of_apply, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
  have alg (i j) (a : ℝ) :
      revSign i * revSign j * a * (revSign i * revSign j) = a := by
    rw [mul_right_comm, mul_mul_mul_comm (revSign i), revSign_mul, revSign_mul,
      one_mul, one_mul]
  simp only [alg, revSign_mul, one_smul]
  rfl

lemma pane_reflect (p) (n) :
    pane p (-n-1) = Icc (-tick p (n+1)) (-tick p n) := by
  unfold pane tick
  push_cast
  congr 1 <;> ring

lemma readings_dual (hp : 0 < d.span) (ha : 0 < pad) (ht : d.Timed pad)
    (hc : (d.sender j).Class 0 (pane d.span n))
    (hv : v.Class 0 (pane d.span n)) :
    d.dual.readings v.rev (-n-1) j = d.sendReading v n j := by
  rw [readings_pane (d := d.dual) hp ha ((ht.dual hp ha).sensor j),
    send_pane hc hv, brickForm_eq hc hv, brickPair_eq hc hv]
  have dot t x : Delay.dot (d.dual.sensor j t x) (v.rev.j1 t x) =
      d.sender j (-t) x ⬝ᵥ v (-t) x := by
    simp only [Delay.dot, Delay.dual, Pi.zero_apply, zero_dotProduct,
      Finset.sum_const_zero, add_zero]
    rfl
  simp_rw [dot]
  rw [show d.dual.span = d.span from rfl, pane_reflect, integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (neg_le_neg (tick_lt hp n).le),
    ← intervalIntegral.integral_of_le (tick_lt hp n).le,
    intervalIntegral.integral_comp_neg (fun t => ∫ x in cube, d.sender j t x ⬝ᵥ v t x),
    neg_neg, neg_neg]

lemma Network.dual (hd : Network d (Icc a b)) (h : a < b)
    (left : d.Aligned a) (right : d.Aligned b) (hv : v.Class 0 (Icc a b)) :
    EqOn (d.dual.act v.rev).rev (d.formal v) (Icc a b) := by
  by_cases hn : d.count = 0
  · intro t _
    funext x
    rw [rev_apply]
    simp [Delay.act, Delay.formal, push, show d.dual.count = 0 from hn, hn]
  obtain ⟨hp, pad, ha, ht⟩ := hd.window hn
  refine stitch (fun x y => EqOn (d.dual.act v.rev).rev (d.formal v) (Icc x y))
    hp h (left hn) (right hn) ?_ ?_
  · intro n hs t ht'
    funext x
    have ht'' : -t ∈ pane d.dual.span (-n-1) := by
      rw [pane_reflect]; exact ⟨neg_le_neg ht'.2, neg_le_neg ht'.1⟩
    have q j : Quiet d.dual.span (d.dual.sender j) :=
      quiet_late ((ht.dual hp ha).sender j) hp ha
    rw [rev_apply, Delay.act, Delay.formal,
      push_pane (p := d.dual.span) hp (fun i _ => q i) _ ht'',
      push_pane hp (fun i _ => quiet_demod hp ha ht i) _ ht']
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [readings_dual hp ha ht ((hd.sender i (Finset.mem_range.mp hi)).mono hs) (hv.mono hs)]
    simp only [Delay.dual, rev_apply, neg_neg]
  · intro x y z _ _ _ h1 h2 t ht'
    rcases le_total t y with h | h
    · exact h1 ⟨ht'.1,h⟩
    · exact h2 ⟨h,ht'.2⟩

theorem reciprocityAPI : ReciprocityAPI where
  cont_raw := cont_raw
  cont_formal := cont_formal
  dual {I} _ _ {m} {_ a b v} lay h ha hb hv := by
    rw [raw_eq (m := m.dual) rfl rfl]
    have hd := (shiny_network lay _).dual h ha hb (hv.of_le (by decide))
    change EqOn ((LC.run (LC.dual m.lc) v.rev).rev + _) (_ + _) _
    rw [run_dual]
    exact fun _ ht => congrArg (_ + ·) (hd ht)
  pairing lay h ha hb hu up hv vp := by
    rw [← brickForm_eq (cont_raw lay hu) hv, ← brickForm_eq hu (cont_formal lay hv),
      raw_eq lay.layout.choice lay.layout.damp, Machine.formal,
      map_add, LinearMap.add_apply, map_add,
      feedback h (shiny_network lay _) ha hb (hu.of_le (by decide)) up (hv.of_le (by decide)),
      wave h (shiny_lc lay _) (fun t _ => lay.lc.per t)
        (fun t _ x => (lay.layout.good t x).1.1) hu up hv vp,
      add_right_comm]

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.IBP.fluxAPI
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.IBP.reciprocityAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.IBP
