module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.APIBulkTerms
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Jacobian calculus for the wall/cone comparison

Absolute Jacobians in Cartesian spaces, with composition and
triangularity rules. We need only first derivatives.

Then the chart used to integrate an edge in the wall term.

* On `region` (full-measure in the spacelike cone), factor the momentum
  p = polar(u,v). Both orders occur; u singles out the null vector
  polar(u,u) orthogonal to p. For the other edge (momentum -p) we use
  v and -u instead.
* Fix one edge, one order, and either positive or negative scales.
  Pairs of spinors with that momentum difference are parameterized by
  phases, a scale s and a real column n. Before the phases both real
  parts equal n; imaginary parts b,c are given by `split`: b-c = s u,
  b+c = v/s. Varying also p gives a full-dimensional bijective chart
  with explicit Jacobian.
* Why surjective: for such spinors x,y, complex wedges with u
  have the same magnitude. We rotate to make those wedges equal (tune),
  then x-y is a multiple of u, and a common rotation makes x-y=i s u.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Conic

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix RealArith

open Function Matrix Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open MeasureTheory Plane
open scoped CartVolume FastComplex Real FastInstances.Normed

open Classical Cartesian

variable {X Y Z W : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Cartesian X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Cartesian Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Cartesian Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [Cartesian W]
    {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Matrix with a common index set for columns and rows. -/
def matr (L : X → Y) (a : ι ≃ Idx X) (b : ι ≃ Idx Y) : Matrix ι ι ℝ :=
  of fun i j ↦ coords (L (unitVec (a j))) (b i)

structure Scales (L : X → Y) (r : ℝ) : Prop where
  dim : Nonempty (Idx X ≃ Idx Y)
  eq {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι ≃ Idx X) (b : ι ≃ Idx Y) :
    r = |(matr L a b).det|

structure Jac (f : X → Y) (x : X) (r : ℝ) : Prop where
  diff : DifferentiableAt ℝ f x
  scale : Scales (fderiv ℝ f x) r

theorem matr_comp (L : X → Y) (M : Y →L[ℝ] Z)
    (a : ι ≃ Idx X) (b : ι ≃ Idx Y) (c : ι ≃ Idx Z) :
    matr (M ∘ L) a c = matr M b c * matr L a b := by
  ext i j
  simp only [mul_apply, matr, of_apply, Function.comp_apply]
  conv_lhs => rw [← sum_unitVec (L _)]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  symm; exact Fintype.sum_equiv b _ _ fun _ ↦ mul_comm ..

variable {f : X → Y} {g : Y → Z} {x : X} {r s : ℝ}

namespace Jac

theorem congr (h : Jac f x r) {f' : X → Y}
    (e : f' =ᶠ[𝓝 x] f) (eq : r = s) : Jac f' x s :=
  ⟨h.diff.congr_of_eventuallyEq e, by rw [e.fderiv_eq, ← eq]; exact h.scale⟩

theorem val (h : Jac f x r) (eq : r = s) : Jac f x s := eq ▸ h

theorem mk' (h : DifferentiableAt ℝ f x)
    [DecidableEq ι] (a : ι ≃ Idx X) (b : ι ≃ Idx Y)
    (e : |(matr (fderiv ℝ f x) a b).det| = r) :
    Jac f x r := by
  refine ⟨h, ⟨a.symm.trans b⟩, ?_⟩
  intro k _ _ u v
  rw [← e, ← abs_det_submatrix_equiv_equiv (v.trans b.symm) (u.trans a.symm)]
  congr 2
  ext
  simp [matr]

theorem then_do (h : Jac f x r) (k : Jac g (f x) s) :
    Jac (fun y ↦ g (f y)) x (r * s) := by
  obtain ⟨a⟩ := h.scale.dim
  obtain ⟨b⟩ := k.scale.dim
  refine mk' (k.diff.comp x h.diff) (Equiv.refl _) (a.trans b) ?_
  rw [fderiv_fun_comp x k.diff h.diff]
  rw [ContinuousLinearMap.coe_comp]
  rw [matr_comp _ _ _ a, det_mul, abs_mul, ← h.scale.eq, ← k.scale.eq, mul_comm]

theorem of_post (h : DifferentiableAt ℝ f x)
    (k : Jac g (f x) s) (hne : s ≠ 0)
    (e : Jac (fun y ↦ g (f y)) x (r * s)) :
    Jac f x r := by
  obtain ⟨a⟩ := e.scale.dim
  obtain ⟨b⟩ := k.scale.dim
  refine mk' h (Equiv.refl _) (a.trans b.symm) ?_
  have q := e.scale.eq (Equiv.refl _) a
  rw [fderiv_fun_comp x k.diff h, ContinuousLinearMap.coe_comp] at q
  rw [matr_comp _ _ _ (a.trans b.symm), det_mul, abs_mul, ← k.scale.eq, mul_comm] at q
  exact mul_left_cancel₀ hne q.symm

variable (X) in
theorem card_eq : Fintype.card (Idx X) = Module.finrank ℝ X :=
  (coords.toLinearEquiv.finrank_eq.trans (Module.finrank_fintype_fun_eq_card ℝ)).symm

theorem lin_of_iso (h : ∀ u v, pairing (f u) (f v) = pairing u v) : Lin f := by
  constructor
  · intro u v
    rw [← sub_eq_zero, ← pairing_self_eq_zero, sub_eq_add_neg, ← neg_one_smul ℝ]
    simp only [pairing_add, pairing_smul, add_pairing, smul_pairing, h]
    ring
  · intro c u
    rw [← sub_eq_zero, ← pairing_self_eq_zero, sub_eq_add_neg, ← neg_one_smul ℝ]
    simp only [pairing_add, pairing_smul, add_pairing, smul_pairing, h]
    ring

theorem iso (x) (hd : Module.finrank ℝ X = Module.finrank ℝ Y)
    (h : ∀ u v, pairing (f u) (f v) = pairing u v) :
    Jac f x 1 := by
  have := fd X
  have hf := lin_of_iso h
  let a := Equiv.refl (Idx X)
  let b := Fintype.equivOfCardEq ((card_eq X).trans (hd.trans (card_eq Y).symm))
  refine mk' (f := f) (hf.clm.differentiableAt) a b ?_
  have e : (fderiv ℝ f x : X → Y) = f := congrArg _ (hf.clm.fderiv (x := x))
  rw [e]
  have mt : (matr f a b)ᵀ * matr f a b = 1 := by
    ext i j
    simp only [mul_apply, transpose_apply, matr, of_apply]
    refine Eq.trans ?_ ((pairing_eq (f (unitVec i)) (f (unitVec j))).symm.trans ?_)
    · exact Fintype.sum_equiv b _ _ fun _ ↦ rfl
    · rw [h, unitVec_pairing, coords_unitVec, Pi.single_apply, one_apply]
  apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs, sq]
  simpa using congrArg det mt

protected theorem id (x : X) : Jac (fun x ↦ x) x 1 :=
  iso x rfl fun _ _ ↦ rfl

theorem real {f : ℝ → ℝ} {x d : ℝ} (h : HasDerivAt f d x) :
    Jac f x |d| := by
  refine mk' h.differentiableAt (Equiv.refl Unit) (Equiv.refl Unit) ?_
  rw [det_unique]
  have hu : unitVec (() : Idx ℝ) = (1:ℝ) :=
    (congrFun (coords_unitVec (E := ℝ) ()) ()).trans (Pi.single_eq_same ..)
  change |fderiv ℝ f x (unitVec ())| = _
  rw [hu, ← deriv, h.deriv]

theorem unit_inl (i : Idx X) :
    unitVec (E := X × Y) (Sum.inl i) = (unitVec i, 0) := by
  apply coords.injective
  rw [coords_unitVec]
  change Pi.single _ 1 = _
  funext j; cases j <;> simp [Pi.single_apply, coords_inl, coords_inr, coords_unitVec]
  split_ifs <;> grind

theorem unit_inr (i : Idx Y) :
    unitVec (E := X × Y) (Sum.inr i) = (0, unitVec i) := by
  apply coords.injective
  rw [coords_unitVec]
  funext j; cases j <;> simp [Pi.single_apply, coords_inl, coords_inr, coords_unitVec]
  split_ifs <;> grind

theorem triangular {p : X × Y} {F : X × Y → Z × W}
    (h : DifferentiableAt ℝ F p)
    (hz : ∀ y, (F (p.1, y)).1 = (F p).1)
    (ha : Jac (fun x ↦ (F (x, p.2)).1) p.1 r)
    (hb : Jac (fun y ↦ (F (p.1, y)).2) p.2 s) :
    Jac F p (r*s) := by
  obtain ⟨u⟩ := ha.scale.dim
  obtain ⟨v⟩ := hb.scale.dim
  refine mk' h (Equiv.refl (Idx X ⊕ Idx Y)) (Equiv.sumCongr u v) ?_
  let L := fderiv ℝ F p
  let C := of fun (i : Idx Y) (j : Idx X) ↦ coords (L (unitVec j,0)).2 (v i)
  rw [ha.scale.eq (Equiv.refl _) u, hb.scale.eq (Equiv.refl _) v, ← abs_mul,
    ← det_fromBlocks_zero₁₂ _ C]
  congr 2
  have hx := h.hasFDerivAt.comp (f := fun x ↦ (x,p.2)) p.1
    ((hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1))
  have hy := h.hasFDerivAt.comp (f := fun y ↦ (p.1,y)) p.2
    ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2))
  simp only [Function.comp_def] at hx hy
  rw [hx.fst.fderiv, hy.snd.fderiv]
  have hz' (y) : (L (0,y)).1 = 0 :=
    DFunLike.congr_fun (hy.fst.unique ((hasFDerivAt_const (F p).1 p.2).congr_of_eventuallyEq
      (Eventually.of_forall hz))) y
  ext i j
  cases i <;> cases j <;> simp only [matr, of_apply, Equiv.refl_apply, unit_inl, unit_inr]
  · rfl
  · change coords (L _).1 _ = 0
    rw [hz', map_zero]; rfl
  · rfl
  · rfl

theorem skew {p : X × Y} {f : X → Z} {g : X × Y → W}
    (ha : Jac f p.1 r) (hd : DifferentiableAt ℝ g p)
    (hb : Jac (fun y ↦ g (p.1,y)) p.2 s) :
    Jac (fun q ↦ (f q.1, g q)) p (r*s) :=
  triangular ((ha.diff.comp p differentiableAt_fst).prodMk hd) (fun _ ↦ rfl) ha hb

theorem prod {p : X × Y} {f : X → Z} {g : Y → W}
    (ha : Jac f p.1 r) (hb : Jac g p.2 s) :
    Jac (fun q ↦ (f q.1,g q.2)) p (r*s) :=
  ha.skew (hb.diff.comp p differentiableAt_snd) hb

theorem sub_const (h : Jac f x r) (c : Y) :
    Jac (fun y ↦ f y - c) x r :=
  ⟨h.diff.sub_const _, by rw [fderiv_sub_const]; exact h.scale⟩

theorem add_const (h : Jac f x r) (c : Y) :
    Jac (fun y ↦ f y + c) x r :=
  ⟨h.diff.add_const _, by rw [fderiv_add_const]; exact h.scale⟩

theorem negate (x : X) : Jac (fun y ↦ -y) x 1 :=
  iso x rfl fun u v ↦ by rw [pairing_eq, pairing_eq u]; simp

theorem det_self (L : X →L[ℝ] X) :
    (matr L (Equiv.refl _) (Equiv.refl _)).det = L.det := by
  let b := Module.Basis.ofEquivFun (coords (E := X)).toLinearEquiv
  exact LinearMap.det_toMatrix b L.toLinearMap

theorem det {f : X → X} (h : Jac f x r) :
    r = |(fderiv ℝ f x).det| := by
  rw [h.scale.eq (Equiv.refl _) (Equiv.refl _), det_self]

theorem smul (c : ℝ) (x : X) :
    Jac (fun y ↦ c • y) x (|c| ^ Module.finrank ℝ X) := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) x).const_smul c
  change HasFDerivAt (fun y ↦ c • y) _ _ at h
  refine mk' h.differentiableAt (Equiv.refl _) (Equiv.refl _) ?_
  rw [det_self, h.fderiv]
  change |LinearMap.det (c • LinearMap.id (M := X))| = _
  simp [LinearMap.det_smul, abs_pow]

end Jac

variable [MeasureSpace X] [BorelSpace X] [CartesianVol X]
    [MeasureSpace Y] [BorelSpace Y] [CartesianVol Y]

omit [BorelSpace X] in
private theorem iso (a : Idx X ≃ Idx Y) :
    ∃ e : X ≃L[ℝ] Y, MeasurePreserving e ∧ (∀ y, Jac e.symm y 1) := by
  let p := ContinuousLinearEquiv.piCongrLeft ℝ (fun _ ↦ ℝ) a
  refine ⟨coords.trans (p.trans coords.symm),
    ((mp_symm Y).comp (volume_measurePreserving_piCongrLeft _ a)).comp CartesianVol.mp,
    fun y ↦ Jac.iso y ?_ ?_⟩
  · rw [← Jac.card_eq, ← Jac.card_eq, Fintype.card_congr a]
  intro u v
  rw [pairing_eq, pairing_eq u]
  change (coords (coords.symm (p.symm (coords u)))) ⬝ᵥ
    coords (coords.symm (p.symm (coords v))) = _
  rw [coords.apply_symm_apply, coords.apply_symm_apply]
  exact Fintype.sum_equiv a _ _ fun _ ↦ rfl

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem transfer {S : Set X} {j : X → ℝ}
    (hs : MeasurableSet S) (hj : ∀ x ∈ S, Jac f x (j x))
    (hi : Set.InjOn f S) {w : Y → A} (hw : IntegrableOn w (f '' S)) :
    IntegrableOn (fun x ↦ j x • w (f x)) S ∧
      (∫ y in f '' S, w y) = ∫ x in S, j x • w (f x) := by
  have := fd X
  rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp
  obtain ⟨e,me,je⟩ := iso (hj x hx).scale.dim.some
  let k := e.symm ∘ f
  have jk y hy : Jac k y (j y) := ((hj y hy).then_do (je _)).val (mul_one _)
  have hd y hy := (jk y hy).diff.hasFDerivAt.hasFDerivWithinAt (s := S)
  have hk : Set.InjOn k S := e.symm.injective.injOn.comp hi (Set.mapsTo_univ ..)
  have he y : e (k y) = f y := e.apply_symm_apply _
  have im : f '' S = e '' (k '' S) := by rw [← Set.image_comp, show _ ∘ k = f from funext he]
  rw [im] at hw ⊢
  have em := e.toHomeomorph.measurableEmbedding
  let v := w ∘ e
  have eq : (fun x ↦ |(fderiv ℝ k x).det| • v (k x)) =ᵐ[volume.restrict S]
      fun x ↦ j x • w (f x) :=
    (ae_restrict_mem hs).mono fun x hx ↦ by dsimp only; rw [(jk x hx).det, ← he x]; rfl
  have hv : IntegrableOn v (k '' S) :=
    (me.restrict_image_emb em _).integrable_comp_of_integrable hw
  constructor
  · exact Integrable.congr ((integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume hs hd hk v).mp hv) eq
  · rw [me.setIntegral_image_emb em]
    exact (integral_image_eq_integral_abs_det_fderiv_smul volume hs hd hk v).trans
      (integral_congr_ae eq)

/-! ## Factoring spacelike covectors -/

abbrev Col := V 2
abbrev Mom := V 3
abbrev ImPair := Col × Col

def diffMom (x : ImPair) : Mom := polar x.1 x.1 - polar x.2 x.2
def root (p : Mom) : ℝ := Real.sqrt (minkSq p)
def height (p : Mom) : ℝ := p 1 - p 0
def region : Set Mom := {p | 0 < minkSq p ∧ height p ≠ 0}

theorem diffMom_eq (x) : diffMom x = polar (x.1 - x.2) (x.1 + x.2) := by
  rw [polar_add, (bil_polar.left _).map_sub, (bil_polar.left _).map_sub,
    polar_comm x.2 x.1, diffMom]; abel

theorem qua_diffMom : Qua diffMom :=
  (bil_polar.diag.pre Lin.fst).sub (bil_polar.diag.pre Lin.snd)

theorem qua_sq : Qua minkSq := bil_mink.diag

theorem lin_height : Lin height where
  map_add := by intros; simp only [height, Pi.add_apply]; ring
  map_smul := by intros; simp only [height, Pi.smul_apply, smul_eq_mul]; ring

theorem region_open : IsOpen region :=
  (isOpen_lt continuous_const qua_sq.continuous).inter
    (isOpen_ne_fun lin_height.continuous continuous_const)

theorem region_neg {p} (hp : p ∈ region) : (-p) ∈ region :=
  ⟨by rw [qua_sq.neg]; exact hp.1, by rw [lin_height.map_neg]; exact neg_ne_zero.mpr hp.2⟩

theorem root_pos {p} (hp : p ∈ region) : 0 < root p := Real.sqrt_pos.mpr hp.1
theorem root_sq {p} (hp : p ∈ region) : root p ^ 2 = minkSq p := Real.sq_sqrt hp.1.le

@[simp] theorem root_neg (p) : root (-p) = root p := by rw [root, qua_sq.neg]; rfl

theorem sq_diffMom (x) : minkSq (diffMom x) = wedge x.1 x.2 ^ 2 := by
  rw [diffMom_eq, minkSq, mink_polar]
  simp only [wedge, Pi.add_apply, Pi.sub_apply]
  rarith

theorem root_diffMom (x) : root (diffMom x) = |wedge x.1 x.2| := by
  rw [root, sq_diffMom, Real.sqrt_sq_eq_abs]

theorem height_polar (u v : Col) : height (polar u v) = u 0 * v 0 := by
  simp [height, polar]; ring

private def lead (x : ImPair) : ℝ := x.1 0 - x.2 0

private def harvest (x : ImPair) : Mom × ℝ := (diffMom x, lead x)

private theorem lead_lin : Lin lead where
  map_add := by intros; simp only [lead, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  map_smul := by
    intros; simp only [lead, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring

private def row : Fin 4 ≃ Idx (Mom × ℝ) :=
  (finSumFinEquiv (m := 3) (n := 1)).symm.trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.ofUnique (α := Fin 1) (β := Unit)))

private def col : Fin 4 ≃ Idx ImPair := (finSumFinEquiv (m := 2) (n := 2)).symm

private def jacHarvest (x : ImPair) : Mat 4 4 :=
  let b := x.1 0
  let h := x.1 1
  let c := x.2 0
  let d := x.2 1
  !![-b,-h,c,d; b,-h,-c,d; h,b,-d,-c; 1,0,-1,0]

private theorem harvest_matrix (x) :
    matr (fderiv ℝ harvest x) col row = jacHarvest x := by
  have dh : fderiv ℝ harvest x = (fderiv ℝ diffMom x).prod lead_lin.clm :=
    ((qua_diffMom.differentiable x).hasFDerivAt.prodMk lead_lin.clm.hasFDerivAt).fderiv
  have cols (v : ImPair) j : coords v (col j) =
      arr4 (v.1 0) (v.1 1) (v.2 0) (v.2 1) j := by fin_cases j <;> rfl
  have rows (p : Mom) (r : ℝ) i : coords (p,r) (row i) =
      arr4 (p 0) (p 1) (p 2) r i := by fin_cases i <;> rfl
  have action v i : coords (fderiv ℝ harvest x v) (row i) =
      ∑ j, jacHarvest x i j * coords v (col j) := by
    rw [dh, ContinuousLinearMap.prod_apply, rows, qua_diffMom.d,
      show lead_lin.clm v = lead v by rfl, Fin.sum_univ_four]
    simp only [cols, diffMom, lead, Prod.fst_add, Prod.snd_add, polar, Pi.sub_apply,
      Pi.add_apply, arr3_0, arr3_1, arr3_2]
    fin_cases i <;> simp [jacHarvest] <;> rarith
  ext i j
  simp [matr, action, coords_unitVec, Pi.single_apply]

private theorem harvest_det (x) :
    (jacHarvest x).det = 2 * lead x * wedge x.1 x.2 := by
  rw [det_succ_row _ 3, Fin.sum_univ_four]
  simp [jacHarvest, det_fin_three, Fin.succAbove, lead, wedge]
  rarith

private theorem harvest_jac (x) :
    Jac harvest x (2 * |lead x| * root (diffMom x)) := by
  have hd : DifferentiableAt ℝ harvest x :=
    (qua_diffMom.differentiable x).prodMk lead_lin.clm.differentiableAt
  apply Jac.mk' hd col row
  rw [harvest_matrix, harvest_det, abs_mul, abs_mul, root_diffMom, abs_of_pos]
  norm_num

/-- Two orders, indexed by `d`. -/
def factor (d : Bool) (p : Mom) : Col :=
  if d then arr2 (height p) (p 2 + root p)
  else arr2 1 ((p 2 - root p)/height p)

/-- Tag `e` is `false` on the left edge, `true` on the right edge. -/
def uFac (e d : Bool) (p : Mom) : Col := if e then factor (!d) p else factor d p
def vFac (e d : Bool) (p : Mom) : Col := if e then -factor d p else factor (!d) p

@[simp] theorem root_change (e p) : root (negate e p) = root p := by cases e <;> simp
@[simp] theorem undo (e) (p : Mom) : negate e (negate e p) = p := by cases e <;> simp

theorem change_mem (e) {p} (hp : p ∈ region) : negate e p ∈ region := by
  cases e; exact hp
  exact region_neg hp

variable {p : Mom} (hp : p ∈ region) (e d : Bool)
include hp

theorem factor_zero : factor d p 0 ≠ 0 := by
  cases d
  · exact one_ne_zero
  · exact hp.2

theorem u_zero : uFac e d p 0 ≠ 0 := by cases e <;> exact factor_zero hp _

theorem polar_factor : polar (factor d p) (factor (!d) p) = p := by
  suffices polar (factor false p) (factor true p) = p from by
    cases d
    · exact this
    · rw [polar_comm]; exact this
  have he : (p 2 - root p)/height p * height p = p 2 - root p := div_mul_cancel₀ _ hp.2
  have hy : (p 2 - root p)/height p * (p 2 + root p) = -p 0 - p 1 := by
    rw [div_mul_eq_mul_div, div_eq_iff hp.2]
    rw [show _ = p 2 ^2 - root p ^2 from (show (p 2 - root p)*(p 2 + root p) = _ by ring), root_sq hp, minkSq, mink_def, height]; ring
  apply ext3 <;> simp [factor, polar, he, hy] <;> simp only [height] <;> ring

theorem polar_uv : polar (uFac e d p) (vFac e d p) = negate e p := by
  cases e
  · exact polar_factor hp d
  · change polar (factor (!d) p) (-factor d p) = -p
    rw [(bil_polar.right _).map_neg, polar_comm, polar_factor hp d]

theorem factors_apart : wedge (factor d p) (factor (!d) p) ≠ 0 := by
  intro h
  apply hp.1.ne'
  rw [← polar_factor hp d, minkSq, mink_polar]
  simp [h]

theorem diff_factor : DifferentiableAt ℝ (factor d) p := by
  have hr : DifferentiableAt ℝ root p := (qua_sq.differentiable p).sqrt hp.1.ne'
  have hh : DifferentiableAt ℝ height p := lin_height.clm.differentiableAt
  have hp2 : DifferentiableAt ℝ (fun q ↦ q 2) p := by fun_prop
  rw [differentiableAt_pi]
  cases d <;> intro i <;> fin_cases i
  · exact differentiableAt_const _
  · change DifferentiableAt ℝ (fun q ↦ (q 2-root q)/height q) p
    fun_prop (disch := exact hp.2)
  · exact hh
  · exact hp2.add hr

theorem diff_u : DifferentiableAt ℝ (uFac e d) p := by
  cases e <;> exact diff_factor hp _

theorem diff_v : DifferentiableAt ℝ (vFac e d) p := by
  cases e
  · exact diff_factor hp _
  · exact (diff_factor hp d).neg

omit hp

def split (e d : Bool) (p : Mom) (s : ℝ) : ImPair :=
  ((2⁻¹ : ℝ) • (s • uFac e d p + s⁻¹ • vFac e d p),
   (2⁻¹ : ℝ) • (s⁻¹ • vFac e d p - s • uFac e d p))

theorem split_sub (p s) : (split e d p s).1 - (split e d p s).2 = s • uFac e d p := by
  dsimp [split]; module

theorem split_add (p s) : (split e d p s).1 + (split e d p s).2 = s⁻¹ • vFac e d p := by
  dsimp [split]; module

private theorem lead_split (p s) : lead (split e d p s) = s * uFac e d p 0 :=
  congrFun (split_sub ..) 0

include hp

theorem split_diffMom {s} (hs : s ≠ 0) :
    diffMom (split e d p s) = negate e p := by
  rw [diffMom_eq, split_sub, split_add, smul_polar, polar_smul, polar_uv hp,
    smul_smul, mul_inv_cancel₀ hs, one_smul]

theorem split_inj : Injective (split e d p) := by
  intro s t h
  exact mul_right_cancel₀ (u_zero hp e d)
    (by rw [← lead_split, h, lead_split])

theorem jac_split {s} (hs : s ≠ 0) :
    Jac (uncurry (split e d)) (p,s) (1 / (2 * |s| * root p)) := by
  have hu := diff_u hp e d
  have hv := diff_v hp e d
  have hd : DifferentiableAt ℝ (uncurry (split e d)) (p,s) := by
    unfold uncurry split
    fun_prop (disch := exact hs)
  have hj := harvest_jac (split e d p s)
  rw [lead_split, split_diffMom hp _ _ hs, root_change, abs_mul] at hj
  have hr := root_pos hp
  have h0 := u_zero hp e d
  refine Jac.of_post hd hj (by positivity) ?_
  have hj' : Jac (fun q : Mom × ℝ ↦ (negate e q.1, q.2 * uFac e d q.1 0)) (p,s)
      (1 * |uFac e d p 0|) := by
    apply Jac.skew
    · cases e; exact Jac.id _
      exact Jac.negate _
    · fun_prop
    · exact Jac.real (by simpa using (hasDerivAt_id' s).mul_const (uFac e d p 0))
  refine hj'.congr ?_ (by field_simp)
  have op : IsOpen (region ×ˢ {s : ℝ | s ≠ 0}) := region_open.prod (isOpen_ne_fun continuous_id continuous_const)
  filter_upwards [op.mem_nhds (show (p,s) ∈ region ×ˢ {s | s ≠ 0} from ⟨hp,hs⟩)]
    with q hq
  rw [harvest, uncurry, split_diffMom hq.1 e d hq.2, lead_split]

omit hp

private theorem ext2 {u v : Col} (h : u 0 = v 0) (k : u 1 = v 1) : u = v := by
  funext i; fin_cases i <;> assumption

theorem polar_unique {u : Col} (hu : u 0 ≠ 0) : Injective (polar u) := by
  intro x y h
  have hx := congrArg height h
  rw [height_polar, height_polar] at hx
  have hx := mul_left_cancel₀ hu hx
  apply ext2 hx
  have hs := congrFun h 2
  simp only [polar, arr3_2, hx] at hs
  exact mul_left_cancel₀ hu (by rarith [hs])

theorem diff_unique {x y : ImPair} (hd : diffMom x = diffMom y)
    (hs : x.1 - x.2 = y.1 - y.2) (hz : (y.1 - y.2) 0 ≠ 0) : x = y := by
  rw [diffMom_eq, diffMom_eq, hs] at hd
  have ha := polar_unique hz hd
  apply Prod.ext
  · calc
      x.1 = (2⁻¹ : ℝ) • ((x.1 - x.2) + (x.1 + x.2)) := by module
      _ = y.1 := by rw [hs, ha]; module
  · calc
      x.2 = (2⁻¹ : ℝ) • ((x.1 + x.2) - (x.1 - x.2)) := by module
      _ = y.2 := by rw [hs, ha]; module

theorem wedge_zero_par {u v : Col} (hu : u 0 ≠ 0) (h : wedge u v = 0) :
    ∃ s : ℝ, v = s • u := by
  refine ⟨v 0 / u 0, ext2 ?_ ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
  · rw [div_mul_cancel₀ _ hu]
  rw [div_mul_eq_mul_div, eq_div_iff hu]
  unfold wedge at h; rarith [h]

theorem diff_nonzero {x} (hx : diffMom x ∈ region) :
    (x.1 - x.2) 0 ≠ 0 := by
  have h := hx.2
  rw [diffMom_eq, height_polar] at h
  exact left_ne_zero_of_mul h

include hp

theorem eq_split {x} {s : ℝ} (hd : diffMom x = negate e p)
    (hs : x.1 - x.2 = s • uFac e d p) :
    s ≠ 0 ∧ x = split e d p s := by
  have hz := diff_nonzero (hd.symm ▸ change_mem e hp)
  rw [hs, Pi.smul_apply, smul_eq_mul] at hz
  have hs0 := left_ne_zero_of_mul hz
  exact ⟨hs0, diff_unique (hd.trans (split_diffMom hp e d hs0).symm)
    (hs.trans (split_sub ..).symm) (by rw [split_sub]; exact hz)⟩

theorem exists_split {x} (hd : diffMom x = p) :
    ∃ d s, s ≠ 0 ∧ x = split false d p s := by
  let w := x.1 - x.2
  suffices ∃ d, wedge (factor d p) w = 0 by
    obtain ⟨d,h⟩ := this
    obtain ⟨s,e⟩ := wedge_zero_par (factor_zero hp d) h
    exact ⟨d,s,eq_split hp false d hd e⟩
  have h : mink p (polar w w) = 0 := by rw [← hd, diffMom_eq, mink_polar]; simp [w]
  rw [← polar_factor hp false, mink_polar] at h
  have : wedge (factor false p) w * wedge (factor (!false) p) w = 0 := by rarith [h]
  rcases mul_eq_zero.mp this with a|a <;> exact ⟨_,a⟩

theorem split_unique {d d' s t} (ht : t ≠ 0)
    (he : split false d p s = split false d' p t) : d = d' ∧ s = t := by
  by_cases h : d = d'
  · subst d'
    exact ⟨rfl, split_inj hp _ _ he⟩
  have : d' = !d := by cases d <;> cases d' <;> simp_all
  subst d'
  have es : s • factor d p = t • factor (!d) p :=
    (split_sub false d p s).symm.trans (by rw [he]; exact split_sub ..)
  have w := congrArg (wedge (factor d p)) es
  rw [(bil_wedge.right _).map_smul, (bil_wedge.right _).map_smul,
    wedge_self, smul_zero, smul_eq_mul] at w
  exact False.elim (mul_ne_zero ht (factors_apart hp d) w.symm)

omit hp

/-! ## Aligned pairs and phase angles -/

theorem pair_cols (a b c d) :
    pairing (ofCols a b) (ofCols c d) = pairing a c + pairing b d := by
  rw [pairing_pi, dot_cols]; simp only [reCol_ofCols, imCol_ofCols]; rfl

local macro "jac_iso" : tactic =>
  `(tactic|
    (apply Jac.iso
     · simp [Module.finrank_prod, Mom, Col, V]
     · intros; simp only [pairing_prod]; ring))

abbrev Ang := ℝ × ℝ
abbrev Aligned := ImPair × Col

def aligned (x : Aligned) : Pr :=
  (ofCols x.2 x.1.1, ofCols x.2 x.1.2)

def alignPhases (x : Ang × Aligned) : Pr :=
  phases x.1 (aligned x.2)

private def read (C : Pr) : Col × Aligned :=
  (reCol C.1 - reCol C.2, (imCol C.1, imCol C.2), reCol C.2)

private theorem jac_read (C) : Jac read C 1 := by
  let g (C : Pr) : Aligned × Col :=
    (((imCol C.1, imCol C.2), reCol C.2), reCol C.1)
  let h (x : Aligned × Col) := (x.1, x.2 - x.1.2)
  have j : Jac g C 1 := by
    apply Jac.iso
    · simp [Pr, Aligned, Col, ImPair, Module.finrank_prod, V]
    · intro x y
      simp only [g, pairing_prod, pairing_pi]
      rw [dot_cols x.1, dot_cols x.2]; ring
  have k : Jac h (g C) (1*1) :=
    Jac.skew (Jac.id _) (by fun_prop) ((Jac.id _).sub_const _)
  have u : Jac (fun x ↦ (x.2, x.1)) (h (g C)) 1 := by jac_iso
  exact ((j.then_do k).then_do u).val (by norm_num)

private theorem polarAngle {f : Ang → Col} (hd : DifferentiableAt ℝ f 0) {b c : Col}
    (hb : HasDerivAt (fun t ↦ f (t,0)) b 0)
    (hc : HasDerivAt (fun t ↦ f (0,t)) c 0) :
    Jac f 0 |wedge b c| := by
  let e : Fin 2 ≃ Idx Ang := (finSumFinEquiv (m := 1) (n := 1)).symm.trans
    (Equiv.sumCongr (Equiv.ofUnique (α := Fin 1) (β := Unit)) (Equiv.ofUnique (α := Fin 1) (β := Unit)))
  have u : unitVec (E := ℝ) () = 1 :=
    (congrFun (coords_unitVec (E := ℝ) ()) ()).trans (Pi.single_eq_same ..)
  have hb' : fderiv ℝ f 0 (unitVec (e 0)) = b := by
    change fderiv ℝ f 0 (unitVec (Sum.inl ())) = _
    erw [Jac.unit_inl (X := ℝ) (Y := ℝ) (), u]
    exact (hd.hasFDerivAt.comp_hasDerivAt (f := fun t ↦ (t,0)) 0
      ((hasDerivAt_id' _).prodMk (hasDerivAt_const ..))).unique hb
  have hc' : fderiv ℝ f 0 (unitVec (e 1)) = c := by
    change fderiv ℝ f 0 (unitVec (Sum.inr ())) = _
    erw [Jac.unit_inr (X := ℝ) (Y := ℝ) (), u]
    exact (hd.hasFDerivAt.comp_hasDerivAt (f := fun t ↦ (0,t)) 0
      ((hasDerivAt_const ..).prodMk (hasDerivAt_id' _))).unique hc
  refine Jac.mk' hd e (Equiv.refl _) ?_
  simp only [det_fin_two, matr, of_apply, hb', hc']
  change |b 0 * c 1 - c 0 * b 1| = _
  rw [mul_comm (c 0), wedge]

private theorem read_zero (x) : read (alignPhases (0,x)) = (0,x) := by
  simp [read, alignPhases, aligned]

private theorem derivPhase (n b : Col) :
    HasDerivAt (fun t ↦ reCol (Spin.phase t (ofCols n b))) (-b) 0 := by
  simp only [reCol_phase, reCol_ofCols, imCol_ofCols]
  simpa using! ((Real.hasDerivAt_cos 0).smul_const n).sub ((Real.hasDerivAt_sin 0).smul_const b)

private theorem jac_zero (x : Aligned) :
    Jac alignPhases (0,x) |wedge x.1.1 x.1.2| := by
  have ha : Differentiable ℝ aligned := by
    apply Differentiable.prodMk
    · exact lin_ofCols.clm.differentiable.comp
        (show Differentiable ℝ (fun x : Aligned ↦ (x.2,x.1.1)) by fun_prop)
    · exact lin_ofCols.clm.differentiable.comp
        (show Differentiable ℝ (fun x : Aligned ↦ (x.2,x.1.2)) by fun_prop)
  have hd : DifferentiableAt ℝ alignPhases (0,x) :=
    (((contDiff_phases (n := 1)).differentiable (by simp)).comp
      (differentiable_fst.prodMk (ha.comp differentiable_snd))) _
  let F := read ∘ alignPhases
  have hf : DifferentiableAt ℝ F (0,x) := (jac_read _).diff.comp _ hd
  refine Jac.of_post hd (jac_read _) one_ne_zero ?_
  refine Jac.triangular hf (fun y ↦ by simp [read_zero]) ?_ ?_
  · have dm : DifferentiableAt ℝ (fun t ↦ (F (t,x)).1) 0 :=
      (hf.comp (f := fun t ↦ (t,x)) 0 (by fun_prop)).fst
    refine (polarAngle dm (b := -x.1.1) (c := x.1.2) ?_ ?_).val ?_
    · exact (derivPhase x.2 x.1.1).sub_const (reCol (Spin.phase 0 (ofCols x.2 x.1.2)))
    · exact (neg_neg x.1.2) ▸ ((derivPhase x.2 x.1.2).const_sub
        (reCol (Spin.phase 0 (ofCols x.2 x.1.1))))
    · rw [(bil_wedge.left _).map_neg, abs_neg]
  · simpa only [F, Function.comp_apply, read_zero] using Jac.id x

theorem jac_align (t x) :
    Jac alignPhases (t,x) |wedge x.1.1 x.1.2| := by
  have a : Jac (fun p : Ang × Aligned ↦ (p.1 - t,p.2)) (t,x) (1*1) :=
    Jac.prod ((Jac.id _).sub_const _) (Jac.id _)
  have b : Jac alignPhases (t - t,x) |wedge x.1.1 x.1.2| := by
    rw [sub_self]; exact jac_zero x
  have c (C) : Jac (phases t) C 1 := Jac.iso _ rfl fun _ _ ↦ pairing_phases ..
  refine ((a.then_do b).then_do (c _)).congr (Eventually.of_forall ?_) (by ring)
  intro p
  dsimp only [alignPhases]
  rw [← phases_add, add_sub_cancel]

/-- Each of two choices for the scale parameter. -/
def ray (σ : Bool) : Set ℝ := if σ then Set.Iio 0 else Set.Ioi 0

theorem open_ray (σ) : IsOpen (ray σ) := by
  cases σ
  · exact isOpen_Ioi
  · exact isOpen_Iio

theorem ray_ne {σ s} (hs : s ∈ ray σ) : s ≠ 0 := by
  cases σ
  · exact ne_of_gt hs
  · exact ne_of_lt hs

def angleBox : Set Ang := Set.Ioc (-π) π ×ˢ Set.Ioc (-π) π

abbrev Fiber := ℝ × Col
abbrev Chart := Mom × Fiber × Ang

def fiber (σ : Bool) : Set Fiber := ray σ ×ˢ Set.univ

theorem open_fiber (σ) : IsOpen (fiber σ) := (open_ray σ).prod isOpen_univ

def chart (σ : Bool) : Set Chart := region ×ˢ fiber σ ×ˢ angleBox

theorem meas_box : MeasurableSet angleBox := measurableSet_Ioc.prod measurableSet_Ioc

theorem meas_chart (σ) : MeasurableSet (chart σ) :=
  region_open.measurableSet.prod ((open_fiber σ).measurableSet.prod meas_box)

def attach (e d : Bool) (p : Mom) (x : Fiber) : Pr := aligned (split e d p x.1,x.2)

def orbit (e d : Bool) (z : Chart) : Pr :=
  phases z.2.2 (attach e d z.1 z.2.1)

def transferMom (C : Pr) := tang C.1 - tang C.2

@[simp] theorem tm_phases (t C) : transferMom (phases t C) = transferMom C := by
  simp [transferMom, phases]

theorem tm_aligned (x) : transferMom (aligned x) = diffMom x.1 := by
  simp [transferMom, aligned, tang, diffMom]

variable {σ : Bool}

theorem tm_orbit {z} (hz : z ∈ chart σ) :
    transferMom (orbit e d z) = negate e z.1 := by
  rw [orbit, tm_phases, attach, tm_aligned, split_diffMom hz.1 e d (ray_ne hz.2.1.1)]

theorem jac_orbit {z} (hz : z ∈ chart σ) :
    Jac (orbit e d) z (1/(2*|z.2.1.1|)) := by
  rcases z with ⟨p,⟨s,n⟩,t⟩
  have a : Jac (fun z : Chart ↦ (z.2.2,(z.1,z.2.1.1),z.2.1.2)) (p,(s,n),t) 1 := by
    apply Jac.iso
    · simp [Chart, Fiber, Module.finrank_prod]
    · intros; simp only [pairing_prod]; ring
  have hp := hz.1
  have hs := ray_ne hz.2.1.1
  change p ∈ region at hp
  change s ≠ 0 at hs
  have b := a.then_do (Jac.prod (Jac.id _) (Jac.prod (jac_split hp e d hs) (Jac.id _)))
  refine (b.then_do (jac_align t (split e d p s,n))).val ?_
  change _ * |wedge (split e d p s).1 _| = 1/(2*|s|)
  rw [← root_diffMom, split_diffMom hp e d hs, root_change]
  have hr := root_pos hp
  field_simp

/-! ## The phase chart is a bijection -/

private def mark (u : Col) (x : V 4) : ℂ :=
  ⟨wedge u (reCol x), wedge u (imCol x)⟩

open Spin

private theorem mark_phase (u t x) :
    mark u (phase t x) = cis t * mark u x := by
  apply Complex.ext <;> simp [mark, reCol_phase, imCol_phase, wedge, cis_re, cis_im] <;> ring

private theorem mark_norm (u x) :
    ‖mark u x‖ ^ 2 = -2 * mink (polar u u) (tang x) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mark, tang, bil_mink.add_right,
    mink_polar, mink_polar]
  dsimp only; ring

private def gap (u : Col) (C : Pr) : ℂ :=
  (asSpin C.1 0 - asSpin C.2 0) / (u 0)

private theorem gap_phase (u t r C) (h : cis t = cis r) :
    gap u (phases (t,r) C) = cis t * gap u C := by
  simp only [gap, phases, asSpin_phase_cis, Pi.smul_apply, smul_eq_mul]
  rw [h, ← mul_sub, mul_div_assoc]

private def tuned (u : Col) (C : Pr) : Prop := mark u C.1 = mark u C.2

private theorem tuned_phase {u C} (h : tuned u C) (t) : tuned u (phases (t,t) C) := by
  simp only [tuned, phases, mark_phase, show mark u _ = _ from h]

private theorem cis_match {z w : ℂ} (h : ‖z‖ = ‖w‖) : ∃ t, cis t * z = w := by
  by_cases he : z = 0
  · subst z
    simp at h
    exact ⟨0, by rw [mul_zero]; exact (norm_eq_zero.mp h.symm).symm⟩
  refine ⟨(w/z).arg, ?_⟩
  rw [cis_arg, div_mul_cancel₀ _ he]
  rw [norm_div, ← h, div_self (norm_ne_zero_iff.mpr he)]

include hp
private theorem tune_first {C} (hm : transferMom C = negate e p) :
    ∃ t, tuned (uFac e d p) (phases t C) := by
  let u := uFac e d p
  have hz : mink (polar u u) (tang C.1) = mink (polar u u) (tang C.2) := by
    rw [← sub_eq_zero, ← (bil_mink.right _).map_sub, ← transferMom, hm,
      ← polar_uv hp e d, mink_polar]
    simp [u]
  have h : ‖mark u C.1‖ = ‖mark u C.2‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [mark_norm, mark_norm, hz])
  obtain ⟨t,ht⟩ := cis_match h
  refine ⟨(t,0), ?_⟩
  simp only [tuned, phases, mark_phase, cis_zero, one_mul]
  exact ht

omit hp
private theorem lock {u : Col} (hu : u 0 ≠ 0)
    {x : Col} {r : ℝ} (hx : wedge u x = 0) (hr : x 0 = r * u 0) :
    x = r • u := by
  obtain ⟨s,rfl⟩ := wedge_zero_par hu hx
  rw [mul_right_cancel₀ hu hr]

private theorem aligned_of_tuned {u C} (hu : u 0 ≠ 0) (h : tuned u C)
    {s : ℝ} (hg : gap u C = s * Complex.I) :
    reCol C.1 = reCol C.2 ∧ imCol C.1 - imCol C.2 = s • u := by
  rw [gap, div_eq_iff (by exact_mod_cast hu)] at hg
  have r := congrArg Complex.re hg
  have i := congrArg Complex.im hg
  simp [asSpin_re, asSpin_im] at r i
  constructor
  · rw [← sub_eq_zero, ← zero_smul ℝ u]
    apply lock hu
    · rw [(bil_wedge.right _).map_sub, sub_eq_zero]; exact congrArg Complex.re h
    · rw [zero_mul]; exact r
  · apply lock hu
    · rw [(bil_wedge.right _).map_sub, sub_eq_zero]; exact congrArg Complex.im h
    · exact i

include hp
private theorem align_pair {C} (hm : transferMom C = negate e p)
    (h : tuned (uFac e d p) C)
    {s : ℝ} (hg : gap (uFac e d p) C = s * Complex.I) :
    s ≠ 0 ∧ ∃ n, C = attach e d p (s,n) := by
  obtain ⟨hr,hi⟩ := aligned_of_tuned (u_zero hp e d) h hg
  let x := (imCol C.1, imCol C.2)
  have a : C = aligned (x,reCol C.1) := Prod.ext (ofCols_reCol_imCol _).symm
    (by simp [aligned, x, hr])
  rw [a, tm_aligned] at hm
  obtain ⟨hs,hx⟩ := eq_split hp e d hm hi
  exact ⟨hs, _, a.trans (by rw [show x = _ from hx]; rfl)⟩

omit hp
private theorem ray_sign (σ : Bool) (x : ℝ)
    (hx : 0 ≤ x) (hne : negate σ x ≠ 0) : negate σ x ∈ ray σ := by
  cases σ
  · exact hx.lt_of_ne (Ne.symm hne)
  · exact (neg_nonpos.mpr hx).lt_of_ne hne

private theorem angles_box (C t) : ∃ t' ∈ angleBox, phases t' C = phases t C :=
  ⟨((cis t.1).arg,(cis t.2).arg), ⟨Complex.arg_mem_Ioc _,Complex.arg_mem_Ioc _⟩, by
    apply Prod.ext <;> apply asSpin_injective <;> simp [phases, asSpin_phase_cis,
      cis_arg (norm_cis _)]⟩

def pool : Set Pr := transferMom ⁻¹' region

theorem image_orbit (σ) : orbit e d '' chart σ = pool := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨z,hz,rfl⟩
    change transferMom _ ∈ region
    rw [tm_orbit e d hz]; exact change_mem _ hz.1
  intro C hC
  let p := negate e (transferMom C)
  have hp : p ∈ region := change_mem _ hC
  have hm : transferMom C = negate e p := (undo ..).symm
  obtain ⟨t,ht⟩ := tune_first hp e d hm
  let z := gap (uFac e d p) (phases t C)
  let s := negate σ ‖z‖
  have hn : ‖z‖ = ‖(s:ℂ) * Complex.I‖ := by
    cases σ <;> simp [s]
  obtain ⟨r,hr⟩ := cis_match hn
  obtain ⟨hs,n,ha⟩ := align_pair hp e d
    (by rw [tm_phases, tm_phases, hm]) (tuned_phase ht r)
    (by rw [gap_phase _ _ _ _ rfl]; exact hr)
  obtain ⟨t',ht',hh⟩ := angles_box (attach e d p (s,n)) (-((r,r)+t))
  refine ⟨(p,(s,n),t'), ⟨hp,⟨ray_sign _ _ (norm_nonneg _) hs,trivial⟩,ht'⟩, hh.trans ?_⟩
  rw [← ha, ← phases_add, ← phases_add, add_assoc, neg_add_cancel, phases_zero]

private theorem arg_cis {t} (ht : t ∈ Set.Ioc (-π) π) : (cis t).arg = t := by
  rw [cis_def, Complex.arg_exp_mul_I, toIocMod_eq_self]
  rw [show -π + 2 * π = π by ring]
  exact ht

private theorem tuned_attach (p x) : tuned (uFac e d p) (attach e d p x) := by
  apply Complex.ext <;> simp [mark, attach, aligned]
  rw [← sub_eq_zero, ← (bil_wedge.right _).map_sub, split_sub,
    (bil_wedge.right _).map_smul, wedge_self, smul_zero]

include hp

private theorem mark_ne {x : Fiber} (hs : x.1 ≠ 0) :
    mark (uFac e d p) (attach e d p x).1 ≠ 0 := by
  intro h
  let y := split e d p x.1
  have hi : wedge (uFac e d p) y.1 = 0 := by
    simpa [mark, attach, aligned] using congrArg Complex.im h
  have hw := root_diffMom y
  rw [split_diffMom hp e d hs, root_change] at hw
  apply (root_pos hp).ne'
  rw [hw, abs_eq_zero, wedge_comm, neg_eq_zero]
  have sub : y.1 - y.2 = x.1 • uFac e d p := split_sub ..
  have wh : wedge (y.1 - y.2) y.1 = 0 := by
    rw [sub, (bil_wedge.left _).map_smul, hi, smul_zero]
  simpa [(bil_wedge.left _).map_sub] using wh

private theorem gap_attach (x : Fiber) :
    gap (uFac e d p) (attach e d p x) = x.1 * Complex.I := by
  rw [gap, div_eq_iff (by exact_mod_cast u_zero hp e d)]
  apply Complex.ext <;> simp [attach, aligned, asSpin_re, asSpin_im]
  exact congrFun (split_sub ..) 0

omit hp
theorem eq_abs_ray {s t} (hs : s ∈ ray σ) (ht : t ∈ ray σ)
    (h : |s| = |t|) : s = t := by
  cases σ
  · rwa [abs_of_pos hs, abs_of_pos ht] at h
  · rwa [abs_of_neg hs, abs_of_neg ht, neg_inj] at h

include hp
private theorem angle_unique {t : Ang} {x y}
    (hx : x ∈ fiber σ) (hy : y ∈ fiber σ)
    (h : phases t (attach e d p x) = attach e d p y) :
    (cis t.1 = 1 ∧ cis t.2 = 1) ∧ x.1 = y.1 := by
  have hx0 := ray_ne hx.1
  have hz : cis t.1 = cis t.2 := by
    have ha := tuned_attach e d p y
    rw [← h] at ha
    simp only [tuned, phases, mark_phase] at ha
    rw [← show _ = _ from tuned_attach e d p x] at ha
    exact mul_right_cancel₀ (mark_ne hp e d hx0) ha
  have hg := gap_phase (uFac e d p) _ _ (attach e d p x) hz
  rw [Prod.mk.eta, h, gap_attach hp, gap_attach hp, ← mul_assoc] at hg
  have he := mul_right_cancel₀ Complex.I_ne_zero hg
  have hs : x.1 = y.1 := eq_abs_ray hx.1 hy.1 (by simpa using congrArg norm he.symm)
  rw [← hs] at he
  have ht : cis t.1 = 1 := mul_right_cancel₀ (by exact_mod_cast hx0)
    (he.symm.trans (one_mul _).symm)
  exact ⟨⟨ht,hz.symm.trans ht⟩,hs⟩

omit hp
private theorem angle_unique' {s t}
    (hs : s ∈ Set.Ioc (-π) π) (ht : t ∈ Set.Ioc (-π) π)
    (h : cis (s-t) = 1) : s = t := by
  rw [cis_sub, div_eq_iff (cis_ne_zero _), one_mul] at h
  rw [← arg_cis hs, ← arg_cis ht, h]

theorem inj_orbit (σ) : Set.InjOn (orbit e d) (chart σ) := by
  rintro ⟨p,x,t⟩ hx ⟨q,y,r⟩ hy h
  have eq : p = q := by
    have hh := congrArg transferMom h
    rw [tm_orbit e d hx, tm_orbit e d hy] at hh
    simpa using congrArg (negate e) hh
  subst q
  change phases t (attach e d p x) = phases r (attach e d p y) at h
  have hs : phases (t-r) (attach e d p x) = attach e d p y := by
    rw [sub_eq_add_neg, add_comm, phases_add, h, phases_neg_phases]
  obtain ⟨⟨a,b⟩,he⟩ := angle_unique hx.1 e d hx.2.1 hy.2.1 hs
  have et : t = r := Prod.ext (angle_unique' hx.2.2.1 hy.2.2.1 a)
    (angle_unique' hx.2.2.2 hy.2.2.2 b)
  subst r
  rw [sub_self, phases_zero] at hs
  have en : x.2 = y.2 := by
    simpa [attach, aligned] using congrArg (fun C ↦ reCol C.1) hs
  rw [show x = y from Prod.ext he en]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Tree.Conic
