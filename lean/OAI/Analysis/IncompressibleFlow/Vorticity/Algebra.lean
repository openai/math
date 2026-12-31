module

public import OAI.Analysis.IncompressibleFlow.Vorticity.Basic
public import OAI.Analysis.Calculus.JetBounds.BoundedUniformContinuity
public import OAI.Analysis.VectorCalculus.ScopedInstances
public import OAI.Analysis.VectorCalculus.Identities
public import OAI.Analysis.VectorCalculus.LieDerivative

/-! # Algebra of periodic fields

`BUCLin` and `BUCBil` are predicates on operators on functions, recording only
that they lift to continuous (bi)linear maps on BUC spaces (with specified
derivative losses), and that they commute with translations.
For instance, `IncompressibleFlow.Vorticity.BUCLin.curl`, `IncompressibleFlow.Vorticity.BUCBil.lieOne`, `IncompressibleFlow.Vorticity.BUCBil.lieTwo`.

We provide APIs for the periodic history spaces:

* `.add`, `.sub`, `.neg`, `.smul_time`, etc.
* `.lin`, `.bil` are generic lifting lemmas for any `BUCLin` or `BUCBil` spatial
  operation, with corresponding derivative losses. For instance, if
  `hv : CxRPer ...`, can deduce regularity of its curl via
  `hv.lin hL .curl horder`.
* `.lin0`, `.bil0`: same, specialized to no derivative loss.
* `.union_closed`, etc.: pasting intervals
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.Calculus.RightDerivative OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.Analysis.IncompressibleFlow

@[expose] public noncomputable section

open Filter Set _root_.MeasureTheory
open scoped Topology ContDiff

namespace Vorticity

open scoped FastNormed FastVector FastVorticity

/-! ## Linear/bilinear spatial operations -/

section Lifts

variable {𝕜 : Type} [RCLike 𝕜] {d : ℕ} {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜 G]

variable (𝕜) in
/-- Translation-invariant operator restricting to a continuous linear operator
on BUC, with loss of `n` derivatives. -/
structure BUCLin (n : ℕ) (D : (V d → E) → V d → F) : Prop where
  shift : ∀ f a x, D (fun y => f (a + y)) x = D f (a + x)
  lifts : ∀ k, ∃ T : BUC (k+n) (V d) E →L[𝕜] BUC k (V d) F,
    ∀ f, ⇑(T f) = D ⇑f

variable (𝕜) in
/-- Translation-invariant operator restricting to a continuous bilinear operator
on BUC, with loss of `n`, `m` derivatives respectively. -/
structure BUCBil (n m : ℕ) (B : (V d → E) → (V d → F) → V d → G) : Prop where
  shift : ∀ f g a x, B (fun y => f (a + y)) (fun y => g (a + y)) x = B f g (a + x)
  lifts : ∀ k, ∃ T : BUC (k+n) (V d) E →L[𝕜] BUC (k+m) (V d) F →L[𝕜] BUC k (V d) G,
    ∀ f g, ⇑(T f g) = B ⇑f ⇑g

variable {n m : ℕ} {D : (V d → E) → V d → F} {B : (V d → E) → (V d → F) → V d → G}

/-- Restriction to BUC; definally the same formula on the underlying functions. -/
def BUCLin.lift (h : BUCLin 𝕜 n D) (k : ℕ) :
    BUC (k+n) (V d) E →L[𝕜] BUC k (V d) F :=
  let T := (h.lifts k).choose
  have H := (h.lifts k).choose_spec
  T.copy (fun f => (T f).copy (D ⇑f) (H f).symm)
    (funext fun f => DFunLike.coe_injective (H f).symm)

@[simp] theorem BUCLin.coe_lift (h : BUCLin 𝕜 n D) (k : ℕ) (f : BUC (k+n) (V d) E) :
    ⇑(h.lift k f) = D ⇑f := rfl

/-- Restriction to BUC; definally the same formula on the underlying functions. -/
def BUCBil.lift (h : BUCBil 𝕜 n m B) (k : ℕ) :
    BUC (k+n) (V d) E →L[𝕜] BUC (k+m) (V d) F →L[𝕜] BUC k (V d) G :=
  let T := (h.lifts k).choose
  have H := (h.lifts k).choose_spec
  let S f g := (T f g).copy (B ⇑f ⇑g) (H f g).symm
  have he f g : S f g = T f g := DFunLike.coe_injective (H f g).symm
  T.copy (fun f => (T f).copy (S f) (funext (he f)))
    (funext fun f => ContinuousLinearMap.ext (he f))

@[simp] theorem BUCBil.coe_lift (h : BUCBil 𝕜 n m B) (k : ℕ)
    (f : BUC (k+n) (V d) E) (g : BUC (k+m) (V d) F) :
    ⇑(h.lift k f g) = B ⇑f ⇑g := rfl

/-! ## Basic lifts -/

theorem BUCLin.map (A : E →L[𝕜] F) :
    BUCLin 𝕜 0 (fun f x => A (f x)) (d := d) :=
  ⟨fun _ _ _ => rfl, fun _ => ⟨BUC.mapCLM A, fun _ => rfl⟩⟩

variable (𝕜) in
theorem BUCLin.ident : BUCLin 𝕜 0 (fun f : V d → E => f) :=
  BUCLin.map (.id 𝕜 E)

theorem BUCLin.comp {D' : (V d → F) → V d → G} (h' : BUCLin 𝕜 m D')
    (h : BUCLin 𝕜 n D) : BUCLin 𝕜 (m+n) (fun f => D' (D f)) := by
  refine ⟨?_, fun k => ?_⟩
  · intro f a x
    rw [funext (h.shift f a), h'.shift]
  · rw [← Nat.add_assoc]
    exact ⟨(h'.lift k).comp (h.lift _), fun _ => rfl⟩

theorem BUCBil.mono (h : BUCBil 𝕜 n m B) {n' m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') :
    BUCBil 𝕜 n' m' B :=
  ⟨h.shift, fun k => ⟨(h.lift k).bilinearComp
    (BUC.orderCLM 𝕜 (Nat.add_le_add_left hn k))
    (BUC.orderCLM 𝕜 (Nat.add_le_add_left hm k)), fun _ _ => rfl⟩⟩

theorem BUCBil.add {B' : (V d → E) → (V d → F) → V d → G}
    (h : BUCBil 𝕜 n m B) (h' : BUCBil 𝕜 n m B') :
    BUCBil 𝕜 n m (fun f g x => B f g x + B' f g x) :=
  ⟨fun _ _ _ _ => by rw [h.shift, h'.shift],
    fun k => ⟨h.lift k + h'.lift k, fun _ _ => rfl⟩⟩

theorem BUCBil.bilin_comp {E' F' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedSpace 𝕜 E']
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
    (P : E' →L[𝕜] F' →L[𝕜] G)
    {D₁ : (V d → E) → V d → E'} {D₂ : (V d → F) → V d → F'}
    (h₁ : BUCLin 𝕜 n D₁) (h₂ : BUCLin 𝕜 m D₂) :
    BUCBil 𝕜 n m (fun f g x => P (D₁ f x) (D₂ g x)) :=
  ⟨fun _ _ _ _ => by rw [h₁.shift, h₂.shift],
    fun k => ⟨(BUC.bilinCLM P).bilinearComp (h₁.lift k) (h₂.lift k), fun _ _ => rfl⟩⟩

theorem BUCBil.bilin (P : E →L[𝕜] F →L[𝕜] G) :
    BUCBil 𝕜 0 0 (fun f g x => P (f x) (g x)) (d := d) :=
  .bilin_comp P (.ident _) (.ident _)

theorem BUCLin.sum {ι : Type*} [Fintype ι] {D : ι → (V d → E) → V d → F}
    (h : ∀ i, BUCLin 𝕜 n (D i)) :
    BUCLin 𝕜 n (fun f x => ∑ i, D i f x) := by
  refine ⟨fun _ _ _ => Finset.sum_congr rfl (fun i _ => (h i).shift ..),
    fun k => ⟨∑ i, (h i).lift k, fun f => ?_⟩⟩
  funext x
  simp

theorem BUCBil.sum {ι : Type*} [Fintype ι] {B : ι → (V d → E) → (V d → F) → V d → G}
    (h : ∀ i, BUCBil 𝕜 n m (B i)) :
    BUCBil 𝕜 n m (fun f g x => ∑ i, B i f g x) := by
  have z : BUCBil 𝕜 n m (0 : (V d → E) → (V d → F) → V d → G) :=
    (BUCBil.bilin (0 : E →L[𝕜] F →L[𝕜] G)).mono (Nat.zero_le n) (Nat.zero_le m)
  rw [show (fun f g x => ∑ i, B i f g x) = ∑ i, B i by ext; simp]
  exact Finset.sum_induction B _ (fun _ _ => add) z (fun i _ => h i)

/-! ## Differential and vector operations -/

variable (𝕜)

theorem BUCLin.fderiv :
    BUCLin 𝕜 1 (fderiv ℝ (E := V d) (F := E)) :=
  ⟨fun _ _ _ => fderiv_comp_add_left ..,
    fun _ => ⟨BUC.fderivCLM 𝕜, fun _ => rfl⟩⟩

theorem BUCLin.partialDeriv (i : Fin d) :
    BUCLin 𝕜 1 (partialDeriv (E := E) i) :=
  let A : (V d →L[ℝ] E) →L[𝕜] E :=
    { toFun := fun T => T (unitVec i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := (ContinuousLinearMap.apply ℝ E _).continuous }
  (BUCLin.map A).comp (.fderiv 𝕜)

theorem BUCLin.iteratedPartialDeriv (is : List (Fin d)) :
    BUCLin 𝕜 is.length (iteratedPartialDeriv (E := E) is) := by
  induction is with
  | nil => exact .ident _
  | cons i is ih =>
    rw [List.length_cons, Nat.add_comm]
    exact (BUCLin.partialDeriv 𝕜 i).comp ih

theorem BUCLin.coordLaplacian :
    BUCLin 𝕜 2 (coordLaplacian (d := d) (E := E)) :=
  BUCLin.sum fun i => BUCLin.iteratedPartialDeriv 𝕜 [i, i]

variable {𝕜}

theorem IsDiffOp.bucLin {A : Fin d → E →L[𝕜] F} {C : ℝ} (h : IsDiffOp D A C) :
    BUCLin 𝕜 1 D := by
  rw [h.eq]
  exact BUCLin.sum fun i => (BUCLin.map (A i)).comp (.partialDeriv _ i)

theorem BUCLin.grad : BUCLin 𝕜 1 (grad (d := d) (𝕜 := 𝕜)) := IsDiffOp.bucLin grad_op

theorem BUCLin.coordDivergence : BUCLin 𝕜 1
    (coordDivergence (d := d) (𝕜 := 𝕜)) := IsDiffOp.bucLin coordDivergence_op

theorem BUCLin.curl : BUCLin 𝕜 1 (curl (𝕜 := 𝕜)) := IsDiffOp.bucLin curl_op

theorem BUCLin.jacobian : BUCLin 𝕜 1
    (jacobian (m := m) (n := d) (𝕜 := 𝕜)) := IsDiffOp.bucLin jacobian_op

theorem BUCBil.cross :
    BUCBil 𝕜 0 0 (fun f g : V d → V 3 𝕜 => fun x => cross (f x) (g x)) :=
  .bilin (crossCLM 𝕜)

theorem BUCBil.smul :
    BUCBil 𝕜 0 0 (fun f (g : V d → E) x => (f x : 𝕜) • g x) :=
  .bilin (.lsmul 𝕜 𝕜)

theorem BUCBil.advect : BUCBil 𝕜 0 1 (advect (d := d) (𝕜 := 𝕜) (E := E)) :=
  BUCBil.sum fun i => BUCBil.bilin_comp (.lsmul 𝕜 𝕜)
    (BUCLin.map (EuclideanSpace.proj (𝕜 := 𝕜) i)) (.partialDeriv _ i)

/-! ## Uniform treatment of transport equations -/

theorem BUCBil.stretch (Z : Mat d d 𝕜 →L[𝕜] E →L[𝕜] E) :
    BUCBil 𝕜 1 0 (fun v f x => Z (jacobian v x) (f x)) :=
  .bilin_comp Z .jacobian (.ident 𝕜)

theorem BUCBil.trAdv (Z : Mat d d 𝕜 →L[𝕜] E →L[𝕜] E) : BUCBil 𝕜 1 1 (trAdv Z) :=
  (BUCBil.advect.mono zero_le_one le_rfl).add ((BUCBil.stretch Z).mono le_rfl zero_le_one)

theorem IsTrAdv.bucBil {D : (V d → V d 𝕜) → (V d → E) → V d → E}
    {Z : Mat d d 𝕜 →L[𝕜] E →L[𝕜] E} (h : IsTrAdv D Z) :
    BUCBil 𝕜 1 1 D :=
  h.eq ▸ BUCBil.trAdv Z

theorem BUCBil.lieOne : BUCBil 𝕜 1 1 (lieOne (d := d) (𝕜 := 𝕜)) :=
  IsTrAdv.bucBil lieOne_op

theorem BUCBil.lieTwo : BUCBil 𝕜 1 1 (lieTwo (d := d) (𝕜 := 𝕜)) :=
  IsTrAdv.bucBil lieTwo_op

end Lifts

section Histories

variable {T : Type*} [TopologicalSpace T]
variable {d : ℕ} {L : ℝ} {k : ℕ} {i j l : ℕ∞ω}

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ## Linear and bilinear operations -/

section

variable {𝕜 : Type} [RCLike 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]
variable {n m : ℕ} {D : (V d → E) → V d → F} {B : (V d → E) → (V d → F) → V d → G}

/-- Discharges `j ≤ ∞` for a regularity index. -/
macro &"per_order" : tactic =>
  `(tactic| first | exact le_rfl | exact nat_le_infty _ | assumption)

private theorem order_loss (h : l + n ≤ j) (hk : k ≤ l) : ↑(k+n) ≤ j := by
  rw [Nat.cast_add]
  exact (add_le_add_left hk _).trans h

section
variable {f : V d → E} {g : V d → F}

omit [NormedSpace 𝕜 E] [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem shift_eq (hf : IsPer L f) (i : Fin d) :
    (fun y => f (L • unitVec i + y)) = f := by funext y; rw [add_comm, hf]

theorem IsPer.lin (hf : IsPer L f) (h : BUCLin 𝕜 n D) : IsPer L (D f) := by
  intro i x
  rw [add_comm, ← h.shift, shift_eq hf]

theorem IsPer.bil (hf : IsPer L f) (hg : IsPer L g) (h : BUCBil 𝕜 n m B) : IsPer L (B f g) := by
  intro i x
  rw [add_comm, ← h.shift, shift_eq hf, shift_eq hg]

theorem SpatiallyPeriodic.lin (hf : SpatiallyPeriodic j L f) (hL : 0 < L)
    (h : BUCLin 𝕜 n D) (hj : l + n ≤ j)
    (hl : l ≤ ∞ := by per_order) :
    SpatiallyPeriodic l L (D f) :=
  .of_finite hl fun k hk =>
    BUC.perX (u := (h.lift k ((hf.of_le (order_loss hj hk)).buc hL))) (IsPer.lin hf.per h)

theorem SpatiallyPeriodic.bil (hf : SpatiallyPeriodic i L f)
    (hg : SpatiallyPeriodic j L g) (hL : 0 < L)
    (h : BUCBil 𝕜 n m B) (hi : l + n ≤ i) (hj : l + m ≤ j)
    (hl : l ≤ ∞ := by per_order) :
    SpatiallyPeriodic l L (B f g) :=
  .of_finite hl fun k hk =>
    BUC.perX (u := (h.lift k ((hf.of_le (order_loss hi hk)).buc hL)
      ((hg.of_le (order_loss hj hk)).buc hL))) (IsPer.bil hf.per hg.per h)

theorem SpatiallyPeriodic.lin0 (hf : SpatiallyPeriodic l L f) (hL : 0 < L) (h : BUCLin 𝕜 0 D)
    (hl : l ≤ ∞ := by per_order) :
    SpatiallyPeriodic l L (D f) :=
  hf.lin hL h (by simp) hl

theorem SpatiallyPeriodic.bil0 (hf : SpatiallyPeriodic l L f)
    (hg : SpatiallyPeriodic l L g) (hL : 0 < L)
    (h : BUCBil 𝕜 0 0 B)
    (hl : l ≤ ∞ := by per_order) :
    SpatiallyPeriodic l L (B f g) :=
  hf.bil hg hL h (by simp) (by simp) hl

end

section
variable {I : Set T} {f : T → V d → E} {g : T → V d → F}

theorem CxPer.lin (hf : CxPer j L f I) (hL : 0 < L)
    (h : BUCLin 𝕜 n D) (hj : l + n ≤ j)
    (hl : l ≤ ∞ := by per_order) :
    CxPer l L (fun t => D (f t)) I := by
  refine .of_finite hl fun k hk => ?_
  obtain ⟨u, hu, eu⟩ := (hf.of_le (order_loss hj hk)).exists_buc hL
  refine .of_lift (fun _ ht => IsPer.lin (hf.per _ ht) h)
    ((h.lift k).continuous.comp_continuousOn hu) ?_
  exact fun _ ht => congrArg D (eu _ ht)

theorem CxPer.bil (hf : CxPer i L f I) (hg : CxPer j L g I) (hL : 0 < L)
    (h : BUCBil 𝕜 n m B) (hi : l + n ≤ i) (hj : l + m ≤ j)
    (hl : l ≤ ∞ := by per_order) :
    CxPer l L (fun t => B (f t) (g t)) I := by
  refine .of_finite hl fun k hk => ?_
  obtain ⟨u, hu, eu⟩ := (hf.of_le (order_loss hi hk)).exists_buc hL
  obtain ⟨v, hv, ev⟩ := (hg.of_le (order_loss hj hk)).exists_buc hL
  refine .of_lift (fun _ ht => IsPer.bil (hf.per _ ht) (hg.per _ ht) h)
    (((h.lift k).continuous.comp_continuousOn hu).clm_apply hv) ?_
  exact fun _ ht => congrArg₂ B (eu _ ht) (ev _ ht)

theorem CxPer.lin0 (hf : CxPer l L f I) (hL : 0 < L) (h : BUCLin 𝕜 0 D)
    (hl : l ≤ ∞ := by per_order) :
    CxPer l L (fun t => D (f t)) I :=
  hf.lin hL h (by simp) hl

theorem CxPer.bil0 (hf : CxPer l L f I) (hg : CxPer l L g I) (hL : 0 < L)
    (h : BUCBil 𝕜 0 0 B)
    (hl : l ≤ ∞ := by per_order) :
    CxPer l L (fun t => B (f t) (g t)) I :=
  hf.bil hg hL h (by simp) (by simp) hl

end

section
variable {I : Set ℝ} {f : ℝ → V d → E} {g : ℝ → V d → F}

theorem CxRPer.lin (hf : CxRPer j L f I) (hL : 0 < L)
    (h : BUCLin 𝕜 n D) (hj : l + n ≤ j)
    (hl : l ≤ ∞ := by per_order) :
    CxRPer l L (fun t => D (f t)) I := by
  refine .of_finite hl fun k hk => ?_
  obtain ⟨u, hu, eu⟩ := (hf.of_le (order_loss hj hk)).exists_buc hL
  refine .of_lift (fun _ ht => IsPer.lin (hf.per _ ht) h)
    (hu.map (h.lift k)) ?_
  exact fun _ ht => congrArg D (eu _ ht)

theorem CxRPer.bil (hf : CxRPer i L f I) (hg : CxRPer j L g I) (hL : 0 < L)
    (h : BUCBil 𝕜 n m B) (hi : l + n ≤ i) (hj : l + m ≤ j)
    (hl : l ≤ ∞ := by per_order) :
    CxRPer l L (fun t => B (f t) (g t)) I := by
  refine .of_finite hl fun k hk => ?_
  obtain ⟨u, hu, eu⟩ := (hf.of_le (order_loss hi hk)).exists_buc hL
  obtain ⟨v, hv, ev⟩ := (hg.of_le (order_loss hj hk)).exists_buc hL
  refine .of_lift (fun _ ht => IsPer.bil (hf.per _ ht) (hg.per _ ht) h)
    (hu.bilin hv (h.lift k)) ?_
  exact fun _ ht => congrArg₂ B (eu _ ht) (ev _ ht)

theorem CxRPer.lin0 (hf : CxRPer l L f I) (hL : 0 < L) (h : BUCLin 𝕜 0 D)
    (hl : l ≤ ∞ := by per_order) :
    CxRPer l L (fun t => D (f t)) I :=
  hf.lin hL h (by simp) hl

theorem CxRPer.bil0 (hf : CxRPer l L f I) (hg : CxRPer l L g I) (hL : 0 < L)
    (h : BUCBil 𝕜 0 0 B)
    (hl : l ≤ ∞ := by per_order) :
    CxRPer l L (fun t => B (f t) (g t)) I :=
  hf.bil hg hL h (by simp) (by simp) hl

end

section
open TopologicalSpace
variable [SecondCountableTopology E] [CompleteSpace E]
variable {i j : ℕ} {I : Set ℝ} {f : ℝ → V d → E} {g : ℝ → V d → F}

theorem MeasPer.lin (hf : MeasPer j L f I) (hL : 0 < L)
    (hI : MeasurableSet I)
    (h : BUCLin 𝕜 n D) (hj : k + n ≤ j) :
    MeasPer k L (fun t => D (f t)) I := by
  obtain ⟨u, hu, eu⟩ := (hf.of_le hL hj).exists_buc hL hI
  refine .of_lift hI (fun _ ht => IsPer.lin (hf.per _ ht) h)
    (hu.map (h.lift k)) ?_
  exact fun _ ht => congrArg D (eu _ ht)

variable [SecondCountableTopology F] [CompleteSpace F]

theorem MeasPer.bil (hf : MeasPer i L f I) (hg : MeasPer j L g I) (hL : 0 < L)
    (hI : MeasurableSet I)
    (h : BUCBil 𝕜 n m B) (hi : k + n ≤ i) (hj : k + m ≤ j) :
    MeasPer k L (fun t => B (f t) (g t)) I := by
  obtain ⟨u, hu, eu⟩ := (hf.of_le hL hi).exists_buc hL hI
  obtain ⟨v, hv, ev⟩ := (hg.of_le hL hj).exists_buc hL hI
  refine .of_lift hI (fun _ ht => IsPer.bil (hf.per _ ht) (hg.per _ ht) h)
    (hu.bilin hv (h.lift k)) ?_
  exact fun _ ht => congrArg₂ B (eu _ ht) (ev _ ht)

end

end

/-! ## Elementary operations -/

variable {𝕜 : Type} [RCLike 𝕜]

section
variable {f g : V d → E}

theorem SpatiallyPeriodic.const (c : E) : SpatiallyPeriodic j L (fun _ : V d => c) :=
  ⟨contDiff_const, .const _⟩

theorem SpatiallyPeriodic.zero : SpatiallyPeriodic j L (fun _ : V d => (0 : E)) :=
  .const _

theorem SpatiallyPeriodic.add (hf : SpatiallyPeriodic j L f)
    (hg : SpatiallyPeriodic j L g) : SpatiallyPeriodic j L (fun x => f x + g x) :=
  ⟨hf.smooth.add hg.smooth, hf.per.add hg.per⟩

theorem SpatiallyPeriodic.sub (hf : SpatiallyPeriodic j L f)
    (hg : SpatiallyPeriodic j L g) : SpatiallyPeriodic j L (fun x => f x - g x) :=
  ⟨hf.smooth.sub hg.smooth, hf.per.sub hg.per⟩

theorem SpatiallyPeriodic.neg (hf : SpatiallyPeriodic j L f) :
    SpatiallyPeriodic j L (fun x => -f x) :=
  ⟨hf.smooth.neg, hf.per.neg⟩

theorem SpatiallyPeriodic.smul [NormedSpace 𝕜 E] (hf : SpatiallyPeriodic j L f)
    (c : 𝕜) : SpatiallyPeriodic j L (fun x => c • f x) :=
  ⟨hf.smooth.const_smul c, (IsPer.const c).smul hf.per⟩

end

section
variable {I : Set T} {f g : T → V d → E}

theorem CxPer.of_time {c : T → E} (hc : ContinuousOn c I) :
    CxPer j L (fun t (_ : V d) => c t) I :=
  ⟨cxOn_param (hc.comp continuousOn_fst fun _ hp => hp.1), fun _ _ => .const _⟩

theorem CxPer.zero : CxPer j L (fun _ (_ : V d) => (0 : E)) I :=
  SpatiallyPeriodic.zero.cxPer

theorem CxPer.add (hf : CxPer j L f I) (hg : CxPer j L g I) :
    CxPer j L (fun t x => f t x + g t x) I :=
  ⟨hf.toSpatialContDiffOn.add hg.toSpatialContDiffOn, fun _ ht => (hf.per _ ht).add (hg.per _ ht)⟩

theorem CxPer.sub (hf : CxPer j L f I) (hg : CxPer j L g I) :
    CxPer j L (fun t x => f t x - g t x) I :=
  ⟨hf.toSpatialContDiffOn.sub hg.toSpatialContDiffOn, fun _ ht => (hf.per _ ht).sub (hg.per _ ht)⟩

theorem CxPer.neg (hf : CxPer j L f I) :
    CxPer j L (fun t x => -f t x) I :=
  ⟨hf.toSpatialContDiffOn.neg, fun _ ht => (hf.per _ ht).neg⟩

theorem CxPer.smul_time [NormedSpace 𝕜 E] (hf : CxPer j L f I) {c : T → 𝕜}
    (hc : ContinuousOn c I) :
    CxPer j L (fun t x => c t • f t x) I := by
  have hg : CxPer j L (fun t (_ : V d) => c t) I := .of_time hc
  exact ⟨(hg.toSpatialContDiffOn.prodMk hf.toSpatialContDiffOn).postcomp (fun p => p.1 • p.2)
    (contDiff_fst.smul contDiff_snd), fun _ ht => (hg.per _ ht).smul (hf.per _ ht)⟩

end

section
variable {I : Set ℝ} {f g : ℝ → V d → E}

theorem CxRPer.zero : CxRPer j L (fun _ (_ : V d) => (0 : E)) I :=
  SpatiallyPeriodic.zero.cxRPer

theorem CxRPer.of_time {c : ℝ → E} (hc : BRCOn c I) :
    CxRPer j L (fun t (_ : V d) => c t) I := by
  refine .of_slice (fun _ _ => .const _) fun k _ => ?_
  let T : E →ₗᵢ[ℝ] BUC k (V d) E :=
    { toFun := BUC.const
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := BUC.norm_const }
  exact CxRPer.of_buc (hc.map T.toContinuousLinearMap) (fun _ _ => IsPer.const _)

theorem CxRPer.add (hf : CxRPer j L f I) (hg : CxRPer j L g I) (hL : 0 < L) :
    CxRPer j L (fun t x => f t x + g t x) I := by
  refine .of_slice (fun _ ht => (hf.slice _ ht).add (hg.slice _ ht)) fun k hk => ?_
  obtain ⟨u, hu, eu⟩ := (hf.of_le hk).exists_buc hL
  obtain ⟨v, hv, ev⟩ := (hg.of_le hk).exists_buc hL
  refine .of_lift (fun _ ht => (hf.per _ ht).add (hg.per _ ht)) (hu.add hv) ?_
  intro t ht
  rw [← eu t ht, ← ev t ht]
  rfl

theorem CxRPer.neg (hf : CxRPer j L f I) (hL : 0 < L) :
    CxRPer j L (fun t x => -f t x) I :=
  .of_slice (fun _ ht => (hf.slice _ ht).neg) fun k hk =>
    (hf.of_le hk).lin0 hL (.map (-.id ℝ E))

theorem CxRPer.sub (hf : CxRPer j L f I) (hg : CxRPer j L g I) (hL : 0 < L) :
    CxRPer j L (fun t x => f t x - g t x) I := by
  simpa only [sub_eq_add_neg] using hf.add (hg.neg hL) hL

theorem CxRPer.smul_time [NormedSpace 𝕜 E] (hf : CxRPer j L f I) {c : ℝ → 𝕜}
    (hc : BRCOn c I) (hL : 0 < L) :
    CxRPer j L (fun t x => c t • f t x) I :=
  .of_slice (fun _ ht => (hf.slice _ ht).smul _) fun _ hk =>
    (CxRPer.of_time hc).bil0 (hf.of_le hk) hL .smul

end

/-! ## Norm estimates -/

section
variable {f g : V d → E}

theorem SpatiallyPeriodic.bcNorm_add_le (hf : SpatiallyPeriodic k L f)
    (hg : SpatiallyPeriodic k L g) (hL : 0 < L) :
    bcNorm k (f + g) ≤ bcNorm k f + bcNorm k g :=
  norm_add_le (hf.buc hL) (hg.buc hL)

theorem SpatiallyPeriodic.bcNorm_sub_le (hf : SpatiallyPeriodic k L f)
    (hg : SpatiallyPeriodic k L g) (hL : 0 < L) :
    bcNorm k (f - g) ≤ bcNorm k f + bcNorm k g :=
  norm_sub_le (hf.buc hL) (hg.buc hL)

theorem SpatiallyPeriodic.bcNorm_neg (hf : SpatiallyPeriodic k L f) (hL : 0 < L) :
    bcNorm k (-f) = bcNorm k f :=
  norm_neg (hf.buc hL)

theorem SpatiallyPeriodic.bcNorm_smul [NormedSpace 𝕜 E]
    (hf : SpatiallyPeriodic k L f) (hL : 0 < L) (c : 𝕜) :
    bcNorm k (c • f) = ‖c‖ * bcNorm k f :=
  norm_smul c (hf.buc hL)

end

section
variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] [NormedSpace 𝕜 G]
variable {n m : ℕ} {D : (V d → E) → V d → F} {B : (V d → E) → (V d → F) → V d → G}

theorem BUCLin.bound (h : BUCLin 𝕜 n D) (hL : 0 < L) {f : V d → E}
    (hf : SpatiallyPeriodic (k+n : ℕ) L f) :
    bcNorm k (D f) ≤ ‖h.lift k‖ * bcNorm (k+n) f :=
  (h.lift k).le_opNorm (hf.buc hL)

theorem BUCBil.bound (h : BUCBil 𝕜 n m B) (hL : 0 < L) {f : V d → E} {g : V d → F}
    (hf : SpatiallyPeriodic (k+n : ℕ) L f) (hg : SpatiallyPeriodic (k+m : ℕ) L g) :
    bcNorm k (B f g) ≤ ‖h.lift k‖ * bcNorm (k+n) f * bcNorm (k+m) g :=
  (h.lift k).le_opNorm₂ (hf.buc hL) (hg.buc hL)

end

/-! ## Elementary operations for measurable histories -/
section
variable {I : Set ℝ} {f g : ℝ → V d → E}

theorem MeasPer.zero : MeasPer k L (fun _ (_ : V d) => (0 : E)) I :=
  SpatiallyPeriodic.zero.measPer

theorem MeasPer.of_time {c : ℝ → E} (hc : HistOn c I) :
    MeasPer k L (fun t (_ : V d) => c t) I :=
  ⟨fun _ _ => .const _, hc.bdd.imp fun _ h _ ht =>
    (BUC.norm_const _).trans_le (h _ ht), fun _ => hc.meas⟩

theorem MeasPer.add (hf : MeasPer k L f I) (hg : MeasPer k L g I) (hL : 0 < L) :
    MeasPer k L (fun t x => f t x + g t x) I := by
  refine ⟨fun _ ht => (hf.slice _ ht).add (hg.slice _ ht), ?_,
    fun x => (hf.meas x).add (hg.meas x)⟩
  obtain ⟨M, hM⟩ := hf.bdd
  obtain ⟨N, hN⟩ := hg.bdd
  exact ⟨M + N, fun _ ht => ((hf.slice _ ht).bcNorm_add_le (hg.slice _ ht) hL).trans
    (add_le_add (hM _ ht) (hN _ ht))⟩

theorem MeasPer.neg (hf : MeasPer k L f I) (hL : 0 < L) :
    MeasPer k L (fun t x => -f t x) I :=
  ⟨fun _ ht => (hf.slice _ ht).neg,
    hf.bdd.imp fun _ h _ ht => ((hf.slice _ ht).bcNorm_neg hL).trans_le (h _ ht),
    fun x => (hf.meas x).neg⟩

theorem MeasPer.sub (hf : MeasPer k L f I) (hg : MeasPer k L g I) (hL : 0 < L) :
    MeasPer k L (fun t x => f t x - g t x) I := by
  simpa only [sub_eq_add_neg] using hf.add (hg.neg hL) hL

theorem MeasPer.smul_time [NormedSpace 𝕜 E] (hf : MeasPer k L f I)
    {c : ℝ → 𝕜} (hc : HistOn c I) (hL : 0 < L) :
    MeasPer k L (fun t x => c t • f t x) I := by
  refine ⟨fun _ ht => (hf.slice _ ht).smul _, ?_, fun x => hc.meas.smul (hf.meas x)⟩
  obtain ⟨M, hM⟩ := hc.bdd
  obtain ⟨N, hN⟩ := hf.bdd
  exact ⟨M * N, fun _ ht => ((hf.slice _ ht).bcNorm_smul hL _).trans_le
    (mul_le_mul (hM _ ht) (hN _ ht) (jetSupNorm_nonneg ..) ((norm_nonneg _).trans (hM _ ht)))⟩

end

end Histories

/-! ## Pasting on intervals -/

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k : ℕ∞ω} {L : ℝ}

section CxPer

variable {T : Type*} [TopologicalSpace T]
  {f : T → V d → E} {I J : Set T}

theorem CxPer.union_closed (hf : CxPer k L f I) (hg : CxPer k L f J)
    (hI : IsClosed I) (hJ : IsClosed J) : CxPer k L f (I ∪ J) where
  smooth hp := by
    rcases hp.1 with h | h
    · exact hf.smooth ⟨h, hp.2⟩
    · exact hg.smooth ⟨h, hp.2⟩
  cont i hi := by
    rw [union_prod]
    exact (hf.cont i hi).union_of_isClosed (hg.cont i hi)
      (hI.prod isClosed_univ) (hJ.prod isClosed_univ)
  per t ht := Or.elim ht (hf.per t) (hg.per t)

theorem CxPer.join {a b c : ℝ} {f : ℝ → V d → E} (h : CxPer k L f (Icc a c))
    (g : CxPer k L f (Icc c b)) : CxPer k L f (Icc a b) :=
  (h.union_closed g isClosed_Icc isClosed_Icc).mono Icc_subset_Icc_union_Icc

end CxPer

section CxRPer

/-! ## Right-continuity: closed and half-open covers -/

variable {f : ℝ → V d → E} {I J : Set ℝ} {a b c : ℝ}

private theorem CxRPer.union_right (hf : CxRPer k L f I) (hg : CxRPer k L f J)
    (hI : RightClosed I) (hJ : RightClosed J) : CxRPer k L f (I ∪ J) where
  slice t ht := Or.elim ht (hf.slice t) (hg.slice t)
  bdd m hm := by
    obtain ⟨A, hA⟩ := hf.bdd m hm
    obtain ⟨B, hB⟩ := hg.bdd m hm
    refine ⟨max A B, fun t ht => ?_⟩
    rcases ht with h | h
    · exact le_max_of_le_left (hA t h)
    · exact le_max_of_le_right (hB t h)
  tendsto m hm t _ := hI.tendsto_union hJ (hf.tendsto m hm t) (hg.tendsto m hm t)

theorem CxRPer.union_closed (hf : CxRPer k L f I) (hg : CxRPer k L f J)
    (hI : IsClosed I) (hJ : IsClosed J) : CxRPer k L f (I ∪ J) :=
  hf.union_right hg (rightClosed hI) (rightClosed hJ)

theorem CxRPer.union_Ico
    (hf : CxRPer k L f (Ico a c)) (hg : CxRPer k L f (Icc c b)) :
    CxRPer k L f (Icc a b) :=
  (hf.union_right hg rightClosed_Ico (rightClosed isClosed_Icc)).mono Icc_subset_Ico_union_Icc

theorem CxRPer.union_open
    (hf : CxRPer k L f (Ico a c)) (hg : CxRPer k L f (Ico c b)) :
    CxRPer k L f (Ico a b) :=
  (hf.union_right hg rightClosed_Ico rightClosed_Ico).mono Ico_subset_Ico_union_Ico

theorem CxRPer.indicator_Ico (hf : CxRPer k L f (Ico a b)) :
    CxRPer k L ((Ico a b).indicator f) univ :=
  (union_compl_self (Ico a b)) ▸
    (hf.congr fun _ ht => indicator_of_mem ht _).union_right
      (CxRPer.zero.congr fun _ ht => indicator_of_notMem ht _)
      rightClosed_Ico rightClosed_compl_Ico

end CxRPer

end Vorticity

end

end OAI.Analysis.IncompressibleFlow
