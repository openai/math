import OAI.CategoryTheory.BigradedDG.FlatResolution
import OAI.CategoryTheory.BigradedDG.Morita.BimoduleOperations

/-!
Homogeneous generators for a left module give a direct sum description of the cohomology of a
derived pairing.
-/

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {I J : Type} {A : IndexedCategory I} {B : IndexedCategory J}

abbrev QuasiFunctor.markedColumn {f : I → J} (F : QuasiFunctor A B f) (i) : PointedLeftModule A i :=
  (F.pointedAt i).restrict (.id _) (B.scalar (f i)) i ()

lemma QuasiFunctor.markedColumn_cofiberBound {f : I → J} (F : QuasiFunctor A B f) (i) (n : ℤ) :
    (F.markedColumn i).CofiberBound n ↔ (F.pointedAt i).CofiberBound n :=
  Iff.rfl

abbrev pointedCorepresentable (A : IndexedCategory I) (i : I) : PointedLeftModule A i :=
  A.identity.markedColumn i

/- Tested sequential filtration on matrices. -/

structure SequentialFiltration (T : Morita.Bimodule A B) where
  stage : ℕ → Morita.Bimodule A B
  layerSucc : ℕ → Morita.Bimodule A B
  step (p : ℕ) : DerivedMap (stage p) (stage (p+1))
  fromInitial (p : ℕ) : DerivedMap (stage 0) (stage p)
  inclusion (p : ℕ) : DerivedMap (stage p) T
  initial (M : Morita.RightModule A) (j) (x : (M ⊚ stage 0).cohomology () j) :
    ((fromInitial 0).prepend M).cohomMap x = x
  compose (M : Morita.RightModule A) (j) (x : (M ⊚ stage 0).cohomology () j) (p) :
    ((step p).prepend M).cohomMap (((fromInitial p).prepend M).cohomMap x) =
      ((fromInitial (p+1)).prepend M).cohomMap x
  commute (M : Morita.RightModule A) (j) (x : (M ⊚ stage 0).cohomology () j) (p) :
    ((inclusion p).prepend M).cohomMap (((fromInitial p).prepend M).cohomMap x) =
      ((inclusion 0).prepend M).cohomMap x
  ker (M : Morita.RightModule A) (j) (x : (M ⊚ stage 0).cohomology () j) :
    ((inclusion 0).prepend M).cohomMap x = 0 →
    ∃ p, ((fromInitial p).prepend M).cohomMap x = 0
  lift (M : Morita.RightModule A) (j) (y : (M ⊚ T).cohomology () j) (g) :
    Homogeneous g y → ∃ p x, Homogeneous g x ∧ ((inclusion p).prepend M).cohomMap x = y
  bound (M : Morita.RightModule A) (j) (p n) :
    (M ⊚ layerSucc p).VanishesBelow n →
    ConeBound n (((step p).prepend M).cohomMap (i := ()) (j := j))

variable {T : Morita.Bimodule A B} {n : ℤ}

def SequentialFiltration.layer (v : SequentialFiltration T) : ℕ → Morita.Bimodule A B
  | 0 => v.stage 0
  | p+1 => v.layerSucc p

lemma SequentialFiltration.gap (v : SequentialFiltration T) {M : Morita.RightModule A} (j)
    (h : ∀ p, (M ⊚ v.layerSucc p).VanishesBelow n) :
    ConeBound n (((v.inclusion 0).prepend M).cohomMap (i := ()) (j := j)) := by
  have good (p) : ConeBound n (((v.fromInitial p).prepend M).cohomMap (i := ()) (j := j)) := by
    induction p with
    | zero =>
      apply ConeBound.of_bij
      rw [funext (v.initial M j)]
      exact Function.bijective_id
    | succ p ih =>
      exact ih.post (v.bound M j p n (h p)) fun x => v.compose M j x p
  constructor
  · intro g l x hx z
    obtain ⟨p, e⟩ := v.ker M j x z
    exact (good p).inj l hx e
  · intro g l y hy
    obtain ⟨p, x, hx, rfl⟩ := v.lift M j y g hy
    obtain ⟨z, hz, rfl⟩ := (good p).surj l hx
    exact ⟨z, hz, (v.commute M j z p).symm⟩

lemma SequentialFiltration.rel (v : SequentialFiltration T) (h : ∀ p, (v.layer p).ShiftsBound n) :
    T.ShiftsBound n :=
  fun _ _ ht i j => (v.gap j fun p => h (p+1) ht).vanishesBelow (h 0 ht i j)

variable {i : I} {j : J}

/-- Double filtration of comparison cofiber. -/
structure PointedFiltration (P T : PointedBimodule A B i
      j) extends SequentialFiltration T.bimodule where
  initialEquivalence : DerivedEquivalence P.bimodule (stage 0)
  preserves_point : (inclusion 0).cohomMap (initialEquivalence.cohomMap P.point) = T.point
  layerFiltration (p : ℕ) : SequentialFiltration (layerSucc p)

namespace PointedFiltration
variable {P Q : PointedBimodule A B i j} (v : PointedFiltration P Q)

abbrev layer (p d : ℕ) := (v.layerFiltration p).layer d

def HasLayerBound (n : ℤ) : Prop := ∀ p d, (v.layer p d).ShiftsBound n

lemma cofiberBound (hp : P.CofiberBound n) (hc : v.HasLayerBound n) : Q.CofiberBound n := by
  intro M s h
  have g := v.toSequentialFiltration.gap j fun p => (v.layerFiltration p).rel (hc p) h
  have e : ConeBound (s+n) ((v.initialEquivalence.prepend M).cohomMap (i := ()) (j := j)) :=
    ConeBound.of_bij ((v.initialEquivalence.prepend M).bijective ..)
  exact (hp h).post (e.comp g) fun x => by
    rw [CohomologyMap.comp_apply, PointedBimodule.pairRight_eq, Zigzag.prepend_barPairing,
        Zigzag.prepend_barPairing,
      v.preserves_point, PointedBimodule.pairRight_eq]

end PointedFiltration

lemma cofiberBound_pointedCorepresentable (A : IndexedCategory I) (i : I) (n) :
    (pointedCorepresentable A i).CofiberBound n := by
  apply (A.identity.markedColumn_cofiberBound i n).mpr
  intro M _ _
  apply ConeBound.of_bij
  let f : Hom ((M ⊚ A.diagonal).c () i) (M.c () i) :=
    (CoYoneda.evaluation A.semicategory (M.underlying.right ()) i).augment
  apply (Function.Bijective.of_comp_iff' (show Function.Bijective (mapH f) from
    mapH_bijective _ (CoYoneda.quasi A.semicategory A.units (M.underlying.right ()) i (M.unital.a ()))) _).mp
  convert Function.bijective_id (α := M.cohomology () i)
  ext x
  obtain ⟨a, d, rfl⟩ := (M.c ..).surj x
  exact Cochain.cl_congr _ (CoYoneda.retract A.semicategory A.units (M.underlying.right ()) i
      (M.unital.a ()) a)

abbrev UnitFiltration {A B : DGAlgebra} (F : AlgebraMorphism A B) :=
  PointedFiltration (pointedCorepresentable A ()) (F.markedColumn ())

lemma UnitFiltration.strict {A B : DGAlgebra} {F : AlgebraMorphism A B}
    (w : UnitFiltration F) (h : w.HasLayerBound 1) : LeftStrict F :=
  (F.markedColumn_cofiberBound () _).mp (w.cofiberBound (cofiberBound_pointedCorepresentable ..) h)

end

end OAI.CategoryTheory.BigradedDG.Morita

namespace OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG

variable {A B : DGAlgebra} {ι : Type}

/-- Graded basis of the left module, tested. -/
structure DerivedBasis (P : Morita.Bimodule A B)
    (deg : ι → Degree) (e : ι → P.cohomology () ()) : Prop where
  degree (i) : Homogeneous (deg i) (e i)
  independent (M : Morita.RightModule A) (x : ι → M.cohomology () ()) (s : Finset ι) :
      (∑ i ∈ s, x i ⋈ e i) = 0 → ∀ i ∈ s, x i = 0
  spans (M : Morita.RightModule A) (g y) : Homogeneous g y →
    ∃ (s : Finset ι) (x : ι → M.cohomology () ()),
      (∀ i, Homogeneous (g - deg i) (x i)) ∧ ∑ i ∈ s, x i ⋈ e i = y

variable {deg : ι → Degree} {P : PointedBimodule A B () ()}

lemma DerivedBasis.cofiberBound {e : ι → P.bimodule.cohomology () ()}
    (h : DerivedBasis P.bimodule deg e)
    (i : ι) (w : e i = P.point) (gz : deg i = 0)
    (n : ℤ) (hdeg : ∀ j, j ≠ i → n ≤ totalDegree (deg j)) :
    P.CofiberBound n := by
  classical
  intro M b low
  constructor
  · intro g _ x _ zero
    apply h.independent M (fun _ => x) {i} _ i (by simp)
    rw [Finset.sum_singleton, w]
    exact zero

  · intro g l y hy
    obtain ⟨s, x, hx, rfl⟩ := h.spans M g y hy
    have gone (j : ι) (ne : j ≠ i) : x j ⋈ e j = 0 := by
      have u := hdeg j ne
      have cost : totalDegree (g - deg j) < b := by
        change (g.1 - (deg j).1) + (g.2 - (deg j).2) < b
        change n ≤ (deg j).1 + (deg j).2 at u
        change g.1 + g.2 < b+n at l
        omega
      rw [low _ _ cost (hx j), map_zero, LinearMap.zero_apply]
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single_of_mem i hi (fun j _ ne => gone j ne), w]
      exact ⟨_, by simpa [gz] using hx i, rfl⟩
    · rw [Finset.sum_eq_zero (fun j hj => gone j (by rintro rfl; exact hi hj))]
      exact ⟨0, Homogeneous.zero, map_zero _⟩

abbrev AlgebraCohomology (A : DGAlgebra) := CohomologyEnd A ()

def QuasiFunctor.ring {A B : DGAlgebra} (F : AlgebraMorphism A B) :
    AlgebraCohomology A →ₐ[ℂ] AlgebraCohomology B :=
  F.onEnd ()

structure ExtensionBasis (F : AlgebraMorphism A B)
    (deg : ι → Degree) (e : ι → AlgebraCohomology B) : Prop where
  degree (i) : Homogeneous (deg i) (e i).val
  basis : DerivedBasis F.bimodule deg (fun i => F.mark () ◁ (e i).val)

lemma ExtensionBasis.cofiberBound {F : AlgebraMorphism A B} {e} (h : ExtensionBasis F deg e)
    (i : ι) (w : e i = 1) (gz : deg i = 0)
    (n : ℤ) (hdeg : ∀ j, j ≠ i → n ≤ totalDegree (deg j)) :
    (F.markedColumn ()).CofiberBound n := by
  apply (F.markedColumn_cofiberBound () _).mpr
  apply h.basis.cofiberBound i _ gz n hdeg
  rw [w]
  exact rightAction_one _

end

end OAI.CategoryTheory.BigradedDG.Morita

/-! ## Free basis test -/

namespace OAI.CategoryTheory

noncomputable section

open OAI.Algebra.BigradedComplex BigradedDG Function
variable {ι : Type}

namespace HorizontalBar

/-- Witness a presentation of Y by entrances from copies of X as a direct sum, ungraded. -/
structure DirectSumBasis {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (e : ι → X → Y) : Prop where
  independent (x : ι → X) (s : Finset ι) : ∑ i ∈ s, e i (x i) = 0 → ∀ i ∈ s, x i = 0
  spans (y : Y) : ∃ (x : ι → X) (s : Finset ι), ∑ i ∈ s, e i (x i) = y

namespace DirectSumBasis
variable {X X' Y Y' : Type}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  {e : ι → X → Y} {e' : ι → X' → Y'}

theorem via {U V : Type} [FunLike U X X'] [FunLike V Y Y']
    [AddMonoidHomClass U X X'] [AddMonoidHomClass V Y Y']
    (u : U) (v : V) (hu : Bijective u) (hv : Bijective v)
    (h : ∀ i x, v (e i x) = e' i (u x)) : DirectSumBasis e ↔ DirectSumBasis e' := by
  constructor
  · intro s
    constructor
    · intro x t ht
      choose y hy using fun i => hu.2 (x i)
      intro i hi
      rw [←hy, s.independent y t _ i hi, map_zero]
      apply hv.1
      rw [map_zero, map_sum]
      simpa only [h, hy] using ht
    · intro y
      obtain ⟨z, rfl⟩ := hv.2 y
      obtain ⟨x, t, rfl⟩ := s.spans z
      exact ⟨u ∘ x, t, by simp only [map_sum, h, comp_apply]⟩
  · intro s
    constructor
    · intro x t ht i hi
      apply hu.1
      rw [map_zero]
      apply s.independent (u ∘ x) t _ i hi
      simpa only [map_sum, h, comp_apply, map_zero] using congrArg v ht
    · intro y
      obtain ⟨x, t, hy⟩ := s.spans (v y)
      choose z hz using fun i => hu.2 (x i)
      exact ⟨z, t, hv.1 (by simp only [map_sum, h, hz, hy])⟩

theorem bijective {e' : ι → X → Y'} {V : Type} [FunLike V Y Y'] [AddMonoidHomClass V Y Y']
    (l : DirectSumBasis e) (l' : DirectSumBasis e') (v : V) (h : ∀ i x, v (e i x) = e' i x)
    (z : ∀ i, e i 0 = 0) : Bijective v := by
  constructor
  · rw [injective_iff_map_eq_zero v]
    intro y hy
    obtain ⟨x, s, rfl⟩ := l.spans y
    have hx := l'.independent x s (by simpa only [map_sum, h] using hy)
    exact Finset.sum_eq_zero fun i hi => by rw [hx i hi, z]
  · intro y
    obtain ⟨x, s, rfl⟩ := l'.spans y
    exact ⟨∑ i ∈ s, e i (x i), by simp only [map_sum, h]⟩

theorem via_right {e' : ι → X → Y'} {V : Type} [FunLike V Y Y'] [AddMonoidHomClass V Y Y']
    (v : V) (hv : Bijective v) (h : ∀ i x, v (e i x) = e' i x) : DirectSumBasis e ↔
      DirectSumBasis e' :=
  via (AddEquiv.refl X) v (AddEquiv.refl X).bijective hv h

theorem spansGr {A B : Cochain} (e : ι → Morita.Cohomology A →ₗ[ℂ] Morita.Cohomology B)
    (d : ι → Degree)
    (ge : ∀ i g x, Morita.Homogeneous g x → Morita.Homogeneous (g + d i) (e i x))
    (l : DirectSumBasis (fun i x => e i x))
    {g : Degree} {y : Morita.Cohomology B} (hy : Morita.Homogeneous g y) :
    ∃ (s : Finset ι) (x : ι → Morita.Cohomology A),
      (∀ i, Morita.Homogeneous (g - d i) (x i)) ∧ ∑ i ∈ s, e i (x i) = y := by
  obtain ⟨p, s, hp⟩ := l.spans y
  refine ⟨s, (fun i => A.coh.cx.proj (g - d i) (p i)), fun i =>
    A.coh.cx.mem_component.mpr (A.coh.cx.proj_idempotent ..), ?_⟩
  conv_rhs => rw [← B.coh.cx.mem_component.mp hy, ← hp, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only
  generalize p i = x
  induction x using A.coh.cx.toGrading.induction with
  | A => simp [*]
  | H j x hx =>
    by_cases h : g - d i = j
    · subst j
      rw [A.coh.cx.mem_component.mp hx]
      exact (B.coh.cx.mem_component.mp (by change Morita.Homogeneous g _; simpa using ge i _ _ hx)).symm
    · rw [A.coh.cx.proj_eq_zero_of_ne h hx, map_zero]
      exact (B.coh.cx.proj_eq_zero_of_ne (fun e => h (sub_eq_iff_eq_add.mpr e)) (ge i j x hx)).symm

end DirectSumBasis

namespace ShiftedRegular

def shift (t : Degree) (X : Cochain) : Cochain :=
  { X with
    cx := {
      proj := fun i => X.cx.proj (i - t)
      proj_idempotent := fun _ => X.cx.proj_idempotent _
      proj_orthogonal := fun i j x h => X.cx.proj_orthogonal _ _ x (fun e => h (sub_left_inj.mp e))
      spans := by
        intro p a f
        apply X.cx.spans p a; intro i x h
        apply f (i+t)
        rw [add_sub_cancel_right]; exact h
      d := X.d
      d_sq := X.cx.d_sq
      d_mem := by
        intro i x h
        exact X.cx.d_mem_component (i := i-t) (j := i+step-t) (by abel) h
    } }

variable (t : Degree) {X Y Z : Cochain}

def shift₂ (p : Pairing X Y Z) : Pairing X (shift t Y) (shift t Z) where
  e := p.e
  deg i j x y h k := by
    change p.e x y ∈ Z.G (i+j-t)
    rw [add_sub_assoc]
    exact p.deg h k
  diff := fun _ _ h _ => p.diff h _

variable (d : ι → Degree)

abbrev shifted (X : Cochain) (i : ι) : Cochain := shift (d i) X

abbrev sumShifts (X : Cochain) := coprod (shifted d X)

def summandInclusion (X : Cochain) (i : ι) :
    Morita.Cohomology X →ₗ[ℂ] Morita.Cohomology (sumShifts d X) :=
  (mapH (Coprod.put (shifted d X) i)).map

open scoped Classical in
def projection (S : ι → Cochain) (i : ι) : Hom (coprod S) (S i) :=
  Coprod.cases fun j => if e : j = i then e ▸ (S j).id else ⟨0, by intros; exact Submodule.zero_mem _, fun x => (map_zero _).symm⟩

theorem projection_insert (S : ι → Cochain) (i x) :
    projection S i (Coprod.put S i x) = x := by
  rw [projection, Coprod.cases_put, dite_eq_left rfl]
  rfl

theorem projection_insert_ne (S : ι → Cochain) {i j} (e : j ≠ i) (x) :
    projection S i (Coprod.put S j x) = 0 := by
  rw [projection, Coprod.cases_put, dite_eq_right e]
  rfl

theorem finiteSupport (S : ι → Cochain) (x : coprod S) :
    ∃ s₀ : Finset ι, ∀ s : Finset ι, s₀ ⊆ s →
    ∑ i ∈ s, Coprod.put S i (projection S i x) = x := by
  classical
  induction x using Coprod.induction with
  | _zero => exact ⟨∅, by simp⟩
  | _put i x =>
    refine ⟨{i}, fun s hs => ?_⟩
    rw [Finset.sum_eq_single_of_mem i (hs (Finset.mem_singleton_self _)), projection_insert]
    exact fun j _ e => by rw [projection_insert_ne S e.symm, CochainMap.map_zero]
  | _add x y hx hy =>
    obtain ⟨s, h⟩ := hx
    obtain ⟨t, k⟩ := hy
    refine ⟨s ∪ t, fun u hu => ?_⟩
    simp only [CochainMap.map_add, Finset.sum_add_distrib]
    rw [h u ((Finset.union_subset_iff.mp hu).1), k u ((Finset.union_subset_iff.mp hu).2)]

theorem directSumBasis (X : Cochain) :
    DirectSumBasis (fun i x => summandInclusion d X i x) := by
  classical
  let S := shifted d X
  constructor
  · intro x s h k hk
    have t := congrArg (mapH (projection S k)).map h
    rw [map_zero, map_sum, Finset.sum_eq_single_of_mem k hk] at t
    · have ok : ∀ y : Morita.Cohomology (S k),
          (mapH (projection S k)).map (summandInclusion d X k y) = y := by
        intro y
        obtain ⟨a, h, rfl⟩ := (S k).surj y
        exact (S k).cl_congr (projection_insert S k a)
      exact (ok _).symm.trans t
    · intro i _ e
      obtain ⟨a, h, eq⟩ := (S i).surj (x i)
      rw [←eq]
      exact ((S k).cl_congr (k := map_zero _) (projection_insert_ne S e a)).trans ((S k).cl_zero _)
  · intro y
    obtain ⟨x, h, rfl⟩ := (coprod S).surj y
    obtain ⟨s, k⟩ := finiteSupport S x
    refine ⟨fun i => mapH (projection S i) ((coprod S).cl x h), s, ?_⟩
    have step (t : Finset ι) :
        ∃ h', ∑ i ∈ t, mapH (Coprod.put S i)
          (mapH (projection S i) ((coprod S).cl x h)) =
        (coprod S).cl (∑ i ∈ t, Coprod.put S i (projection S i x)) h' := by
      induction t using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact ⟨map_zero _, (Cochain.cl_zero ..).symm⟩
      | insert i t hi ih =>
        obtain ⟨ct, ih⟩ := ih
        rw [Finset.sum_insert hi, Finset.sum_insert hi, mapH_cl, mapH_cl, ih]
        exact ⟨_, (Cochain.cl_add ..).symm⟩
    obtain ⟨_, h'⟩ := step s
    exact h'.trans (Cochain.cl_congr _ (k s le_rfl))

/-! Stack the left regular modules to obtain the free complex on d. -/

abbrev inject (X : Cochain) (i : ι) := Coprod.put (shifted d X) i

def sumPairing (p : Pairing X Y Z) : Pairing X (sumShifts d Y) (sumShifts d Z) :=
  Coprod.right fun i => (shift₂ (d i) p).post (inject d Z i)

theorem apply_inject (p : Pairing X Y Z) (i : ι) (x : X) (y : Y) :
    (sumPairing d p).e x (inject d Y i y) = inject d Z i (p.e x y) := by
  unfold sumPairing inject
  erw [Coprod.right_put]
  rfl

variable (A : Morita.DGAlgebra)

abbrev cell := A.semicategory.homComplex () ()

private lemma sumShifts_assoc {X Y : Cochain} (p : Pairing X Y X) (q : Pairing Y Y Y)
    (h : ∀ z x y, p.e (p.e z x) y = p.e z (q.e x y))
    (z : X) (x : Y) (k : sumShifts d Y) :
    (sumPairing d p).e (p.e z x) k = (sumPairing d p).e z ((sumPairing d q).e x k) := by
  induction k using Coprod.induction with
  | _put i y =>
    change Y.V at y
    change (sumPairing d p).e (p.e z x) (inject d Y i y) =
      (sumPairing d p).e z ((sumPairing d q).e x (inject d Y i y))
    rw [apply_inject, apply_inject, apply_inject, h]
  | _zero => simp
  | _add => simp [*]

def free : LeftModule A.semicategory where
  C _ := sumShifts d (cell A)
  act _ _ := sumPairing d (A.semicategory.comp () () ())
  assoc' y x k := by
    exact (sumShifts_assoc d (A.semicategory.comp () () ()) (A.semicategory.comp () () ())
      (fun z x y => (A.semicategory.assoc' z x y).symm) y x k).symm

theorem free_unit : (free d A).Unital A.units := by
  intro a k
  change (sumPairing d (A.semicategory.comp () () ())).e (A.units.u ()) k = k
  induction k using Coprod.induction with
  | _put i y =>
    exact (apply_inject d (A.semicategory.comp () () ()) i (A.units.u ()) y).trans
      (congrArg (inject d (cell A) i) (A.units.after () () y))
  | _zero => simp
  | _add => simp [*]

variable (R : RightModule A.semicategory)

/-- Free ordinary coend pairing. -/
def freePair : CoendPair (R.barData (free d A)) (sumShifts d (R.C ())) where
  p _ := sumPairing d (R.act () ())
  is_balanced := by
    intro a b z x k
    change (sumPairing d (R.act () ())).e ((R.act () ()).e z x) k =
      (sumPairing d (R.act () ())).e z
        ((sumPairing d (A.semicategory.comp () () ())).e x k)
    exact sumShifts_assoc d (R.act () ()) (A.semicategory.comp () () ())
      (fun z x y => (R.assoc' z x y).symm) z x k

theorem freeUniversal (u : R.Unital A.units) : (freePair d A R).Universal := by
  intro E _ _ b h
  let e := A.units.u ()
  let g : ∀ i, shifted d (R.C ()) i →ₗ[ℂ] E := fun i =>
    (b ()).flip (inject d (cell A) i e)
  refine ⟨Coprod.casesL g, ?_, ?_⟩
  · intro a x y
    change Coprod.casesL g ((sumPairing d (R.act () ())).e x y) = b () x y
    induction y using Coprod.induction with
    | _zero => simp; exact (map_zero _).symm
    | _add => simp [*]; exact (map_add _ _ _).symm
    | _put i y =>
      erw [apply_inject, Coprod.casesL_put]
      refine (h x y _).trans (congrArg (b () x) ?_)
      change (sumPairing d (A.semicategory.comp () () ())).e y (inject d (cell A) i
          (A.units.u ())) = _
      exact (apply_inject d (A.semicategory.comp () () ()) i y (A.units.u ())).trans
        (congrArg (inject d (cell A) i) (A.units.before () () y))
  · intro f hf
    apply LinearMap.ext
    intro z
    induction z using Coprod.induction with
    | _zero => simp
    | _add => simp [*]
    | _put i z =>
      rw [Coprod.casesL_put]
      refine (congrArg f ?_).trans (hf () z (inject d (cell A) i (A.units.u ())))
      change _ = (sumPairing d (R.act () ())).e z _
      erw [apply_inject, u]

open BigradedDG.StrictCoend

/-- Basis elements. -/
def basisElem (i : ι) : Morita.Cohomology ((free d A).C ()) :=
  summandInclusion d (cell A) i (A.one ())

/-- `Morita.DerivedBasis` entrances for any two modules and basis on the left-hand side. -/
def insertClass (L : LeftModule A.semicategory) (e : ι → Morita.Cohomology (L.C ())) (i : ι)
    (x : Morita.Cohomology (R.C ())) :=
  ((R.barData L).paired ()).e x (e i)

theorem directSumBasisFlat (u : R.Unital A.units) (v : RightFlat R A.units) :
    DirectSumBasis (insertClass A R (free d A) (basisElem d A)) := by
  let K := R.barData (free d A)
  let g := (Construction.universal K).desc (freePair d A R)
  let f : Hom K.bar _ := g.comp (Construction.onto K).augment
  have q : f.QuasiIso := CochainMap.quasiIso_comp _ _
    (augment_flat u (free_unit d A) v)
    ((Construction.universal K).desc_quasi (freeUniversal d A R u))
  refine (DirectSumBasis.via_right (mapH f).map (mapH_bijective _ q) ?_).mpr (directSumBasis d _)
  intro i x
  obtain ⟨z, h, rfl⟩ := (R.C ()).surj x
  -- Chain-level effect on length zero entrance.
  change mapH f
    ((K.paired ()).e ((R.C ()).cl z h) (basisElem d A i)) =
    summandInclusion d (R.C ()) i ((R.C ()).cl z h)

  refine Cochain.cl_congr (sumShifts d (R.C ())) ?_
  change g ((Construction.onto K).augment
    ((K.at0 ()).e z (inject d (cell A) i (A.units.u ())))) = _
  dsimp only [g]
  erw [CoendPair.augment_at0, CoendPair.Universal.desc_pair]
  change (sumPairing d (R.act () ())).e z _ = inject d (R.C ()) i z
  rw [apply_inject, u]

theorem directSumBasisFree (u : R.Unital A.units) :
    DirectSumBasis (insertClass A R (free d A) (basisElem d A)) := by
  let S := FlatResolution.resolve R _ u
  refine (DirectSumBasis.via (mapH (S.ε.hom ())).map
    (mapH (S.ε.barMap (free d A)).onBar).map (mapH_bijective _ (S.quasi ()))
    (mapH_bijective _ (S.ε.quasi S.quasi (free d A))) ?_).mp
    (directSumBasisFlat d A S.resolved S.unital S.flat)
  intro i x
  exact (S.ε.barMap (free d A)).map_pairing () x (basisElem d A i) |>.trans (by
    change ((R.barData (free d A)).paired ()).e _ (mapH (Cochain.id _) _) = _
    rw [mapH_id]
    rfl)

/-! Map out of the free left module, using cycle representatives. -/

def withCycle (p : Pairing X Y Z) {y : Morita.Cohomology Y} (h : Morita.Homogeneous t y) :
    Hom (shift t X) Z where
  map := p.e.flip h.representative.val
  preservesDegree i x hx := by
    change p.e x h.representative.val ∈ Z.G i
    simpa only [sub_add_cancel] using
      p.deg (show x ∈ X.G (i - t) from hx) h.representative.degree
  comm x := by
    change p.e (X.d x) _ = Z.d (p.e x _)
    induction x using X.cx.toGrading.induction with
    | A => simp [*]
    | H i x hx => rw [p.diff hx, h.representative.closed, map_zero, smul_zero, add_zero]

variable (L : LeftModule A.semicategory) (e : ι → Morita.Cohomology (L.C ()))
  (h : ∀ i, Morita.Homogeneous (d i) (e i))

def lift (h : ∀ i, Morita.Homogeneous (d i) (e i)) : (free d A).Morphism L where
  hom _ := Coprod.cases fun i =>
    withCycle (d i) (L.act () ()) (h i)
  naturality := by
    intro a b f z
    change (Coprod.cases (A := shifted d (cell A)) _)
      ((sumPairing d (A.semicategory.comp () () ())).e f z) =
      (L.act () ()).e f (Coprod.cases (A := shifted d (cell A)) _ z)
    induction z using Coprod.induction with
    | _zero => simp
    | _add => simp [*]
    | _put i x =>
      erw [apply_inject, Coprod.cases_put, Coprod.cases_put]
      exact (L.assoc' f x (h i).representative.val).symm

theorem lift_summandInclusion (i : ι) (x : Morita.Cohomology (cell A)) :
    mapH ((lift d A L e h).hom ()) (summandInclusion d _ i x) = (L.act () ()).H.e x (e i) := by
  obtain ⟨z, hz, rfl⟩ := (cell A).surj x
  conv_rhs => rw [← (h i).representative.class_eq]
  exact (L.C ()).cl_congr (by
    change (Coprod.cases (fun i => withCycle (d i) (L.act () ()) (h i)))
      (Coprod.put (shifted d (cell A)) i z) = _
    erw [Coprod.cases_put]
    rfl)

include h in
theorem test (u : R.Unital A.units)
    (one : ∀ x, (L.act () ()).H.e (A.one ()) x = x)
    (b : DirectSumBasis (fun i x => (L.act () ()).H.e x (e i))) :
    DirectSumBasis (insertClass A R L e) := by
  let f := lift d A L e h
  have w : f.ObjectwiseQuasi := by
    intro _
    apply (quasi_iff_total (f.hom ())).mpr
    exact (directSumBasis d _).bijective b (mapH (f.hom ())).map
      (lift_summandInclusion d A L e h) (fun _ => map_zero _)
  refine (DirectSumBasis.via_right (mapH (f.barMap R).onBar).map
    (mapH_bijective _ (f.quasi w R)) ?_).mp (directSumBasisFree d A R u)
  intro i x
  refine ((f.barMap R).map_pairing () x (basisElem d A i)).trans ?_
  change ((R.barData L).paired ()).e (mapH (Cochain.id _) _)
    (mapH (f.hom ()) (basisElem d A i)) = _
  unfold f
  rw [mapH_id, basisElem, lift_summandInclusion, one]
  rfl

def PairingBasis (p : Pairing X Y Z) (h : ι → Morita.Cohomology Y) : Prop :=
  DirectSumBasis (fun i x => p.H.e x (h i))

include h in
theorem pairingBasis (u : R.Unital A.units)
    (one : ∀ x, (L.act () ()).H.e (A.one ()) x = x)
    (b : DirectSumBasis (fun i x => (L.act () ()).H.e x (e i))) :
    PairingBasis ((R.barData L).at0 ()) e :=
  test d A R L e h u one b

end ShiftedRegular

end HorizontalBar

open HorizontalBar
open scoped BigradedDG.Morita
variable {A B : Morita.DGAlgebra} {d : ι → Degree}

namespace HorizontalBar

private theorem coendBasis {P : Morita.Bimodule A B} {e : ι → P.cohomology () ()}
    (gr : ∀ i, Morita.Homogeneous (d i) (e i))
    (basis : DirectSumBasis (fun i (x : A.cohomHom () ()) => x ▷ e i)) :
    ∀ M : Morita.RightModule A, ShiftedRegular.PairingBasis (M.insertPair P () () ()) e := fun M =>
    ShiftedRegular.pairingBasis d A (M.underlying.right ()) (P.underlying.left ()) e gr
      (M.unital.a ()) (fun x => Morita.one_leftAction (P := P) x) basis

private theorem spansPair {X Y Z : Cochain} (p : Morita.Cohomology X →ₗ[ℂ] Morita.Cohomology Y →ₗ[ℂ]
      Morita.Cohomology Z)
    {e : ι → Morita.Cohomology Y} (gp : ∀ i g x, Morita.Homogeneous g x → Morita.Homogeneous
        (g + d i) (p x (e i)))
    (l : DirectSumBasis (fun i x => p x (e i))) {g : Degree} {y : Morita.Cohomology Z}
      (hy : Morita.Homogeneous g y) :
    ∃ (s : Finset ι) (x : ι → Morita.Cohomology X),
      (∀ i, Morita.Homogeneous (g - d i) (x i)) ∧ ∑ i ∈ s, p (x i) (e i) = y :=
  DirectSumBasis.spansGr (fun i => p.flip (e i)) d gp l hy

private theorem basisOfPairing {P : Morita.Bimodule A B} {e : ι → P.cohomology () ()}
    (M : Morita.RightModule A)
    (h : ShiftedRegular.PairingBasis (M.insertPair P () () ()) e) :
    DirectSumBasis (fun i (x : M.cohomology () ()) => x ⋈ e i) := h

end HorizontalBar

theorem BigradedDG.Morita.DerivedBasis.ofBasis {P : Morita.Bimodule A B}
    {e : ι → P.cohomology () ()}
    (gr : ∀ i, Morita.Homogeneous (d i) (e i))
    (basis : DirectSumBasis (fun i (x : A.cohomHom () ()) => x ▷ e i)) :
    Morita.DerivedBasis P d e := by
  have l (M : Morita.RightModule A) := basisOfPairing M (coendBasis gr basis M)
  exact {
    degree := gr
    independent := fun M => (l M).independent
    spans := fun M _ _ hy => spansPair Morita.barPairing
      (fun i _ _ h => h.barPairing (gr i)) (l M) hy }

theorem BigradedDG.Morita.ExtensionBasis.build {F : Morita.AlgebraMorphism A B} {deg : ι → Degree}
    {e : ι → Morita.AlgebraCohomology B}
    (gr : ∀ i, Morita.Homogeneous (deg i) (e i).val)
    (independent : ∀ (x : ι → Morita.AlgebraCohomology A) (s : Finset ι),
      ∑ i ∈ s, F.ring (x i) * e i = 0 → ∀ i ∈ s, x i = 0)
    (spans : ∀ (y : Morita.AlgebraCohomology B), ∃ (x : ι → Morita.AlgebraCohomology A)
        (s : Finset ι),
      ∑ i ∈ s, F.ring (x i) * e i = y) :
    Morita.ExtensionBasis F deg e := by
  refine ⟨gr, Morita.DerivedBasis.ofBasis (fun i => ?_) ?_⟩
  · simpa only [zero_add] using (F.degree_mark ()).rightAction (gr i)
  · have h : DirectSumBasis (fun i (x : A.cohomHom () ()) => F.mapCohomology x ⋄ (e i).val) :=
      ⟨independent, spans⟩
    refine (DirectSumBasis.via_right (Morita.Bimodule.rightAction F.bimodule (F.mark ()))
        (F.universal () ()) ?_).mp h
    intro i x
    rw [← Morita.rightAction_assoc, F.lift_mark, Morita.actions_commute]

end

end OAI.CategoryTheory
