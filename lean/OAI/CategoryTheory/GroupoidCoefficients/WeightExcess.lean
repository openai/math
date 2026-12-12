import OAI.CategoryTheory.GroupoidCoefficients.FilteredComparison
import OAI.CategoryTheory.GroupoidCoefficients.WeightedDiagrams

/-!
The differential lowers excess weight on the relevant generators. This filtration gives a
Beck–Chevalley comparison for coefficient extensions.
-/

namespace OAI.CategoryTheory.GroupoidCoefficients.GradedEquivariantDGA

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false
open scoped Classical TensorProduct
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
open FilteredDG (Weight eigenvalue)

variable {P N G : Type} [Group P] [Group N] [Group G]
variable {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}
variable {D E : GradedEquivariantDGA S}

def weightExcess (i : Degree) (w : Weight) : ℤ := (w.2 : ℤ) - totalDegree i

structure WeightStructure (D : GradedEquivariantDGA S) where
  operator : D.Hom D
  diagonalizable : Diagonalizable operator.h.toLinearMap
  bound {i : Degree} {w : Weight} {a : D.A} :
    a ∈ D.dg.component i → a ∈ GroupoidCoefficients.eigenspace operator.h.toLinearMap w → a ≠ 0 → 0 ≤ weightExcess i w

private lemma least {s : Set ℤ} (h : s.Nonempty) (b : BddBelow s) :
    ∃ n, IsLeast s n := by
  obtain ⟨k, b⟩ := b
  obtain ⟨n, h⟩ := h
  have hit (i : ℤ) (hi : i ∈ s) : k + ↑(i-k).toNat ∈ s := by
    have := b hi
    rwa [show k + ↑(i-k).toNat = i by omega]
  have hex : ∃ j : ℕ, k+j ∈ s := ⟨_, hit n h⟩
  refine ⟨_, Nat.find_spec hex, fun i hi => ?_⟩
  have := Nat.find_min' hex (hit i hi)
  have := b hi
  omega

namespace WeightStructure

variable (c : D.WeightStructure)

structure HomogeneousWeight (i : Degree) (w : Weight) (a : D.A) : Prop where
  degree : a ∈ D.dg.component i
  mem_weightSpace : a ∈ GroupoidCoefficients.eigenspace c.operator.h.toLinearMap w

structure Stable (K : Submodule ℂ D.A) : Prop where
  grade : GradedSubspace D.dg.toGrading K
  gauge : D.ρ.Stable K
  stable_weightOperator : ∀ a ∈ K, c.operator.h a ∈ K

variable {c} {i j : Degree} {w u : Weight} {a b : D.A} {K T : Submodule ℂ D.A}

lemma HomogeneousWeight.weightExcess_nonneg (h : c.HomogeneousWeight i w a) (hne : a ≠ 0) :
    0 ≤ weightExcess i w := c.bound h.degree h.mem_weightSpace hne

lemma HomogeneousWeight.diff (h : c.HomogeneousWeight i w a) :
    c.HomogeneousWeight (i+step) w (D.dg.d a) :=
  ⟨D.dg.d_mem h.degree, map_eigenspace (fun x => (c.operator.dmap.d x).symm) h.mem_weightSpace⟩

lemma HomogeneousWeight.map (m : D.Hom E) {d : E.WeightStructure}
    (comm : ∀ x, m.h (c.operator.h x) = d.operator.h (m.h x))
    (h : c.HomogeneousWeight i w a) :
    d.HomogeneousWeight i w (m.h a) :=
  ⟨m.dmap.chainCompatible.grade h.degree, map_eigenspace (f := m.h.toLinearMap) comm
      h.mem_weightSpace⟩

lemma HomogeneousWeight.mul (h : c.HomogeneousWeight i w a) (h' : c.HomogeneousWeight j u b) :
    c.HomogeneousWeight (i+j) (w+u) (a*b) := by
  refine ⟨(underlyingGrading D.dg).mul h.degree h'.degree, GroupoidCoefficients.mem_eigenspace.mpr
      ?_⟩
  have e : c.operator.h a = eigenvalue w • a :=
    GroupoidCoefficients.mem_eigenspace.mp h.mem_weightSpace
  have e' : c.operator.h b = eigenvalue u • b :=
    GroupoidCoefficients.mem_eigenspace.mp h'.mem_weightSpace
  rw [FilteredDG.eigenvalue_add, AlgHom.toLinearMap_apply, map_mul, e, e', smul_mul_assoc,
    mul_smul_comm, smul_smul]

/-- Joint projection. -/
private def projectWeight (c : D.WeightStructure) (i : Degree) (w : Weight) : D.A →ₗ[ℂ] D.A :=
  c.diagonalizable.projection w ∘ₗ D.dg.proj i

private lemma HomogeneousWeight.projectWeight (h : c.HomogeneousWeight i w a) :
    c.projectWeight i w a = a := by
  rw [WeightStructure.projectWeight, LinearMap.comp_apply, D.dg.mem_component.mp h.degree,
      c.diagonalizable.projection_eq_self h.mem_weightSpace]

private lemma HomogeneousWeight.projectWeight_zero (h : c.HomogeneousWeight i w a)
    (ne : ¬(j = i ∧ u = w)) :
    c.projectWeight j u a = 0 := by
  rw [WeightStructure.projectWeight, LinearMap.comp_apply]
  by_cases e : j = i
  · rw [e, D.dg.mem_component.mp h.degree]
    exact c.diagonalizable.other h.mem_weightSpace fun p => ne ⟨e, p.symm⟩
  · rw [D.dg.proj_eq_zero_of_ne e h.degree, map_zero]

lemma Stable.induction (s : c.Stable K) (x : K) {p : K → Prop}
    (zero : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (glint : ∀ i w (x : K), c.HomogeneousWeight i w x.val → p x) :
    p x := by
  refine s.grade.sub.induction x ?_ add
  intro i x hx
  let f (w) : K :=
    ⟨c.diagonalizable.projection w x.val, c.diagonalizable.stable K s.stable_weightOperator w x.property⟩
  obtain ⟨t, h⟩ := c.diagonalizable.sum x.val
  rw [← show ∑ w ∈ t, f w = x from Subtype.ext (by rw [Submodule.coe_sum]; exact h)]
  refine Finset.sum_induction f p add zero (fun w _ => glint i w _ ⟨?_, c.diagonalizable.mem _ _⟩)
  exact c.diagonalizable.gr_projection c.operator.dmap.chainCompatible.grade w (s.grade.into hx)

lemma induction (c : D.WeightStructure) (x : D.A) {p : D.A → Prop}
    (zero : p 0) (add : ∀ x y, p x → p y → p (x+y))
    (glint : ∀ i w (x : D.A), c.HomogeneousWeight i w x → p x) :
    p x :=
  have t : c.Stable ⊤ := ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ => trivial⟩
  t.induction (p := fun a => p a.val) ⟨x, trivial⟩ zero (fun _ _ => add _ _)
    (fun i w _ => glint i w _)

def ContainsBelow (c : D.WeightStructure) (K T : Submodule ℂ D.A) (n : ℤ) : Prop :=
  ∀ ⦃i w a⦄, a ∈ K → c.HomogeneousWeight i w a → weightExcess i w < n → a ∈ T

lemma Stable.minimal (s : c.Stable K) (small : ¬ K ≤ T) :
    ∃ i w a, a ∈ K ∧ c.HomogeneousWeight i w a ∧ a ∉ T ∧ c.ContainsBelow K T
      (weightExcess i w) := by
  let r : Set ℤ := {n | ∃ i w a, a ∈ K ∧ c.HomogeneousWeight i w a ∧ a ∉ T ∧ weightExcess i w = n}
  have h : r.Nonempty := by
    by_contra bad
    refine small (fun a ha => s.induction (p := fun x => x.val ∈ T)
      ⟨a, ha⟩ T.zero_mem (fun _ _ => T.add_mem) ?_)
    intro i w x hx; by_contra hn
    exact bad ⟨_, i, w, x.val, x.property, hx, hn, rfl⟩
  have b : BddBelow r := by
    refine ⟨0, ?_⟩
    rintro _ ⟨_, _, a, _, g, hn, rfl⟩
    exact g.weightExcess_nonneg (fun e => hn (e.symm ▸ T.zero_mem))
  obtain ⟨_, ⟨i, w, a, ha, g, hn, rfl⟩, lo⟩ := least h b
  refine ⟨i, w, a, ha, g, hn, ?_⟩
  intro j u b hb g' lt
  by_contra bad
  exact lt.not_ge (lo ⟨j, u, b, hb, g', bad, rfl⟩)

end WeightStructure

section orbit

variable {V : Type} [AddCommGroup V] [Module ℂ V] {L : Grading ℂ V} {ρ : RationalRep R.O V}
variable {i : Degree} {a : V}

private lemma orbit_grade (h : R.Compat L ρ) (ha : a ∈ L.component i) :
    GradedSubspace L (ρ.orbit a) := by
  intro z
  change ρ.orbit a ≤ (ρ.orbit a).comap (scale L z)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g, rfl⟩
  change scale L z (ρ g a) ∈ ρ.orbit a
  rw [← R.ν_inv' z g, h, scale_on ha, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

private lemma orbit_floor (h : R.Compat L ρ) (ha : a ∈ L.component i) :
    ∃ q : ℤ, ∀ (j : Degree) (x : V), x ∈ ρ.orbit a → x ∈ L.component j → x ≠ 0 → q ≤ j.2 := by
  obtain ⟨ι, _, c, w, row, degree⟩ := h.homogeneous_coaction ha
  choose n d using degree
  let k (e : ι) := (i-loopDegree (n e)).2
  obtain ⟨q, hq⟩ := (Set.finite_range k).bddBelow
  refine ⟨q, fun j x hx g ne => ?_⟩
  refine region_witness g ne (p := fun j => q ≤ j.2) ?_
  refine Submodule.span_le.mpr ?_ hx
  rintro _ ⟨r, rfl⟩
  erw [row r]
  refine Submodule.sum_mem _ (fun e _ => Submodule.smul_mem _ _ ?_)
  exact region_on (d e).2.1 (hq ⟨e, rfl⟩)

def HasLowerCoefficients (ρ : RationalRep R.O V) (T : Submodule ℂ V) (x : V) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → R.O) (w : ι → V),
    ρ.OrbitExpansion x c w ∧ ∀ e, R.tau True (c e) = 0 ∨ w e ∈ T

lemma low_in_orbit (pos : R.Positive) (h : R.Compat L ρ) (ha : a ∈ L.component i)
    {T : Submodule ℂ V} (hne : a ∉ T) :
    ∃ j x, totalDegree j = totalDegree i ∧ x ∈ ρ.orbit a ∧ x ∈ L.component j ∧ x ∉ T ∧
      HasLowerCoefficients ρ T x := by
  let r : Set ℤ := {q | ∃ j x, totalDegree j = totalDegree i ∧ x ∈ ρ.orbit a ∧ x ∈ L.component j ∧ x ∉ T ∧ j.2 = q}
  have ne : r.Nonempty := ⟨_, i, a, rfl, ρ.mem_orbit a, ha, hne, rfl⟩
  have b : BddBelow r := by
    obtain ⟨q, hq⟩ := orbit_floor h ha
    refine ⟨q, ?_⟩
    rintro _ ⟨j, x, _, hx, g, hn, rfl⟩
    exact hq j x hx g (fun e => hn (e.symm ▸ T.zero_mem))
  obtain ⟨_, ⟨j, x, dj, hx, g, hn, rfl⟩, lo⟩ := least ne b
  refine ⟨j, x, dj, hx, g, hn, ?_⟩
  have gO := orbit_grade h ha
  have m := ρ.maps_sub _ (ρ.stable_orbit a)
  have compat := h.reflect gO.into m (Submodule.subtype_injective _)
  obtain ⟨ι, _, c, w, row, d⟩ := compat.homogeneous_coaction (v := ⟨x, hx⟩) (gO.mem_sub.mpr g)
  refine ⟨_, _, _, _, row.push m, fun e => ?_⟩
  obtain ⟨n, hc, hw, _⟩ := d e
  by_cases z : n = 0
  · left
    rw [z, Nat.cast_zero, loop_zero] at hc
    rw [← R.positive_scalar pos hc, map_smul, DilationGroup.tau_one, smul_zero]
  · right
    by_contra bad
    have dec : (j-loopDegree n).2 < j.2 := by rw [Prod.snd_sub,loop_Q]; omega
    have dj' : totalDegree (j-loopDegree n) = totalDegree i := by rw [totalDegree_sub,delta_loop,sub_zero,dj]
    exact dec.not_ge (lo ⟨_, _, dj', (w e).2, gO.into hw, bad, rfl⟩)

end orbit

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def expand (m : D.Hom E) (j : V →ₗ[ℂ] E.A) : D.A ⊗[ℂ] V →ₗ[ℂ] E.A :=
  TensorProduct.lift (((LinearMap.mul ℂ E.A).flip ∘ₗ j).flip ∘ₗ m.h.toLinearMap)

lemma expand_tmul (m : D.Hom E) (j : V →ₗ[ℂ] E.A) (x v) :
    expand m j (x ⊗ₜ[ℂ] v) = m.h x * j v := rfl

namespace WeightStructure

variable {c : D.WeightStructure} {d : E.WeightStructure} {m : D.Hom E}
variable {K T : Submodule ℂ E.A} {i : Degree} {w : Weight}

lemma Stable.minimal_low (s : d.Stable K) (small : ¬ K ≤ T) (B : SemidirectProduct S R O) :
    ∃ i w a, a ∈ K ∧ d.HomogeneousWeight i w a ∧ a ∉ T ∧ d.ContainsBelow K T (weightExcess i w) ∧
      HasLowerCoefficients (B.onN E.ρ) T a := by
  obtain ⟨i, w, a, ha, g, hn, k⟩ := s.minimal small
  obtain ⟨j, x, dj, hx, u, n, row⟩ := low_in_orbit B.positive
    (B.equivariantAlgebra E.compatibleAction).compatibleAction.compat g.degree hn
  refine ⟨j, w, x, ?_, ⟨u, ?_⟩, n, by rw [weightExcess, dj]; exact k, row⟩
  · refine Submodule.span_le.mpr ?_ hx
    rintro _ ⟨r, rfl⟩; exact s.gauge (B.inc r) ha
  · refine Submodule.span_le.mpr ?_ hx
    rintro _ ⟨r, rfl⟩
    exact map_eigenspace (fun y => (d.operator.intertwine (B.inc r) y).symm) g.mem_weightSpace

lemma Stable.deriv_lower (s : d.Stable K)
    (comm : ∀ x, m.h (c.operator.h x) = d.operator.h (m.h x))
    (surj : Surjective (expand m K.subtype))
    (low : d.ContainsBelow K T (weightExcess i w)) {a} (g : d.HomogeneousWeight i w a)
    {U : Submodule ℂ E.A} (through : ∀ x, ∀ t ∈ T, m.h x * t ∈ U) :
    E.dg.d a ∈ U := by
  obtain ⟨z, e⟩ := surj (E.dg.d a)
  rw [← g.diff.projectWeight, ← e]
  clear e
  induction z with
  | add _ _ hx hy => rw [map_add,map_add]; exact U.add_mem hx hy
  | tmul x y =>
    induction x using c.induction with
    | zero => simp
    | add _ _ hx hy => rw [TensorProduct.add_tmul,map_add,map_add]; exact U.add_mem hx hy
    | glint j u x hx =>
      induction y using s.induction with
      | zero => simp
      | add _ _ hx hy => rw [TensorProduct.tmul_add,map_add,map_add]; exact U.add_mem hx hy
      | glint k v y hy =>
        rw [expand_tmul, Submodule.subtype_apply]
        have prod := (hx.map m comm).mul hy
        by_cases same : i+step = j+k ∧ w = u+v
        · by_cases z : x = 0
          · simp [z]
          have lt : weightExcess k v < weightExcess i w := by
            have h := hx.weightExcess_nonneg z
            have sum := congrArg totalDegree same.1
            rw [totalDegree_add, totalDegree_add, totalDegree_step] at sum
            unfold weightExcess at *
            rw [same.2, Prod.snd_add]
            omega
          rw [same.1, same.2, prod.projectWeight]
          exact through _ _ (low y.property hy lt)
        · rw [prod.projectWeight_zero same]
          exact U.zero_mem

end WeightStructure

end

end OAI.CategoryTheory.GroupoidCoefficients.GradedEquivariantDGA

namespace OAI.CategoryTheory.GroupoidCoefficients.GradedEquivariantDGA

noncomputable section

set_option genInjectivity false
set_option backward.isDefEq.respectTransparency false
open scoped Classical TensorProduct
open Function

open OAI.Algebra.BigradedComplex OAI.RepresentationTheory.Graded OAI.RepresentationTheory.Algebraic
open FilteredDG (Weight eigenvalue)

variable {P N G : Type} [Group P] [Group N] [Group G]
variable {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}
variable {D E : GradedEquivariantDGA S}

open CellExtensions _root_.CategoryTheory DG
open BigradedDG

def inducedMap (B : SemidirectProduct S R O) (m : D.Hom E) :
    EquivariantMap (D.ceAlgebra B).equivariantStructure (E.ceAlgebra B).equivariantStructure where
  val := (m.cross (.id B)).h
  dg := (m.cross (.id B)).dmap
  eqv := (m.cross (.id B)).intertwine

variable (B : SemidirectProduct S R O) (m : D.Hom E)

lemma inducedMap_formTensor (f a) :
    (inducedMap B m).val (D.formTensor B f a) = E.formTensor B f (m.h a) := by
  erw [Map.cross_formTensor, SemidirectProduct.Map.forms_id]
  rfl

def includeCoefficients (D : GradedEquivariantDGA S) (B : SemidirectProduct S R O) :
    D.A →ₐ[ℂ] (D.ceAlgebra B).A :=
  GradedTensor.right (R.algebraGrading True) (underlyingGrading D.dg)

lemma inducedMap_includeCoefficients (a) :
    (inducedMap B m).val (D.includeCoefficients B a) = E.includeCoefficients B (m.h a) :=
  inducedMap_formTensor B m 1 a

lemma formTensor_includeCoefficients (D : GradedEquivariantDGA S) (f a b) :
    D.formTensor B f a * D.includeCoefficients B b = D.formTensor B f (a*b) :=
  GradedTensor.tmul_mul_right ..

lemma includeCoefficients_grade (D : GradedEquivariantDGA S) :
    OAI.RepresentationTheory.Graded.PreservesDegree D.dg.toGrading (D.ceAlgebra B).dg.toGrading (D.includeCoefficients B).toLinearMap :=
  GradedTensor.right_grade (R.algebraGrading True) (underlyingGrading D.dg)

lemma includeCoefficients_maps (D : GradedEquivariantDGA S) :
    (B.onG D.ρ).Intertwines (D.ceAlgebra B).ρ (D.includeCoefficients B).toLinearMap := by
  intro g a
  symm
  change B.coefficientAction D.dg D.ρ g (GradedTensor.tmul _ _ 1 a) = _
  rw [SemidirectProduct.coefficientAction_tmul, B.reductiveAction.forms_one]
  rfl

lemma d_includeCoefficients {ι : Type} [Fintype ι]
    {a : D.A} {c : ι → R.O} {w : ι → D.A} (h : (B.onN D.ρ).OrbitExpansion a c w) :
    (D.ceAlgebra B).dg.d (D.includeCoefficients B a) =
      D.includeCoefficients B (D.dg.d a) +
      ∑ i, D.formTensor B (R.tau True (c i)) (w i) := by
  have e := R.centralTwistingCochain_tau.d_right (B.equivariantAlgebra D.compatibleAction) h
  simp only [GradedTensor.left_right] at e
  exact e

private lemma assoc_bij {D E F V : Type}
    [AddCommGroup D] [Module ℂ D] [AddCommGroup E] [Module ℂ E]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup V] [Module ℂ V]
    (f : D ⊗[ℂ] V →ₗ[ℂ] E)
    (g : (F ⊗[ℂ] D) ⊗[ℂ] V →ₗ[ℂ] F ⊗[ℂ] E)
    (hf : Bijective f)
    (e : ∀ a x v, g ((a ⊗ₜ[ℂ] x) ⊗ₜ[ℂ] v) = a ⊗ₜ[ℂ] f (x ⊗ₜ[ℂ] v)) :
    Bijective g := by
  have h : g = TensorProduct.map LinearMap.id f ∘ₗ
      (TensorProduct.assoc ℂ F D V).toLinearMap := by
    ext; simp [e]
  rw [h, LinearMap.coe_comp]
  exact (TensorProduct.map_bijective Function.bijective_id hf).comp (LinearEquiv.bijective _)

lemma tensor_bijective {V : Type} [AddCommGroup V] [Module ℂ V]
    (j : V →ₗ[ℂ] E.A) (free : Bijective (expand m j)) :
    TensorBijective (inducedMap B m) ((E.includeCoefficients B).toLinearMap ∘ₗ j) := by
  refine assoc_bij (F := R.Form True) _ _ free (fun f x v => ?_)
  change (inducedMap B m).val (D.formTensor B f x) * E.includeCoefficients B (j v) =
    E.formTensor B f (m.h x * j v)
  rw [inducedMap_formTensor, formTensor_includeCoefficients]

namespace WeightStructure.Stable

variable {m} {K : Submodule ℂ E.A} {c : D.WeightStructure} {d : E.WeightStructure}
variable (s : d.Stable K)

abbrev coefficientInclusion (K : Submodule ℂ E.A) : K →ₗ[ℂ] (E.ceAlgebra B).A :=
  (E.includeCoefficients B).toLinearMap ∘ₗ K.subtype

def action : RationalRep O K :=
  (B.onG E.ρ).sub K (fun g => s.gauge (B.con g))

lemma generators (free : Bijective (expand m K.subtype)) :
    CellExtensions.Generators (inducedMap B m) (s.action B) s.grade.sub
      (coefficientInclusion B K) where
  acts g _ _ hx := s.grade.mem_sub.mpr
    ((B.onG_equivariantComplex E.compatibleAction.compatibleAction g).grade (s.grade.mem_sub.mp hx))
  equivariant g x := E.includeCoefficients_maps B g x.val
  homogeneous := (E.includeCoefficients_grade B).comp s.grade.into
  free := tensor_bijective B m K.subtype free

lemma prod_fuel (m : D.Hom E) (T : Submodule ℂ K) (f x)
    {t} (ht : t ∈ T.map K.subtype) :
    E.formTensor B f (m.h x * t) ∈ productSpan (inducedMap B m) (coefficientInclusion B K) T := by
  obtain ⟨t, ht, rfl⟩ := ht
  refine Submodule.subset_span ⟨D.formTensor B f x, t, ht, ?_⟩
  rw [inducedMap_formTensor, ← formTensor_includeCoefficients]
  rfl

lemma tri (comm : ∀ x, m.h (c.operator.h x) = d.operator.h (m.h x))
    (free : Bijective (expand m K.subtype)) :
    TriangularDifferential (inducedMap B m) (s.action B) s.grade.sub
      (coefficientInclusion B K) := by
  intro T _ _ small
  have sm : ¬ K ≤ T.map K.subtype := by
    intro le
    apply small
    refine top_unique fun t _ => ?_
    obtain ⟨u, hu, e⟩ := le t.property
    exact (Subtype.ext e : u = t) ▸ hu
  obtain ⟨i, p, a, ha, g, hn, low, ι, _, q, w, row, k⟩ := s.minimal_low sm B
  refine ⟨i, ⟨a, ha⟩, s.grade.mem_sub.mpr g.degree, (fun ht => hn ⟨_, ht, rfl⟩), ?_⟩
  change (E.ceAlgebra B).dg.d (E.includeCoefficients B a) ∈ _
  rw [d_includeCoefficients B row]
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ ?_)
  · change E.dg.d a ∈ Submodule.comap (E.includeCoefficients B).toLinearMap
      (productSpan (inducedMap B m) (coefficientInclusion B K) T)
    exact s.deriv_lower comm free.surjective low g
      (fun x _ ht => prod_fuel B m T 1 x ht)
  · intro r _
    rcases k r with z | ht
    · simp [z]
    · simpa only [map_one, one_mul] using prod_fuel B m T (R.tau True (q r)) 1 ht

end WeightStructure.Stable

/-- A strict square, free on the same generators at top and bottom. -/
theorem bc {I : Type} (L : I → MatrixModule O) {D' E' : GradedEquivariantDGA S}
    (t : D.Hom D') (u : E.Hom E') (v : D'.Hom E')
    (w : CommSq ((inducedMap B m).inducedFunctor L) ((inducedMap B t).inducedFunctor L)
      ((inducedMap B u).inducedFunctor L) ((inducedMap B v).inducedFunctor L))
    (span : SpansCoefficients L)
    (c : D.WeightStructure) (d : E.WeightStructure)
    (comm : ∀ x, m.h (c.operator.h x) = d.operator.h (m.h x))
    (K : Submodule ℂ E.A) (s : d.Stable K)
    (free : Bijective (expand m K.subtype))
    (free' : Bijective (expand v (u.h.toLinearMap ∘ₗ K.subtype))) :
    BeckChevalley ((inducedMap B m).inducedFunctor L) ((inducedMap B t).inducedFunctor L)
      ((inducedMap B u).inducedFunctor L) ((inducedMap B v).inducedFunctor L) := by
  refine beckChevalley w span B.reductive (s.generators B free) (s.tri B comm free) ?_
  rw [show (inducedMap B u).val.toLinearMap ∘ₗ WeightStructure.Stable.coefficientInclusion B K =
    (E'.includeCoefficients B).toLinearMap ∘ₗ (u.h.toLinearMap ∘ₗ K.subtype) from
    LinearMap.ext fun x => inducedMap_includeCoefficients B u x.val]
  exact tensor_bijective B v _ free'

end

end OAI.CategoryTheory.GroupoidCoefficients.GradedEquivariantDGA
