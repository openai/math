import OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClasses
import OAI.CategoryTheory.BigradedDG.Morita.TensorPowerLocalization

/-!
Even antidiagonal classes with locally nilpotent adjoint action form commuting sets of denominators
when the images of the seam factors commute.
-/

/-! ## Scalars after sewing -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false
namespace RestorationSquare
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
  OAI.CategoryTheory.BigradedDG.Morita.AlgebraMorphismClass

variable {A B C D : Morita.DGAlgebra}
attribute [local irreducible] Morita.QuasiFunctor.compose Morita.Bimodule.comp
open OAI.CategoryTheory.BigradedDG.Morita.TensorFractions

/-- Concentrated on possible bidegrees of denominators. -/
def EvenDiagonal (x : Morita.AlgebraCohomology A) : Prop :=
  ∃ n : ℤ, Morita.Homogeneous (2*n, -(2*n)) x.val

lemma evenDiagonal_of (x : Morita.AlgebraCohomology A) (g : Morita.Homogeneous 0 x.val) :
    EvenDiagonal x :=
  ⟨0, g⟩

lemma evenDiagonal_iff {x : Morita.AlgebraCohomology A} :
    EvenDiagonal x ↔ EvenAntidiagonal x.val := by
  simp only [EvenDiagonal, EvenAntidiagonal, Morita.CentralFractions.antidiagonal_rev]
  constructor
  · exact fun ⟨n, g⟩ => ⟨_, g⟩
  · exact fun ⟨n, g⟩ => ⟨-n, by rwa [neg_neg]⟩

lemma EvenDiagonal.map {x : Morita.AlgebraCohomology A} (h : EvenDiagonal x)
    (f : Morita.AlgebraMorphismClass A B) :
    EvenDiagonal (f.algebraMap x) := by
  obtain ⟨n, g⟩ := h
  exact ⟨n, f.onCohomology.map_degree g⟩

lemma EvenDiagonal.mul {x y : Morita.AlgebraCohomology A} (hx : EvenDiagonal x)
    (hy : EvenDiagonal y) :
    EvenDiagonal (x*y) := by
  obtain ⟨m, gx⟩ := hx

  obtain ⟨n, gy⟩ := hy
  refine ⟨m+n, ?_⟩
  rw [show ((2*(m+n), -(2*(m+n))) : Degree) =
    (2*m, -(2*m)) + (2*n, -(2*n)) by ext <;> simp <;> omega]
  exact gx.mul gy

lemma adLocallyNilpotent_iff {x : Morita.AlgebraCohomology A} :
    AdLocallyNilpotent x ↔ A.LocallyNilpotentCommutator x.val x.val := by
  simp only [AdLocallyNilpotent, Algebra.BigradedComplex.LocallyNilpotent, Module.End.pow_apply]
  rfl

def AdNilpotentDiagonal (x : Morita.AlgebraCohomology A) : Prop :=
  EvenDiagonal x ∧ A.LocallyNilpotentCommutator x.val x.val

lemma AdNilpotentDiagonal.adLocallyNilpotent {x : Morita.AlgebraCohomology A}
    (h : AdNilpotentDiagonal x) :
    AdLocallyNilpotent x :=
  adLocallyNilpotent_iff.mpr h.2

lemma EvenDiagonal.adNilpotentDiagonal {x : Morita.AlgebraCohomology A} (g : EvenDiagonal x)
    (c : ∀ y, Commute x y) :
    AdNilpotentDiagonal x := ⟨g, adLocallyNilpotent_iff.mp (.of_central c)⟩

lemma adNilpotentDiagonal_one (A) : AdNilpotentDiagonal (1 : Morita.AlgebraCohomology A) :=
  (evenDiagonal_of _ (A.one_degree ())).adNilpotentDiagonal Commute.one_left

lemma AdNilpotentDiagonal.mul {x y : Morita.AlgebraCohomology A} (hx : AdNilpotentDiagonal x)
    (hy : AdNilpotentDiagonal y) (c : Commute x y) :
    AdNilpotentDiagonal (x*y) :=
  ⟨hx.1.mul hy.1, adLocallyNilpotent_iff.mp (hx.adLocallyNilpotent.mul hy.adLocallyNilpotent c)⟩

lemma AdNilpotentDiagonal.pair {x : Morita.AlgebraCohomology A} {y : Morita.AlgebraCohomology B}
    (hx : AdNilpotentDiagonal x) (hy : AdNilpotentDiagonal y) :
    AdNilpotentDiagonal (Morita.tensorClass x y) := by
  have a := evenDiagonal_iff.mp hx.1
  have b := evenDiagonal_iff.mp hy.1

  refine ⟨evenDiagonal_iff.mpr ?_, locallyNilpotent_crossProduct hx.2 hy.2 a b⟩
  obtain ⟨m, ga⟩ := a
  obtain ⟨n, gb⟩ := b
  exact ⟨m+n, by rw [Morita.CentralFractions.antidiagonal_add]; exact ga.crossProduct gb⟩

def PreservesAdNilpotence (f : Morita.AlgebraMorphismClass A B) : Prop :=
  ∀ x, AdNilpotentDiagonal x → AdNilpotentDiagonal (f.algebraMap x)

def CommutingImages (f : Morita.AlgebraMorphismClass A C) (g : Morita.AlgebraMorphismClass B C) :
    Prop :=
  ∀ x y, EvenDiagonal x → EvenDiagonal y → Commute (f.algebraMap x) (g.algebraMap y)

lemma CommutingImages.flip {f : Morita.AlgebraMorphismClass A C}
    {g : Morita.AlgebraMorphismClass B C} (h : CommutingImages f g) :
    CommutingImages g f :=
  fun y x a b => (h x y b a).symm

lemma PreservesAdNilpotence.seq {f : Morita.AlgebraMorphismClass A B}
    {g : Morita.AlgebraMorphismClass B C} (s : PreservesAdNilpotence f)
    (t : PreservesAdNilpotence g) :
    PreservesAdNilpotence (f ≫ₜ g) := by
  intro x hx
  rw [comp_algebraMap]
  exact t _ (s x hx)

lemma CommutingImages.post {f : Morita.AlgebraMorphismClass A C}
    {g : Morita.AlgebraMorphismClass B C} (h : CommutingImages f g)
    (k : Morita.AlgebraMorphismClass C D) :
    CommutingImages (f ≫ₜ k) (g ≫ₜ k) := by
  intro x y a b
  rw [comp_algebraMap, comp_algebraMap]
  exact (h x y a b).map _

lemma CommutingImages.left {f : Morita.AlgebraMorphismClass A C}
    {g : Morita.AlgebraMorphismClass B C} (h : CommutingImages f g)
    (k : Morita.AlgebraMorphismClass D A) :
    CommutingImages (k ≫ₜ f) g := by
  intro x y a b
  rw [comp_algebraMap]
  exact h _ y (a.map k) b

lemma CommutingImages.right {f : Morita.AlgebraMorphismClass A C}
    {g : Morita.AlgebraMorphismClass B C} (h : CommutingImages f g)
    (k : Morita.AlgebraMorphismClass D B) :
    CommutingImages f (k ≫ₜ g) :=
  (h.flip.left k).flip

lemma preservesAdNilpotence_first (A B) :
    PreservesAdNilpotence (Morita.includeLeft A B).algebraClass := by
  intro x h
  rw [ofMorphism_algebraMap, Morita.includeLeft_apply]
  exact h.pair (adNilpotentDiagonal_one B)

lemma preservesAdNilpotence_last (A B) :
    PreservesAdNilpotence (Morita.includeRight A B).algebraClass := by
  intro x h
  rw [ofMorphism_algebraMap, Morita.includeRight_apply]
  exact (adNilpotentDiagonal_one A).pair h

lemma commutingImages_pair (A B) :
    CommutingImages (Morita.includeLeft A B).algebraClass
      (Morita.includeRight A B).algebraClass := by
  intro x y hx _
  rw [ofMorphism_algebraMap, Morita.includeLeft_apply, ofMorphism_algebraMap,
      Morita.includeRight_apply]
  unfold Commute SemiconjBy
  rw [pureTensor_mul x 1 1 y (.inl pure_one), pureTensor_mul _ _ _ _
      (.inr (evenDiagonal_iff.mp hx)),
    one_mul, mul_one, one_mul, mul_one]

lemma preservesAdNilpotence_surj {f : Morita.AlgebraMorphismClass A B}
    (h : Function.Surjective f.algebraMap) :
    PreservesAdNilpotence f := by
  intro x hx
  refine ⟨hx.1.map f, adLocallyNilpotent_iff.mp ?_⟩
  change Algebra.BigradedComplex.LocallyNilpotent _
  refine LocallyNilpotent.quotient
    (f.algebraMap.toLinearMap.restrictScalars ℤ) ?_ h hx.adLocallyNilpotent
  intro y
  change f.algebraMap (x*y-y*x) = _
  rw [map_sub, map_mul, map_mul]
  rfl

lemma preservesAdNilpotence_iso {f : Morita.AlgebraMorphismClass A B} (h : f.IsIso) :
    PreservesAdNilpotence f :=
  preservesAdNilpotence_surj h.algebraMap_bijective.2

universe u
variable {I : Type u}

structure CompatibleFamily {A : I → Morita.DGAlgebra} (f : ∀ i, Morita.AlgebraMorphismClass
      (A i) B) :
    Prop where
  preservesAdNilpotence (i) : PreservesAdNilpotence (f i)
  adj (i j) : i ≠ j → CommutingImages (f i) (f j)

lemma CompatibleFamily.post {A : I → Morita.DGAlgebra} {f : ∀ i, Morita.AlgebraMorphismClass
      (A i) B} (p : CompatibleFamily f) {g : Morita.AlgebraMorphismClass B C}
    (s : PreservesAdNilpotence g) : CompatibleFamily (fun i => f i ≫ₜ g) where
  preservesAdNilpotence i := (p.preservesAdNilpotence i).seq s
  adj i j h := (p.adj i j h).post g

structure CompatibleFamilyOn (p : I → Prop) {A : ∀ i, p i → Morita.DGAlgebra}
    (f : ∀ i (h : p i), Morita.AlgebraMorphismClass (A i h) B) : Prop where
  preservesAdNilpotence (i h) : PreservesAdNilpotence (f i h)
  adj (i hi) (j hj) : i ≠ j → CommutingImages (f i hi) (f j hj)

structure Denominators (S : Set (Morita.AlgebraCohomology A)) : Prop where
  adLocallyNilpotent (x) : x ∈ S → AdNilpotentDiagonal x
  comm (x y) : x ∈ S → y ∈ S → Commute x y

lemma commute_closure {S : Set (Morita.AlgebraCohomology A)} {x : Morita.AlgebraCohomology A}
    (h : ∀ y ∈ S, Commute x y) (y)
    (m : y ∈ Submonoid.closure S) : Commute x y := by
  induction m using Submonoid.closure_induction with
  | mem => exact h _ ‹_›
  | one => exact Commute.one_right _
  | mul _ _ _ _ hx hy => exact hx.mul_right hy

lemma Denominators.closure {S : Set (Morita.AlgebraCohomology A)} (c : Denominators S) :
    Denominators (Submonoid.closure S : Set (Morita.AlgebraCohomology A)) := by
  have comm (x y) (hx : x ∈ Submonoid.closure S) (hy : y ∈ Submonoid.closure S) :
      Commute x y :=
    commute_closure (fun _ hz => (commute_closure (fun _ => c.comm _ _ hz) _ hx).symm) y hy
  refine ⟨?_, comm⟩
  intro x hx
  change x ∈ Submonoid.closure S at hx
  induction hx using Submonoid.closure_induction with
  | mem _ h => exact c.adLocallyNilpotent _ h
  | one => exact adNilpotentDiagonal_one _
  | mul _ _ hx hy a b => exact a.mul b (comm _ _ hx hy)

lemma Denominators.mono {S T : Set (Morita.AlgebraCohomology A)} (c : Denominators S) (h : T ⊆ S) :
    Denominators T :=
  ⟨fun x hx => c.adLocallyNilpotent x (h hx), fun x y hx hy => c.comm x y (h hx) (h hy)⟩

lemma Denominators.ore {S : Set (Morita.AlgebraCohomology A)} (c : Denominators S) :
    Morita.OreSystem (Morita.generatedFamilies S) where
  one_mem := Submonoid.one_mem _
  mul_mem := Submonoid.mul_mem _
  comm hs ht := funext fun | () => (c.closure.comm _ _ hs ht).eq
  degree hs := by
    obtain ⟨n, gn⟩ := (c.closure.adLocallyNilpotent _ hs).1
    exact ⟨n,fun | () => gn⟩
  locallyNilpotent hs := fun | (), () => (c.closure.adLocallyNilpotent _ hs).2

lemma denominators_of_ore {S : Set (Morita.AlgebraCohomology A)}
    (o : Morita.OreSystem (Morita.generatedFamilies S)) :
    Denominators S := by
  have m x (h : x ∈ S) : (fun _ => x) ∈ Morita.generatedFamilies S := Submonoid.subset_closure h
  refine ⟨?_, fun x y hx hy => congrFun (o.comm (m x hx) (m y hy)) ()⟩
  intro x hx
  obtain ⟨n, gn⟩ := o.degree (m x hx)
  exact ⟨⟨n, gn ()⟩, o.locallyNilpotent (m x hx) () ()⟩

lemma Denominators.map {S : Set (Morita.AlgebraCohomology A)} (c : Denominators S)
    (f : Morita.AlgebraMorphismClass A B)
    (h : ∀ x ∈ S, AdNilpotentDiagonal (f.algebraMap x)) : Denominators (f.algebraMap '' S) :=
  ⟨by rintro _ ⟨x,hx,rfl⟩; exact h x hx,
    by rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩; exact (c.comm x y hx hy).map _⟩

lemma Denominators.union {S T : Set (Morita.AlgebraCohomology A)} (c : Denominators S)
    (d : Denominators T)
    (cut : ∀ x ∈ S, ∀ y ∈ T, Commute x y) : Denominators (S ∪ T) where
  adLocallyNilpotent x := Or.rec (c.adLocallyNilpotent x) (d.adLocallyNilpotent x)
  comm x y := by
    rintro (h|h) (k|k)
    · exact c.comm x y h k
    · exact cut x h y k
    · exact (cut y k x h).symm
    · exact d.comm x y h k

structure AdNilpotentDegreeZero (x : Morita.AlgebraCohomology A) : Prop where
  gr : Morita.Homogeneous 0 x.val
  adLocallyNilpotent : AdLocallyNilpotent x

lemma AdNilpotentDegreeZero.adNilpotentDiagonal {x : Morita.AlgebraCohomology A}
    (h : AdNilpotentDegreeZero x) :
    AdNilpotentDiagonal x :=
  ⟨evenDiagonal_of _ h.gr, adLocallyNilpotent_iff.mp h.adLocallyNilpotent⟩

lemma adNilpotentDegreeZero_mul {x y : Morita.AlgebraCohomology A} (a : AdNilpotentDegreeZero x)
    (b : AdNilpotentDegreeZero y) (c : Commute x y) :
    AdNilpotentDegreeZero (x*y) :=
  ⟨by rw [←zero_add (0 : Degree)]; exact a.gr.mul b.gr, a.adLocallyNilpotent.mul b.adLocallyNilpotent c⟩

lemma adNilpotentDegreeZero_one (A) : AdNilpotentDegreeZero (1 : Morita.AlgebraCohomology A) :=
  ⟨A.one_degree (), .one _⟩

variable {J : Type}

lemma poly_comm (f : Morita.PolynomialRing J →ₐ[ℂ] Morita.AlgebraCohomology A)
    (q p : Morita.PolynomialRing J) :
    Commute (f q) (f p) :=
  (Commute.all q p).map _

lemma poly_commute (f : Morita.PolynomialRing J →ₐ[ℂ] Morita.AlgebraCohomology A)
    (x : Morita.AlgebraCohomology A)
    (h : ∀ i, Commute x (f (MvPolynomial.X i))) (p : Morita.PolynomialRing J) :
    Commute x (f p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show MvPolynomial.C (σ := J) c = _root_.Algebra.algebraMap _ _ c from rfl,
      AlgHom.commutes]
    exact (Algebra.commutes c x).symm
  | add _ _ a b => rw [map_add]; exact a.add_right b
  | mul_X _ i a => rw [map_mul]; exact a.mul_right (h i)

lemma adNilpotentDegreeZero_polynomial (f : Morita.PolynomialRing J →ₐ[ℂ] Morita.AlgebraCohomology
      A)
    (h : ∀ i, AdNilpotentDegreeZero (f (MvPolynomial.X i))) (p : Morita.PolynomialRing J) :
      AdNilpotentDegreeZero (f p) := by
  refine ⟨Morita.CentralFractions.polynomial_degree f (fun i => (h i).gr) p, ?_⟩
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show MvPolynomial.C (σ := J) c = _root_.Algebra.algebraMap _ _ c from rfl,
      AlgHom.commutes]
    exact .scalar c
  | add _ _ a b => rw [map_add]; exact a.add b (poly_comm _ _ _)
  | mul_X _ i a => rw [map_mul]; exact a.mul (h i).adLocallyNilpotent (poly_comm _ _ _)

lemma denominators_polynomial (f : Morita.PolynomialRing J →ₐ[ℂ] Morita.AlgebraCohomology A)
    (h : ∀ i, AdNilpotentDegreeZero (f (MvPolynomial.X i))) (D : Set (Morita.PolynomialRing J)) :
    Denominators (f '' D) :=
  ⟨by rintro _ ⟨p, -, rfl⟩; exact (adNilpotentDegreeZero_polynomial f h p).adNilpotentDiagonal,
    by rintro _ _ ⟨p, -, rfl⟩ ⟨q, -, rfl⟩; exact poly_comm f p q⟩

end RestorationSquare

end

end OAI.Geometry.ExoticSphere
