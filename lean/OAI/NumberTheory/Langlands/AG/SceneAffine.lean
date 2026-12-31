module

public import OAI.NumberTheory.Langlands.AG.DimensionScene
public import OAI.NumberTheory.Langlands.AG.Space.Lift
public import Mathlib.Algebra.MvPolynomial.Eval
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.SpaceScheme

/-! # Perfect affine coordinates -/

public section
noncomputable section
open CategoryTheory Topology TopologicalSpace
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] {X Y Z : Space k}

section
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]

@[expose] def pad (ι : Type) : Space k :=
  (Spec (CommAlgCat.of k (MvPolynomial ι k))).perfection p

class PadDimAPI : Prop where
  model (ι : Type) [Finite ι] : Scene (pad p k ι)
  dimension (ι : Type) [Finite ι] : dim (pad p k ι) = Nat.card ι

end

namespace pad

variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    {ι κ : Type} {A B : CommAlgCat.{0} k}

@[instance] lemma scheme : IsScheme (pad p k ι) := by unfold pad; infer_instance

instance [Finite ι] [PadDimAPI p k] : Scene (pad p k ι) := PadDimAPI.model _

@[expose] def coords (x : pad p k ι A) (i : ι) : A :=
  ((perfection.proj p _).app x : _ ⟶ A).hom (MvPolynomial.X i)

lemma coords_map (φ : A ⟶ B) (x : pad p k ι A) :
    coords ((pad ..).map φ x) = φ ∘ coords x := by
  funext _
  unfold coords pad
  erw [Hom.naturality]
  rfl

lemma bijective [PerfectRing A p] :
    Function.Bijective (coords : pad p k ι A → _) := by
  constructor
  · intro x y e
    apply (perfection.proj_bijective p).1
    exact CommAlgCat.hom_ext (MvPolynomial.algHom_ext (congrFun e))
  · intro y
    obtain ⟨x,h⟩ := (perfection.proj_bijective p (X := Spec (CommAlgCat.of k (MvPolynomial ι k)))).2
      (CommAlgCat.ofHom (MvPolynomial.aeval y))
    refine ⟨x, funext fun i => ?_⟩
    erw [coords,h]
    exact MvPolynomial.aeval_X ..

def point (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    [PerfectRing A p] : (ι → A) ≃ pad p k ι A :=
  (Equiv.ofBijective coords bijective).symm

@[simp] lemma coords_point [PerfectRing A p] (x : ι → A) :
    coords (point p x) = x := (point p).symm_apply_apply _

lemma regular (F : (pad p k ι).BasePts → X.BasePts)
    (h : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : pad p k ι A),
      ∃ y, ∀ φ : A ⟶ CommAlgCat.of k k,
        F ((pad ..).map φ x) = X.map φ y) :
    ∃ f : pad p k ι ⟶ X, F = f.app := by
  obtain ⟨A,⟨e⟩⟩ : IsAffine (pad p k ι) := (IsAffine.spec _).perfection p
  have : IsPerfect p (pad p k ι) := by unfold pad; infer_instance
  have : PerfectRing A p :=
    (isPerfect_spec p _).mp ((OpenImm.of_isIso e.hom).isPerfect p)
  obtain ⟨y,hy⟩ := h (e.hom.app (𝟙 _))
  refine ⟨e.inv ≫ ofPoint y, funext fun x => ?_⟩
  have hz := hy (e.inv.app x)
  erw [← Hom.naturality] at hz
  change F (e.hom.app (𝟙 _ ≫ e.inv.app x)) = _ at hz
  erw [Category.id_comp, ← comp_app, e.inv_hom_id] at hz
  exact hz

lemma zero_kSet {κ : Type} [Scene (pad p k ι)] (F : (pad p k ι).BasePts → κ → k)
    (h : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : pad p k ι A),
      ∃ y, ∀ φ : A ⟶ CommAlgCat.of k k,
        F ((pad ..).map φ x) = φ ∘ y) :
    KSet {x | F x = 0} := by
  let pt := point p (A := CommAlgCat.of k k) (ι := κ)
  obtain ⟨f,hf⟩ := regular (fun x => pt (F x)) (by
    intro A _ x
    obtain ⟨y,hy⟩ := h x
    refine ⟨point p y, fun φ => bijective.1 ?_⟩
    simp only [pt,hy,coords_map,coords_point])
  refine ⟨_, Scene.of_closed ((isClosed_ratPt (pt 0)).preimage (continuous_ptMap f)), ?_⟩
  ext x
  change ratPt (f.app x) = ratPt (pt 0) ↔ F x = 0
  rw [← hf, (ratPt_injective _).eq_iff, pt.injective.eq_iff]

end pad
end OAI.NumberTheory.Langlands.AG
