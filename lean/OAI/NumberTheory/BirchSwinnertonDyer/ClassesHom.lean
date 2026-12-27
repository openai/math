module
public import OAI.NumberTheory.BirchSwinnertonDyer.ComplexesSES

/-!
# Cohomology classes as morphisms

For `x : A ⟶ K.X i` a cycle, define `K.clsHom i x hx : A ⟶ K.homology i`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

namespace CochainComplex
open _root_.CochainComplex

variable {C : Type*} [Category* C] [Abelian C] {A B : C}
  (K : CochainComplex C ℤ) (i : ℤ)

/-- Cohomology class morphism determined by a cycle. -/
def clsHom (x : A ⟶ K.X i) (hx : x ≫ K.d i (i+1) = 0) :
    A ⟶ K.homology i :=
  K.liftCycles x (i+1) (by simp) hx ≫ K.homologyπ i

@[reassoc (attr := simp)]
lemma clsHom_homologyι (x : A ⟶ K.X i) (hx : x ≫ K.d i (i+1) = 0) :
    K.clsHom i x hx ≫ K.homologyι i = x ≫ K.pOpcycles i := by
  simp [clsHom]

lemma clsHom_congr {x y : A ⟶ K.X i} {hx hy} (h : x = y) :
    K.clsHom i x hx = K.clsHom i y hy := by cases h; rfl

@[simp] lemma clsHom_zero :
    K.clsHom i (0 : A ⟶ K.X i) (by simp) = 0 := by
  rw [← cancel_mono (K.homologyι i)]
  simp

@[simp] lemma clsHom_iCycles :
    K.clsHom i (K.iCycles i) (by simp) = K.homologyπ i := by
  rw [← cancel_mono (K.homologyι i)]
  simp

@[simp] lemma clsHom_d (j : ℤ) :
    K.clsHom i (K.d j i) (by simp) = 0 := by
  rw [← cancel_mono (K.homologyι i)]
  simp

lemma clsHom_comp_d (j : ℤ) (x : A ⟶ K.X j) :
    K.clsHom i (x ≫ K.d j i) (by simp) = 0 := by
  rw [← cancel_mono (K.homologyι i)]
  simp

section
variable (x : A ⟶ K.X i) (hx : x ≫ K.d i (i+1) = 0)
  (y : A ⟶ K.X i) (hy : y ≫ K.d i (i+1) = 0)

@[reassoc]
lemma comp_clsHom (a : B ⟶ A) :
    a ≫ K.clsHom i x hx = K.clsHom i (a ≫ x) (by simp [hx]) := by
  rw [← cancel_mono (K.homologyι i)]
  simp

lemma clsHom_add :
    K.clsHom i (x + y) (by simp [hx, hy]) = K.clsHom i x hx + K.clsHom i y hy := by
  rw [← cancel_mono (K.homologyι i)]
  simp

lemma clsHom_neg :
    K.clsHom i (-x) (by simp [hx]) = -K.clsHom i x hx := by
  rw [← cancel_mono (K.homologyι i)]
  simp

lemma clsHom_sub :
    K.clsHom i (x - y) (by simp [hx, hy]) = K.clsHom i x hx - K.clsHom i y hy := by
  rw [← cancel_mono (K.homologyι i)]
  simp

lemma clsHom_smul {R : Type*} [Semiring R] [Linear R C] (r : R) :
    K.clsHom i (r • x) (by simp [hx]) = r • K.clsHom i x hx := by
  rw [← cancel_mono (K.homologyι i)]
  simp

lemma clsHom_eq_of_sub (j : ℤ) (b : A ⟶ K.X j) (hb : x - y = b ≫ K.d j i) :
    K.clsHom i x hx = K.clsHom i y hy := by
  rw [← sub_eq_zero, ← clsHom_sub, ← cancel_mono (K.homologyι i), clsHom_homologyι, hb]
  simp

lemma cycleHom_map {L : CochainComplex C ℤ} (φ : K ⟶ L)
    (x : A ⟶ K.X i) (hx : x ≫ K.d i (i+1) = 0) :
    (x ≫ φ.f i) ≫ L.d i (i+1) = 0 := by
  rw [Category.assoc, φ.comm, ← Category.assoc, hx, zero_comp]

@[reassoc]
lemma clsHom_homologyMap {L : CochainComplex C ℤ} (φ : K ⟶ L) :
    K.clsHom i x hx ≫ homologyMap φ i =
      L.clsHom i (x ≫ φ.f i) (K.cycleHom_map i φ x hx) := by
  simp [clsHom]

end

lemma exists_clsHom (c : A ⟶ K.homology i) :
    ∃ (A' : C) (π : A' ⟶ A) (_ : Epi π) (x : A' ⟶ K.X i)
      (hx : x ≫ K.d i (i+1) = 0), π ≫ c = K.clsHom i x hx := by
  obtain ⟨A', π, hπ, z, hz⟩ := surjective_up_to_refinements_of_epi (K.homologyπ i) c
  refine ⟨A', π, hπ, z ≫ K.iCycles i, by simp, ?_⟩
  rw [hz, ← K.clsHom_iCycles, comp_clsHom]

lemma clsHom_eq_zero_iff (j : ℤ) (hji : j + 1 = i)
    (x : A ⟶ K.X i) (hx : x ≫ K.d i (i+1) = 0) :
    K.clsHom i x hx = 0 ↔
      ∃ (A' : C) (π : A' ⟶ A) (_ : Epi π) (b : A' ⟶ K.X j), π ≫ x = b ≫ K.d j i := by
  rw [← cancel_mono (K.homologyι i), clsHom_homologyι, zero_comp]
  constructor
  · have e : ExactPair (K.d j i) (K.pOpcycles i) :=
      .of_isCokernel (K.d_pOpcycles j i)
        (K.opcyclesIsCokernel j i ((ComplexShape.up ℤ).prev_eq' hji))
    exact e.exact.exact_up_to_refinements x
  · rintro ⟨A', π, hπ, b, hb⟩
    rw [← cancel_epi π, ← Category.assoc, hb]
    simp

end CochainComplex

namespace CategoryTheory.IsSES

variable {C : Type*} [Category* C] [Abelian C] {A : C}
  {K L M : CochainComplex C ℤ} {f : K ⟶ L} {g : L ⟶ M}
  (h : IsSES f g)

include h in
lemma cycleHom_of_lift (i j : ℤ)
    (y : A ⟶ L.X i) (z : A ⟶ K.X j) (hz : z ≫ f.f j = y ≫ L.d i j) :
    z ≫ K.d j (j+1) = 0 := by
  have := h.mono
  rw [← cancel_mono (f.f (j+1)), Category.assoc, ← f.comm, ← Category.assoc, hz]
  simp

lemma clsHom_δ' (i j : ℤ) (hij : i + 1 = j)
    (x : A ⟶ M.X i) (hx : x ≫ M.d i (i+1) = 0)
    (y : A ⟶ L.X i) (hy : y ≫ g.f i = x)
    (z : A ⟶ K.X j) (hz : z ≫ f.f j = y ≫ L.d i j) :
    M.clsHom i x hx ≫ h.δ' i j hij =
      K.clsHom j z (h.cycleHom_of_lift i j y z hz) := by
  subst j
  unfold CochainComplex.clsHom
  rw [Category.assoc]
  exact h.shortExact.δ_eq i (i+1) rfl x hx y hy z hz (i+1+1) (by simp)

end CategoryTheory.IsSES

namespace CochainComplex
open _root_.CochainComplex

universe u v
variable {R : Type u} [Ring R] {A : ModuleCat.{v} R}
  (K : CochainComplex (ModuleCat.{v} R) ℤ) (i : ℤ)

lemma clsHom_apply (x : A ⟶ K.X i) (hx : x ≫ K.d i (i+1) = 0) (a : A) :
    K.clsHom i x hx a = K.cls i (x a) (ConcreteCategory.congr_hom hx a) := by
  rw [clsHom, ModuleCat.comp_apply, cls]
  congr 1
  apply K.iCycles_injective
  rw [iCycles_cyc, ← ModuleCat.comp_apply, liftCycles_i]

end CochainComplex

end OAI.NumberTheory.BirchSwinnertonDyer
