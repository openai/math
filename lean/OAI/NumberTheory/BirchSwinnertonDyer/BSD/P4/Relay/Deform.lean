module
public import Mathlib.Algebra.Homology.Homotopy

/-!
# Constructing a deformation retraction

Suppose we have a chain projection to an idempotent part of the target,
with a graded section and a graded filler in the kernel of the projection.
We produce a chain section and homotopy.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay

open CategoryTheory Preadditive Limits

variable {C : Type*} [Category* C] [Preadditive C] {X Y : CochainComplex C ℤ}

structure Deform (π : X ⟶ Y) (p : Y ⟶ Y) where
  s (i : ℤ) : Y.X i ⟶ X.X i
  πp (i : ℤ) : π.f i ≫ p.f i = π.f i
  ps (i : ℤ) : p.f i ≫ s i = s i
  sπ (i : ℤ) : s i ≫ π.f i = p.f i
  F (j i : ℤ) (e : i+1 = j) : X.X j ⟶ X.X i
  fill {i j : ℤ} (e : i+1 = j) {T : C} (x : T ⟶ X.X j)
      (hx : x ≫ π.f j = 0) (hc : x ≫ X.d j (j+1) = 0) :
    (x ≫ F j i e) ≫ X.d i j = x ∧ (x ≫ F j i e) ≫ π.f i = 0

namespace Deform

attribute [reassoc] ps sπ

variable {π : X ⟶ Y} {p : Y ⟶ Y} (D : Deform π p)

/-- Projection to kernel. -/
def K (i : ℤ) : X.X i ⟶ X.X i := 𝟙 _ - π.f i ≫ D.s i

@[reassoc] lemma sK (i : ℤ) : D.s i ≫ D.K i = 0 := by
  rw [K, comp_sub, Category.comp_id, D.sπ_assoc, D.ps, sub_self]

@[reassoc] lemma Kπ (i : ℤ) : D.K i ≫ π.f i = 0 := by
  rw [K, sub_comp, Category.id_comp, Category.assoc, D.sπ, D.πp, sub_self]

/-- Projection to cycles in kernel. -/
def Z (i : ℤ) : X.X i ⟶ X.X i :=
  D.K i - (D.K i ≫ X.d i (i+1)) ≫ D.F _ _ rfl

include D

lemma Z_laws (i : ℤ) : D.Z i ≫ π.f i = 0 ∧ D.Z i ≫ X.d i (i+1) = 0 := by
  obtain ⟨a,b⟩ := D.fill rfl (D.K i ≫ X.d i (i+1))
    (by rw [Category.assoc, ← π.comm, D.Kπ_assoc, zero_comp]) (by simp)
  rw [Z, sub_comp, sub_comp, D.Kπ, a, b, sub_self, sub_self]
  exact ⟨rfl,rfl⟩

/-- Homotopy operator. -/
def H (j i : ℤ) (e : i+1 = j) : X.X j ⟶ X.X i :=
  D.Z j ≫ D.F j i e

variable {i j : ℤ}

@[reassoc] lemma Hd (e : i+1 = j) : D.H j i e ≫ X.d i j = D.Z j :=
  (D.fill e _ (D.Z_laws j).1 (D.Z_laws j).2).1

@[reassoc] lemma Hπ (e : i+1 = j) : D.H j i e ≫ π.f i = 0 :=
  (D.fill e _ (D.Z_laws j).1 (D.Z_laws j).2).2

@[reassoc] lemma sZ (j : ℤ) : D.s j ≫ D.Z j = 0 := by
  rw [Z, comp_sub, sK, Category.assoc, sK_assoc, zero_comp, sub_self]

@[reassoc] lemma sH (e : i+1 = j) : D.s j ≫ D.H j i e = 0 := by
  rw [H, sZ_assoc, zero_comp]

variable {T : C} (x : T ⟶ X.X i) (hx : x ≫ π.f i = 0)

include hx in
@[reassoc] lemma comp_K : x ≫ D.K i = x := by
  rw [K, comp_sub, Category.comp_id, ← Category.assoc, hx, zero_comp, sub_zero]

include hx in
@[reassoc] lemma comp_Z (hc : x ≫ X.d i (i+1) = 0) : x ≫ D.Z i = x := by
  rw [Z, comp_sub, D.comp_K x hx, Category.assoc, D.comp_K_assoc x hx,
    ← Category.assoc, hc, zero_comp, sub_zero]

/-- Chain projection off kernel. -/
def Q : X ⟶ X := 𝟙 _ - Homotopy.nullHomotopicMap' D.H

lemma Q_f (i : ℤ) :
    D.Q.f i = 𝟙 _ - (X.d i (i+1) ≫ D.H _ _ rfl + D.Z i) := by
  rw [Q, HomologicalComplex.sub_f_apply, HomologicalComplex.id_f,
    Homotopy.nullHomotopicMap'_f (k₂ := i-1) (k₀ := i+1)
      (show i-1+1 = i from sub_add_cancel ..) rfl, D.Hd]

@[reassoc] lemma Qπ (i : ℤ) : D.Q.f i ≫ π.f i = π.f i := by
  rw [Q_f, sub_comp, add_comp, Category.assoc, Hπ, (D.Z_laws i).1, comp_zero, add_zero,
    sub_zero, Category.id_comp]

include hx in
lemma comp_Q : x ≫ D.Q.f i = 0 := by
  have hk : (x ≫ X.d i (i+1)) ≫ π.f (i+1) = 0 := by
    rw [Category.assoc, ← π.comm, ← Category.assoc, hx, zero_comp]
  have hc : (x ≫ X.d i (i+1)) ≫ X.d (i+1) (i+1+1) = 0 := by simp
  rw [Q_f, comp_sub, Category.comp_id, comp_add, ← Category.assoc,
    H, D.comp_Z_assoc _ hk hc, Z, comp_sub, D.comp_K x hx]
  rw [Category.assoc, Category.assoc, D.comp_K_assoc _ hx, add_sub_cancel, sub_self]

@[reassoc] lemma through (i : ℤ) :
    π.f i ≫ D.s i ≫ D.Q.f i = D.Q.f i := by
  have h := D.comp_Q _ (D.Kπ i)
  rw [K, sub_comp, Category.id_comp, Category.assoc, sub_eq_zero] at h
  exact h.symm

/-- Corrected chain section. -/
def σ : Y ⟶ X := CochainComplex.ofHom (fun i => D.s i ≫ D.Q.f i) (fun i => by
  rw [Category.assoc, D.Q.comm]
  calc
    _ = D.s i ≫ X.d _ _ ≫ π.f (i+1) ≫ D.s _ ≫ D.Q.f _ := by rw [D.through]
    _ = _ := by rw [← π.comm_assoc, D.sπ_assoc, p.comm_assoc, D.ps_assoc])

lemma σ_f (i : ℤ) : D.σ.f i = D.s i ≫ D.Q.f i := rfl

@[reassoc] lemma πσ : π ≫ D.σ = D.Q := by
  ext i
  rw [HomologicalComplex.comp_f, σ_f, through]

@[reassoc] lemma pσ : p ≫ D.σ = D.σ := by
  ext i
  rw [HomologicalComplex.comp_f, σ_f, ps_assoc]

@[reassoc] lemma σπ : D.σ ≫ π = p := by
  ext i
  rw [HomologicalComplex.comp_f, σ_f, Category.assoc, Qπ, sπ]

lemma σ_local (L : X.X i ⟶ T) (h : D.H _ i rfl ≫ L = 0) :
    D.σ.f i ≫ L = D.s i ≫ L := by
  rw [σ_f, Q_f, comp_sub, comp_add, sZ, add_zero, Category.comp_id, sub_comp, Category.assoc,
    Category.assoc, h, comp_zero, comp_zero, sub_zero]

def homotopy : Homotopy (π ≫ D.σ) (𝟙 _) := by
  apply Homotopy.symm
  refine Homotopy.equivSubZero.symm ?_
  rw [D.πσ, Q, sub_sub_self]
  exact Homotopy.nullHomotopy' _

end Deform
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay
