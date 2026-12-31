module

public import OAI.NumberTheory.Langlands.MGL.LocalDefs
public import OAI.LieTheory.Langlands.Lie
public import OAI.NumberTheory.Langlands.HilbRep.SmoothAction
public import OAI.NumberTheory.Langlands.LieUnits
import OAI.NumberTheory.Langlands.HilbRep.SmoothComplete

/-!
# Radial method setup
-/

@[expose] public section

noncomputable section

/-!
## Milestones of the principal quotient proof
-/

namespace OAI.NumberTheory.Langlands.Arch.Subrep

open scoped InnerProductSpace
open Matrix

variable {K : Type} [RCLike K] [LocalFld K] [IsArch K] {n : ℕ}
  (π : HilbRep (MGL n K))

abbrev Mat (n : ℕ) (K : Type) := Matrix (Fin n) (Fin n) K

attribute [local instance 100] LieRing.ofAssociativeRing
/-- Lie algebra element associated to a matrix. -/
def lie (X : Mat n K) : LieAlg (MGL n K) :=
  (LieAlg.equivUnits _).symm X

/-- Derived action. -/
def D : Mat n K →ₗ[ℝ] π.Smooth →L[ℂ] π.Smooth :=
  π.dρLinear.comp (LieAlg.equivUnits _).symm.toLinearEquiv.toLinearMap

/-- Suffix projection. -/
def H (i : Fin n) : Mat n K :=
  diagonal fun j ↦ if i ≤ j then 1 else 0

/-- Contracting element. -/
def h : Mat n K :=
  -∑ i, H i

/-- Contracting subgroup. -/
def a (t : ℝ) : MGL n K :=
  LieAlg.exp (t • lie h)

def rootPart (W : Submodule ℂ π.Smooth) : Submodule ℂ π.Smooth :=
  ⨆ (i : Fin n) (j : Fin n) (_ : j < i) (x : K), W.map (D π (single i j x)).toLinearMap

def Stable (W : Submodule ℂ π.Smooth) : Prop :=
  ∀ k ∈ MGL.maxK n K, ∀ v ∈ W, π.sρ k v ∈ W

structure Fil where
  w : ℕ → Submodule ℂ π.Smooth
  mono : Monotone w
  step (m) (X) : ∀ v ∈ w m, D π X v ∈ w (m+1)

def shifts {V : Type} [AddCommGroup V] [Module ℂ V] (T : V →ₗ[ℂ] V) :
    List ℂ → (V →ₗ[ℂ] V)
  | [] => LinearMap.id
  | z :: l => (T - z • LinearMap.id).comp (shifts T l)

def poly (i : Fin n) := shifts (D π (H i)).toLinearMap

/-- Filtered algebraicity modulo the unipotent Lie algebra. -/
def Algebraic : Prop :=
  ∀ i : Fin n, ∃ l : List ℂ, l ≠ [] ∧
    ∀ (F : Fil π) m, ∀ v ∈ F.w m,
      poly π i l v ∈ rootPart π (F.w (m + l.length - 1))

/-- Existence of a finite space to start the word filtration. -/
def Seed : Prop :=
  ∃ W : Submodule ℂ π.Smooth, W.FG ∧ W ≠ ⊥ ∧ Stable π W

/-- Existence of a finite space acted upon modulo lower roots. -/
def Tail : Prop :=
  ∃ W : Submodule ℂ π.Smooth, W.FG ∧ W ≠ ⊥ ∧ Stable π W ∧
    ∀ v ∈ W, D π h v ∈ W ⊔ rootPart π W


/-- Radial matrix coefficients. -/
def coeff (w : π.Smooth) (t : ℝ) (v : π.Smooth) : ℂ :=
  ⟪(w : π), π.ρ (a t) v⟫_ℂ

/-- Not all matrix coefficients decay faster than every exponential. -/
def NoFlat : Prop :=
  ¬ ∀ (w v : π.Smooth) (b : ℝ), (fun t ↦ coeff π w t v) =O[Filter.atTop]
    (fun t ↦ Real.exp (b*t))

/-- Existence of an eigenfunctional at the Lie algebra level. -/
def Eig : Prop :=
  ∃ T : π.Smooth →L[ℂ] ℂ, T ≠ 0 ∧
    (∀ (i j : Fin n), j < i → ∀ (x : K) v, T (D π (single i j x) v) = 0) ∧
    ∀ i, ∃ z, ∀ v, T (D π (H i) v) = z * T v

end OAI.NumberTheory.Langlands.Arch.Subrep

/-!
## Basic differential lemmas
-/

namespace OAI.NumberTheory.Langlands.Arch.Subrep

open scoped InnerProductSpace
open Matrix

variable {K : Type} [RCLike K] [LocalFld K] [IsArch K] {n : ℕ}
  (π : HilbRep (MGL n K))

lemma D_def (X) : D π X = π.dρ (lie X) := rfl

attribute [local instance 100] LieRing.ofAssociativeRing

lemma D_lie (X Y) (v) :
    D π (X * Y - Y * X) v = D π X (D π Y v) - D π Y (D π X v) := by
  simp only [D_def]
  change π.dρ ((LieAlg.equivUnits _).symm ⁅X,Y⁆) v = _
  rw [LieEquiv.map_lie]
  exact π.dρ_lie_apply _ _ _

lemma D_comm {X Y} (hc : X * Y = Y * X) (v) :
    D π X (D π Y v) = D π Y (D π X v) := by
  rw [← sub_eq_zero, ← D_lie, hc, sub_self, map_zero]
  rfl

omit [LocalFld K] [IsArch K] in
lemma lie_conj (g : MGL n K) (X) :
    lie (g.val * X * g⁻¹.val) = LieAlg.Ad g (lie X) := by
  apply (LieAlg.equivUnits _).injective
  simp [LieAlg.equivUnits_Ad, lie]

lemma sρ_D (g : MGL n K) (X) (v) :
    π.sρ g (D π X v) = D π (g.val * X * g⁻¹.val) (π.sρ g v) := by
  rw [D_def, D_def, lie_conj]
  rw [π.dρ_sρ]
  rw [← LieAlg.Ad_mul, inv_mul_cancel, LieAlg.Ad_one]

omit [LocalFld K] [IsArch K] in
lemma H_comm (i j : Fin n) : H i * H j = (H j : Mat n K) * H i := by
  simp [H, mul_comm]


omit [LocalFld K] [IsArch K] in
lemma H_root (i j k : Fin n) (x : K) :
    ∃ y, H i * single j k x - single j k x * H i = single j k y := by
  refine ⟨(if i ≤ j then 1 else 0) * x - x * (if i ≤ k then 1 else 0), ?_⟩
  ext u v
  simp only [Matrix.sub_apply, H, diagonal_mul, mul_diagonal, single, of_apply]
  by_cases he : j = u ∧ k = v
  · rcases he with ⟨rfl,rfl⟩
    simp
  · simp only [he, ite_false, mul_zero, zero_mul, sub_self]

variable {π} {U V W : Submodule ℂ π.Smooth}

lemma root_mem {j i : Fin n} (hji : j < i) (x : K) {v} (hv : v ∈ W) :
    D π (single i j x) v ∈ rootPart π W :=
  Submodule.mem_iSup_of_mem i <|
    Submodule.mem_iSup_of_mem j <|
    Submodule.mem_iSup_of_mem hji <|
    Submodule.mem_iSup_of_mem x ⟨v, hv, rfl⟩

lemma rootPart_le
    (hr : ∀ i j, j < i → ∀ x, ∀ v ∈ W, D π (single i j x) v ∈ U) :
    rootPart π W ≤ U := by
  refine iSup_le fun i ↦ iSup_le fun j ↦ iSup_le fun hji ↦ iSup_le fun x ↦ ?_
  rintro _ ⟨v,hv,rfl⟩
  exact hr _ _ hji _ _ hv

lemma rootPart_mono (h : W ≤ U) : rootPart π W ≤ rootPart π U :=
  rootPart_le fun _ _ hji x _ hv ↦ root_mem hji x (h hv)

lemma Fil.root_H (F : Fil π) (m) (i) {v} (hv : v ∈ rootPart π (F.w m)) :
    D π (H i) v ∈ rootPart π (F.w (m+1)) := by
  suffices rootPart π (F.w m) ≤ (rootPart π (F.w (m+1))).comap (D π (H i)).toLinearMap
    from this hv
  refine rootPart_le fun j k hkj x w hw ↦ ?_
  change D π (H i) (D π (single j k x) w) ∈ rootPart π _
  obtain ⟨y,hy⟩ := H_root i j k x
  rw [← sub_add_cancel (D π (H i) (D π (single j k x) w)) (D π (single j k x) (D π (H i) w)), ← D_lie, hy]
  exact Submodule.add_mem _ (root_mem hkj y (F.mono m.le_succ hw))
    (root_mem hkj x (F.step m _ _ hw))

variable (π)

lemma poly_nil (i v) : poly π i [] v = v := rfl

lemma poly_cons (i z l v) :
    poly π i (z :: l) v = D π (H i) (poly π i l v) - z • poly π i l v := rfl

end OAI.NumberTheory.Langlands.Arch.Subrep
