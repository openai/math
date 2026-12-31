module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Cut
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Excision
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.Fil
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Interface: de Rham theory

Main results of block D for comparisons and global applications.

* Existential `c` (first Chern class). Its construction irrelevant to the
  comparison argument, only need one satisfying `DRLaws`.
* Additional: P¹ normalization input, scalar extension.
* Implies purely geometric `HasResolutions`.
-/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory NumberTheory.Langlands.AG Space HTheory

abbrev Chern (K : Type) [Field K] :=
  ∀ X : Over (spec K), Pic X.left →+ H full X 2

variable {K : Type} [Field K]

def theory (c : Chern K) : HTheory K K where
  H := alg
  pull := pullAlg
  pull_id _ := by ext; exact pull_id _
  pull_comp _ _ := by ext; exact pull_comp _ _ _
  c := c

lemma map_Fil {L : Type} [Field L] (σ : K →+* L)
    {X : Over (spec K)} {Y : Over (spec L)}
    (f : Y.left ⟶ X.left) (w : f ≫ X.hom = Y.hom ≫ sp σ)
    {n a x} (hx : x ∈ Fil X n a) :
    map full σ f w n x ∈ Fil Y n a := by
  obtain ⟨y,rfl⟩ := hx
  rw [map_lower]
  exact ⟨_,rfl⟩

lemma Fil_zero (X : Over (spec K)) (i : ℕ) : Fil X i 0 = ⊤ :=
  top_unique fun x _ => ⟨x,lower_id _⟩

lemma Fil_anti (X : Over (spec K)) (i : ℕ) : Antitone (Fil X i) := by
  rintro a b h _ ⟨x,rfl⟩
  exact ⟨_,lower_comp (tail_le h) (full_tail a) x⟩

lemma Fil_bot (X : Over (spec K)) {i p : ℕ} (h : i < p) : Fil X i p = ⊥ := by
  apply bot_unique
  rintro _ ⟨x,rfl⟩
  rw [H_zero (I:=tail p) h x,map_zero]
  exact Submodule.zero_mem _

lemma cup_Fil (X : Over (spec K)) {i j n} (e : i+j=n) {a b x y}
    (hx : x ∈ Fil X i a) (hy : y ∈ Fil X j b) :
    cup (self full) X e x y ∈ Fil X n (a+b) := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  exact ⟨_,lower_cup (tails le_rfl) (self full)
    (full_tail a) (full_tail b) (full_tail _) e x y⟩

class API : Prop where
  laws (K : Type) [Field K] [IsAlgClosed K] :
    ∃ c : Chern K, (theory c).DRLaws Fil ∧
      Function.Bijective (fun a : K => a • c (proj K 2) (projO K 2))
  line (K : Type) [Field K] (n : ℕ) :
    Function.Bijective (lower (head_full 2) (proj K 2) n)
  bc {K L : Type} [Field K] [Field L] [Algebra K L]
    {X : Over (spec K)} {Y : Over (spec L)} (h : SP X)
    {f : Y.left ⟶ X.left} (sq : IsPullback f Y.hom X.hom (sp (algebraMap K L)))
    (n : ℕ) :
    Function.Bijective (HTheory.extendSL (map full (algebraMap K L) f sq.w n)) ∧
    ∀ a, Submodule.span L (map full (algebraMap K L) f sq.w n '' (Fil X n a : Set _)) =
      Fil Y n a

lemma API.resolutions [API] (K : Type) [Field K] [IsAlgClosed K] :
    HasResolutions K := by
  obtain ⟨_,l,_⟩ := API.laws K
  intro _ _ _ _ _ _ h
  obtain ⟨ρ,_⟩ := l.excision h
  exact ⟨ρ⟩

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
