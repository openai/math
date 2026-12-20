module

public import OAI.NumberTheory.BSD.C05.Grid.Rep.Pi
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C05
open ShaFiniteness

variable {Q : Shape} {Q' : Shape} {C C' : Stage}

namespace Rep

/-- A left exact filtration, expressed by successive prefixes. -/
def LexFiltered (X : Rep Q C) {n : ℕ} (Y : Fin n → Rep Q C) : Prop :=
  ∃ Z : Fin (n+1) → Rep Q C,
    (∀ i, Subsingleton ((Z 0).obj i)) ∧
    Nonempty (Z (Fin.last n) ≅ᵣ X) ∧
    ∀ j, ∃ (f : Z (Fin.castSucc j) ⟶ᵣ Z j.succ) (g : Z j.succ ⟶ᵣ Y j), f.LExact g

namespace LexFiltered

variable {X : Rep Q C} {n : ℕ} {Y : Fin n → Rep Q C}

theorem of_iso (h : X.LexFiltered Y) {X'} (e : X ≅ᵣ X') : X'.LexFiltered Y := by
  obtain ⟨Z, h0, ⟨t⟩, hZ⟩ := h
  exact ⟨Z, h0, ⟨t.trans e⟩, hZ⟩

/-- Preservation criterion. -/
theorem map (h : X.LexFiltered Y)
    (F : Rep Q C → Rep Q' C')
    (zero : ∀ {Z}, (∀ i, Subsingleton ((Z : Rep Q C).obj i)) →
      ∀ i, Subsingleton ((F Z).obj i))
    (iso : ∀ {Z W}, (Z ≅ᵣ W) → Nonempty (F Z ≅ᵣ F W))
    (lex : ∀ {Z W V} {f : Z ⟶ᵣ W} {g : W ⟶ᵣ V}, f.LExact g →
      ∃ (a : F Z ⟶ᵣ F W) (b : F W ⟶ᵣ F V), a.LExact b) :
    (F X).LexFiltered (fun j => F (Y j)) := by
  obtain ⟨Z, h0, ⟨t⟩, hZ⟩ := h
  refine ⟨fun j => F (Z j), zero h0, iso t, fun j => ?_⟩
  obtain ⟨_, _, hfg⟩ := hZ j
  exact lex hfg

theorem pre (h : X.LexFiltered Y) (p : Q'.Hom Q) :
    (X.pre p).LexFiltered (fun j => (Y j).pre p) :=
  h.map (·.pre p) (fun h i => h (p.vtx i)) (fun t => ⟨t.pre p⟩)
    (fun {_ _ _ f g} h => ⟨f.pre p, g.pre p, fun i => h (p.vtx i)⟩)

end LexFiltered
end Rep

/-- A numerical invariant subadditive on left exact sequences. -/
structure LexVal (v : Rep Q C → ℝ) : Prop where
  iso {X Y} : (X ≅ᵣ Y) → v X = v Y
  add_pi {ι : Type} [Fintype ι] (X : ι → Rep Q C) :
    v (Rep.pi X) = ∑ j, v (X j)
  lex {X Y Z} {f : X ⟶ᵣ Y} {g : Y ⟶ᵣ Z} : f.LExact g → v Y ≤ v X + v Z

namespace LexVal

variable {v : Rep Q C → ℝ} (hv : LexVal v)
include hv

theorem eq_zero {X} (h : ∀ i, Subsingleton ((X : Rep Q C).obj i)) : v X = 0 := by
  let Y : Empty → Rep Q C := Empty.elim
  let f : X ⟶ᵣ Rep.pi Y := Rep.Hom.pi (fun i => i.elim)
  have b : f.Bijective := by
    intro i
    exact ⟨fun _ _ _ => (h i).elim .., fun _ => ⟨0, funext (fun i => i.elim)⟩⟩
  rw [hv.iso (f.iso b), hv.add_pi, Finset.univ_eq_empty, Finset.sum_empty]

theorem filtered {n : ℕ} {X} {Y : Fin n → Rep Q C} (h : X.LexFiltered Y) :
    v X ≤ ∑ j, v (Y j) := by
  obtain ⟨Z, h0, ⟨t⟩, hZ⟩ := h
  have hsum := (Fin.sum_univ_castSucc (fun j => v (Z j))).symm.trans
    (Fin.sum_univ_succ _)
  rw [hv.eq_zero h0, zero_add, hv.iso t] at hsum
  apply le_of_add_le_add_left (a := ∑ j : Fin n, v (Z j.castSucc))
  rw [hsum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  obtain ⟨_, _, hj⟩ := hZ j
  exact hv.lex hj

/-- Numerical inequality for the filtration of a sum of lanes. -/
theorem filtered_pi {ι : Type} [Fintype ι] {X : ι → Rep Q C}
    {n : ℕ} {Y : Fin n → Rep Q C} (h : (Rep.pi X).LexFiltered Y) :
    ∑ i, v (X i) ≤ ∑ j, v (Y j) :=
  (hv.add_pi X).symm.le.trans (hv.filtered h)

end LexVal
end OAI.NumberTheory.BSD.C05
