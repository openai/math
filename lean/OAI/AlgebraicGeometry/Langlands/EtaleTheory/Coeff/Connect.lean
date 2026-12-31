module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Derived
import all OAI.AlgebraicGeometry.Langlands.EtaleTheory.Resolution

/-! # Cochain degree bounds through resolution -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff

open CategoryTheory

variable {S : Site} {X : Spc} {A : Coeff X} {i : ℕ}

def Gone (S : Site) (A : Coeff X) (i : ℕ) : Prop :=
  ∀ {U} (u : U ⟶ X), S.Chart u → ∀ x : (A.val u).X i, x = 0

lemma Gone.godement (h : Gone S A i) : Gone S (S.G.obj A) i := by
  intro U u hu x
  apply funext
  intro p
  change x p = 0
  obtain ⟨M,a,e⟩ := ((A.pull u).term i).exists_germ (S:=S) (x:=p.x) (x p)
  have ha : a = 0 := h (M.u ≫ u) (S.comp M.chart hu) _
  exact e.symm.trans (by rw [ha,map_zero])

lemma Gone.power (h : Gone S A i) (m : ℕ) : Gone S ((S.G.power m).obj A) i := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih.godement

public lemma R_term_zero
    (h : ∀ j ≤ i, ∀ {U} (u : U ⟶ X), S.Chart u → ∀ x : (A.val u).X j, x = 0)
    (x : (A.R S).X i) : x = 0 := by
  revert x
  unfold R Site.resolution
  rw [S.package.property]
  intro x
  apply funext
  rintro ⟨⟨m,n⟩,e⟩
  have hn : n ≤ i := Nat.le.intro (by rw [Nat.add_comm]; exact Finset.mem_antidiagonal.mp e)
  exact Gone.power (h n hn) (m+1) _ (S.id X) _

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff
