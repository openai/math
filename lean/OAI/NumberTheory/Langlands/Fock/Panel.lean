module

public import OAI.NumberTheory.Langlands.Fock.Bouquet

/-!
# Finite-support bouquets on a window

Extend inclusions by zero outside.
-/

namespace OAI.NumberTheory.Langlands.Fock

open scoped Ac

noncomputable section

variable {I J : Type} (P : I → Ac.{0}) (Q : J → Ac.{0}) (h : I → Prop) (k : J → Prop)

public abbrev panel := Ac.pi (fun i : Subtype h => P i)

/-- Insert if live, otherwise zero. -/
public def mark (i) : AF (P i) (panel P h) := by
  classical
  exact if a : h i then Bouquet.inAt (fun i : Subtype h => P i) ⟨i, a⟩ else blank _ _

namespace mark

variable {P h Q k}

public lemma on {i} (a : h i) :
     mark P h i = Bouquet.inAt (fun i : Subtype h => P i) ⟨i,a⟩ := by simp [mark,a]

public lemma live {i X} (n : ¬ IsZeroA (mark P h i X)) : h i := by
  by_contra c
  apply n
  rw [mark, dite_eq_right c]
  exact .zero _

public lemma out {i} (c : ¬ h i) (X : P i) : IsZeroA (mark P h i X) := by
  by_contra n; exact c (live n)

public lemma off {i : I} (j : Subtype h) (e : i ≠ j) (X : P i) :
    IsZeroA (mark P h i X j) := by
  by_cases a : h i
  · rw [on a]; exact Bouquet.off (fun k => e (congrArg Subtype.val k)) _
  · exact (Ac.eval _ j).map_isZero (out a X)

public def diag (i : Subtype h) (X) : IsoA (mark P h i X i) X := by
  rw [on i.property]
  exact (Bouquet.diag (fun i : Subtype h => P i) i).app X

public lemma apart {i j} (e : i ≠ j) {X Y}
    (f : Mor (mark P h i X) (mark P h j Y)) : f = 0 := by
  by_cases a : h i
  · by_cases b : h j
    · revert f
      rw [on a, on b]
      exact Bouquet.apart (fun k => e (congrArg Subtype.val k))
    · exact (out b Y).eq_to f
  · exact (out a X).eq_from f

public lemma full {i X Y} (f : Mor (mark P h i X) (mark P h i Y)) :
    ∃ g, (mark P h i).map g = f := by
  by_cases a : h i
  · revert f
    rw [on a]
    exact Bouquet.full _
  · exact ⟨0, by rw [AF.map_zero, (out a X).eq_from f]⟩

public lemma exact [∀ i, Abel (P i)] (i) : (mark P h i).Exact := by
  unfold mark
  split
  · exact Bouquet.exact _
  · exact blank_exact ..

variable [Finite (Subtype h)]

public lemma build {p : panel P h → Prop} (a : AddClosed p) (X : panel P h)
    (b : ∀ i : Subtype h, p (mark P h i (X i))) : p X :=
  Bouquet.build a X (fun i => by simpa only [on i.property] using b i)

variable [Finite (Subtype k)] [∀ i, Abel (P i)] [∀ j, Abel (Q j)] {C : Ac.{0}} [Abel C]

public lemma glue (F : ∀ i, AF (P i) C) (e : ∀ i, (F i).Exact)
    (pos : ∀ {i X}, ¬ IsZeroA (F i X) → h i) :
    ∃ G : AF (panel P h) C, G.Exact ∧ ∀ i, Nonempty (AI ((mark P h i).seq G) (F i)) := by
  obtain ⟨G,r,v⟩ := Bouquet.glue (fun i : Subtype h => F i) (fun _ => e _)
  refine ⟨G,r,fun i => ?_⟩
  by_cases a : h i
  · rw [on a]; exact v _
  · have z X : IsZeroA (F i X) := by by_contra n; exact a (pos n)
    exact ⟨⟨fun X => (G.map_isZero (out a X)).iso (z X), fun _ =>
      ((z _).eq_to _).trans ((z _).eq_to _).symm⟩⟩

public lemma glueBi (F : ∀ i j, BiAF (P i) (Q j) C) (e : ∀ i j, (F i j).Exact)
    (pos : ∀ {i j X Y}, ¬ IsZeroA (F i j X Y) → h i ∧ k j) :
    ∃ G : BiAF (panel P h) (panel Q k) C, G.Exact ∧ ∀ i j,
      Nonempty (BiAI (G.pre (mark P h i) (mark Q k j)) (F i j)) := by
  obtain ⟨G,r,v⟩ := Bouquet.glueBi (fun (i : Subtype h) (j : Subtype k) => F i j)
    (fun _ _ => e _ _)
  refine ⟨G,r,fun i j => ?_⟩
  by_cases a : h i ∧ k j
  · rw [on a.1, on a.2]; exact v _ _
  · have z X Y : IsZeroA (F i j X Y) := by by_contra n; exact a (pos n)
    have l X Y : IsZeroA (G (mark P h i X) (mark Q k j Y)) := by
      by_cases b : h i
      · exact (G.left _).map_isZero (out (fun c => a ⟨b,c⟩) Y)
      · exact (G.right _).map_isZero (out b X)
    exact ⟨⟨fun X Y => (l X Y).iso (z X Y), fun _ _ =>
      ((z _ _).eq_to _).trans ((z _ _).eq_to _).symm⟩⟩

end mark
end
end OAI.NumberTheory.Langlands.Fock
