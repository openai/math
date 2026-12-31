module

public import OAI.NumberTheory.Langlands.AG.GD.Stellar
public import OAI.AlgebraicGeometry.Langlands.CFF.Song.SongWeak

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.CFF.Song
open NumberTheory.Langlands.AG Space CategoryTheory

variable {k : Type} [Field k] [IsAlgClosed k] {D : FunctionField k} {X : Space k} {G : GD X}

lemma stellar_pos (x : Song D G) {L : EPicR G} (h : G.Stellar L)
    (K : Type) [Field K] [Algebra k K] [IsAlgClosed K]
    (φ : D.Gen ⟶ CommAlgCat.of k K)
    (moves : ∀ (y : X (baseAlg k)), ¬∃ a,
      G.Edge a (X.map φ x.gen) (X.map (fromBase _) y)) :
    0 < x.degreeR L := by
  obtain ⟨w⟩ := (inferInstance : Nonempty D.Places)
  let y := X.map (D.locRes w) (x.loc w)
  obtain ⟨U,⟨n,p,l,e,M,rfl,s,hs,rfl⟩,gen,miss⟩ := h.separates K _ y (moves y)
  dsimp only [y] at miss
  rw [point_map] at miss
  rw [point_map,Subsingleton.elim (primeMap φ ⊥) ⊥] at gen
  have pos : 0 < x.degreeR (n • L) := by
    rw [e]
    exact x.section_degree_pos M s hs gen w _ miss
  rw [map_nsmul,nsmul_eq_mul] at pos
  exact pos_of_mul_pos_right pos (Nat.cast_nonneg _)

end OAI.AlgebraicGeometry.Langlands.CFF.Song
