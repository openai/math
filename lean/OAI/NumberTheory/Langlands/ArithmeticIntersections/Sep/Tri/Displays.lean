module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.ExistDefs

/-!
# Reindexing by displays
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

namespace Tri

variable {F R B C R' B' C' R'' B'' C'' : Type}

/-- Display as specified arrays, possibly reindexed. -/
structure Displays (X : Tri F R B C) (Y : Tri F R' B' C')
    (r : R ≃ R') (b : B ≃ B') (c : C ≃ C') : Prop where
  mat (i j k) : Y.mat (r i, b j) (c k) = X.mat (i,j) k
  score (k) : Y.score (c k) = X.score k

namespace Displays

variable {X : Tri F R B C} {Y : Tri F R' B' C'}
  {r : R ≃ R'} {b : B ≃ B'} {c : C ≃ C'}

lemma eq (h : X.Displays Y r b c) : Y = X.reindex r b c := by
  apply Tri.ext
  · ext ⟨i,j⟩ k
    simpa [Tri.reindex] using h.mat (r.symm i) (b.symm j) (c.symm k)
  · funext k; simpa [Tri.reindex] using h.score (c.symm k)

lemma reindex : X.Displays (X.reindex r b c) r b c :=
  ⟨by simp [Tri.reindex], by simp [Tri.reindex]⟩

lemma refl : X.Displays X (.refl _) (.refl _) (.refl _) :=
  ⟨fun _ _ _ => rfl, fun _ => rfl⟩

lemma symm (h : X.Displays Y r b c) : Y.Displays X r.symm b.symm c.symm := by
  rw [h.eq]; exact ⟨fun _ _ _ => rfl, fun _ => rfl⟩

lemma trans {Z : Tri F R'' B'' C''} {r' b' c'}
    (h : X.Displays Y r b c) (k : Y.Displays Z r' b' c') :
    X.Displays Z (r.trans r') (b.trans b') (c.trans c') :=
  ⟨fun _ _ _ => (k.mat ..).trans (h.mat ..), fun _ => (k.score _).trans (h.score _)⟩

lemma bump (h : X.Displays Y r b c) {f g} (fg : ∀ j, g (c j) = f j) :
    (X.bump f).Displays (Y.bump g) r b c :=
  ⟨h.mat, fun _ => congrArg₂ (· + ·) (h.score _) (fg _)⟩

lemma shift (h : X.Displays Y r b c) (d) :
    (X.shift d).Displays (Y.shift d) r b c := h.bump (fun _ => rfl)

variable {R₂ R₃ C₂ C₃ : Type}

lemma cat {X' : Tri F R B C₂} {Y' : Tri F R' B' C₃} {c'}
    (h : X.Displays Y r b c) (k : X'.Displays Y' r b c') :
    (X.cat X').Displays (Y.cat Y') r b (c.sumCongr c') := by
  constructor
  · rintro i j (l|l)
    · exact h.mat ..
    · exact k.mat ..
  · rintro (l|l)
    · exact h.score _
    · exact k.score _

variable [CommSemiring F]

lemma base :
    (Tri.base F R B).Displays (.base F R' B') r b (r.prodCongr b) := by
  constructor
  · classical
    rintro i j ⟨a,d⟩
    simp [Tri.base]
  · exact fun _ => rfl

lemma row [Fintype R] [Fintype R'] (h : X.Displays Y r b c)
    {M : Matrix R₂ R F} {N : Matrix R₃ R' F} {r' : R₂ ≃ R₃}
    (mn : ∀ i j, N (r' i) (r j) = M i j) :
    (X.row M).Displays (Y.row N) r' b c := by
  refine ⟨fun i j k => ?_,h.score⟩
  simp only [Tri.row, Matrix.of_apply]
  rw [← r.sum_comp]
  simp [mn, h.mat]

lemma pair {X' : Tri F R₂ B C₂} {Y' : Tri F R₃ B' C₃} {r' c'}
    (h : X.Displays Y r b c) (k : X'.Displays Y' r' b c') :
    (X.pair X').Displays (Y.pair Y') (r.sumCongr r') b (c.sumCongr c') := by
  constructor
  · rintro (i|i) j (l|l)
    · exact h.mat ..
    · rfl
    · rfl
    · exact k.mat ..
  · rintro (l|l)
    · exact h.score _
    · exact k.score _

lemma prod {B₂ B₃ : Type} {X' : Tri F R₂ B₂ C₂} {Y' : Tri F R₃ B₃ C₃} {r' b' c'}
    (h : X.Displays Y r b c) (k : X'.Displays Y' r' b' c') :
    (X.prod X').Displays (Y.prod Y') (r.prodCongr r') (b.prodCongr b') (c.prodCongr c') := by
  constructor
  · rintro ⟨_,_⟩ ⟨_,_⟩ ⟨_,_⟩
    exact congrArg₂ (· * ·) (h.mat ..) (k.mat ..)
  · exact fun _ => congrArg₂ _ (h.score _) (k.score _)

lemma pow (h : X.Displays Y r b c) (I : Type) [Fintype I] :
    (X.pow I).Displays (Y.pow I) (Equiv.arrowCongr (.refl I) r)
      (Equiv.arrowCongr (.refl I) b) (Equiv.arrowCongr (.refl I) c) :=
  ⟨fun _ _ _ => Finset.prod_congr rfl (fun _ _ => h.mat ..),
   fun _ => Finset.sum_congr rfl (fun _ _ => h.score _)⟩

end Displays
end Tri
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep
