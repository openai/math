module

public import OAI.NumberTheory.Langlands.AG.GrassBasic
import OAI.NumberTheory.Langlands.AG.Grass.Pullback
import OAI.NumberTheory.Langlands.AG.Limits

/-! # Grassmannian towers -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory

variable {k : Type} [CommRing k]

/-- A tower of ordinary Grassmannians of total relative dimension n. -/
inductive GrassTower : {X Y : Space k} → (X ⟶ Y) → ℕ → Prop
  | iso {X Y} (f : X ⟶ Y) (h : IsIso f) : GrassTower f 0
  | grass {X} {M : QC X} {n r} (h : M.HasRank n) (le : r ≤ n) :
      GrassTower (Grass.π M r) (r * (n-r))
  | comp {X Y Z} {f : X ⟶ Y} {g : Y ⟶ Z} {n m}
      (hf : GrassTower f n) (hg : GrassTower g m) :
      GrassTower (f ≫ g) (n+m)

namespace GrassTower

variable {X Y Z : Space k} {f : X ⟶ Y} {n : ℕ}

lemma pre (hf : GrassTower f n) (i : Z ⟶ X) [IsIso i] : GrassTower (i ≫ f) n := by
  simpa only [zero_add] using (iso i inferInstance).comp hf

lemma pull (hf : GrassTower f n) {P : Space k} {x : P ⟶ X} {f' : P ⟶ Z} {y : Z ⟶ Y}
    (h : IsPullback x f' f y) : GrassTower f' n := by
  induction hf generalizing Z P with
  | iso _ hi => exact .iso _ (h.isIso_snd_of_isIso hi)
  | grass hM hr =>
    rw [← h.isoIsPullback_hom_snd _ _ (Grass.isPullback y _ _)]
    exact (grass (hM.pull y) hr).pre _
  | @comp _ _ _ a b _ _ _ _ ih jh =>
    have ha := Space.pb.isPullback a (Space.pb.fst b y)
    have hb := Space.pb.isPullback b y
    rw [← h.isoIsPullback_hom_snd _ _ (ha.paste_vert hb)]
    exact ((ih ha).comp (jh hb)).pre _

end GrassTower
end OAI.NumberTheory.Langlands.AG
