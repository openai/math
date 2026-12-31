module

public import OAI.NumberTheory.Langlands.AG.SmoothModel

public import OAI.NumberTheory.Langlands.AG.Space.External
import OAI.NumberTheory.Langlands.AG.SheafBasic

/-!
# Morphisms preserving smooth models
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open Set _root_.CategoryTheory AG Space

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {X Y Z W : Space k}

/-- Preservation after arbitrary base change. -/
def Silken (f : X ⟶ Y) (d : ℕ) : Prop :=
  ∀ ⦃T U : Space k⦄ {p₁ : U ⟶ X} {p₂ : U ⟶ T} {g : T ⟶ Y},
    IsPullback p₁ p₂ f g → ∀ {n}, SmoothModel p T n → SmoothModel p U (n + d)

variable {p} {f : X ⟶ Y} {g : Z ⟶ Y} {d e : ℕ}

lemma Silken.base {u : W ⟶ X} {v : W ⟶ Z} (h : Silken p f d) (s : IsPullback u v f g) :
    Silken p v d :=
  fun _ _ _ _ _ t => h (t.paste_horiz s)

lemma Silken.comp {g : Y ⟶ Z} (hf : Silken p f d) (hg : Silken p g e) :
    Silken p (f ≫ g) (d + e) := by
  intro T U u v i s n h
  obtain ⟨_,_,_,t⟩ := obtain_pb g i
  obtain ⟨w, hw, rfl⟩ := t.exists_lift (u ≫ f) v (by rw [Category.assoc,s.w])
  rw [Nat.add_comm d, ← Nat.add_assoc]
  exact hf (s.of_bot hw.symm t) (hg t h)

lemma PerfectEquiv.silken [Zariski X] [Zariski Y] (h : PerfectEquiv p f) :
    Silken p f 0 := by
  intro T U u v i s n ht
  have := ht.1
  have : Zariski U := .of_isPullback s
  exact (h.base s).smoothModel_iff.mpr ht

lemma Silken.of_iso (f : X ⟶ Y) [IsIso f] : Silken p f 0 := by
  intro T U u v i s n ht
  have := ht.1
  have := s.isIso_snd_of_isIso
  have : Zariski U := .of_iso (asIso v).symm
  exact (PerfectEquiv.of_isIso p v).smoothModel_iff.mpr ht

lemma BSmooth.silken [ChowBM k] [Biv (Space k)] [Orientation k] [FlatBasic k]
    [SmoothModelAPI k] (h : BSmooth f d) : Silken p f d :=
  fun _ _ _ _ _ s _ ht => (h.base s).smoothModel ht

lemma Silken.outer {g : Z ⟶ W} (hf : Silken p f d) (hg : Silken p g e) :
    Silken p (prod.map f g) (d + e) :=
  (hf.base (prod.map_fst_pb ..)).comp (hg.base (prod.map_snd_pb ..))

lemma Silken.pi {ι : Type} [fi : Fintype ι] {X Y : ι → Space k} {r : ι → ℕ}
    {f : ∀ i, X i ⟶ Y i} (h : ∀ i, Silken p (f i) (r i)) :
    Silken p (Space.pi.map f) (∑ i, r i) := by
  classical
  induction ι, fi using wide.inductionF with
  | empty =>
    have := Space.pi.map_iso f isEmptyElim
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact Silken.of_iso _
  | step ι ih =>
    let i : ι := Classical.choice inferInstance
    rw [Fintype.sum_eq_add_sum_subtype_ne r i]
    exact ((h i).outer (ih i fun j => h j)).base (Space.pi.separate_pb ..)

end OAI.NumberTheory.Langlands.AG
