module

public import OAI.NumberTheory.Langlands.AG.Expansion
public import OAI.NumberTheory.Langlands.AG.ChowFlat
import OAI.NumberTheory.Langlands.AG.Integrate
public import OAI.NumberTheory.Langlands.AG.DSpace.DPull

/-!
# Flat expansion lemmas
-/

/-!
## Expansion of a flat orientation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k] [FlatBasic k]
  {X Y T : Space k} {u : X ⟶ Y} {f : X ⟶ T} {g : Y ⟶ T} {m n : ℕ}
  {K : Type*} [Field K] {φ : A T →+* K}
  {I : Type*} [Fintype I]

namespace Op.Expansion

private lemma iso_post (hg : BFlat g n) [IsIso u] (w : u ≫ g = f) :
    (flatOp f).post u w = flatOp g := by
  rw [← FlatBasic.flatOp_thenAs hg (BSmooth.iso u).flat w, flatOp_iso u]
  have h := (BEquiv.iso u).integral_one
  rw [integral_def, A.one_def, thenAs_unit _ (.iso _)] at h
  rw [← thenAs_post _ _ hg.rep (.iso _) (.id _) (Category.comp_id _) (Category.id_comp _), h]
  exact thenAs_unit _ hg.rep

variable [ProperCancel (Space k)]

lemma flat_iso {s : I → (T ⟶ X)} {e : ∀ i, s i ≫ f = 𝟙 T} {c}
    (h : Expansion φ (flatOp f) s e c)
    (hg : BFlat g n) (u : X ⟶ Y) [IsIso u] (w : u ≫ g = f) :
    Expansion φ (flatOp g) (fun i => s i ≫ u) (fun i => by rw [Category.assoc, w, e]) c := by
  rw [← iso_post hg w]
  exact h.post (.iso _) hg.rep w

lemma flat_unit [IsIso f] [Unique I] (s : I → (T ⟶ X)) (e : ∀ i, s i ≫ f = 𝟙 T)
    {c} (hc : ∀ i, c i = 1) :
    Expansion φ (flatOp f) s e c := by
  have h : Expansion φ (flatOp (𝟙 T)) (fun _ : I => 𝟙 T)
      (fun _ => Category.id_comp _) (fun _ => 1) := by
    rw [FlatBasic.flatOp_id]
    exact Expansion.one φ
  refine (h.flat_iso (BSmooth.iso f).flat (inv f) (IsIso.inv_hom_id f)).congr ?_
    (fun i => (hc i).symm)
  intro i
  rw [Category.id_comp, ← cancel_mono f, IsIso.inv_hom_id, e]

lemma flat_fiber (hg : BFlat g n) (hu : BFlat u m)
    {s : I → (T ⟶ X)} {e : ∀ i, s i ≫ f = 𝟙 T} {c}
    {y : T ⟶ Y} {ey : y ≫ g = 𝟙 T} {w : u ≫ g = f}
    {W : Space k} {j : W ⟶ X} {v : W ⟶ T} (P : IsPullback j v u y)
    {t : I → (T ⟶ W)} {d : ∀ i, t i ≫ v = 𝟙 T}
    (h : Expansion φ (flatOp v) t d c)
    (ht : ∀ i, t i ≫ j = s i) :
    Expansion φ ((point y ey).thenAs (flatOp u) w) s e c := by
  rw [← FlatBasic.flatOp_base hu P] at h
  exact fiber hu.rep hg.rep w ey P h ht

omit [ProperCancel (Space k)] in
lemma flat_tower {s : I → (T ⟶ Y)} {e : ∀ i, s i ≫ g = 𝟙 T} {c}
    (h : Expansion φ (flatOp g) s e c)
    (hg : BFlat g n) (hu : BFlat u m) (w : u ≫ g = f)
    {J : I → Type*} [∀ i, Fintype (J i)]
    {t : ∀ i, J i → (T ⟶ X)} {d : ∀ i j, t i j ≫ f = 𝟙 T} {b : ∀ i, J i → K}
    (ht : ∀ i, Expansion φ ((point (s i) (e i)).thenAs (flatOp u) w) (t i) (d i) (b i)) :
    Expansion φ (flatOp f) (fun j : Sigma J => t j.1 j.2) (fun _ => d ..)
      (fun j => c j.1 * b j.1 j.2) := by
  rw [← FlatBasic.flatOp_thenAs hg hu w]
  exact h.thenAs hg.rep hu.rep w ht

end Op.Expansion

end OAI.NumberTheory.Langlands.AG

end
end

/-!
## Expansion for relative products
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  [ProperCancel (Space k)] [FlatBasic k]
  {X Y Z T : Space k}
  {f : X ⟶ T} {g : Y ⟶ T} {h : Z ⟶ T} {u : Z ⟶ X} {v : Z ⟶ Y}
  {m n : ℕ} {I J : Type*} [Fintype I] [Fintype J]
  {K : Type*} [Field K] {φ : A T →+* K}

lemma Op.Expansion.flat_product (P : IsPullback u v f g) (w : u ≫ f = h)
    (hf : BFlat f m) (hg : BFlat g n)
    {s : I → (T ⟶ X)} {t : J → (T ⟶ Y)} {c d}
    {es : ∀ i, s i ≫ f = 𝟙 T} {et : ∀ j, t j ≫ g = 𝟙 T}
    {l : (Σ _ : I, J) → (T ⟶ Z)} {e : ∀ p, l p ≫ h = 𝟙 T}
    (hs : Expansion φ (flatOp f) s es c)
    (ht : Expansion φ (flatOp g) t et d)
    (ho : ∀ p, l p ≫ u = s p.1) (ho' : ∀ p, l p ≫ v = t p.2) :
    Expansion φ (flatOp h) l e (fun p => c p.1 * d p.2) := by
  have hu := hg.base P.flip
  refine hs.flat_tower hf hu w (t := fun i j => l ⟨i,j⟩)
    (d := fun _ _ => e _) (b := fun _ => d) ?_
  intro i
  obtain ⟨a,ha,hb⟩ := P.exists_lift (g ≫ s i) (𝟙 Y) (by simp [es])
  have Q : IsPullback a g u (s i) := by
    refine .of_right ?_ ha P.flip
    rw [hb,es]; exact .id_horiz _
  refine flat_fiber hf hu Q ht (fun j => P.hom_ext ?_ ?_)
  · rw [Category.assoc, ha, ← Category.assoc, et, Category.id_comp, ho]
  · rw [Category.assoc, hb, Category.comp_id, ho']

namespace DSpace

/-- A strict section of a dependent space. -/
structure Strict (D : DSpace T) where
  app {R} (x : T R) : D.obj x
  map {R S} (φ : R ⟶ S) (x : T R) :
    D.map φ rfl (app x) = app (T.map φ x)

def Strict.mapTo {D : DSpace T} (s : Strict D) : T ⟶ D.space where
  app x := ⟨x,s.app x⟩
  naturality φ x := congrArg (Sigma.mk _) (s.map φ x).symm

variable {ι : Type} {D : ι → DSpace T} {L : ι → Type}

def strictPi (s : ∀ i, L i → Strict (D i)) (l : ∀ i, L i) :
    Strict (pi D) where
  app x i := (s i (l i)).app x
  map φ x := funext fun i => (s i (l i)).map φ x

lemma strictPi_expansion [Fintype ι] [DecidableEq ι] [∀ i, Fintype (L i)]
    {s : ∀ i, L i → Strict (D i)} {c : ∀ i, L i → K}
    (hf : ∀ i, ∃ m, BFlat (D i).π m)
    (hs : ∀ i, Op.Expansion φ (flatOp (D i).π) (fun j => (s i j).mapTo)
      (fun _ => rfl) (c i)) :
    (∃ m, BFlat (pi D).π m) ∧
    Op.Expansion φ (flatOp (pi D).π) (fun l => (strictPi s l).mapTo)
      (fun _ => rfl) (fun l => ∏ i, c i (l i)) := by
  induction hn : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      have := pi_empty D
      exact ⟨⟨_,(BSmooth.iso _).flat⟩, Op.Expansion.flat_unit _ _ (by simp)⟩
    | inr hi =>
      obtain ⟨i⟩ := hi
      let κ := {j // j ≠ i}
      have lt : Fintype.card κ < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := i) (not_not_intro rfl)
      obtain ⟨⟨_,f⟩,g⟩ := ih _ lt (s := fun j => s j.1) (fun j => hf j.1) (fun j => hs j.1) rfl
      obtain ⟨_,a⟩ := hf i
      have P := pi_peel D i
      refine ⟨⟨_,(f.base P.flip).comp a⟩, ?_⟩
      let σ : (Σ _ : L i, ∀ j : κ, L j.1) ≃ (∀ i, L i) :=
        (Equiv.sigmaEquivProd _ _).trans (Equiv.piSplitAt i L).symm
      have ex : Op.Expansion φ (flatOp (pi D).π) (fun p => (strictPi s (σ p)).mapTo)
          (fun _ => rfl) (fun p => c i p.1 * ∏ j, c j.1 (p.2 j)) := by
        refine Op.Expansion.flat_product P rfl a f (hs i) g ?_ ?_
        · rintro p
          obtain ⟨l,rfl⟩ := σ.symm.surjective p
          rw [σ.apply_symm_apply]; rfl
        · rintro p
          obtain ⟨l,rfl⟩ := σ.symm.surjective p
          rw [σ.apply_symm_apply]; rfl
      refine ex.reindex σ (fun _ => rfl) ?_
      intro p
      obtain ⟨l,rfl⟩ := σ.symm.surjective p
      rw [σ.apply_symm_apply]
      exact (Fintype.prod_eq_mul_prod_subtype_ne (fun i => c i (l i)) i).symm

end DSpace

end OAI.NumberTheory.Langlands.AG

end
end
