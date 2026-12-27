module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Cable.Box
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd

/-!
# Descent calculus for pins with a spectator

The pattern: a pin maps a double-high object to a prefix cut.
Under extension by spectator axes, we have

* On high objects: comparison of (smaller zone tensor spectator) with (larger zone).
* On prefix cuts: unit comparison of (smaller zone tensor spectator)
  with (extension of smaller zone).
* On prefix cuts: comparison of (extension of smaller zone) with (larger zone).

The condition is that these arrows make the diagram commute.

Here we give descent lemmas for that pattern in abstract categories,
for reuse at several levels of the spectator proof.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Exterior

open CategoryTheory SharedCat Cable

section Twine
variable {C : Type*} [Category* C] [Preadditive C]
variable {A B M N A' B' M' N' : C}
variable {a : A ⟶ M} {b : B ⟶ M} {a' : A' ⟶ M'} {b' : B' ⟶ M'}
variable {p : M ⟶ N} {q : M' ⟶ N'}
variable (t : Twine a b p) (v : Twine a' b' q)
include t v

private lemma twineDesc (f : A ⟶ A') (g : B ⟶ B') (h : M ⟶ M')
    (hf : a ≫ h = f ≫ a') (hg : b ≫ h = g ≫ b') :
    ∃ k, p ≫ k = h ≫ q :=
  ⟨_,t.desc_eq _ (by rw [← Category.assoc,hf,Category.assoc,v.left,Limits.comp_zero])
    (by rw [← Category.assoc,hg,Category.assoc,v.right,Limits.comp_zero])⟩


lemma twineIso (f : A ≅ A') (g : B ≅ B') (h : M ≅ M')
    (hf : a ≫ h.hom = f.hom ≫ a') (hg : b ≫ h.hom = g.hom ≫ b') :
    ∃ k : N ≅ N', p ≫ k.hom = h.hom ≫ q := by
  obtain ⟨k,hk⟩ := twineDesc t v _ _ _ hf hg
  obtain ⟨l,hl⟩ := twineDesc v t f.inv g.inv h.inv
    (by rw [Iso.eq_inv_comp, ← Category.assoc, ← hf, Category.assoc, Iso.hom_inv_id,Category.comp_id])
    (by rw [Iso.eq_inv_comp, ← Category.assoc, ← hg, Category.assoc, Iso.hom_inv_id,Category.comp_id])
  have := t.epi; have := v.epi
  refine ⟨⟨k,l,?_,?_⟩,hk⟩
  · rw [← cancel_epi p, ← Category.assoc,hk,Category.assoc,hl,
      Iso.hom_inv_id_assoc,Category.comp_id]
  · rw [← cancel_epi q, ← Category.assoc,hl,Category.assoc,hk,
      Iso.inv_hom_id_assoc,Category.comp_id]

end Twine

variable {P Q R : Type*} [Category* P] [Category* Q] [Category* R]
    [Preadditive P] [Preadditive Q] [Preadditive R]

variable {a A : P} {b : Q} {c C E : R}

/-- Commutativity of a spectator-pin diagram. -/
def Tacks (μ : BiAdd P Q R) (p : a ⟶ A) (q : c ⟶ C)
    (k : μ.obj a b ⟶ c)
    (u : μ.obj A b ⟶ E)
    (f : E ⟶ C) : Prop :=
  μ.map p (𝟙 b) ≫ u ≫ f = k ≫ q


namespace Tacks

variable {μ : BiAdd P Q R}
variable {p : a ⟶ A} {q : c ⟶ C}
variable {k : μ.obj a b ⟶ c} {u : μ.obj A b ⟶ E}
variable {f : E ⟶ C} (hf : Tacks μ p q k u f)

lemma exists_iso {x y : P} {x' y' : R}
    {s : x ⟶ a} {t : y ⟶ a} {s' : x' ⟶ c} {t' : y' ⟶ c}
    (ht : Twine s t p) (ht' : Twine s' t' q)
    (i : μ.obj x b ≅ x') (j : μ.obj y b ≅ y') (k : μ.obj a b ≅ c)
    (u : μ.obj A b ≅ E)
    (hi : μ.map s (𝟙 b) ≫ k.hom = i.hom ≫ s')
    (hj : μ.map t (𝟙 b) ≫ k.hom = j.hom ≫ t') :
    ∃ f : E ≅ C, Tacks μ p q k.hom u.hom f.hom := by
  obtain ⟨g,e⟩ := twineIso (ht.map (μ.right b)) ht' i j k hi hj
  refine ⟨u.symm ≪≫ g, ?_⟩
  rw [Tacks, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
  exact e

include hf

@[reassoc]
lemma square :
    μ.map p (𝟙 b) ≫ u ≫ f = k ≫ q := hf


omit hf in
lemma tensorSplit (μ : BiAdd P Q R) (p : a ⟶ A) [h : IsSplitEpi p] (b : Q) :
    IsSplitEpi (μ.map p (𝟙 b)) := by
  obtain ⟨⟨s⟩⟩ := h
  exact ⟨⟨s.map (μ.right b)⟩⟩

lemma unique [IsSplitEpi p] [Epi u] {g} (hg : Tacks μ p q k u g) : f = g :=
  have := tensorSplit μ p b
  (cancel_epi u).mp ((cancel_epi (μ.map p (𝟙 b))).mp (hf.square.trans hg.square.symm))

lemma comm [IsSplitEpi p] [Epi u] {a' A' : P} {b' : Q} {c' C' E' : R}
    {p' : a' ⟶ A'} {q' : c' ⟶ C'}
    {k' : μ.obj a' b' ⟶ c'} {u' : μ.obj A' b' ⟶ E'}
    {f' : E' ⟶ C'} (hf' : Tacks μ p' q' k' u' f')
    {x : a ⟶ a'} {y : b ⟶ b'} {z : c ⟶ c'}
    {X : A ⟶ A'} {Z : C ⟶ C'} {e : E ⟶ E'}
    (hx : p ≫ X = x ≫ p') (hz : q ≫ Z = z ≫ q')
    (hk : μ.map x y ≫ k' = k ≫ z)
    (hu : μ.map X y ≫ u' = u ≫ e) :
    f ≫ Z = e ≫ f' := by
  have := tensorSplit μ p b
  rw [← cancel_epi u, ← cancel_epi (μ.map p (𝟙 b)), hf.square_assoc,hz]

  rw [← Category.assoc, ← hk, Category.assoc, ← hf'.square,
    ← Category.assoc u, ← hu, Category.assoc (μ.map X y),
    μ.comp_map_assoc, μ.comp_map_assoc p, Category.comp_id, Category.id_comp, hx]

variable {P' Q' R' : Type*} [Category* P'] [Category* Q'] [Category* R']
  [Preadditive P'] [Preadditive Q'] [Preadditive R']

lemma push {ν : BiAdd P' Q' R'}
    {F : P ⥤ P'} {G : Q ⥤ Q'} {H : R ⥤ R'}
    (v : μ.Compare ν F G H)
    {k' : ν.obj (F.obj a) (G.obj b) ⟶ H.obj c}
    {u' : ν.obj (F.obj A) (G.obj b) ⟶ H.obj E}
    (hk : (v.app a b).hom ≫ H.map k = k')
    (hu : (v.app A b).hom ≫ H.map u = u') :
    Tacks ν (F.map p) (H.map q) k' u' (H.map f) := by
  rw [Tacks, ← hk, ← hu, Category.assoc, Category.assoc (v.app a b).hom]
  rw [← CategoryTheory.Functor.map_id G, v.naturality_assoc,
      ← H.map_comp, ← H.map_comp, ← H.map_comp, hf.square]


lemma trans
    [IsSplitEpi p] [IsSplitEpi u]
    {d : P'} {D : Q'} {z Z E' E₀ E'' : R'}
    {ν : BiAdd Q P' Q'} {η : BiAdd R P' R'} {σ : BiAdd P Q' R'}
    (asr : μ.Assoc ν η σ)
    {r : z ⟶ Z}
    {l : η.obj c d ⟶ z} {s : σ.obj a D ⟶ z}
    {v : η.obj C d ⟶ E'} {w : σ.obj A D ⟶ E''}
    {g : E' ⟶ Z} {h : E'' ⟶ Z}
    (hg : Tacks η q r l v g) (hh : Tacks σ p r s w h)
    {j : η.obj E d ⟶ E₀} [Epi j]
    {y : E₀ ⟶ E'} {e : E₀ ⟶ E''} {t : ν.obj b d ⟶ D}
    (hk : η.map k (𝟙 d) ≫ l = (asr.app a b d).hom ≫ σ.map (𝟙 a) t ≫ s)
    (hu : η.map u (𝟙 d) ≫ j ≫ e = (asr.app A b d).hom ≫ σ.map (𝟙 A) t ≫ w)
    (hy : η.map f (𝟙 d) ≫ v = j ≫ y) : y ≫ g = e ≫ h := by
  have := tensorSplit η u d
  have := tensorSplit μ p b
  have := tensorSplit η (μ.map p (𝟙 b)) d
  rw [← cancel_epi j, ← cancel_epi (η.map u (𝟙 d))]
  have en : η.map u (𝟙 d) ≫ j ≫ e ≫ h =
      (asr.app A b d).hom ≫ σ.map (𝟙 A) t ≫ w ≫ h := by
    simpa using congrArg (· ≫ h) hu
  rw [en, ← Category.assoc j, ← hy, Category.assoc, η.comp_map_assoc,
    Category.id_comp]
  rw [← cancel_epi (η.map (μ.map p (𝟙 b)) (𝟙 d)), asr.naturality_assoc,
    η.comp_map_assoc, hf.square, η.map_comp, Category.assoc, hg.square,
    ← Category.assoc, hk]
  simp only [Category.assoc, ν.map_id, ← hh.square, σ.comp_map_assoc,
    Category.comp_id,Category.id_comp]

end Tacks
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Exterior
