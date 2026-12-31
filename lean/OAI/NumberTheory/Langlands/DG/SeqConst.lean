module

public import OAI.NumberTheory.Langlands.DG.SeqGo

/-!
# Constant sequences and towers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

open CategoryTheory

variable {D : DGCat}

namespace seq

variable {X Y : Diag seq D}

/-- The constant sequence. -/
abbrev const (A : D.Obj) : Diag seq D := mk (fun _ => A) (fun _ => 𝟙 A)

lemma const_step (A : D.Obj) (i) : (const A).step i = 𝟙 A :=
  mk_step _ _ _

lemma isConst_const (A : D.Obj) : IsConst (const A) := by
  intro i
  rw [const_step]
  infer_instance

lemma IsConst.iso (hx : IsConst X) (e : X ≅ Y) : IsConst Y := by
  intro i
  have := hx i
  exact IsIso.of_isIso_fac_left (naturality e.hom i).symm

lemma from_const (X : Diag seq D) :
    ∃ f : const (X.ob 0) ⟶ X, ∀ i : ℕ, atV f i = X.go (Nat.zero_le i) :=
  full _ _ _ fun i => by rw [const_step, Category.id_comp, X.go_step]

lemma IsConst.iso_const (hx : IsConst X) : Nonempty (X ≅ const (X.ob 0)) := by
  obtain ⟨f,hf⟩ := from_const X
  have : IsIso f := isIso fun i => by rw [hf]; exact hx.go _
  exact ⟨(asIso f).symm⟩

lemma to_const (X : Diag seq D) (A : D.Obj) (a : ∀ i, X.ob i ⟶ A)
    (ha : ∀ i, X.step i ≫ a (i+1) = a i) :
    ∃ f : X ⟶ const A, ∀ i, atV f i = a i :=
  full X (const A) a (fun i => by rw [ha,const_step,Category.comp_id])

lemma isNull_iff : IsNull X ↔ ∀ (A : D.Obj), ∀ f : X ⟶ const A, f = 0 := by
  refine ⟨fun h A => h _ (isConst_const A), fun h Y hy f => ?_⟩
  obtain ⟨e⟩ := hy.iso_const
  rw [← Category.comp_id f, ← e.hom_inv_id, ← Category.assoc, h _ (f ≫ e.hom), Limits.zero_comp]

end seq

namespace twr

variable {X Y : Diag twr D}

/-- The constant tower. -/
abbrev const (A : D.Obj) : Diag twr D := mk (fun _ => A) (fun _ => 𝟙 A)

lemma const_back (A : D.Obj) (i) : (const A).back i = 𝟙 A :=
  mk_back _ _ _

lemma isConst_const (A : D.Obj) : IsConst (const A) := by
  intro i
  rw [const_back]
  infer_instance

lemma IsConst.iso (hx : IsConst X) (e : X ≅ Y) : IsConst Y := by
  intro i
  have := hx i
  exact IsIso.of_isIso_fac_left (naturality e.hom i).symm

lemma to_const (X : Diag twr D) :
    ∃ f : X ⟶ const (X.ob 0), ∀ i : ℕ, atV f i = X.down (Nat.zero_le i) :=
  full _ _ _ fun i => by rw [const_back, Category.comp_id, X.back_down]

lemma IsConst.iso_const (hx : IsConst X) : Nonempty (X ≅ const (X.ob 0)) := by
  obtain ⟨f,hf⟩ := to_const X
  have : IsIso f := isIso fun i => by rw [hf]; exact hx.down _
  exact ⟨asIso f⟩

lemma from_const (X : Diag twr D) (A : D.Obj) (a : ∀ i, A ⟶ X.ob i)
    (ha : ∀ i, a (i+1) ≫ X.back i = a i) :
    ∃ f : const A ⟶ X, ∀ i, atV f i = a i :=
  full (const A) X a (fun i => by rw [ha,const_back,Category.id_comp])

lemma isNull_iff : IsNull X ↔ ∀ (A : D.Obj), ∀ f : const A ⟶ X, f = 0 := by
  refine ⟨fun h A => h _ (isConst_const A), fun h Y hy f => ?_⟩
  obtain ⟨e⟩ := hy.iso_const
  rw [← Category.id_comp f, ← e.hom_inv_id, Category.assoc, h _ (e.inv ≫ f), Limits.comp_zero]

end twr

end OAI.NumberTheory.Langlands.DG
