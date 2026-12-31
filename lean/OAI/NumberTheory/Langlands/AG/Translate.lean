module

public import OAI.NumberTheory.Langlands.AG.ProjSpaceBasic
public import OAI.NumberTheory.Langlands.AG.AffSpace.Basic
public import OAI.NumberTheory.Langlands.AG.OpenDefs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.AG.ProjSpaceOpen
import OAI.NumberTheory.Langlands.AG.Geom
import OAI.NumberTheory.Langlands.AG.Smooth
import OAI.NumberTheory.Langlands.AG.AffSpace.Geometry

/-! # Moving an affine chart to meet a prescribed projective point -/

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG

open Space AffSpace

variable {k : Type} [CommRing k] {X V : Space k} {ι κ : Type}

set_option backward.isDefEq.respectTransparency.types false in
def trans (e : κ ≃ ι)
    (v : X ⟶ AffSpace X ι) (w : X ⟶ AffSpace X κ) :
    AffSpace X ι ⟶ AffSpace X κ where
  app x := (x.1, fun i => x.2 (e i) - (v.app x.1).2 (e i) + (w.app x.1).2 i)
  naturality φ x := by
    refine Prod.ext rfl (funext fun i => ?_)
    simp only [fst_map, v.naturality, w.naturality, snd_map, map_add, map_sub]

set_option backward.isDefEq.respectTransparency.types false in
lemma trans_inv (e : κ ≃ ι) (v : X ⟶ AffSpace X ι) (w : X ⟶ AffSpace X κ) :
    trans e v w ≫ trans e.symm w v = 𝟙 _ := by
  ext A x
  apply Prod.ext
  · rfl
  · funext i
    simp [trans]

public lemma AffSpace.translate (e : κ ≃ ι)
    {v : X ⟶ AffSpace X ι} {w : X ⟶ AffSpace X κ}
    (hv : v ≫ π X ι = 𝟙 _) (hw : w ≫ π X κ = 𝟙 _) :
    ∃ r : AffSpace X ι ⟶ AffSpace X κ, IsIso r ∧ r ≫ π X κ = π X ι ∧ v ≫ r = w := by
  refine ⟨_,⟨_,trans_inv e v w,trans_inv e.symm w v⟩,rfl,?_⟩
  ext A x
  apply Prod.ext
  · exact congrArg (fun g => g.app x) (hv.trans hw.symm)
  · have : (v.app x).1 = x := congrArg (fun g => g.app x) hv
    simp [trans,this]

variable {K : Type} [Field K] [IsAlgClosed K] [Algebra k K]


public lemma ProjSpace.translate [Finite ι] {d : ℕ} (hd : Nat.card ι = d + 1)
    {v : V ⟶ AffSpace (Spec (CommAlgCat.of k K)) (Fin d)}
    (hv : OpenImm v) (hne : Nonempty V.Pt)
    {w : Spec (CommAlgCat.of k K) ⟶ ProjSpace (Spec (CommAlgCat.of k K)) ι}
    (hw : w ≫ ProjSpace.π _ ι = 𝟙 _) :
    ∃ j : V ⟶ ProjSpace (Spec (CommAlgCat.of k K)) ι, OpenImm j ∧
      j ≫ ProjSpace.π _ ι = v ≫ AffSpace.π _ _ ∧ ∃ z, z ≫ j = w := by
  classical
  let S := Spec (CommAlgCat.of k K)
  let t := v ≫ AffSpace.π S _
  have ht : LocallyFiniteType t := (hv.locally _).comp
    (smooth_π ..).locallyFinitePresentation.locallyFiniteType
  let s : S.Pt := ptMap t hne.some
  obtain ⟨z,hz⟩ := ht.exists_lift_geom (𝟙 S) s (by rw [ptMap_id]; exact ⟨_,rfl⟩)
  have : Subsingleton S.Pt := (ptSpec _).injective.subsingleton
  obtain ⟨i,hi⟩ := ProjSpace.cover_chart S (ptMap w s)
  obtain ⟨a,ha⟩ := (ProjSpace.openImm_chart S i).exists_lift w (by
    rintro _ ⟨p,rfl⟩; rwa [Subsingleton.elim p s])
  let := Fintype.ofFinite ι
  let e : {j // j ≠ i} ≃ Fin d := Fintype.equivOfCardEq (by
    rw [Nat.card_eq_fintype_card] at hd
    simp [hd])
  have h₁ : (z ≫ v) ≫ AffSpace.π _ _ = 𝟙 _ := (Category.assoc ..).trans hz
  have h₂ : a ≫ AffSpace.π _ _ = 𝟙 _ := by
    rw [← ProjSpace.chart_π, ← Category.assoc, ha, hw]
  obtain ⟨r,hr,e₁,e₂⟩ := AffSpace.translate e h₁ h₂
  refine ⟨_, (hv.comp (OpenImm.of_isIso r)).comp (ProjSpace.openImm_chart S i), ?_, z, ?_⟩
  · rw [Category.assoc, ProjSpace.chart_π, Category.assoc, e₁]
  · rw [← Category.assoc, ← Category.assoc, e₂, ha]

end OAI.NumberTheory.Langlands.AG
