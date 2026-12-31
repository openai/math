module

public import OAI.NumberTheory.Langlands.AG.QC.Spec
public import OAI.NumberTheory.Langlands.AG.SchemeDefs
public import OAI.NumberTheory.Langlands.AG.Bund
import OAI.NumberTheory.Langlands.AG.QC.Image
import OAI.NumberTheory.Langlands.AG.QC.HomObj
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.FiniteProjective.DualBasis

/-!
# Factorability by zeros on an affine base
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {A B : CommAlgCat.{0} k}

namespace QC

private def bill (M : Bund X) (s : M.obj.Sec) : QIdeal X :=
  imageIdeal (M := homObj M (unit X)) {
    app x l := happ l (s.eval x)
    app_add _ _ _ := rfl
    app_smul _ _ _ := rfl
    naturality φ h v := by rw [← s.naturality φ h]; exact happ_map ..
  }

private lemma bill_zero (M : Bund X) (s : M.obj.Sec) (x : X A) :
    (bill M s).zeros.mem x ↔ s.eval x = 0 := by
  rw [QIdeal.mem_zeros,← le_bot_iff]
  constructor
  · intro h
    obtain ⟨n,v,d,r⟩ := (M.2 x).exists_dual_basis
    rw [← r (s.eval x)]
    exact Finset.sum_eq_zero fun i _ => by
      rw [show d i (s.eval x) = 0 from h ⟨d i,rfl⟩,zero_smul]
  · rintro h _ ⟨l,rfl⟩
    let f : _ →ₗ[A] (unit X).obj x := l
    exact show f (s.eval x) = 0 by rw [h,map_zero]


set_option backward.isDefEq.respectTransparency.types false in
lemma Sec.factor {M N : QC X} (ha : IsAffine X) (m : M.IsBundle) (n : N.IsBundle)
    (s : M.Sec) (t : N.Sec) (h : ∀ ⦃B⦄ (x : X B), s.eval x = 0 → t.eval x = 0) :
    ∃ f : M ⟶ N, s.map f = t := by
  obtain ⟨A,⟨e⟩⟩ := ha
  have le : bill ⟨_,n⟩ t ≤ bill ⟨_,m⟩ s :=
    QIdeal.zeros_le_iff.mp fun _ x hz => (bill_zero ..).mpr (h x ((bill_zero ..).mp hz))
  let x := e.hom.app (𝟙 A)
  obtain ⟨a,v,d,r⟩ := (n x).exists_dual_basis
  have ex i : ∃ u : M.obj x →ₗ[A] A, u (s.eval x) = d i (t.eval x) :=
    le x ⟨d i,rfl⟩
  choose u hu using ex
  let f : (QC.pull e.hom).obj M ⟶ (QC.pull e.hom).obj N :=
    specHom (∑ i, (u i).smulRight (v i))
  have ef : (s.pull e.hom).map f = t.pull e.hom := by
    apply spec_sec_ext
    change f.app _ (s.eval x) = t.eval x
    unfold f
    rw [specHom_app]
    change (∑ i, (u i).smulRight (v i)) (s.eval x) = t.eval x
    simp only [LinearMap.sum_apply,LinearMap.smulRight_apply,hu,r]
  suffices ∃ f' : _ ⟶ _, (s.pull (e.inv ≫ e.hom)).map f' = t.pull (e.inv ≫ e.hom) by
    rw [e.inv_hom_id] at this
    exact this
  exact ⟨(QC.pull e.inv).map f, congrArg (·.pull e.inv) ef⟩

end OAI.NumberTheory.Langlands.AG.QC
