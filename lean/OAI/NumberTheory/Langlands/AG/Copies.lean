module

public import OAI.NumberTheory.Langlands.AG.Dots
public import OAI.NumberTheory.Langlands.AG.ColoringTint
import OAI.NumberTheory.Langlands.AG.BranchBasic

/-!
# Multi-color palette as unit palette of discrete copies
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.palette

open Set _root_.CategoryTheory AG Space

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k}
  {X Z : Space k} {f : Z ⟶ X} {α : Type}

abbrev copies (f : Z ⟶ X) (α : Type) : Z ×ₛ dots k α ⟶ X := prod.fst ≫ f

def leaf (Z : Space k) (i : α) : Z ⟶ Z ×ₛ dots k α where
  app z := (z,dots.spot _ i)
  naturality _ _ := Prod.ext rfl (dots.spot_map ..).symm

lemma leaf_copies (f : Z ⟶ X) (i : α) :
    leaf Z i ≫ copies f α = f := rfl

variable [Finite α]

lemma branch_copies (h : Branch f) (α : Type) [Finite α] :
    Branch (copies f α) :=
  ((dots.branch k α).base (prod.isPullback ..).flip).comp h

lemma exists_assemble (cf : Colorable f) (α : Type) [Finite α] :
    ∃ a : palette (copies f α) Unit ⟶ palette f α,
    a ≫ proj f α = proj (copies f α) Unit ∧
    ∀ {A : CommAlgCat.{0} k}, IsField A → ∀ x (z : Z A) i,
      Picked (a.app x) z i ↔ Picked x ((leaf Z i).app z) () := by
  apply exists_mix cf _ (leaf Z) (leaf_copies f) (fun _ => 𝟙 _) (fun _ => rfl)
  intro A hA x z z' i j h h'
  have e := (h.unique hA h').1
  let := hA.toField
  have hh := congrArg (fun v => dots.hue v.2 ⊥) e
  exact ⟨congrArg Prod.fst e, (dots.hue_spot ..).symm.trans (hh.trans (dots.hue_spot ..))⟩

lemma exists_spread (cf : Colorable (copies f α)) :
    ∃ b : palette f α ⟶ palette (copies f α) Unit,
    b ≫ proj (copies f α) Unit = proj f α ∧
    ∀ {A : CommAlgCat.{0} k}, IsField A → ∀ x (z : Z A) i,
      Picked (b.app x) ((leaf Z i).app z) () ↔ Picked x z i := by
  classical
  let yes (i : Option α) (j : α) := if i = some j then some () else none
  have ok {A : CommAlgCat.{0} k} (hA : IsField A) p (x : palette f α A) z e i :
      yes (tint x z e p) i = some () ↔ Picked x z i := by simp [yes,picked_tint hA p e]
  refine Exists.elim (exists_paint cf (proj f α)
    (fun x z e p => yes (tint x z.1 e p) (dots.hue z.2 p)) ?_ ?_ ?_) ?_
  · exact fun x z e => (lc_tint x z.1 e).comp₂ (dots.lc_hue z.2) _
  · intro A B φ x z e e' p
    exact congrArg₂ yes (tint_map φ x z.1 e e' p) (dots.hue_map z.2 φ p).symm
  · intro A hA p x z z' e e' _ _ h h'
    obtain ⟨e₁,e₂⟩ := ((ok hA p x z.1 e _).mp h).unique hA
      ((ok hA p x z'.1 e' _).mp h')
    exact Prod.ext e₁ (by
      rw [← dots.spot_hue hA z.2 p,e₂,dots.spot_hue hA])
  · rintro b ⟨hb,h⟩
    refine ⟨b,hb,?_⟩
    intro A hA x z i
    let := hA.toField
    by_cases e : (proj f α).app x = f.app z
    · refine (h hA ⊥ _ _ e ()).trans ?_
      refine (ok hA ⊥ x z e (dots.hue (dots.spot A i) ⊥)).trans ?_
      rw [dots.hue_spot]
    · exact iff_of_false
        (fun t => e (by rw [←hb]; exact t.over))
        (fun t => e t.over)

lemma exists_leaf (hA : IsField A) (w : (Z ×ₛ dots k α) A) :
    ∃ i z, (leaf Z i).app z = w := by
  let := hA.toField
  exact ⟨_,w.1,Prod.ext rfl (dots.spot_hue hA _ ⊥)⟩

lemma iso_copies (cf : Colorable f) (cd : Colorable (copies f α)) :
    ∃ e : palette (copies f α) Unit ≅ palette f α,
    e.hom ≫ proj f α = proj (copies f α) Unit ∧
    ∀ {A : CommAlgCat.{0} k}, IsField A → ∀ x (z : Z A) i,
      Picked (e.hom.app x) z i ↔ Picked x ((leaf Z i).app z) () := by
  obtain ⟨a,ha,pa⟩ := exists_assemble cf α
  obtain ⟨b,hb,pb⟩ := exists_spread cd
  refine ⟨⟨a,b,?_,?_⟩,ha,pa⟩
  · refine hom_ext_picked (by rw [Category.assoc,hb,ha,Category.id_comp]) ?_
    intro A hA x w _
    obtain ⟨i,z,rfl⟩ := exists_leaf hA w
    exact (pb hA ..).trans (pa hA ..)
  · exact hom_ext_picked (by rw [Category.assoc,ha,hb,Category.id_comp])
      (fun _ hA x z i => (pa hA ..).trans (pb hA ..))

end OAI.NumberTheory.Langlands.AG.palette
