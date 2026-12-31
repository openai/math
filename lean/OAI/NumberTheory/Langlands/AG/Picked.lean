module

public import OAI.NumberTheory.Langlands.AG.ColoringSupport

/-!
# Palette reads over fields
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.palette

open Set CategoryTheory AG Space

variable {k : Type} [CommRing k] {A B : CommAlgCat.{0} k}
  {X Z : Space k} {f : Z ⟶ X} {α : Type}

/-- The palette picks a specified sheet and color. -/
def Picked (x : palette f α A) (z : Z A) (a : α) : Prop :=
  ∃ h, ∀ p, (read x).color (𝟙 A) z h p = some a

variable {x : palette f α A} {z : Z A} {a : α}

lemma Picked.over (hx : Picked x z a) :
    (proj f α).app x = f.app z :=
  (X.map_id _).symm.trans hx.choose

lemma Picked.color (hx : Picked x z a) (h) (p) :
    (read x).color (𝟙 A) z h p = some a := hx.choose_spec p

lemma picked_iff (hA : IsField A) (p : PrimeSpectrum A) (h) :
    Picked x z a ↔ (read x).color (𝟙 A) z h p = some a := by
  let := hA.toField
  exact ⟨fun hx => hx.color h p, fun e => ⟨h,fun q => (Subsingleton.elim p q ▸ e)⟩⟩

lemma color_eq_map (x : palette f α A) (φ : A ⟶ B) (z : Z B) h :
    (read x).color φ z h =
      (read ((palette f α).map φ x)).color (𝟙 _) z (by
        rw [read_map, X.map_id]; exact h) := by
  refine Eq.trans ?_ (Coloring.congr (h₁ := ?_) (read_map φ x).symm rfl rfl)
  · exact Coloring.congr rfl (Category.comp_id _).symm rfl
  · rw [X.map_id]; exact h

lemma Picked.map (hx : Picked x z a) (φ : A ⟶ B) :
    Picked ((palette f α).map φ x) (Z.map φ z) a := by
  refine ⟨?_, fun p => ?_⟩
  · rw [read_map, X.map_id, f.naturality, ← hx.over]
    rfl
  · simp only [read_map]
    have e := hx.color hx.choose (primeMap φ p)
    rw [Coloring.naturality] at e
    exact (congrFun (Coloring.congr rfl (by simp : φ ≫ 𝟙 _ = 𝟙 _ ≫ φ) rfl) p).trans e

lemma ext_picked {x y : palette f α A} (e : (proj f α).app x = (proj f α).app y)
    (h : ∀ ⦃B : CommAlgCat.{0} k⦄, IsField B → ∀ (φ : A ⟶ B) z a,
      Picked ((palette f α).map φ x) z a ↔ Picked ((palette f α).map φ y) z a) :
    x = y := by
  apply read_injective
  refine Coloring.ext ?_ ?_
  · exact e
  intro B φ z _ _ p
  let D := residueAlg p
  have hD : IsField D := Field.toIsField p.asIdeal.ResidueField
  rw [← primeMap_toResidue p ⊥, Coloring.naturality, Coloring.naturality, color_eq_map x,
      color_eq_map y]
  apply Option.ext
  intro a
  rw [← picked_iff hD, ← picked_iff hD]
  exact h hD _ _ _

lemma hom_ext_picked {Y : Space k} {g g' : Y ⟶ palette f α}
    (e : g ≫ proj f α = g' ≫ proj f α)
    (h : ∀ ⦃A : CommAlgCat.{0} k⦄, IsField A → ∀ (y : Y A) z a, Picked (g.app y) z a ↔ Picked (g'.app y) z a) :
    g = g' := by
  ext A y : 2
  refine ext_picked (by rw [← comp_app, e, comp_app]) ?_
  intro B hB φ z a
  rw [← g.naturality, ← g'.naturality]
  exact h hB _ _ _

def cap (f : Z ⟶ X) (α : Type) : Set (palette f α).Pt :=
  ⋃ a, support f a

lemma stable_cap {G : GD X} (P : G.Action f) (α : Type) :
    (action P α).gd.Stable (cap f α) := by
  intro b
  simp only [cap, mem_iUnion]
  exact exists_congr fun a => stable_support P a b

lemma Picked.support (hx : Picked x z a) (p : PrimeSpectrum A) :
    point x p ∈ support f a :=
  ⟨A,x,p,rfl,z,hx.choose,hx.choose_spec p⟩

lemma Picked.cap (hx : Picked x z a) (p : PrimeSpectrum A) :
    point x p ∈ cap f α :=
  mem_iUnion.mpr ⟨a,hx.support p⟩

lemma exists_picked {p : PrimeSpectrum A} (hx : point x p ∈ support f a) :
    ∃ (B : CommAlgCat.{0} k) (_ : IsField B) (φ : A ⟶ B) (q : PrimeSpectrum B),
      primeMap φ q = p ∧ ∃ z, Picked ((palette f α).map φ x) z a := by
  obtain ⟨C,φ,q,e,z,h,r⟩ := (point_mem_support x p a).mp hx
  have hD : IsField (residueAlg q) := Field.toIsField q.asIdeal.ResidueField
  rw [← primeMap_toResidue q ⊥, Coloring.naturality, color_eq_map x, ← picked_iff hD] at r
  exact ⟨_,hD,_,⊥,by simpa using e,_,r⟩

lemma preimage_support_subset {Y : Space k} (u : Y ⟶ palette f α) {s : Set Y.Pt}
    (h : ∀ ⦃A : CommAlgCat.{0} k⦄, IsField A → ∀ (y : Y A) z,
      Picked (u.app y) z a → ∀ p, point y p ∈ s) :
    ptMap u ⁻¹' support f a ⊆ s := by
  intro x
  induction x using Pt.inductionOn
  rename_i A y p
  rw [mem_preimage, ptMap_point]
  intro hx
  obtain ⟨B,hB,φ,q,e,z,hz⟩ := exists_picked hx
  rw [← u.naturality] at hz
  simpa [e] using h hB _ _ hz q

lemma preimage_cap_subset {Y : Space k} (u : Y ⟶ palette f α) {s : Set Y.Pt}
    (h : ∀ ⦃A : CommAlgCat.{0} k⦄, IsField A → ∀ (y : Y A) z a,
      Picked (u.app y) z a → ∀ p, point y p ∈ s) :
    ptMap u ⁻¹' cap f α ⊆ s := by
  rw [cap, preimage_iUnion]
  exact iUnion_subset fun _ => preimage_support_subset _ fun _ hA y z => h hA y z _

lemma cap_subset {s : Set (palette f α).Pt}
    (h : ∀ ⦃A : CommAlgCat.{0} k⦄, IsField A → ∀ (x : palette f α A) z a,
      Picked x z a → ∀ p, point x p ∈ s) :
    cap f α ⊆ s :=
  fun _ hx => preimage_cap_subset (𝟙 _) h (by simpa using hx)

end OAI.NumberTheory.Langlands.AG.palette
