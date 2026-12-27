module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.ChartFaces
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Cochain
public import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.Edge

/-!
# Zeroth Čech cohomology is sections

Here sections mean simply a compatible system in the chart diagram. No
sheaf condition is needed: compatibility on edges already suffices. By
`Chart.vertex_connected`, compatibility then propagates.

* `Cech.sectionπ X y` : legs of the limit cone on H⁰.
* `Cech.sectionLift X s` : lift from a cone.
* `Cech.zeroIso X` : H⁰ ≅ limit.
-/


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

namespace Cech

variable {I : Type w} [LinearOrder I] [Finite I]
  {C : Type u} [Category.{v} C]

open Chart

section

variable [Preadditive C] (X : Chart I ⥤ C) {A : C} (g : ∀ x, A ⟶ X.obj x)

lemma δ_one (i : I) (y : Chart I) (hy : y.both = {i}) :
    (cech I).δ X g y =
      g (y.put i Patch.left) ≫ X.map (homOfLE (step_left (eq_both_of_singleton hy)).le) -
      g (y.put i Patch.right) ≫ X.map (homOfLE (step_right (eq_both_of_singleton hy)).le) := by
  classical
  have h₁ := step_left (eq_both_of_singleton hy)
  have h₂ := step_right (eq_both_of_singleton hy)
  have hs : (cech I).faces y = {y.put i Patch.left, y.put i Patch.right} := by
    ext
    rw [faces_one hy, Finset.mem_insert, Finset.mem_singleton]
  have hne : y.put i Patch.left ≠ y.put i Patch.right := by
    intro h
    apply Patch.left_ne_right
    simpa using congrArg (fun x : Chart I => x i) h
  rw [Cell.δ, hs, Finset.sum_pair hne, Cell.edge_of_le _ _ h₁.le, Cell.edge_of_le _ _ h₂.le,
    h₁.inc, h₂.inc, hy]
  simp [Finset.filter_singleton, sub_eq_add_neg]

/-- A cone gives a cocycle. -/
lemma δ_cone (s : Cone X) (y : Chart I) (hy : (cech I).deg y = 1) :
    (cech I).δ X s.π.app y = 0 := by
  obtain ⟨i, hi⟩ := deg_one.mp hy
  rw [δ_one _ _ _ _ hi, s.w, s.w, sub_self]

lemma compatible (h : ∀ y, (cech I).deg y = 1 → (cech I).δ X g y = 0)
    (a b y : Chart I) (ha : a.Vertex) (hb : b.Vertex) (h₁ : a ≤ y) (h₂ : b ≤ y) :
    g a ≫ X.map (homOfLE h₁) = g b ≫ X.map (homOfLE h₂) := by
  refine vertex_connected y (fun x hx => g x ≫ X.map (homOfLE hx)) ?_ ha hb h₁ h₂
  intro i a b c ha hb hc va
  have hci := ha.both_singleton va
  suffices hh : g a ≫ X.map (homOfLE ha.le) = g b ≫ X.map (homOfLE hb.le) by
    simpa only [Category.assoc, ← X.map_comp, homOfLE_comp] using
      hh =≫ X.map (homOfLE hc)
  have hh := h c (deg_one.mpr ⟨_, hci⟩)
  rw [δ_one _ _ _ _ hci, sub_eq_zero] at hh
  obtain rfl | rfl := ha.cases <;> obtain rfl | rfl := hb.cases
  · rfl
  · exact hh
  · exact hh.symm
  · rfl

variable [(cech I).HasCochain C]

instance : ((cech I).cochain X).IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro n hn
  rw [IsZero.iff_id_eq_zero]
  exact (cech I).π_ext X fun i hi => (hn.not_ge (hi ▸ deg_nonneg i)).elim

instance : ((cech I).cochain X).IsStrictlyLE (Nat.card I) := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro n hn
  rw [IsZero.iff_id_eq_zero]
  apply Cell.π_ext
  rintro i rfl
  exfalso
  apply hn.not_ge
  let := Fintype.ofFinite I
  simpa [Nat.card_eq_fintype_card] using Finset.card_le_univ i.both

/-- Cocycle from a cone. -/
def lift (s : Cone X) : s.pt ⟶ ((cech I).cochain X).X 0 :=
  (cech I).lift X 0 (fun y _ => s.π.app y)

lemma lift_π (s : Cone X) (y) (hy : (cech I).deg y = 0) :
    lift X s ≫ (cech I).π X 0 y = s.π.app y :=
  Cell.lift_π _ _ _ _ hy

lemma lift_d (s : Cone X) :
    lift X s ≫ ((cech I).cochain X).d 0 (0+1) = 0 := by
  apply Cell.π_ext
  intro y hy
  rw [Category.assoc, Cell.d_π, Cell.comp_δ, zero_comp, ← δ_cone X s y hy]
  apply Cell.δ_congr
  intro i hi
  exact lift_π X s i (by have := (cech I).step hi; omega)

end

variable [Abelian C] (X : Chart I ⥤ C)

open _root_.CochainComplex CochainComplex

/-- Map to sections at any chart. -/
def sectionπ (y : Chart I) : ((cech I).cochain X).homology 0 ⟶ X.obj y :=
  ((cech I).cochain X).lowerι 0 ≫ (cech I).π X 0 y.vertex ≫ X.map (homOfLE y.vertex_le)

lemma sectionπ_eq (y x : Chart I) (hx : x.Vertex) (h : x ≤ y) :
    sectionπ X y = ((cech I).cochain X).lowerι 0 ≫ (cech I).π X 0 x ≫ X.map (homOfLE h) := by
  rw [sectionπ, ← Category.assoc, ← Category.assoc]
  refine compatible X (fun z => _ ≫ (cech I).π X 0 z) ?_ _ _ y y.vertex_vertex hx _ h
  intro z _
  rw [← Cell.comp_δ, ← Cell.d_π, lowerι_d_assoc, zero_comp]

lemma sectionπ_vertex (x : Chart I) (hx : x.Vertex) :
    sectionπ X x = ((cech I).cochain X).lowerι 0 ≫ (cech I).π X 0 x := by
  rw [sectionπ_eq X x x hx le_rfl]
  simp

@[reassoc]
lemma sectionπ_map {x y : Chart I} (f : x ⟶ y) :
    sectionπ X x ≫ X.map f = sectionπ X y := by
  rw [sectionπ, sectionπ_eq X y x.vertex x.vertex_vertex (x.vertex_le.trans f.le),
    Category.assoc, Category.assoc, ← X.map_comp]
  congr 3

/-- Cone exhibiting H⁰ as sections. -/
def sectionCone : Cone X where
  pt := ((cech I).cochain X).homology 0
  π :=
    { app := sectionπ X
      naturality := fun _ _ f => (Category.id_comp _).trans (sectionπ_map X f).symm }

lemma sectionπ_ext {A : C} {f g : A ⟶ ((cech I).cochain X).homology 0}
    (h : ∀ y : Chart I, f ≫ sectionπ X y = g ≫ sectionπ X y) : f = g := by
  rw [← cancel_mono (((cech I).cochain X).lowerι 0)]
  apply Cell.π_ext
  intro y hy
  rw [Category.assoc, Category.assoc, ← sectionπ_vertex _ _ (deg_zero.mp hy)]
  exact h y

/-- Lift to H⁰ from a cone. -/
def sectionLift (s : Cone X) : s.pt ⟶ ((cech I).cochain X).homology 0 :=
  ((cech I).cochain X).classOf 0 (lift X s) (lift_d X s)

@[reassoc]
lemma sectionLift_lowerι (s : Cone X) :
    sectionLift X s ≫ ((cech I).cochain X).lowerι 0 = lift X s :=
  classOf_lowerι ..

@[reassoc]
lemma sectionLift_π (s : Cone X) (y : Chart I) :
    sectionLift X s ≫ sectionπ X y = s.π.app y := by
  rw [sectionπ, sectionLift_lowerι_assoc, ← Category.assoc, lift_π _ _ _
    (deg_zero.mpr y.vertex_vertex), s.w]

/-- H⁰ exhibits a limit. -/
def sectionIsLimit : IsLimit (sectionCone X) where
  lift := sectionLift X
  fac := sectionLift_π X
  uniq s _ h := sectionπ_ext X fun y => (h y).trans (sectionLift_π X s y).symm

/-- H⁰ is the limit. -/
def zeroIso : ((cech I).cochain X).homology 0 ≅ limit X :=
  (sectionIsLimit X).conePointUniqueUpToIso (limit.isLimit X)

@[reassoc]
lemma zeroIso_hom_π (y : Chart I) :
    (zeroIso X).hom ≫ limit.π X y = sectionπ X y :=
  (limit.isLimit X).fac (sectionCone X) y

open HomologicalComplex

variable {X} {Y : Chart I ⥤ C} (f : X ⟶ Y)

@[reassoc]
lemma sectionπ_naturality (y : Chart I) :
    homologyMap ((cech I).cochainMap f) 0 ≫ sectionπ Y y = sectionπ X y ≫ f.app y := by
  rw [sectionπ, sectionπ, map_lowerι_assoc, Cell.cochainMap_π_assoc, ← f.naturality]
  simp only [Category.assoc]

@[reassoc]
lemma zeroIso_naturality :
    homologyMap ((cech I).cochainMap f) 0 ≫ (zeroIso Y).hom =
      (zeroIso X).hom ≫ limMap f := by
  apply limit.hom_ext
  intro y
  rw [Category.assoc, zeroIso_hom_π, Category.assoc, limMap_π, zeroIso_hom_π_assoc,
    sectionπ_naturality]

variable (I C) in
/-- Natural isomorphism of H⁰ with sections. -/
def zeroNatIso : (cech I).cochainFunctor ⋙ homologyFunctor C _ 0 ≅ lim :=
  NatIso.ofComponents zeroIso (fun f => zeroIso_naturality f)

end Cech
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
