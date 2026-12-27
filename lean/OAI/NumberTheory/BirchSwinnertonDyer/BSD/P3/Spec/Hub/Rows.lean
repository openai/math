module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Impact.Rows
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Face
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceRead

/-!
# Verifying the Čech recipe via our formal faces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub
open CategoryTheory Limits BSDSpec.Laurent BSDSpec.Laurent.Impact

open Stars
variable {A B : Type} [Preorder A] [Preorder B] {C : Type 1}
    [LargeCategory C]

/-- Reindexing, then padding the values as split summands. -/
structure Lens (X : B ⥤ C) (V : A → C) where
  e : A → B
  le {a b} : e a ≤ e b ↔ a ≤ b
  onto : Function.Surjective e
  res : ∀ {a b : A}, a ≤ b → (V a ⟶ V b)
  pad (a) : X.obj (e a) ⟶ V a
  trim (a) : V a ⟶ X.obj (e a)
  cut (a) : pad a ≫ trim a = 𝟙 _
  formula {a b} (h : a ≤ b) :
    res h = trim a ≫ X.map (homOfLE (le.mpr h)) ≫ pad b

variable {V : A → C}

namespace Lens
variable {X : B ⥤ C} (L : Lens X V)
attribute [reassoc] cut

theorem cone {p : B → Prop} {T : C} (x : ∀ b, p b → (T ⟶ X.obj b))
    (h : Represents (fun h => X.map (homOfLE h)) p x) :
    Represents L.res (fun a => p (L.e a)) (fun a ha => x _ ha ≫ L.pad a) := by
  intro U y hy
  dsimp only at y hy
  have k a ha : (y a ha ≫ L.trim a) ≫ L.pad a = y a ha := by
    simpa only [L.formula, homOfLE_refl, X.map_id, Category.id_comp, Category.assoc]
      using hy a a le_rfl ha ha

  have cones a b (h : L.e a ≤ L.e b) ha hb :
      (y a ha ≫ L.trim a) ≫ X.map (homOfLE h) = y b hb ≫ L.trim b := by
    rw [← hy a b (L.le.mp h) ha hb, L.formula]
    simp only [Category.assoc, L.cut, Category.comp_id]
  have create b (hb : p b) : ∃ f : U ⟶ X.obj b,
      ∀ a (h : L.e a ≤ b) ha, (y a ha ≫ L.trim a) ≫ X.map (homOfLE h) = f := by
    obtain ⟨b,rfl⟩ := L.onto b
    exact ⟨_,fun a h ha => cones a b h ha hb⟩
  choose f hf using create
  have at_e a ha : f (L.e a) ha = y a ha ≫ L.trim a := by
    rw [← hf _ ha a le_rfl ha,
      show homOfLE (le_refl (L.e a)) = 𝟙 _ from rfl, X.map_id, Category.comp_id]
  obtain ⟨g, hg, uniq⟩ := h f (by
    intro a b u ha hb
    obtain ⟨a,rfl⟩ := L.onto a
    rw [at_e, hf _ hb])
  refine ⟨g, fun a ha => ?_, fun g' hg' => uniq g' (fun a ha => ?_)⟩
  · rw [← Category.assoc, hg, at_e, k]
  · obtain ⟨a,rfl⟩ := L.onto a
    rw [at_e, ← hg' a ha, Category.assoc, Category.assoc, L.cut, Category.comp_id]

end Lens

variable {G : Type} [Group G] {p q : Aster ℝ G → Prop}
    {X : Subtype p ⥤ C}

theorem ofRepresents {r} {T} (x : Stars.Section X r T) (h : x.Represents) :
    Represents (fun h => X.map (homOfLE h)) r x.proj := by
  intro U y hy
  obtain ⟨f,hf⟩ := h.liftExists ⟨y,fun j => hy _ _ j.le⟩
  exact ⟨f,hf,fun _ hg => h.hom_ext fun b hb => (hg b hb).trans (hf b hb).symm⟩

open SharedCat hiding Faces
variable [Abelian C] [HasFiniteBiproducts C]

/-- Construct Rows from a FaceCone, complete on used axes. -/
abbrev rowsCone {J : Finset ℝ} (L : Lens X V)
    {D} (x : FaceCone X D)
    (here : ∀ s : Faces J, (x.here s.val).Represents)
    (over : ∀ s : Faces J, (x.over s.val).Represents) :
    Rows J (fun a => (L.e a).val.face) V ((faceCochain (-1) J).obj D) where
  res := L.res
  obj s := D.obj s.val
  leg s a h := x.proj (L.e a) h ≫ L.pad a
  coherent s a b h ha hb := by
    rw [L.formula, Category.assoc, L.cut_assoc, ← Category.assoc, x.proj_map]
  over s := L.cone _ (ofRepresents _ (over s))
  here s := L.cone _ (ofRepresents _ (here s))
  π i s := faceCochain.π _ _ D i s
  product i _ y := by
    refine ⟨faceCochain.lift _ _ _ _ y, fun s h => faceCochain.lift_π .., fun f hf =>
      faceCochain.π_ext _ _ _ fun s h => (hf s h).trans (faceCochain.lift_π ..).symm⟩
  diff s h a ha := by
    rw [← Category.assoc, FaceRead.d_π s h, Preadditive.sum_comp]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Preadditive.zsmul_comp, Category.assoc, ← Category.assoc (D.map _), x.map_proj]
    rfl

/-- Rows using a smaller domain of stars. Both the horizon/palette
and the ambient axes can be restricted. -/
abbrev rowsFace {J : Finset ℝ} {Y : Subtype q ⥤ C}
    {b b'} (hp : Domain b p) (hq : Domain b' q)
    (hJ : ↑J ⊆ b.axes)
    (le : p ≤ q) (L : Lens ((restrict le).obj Y) V)
    (x : FaceLimit Y) (hY : Subdivision Y) :
    Rows J (fun a => (L.e a).val.face) V ((faceCochain (-1) J).obj x.diagram) :=
  have here (s : Faces J) :=
    (x.toFaceCone.represents_reduce_iff hp hq le hY s.val
      (fun _ _ h => hJ (s.prop.1 h))).mpr (x.complete.here _)
  have hpY : Subdivision ((restrict le).obj Y) :=
    { empty := fun a => hY.empty ⟨_, le _ a.property⟩
      pullback := fun c k =>
        hY.pullback c ⟨le _ k.parent, le _ k.left, le _ k.right, le _ k.meet⟩ }
  rowsCone L _ here (fun s =>
    ((x.toFaceCone.reduce le).represents_over_iff hp hpY s.val s.prop.2).mpr (here s))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.Hub
