module

public import OAI.NumberTheory.Langlands.DG.Legs
public import OAI.NumberTheory.Langlands.DG.Left.Rich
public import OAI.NumberTheory.Langlands.DG.Vec.Pure

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace lin

open _root_.CategoryTheory Limits Vec Arity _root_.OAI.NumberTheory.Langlands.DG.Left
open Module (Basis)

variable {A : Type} [Category.{0} A] [Preadditive A] [Linear ℚ A]
variable {i : A} {D : DGCat} {F : Enh (lin A) D} {X : D.Obj}
variable {u : X ⟶ F.ob i} {v : F.ob i ⟶ X}

open DGCat

def extZero (A : Type) [Category.{0} A] [Preadditive A] [Linear ℚ A] (i j : A) :
    (i ⟶ j) ≃ₗ[ℚ] (lin A).Ext i j 0 :=
  LinearEquiv.ofBijective ((ι A).mapLinearMap ℚ)
    (show Function.Bijective (fun f : i ⟶ j => (ι A).map f) from
      ⟨(ι A).map_injective,(ι A).map_surjective⟩)

theorem pure (i j : A) : Vec.Pure ((lin A).hom i j) := by
  intro n h
  have z (x : ((lin A).hom i j).H n) : x = 0 := by
    obtain ⟨x,rfl⟩ := Ch.π_surjective _ _ x
    have : x.1 = 0 := by
      by_contra ne
      exact h (Deg.unique x.2.1 (lin.deg A _) ne)
    rw [show x = 0 by exact Subtype.ext this, map_zero]
  exact ⟨fun x y => (z x).trans (z y).symm⟩

theorem spans {j : A} {I : Type} (b : Basis I ℚ (i ⟶ j)) :
    Spans (fun a => extZero A i j (b a)) := by
  intro Y m
  have h := (pure i j).ext (b.map (extZero A i j)) Y (add_comm m 0)
  simp only [Basis.map_apply] at h
  exact h

private theorem sums_zero {I : Type} {x : I → D.Obj} {y} {p : ∀ a, D.Ext (x a) y 0}
    (s : GSums p) : Sums (fun a => (p a).hom) := by
  intro z
  have e : (fun f : y ⟶ z => fun a => (p a).hom ≫ f) =
      fun f => fun a => ((p a).post f).hom :=
    funext fun f => funext fun a => (Ext.hom_comp (p a) (D.asExt f)).symm
  rw [e]
  exact s z

private theorem prods_zero {I : Type} {x : I → D.Obj} {y} {p : ∀ a, D.Ext y (x a) 0}
    (s : GProds p) : Prods (fun a => (p a).hom) := by
  intro z
  have e : (fun f : z ⟶ y => fun a => f ≫ (p a).hom) =
      fun f => fun a => ((p a).pre f).hom :=
    funext fun f => funext fun a => (Ext.hom_comp (D.asExt f) (p a)).symm
  rw [e]
  exact s z

abbrev focus (D : DGCat) (i : A) : Strict (lin A ⇉ D) D :=
  vert D (K := (lin A).bar) i

private theorem pre_eq {j : A} (f : i ⟶ j) :
    ((F.extMap (extZero A i j f)).pre u).hom = leg F u f :=
  Ext.hom_comp (D.asExt u) (F.extMap (extZero A i j f))

private theorem post_eq {j : A} (f : j ⟶ i) :
    ((F.extMap (extZero A j i f)).post v).hom = coleg F v f :=
  Ext.hom_comp (F.extMap (extZero A j i f)) (D.asExt v)

theorem free_rich (h : Rich D) (r : (focus D i).Reflects (Y := F) u) : Free F i X u := by
  rw [free_iff_sums]
  intro j I b
  have s := sums_zero ((h.projects (spans b)).sums
    (h.vertex (K := (lin A).bar) j).coreflect F X u r)
  simp only [pre_eq] at s
  exact s

theorem cofree_rich (h : Rich D) (r : (focus D i).Coreflects (Y := F) v) :
    Cofree F i X v := by
  rw [cofree_iff_prods]
  intro j I b
  have s := prods_zero (h.projects (spans b) F X v r)
  simp only [post_eq] at s
  exact s

theorem Free.reflects_rich (t : Free F i X u) (h : Rich D) :
    (focus D i).Reflects (Y := F) u := by
  have r0 : (focus D i).HasReflection X := (h.vertex (K := (lin A).bar) i).reflect X
  obtain ⟨G,b,r⟩ := r0
  obtain ⟨f,e⟩ := r.desc (Z := F) u
  have : IsIso f := isIso_of_atV f ((free_rich h r).iso_vert t f e)
  rw [← e]
  exact r.transport (asIso f)

theorem Cofree.coreflects_rich (t : Cofree F i X v) (h : Rich D) :
    (focus D i).Coreflects (Y := F) v := by
  have r0 : (focus D i).HasCoreflection X := (h.vertex (K := (lin A).bar) i).coreflect X
  obtain ⟨G,b,r⟩ := r0
  obtain ⟨f,e⟩ := r.lift (Z := F) v
  have : IsIso f := isIso_of_atV f (t.iso_vert (cofree_rich h r) f e)
  rw [← e]
  exact r.transport (asIso f)

end lin
end OAI.NumberTheory.Langlands.DG
