module

public import OAI.NumberTheory.Langlands.BUP.Refs
public import OAI.NumberTheory.Langlands.BUP.Issue
public import OAI.NumberTheory.Langlands.DG.Graph.Dap

/-!
# Plugging into an issued row
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BUP
open DG CategoryTheory Filter

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
variable {G H : Graph}

structure Bridge (K : BUP U C) (f : G.Dap H) (x : ∀ i, H.Rep (C i).Obj)
    (y : H.Rep K.cat.Obj) where
  app {v} (h : f.ok v) {X : K.pre.Obj}
      (t : ∀ i, X.1 i ⟶ (f.fill (x i)).obj v) :
    K.ob X ⟶ (f.fill y).obj v
  iso {v h X t} : (∀ᶠ i in U.f, IsIso (t i)) → IsIso (app (v := v) (X := X) h t)
  nat {v w h k} {X Y : K.pre.Obj} {t r} (g : X ⟶ Y) (e : G.edge v w) :
    f.has e →
    (∀ᶠ i in U.f, K.speck g i ≫ r i = t i ≫ (f.fill (x i)).map e) →
    K.q.h.map g ≫ app (v := w) k r = app (v := v) h t ≫ (f.fill y).map e

variable {K : BUP U C} {x : ∀ i, H.Rep (C i).Obj} {y : H.Rep K.cat.Obj}

set_option backward.isDefEq.respectTransparency.types false in
theorem Issues.bridge (r : K.Issues x y) (d : K.Valid) (p : K.Thin) (f : G.Dap H) :
    Nonempty (K.Bridge f x y) := by
  obtain ⟨z,a,⟨b⟩⟩ := r
  let here (v) (h : f.ok v) (i) : (f.fill (x i)).obj v ≅ (z.obj (f.obj v h)).1 i :=
    f.iso (x i) v h ≪≫ (Graph.Rep.isoAt (a i).some _).symm
  let there (v) (h : f.ok v) : K.ob (z.obj (f.obj v h)) ≅ (f.fill y).obj v :=
    Graph.Rep.isoAt b _ ≪≫ (f.iso y v h).symm
  let lift {v} (h : f.ok v) {X : K.pre.Obj} (t : ∀ i, X.1 i ⟶ (f.fill (x i)).obj v) :
      X ⟶ z.obj (f.obj v h) :=
    K.speckles _ _ (fun i => t i ≫ (here v h i).hom)
  have good := d.evExact p
  refine ⟨⟨fun {_} h {_} t => K.q.h.map (lift h t) ≫ (there _ h).hom, ?_, ?_⟩⟩
  · intro v h X t ev
    have : IsIso (K.q.h.map (lift h t)) := by
      apply good.map_isIso
      filter_upwards [ev] with i hi
      change IsIso (K.speck (K.speckles ..) _)
      rw [speck_speckles]
      infer_instance
    infer_instance
  intro v w h k X Y t r g e he eq
  let j := f.map e he h k
  have l : K.q.h.map (g ≫ lift k r) = K.q.h.map (lift h t ≫ z.map j) := by
    apply good.map_eq
    filter_upwards [eq] with i hi
    have n : (f.fill (x i)).map e ≫ (here w k i).hom =
        (here v h i).hom ≫ K.speck (z.map j) i := by
      simp only [here,Iso.trans_hom,Category.assoc]
      rw [← Category.assoc,f.nat (x i) e he h k,Category.assoc]
      exact congrArg (_ ≫ ·) ((a i).some.inv.naturality j)
    change K.speck _ i = K.speck _ i
    simp only [lift,speck_comp,speck_speckles]
    rw [← Category.assoc,hi,Category.assoc,n,Category.assoc]
  rw [← Category.assoc,← Functor.map_comp,l,Functor.map_comp,Category.assoc,Category.assoc]
  congr 1
  simp only [there,Iso.trans_hom,Iso.symm_hom,Category.assoc]
  rw [← Category.assoc]
  change ((z.post K.q.h).map j ≫ b.hom.app _) ≫ _ = _
  rw [b.hom.naturality,Category.assoc]
  congr 1
  rw [Iso.eq_inv_comp,← Category.assoc, ← f.nat y e he h k]
  simp

end OAI.NumberTheory.Langlands.BUP
