module

public import OAI.NumberTheory.Langlands.DG.Discrete
public import OAI.NumberTheory.Langlands.DG.Weak
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.TriCat.TriShift
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
import OAI.NumberTheory.Langlands.DG.Pointwise
@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG


open CategoryTheory

/-!
Ordinary generators as a test for enhanced transformations.
-/

namespace DGCat

variable {B C : DGCat}

theorem noNeg_shift (C : DGCat) [Stable C] {X Y} :
    C.NoNeg X Y ↔ ∀ n : ℤ, n < 0 → Subsingleton (X ⟶ C.triCat.shift Y n) :=
  forall_congr' fun n => forall_congr' fun _ =>
    (Shift.targetTri C X Y n).toEquiv.subsingleton_congr

theorem NoNeg.of_iso [Stable C] {X Y X' Y'}
    (h : C.NoNeg X Y) (i : X ≅ X') (j : Y ≅ Y') :
    C.NoNeg X' Y' := by
  rw [noNeg_shift] at h ⊢
  intro n hn
  exact (Linear.homCongr ℚ i (TriCat.shift_iso (C := C.triCat) j n).some).toEquiv.subsingleton_congr.mp
    (h n hn)

end DGCat

theorem Strict.QFF.noNeg {B C : DGCat} {F : Strict B C} (h : F.QFF) {X Y} :
    B.NoNeg X Y ↔ C.NoNeg (F.obj X) (F.obj Y) :=
  forall_congr' fun n => forall_congr' fun _ =>
    (Equiv.ofBijective _ (h X Y n)).subsingleton_congr

variable {A : Type*} [Category* A] (C : DGCat.{0}) (D : DGCat)

@[instance_reducible]
def onGen {C : DGCat.{0}} {D : DGCat} (j : A ⥤ C.Obj) {F G : Enh C D}
    (α : F ⟶ G) : j ⋙ F.h ⟶ j ⋙ G.h :=
  Functor.whiskerLeft j ((underlying C D).map α)


structure Control (j : A ⥤ C.Obj) : Prop where
  reflects {F G : Enh C D} (α : F ⟶ G) :
    (∀ a, IsIso (atV α (j.obj a))) → IsIso α
  bijective {F G : Enh C D}
    (n : ∀ a b, D.NoNeg (F.ob (j.obj a)) (G.ob (j.obj b))) :
    Function.Bijective (onGen j (F := F) (G := G))
  noNeg {F G : Enh C D}
    (n : ∀ a b, D.NoNeg (F.ob (j.obj a)) (G.ob (j.obj b))) :
    (C ⇉ D).NoNeg F G

namespace Control

variable {C D} {j : A ⥤ C.Obj} (h : Control C D j)
    {F G : Enh C D}
    (n : ∀ a b, D.NoNeg (F.ob (j.obj a)) (G.ob (j.obj b)))

include h n

theorem ext {α β : F ⟶ G}
    (e : ∀ a, atV α (j.obj a) = atV β (j.obj a)) : α = β :=
  (h.bijective n).injective (NatTrans.ext (funext e))

theorem lift (u : j ⋙ F.h ⟶ j ⋙ G.h) :
    ∃ α : F ⟶ G, ∀ a, atV α (j.obj a) = u.app a := by
  obtain ⟨α,rfl⟩ := (h.bijective n).surjective u
  exact ⟨α,fun _ => rfl⟩


theorem lift_app (u : ∀ a, F.ob (j.obj a) ⟶ G.ob (j.obj a))
    (nat : ∀ {a b} (f : a ⟶ b), F.h.map (j.map f) ≫ u b = u a ≫ G.h.map (j.map f)) :
    ∃ α : F ⟶ G, ∀ a, atV α (j.obj a) = u a :=
  h.lift n ⟨u,fun _ _ => nat⟩

theorem lift_iso (u : j ⋙ F.h ≅ j ⋙ G.h) :
    ∃ i : F ≅ G, ∀ a, atV i.hom (j.obj a) = u.hom.app a := by
  obtain ⟨α,e⟩ := h.lift n u.hom
  have : IsIso α := h.reflects α fun a => by
    rw [e]
    exact (u.app a).isIso_hom
  exact ⟨asIso α,e⟩

end Control

namespace Control

variable {B : DGCat.{0}} {C D} {j : A ⥤ B.Obj}

theorem comp (h : Control B D j) (i : Enh B C) (q : (i.pre D).QFF) :
    Control C D (j ⋙ i.h) where
  noNeg n := q.noNeg.mpr (h.noNeg n)
  reflects α x := by
    have := q.full
    have := q.faithful
    have : IsIso ((i.pre D).h.map α) := h.reflects _ (fun a => by rw [atV_pre]; exact x a)
    exact isIso_of_reflects_iso _ (i.pre D).h
  bijective {F G} n := by
    constructor
    · intro α β e
      refine (q.bijective F G).injective
        (h.ext (F := (i.pre D).h.obj F) (G := (i.pre D).h.obj G) n fun a => ?_)
      rw [atV_pre,atV_pre]
      exact congrArg (fun v => NatTrans.app v a) e
    · intro v

      obtain ⟨β,e⟩ := h.lift_app (F := F.comp i) (G := G.comp i) n v.app (fun f => by
        rw [DGCat.Obj.comp_h_map,DGCat.Obj.comp_h_map]
        exact v.naturality f)
      obtain ⟨α,rfl⟩ := (q.bijective F G).surjective β
      refine ⟨α,NatTrans.ext (funext fun a => ?_)⟩
      exact (atV_pre i α (j.obj a)).symm.trans (e a)

end Control

variable (A' : Type) [Category.{0} A'] [Preadditive A'] [Linear ℚ A']

theorem lin.control : Control (lin A') D (lin.ι A') where
  reflects α x := isIso_of_atV α fun a => x a
  bijective n := lin.bijective _ _ n
  noNeg n := (lin.nonpos A').noNeg _ _ n

end OAI.NumberTheory.Langlands.DG
