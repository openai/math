module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.DayBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Change
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Stack
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.High

/-!
# Extending transactions supplied in wide degree

Change-of-coefficients and external-product comparisons. A `Shoulder`
exhibits sections in wide degree by a diagram of matrices. From a
comparison at that level build high-twist data, hence a transaction or
stack on the sheaves in all degrees.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open CategoryTheory Limits Filter SharedCat

universe h

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
  [Finite K] [LinearOrder K]
variable {T U V : Type*}
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
  [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
  {A B H : Type}
  [AddCommGroup A] [PartialOrder A]
  [AddCommGroup B] [PartialOrder B]
  [AddCommGroup H] [PartialOrder H]
variable {P Q R : Type*}
  [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]


structure Shoulder (r : RayData I A T) (X : Sh I T (Obj P)) where
  wide : T → Prop
  often : ∀ᶠ x in r.high, wide x
  weak : r.IsWeak X
  conc {x} : wide x → Concentrated X x
  model : {x // wide x} ⥤ P
  iso {x} (hx : wide x) : (Γ X).obj x ≅ (reps P).obj (model.obj ⟨x,hx⟩)
  naturality {x x'} (hx : wide x) (hx' : wide x') (h : x ≤ x') :
    (Γ X).map (homOfLE h) ≫ (iso hx').hom =
      (iso hx).hom ≫ (reps P).map (model.map (homOfLE h))

namespace Shoulder

variable {X : Sh I T (Obj P)} {Y : Sh J U (Obj Q)} {Z : Sh K V (Obj R)}
  {r : RayData I A T} {s : RayData J B U} {t : RayData K H V}

variable (D : Shoulder r X) (E : Shoulder s Y) (G : Shoulder t Z)

abbrev atD {x} (h : D.wide x) := D.model.obj ⟨x,h⟩
abbrev step {x x'} (hx : D.wide x) (hx' : D.wide x') (h : x ≤ x') :
    D.atD hx ⟶ D.atD hx' := D.model.map (homOfLE h)

include D in
theorem high : r.ConcentratedHigh (RΓ X) := D.often.mono fun _ ↦ D.conc


private theorem exact_repr {X : Obj P} {x : P} (e : X ≅ (reps P).obj x) :
    PreservesFiniteLimits X.obj ∧ PreservesFiniteColimits X.obj := by
  let f : TestAb P ⥤ AddCommGrpCat :=
    AdditiveFunctor.forget _ _ ⋙ (evaluation _ _).obj x
  let i : f ≅ X.obj := (AdditiveFunctor.forget _ _).mapIso e.symm
  have : PreservesFiniteLimits f := ⟨fun _ ↦ by unfold f; infer_instance⟩
  have : PreservesFiniteColimits f := ⟨fun _ ↦ by unfold f; infer_instance⟩
  exact ⟨preservesFiniteLimits_of_natIso i, preservesFiniteColimits_of_natIso i⟩

structure Move (F : P ⥤ Q) (τ : TMap T U) where
  rays : τ.Rays r s
  wide {x} : D.wide x → E.wide (τ x)
  iso {x} (hx : D.wide x) : F.obj (D.atD hx) ≅ E.atD (wide hx)
  naturality {x x'} (hx : D.wide x) (hx' : D.wide x') (h : x ≤ x') :
    F.map (D.step hx hx' h) ≫ (iso hx').hom =
      (iso hx).hom ≫ E.step _ _ (τ.monotone h)

structure Combine (μ : BiAdd P Q R) (τ : TMap₂ T U V) where
  rays_left (x) : (τ.left x).Rays s t
  rays_right (y) : (τ.right y).Rays r t
  wide {x y} : D.wide x → E.wide y → G.wide (τ x y)
  iso {x y} (hx : D.wide x) (hy : E.wide y) :
    μ.obj (D.atD hx) (E.atD hy) ≅ G.atD (wide hx hy)
  naturality {x y x' y'} (hx : D.wide x) (hy : E.wide y) (hx' : D.wide x') (hy' : E.wide y')
      (h : x ≤ x') (k : y ≤ y') :
    μ.map (D.step hx hx' h) (E.step hy hy' k) ≫ (iso hx' hy').hom =
      (iso hx hy).hom ≫ G.step _ _ (τ.monotone h k)

theorem square {x x'} (hx : D.wide x) (hx' : D.wide x') (h : x ≤ x') :
    CommSq ((Γ X).map (homOfLE h)) (D.iso hx).hom (D.iso hx').hom
      ((reps P).map (D.step hx hx' h)) := ⟨D.naturality _ _ h⟩

variable {D E G}

namespace Move

variable {F : P ⥤ Q} [F.Additive] {τ : TMap T U} (M : D.Move E F τ)

private def seed : Txn.Seed (Obj.change F) τ r s X Y where
  p := D.wide
  hp := D.often
  rays := M.rays
  weakX := D.weak
  weakY := E.weak
  highX := D.high
  conc hx := E.conc (M.wide hx)
  app hx := (Obj.change F).mapIso (D.iso hx) ≪≫
    (reps Q).mapIso (M.iso hx) ≪≫ (E.iso (M.wide hx)).symm
  naturality hx hx' h := by
    have a := (D.square hx hx' h).map (Obj.change F)
    have b := (CommSq.mk (M.naturality hx hx' h)).map (reps Q)
    have c := (E.square (M.wide hx) (M.wide hx') (τ.monotone h)).vert_inv
    have z := a.vert_comp (b.vert_comp c)
    exact z.w

variable [IsOrderedAddMonoid A] [IsDirectedOrder A] [IsOrderedAddMonoid B] [IsDirectedOrder B]

def txn : Txn (Obj.change F) τ X Y := .ofHigh M.seed

theorem txn_iso {x} (hx : D.wide x) :
    (M.txn.app x).hom ≫ (E.iso (M.wide hx)).hom =
      (Obj.change F).map (D.iso hx).hom ≫ (reps Q).map (M.iso hx).hom := by
  unfold txn
  rw [Txn.ofHigh_app M.seed hx]
  change (_ ≫ _ ≫ (E.iso (M.wide hx)).inv) ≫ _ = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

end Move

section
variable {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  [Preadditive C₁] [Preadditive C₂] [Preadditive C₃] (μ : BiAdd C₁ C₂ C₃)

private def pairIso {x x' y y'} (e : x ≅ x') (e' : y ≅ y') :
    μ.obj x y ≅ μ.obj x' y' where
  hom := μ.map e.hom e'.hom
  inv := μ.map e.inv e'.inv
  hom_inv_id := by rw [μ.comp_map, e.hom_inv_id, e'.hom_inv_id, μ.map_id]
  inv_hom_id := by rw [μ.comp_map, e.inv_hom_id, e'.inv_hom_id, μ.map_id]

private theorem pairSq
    {x y z w : C₁} {a : x ⟶ y} {b : x ⟶ z} {c : y ⟶ w} {d : z ⟶ w}
    {x' y' z' w' : C₂} {a' : x' ⟶ y'} {b' : x' ⟶ z'} {c' : y' ⟶ w'} {d' : z' ⟶ w'}
    (s : CommSq a b c d) (s' : CommSq a' b' c' d') :
    CommSq (μ.map a a') (μ.map b b') (μ.map c c') (μ.map d d') := by
  constructor
  rw [μ.comp_map, μ.comp_map, s.w, s'.w]

end


namespace Combine

variable {μ : BiAdd P Q R} {τ : TMap₂ T U V} (M : D.Combine E G μ τ)

private theorem day_natural {x x' : P} {y y' : Q} (a : x ⟶ x') (b : y ⟶ y') :
    μ.day.map ((reps P).map a) ((reps Q).map b) = (reps R).map (μ.map a b) :=
  (Category.comp_id _).symm.trans ((μ.dayReps.naturality a b).trans (Category.id_comp _))

private def seed : Stack.Seed μ.day τ r s t X Y Z where
  p := D.wide
  hp := D.often
  q := E.wide
  hq := E.often
  rays_left := M.rays_left
  rays_right := M.rays_right
  weakX := D.weak
  weakY := E.weak
  weakZ := G.weak
  highX := D.high
  highY := E.high
  conc hx hy := G.conc (M.wide hx hy)
  exact_left hx := by
    obtain ⟨_, _⟩ := exact_repr (D.iso hx)
    exact ⟨inferInstance,inferInstance⟩
  exact_right _ := ⟨inferInstance,inferInstance⟩
  app hx hy := pairIso μ.day (D.iso hx) (E.iso hy) ≪≫
    (reps R).mapIso (M.iso hx hy) ≪≫ (G.iso (M.wide hx hy)).symm
  naturality hx hy hx' hy' h k := by
    have a := pairSq μ.day (D.square hx hx' h) (E.square hy hy' k)
    rw [day_natural] at a
    have b := (CommSq.mk (M.naturality hx hy hx' hy' h k)).map (reps R)
    have c := (G.square (M.wide hx hy) (M.wide hx' hy') (τ.monotone h k)).vert_inv
    have z := a.vert_comp (b.vert_comp c)
    exact z.w

variable [IsOrderedAddMonoid A] [IsDirectedOrder A]
  [IsOrderedAddMonoid B] [IsDirectedOrder B] [IsOrderedAddMonoid H] [IsDirectedOrder H]

def stack : Stack μ.day τ X Y Z := .ofHigh M.seed

theorem stack_iso {x y} (hx : D.wide x) (hy : E.wide y) :
    (M.stack.app x y).hom ≫ (G.iso (M.wide hx hy)).hom =
      μ.day.map (D.iso hx).hom (E.iso hy).hom ≫ (reps R).map (M.iso hx hy).hom := by
  unfold stack
  rw [Stack.ofHigh_app M.seed hx hy]
  change (_ ≫ _ ≫ (G.iso (M.wide hx hy)).inv) ≫ _ = _
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

end Combine
end Shoulder
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
