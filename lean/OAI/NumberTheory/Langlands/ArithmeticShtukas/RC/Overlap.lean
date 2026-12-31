module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Arms
import OAI.NumberTheory.Langlands.WideA.TensorWide
import OAI.NumberTheory.Langlands.AcBasic

/-! # Overlap coefficient category

For two coefficient systems in a larger ambient, take the arrows on
wires lifting to both (one side faithful).
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac

variable {N I J K : Ac.{0}} [Tensor N] [Tensor I] [Tensor J] [Tensor K]
  {i : TFun N I} {j : TFun N J} {k : TFun N K}

/-- Coefficient overlap. -/
structure Overlap (a : Arm i k) (b : Arm j k) where
  L : Ac.{0}
  [tensor : Tensor L]
  wire : TFun N L
  left : Arm wire i
  right : Arm wire j
  cast {X Y} (f : Mor (wire X) (wire Y)) :
    a.cast (left.cast f) = b.cast (right.cast f)
  lift {X Y} {g : Mor (i X) (i Y)} (h : Mor (j X) (j Y)) :
    a.cast g = b.cast h → ∃ f, left.cast f = g

attribute [instance] Overlap.tensor

variable (a : Arm i k) (b : Arm j k)

namespace Overlap

open CategoryTheory.Langlands

private theorem wide_map {X Y} (f : Mor X Y) :
    ∃ g, a.cast (i.map f) = b.cast g :=
  ⟨j.map f,by rw [a.cast_map,b.cast_map]⟩

private def wide : WideA i.Image where
  allows f := ∃ g, a.cast f = b.cast g
  zero X Y := ⟨0,(a.cast_zero X Y).trans (b.cast_zero X Y).symm⟩
  neg := by
    rintro X Y f ⟨g,h⟩
    exact ⟨-g,(a.cast_neg f).trans (by erw [h,b.cast_neg])⟩
  add := by
    rintro X Y f g ⟨p,h⟩ ⟨q,e⟩
    exact ⟨p+q,(a.cast_add f g).trans (by erw [h,e,b.cast_add])⟩
  seq := by
    rintro X Y Z f g ⟨p,h⟩ ⟨q,e⟩
    exact ⟨p ≫ₐ q,(a.cast_seq f g).trans (by erw [h,e,b.cast_seq])⟩
  id X := ⟨_,(a.cast_aid X).trans (b.cast_aid X).symm⟩
  fst _ _ := wide_map a b _
  snd _ _ := wide_map a b _
  inl _ _ := wide_map a b _
  inr _ _ := wide_map a b _

private theorem closed : letI := i.imageTensor; (wide a b).TensorClosed := by
  let := i.imageTensor
  refine ⟨?_,fun _ _ _ => ⟨wide_map a b _,wide_map a b _⟩,
    fun _ _ => ⟨wide_map a b _,wide_map a b _⟩,
    fun _ => ⟨wide_map a b _,wide_map a b _⟩,
    fun _ => ⟨wide_map a b _,wide_map a b _⟩⟩
  rintro X Y Z W f g ⟨p,h⟩ ⟨q,e⟩
  exact ⟨j.tm p q,(a.cast_tm f g).trans (by erw [b.cast_tm,h,e])⟩

private def cat : Ac := (wide a b).cat

private local instance : Tensor (cat a b) :=
  letI := i.imageTensor
  haveI : (wide a b).TensorClosed := closed a b
  inferInstanceAs (Tensor (wide a b).cat)

private def w : TFun N (cat a b) where
  toAF := (wide a b).lift i.toImage (fun _ _ => wide_map a b)
  mul _ _ := IsoA.refl _
  unit := IsoA.refl _
  mul_nat f g := by
    apply StrictTFun.mul_nat
    exact Subtype.ext (i.tm_map f g).symm
  assoc _ _ _ := by apply StrictTFun.assoc; rfl
  braid _ _ := by apply StrictTFun.braid; rfl
  lunit _ := by apply StrictTFun.lunit; rfl
  runit _ := by apply StrictTFun.runit; rfl

private theorem mkArm {H : Ac.{0}} [Tensor H] (u : TFun N H)
    (F : ∀ {X Y : N}, Mor (w a b X) (w a b Y) → Mor (u X) (u Y))
    (map : ∀ {X Y} (f : Mor X Y), F ((w a b).map f) = u.map f)
    (seq : ∀ {X Y Z} (f : Mor (w a b X) (w a b Y)) (g : Mor (w a b Y) (w a b Z)),
      F (f ≫ₐ g) = F f ≫ₐ F g)
    (add : ∀ {X Y} (f g : Mor (w a b X) (w a b Y)), F (f+g) = F f + F g)
    (tm : ∀ {X Y Z W} (f : Mor (w a b X) (w a b Y)) (g : Mor (w a b Z) (w a b W)),
      F (X := X ⊗ₒ Z) (Y := Y ⊗ₒ W) (f ⊗ₐ g) = u.tm (F f) (F g)) :
    ∃ e : Arm (w a b) u, ∀ {X Y} (f : Mor (w a b X) (w a b Y)), e.cast f = F f := by
  let v : TFun (cat a b) H := {
    obj X := u X
    map := F
    map_aid := fun (X : N) => by erw [← (w a b).map_aid X,map,u.map_aid]
    map_seq := seq
    map_add := add
    mul := u.mul
    unit := u.unit
    mul_nat := fun f g => by
      erw [tm f g]
      exact (u.mul_tm _ _).symm
    assoc := fun (X Y Z : N) => by
      erw [map (tAssoc X Y Z).hom]
      exact u.assoc ..
    braid := fun (X Y : N) => by
      erw [map (tBraid X Y).hom]
      exact u.braid ..
    lunit := fun (X : N) => by
      erw [map (tLUnit X).hom]
      exact u.lunit ..
    runit := fun (X : N) => by
      erw [map (tRUnit X).hom]
      exact u.runit ..
  }
  let t : TI ((w a b).seq v) u := {
    app _ := IsoA.refl _
    natural := fun f => by erw [IsoA.refl_hom,IsoA.refl_hom,Mor.seq_aid,Mor.aid_seq]; exact map f
    mul := fun X Y => by
      change ((u.mul X Y).hom ≫ₐ v.map (aid _)) ≫ₐ aid _ =
        aid _ ⊗ₐ aid _ ≫ₐ _
      erw [v.map_aid,Mor.seq_aid,Mor.seq_aid,tMap_aid,Mor.aid_seq]
    unit := by
      change (u.unit.hom ≫ₐ v.map (aid _)) ≫ₐ aid _ = _
      erw [v.map_aid,Mor.seq_aid,Mor.seq_aid]
  }
  exact ⟨⟨v,t⟩,fun _ => (Mor.aid_seq _).trans (Mor.seq_aid _)⟩

theorem nonempty (hb : b.leg.Faithful) : Nonempty (Overlap a b) := by
  obtain ⟨u,hu⟩ := mkArm a b i (fun f => f.val)
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hall : ∀ (X Y) (f : Mor (w a b X) (w a b Y)), ∃ g : Mor (j X) (j Y), a.cast (X := X) (Y := Y) f.val = b.cast g :=
    fun _ _ f => f.property
  choose F hF using hall
  obtain ⟨v,hv⟩ := mkArm a b j (fun f => F _ _ f)
    (fun f => b.cast_inj hb (by rw [← hF,b.cast_map]; exact a.cast_map f))
    (fun f g => b.cast_inj hb (by rw [b.cast_seq, ← hF, ← hF, ← hF]; exact a.cast_seq ..))
    (fun f g => b.cast_inj hb (by rw [b.cast_add, ← hF, ← hF, ← hF]; exact a.cast_add ..))
    (fun f g => b.cast_inj hb (by erw [b.cast_tm, ← hF, ← hF, ← hF]; exact a.cast_tm ..))
  exact ⟨{
    L := cat a b
    wire := w a b
    left := u
    right := v
    cast := fun f => by rw [hu,hv,hF]
    lift := fun h e => ⟨⟨_,h,e⟩,hu _⟩
  }⟩

end Overlap

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
