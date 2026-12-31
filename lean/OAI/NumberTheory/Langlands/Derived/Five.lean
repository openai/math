module

public import OAI.NumberTheory.Langlands.StableFF
import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-! Five-lemma with two localized versions (cf. `StableFF`). -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Derived

open CategoryTheory Limits

variable {C D : TriCat.{0}}

variable {F : C ⥤ D} (q : TriCat.Exact F)
    {W X Y Z U V : C} {u : X ⟶ Y} {v : Y ⟶ Z}

include q

lemma lift_five (t : C.tri u v) (z : BijHom F Z W) {a : F.obj Y ⟶ F.obj W}
    (h : F.map u ≫ a = 0) :
    ∃ b, F.map b = a := by
  obtain ⟨b, rfl⟩ := (q t).desc h
  obtain ⟨b, rfl⟩ := z.2 b
  exact ⟨_, F.map_comp v b⟩

lemma clear_five (t : C.tri u v) (s : C.susp X U)
    (z : BijHom F Z W) (uu : BijHom F U W)
    {a : Y ⟶ W} (h : u ≫ a = 0) (ha : F.map a = 0) : a = 0 := by
  obtain ⟨w, t'⟩ := t.rot s
  obtain ⟨b, rfl⟩ := t.desc h
  rw [Functor.map_comp] at ha
  obtain ⟨c, hc⟩ := (q t').desc ha
  obtain ⟨c, rfl⟩ := uu.2 c
  rw [← Functor.map_comp] at hc
  rw [← z.1 hc, ← Category.assoc, t'.comp, zero_comp]

variable [F.Additive]

lemma five (e : C.ext X Y Z) (s : C.susp X U) (r : C.susp V Z)
    (x : BijHom F X W) (z : BijHom F Z W) (u : BijHom F U W) (v : BijHom F V W) :
    BijHom F Y W := by
  obtain ⟨f, g, t⟩ := e
  constructor
  · intro a b h
    have h0 : F.map (a-b) = 0 := by rw [F.map_sub, h, sub_self]
    exact sub_eq_zero.mp (clear_five q t s z u
      (x.1 (by rw [F.map_comp, h0, comp_zero, F.map_zero])) h0)
  · intro a
    obtain ⟨d, t'⟩ := t.rot' r
    obtain ⟨b, hb⟩ := x.2 (F.map f ≫ a)
    have h : d ≫ b = 0 :=
      v.1 (by rw [F.map_comp, hb, ← Category.assoc, (q t').comp, zero_comp, F.map_zero])
    obtain ⟨b, rfl⟩ := t'.desc h
    have h : F.map f ≫ (a - F.map b) = 0 := by
      rw [Preadditive.comp_sub, ← F.map_comp, hb, sub_self]
    obtain ⟨c, hc⟩ := lift_five q t z h
    exact ⟨c+b, by rw [F.map_add, hc, sub_add_cancel]⟩

lemma five_right (e : C.ext X Y Z) (s : C.susp X U) (r : C.susp V Z)
    (x : BijHom F W X) (z : BijHom F W Z) (u : BijHom F W U) (v : BijHom F W V) :
    BijHom F W Y := by
  let : (show C.op ⥤ D.op from F.op).Additive :=
    ⟨fun {_ _ _ _} => Quiver.Hom.unop_inj (F.map_add ..)⟩
  exact (bijHom_op ..).mp (five (C := C.op) (D := D.op) q.op e.op r.op s.op
    ((bijHom_op ..).mpr z) ((bijHom_op ..).mpr x)
    ((bijHom_op ..).mpr v) ((bijHom_op ..).mpr u))

end OAI.NumberTheory.Langlands.Derived
