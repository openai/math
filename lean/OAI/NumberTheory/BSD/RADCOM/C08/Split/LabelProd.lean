module
public import OAI.NumberTheory.BSD.RADCOM.C08.Split.Label
public import OAI.NumberTheory.BSD.RADCOM.C06.Split.Triangle

/-!
# Slots and product identities
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Split
open Sheet Ob Arr Label

namespace Slot

variable {C : Sheet} [C.Tensor] [C.Rectangle] {X Y Z : C.Ob}

/-- Last two slots in a triple. -/
def last (X Y Z : C.Ob) : Slot (Y * Z) (X * Y * Z) :=
  (ofEq (mul_assoc ..).symm).comp (left X _)

variable [C.Length] [C.ProductLength]
  {G : Type*} [MeasurableSpace G]


section
variable [C.Ranked]

theorem proj_lab (s : Slot X Y) (L : Label X.End G) (A : Set G) :
    (s.lab L).proj A = (s.op (L.event A)).arr := by rw [Label.proj, event_lab]

section
variable [Nonempty G]

theorem ofEq_lab (h : X = Y) (L : Label X.End G) :
    (ofEq h).lab L = L.rehost Y := by cases h; simp

theorem ofIso_lab (a : C.Arr) (h : a :ₒ X ⟶ Y) (i : a.Iso) (L : Label X.End G) :
    (ofIso a h i).lab L = L.push Y a := by
  refine ext_proj' fun A => ?_
  rw [proj_lab, arr_ofIso_op, arr_event, L.proj_push_iso h i]

theorem right_lab (L : Label X.End G) (Y : C.Ob) :
    (right X Y).lab L = L.tensorRight Y :=
  ext_proj' fun _ => by simp [proj_lab]

theorem left_lab (X : C.Ob) (L : Label Y.End G) :
    (left X Y).lab L = L.tensorLeft X :=
  ext_proj' fun _ => by simp [proj_lab]

theorem last_lab (X : C.Ob) (L : Label (Y * Z).End G) :
    (last X Y Z).lab L = (L.tensorLeft X).rehost _ := by
  rw [last, comp_lab, ofEq_lab, left_lab]

theorem mid_lab (Y : C.Ob) (L : Label (X * Z).End G) :
    (mid X Y Z).lab L = L.insertFactor Y := by
  rw [mid, comp_lab, ofIso_lab, right_lab]; rfl

end


theorem triangle [Group G] (L : Label (X * Y).End G) (M : Label (Y * Z).End G)
    (N : Label (X * Z).End G) :
    L.Triangle M N ↔
      IsProd ((right _ Z).lab L) ((last X Y Z).lab M) ((mid X Y Z).lab N) := by
  rw [right_lab, last_lab, mid_lab]; rfl

theorem splits [Group G] (L : Label (X * X).End G) (M : Label X.End G) :
    L.Splits M ↔ IsProd ((right X X).lab M) L ((left X X).lab M) := by
  rw [right_lab, left_lab]; rfl

theorem lab_fst {H : Type*} [MeasurableSpace H] (s : Slot X Y) (J : Label X.End (G × H)) :
    s.lab J.fst = (s.lab J).fst := s.lab_map _ measurable_fst

theorem lab_snd {H : Type*} [MeasurableSpace H] (s : Slot X Y) (J : Label X.End (G × H)) :
    s.lab J.snd = (s.lab J).snd := s.lab_map _ measurable_snd

theorem lab_inv [Inv G] [MeasurableInv G] (s : Slot X Y) (L : Label X.End G) :
    s.lab L.inv = (s.lab L).inv := s.lab_map _ measurable_inv

theorem lab_prod [Mul G] [MeasurableMul₂ G] (s : Slot X Y)
    {L M N : Label X.End G} (h : IsProd L M N) :
    IsProd (s.lab L) (s.lab M) (s.lab N) := h.post s.continuous_op


end

variable [C.Complete] [StandardBorelSpace G]

theorem lab_prod_iff [Mul G] [MeasurableMul₂ G] (s : Slot X Y) (hY : 0 < Y.rk)
    {L M N : Label X.End G} :
    IsProd (s.lab L) (s.lab M) (s.lab N) ↔ IsProd L M N :=
  ⟨fun h => IsProd.of_post h s.continuous_op (s.inj hY), s.lab_prod⟩

theorem lab_pair {H : Type*} [MeasurableSpace H] [StandardBorelSpace H] (s : Slot X Y)
    {L : Label X.End G} {M : Label X.End H} (h : L.Commutes M) :
    s.lab (L.pair M) = (s.lab L).pair (s.lab M) := by
  symm
  apply pair_eq
  · rw [← lab_fst, fst_pair h]
  · rw [← lab_snd, snd_pair h]

end Slot

end OAI.NumberTheory.BSD.RADCOM.Split
