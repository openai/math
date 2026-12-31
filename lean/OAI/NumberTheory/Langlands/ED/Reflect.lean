module

public import OAI.NumberTheory.Langlands.ED.Pencil
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.ED.Target.TargetBasic

/-!
# Reflecting pencil modules
-/

public section

namespace OAI.NumberTheory.Langlands.ED

open scoped Ac
open bip

variable {C D : Ac}

/-- Faithful, respects scalars, reflects short exact sequences. -/
structure Target.Reflects (T : Target C) (T' : Target D) (F : AF C D) : Prop where
  faithful : F.Faithful
  linear : ∀ a X, F.map (T.scalar a X) = T'.scalar a (F X)
  of_short {X Y Z} {i : Mor X Y} {p : Mor Y Z} :
    T'.short (F.map i) (F.map p) → T.short i p

variable {T : Target C} {T' : Target D} {F : AF C D}

theorem Target.Reflects.bip (r : T.Reflects T' F) (e : T'.Effective)
    {X Y Z} {i j : Mor X Y} {p q : Mor Y Z}
    (s : T'.short (lift (F.map i) (F.map j)) (desc (F.map p) (F.map q))) :
    T.short (lift i j) (desc p q) := by
  apply r.of_short
  apply e.iso s (.refl _) (F.bipIso Y Y).symm (.refl _)
  · rw [← F.bipIso_lift]; simp
  · simp [F.bipIso_desc]

variable [Division] {d : Type} [Fintype d]
variable {U : Set (Width d)} {A : Diagram d C}

theorem IsPencil.reflect (h : IsPencil T' U (A.post F))
    (e : T'.Effective) (r : T.Reflects T' F) :
    IsPencil T U A where
  domain := h.domain
  id W hw := r.faithful ((h.id W hw).trans (F.map_aid _).symm)
  comp _ _ _ hw hv ht f g := r.faithful ((h.comp hw hv ht f g).trans (F.map_seq ..).symm)
  add _ _ hw hv f g := r.faithful ((h.add hw hv f g).trans (F.map_add ..).symm)
  scalar W hw a := r.faithful ((h.scalar W hw a).trans (r.linear ..).symm)
  pencil W hw i := by
    apply r.bip e
    rw [F.map_neg]
    exact h.pencil W hw i

end OAI.NumberTheory.Langlands.ED
