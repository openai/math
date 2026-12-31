module

public import OAI.NumberTheory.Langlands.DG.Colim
public import OAI.NumberTheory.Langlands.DG.Restrict

/-! Universal property with marks. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.ShapeDiagram

open PreShape

theorem data_injective {K L : PreShape} : Function.Injective (@Hom.toHomData K L) := by
  rintro ⟨a,_⟩ ⟨b,_⟩ h
  obtain rfl : a = b := h
  rfl

variable (D : ShapeDiagram)

def inc (i) : (D.K i).Hom D.colim :=
  .ofMarked (D.leg i) fun _ => D.leg_marked

theorem inc_glue {i} (e : D.E i) : (D.inc _).raw.comp (D.f e) = (D.inc i).raw :=
  data_injective (D.leg_f e)

variable {L : Shape}

theorem uniq_inc {r s : D.colim.Hom L}
    (h : ∀ i, r.comp (D.inc i) = s.comp (D.inc i)) : r = s :=
  Shape.Hom.raw_injective (D.uniq fun i =>
    congrArg (fun t => t.raw.toHomData) (h i))

variable (j : ∀ i, (D.K i).Hom L)

def Cone : Prop :=
  ∀ i (e : D.E i), (j _).raw.comp (D.f e) = (j i).raw

theorem compatible (h : D.Cone j) : D.Compatible (fun i => (j i).raw) :=
  fun i e => congrArg Hom.toHomData (h i e)

def bindRaw (h : D.Cone j) : D.colim.RawHom L :=
  D.desc _ (D.compatible j h)

theorem bindRaw_inc (h : D.Cone j) (i) :
    (D.bindRaw j h).comp (D.inc i).raw = (j i).raw :=
  data_injective (D.desc_leg _ (D.compatible j h) i)

def bind (h : D.Cone j) : D.colim.Hom L where
  toHom := D.bindRaw j h
  inv a ha _ g := by
    refine ShapeSpan.Mark.rec (S := D.span)
      (motive := fun _ he => CategoryTheory.IsIso
        (g.arm ((D.bindRaw j h).arrow (D.colim.arrow he))))
      ?_ ha
    intro i x y z hz
    change CategoryTheory.IsIso
      (g.arm (((D.bindRaw j h).comp (D.inc i).raw).arrow ((D.K i).arrow hz)))
    rw [bindRaw_inc]
    exact (j i).inv z hz g

theorem bind_inc (h : D.Cone j) (i) : (D.bind j h).comp (D.inc i) = j i :=
  Shape.Hom.raw_injective (D.bindRaw_inc j h i)

end OAI.NumberTheory.Langlands.DG.ShapeDiagram
