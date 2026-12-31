module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Charge
public import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
import OAI.NumberTheory.Langlands.PriceCuts

/-!
Reading a determinant triple along an enhanced equivalence.
So we can have an itinerary on some representative of D⁺,
and immediately read it also at D⁺ by prepending
an authentic comparison equivalence.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open CategoryTheory DG SatakeEq

variable {A B : DGCat.{0}} [Stable A] [Stable B] {Z V : Type*} {n : ℕ}

def atBase (u : (Fin n → Z) → (B ⟶ B)) (y : B.Obj → ℂ) :
    Triple Z n where
  D := B.triCat
  move X g := (u g).h.obj X
  y := y

variable (e : A ⟶ B) [IsIso e] (u : (Fin n → Z) → (B ⟶ B)) (y : B.Obj → ℂ)

def prefixed : Triple Z n where
  D := A.triCat
  move X g := (inv e).h.obj ((u g).h.obj (e.h.obj X))
  y X := y (e.h.obj X)

variable [Group Z]

lemma prefixed_good (h : (atBase u y).Good) :
    (prefixed e u y).Good where
  move_iso i g := ⟨(inv e).h.mapIso ((u g).h.mapIso (e.h.mapIso i))⟩
  move_one X := ⟨(inv e).h.mapIso (h.move_one _).some ≪≫ ((DMap.hUnit e).app X).symm⟩
  move_mul X g k := ⟨(inv e).h.mapIso ((u k).h.mapIso ((DMap.hCounit e).app _) ≪≫
    (h.move_mul _ _ _).some)⟩
  charge := by
    rintro _ _ _ ⟨_,_,c⟩
    exact h.charge ⟨_,_,e.exact c⟩
  nonzero := by
    obtain ⟨X,q⟩ := h.nonzero
    exact ⟨(inv e).h.obj X,(h.charge.iso ((DMap.hCounit e).app X)).trans_ne q⟩

variable (w : (Fin n → Z) → ℝ)

lemma prefixed_reading (h : (atBase u y).Good) (X) :
    (prefixed e u y).m w X = (atBase u y).m w (e.h.obj X) :=
  funext fun _ => congrArg (_ * ·) (h.charge.iso ((DMap.hCounit e).app _))

theorem prefixed_equations [TopologicalSpace Z] {d : PlacementData Z V} {r}
    (h : (atBase u y).Equations w d r) :
    (prefixed e u y).Equations w d r := by
  obtain ⟨p,l,s,t⟩ := h.interp
  refine ⟨prefixed_good _ _ _ h.toGood,p,l,fun _ => ?_,fun _ => ?_⟩
  · rw [prefixed_reading _ _ _ _ h.toGood]; exact s _
  · rw [prefixed_reading _ _ _ _ h.toGood]; exact t _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
