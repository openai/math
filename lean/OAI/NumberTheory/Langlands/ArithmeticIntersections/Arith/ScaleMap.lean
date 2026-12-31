module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scale

/-! # Scaling as tensor map -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable (R : Arith) (c : {x : ℝ // 0 < x})

/-- Strict identity tensor map across scaling. -/
def scaleMap : TMap R (R.scale c) :=
  { c := AF.id R.C
    g := AF.id R.G
    fiber := AI.refl R.η
    exactC := (Map.id R).exactC
    exactG := (Map.id R).exactG
    isBundle := fun {_} h => ⟨h.detectInto⟩
    tc := (Map.id R).tc
    tg := (Map.id R).tg
    fiber_mul := (Map.id R).fiber_mul
    fiber_unit := (Map.id R).fiber_unit }

def unscaleMap : TMap (R.scale c) R :=
  { c := AF.id R.C
    g := AF.id R.G
    fiber := AI.refl R.η
    exactC := (Map.id R).exactC
    exactG := (Map.id R).exactG
    isBundle := fun {_} h => ⟨h.detectInto⟩
    tc := (Map.id R).tc
    tg := (Map.id R).tg
    fiber_mul := (Map.id R).fiber_mul
    fiber_unit := (Map.id R).fiber_unit }

theorem scaleMap_iso (A : R.Bundle) : ((R.scaleMap c).bundle A).iso = A.iso :=
  Map.id_bundle_iso A

theorem scaleMap_bundle (A : R.Bundle) : (R.scaleMap c).bundle A = A.scale c :=
  congrArg (fun i => {A.scale c with iso := i}) (scaleMap_iso R c A)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
