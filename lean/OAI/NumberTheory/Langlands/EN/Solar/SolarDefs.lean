module

public import OAI.NumberTheory.Langlands.EN.SunMap.SunDefs
public import OAI.NumberTheory.Langlands.EN.EntropyGeo

/-!
# Solar specialization between entropy geometries

`R : Solar G H` commutes with gates, products and temperature, and is
a norm-preserving contraction. `R.J` pairs the direction of a point in the
source cone with a target reference.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit}

/-- A solar specialization. -/
structure Solar (G H : Geo K) where
  app {A : Lab K} : State G A → State H A
  norm {A : Lab K} (x : State G A) : dist (app x) 0 = dist x 0
  dist_le {A : Lab K} (x y : State G A) : dist (app x) (app y) ≤ dist x y
  map_push {A B : Lab K} (e : Gate A B) (x) : app (push e x) = push e (app x)
  map_tens {A B : Lab K} (x : State G A) (y : State G B) :
    app (x ⊗ₑ y) = app x ⊗ₑ app y
  map_warm {A : Lab K} (x : State G A) (t : ℝ) : app (warm x t) = warm (app x) t

namespace Solar

variable {G H : Geo K} {A : Lab K}

instance : CoeFun (Solar G H) (fun _ => {A : Lab K} → State G A → State H A) :=
  ⟨fun R => @app _ _ _ R⟩
attribute [coe] app

/-- Individual sun map. -/
def atLab (R : Solar G H) (A : Lab K) : SunMap (State G A) (State H A) :=
  ⟨fun x => R x, R.norm, R.dist_le⟩

/-- Solar direction, on a point of the source cone. -/
abbrev dir (R : Solar G H) (x : State G A) : Tits (State H A) :=
  (R.atLab A).dir x

/-- Solar pairing. -/
abbrev J (R : Solar G H) (x : State G A) (z : State H A) : ℝ :=
  (R.atLab A).J x z

/-- Identity specialization. -/
def id (G : Geo K) : Solar G G where
  app x := x
  norm _ := rfl
  dist_le _ _ := le_rfl
  map_push _ _ := rfl
  map_tens _ _ := rfl
  map_warm _ _ := rfl

end Solar
end OAI.NumberTheory.Langlands.EN
