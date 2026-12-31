module

public import OAI.NumberTheory.Langlands.EN.EntropyGeo
public import OAI.NumberTheory.Langlands.Groupoid
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
public import OAI.NumberTheory.Langlands.RowCore
public import OAI.NumberTheory.Langlands.PosReal

/-! # Embedding entropy geometry into a local metric system -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.EN

open Lab

variable {K : LabelKit} {C : Ac} [Tensor C] [Rows C]

/-- A print of a geometry in the metric system, preserving squared
distances up to multiplier `t`. -/
structure Print (G : Geo K) (S : LMS C) (F : SGFun K.groupoid (Row.core C))
    (t : PosReal) where
  app {A} : State G A → S (F.row A)
  dist_sq {A} (x y : State G A) : dist (app x) (app y) ^ 2 = t.val * dist x y ^ 2
  map_zero (A) : app (0 : State G A) = 0
  centered {A} (x : State G A) : S.Centered (app x)
  map_push {A B} (e : Gate A B) (x) : app (push e x) = S.act (F.iso e) (app x)
  map_tens {A B} (x : State G A) (y : State G B) :
    app (x ⊗ₑ y) = S.act (F.mulIso A B) (S.mul (app x) (app y))

namespace Print

variable {G : Geo K} {S : LMS C} {F : SGFun K.groupoid (Row.core C)} {t : PosReal}

instance : CoeFun (Print G S F t) (fun _ => ∀ {A}, State G A → S (F.row A)) :=
  ⟨app⟩

attribute [coe] app
attribute [simp] map_zero

/-- Ambient thermal line. -/
def line (P : Print G S F t) (A) (r) := P (anchor G A r)

end Print
end OAI.NumberTheory.Langlands.EN
