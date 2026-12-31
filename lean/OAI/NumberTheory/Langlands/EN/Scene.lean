module

public import OAI.NumberTheory.Langlands.EN.Errors
public import OAI.NumberTheory.Langlands.ALab.Rows
public import OAI.NumberTheory.Langlands.Arrows.Scene

/-!
# Emitter arrow systems

Organization for P7 wave-entropy EN4–6. We consider a small family
of labels and all their biproducts (`P.rows`). The lattices `Em`
organize into an arrow system: `arr` means emission along the
representing map *in reverse*. We include approximately additive
maps modulo small error (`P.N` specifies the notion of smallness).

See `OAI.NumberTheory.Langlands.Arrows.Scene`. Users can take `[EmSceneTheorem]`,
which also implies the metric theorem.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.EN

open ALab Arrows

variable {K : LabelKit}

/-- Emitter arrow structure. -/
structure EmArrow (G : Geo K) [EmCore G] (P : Plan K) where
  sys : ArrowSys (fun X => Em G (P.label X))
  grading : sys.Grading (fun _ => rk)
  arr_dual {X Y} (f : Approx P.N (P.label X) (P.label Y))
    (x : Em G (P.label X)) (y : Em G (P.label Y)) :
    sys.arr y (P.dual X Y f) x ↔ Emit _ f.toMap x.state y.state
  pair {X Y} (x : Em G (P.label X)) (y : Em G (P.label Y)) :
    sys.pair x y = x.pair y
  fst {X Y} (x : Em G (P.label (bip X Y))) :
    sys.fst x = x.ker (.right (P.label X) (P.label Y))
  ker {X Y} (x : Em G (P.label (bip X Y))) :
    sys.ker x = x.quot (.right (P.label X) (P.label Y))

/-- The emitter scene theorem. -/
class EmSceneTheorem : Prop extends EmErrorTheorem where
  arrow {K : LabelKit} (G : Geo K) [Control G] [Split G] (P : Plan K) (hr : RatesOK G P.N) :
    Nonempty (EmArrow G P)

variable [EmSceneTheorem] (G : Geo K) [Control G] [Split G]
variable (P : Plan K) (hr : RatesOK G P.N)

/-- Chosen arrow data. -/
def emArrow (hr : RatesOK G P.N) : EmArrow G P :=
  Classical.choice (EmSceneTheorem.arrow G P hr)

/-- Emitter scene on the given rows. -/
@[instance_reducible]
def emScene (hr : RatesOK G P.N) : Scene P.rows where
  P X := Em G (P.label X)
  rk_zero _ := Em.rk_zero
  arrow := (emArrow G P hr).sys
  grading := (emArrow G P hr).grading
  origin {X Y} f := by
    obtain ⟨f, rfl⟩ := P.dual_surjective _ _ f
    rw [(emArrow G P hr).arr_dual]
    simpa using emit_anchor G _ f.toMap (le_refl 0)
  arr_shift {X Y x y f} s := by
    obtain ⟨f, rfl⟩ := P.dual_surjective _ _ f
    rw [(emArrow G P hr).arr_dual, (emArrow G P hr).arr_dual]
    exact fun h => h.warm s

namespace emScene

open Geometry.Langlands

theorem arr_dual {X Y} (f : Approx P.N (P.label X) (P.label Y))
    (x : Em G (P.label X)) (y : Em G (P.label Y)) :
    (emScene G P hr).arrow.arr y (P.dual X Y f) x ↔ Emit _ f.toMap x.state y.state :=
  (emArrow G P hr).arr_dual ..

theorem pair {X Y} (x : Em G (P.label X)) (y : Em G (P.label Y)) :
    (emScene G P hr).arrow.pair x y = x.pair y :=
  (emArrow G P hr).pair ..

theorem fst {X Y} (x : Em G (P.label (bip X Y))) :
    (emScene G P hr).arrow.fst x = x.ker (.right (P.label X) (P.label Y)) :=
  (emArrow G P hr).fst ..

theorem ker {X Y} (x : Em G (P.label (bip X Y))) :
    (emScene G P hr).arrow.ker x = x.quot (.right (P.label X) (P.label Y)) :=
  (emArrow G P hr).ker ..

theorem anchor (X) (t : ℝ) :
    (emScene G P hr).anchor X t = Em.c G (P.label X) t := rfl

instance [IsCone G] : (emScene G P hr).IsCone where
  cone X := inferInstanceAs (BTCone (Em G _))
  arr_dilate {X Y x y f s} hs := by
    obtain ⟨f, rfl⟩ := P.dual_surjective _ _ f
    rw [arr_dual, arr_dual, Em.state_dilate, Em.state_dilate]
    exact fun h => Em.emit_dilation h s

end emScene
end OAI.NumberTheory.Langlands.EN
