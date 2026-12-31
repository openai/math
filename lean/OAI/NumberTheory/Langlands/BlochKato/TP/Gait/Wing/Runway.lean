module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Trip
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing.Yard
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Echo.Track.Track

/-! Install Dial and Track data for Echo. -/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing

open scoped Echo.High

open Echo Studio Scale

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

def dial (x y : ℕ) (l : ℕ → Label K) (k : ℕ → ℕ) (I : Batch) : Dial K I where
  x := x
  y := y
  p n := dy (k n)
  index := pace I k
  e n _ := (l n).e
  E := path I l

open scoped Classical in
@[no_expose]
def radius {I : ℕ → Type} (f : ∀ n, I n → ℝ) : HB I :=
  if h : RowQP f then HB.mk f h else 0

lemma radius_draw {I : ℕ → Type} {f : ∀ n, I n → ℝ} (h : RowQP f) :
    Draw (radius f) f := by
  rw [radius, dite_eq_left h]
  exact HB.draw_mk ..

variable (d : Desk K) {J : Type} (r : Radar K J)
  (x y : ℕ) (l : ℕ → Label K) (k : ℕ → ℕ) (I : Batch)

def route : Trip K I :=
  ⟨d, x, y, l, k, radius ((dial x y l k I).span r)⟩

def track : Track K I where
  toDial := dial x y l k I
  a := d.Page I x k
  b := d.Page I y (following l k)
  g := (route d r x y l k I).g
  w := (route d r x y l k I).w
  v := (route d r x y l k I).v
  ar n _ := rect (d.page x (k n))
  br n _ := rect (d.page y (following l k n))
  gr n _ := rect (bank d x y (k n) (r.span (dy (k n)) (l n).e))
  wr n _ := rect (wharf d x y (l n) (k n))
  vr n _ := rect (yard d x y (l n) (k n) (r.span (dy (k n)) (l n).e))

lemma route_run {d : Desk K} {x y : ℕ} {l : ℕ → Label K} {k}
    (v : d.Valid) (xy : x ≠ y) (hd : Drive l k) :
    (route d r x y l k I).Run := by
  refine ⟨⟨v, xy, hd⟩, ?_⟩
  let f := (dial x y l k I).span r
  change 0 ≤ radius f
  classical
  by_cases e : RowQP f
  · exact ((draw_zero (X := HB I)).le (radius_draw e)).mpr
      (Filter.Eventually.of_forall fun _ _ => r.span_nonneg ..)
  · rw [radius, dite_eq_right e]

end OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Wing
