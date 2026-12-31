module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Cohom.Film.Chart.Pass

/-!
# Chart system
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Cohom

open scoped Ac Topology ENNReal
open CategoryTheory.Langlands.Arrow CategoryTheory.Langlands.Prolongation Filter

namespace Film

open CategoryTheory.Langlands

open Page Shot ArithmeticIntersections Arith

variable [Serre.Available.{0}]
  {H : Ac.{0}} [Abel H] [Measured H] [Tensor H] [TensorMeasured H]
  {R : Arith}
  {i : TFun H R.C} {t : CohomTape H} (k : Film i t)

/-- Which chart is at the source? false = left. -/
def side : Bool → Page | false => left | true => right
def edge (d : Anchor) : Bool → Nat.Primes | false => d.p | true => d.q

omit [Serre.Available.{0}] in
theorem span_side (b : Bool) (w n) : (side b).span w n = w + n := by cases b <;> rfl

omit [Serre.Available.{0}] in
theorem toBoth (b : Bool) (w n) : (side b).span w n ≤ both.span w n := by
  rw [span_side]; exact margin ..

structure Shelf (d : Anchor) where
  c : ∀ w r, k.Chart d r w
  proj : ∀ w r, Projection i (incT H) (c w r).F
  ok : ∀ w r, (c w r).Projects (proj w r)
  res : ∀ w b, AT (c w (side b)).F (c w both).F
  passes_res : ∀ w b, (c w (side b)).Passes (c w both) (edge d (!b)) (res w b)
  rad : Nat.Primes → ∀ r {u v}, u ≤ v → AT (c u r).F (c v r).F
  passes_rad : ∀ p r {u v} (h : u ≤ v), (c u r).Passes (c v r) p (rad p r h)

namespace Shelf
variable {k} {d : Anchor} (s : k.Shelf d) (r : Page)

theorem rad_id (p w Y) : (s.rad p r (le_refl w)).app Y = aid _ := by
  refine k.test _ (.id _) (s.c w r).exact (s.c w r).exact ?_ Y
  intro X
  exact (s.passes_rad p r le_rfl X).eq (Shot.id _)
    (fun n => by rw [k.step_id]; exact tMap_aid .. )

theorem rad_trans (p) {u v w} (h : u ≤ v) (h' : v ≤ w) (Y) :
    (s.rad p r h).app Y ≫ₐ (s.rad p r h').app Y = (s.rad p r (h.trans h')).app Y := by
  refine k.test ((s.rad p r h).seq (s.rad p r h')) _ (s.c u r).exact (s.c w r).exact ?_ Y
  intro X
  exact ((s.passes_rad p r h X).seq (s.passes_rad p r h' X)).eq (s.passes_rad _ _ _ X)
    (fun n => (wr_seq ..).symm.trans <| congrArg (· ▷ₐ X)
      (k.step_trans _ _ _ _ (r.mono h n) (r.mono h' n)))

theorem rad_comm (p q) {u v w z} (h : u ≤ v) (h' : u ≤ w)
    (he : u + z = v + w) (Y) :
    (s.rad p r h).app Y ≫ₐ (s.rad q r (show v ≤ z by linarith)).app Y =
      (s.rad q r h').app Y ≫ₐ (s.rad p r (show w ≤ z by linarith)).app Y :=
  (s.passes_rad p r h).compare (s.passes_rad q r _) (s.passes_rad q r h')
    (s.passes_rad p r _) (r.mono h) (r.mono h') (r.grid he) Y

theorem rad_res (p b) {u v} (h : u ≤ v) (Y) :
    (s.rad p (side b) h).app Y ≫ₐ (s.res v b).app Y =
      (s.res u b).app Y ≫ₐ (s.rad p both h).app Y :=
  (s.passes_rad p _ h).compare (s.passes_res v b) (s.passes_res u b)
    (s.passes_rad p _ h) ((side b).mono h) (toBoth b u)
    (fun n => by rw [span_side,span_side]; unfold span;ring) Y

theorem rad_pf (p) {u v} (h : u ≤ v) :
    (s.proj u r).Compatible (s.proj v r) (s.rad p r h) :=
  (s.passes_rad p r h).pf (s.ok _ _) (s.ok _ _)

theorem res_pf (w b) :
    (s.proj w (side b)).Compatible (s.proj w both) (s.res w b) :=
  (s.passes_res w b).pf (s.ok _ _) (s.ok _ _)

end Shelf

end Film
end OAI.NumberTheory.Langlands.FundamentalCurve.Cohom
