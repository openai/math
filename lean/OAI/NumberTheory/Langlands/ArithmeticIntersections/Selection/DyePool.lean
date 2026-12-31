module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Dyadic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Pool
import OAI.NumberTheory.Langlands.PosReal.Additive
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.CAT0Basic

/-! # The maximal pool of clean families -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

open EN Lab _root_.Filter Topology

variable {K L : LabelKit} {G : Geo L} {R : Grid K L}

namespace Grid

variable {A : Lab K} {x y : ∀ t, State G (R.part t A)}

theorem Consistent.interp (hx : R.Consistent x) (hy : R.Consistent y) (r) :
    R.Consistent (fun t => interp (x t) (y t) r) :=
  (hx.and hy).mono fun _ h => by rw [← interp_tens, push_interp, h.1, h.2]

theorem Consistent.dilate [IsCone G] (hx : R.Consistent x) (r) :
    R.Consistent (fun t => dilate r (x t)) :=
  hx.mono fun _ h => by rw [← dilate_tens, push_dilate, h]

theorem Consistent.clean {D : Dye G} (hx : R.Consistent x) {t}
    (ht : D.clean (x t)) (s) : D.clean (x s) := by
  refine PosReal.face (p := fun a => D.clean (x a)) ?_ ht s
  intro a b
  rw [← hx.add, D.clean_push]
  exact ⟨D.clean_factor _ _ _ _ (hx.square a) (hx.square b), fun ⟨h,k⟩ => D.clean_tens h k⟩

end Grid

namespace Dye

variable (D : Dye G)

theorem clean_zero (A) : D.clean (0 : State G A) := by
  simpa using D.clean_anchor A 0

theorem clean_warm (l : Ladder L) (x) (hx : l.Square x) (h : D.clean (x 0)) (s) :
    D.clean (warm (x 0) s) := by
  have hf : Continuous (fun r => warm (interp (x 0) 0 r) s) := by fun_prop
  have ht := hf.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  rw [ContinuousWithinAt, interp_zero] at ht
  refine (D.closed _).mem_of_tendsto ht ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with r hr
  have ha : l.Square (fun n => anchor G (l.lab n) (s/r)) := by
    intro n; rw [← anchor_prod, push_anchor]
  have he := interp_warm (x 0) 0 0 (s/r) hr.1.le hr.2
  rw [warm_zero, mul_zero, zero_add, mul_div_cancel₀ s hr.1.ne'] at he
  change D.clean _
  rw [← he]
  change D.clean (interp _ (anchor _ _ _) _)
  exact D.clean_interp l x (fun n => anchor G (l.lab n) (s/r)) r hx ha h (D.clean_anchor ..)

def pool (R : Grid K L) : Pool R G where
  mem x := R.Consistent x ∧ D.clean (x 1)
  consistent h := h.1
  zero_mem A := ⟨R.consistent_zero A, D.clean_zero _⟩
  limit_mem hz ht := ⟨Grid.consistent_limit (fun n => (hz n).1) ht,
    (D.closed _).mem_of_tendsto (ht 1) (.of_forall fun n => (hz n).2)⟩
  interp_mem r h k := ⟨h.1.interp k.1 r,
    (without_expected_type D.clean_interp _ _ _ r (h.1.square 1) (k.1.square 1) h.2 k.2)⟩
  warm_mem r h := ⟨R.consistent_warm h.1 r,
    (without_expected_type D.clean_warm _ _ (h.1.square 1) h.2 r)⟩
  tens_iff := by
    intro A B x y
    rw [R.consistent_tens_iff, D.clean_push]
    constructor
    · rintro ⟨⟨h,k⟩,m⟩
      obtain ⟨a,b⟩ := D.clean_factor _ _ _ _ (h.square 1) (k.square 1) m
      exact ⟨⟨h,a⟩,⟨k,b⟩⟩
    · rintro ⟨h,k⟩
      exact ⟨⟨h.1,k.1⟩,D.clean_tens h.2 k.2⟩
  stable _ h k := ⟨k,(D.clean_push ..).mpr h.2⟩

theorem mem_pool {A : Lab K} (x) (t) :
    (D.pool R).mem (A := A) x ↔ R.Consistent x ∧ D.clean (x t) :=
  ⟨fun ⟨h,k⟩ => ⟨h,h.clean k t⟩, fun ⟨h,k⟩ => ⟨h,h.clean k _⟩⟩

theorem clean_rep {A} (x : State (D.pool R).geo A) (t) :
    D.clean ((D.pool R).rep x t) :=
  ((D.mem_pool _ t).mp ((D.pool R).mem_rep x)).2

theorem cone [IsCone G]
    (h : ∀ A (x : State G A), D.clean x → ∀ r, 0 ≤ r → D.clean (dilate r x)) :
    IsCone (D.pool R).geo :=
  (D.pool R).cone fun _ _ hx r hr => ⟨hx.1.dilate r,h _ _ hx.2 r hr⟩

end Dye
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
