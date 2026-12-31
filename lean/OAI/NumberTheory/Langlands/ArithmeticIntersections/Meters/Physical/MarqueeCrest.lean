module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PoseAlbum
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Console.Relay

/-!
# Extra sensor flags for arbitrary physical tents (`F:thermal`)
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog] {stockN : Counts} [StackBook stockN]

open Lab _root_.Filter Measurements Selection Lantern _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Rack Digit Drawer Arith BX

namespace Physical

variable [VerticalSystem]
variable {u : Basis} (d : DialWeight u.single)
variable {T : PlaceTower}
variable {E : Finset Nat.Primes} {sch : Story.Schedule}

variable {B : Base} [Full B.R] [HaveSun]
variable (a : Console u.U B)
variable (t w : PosReal) (x : Reading) (c : Crest)

omit [HaveSun] in
lemma award_sailed [TestAPI] [ReadingGlow] :
    (award d t w x c).Sailed E u.U.f (t * (w * x.mass c)) :=
  ((d.drum t).illum_phys (K u w) (tendsto u w) x c E).sailed

omit [HaveSun] in
lemma award_paid (g : Gauge x) :
    (award d t w x c).Paid E sch u.U.f (t * (w * g.bill)) :=
  (d.drum t).paid_phys (K u w) (tendsto u w) x c g E sch

omit [HaveSun] in
lemma award_listed [TestAPI] : (award d t w x c).Listed :=
  (d.drum t).listed_shotPhys (K u w) x c

theorem flag_award [TestAPI] [ReadingGlow] (h : a.Broadcasting E T sch) :
    ∃ y, a.Projected E (award d t w x c) y ∧
      (∀ b ∈ x.budget, B.R.rowCost y ≤ ((t * (w * b) : ℝ) : EReal)) ∧
      dist y 0 ^ 2 = t * (w * x.mass c) ∧ Snow 0 y := by
  have hs := award_sailed (E := E) d t w x c
  have hl := award_listed d t w x c
  obtain ⟨g⟩ := (inferInstance : Nonempty (Gauge x))
  obtain ⟨y, hy, -⟩ := h.flag hs (award_paid _ _ _ _ _ g) hl
  refine ⟨y,hy,?_,h.speed_snow hy hs⟩
  rintro _ ⟨g,rfl⟩
  exact h.cost hy hs (award_paid _ _ _ _ _ g) hl

end Physical

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
