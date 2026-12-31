module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Club
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Venue
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.Paid
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Screen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Ops
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Bridge

/-!
Club proof
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

namespace Family

variable {A : Family p N κ} {u v w : A.World}
variable {X Y Z : Raw p Ls} {x : Book N} {S : A.Basket} {t a b : ℝ}

namespace World

open Assembly Model
variable [Engine] [Nontrivial N] [Sound A]
variable {U : Model A.data} [Good U] {α : Apt N} {C : Cell Plane}

private lemma Twin.grade_paid {x : U.A w t} {y : Screen A t} (h : Twin x y)
    {pmt} (k : w.Allows pmt)
    (g : ∀ v r, Grade (y v (paid pmt r)) b) :
    Grade x b := by
  obtain ⟨v, c, f⟩ := attained (future_word x)
  obtain ⟨X, f⟩ := f c.le
  obtain ⟨u, d, j⟩ := attained (h _ f)
  have e := c.trans d
  have f := f.extend d.le
  rw [Good.map_trans] at f
  refine (Parapet.grade_map_iff (d := A.data) e).mp
    (f.grade.mpr ⟨f.live, fun z hz q => ?_⟩)
  exact Allows.buy (Permit.extend k e.le)
    (fun r => ((j _).grade.mp (g u r)).2 z hz q)
    (Live.isOpen f.live).step

variable [Finite M] {f : L → M}

omit [Sound A] [Nontrivial N] in
lemma allows_card :
    w.Allows (A.card x f) ↔ ∀ B, w.Holds x (f ⁻¹' B) := by
  constructor
  · intro h B
    exact h.buy
      (fun r => Vertical.World.allows_record.mp (paid_free (A.card x f) w r) B)
      prepared_record
  · intro h
    refine permit_back (.of_forall fun _ _ => resident_record _ _ _) ?_
    filter_upwards [eventually_countable_forall.mpr fun B => (h B).future] with _ h r
    exact Vertical.World.allows_record.mpr fun B => h B r

open _root_.MeasureTheory
variable [VerticalSystem] [VenueAPI] [ResidentAPI]
variable {P : UpgradeProgram p M} {r : P.R → QpBar p}

lemma permit_raise (h : ∀ B, w.Holds (0, t) (f ⁻¹' B))
    (g : Grade (w.value U P α t f r) a) (b) :
    w.Permit (A.raise P α t f r b)
      (max (b - a) 0 * (Λ Plane).real P.target) := by
  refine permit_back (.of_forall fun _ _ => (resident_upgrade _ P α t r b).pull _) ?_
  filter_upwards [(value_twin h P α r).grade_future g,
    eventually_countable_forall.mpr fun B => (h B).future] with _ g h s
  exact permit_upgrade (fun B => h B s) (g (plain s)) b

lemma allows_raise :
    w.Allows (A.raise P α t f r b) ↔
      (∀ B, w.Holds (0, t) (f ⁻¹' B)) ∧ Grade (w.value U P α t f r) b := by
  constructor
  · intro k
    let pmt := A.raise P α t f r b
    have g (v : A.World) (s : A.Route) :=
      (allows_upgrade (w := v.seat (paid pmt s)) (P := P) (a := α) (f := f) (t := t)
        (r := r) (b := b)).mp (paid_free pmt v s)

    have h (B) : w.Holds (0, t) (f ⁻¹' B) :=
      k.buy (fun s => (g w s).1 B) prepared_record
    exact ⟨h, (value_twin h P α r).grade_paid k fun v s => (g v s).2⟩
  · rintro ⟨h, g⟩
    simpa using permit_raise h g b

end World

end Family

open Family.World in
theorem club_proof [Engine] [VerticalSystem] [VenueAPI] [ResidentAPI]
    [Nontrivial N] (A : Family p N κ) [Sound A] : Club A where
  card _ _ _ := allows_card
  raise _ _ _ _ _ _ _ _ _ := allows_raise
  permit := permit_raise

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
