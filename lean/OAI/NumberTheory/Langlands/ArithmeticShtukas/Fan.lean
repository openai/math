module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard.Boat.Tiller
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro.Charge

/-! Annual ammo fed through the actual boilers into gear coal. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro
open LatticeModifications
open scoped Ac

variable {b : Bench} {X Y T E R : b.N}

namespace Cell

abbrev fuel (c : Cell b X T E R) : Coal X := ⟨E,T,c.trim,c.rotor⟩

lemma Valid.good {c : Cell b X T E R} (h : c.Valid) : c.fuel.Good b.rank :=
  ⟨h.battery,h.rotor⟩

end Cell

variable {s : Socket b} {d : ℝ} {U : s.Jar X}

lemma Cover.lands {c : Cell b X T E R} (h : Cover s U c.trim d) :
    s.palet.plume c.fuel ≤ s.rcyl E U :=
  (s.eye.eval.map c.trim).push_top.le.trans h.range

lemma Cover.bill {f : Mor T (X ⊗ₒ E)} (h : Cover s U f d) (r : b.rank E = 1) (V : s.Jar X) :
    gap (s.rcyl E V) (s.eye.eval.map f).range ≤ gap V U + d := by
  refine (gap_triangle _ (s.rcyl E U) _).trans ?_
  rw [s.gap_rcyl,r,mul_one]
  refine add_le_add le_rfl ?_
  have e : (s.eye.eval.map f).range ≤ s.rcyl E U := h.range
  rw [gap, inf_eq_right.mpr e,s.rk_rcyl,r,mul_one]
  exact h.size

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Gyro

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
open scoped Ac _root_.Topology
open LatticeModifications Coat Cloud PIT Filter

variable [Wires.ExtensionKit.{0,0}]

open Gyro

namespace Boat
variable {q : Boat} {w : Height} {X T E : q.N}

private lemma goes {c : q.Lines w T X} {d} (e : q.load w T X c = d) :
    q.ship w X (fun i => (c i).range) = d.range := by
  simp_rw [← Mor.push_top]
  rw [← e,← (q.ferry w).top T]
  exact (q.ferry w).push _ _ _ (fun _ => ⊤)

private lemma moves {c : q.Lines w T X} {d} (e : q.load w T X c = d) {s t}
    (eq : q.ship w X s = t) :
    Tendsto (fun i => gap (s i) (c i).range) q.U.f (𝓝 (gap t d.range)) := by
  rw [← eq, ← goes e]
  exact q.ship_gap ..

lemma drought_limit (l : q.Winch w)
    {f : q.Cable T (X ⊗ₒ E)} {g : Mor (q.endpt T) (q.endpt X ⊗ₒ q.endpt E)}
    (r : q.APass w f g) (S : q.Bags w X) :
    Tendsto (fun i => gap ((q.A.socket w).rcyl (q.each E i) (S i))
        ((q.A.eye w).eval.map (f i)).range) q.U.f
      (𝓝 (gap ((q.E.socket w).rcyl E (q.ship w X S)) ((q.E.eye w).eval.map g).range)) := by
  let c : q.Lines w T (X ⊗ₒ E) := fun i => (q.A.eye w).eval.map (f i)
  have t : q.load w T (X ⊗ₒ E) c = (q.E.eye w).eval.map g := r.eq
  exact moves (c := c) t (l _ S E)
end Boat

namespace Fleet

open CategoryTheory.Langlands

variable (q : Fleet) (w : Height) {h : Grade} {R F : q.N}

abbrev Cannon (h) (R F : q.N) := Mor (q.endpt R) (q.endpt (q.coeff h) ⊗ₒ q.endpt F)

/-- A micro room engine for given last-aperture passive nozzle. -/
structure Watt (g : q.Cannon h R F) (loss : ℝ) (a : q.Ash h) : Prop where
  input : q.E.B.rank R = 1
  output : q.E.B.rank F = 1
  good (i) : (a i).Good q.A.B.rank
  rain : Sparks.AtMost q.U (fun i => (q.A.socket w).drought (a i) ⊤)
    (gap (q.rootHiA w h) (q.rootHiD w h) + loss)
  sparks {u v : Grade} (e : u + h = v) (S : q.FareA w u) (T : q.FareA w v) :
    Sparks.AtMost q.U
      (fun i => (q.A.socket w).spark ((q.gearA i).mul e) (a i).ray (S i) (T i))
      ((q.E.socket w).spark (q.R.mul e) g (q.priceA w u S) (q.priceA w v T))

abbrev Fan (h) (T E R : q.N) :=
  ∀ i, Cell q.A.B (q.each (q.coeff h) i) (q.each T i) (q.each E i) (q.each R i)

variable {T E : q.N}

theorem watt [ActionRealization.{0}] [RotorKit.{0,0}]
    (supply : Spigot.Supply q.A.B.rank) (l : q.Winch w)
    (f : q.Fan h T E R) (valid : ∀ i, (f i).Valid)
    {g : q.Cannon h R (E ⊗ₒ R)} {t : Mor (q.endpt T) (q.endpt (q.coeff h) ⊗ₒ q.endpt E)}
    {loss} (cover : Cover (q.E.socket w) (q.rootHiD w h) t loss)
    (trim : q.APass w (X := T) (Y := q.coeff h ⊗ₒ E) (fun i => (f i).trim) t)
    (ray : q.APass w (X := R) (Y := q.coeff h ⊗ₒ E ⊗ₒ R) (fun i => (f i).nozzle) g) :
    ∃ a, q.Watt w g loss a := by
  have e := q.rank_one w E fun i => (valid i).battery
  choose a v using fun i => q.A.scorch w supply (q.CA i) _ (valid i).good
  refine ⟨a,q.rank_one w _ (fun i => (valid i).good.one.1),
    q.rank_one w _ (fun i => (valid i).good.one.2),fun i => (v i).good,?_,?_⟩
  · exact Sparks.AtMost.of_limit
      (Boat.drought_limit (X := q.coeff h) (E := E) l trim (fun i => (q.cameoA w h i).hi))
      (fun i => (v i).pays)
      (cover.bill e (q.rootHiA w h))
  · intro u z e S T
    exact Sparks.AtMost.of_limit (Boat.a_spark (X := q.coeff u) (Y := q.coeff h) (Z := q.coeff z)
      (T := R) (F := E ⊗ₒ R) (q.link_mul e) ray l
      (fun i => (q.cameoA w u i).pull (S i)) (fun i => (q.cameoA w z i).pull (T i)))
      (fun i => (v i).below e (S i) (T i)) le_rfl

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
