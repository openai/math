module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Profile
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Duet
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Spark
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Latitude.Star
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Lists.ClockBasic

/-!
# Clearance fare availability

At every lot, both axes are polarized by the home spark.
Thus one fare can be chosen both for operations (requiring just
a mild climate) and for mixer purchases (red climate).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose

open LatticeModifications Aero Supply Latitude

variable {F : Type} [Field F] [NumberField F] {g : Config F}
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
    {q p : Pole g K} {b : Spark g} {a : Pilot q p} {w : Coord g}


lemma polarized (b : Spark g) {x : Swatch g} (h : b.swatch ≤ x) :
    Function.Surjective (g.clock.polar (fun i : x.shape => x.color i)) := by
  apply Latitude.larger h.1
  have e : (fun i : b.swatch.shape => x.color i) = fun i : b.swatch.shape => b.colors i :=
    funext fun i => (h.2 i i.2).symm
  rw [e]
  exact spark_surj b

namespace Fare

lemma cofinalFine (l : lot b a w) (pr : Regional.Price g K) (k : ℚ)
    {X : w.lhs → ℚ} {Y : w.rhs → ℚ}
    (xp : ∀ i, 0 < X i) (yp : ∀ i, 0 < Y i) :
    ∃ t : Fare g, t.OK a.v pr w ∧ k ≤ t.card.g ∧ t.Fine X Y := by
  obtain ⟨D,gd,s,m,x,y⟩ := duet (fc := w.color) (p := a.v.clear.p)
    (fun i hi => (porch_fits (l.all i hi)).range.regular.strict)
    (fun i hi => (porch_fits (l.all i hi)).range.spread)
    w.left.1 w.right.1
    (polarized _ l.extensions.1) (polarized (a.box b).twin l.extensions.2) xp yp
  obtain ⟨c,o,h⟩ := Ordered.after gd (max (pr a.v.clear D) k)
  rw [max_le_iff] at h
  exact ⟨⟨D,c⟩,⟨s,m,o,h.1⟩,Rat.cast_le.mp h.2,⟨x,y⟩⟩

lemma cofinal (l : lot b a w) (pr : Regional.Price g K) (k : ℚ) :
    ∃ t : Fare g, t.OK a.v pr w ∧ k ≤ t.card.g :=
  let ⟨_,ok,h,_⟩ := cofinalFine l pr k (fun _ => zero_lt_one) (fun _ => zero_lt_one)
  ⟨_,ok,h⟩

end Fare

open Emission

lemma profile [Serre.Available.{0}] [Theme.GrowLaw]
    {L : Ac.{0}} [Tensor L] {R : RGov g K L} {D : Depot L} {f : Fuel}
    (v : a.Valid b) (c : R.Crosswind D f a.v) (l : lot b a w)
    (pr : Regional.Price g K) :
    ∃ P : Profile R, P.Ready pr b a w :=
  let ⟨_,m⟩ := raise_mast c l
  let ⟨_,t,_⟩ := Fare.cofinal l pr 0
  ⟨_,Profile.clears_plain v t l m⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose
