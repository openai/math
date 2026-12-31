module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.OrdinaryAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Tour.Outside
public import OAI.NumberTheory.Langlands.OCGlobal
import OAI.NumberTheory.Langlands.OC.Divisor.DivisorMap

/-!
# Ordinary divisor budgets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal
open Arith

namespace Tour

open OC

variable [PathAPI] {s : Scale} {B : Base}
    (r : Realization s B) {F E : LField}

private lemma allowed_extension (m : Divisor s E) (h : F ≤ E) :
    AllowedCost (placesOf B F) (r.twist m) := by
  let q := m ⊔ 0
  have law := (r.good E).twistLaw
  have hq : r.twist m ≤ r.twist q := law.mono le_sup_left
  have hz : r.twist (0 : Divisor s E) = 0 := by
    have a := law.add 0 0
    rwa [zero_add, left_eq_add] at a
  have hp : 0 ≤ r.twist q := hz ▸ law.mono (show 0 ≤ q from le_sup_right)
  refine ⟨⟨_, hp, hq⟩, ?_⟩
  rintro _ ⟨v, rfl⟩
  obtain ⟨b, hb⟩ := ((v.over (LField.incl h)).finite_toSet.image q.coeff).bddAbove
  let e := q ⊔ (Divisor.single s v b).map (LField.incl h)
  have he : r.twist q ≤ r.twist e := law.mono le_sup_left
  refine ⟨_, _, hp.trans he, hq.trans he, r.split_below e h v b ?_⟩
  intro w hw
  simp only [e, Divisor.coeff_sup, Divisor.coeff_map, hw, Divisor.coeff_single]
  exact sup_eq_right.mpr (hb ⟨w, by simpa, rfl⟩)

/-- Any arrow with ordinary divisor budget is a bounded arrow:
use `(ordinary_allowed ...).bounds`. -/
theorem ordinary_allowed (m : Divisor s E) (F : LField) :
    AllowedCost (placesOf B F) (r.twist m) := by
  rw [← r.full.pull (show E ≤ F ⊔ E from le_sup_right)]
  exact allowed_extension r _ le_sup_left

variable {ι : Type} [Fintype ι] (t : Tour (placesOf B F) ι)

/-- Outside divisor avoiding all places above the measured ones.
`v` names the measured places in this Tour. -/
theorem ordinary_outside (m : Divisor s E) (h : F ≤ E)
    (v : ι → Place F) (hv : ∀ i, (t.spot i).val = B.place F (v i))
    (hm : ∀ i w, Place.restrict w (LField.incl h) = v i → m.coeff w = 0) :
    t.Outside (r.twist m) := by
  refine ⟨ordinary_allowed r m F, fun i => ?_⟩
  rw [hv]
  exact r.split_below m h _ _ (hm i)

omit [PathAPI] in
theorem outside_ordinary_total (m : Divisor s E) (b) :
    t.outside (r.twist m + t.measured b) b = m.deg :=
  (t.outside_total _ _).trans ((r.good E).twistLaw.deg _)

/-- Budget also directly from net divisor (outside = degree minus
measured coefficient sum with weights). -/
theorem ordinary_budget (m : Divisor s E) (h : F ≤ E)
    (v : ι → Place F) (hv : ∀ i, (t.spot i).val = B.place F (v i)) (b)
    (hm : ∀ i w, Place.restrict w (LField.incl h) = v i → m.coeff w = b i)
    {X Y : B.R.boundCat (placesOf B F)} {f : Mor X Y}
    (hb : Bundle.Budget X Y f.1 (r.twist m)) :
    t.Budget f (r.twist m) b := by
  refine ⟨hb, (ordinary_allowed r m F).bounded, fun i => ?_⟩
  rw [hv]
  exact r.split_below m h _ _ (hm i)

end Tour

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
