module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Target
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Chart.Little
public import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.Rest
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Tacks on little-pole axes

Notation for pins, single and double auxiliary increments,
and a fixed choice between two auxiliary places. TP Y.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Y

open Pad

/- Index two distinct auxiliary places. -/

theorem dockTwo : ∃ f : Bool → Place ℚ, Function.Injective f :=
  let ⟨a,b,h⟩ := exists_pair_ne (Place ℚ)
  ⟨(fun c => if c then a else b), by rintro (_|_) (_|_) <;> simp [h,h.symm]⟩

def dock := dockTwo.choose

theorem dock_inj : Function.Injective dock := dockTwo.choose_spec

theorem sideOne (v) : ∃ i, v ≠ dock i := by
  by_contra! h
  exact Bool.false_ne_true (dock_inj ((h false).symm.trans (h true)))

def side (v : Place ℚ) := (sideOne v).choose

def berth (v : Place ℚ) := dock (side v)

theorem berth_ne (v) : v ≠ berth v := (sideOne v).choose_spec

variable (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {x y z : ℕ} {v w : Place ℚ} {r t : ℝ}

def badge (v : Place ℚ) (r : ℝ) : Pole K := r • Pole.pin K (Pin.base v)

def wing (x : ℕ) (v : Place ℚ) := tack K x (berth v)

def wake (x y : ℕ) (v : Place ℚ) := wing K x v + wing K y v

theorem poi_badge (x : ℕ) (v r) :
    poi x (badge K v r) = r • tack K x v := map_smul ..

theorem width_badge (v r) : Pole.width (badge K v r) = r := by simp [badge]

theorem badge_nonneg (v) (hr : 0 ≤ r) : 0 ≤ badge K v r :=
  smul_nonneg hr ((Pole.pin_nonneg _).mpr (Pin.base_nonneg _))

theorem badge_inf (h : v ≠ w) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    badge K v r ⊓ badge K w t = 0 :=
  Chart.pin_spots K h hr ht

theorem tack_nonneg (x v) : 0 ≤ tack K x v :=
  poi_nonneg.mpr ((Pole.pin_nonneg _).mpr (Pin.base_nonneg _))

theorem wing_nonneg (x v) : 0 ≤ wing K x v := tack_nonneg ..

theorem wake_nonneg (x y v) : 0 ≤ wake K x y v :=
  add_nonneg (wing_nonneg ..) (wing_nonneg ..)

theorem gw_tack (x v i) :
    (Chart.little K).gw i (tack K x v) = if i = .inl x then 1 else 0 := by
  simp [tack, Chart.gw_poi, Chart.little_width]

theorem on_tack {S : Finset Axis} (h : .inl x ∈ S) (v) : On S (tack K x v) :=
  on_poi h _

/-- Width credit by disjointness at x; other axes arbitrary. -/
theorem pin_credit {d : Costs K} (hx : d.1 x = badge K (berth v) r)
    (hr : 0 ≤ r) (ht : 0 ≤ t) :
    (Chart.little K).gw (.inl x) ((d - t • tack K x v) ⊓ 0) = -t := by
  have a : ((d - t • tack K x v) ⊓ 0).1 x = -badge K v t := by
    rw [← poi_badge]
    change (_ - (poi x _).1 x : Pole K) ⊓ 0 = _
    simp only [hx, poi_fst, Finsupp.single_eq_same]
    rw [← add_left_inj (badge K v t), inf_add, sub_add_cancel, zero_add, neg_add_cancel]
    exact badge_inf K (berth_ne v).symm hr ht
  rw [Chart.gw_inl, a, Chart.little_width, map_neg, width_badge]

end OAI.NumberTheory.Langlands.BlochKato.TP.Y
