module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gilt.Burnish
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Coast

/-!
# The finite target lift

Transport the prescribed column from the local band to an open
boundary target.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Subobject
set_option maxHeartbeats 30000

namespace BSD.P4.Gilt
open P2 P3.Paired Splice Shore Soundings

variable (B : Basin) (s : Soundings) (S : Finset Nat.Primes) (p q : Nat.Primes)

section
variable {R : Realization} (X : Pair (Shore R) ℤ)

abbrev gold := Pair.totals (basin X p q) (dune S X p q) 1
abbrev foilIncl := ofLE _ _
  ((basin X p q).totals_mono (s.shallows_le_dune S X p q) 1)

local notation "L" => (X.R 1)
local notation "h" => s.depth_nonneg S 1 q
local notation "G" => gold S p q X

lemma maps_gold : MapsTo biprod.inr ((L).beach p q 0 0) G :=
  ((std (basin X p q).R 1).mapsTo_inr _ _).mono_left
    (((L).beach_le_coast p q 0 0).trans ((L).coast_le_inlet p q S))

lemma maps_foil : MapsTo biprod.inr ((L).beach p q 0 (s.depth S 1 q))
    ((basin X p q).totals (s.shallows S X p q) 1) :=
  ((std (basin X p q).R 1).mapsTo_inr _ _).mono_left ((L).beach_le_coast p q 0 _)

lemma spread :
    ofLE _ _ ((L).beach_anti p q 0 h) ≫ (maps_gold S p q X).restrict =
    (maps_foil s S p q X).restrict ≫ foilIncl s S p q X := by
  rw [← cancel_mono (G).arrow, assoc, MapsTo.restrict_arrow, ofLE_arrow_assoc,
    assoc, foilIncl, ofLE_arrow, MapsTo.restrict_arrow]

lemma brim_launch :
    brim L p q ≫ (maps_gold S p q X).restrict = launch S X p q := by
  rw [← cancel_mono (G).arrow, assoc, MapsTo.restrict_arrow, brim_arrow_assoc,
    launch_arrow]

variable {J : R.sat.RAb}

def wrap (π : (gold S p q X : R.sat.RAb) ⟶ J) (z : foilIncl s S p q X ≫ π = 0) :
    band L p q h ⟶ J :=
  cokernel.desc _ ((maps_gold S p q X).restrict ≫ π)
    (by rw [← assoc, spread, assoc, z, comp_zero])

lemma rim_wrap (π : (gold S p q X : R.sat.RAb) ⟶ J) (z : foilIncl s S p q X ≫ π = 0) :
    rim L p q h ≫ wrap s S p q X π z = launch S X p q ≫ π := by
  rw [rim, assoc, sheer, wrap, cokernel.π_desc, ← assoc, brim_launch]

lemma blank (hq : q ∉ S) : IsZero (band L p q h) := by
  have k {β} (e : β = 0) (hb : 0 ≤ β) : IsZero (band L p q hb) := by
    cases e
    have : Epi (ofLE _ _ ((L).beach_anti p q 0 hb)) := by rw [ofLE_refl]; infer_instance
    unfold band
    exact isZero_cokernel_of_epi _
  exact k (ite_eq_right hq) _

end

open SharedCat P3.Raw Sound

variable {Y : Primary} (m : Marking Y)
variable {J : B.R.sat.RAb} (π : (gold S p q (B.pair m.E) : B.R.sat.RAb) ⟶ J)
  (z : foilIncl s S p q (B.pair m.E) ≫ π = 0)

local notation "Φ" => Frac.functor (some p.val)
local notation "X" => B.pair m.E
local notation "h" => s.depth_nonneg S 1 q

/-- Image of the prescribed γ in an open boundary target. -/
def halo :=
  sheen B p q m h ≫ (Φ).map (wrap s S p q X π z)

variable {m}

theorem thrust_halo
    (t : m.Contact (Sheet.base B.toContext) (B.rock_valid B.bow))
    (ht : q ∈ S → t.Matches q (s.β q 1))
    {y} (hy : Thrust B p t y) :
    y ≫ (Φ).map (launch S X p q) ≫ (Φ).map π = halo B s S p q m π z := by
  erw [← Functor.map_comp, ← rim_wrap s S p q X π z, Functor.map_comp, ← assoc]
  by_cases hq : q ∈ S
  · have hm : t.Matches q (s.depth S 1 q) := by rw [Soundings.depth, ite_eq_left hq]; exact ht hq
    erw [thrust_sheen B p q h t hm hy]
    rfl
  · rw [halo, (blank s S p q X hq).eq_of_src (wrap ..) 0,
      Functor.map_zero, comp_zero, comp_zero]

end BSD.P4.Gilt

end OAI.NumberTheory.BirchSwinnertonDyer
