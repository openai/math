module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Gilt.Glyph

/-!
# Transport from singleton to lane
-/

set_option maxHeartbeats 30000

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Category Subobject

namespace BSD.P4.Gilt
open SharedCat Shore Landing P3.Raw Fax Sound Soundings Reflex Log

variable (B : Basin) (p q : Nat.Primes) {Y : Primary}
variable (m : Marking Y) {β : ℝ} (hβ : 0 ≤ β)

local notation "W" => Torch B.toContext p
local notation "Φ" => Frac.functor (some p.val)
local notation "X" => tablet B m
local notation "Z" => B.lane m.E 1
local notation "D" => Sheet.base B.toContext

abbrev pass :=
  (surfaced B.R p).map ((B.fits_draw m.E).pays_zero 0 0).sectionMap

lemma strikes (d) : MapsTo ((reefswell B.R p q).map (B.draw m.E).carry)
    ((X).beach p q 0 d) ((Z).beach p q 0 d) :=
  ((B.draw m.E).reaches 0).beach p q ((B.fits_draw m.E).carry_allows (by simp))

abbrev strike : band X p q hβ ⟶ band Z p q hβ :=
  cokernel.map _ _ (strikes B p q m β).restrict (strikes B p q m 0).restrict (by
    rw [← cancel_mono ((Z).beach p q 0 0).arrow,assoc, MapsTo.restrict_arrow,
      ofLE_arrow_assoc, assoc, ofLE_arrow, MapsTo.restrict_arrow])

lemma pass_brim :
    pass B p m ≫ brim Z p q =
      brim X p q ≫ (strikes B p q m 0).restrict := by
  rw [← cancel_mono ((Z).beach p q 0 0).arrow, assoc, brim_arrow, assoc,
    MapsTo.restrict_arrow, brim_arrow_assoc]
  exact (((B.fits_draw m.E).pays_zero _ _).flarp p q).symm

lemma pass_rim :
    pass B p m ≫ rim Z p q hβ =
      rim X p q hβ ≫ strike B p q m hβ := by
  rw [rim, ← assoc, pass_brim, assoc, rim, assoc, sheer, sheer, strike, cokernel.π_desc]

/-- The prescribed γ, transported to lane by singleton entry. -/
def sheen := glyph B m p q hβ ≫ (Φ).map (strike B p q m hβ)

variable {m} (t : m.Contact (Sheet.base B.toContext) (B.rock_valid B.bow))

abbrev Thrust (y : (Φ).obj W ⟶ (Φ).obj ((Z).floe p 0 0)) : Prop :=
  (B.flareKnot p).frac.Lash (coral p ((Z).Γ 0 0)).frac
    (t.y ≫ (fog B.R).map ((B.fits_draw m.E).pays_zero 0 0).sectionMap) y

lemma impulse_thrust {w} (hw : Impulse B p t w) :
    Thrust B p t (w ≫ (Φ).map (pass B p m)) :=
  hw.comp ((coral_map p _).post Φ)

theorem thrust_sheen (ht : t.Matches q β)
    {y} (hy : Thrust B p t y) :
    y ≫ (Φ).map (rim Z p q hβ) = sheen B p q m hβ := by
  obtain ⟨w,hw⟩ := impulse_exists B p t
  rw [hy.settle (impulse_thrust B p t hw) rfl, assoc, ← Functor.map_comp, pass_rim,
      Functor.map_comp, ← assoc, impulse_glyph B p q hβ t ht hw]
  rfl

end BSD.P4.Gilt

end OAI.NumberTheory.BirchSwinnertonDyer
