module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle.Closes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.NumberTheory.Langlands.StepInduction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.RankedBasic
import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Step-profile spans in assembled tapes
-/


namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle

open scoped Ac
open Arith

variable {R : Arith}

open ETape Filter


variable {s : Spindle R} {A : Palettes R} {S : Set GField} {r u w : ℝ}
variable {F K : GField} {B C : Box 0.54}

local notation "t" => s.complete A.P r
local notation "col" => s.color A.P r



/-- Span is already obtained with an arbitrarily small
bandwidth. Colors can be pooled, e.g., by the restriction of embeddings
of a Galois field to any subfield. -/
public theorem Closes.span (h : s.Closes A S r) (hs : s.Valid A S r)
    (hf : F ∈ S) (hw : 0 ≤ w) {D : ℝ} (hD : 0 < D)
    {x : Profile F.G} (hx : x.Step) {E : Type*} (tag : F.G → E)
    (pool : ∀ z g j, tag g = tag j → x (z,g) = x (z,j))
    (U : (s.X w).Cut) :
    s.slot w F x ≤ U ↔
      ∀ (B : Box 0.54), B.band.len ≤ D → ∀ Z : Set E,
        B.bar (tag ⁻¹' Z).toFinite.measurableSet ≤ x →
        ((t).evG B w).push ((col F).cell B w (tag ⁻¹' Z)) ≤ U := by
  have a := ((hs.holds hw).active hf).toIsSlots
  simp only [h.cell_ev _ _ hf hw]
  refine ⟨fun le _ _ _ k => (a.mono k).trans le, fun tests => ?_⟩
  have bot : s.slot w F 0 ≤ U := by
    suffices s.slot w F 0 = ⊥ by exact this.trans_le bot_le
    refine (eq_of_le_of_rk_ge bot_le ?_).symm
    rw [Sb.rk_bot]
    exact le_of_eq ((a.slot_rank 0).trans (by rw [Profile.mass_zero, min_eq_right hw, mul_zero]))
  refine hx.induction (fun y => s.slot w F y ≤ U) (d := min D 0.54)
    (lt_min hD (by norm_num)) bot ?_ ?_
  · intro l b lt k g e
    let c := x (Multiplicative.ofAdd b, g)
    change s.slot w F (Profile.colored l b {g} c) ≤ U
    have : 0 ≤ c := x.nonneg_apply _
    rcases this.eq_or_lt with z|z
    · have hz : Profile.colored l b {g} c = 0 := by
        ext
        simp [Profile.colored, Profile.coe_bar, ← z, Set.indicator]
      rwa [hz]
    obtain ⟨kd,ks⟩ := le_min_iff.mp k.le
    let B : Box 0.54 := ⟨⟨l,b,lt,ks⟩,c,z⟩
    have mono : Profile.colored l b {g} c ≤
        B.bar (tag ⁻¹' {tag g}).toFinite.measurableSet :=
      Box.bar_mono (MeasurableSet.singleton g)
        (tag ⁻¹' {tag g}).toFinite.measurableSet (show B ≤ B from le_rfl) (Set.singleton_subset_iff.mpr rfl)
    refine (a.mono mono).trans (tests B kd _ ?_)
    rintro ⟨t',j⟩
    by_cases mem : t'.toAdd ∈ B.band.region ∧ j ∈ tag ⁻¹' {tag g}
    · rw [B.bar_mem _ mem, pool t' j g mem.2, e (t',g) ⟨mem.1,rfl⟩]
    rw [B.bar_notMem _ mem]
    exact x.nonneg_apply _
  · intro y v _ _ _ _ _ i j
    rw [a.slot_sup]
    exact sup_le i j

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Spindle
