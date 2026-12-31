module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Dark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PenaltyAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DarkDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralObj.NeutralLattice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RkLength
import OAI.NumberTheory.Langlands.AFExact

/-!
# Torsion criterion for a negative unit form
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Arith Filter
open scoped Ac

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G]
variable {R : Arith}

/-- Near-through criterion on a tape cut, for the constraint darkened
by u. Requires exact leakage for slightly smaller witness and slightly
larger constraint. -/
structure NearDark (k : KernelSource R G) (l : Filter (Profile G)) (w : ℝ)
    (u : R.UnitForm) (U : Sb (k.T w).obj) : Prop where
  nonpos : u ≤ 0
  neutral : NeutralObj U.obj
  through : ∀ ε > (0 : ℝ), ∀ᶠ f in l, ∃ v V,
    u ≤ v ∧ v ≤ 0 ∧ v.deg - u.deg ≤ ε ∧
    V ≤ U ∧ NeutralObj V.obj ∧ R.rk U.obj - R.rk V.obj ≤ ε ∧
    V ≤ (k.T w).sat (k.ker w f) ⊔ (k.T w).dark v

namespace NearDark

variable {k : KernelSource R G} {l : Filter (Profile G)} {w : ℝ} {u : R.UnitForm}
    {U : Sb (k.T w).obj}

/-- Tautological case: eventually exact through. -/
theorem of_eventually (hu : u ≤ 0) (hn : NeutralObj U.obj)
    (h : ∀ᶠ f in l, U ≤ (k.T w).sat (k.ker w f) ⊔ (k.T w).dark u) :
    k.NearDark l w u U :=
  ⟨hu, hn, fun _ he => h.mono fun _ hf =>
    ⟨u, U, le_rfl, hu, by simpa using he.le, le_rfl, hn, by simpa using he.le, hf⟩⟩

theorem filter_mono (h : k.NearDark l w u U) {l' : Filter (Profile G)} (hl : l' ≤ l) :
    k.NearDark l' w u U :=
  { h with through := fun ε he => (h.through ε he).filter_mono hl }

variable [R.NeutralTensor]

theorem nearCage (h : k.NearDark l w u U)
    {A : R.Bundle} (ha : A.Neutral) :
    k.NearCage l w (A.dark u) ((tRight A.obj).sub U) := by
  intro ε he
  have hr := R.rk_nonneg A.obj
  obtain ⟨d, hd, hb⟩ : ∃ d > (0 : ℝ), d * R.rk A.obj ≤ ε := by
    rcases hr.eq_or_lt with hr | hr
    · exact ⟨ε, he, by simpa [← hr] using he.le⟩
    · exact ⟨_, div_pos he hr, (div_mul_cancel₀ ε hr.ne').le⟩
  filter_upwards [h.through d hd] with f hf
  obtain ⟨v, V, huv, hv, huv', hvu, hv', hvu', le⟩ := hf
  refine ⟨A.dark v, _, A.dark_mono huv hv, ?_, ?_,
    (tRight A.obj).sub_mono hvu, hv'.tRight ha.obj, ?_, ?_⟩
  · rw [A.rk_dark h.nonpos, A.rk_dark hv]
  · rw [A.deg_dark h.nonpos, A.deg_dark hv, add_sub_add_left_eq_sub, ← sub_mul]
    exact (mul_le_mul_of_nonneg_right huv' hr).trans hb
  · have e (V : Sb (k.T w).obj) :
        R.rk ((tRight A.obj).sub V).obj = R.rk V.obj * R.rk A.obj :=
      (R.rk_range_of_monic ((R.exact_right _).map_monic V.incl_monic)).trans (R.rk_tensor ..)
    rw [e, e, ← sub_mul]
    exact (mul_le_mul_of_nonneg_right hvu' hr).trans hb
  · have g := (tRight A.obj).sub_mono le
    rw [(R.exact_right _).sub_sup,
      ← (k.T w).dark_tensor_left A hv, (k.T w).dark_tensor_right A hv] at g
    exact g

variable [BorelSpace G] [Group G] [IsTopologicalGroup G] [CompactSpace G]

theorem obs (h : k.NearDark l w u U) (hk : k.PenaltyLaws l w) {A : R.Bundle} (ha : A.Neutral) :
    k.Obs l w (A.dark u) ((tRight A.obj).sub U) :=
  hk.near ha.obj (h.neutral.tRight ha.obj) (h.nearCage ha)

end NearDark
end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
