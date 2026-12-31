module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Color.Bounded
public import OAI.NumberTheory.Langlands.BlochKato.TP.Act
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Integer alphabet detection on an interval
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Cup

open Color Label

variable {R : Type} [CommRing R]
variable {t u : Label R ℤ} {r s : ℝ}

/-- Label with image in the closed interval. -/
def Near (r : ℝ) (t : Label R ℤ) : Prop :=
  ∀ p, |(t p : ℝ)| ≤ r

theorem Near.sub (ht : Near r t) (hu : Near s u) : Near (r+s) (t-u) := by
  intro p
  change |((t p - u p : ℤ) : ℝ)| ≤ _
  rw [Int.cast_sub]
  exact (abs_sub ..).trans (add_le_add (ht _) (hu _))

variable {Q A : Subring R} {m : ℕ} [NeZero m]

theorem Near.meas (ht : Near r t) (hr : 2*r < m)
    (hf : Meas A (t.map (Int.cast : ℤ → ZMod m))) : Meas A t := by
  have he : (t.map (Int.cast : ℤ → ZMod m)).map ZMod.valMinAbs = t := by
    ext p
    apply (ZMod.valMinAbs_spec ..).mpr
    refine ⟨rfl, ?_, ?_⟩
    · have v : -(m : ℝ) < t p * 2 := by linarith only [(abs_le.mp (ht p)).1, hr]
      exact_mod_cast v
    · have v : (t p : ℝ) * 2 ≤ m := by linarith only [(abs_le.mp (ht p)).2, hr]
      exact_mod_cast v
  exact he ▸ hf.map ZMod.valMinAbs

theorem bounded_half {x : Color Q (ZMod m)} (hx : x ∈ part Q A (ZMod m)) :
    Bounded A (m/2) x := by
  obtain ⟨v,hv,rfl⟩ := mem_part.mp hx
  refine ⟨_, hv.map ZMod.valMinAbs, fun p => ?_, ?_⟩
  · have hp : (0:ℝ) < 2 := by norm_num
    rw [le_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul]
    have h := ZMod.valMinAbs_mem_Ioc (v p)
    exact_mod_cast abs_le.mpr ⟨h.1.le,h.2⟩
  · rw [intOf_apply]
    exact congrArg _ <| LocallyConstant.ext fun _ => ZMod.coe_valMinAbs _

theorem bounded_of_near {x : Color Q (ZMod m)} (hx : x ∈ part Q A (ZMod m)) (hq : Q ≤ A)
    (ht : Near r t) (he : intOf Q m t = x) : Bounded A r x := by
  by_cases hr : 2*r < m
  · refine ⟨t, ht.meas hr ?_, ht, he⟩
    rw [← of_mem_part hq, ← intOf_apply, he]
    exact hx
  · exact (bounded_half hx).mono (by linarith)

section
variable (E : Point) [Module E.R R] [Stage E R]

theorem Near.act (ht : Near r t) (g : E.M) : Near r (act E g t) :=
  fun _ => ht _

omit [NeZero m] in
theorem intOf_act [Safe E Q] (g : E.M) (t : Label R ℤ) :
    intOf Q m (act E g t) = g • intOf Q m t := by
  rw [intOf_apply, intOf_apply, ← act_map, of_act]
end

end OAI.NumberTheory.Langlands.BlochKato.TP.Cup
