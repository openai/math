module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Paints
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Width
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Star

/-!
# Polarizing along the campaign gauge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology Supply
open StarPower

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
variable {I : Type} {U : UFrame I} {x : Ramp c I}
variable {i : ℕ} {r : I → Leg → ℝ} {col : Col → c.Color}

lemma Paints.surjective (h : Paints U r x col) (s : x.Stars U i) :
    Function.Surjective (polar col x.shape) := by
  intro y
  obtain ⟨z,hz⟩ := h.spans s (fun _ => id : x.shape ⊆ x.shape) y
  exact ⟨_,hz⟩

abbrev gauge (r : I → Leg → ℝ) (x : Ramp c I) (j : I) :=
  polar (c.shift (-r j) ∘ x.colors j) x.shape

omit [Fintype Leg] in
lemma Paints.gauge (h : Paints U r x col) (v) :
    Tendsto (fun j => _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.gauge r x j v) U.f (𝓝 (polar col x.shape v)) := by
  let u := fun a : x.shape => col a
  let w := fun j (a : x.shape) => c.shift (-r j) (x.colors j a)
  have t : Tendsto w U.f (𝓝 u) :=
    tendsto_pi_nhds.mpr fun a => h a a.2
  exact ((c.continuous_polar continuous_id (continuous_const (y := v))).tendsto u).comp t

omit [Fintype Leg] in
lemma gauge_ker {v j} (h : gauge r x j v = 0) (s : Leg → ℝ) :
    polar (c.shift s ∘ x.colors j) x.shape v = 0 := by
  let z := fun a : x.shape => x.colors j a
  funext k
  have hk : c.polar z v k * Real.exp (c.extend (-r j) k.1) = 0 :=
    (c.polar_shift _ _ _ _).symm.trans (congrFun h k)
  exact (c.polar_shift s z v k).trans
    (by rw [(mul_eq_zero.mp hk).resolve_right (Real.exp_ne_zero _), zero_mul]; rfl)

lemma has_shift (s : x.Stars U i) :
    ∀ᶠ j in U.f, ∀ r : Leg → ℝ, ∃ (a : c.Star), ∃ t, a.face i ⊆ x.shape ∧
      Has (c.shift r ∘ x.colors j) a i t := by
  obtain ⟨a,t,l⟩ := s
  filter_upwards [l.eq] with j h r
  refine ⟨a, c.shift r (t j), l.sub, ⟨fun k => ?_⟩⟩
  rw [Function.comp_apply, a.color_shift]
  exact congrArg _ ((h _ (a.name_mem_face i k)).symm.trans (a.nameColor_name _ _))

end OAI.NumberTheory.Langlands.ArithmeticShtukas
