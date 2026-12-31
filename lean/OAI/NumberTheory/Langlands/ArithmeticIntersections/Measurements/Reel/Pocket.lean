module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel.Print
import OAI.NumberTheory.Langlands.Digit.Shift

/-!
# Packet length criterion when excesses live in one period
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel

open Digit Reading Copy
open scoped ENNReal Topology RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime]
variable {D : Type} [AddCommGroup D] [Finite D]
local notation "R" => AinfC p

namespace Clip

/-- Row condition on cleared fractions. -/
def track (r : Row p D) (d : ℝ) : Raw p (DA p D) :=
  (shift d (std p _)).comap (locMap r.f)

lemma wire_track (r : Row p D) (d z) :
    wire p D z ∈ track r d ↔ z ∈ r.reading.ball d :=
  (mem_row ..).symm

section
omit [Finite D]

lemma track_anti (r : Row p D) : Antitone (track r) :=
  fun _ _ h => Submodule.comap_mono (shift_anti h)

lemma std_track (r : Row p D) : std p _ ≤ track r 0 := by
  rw [track,shift_zero,← Submodule.map_le_iff_le_comap]
  exact map_std_le _

lemma q_track (r : Row p D) (a : ℚ) (d) :
    qshift a (track r d) = track r (a * logP p + d) := by
  rw [track, ← comap_qshift,qshift_shift,track]

lemma shift_track (r : Row p D) (d t) :
    shift t (track r d) ≤ track r (t+d) := by
  rw [track, ← comap_shift]
  exact Submodule.comap_mono (shift_shift_le ..)

end

variable (g : Clip p D) (A : Axes p D) (o : Octave p) {q : Plane}

lemma pocket [Finite g.home.I] (hq : q ∈ o.band) (U : Raw p (DA p D))
    (j : ℤ) (d : g.home.I → ℝ)
    (h : ∀ i, g.demand i j q = g.base q + d i)
    (h' : ∀ i k, k ≠ j → g.demand i k q = g.base q)
    (hU : ∀ x, x ∈ U ↔ x ∈ std p _ ∧
      ∀ i, x ∈ track (twist (g.home.r i) j) (d i)) :
    Print (g.cut A o) q (shift (g.t * q.im) (shift (g.b * q.re⁺) U)) := by
  refine Print.of_family ?_ (fun i : A.I ⊕ g.home.I =>
    Sum.elim Sum.inl (fun k => Sum.inr (k,j)) i) ?_
  · intro z hz
    have hw : wire p D z ∈ shift (g.base q) U := shift_shift_le _ _ _ hz
    have h0 : wire p D z ∈ shift (g.base q) (std p _) :=
      shift_mono (fun x hx => ((hU x).mp hx).1) hw
    simp only [cut,hq,Set.indicator_of_mem]
    rintro (i|⟨i,k⟩)
    · exact (Submodule.mem_iInf ..).mp ((A.mem_wheel _ _).mpr h0) i
    · simp only [Sum.elim_inr]
      by_cases hk : k = j
      · subst k
        rw [h,← wire_track]
        exact shift_track _ _ _ (shift_mono (fun x hx => ((hU x).mp hx).2 i) hw)
      rw [h' i k hk]
      exact A.wheel_implies le_rfl _ ((A.mem_wheel _ _).mpr h0)
  · intro ε he z hz
    simp only [cut,hq,Set.indicator_of_mem,Sum.forall,Sum.elim_inl,Sum.elim_inr,h] at hz
    obtain ⟨a,ha,ha'⟩ := Digit.exists_depth_between p
      (show g.base q < g.base q + ε by linarith)
    refine le_shift_shift ha ?_
    rw [shift_q,mem_qshift,hU]
    refine ⟨?_, fun i => ?_⟩
    · rw [← mem_qshift,← shift_q]
      exact shift_anti ha'.le ((A.mem_wheel _ _).mp ((Submodule.mem_iInf ..).mpr hz.1))
    · rw [← mem_qshift,q_track]
      exact track_anti _ (show _ ≤ g.base q + d i + ε by linarith)
        ((wire_track ..).mpr (hz.2 i))

end Clip
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel
