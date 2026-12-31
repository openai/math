module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel.Clip
import OAI.NumberTheory.Langlands.Digit.DA.Cyclic

/-!
# Exchange folded with unfolded packet
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel

open Digit Reading Filter MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime]
variable {D : Type} [AddCommGroup D] [Finite D]
local notation "R" => AinfC p
variable {N : Type} [Nontrivial N] [VerticalSystem]
variable {c : LocalScene p N} {a : Apt N} {t : ℝ}

namespace Clip
open Copy
variable (g : Clip p D) {s : State c.D.data D}
variable (A : Axes p D) (o : Octave p)

variable [SaveAPI]

def Pass (s : State c.D.data D) (a : Apt N) (t : ℝ) (r : Row p D) (q) (d : ℝ) :=
  ENNReal.ofReal d ≤ (c.spectrum s).profile a t id r.reading q

lemma base_pass (h : c.Held s (0,0) id) :
    (∀ i, ∀ᵐ q ∂Λ Plane, q ∈ o.band → Pass s a 0 (A.row i) q (g.base q)) ↔
    c.Held s (0,g.t) id ∧ c.Held s (a.atTime g.t g.b) id := by
  rw [show (0,g.t) = a.atTime 0 (g.spot 0) by simp [Apt.atTime,spot],
      show a.atTime g.t g.b = a.atTime 0 (g.spot g.b) by simp [Apt.atTime,spot],
      A.held_iff h o.hu o.hr,A.held_iff h o.hu o.hr]
  simp only [Pass,baseline,ENNReal.ofReal_max,max_le_iff,imp_and,Filter.eventually_and,
    forall_and,Octave.band]

variable [DigitLaws]

lemma pass_twist (h : c.Held s (0,t) id) (r : Row p D) (j q d) :
    Pass s a t (twist r j) (((p:ℝ)^j) • q) ((p:ℝ)^j * d) ↔ Pass s a t r q d := by
  choose y hy using fun i => DA.ofCoeff_surjective p r.k (r.f (DA.ι p i))
  have h' : c.window.Held (c.constState s) (0,t) id := h
  have e := Copy.profile_phi h' a r.k y j q
  unfold Pass
  rw [twist_digit hy,r.reading_digit hy,ENNReal.ofReal_mul (amp p j).le]
  change (c.spectrum s).profile _ _ _ _ _ =
    _ * (c.spectrum s).profile _ _ _ _ _ at e
  rw [e, ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr (amp p j)).ne' ENNReal.ofReal_ne_top]

lemma pass_equiv (h : c.Held s (0,0) id) (h' : c.Held s (0,g.t) id) (i j q) :
    Pass s a 0 (twist (g.home.r i) j) (((p:ℝ)^j) • q)
      (g.demand i j (((p:ℝ)^j) • q)) ↔
    Pass s a g.t (g.home.r i) q (g.home.d i q) := by
  rw [demand_scale, pass_twist h]
  simp only [Pass]
  rw [(c.spectrum s).profile_transport h h' a (g.home.r i).valid_reading]
  simp

lemma demand_pass (h : c.Held s (0,0) id) (h' : c.Held s (0,g.t) id) (i) :
    (∀ j, ∀ᵐ q ∂Λ Plane, q ∈ o.band →
      Pass s a 0 (twist (g.home.r i) j) q (g.demand i j q)) ↔
    ∀ᵐ q ∂Λ Plane, Pass s a g.t (g.home.r i) q (g.home.d i q) := by
  constructor
  · intro hc
    have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hall : ∀ᵐ q ∂Λ Plane, q ∈ o.band →
        ∀ j, Pass s a 0 (twist (g.home.r i) j) q (g.demand i j q) :=
      (ae_all_iff.mpr hc).mono fun _ hh hq j => hh j hq
    filter_upwards [ae_octave o.hu o.hr hp hall] with q hh
    obtain ⟨j,hj⟩ := hh
    exact (g.pass_equiv h h' i j q).mp (hj j)
  · intro hc j
    filter_upwards [ae_smul hc (inv_ne_zero (amp p j).ne')] with q hq _
    simpa only [smul_inv_smul₀ (amp p j).ne'] using
      (g.pass_equiv h h' i j _).mpr hq

/-- Identity of states means interchangeable in arbitrary surroundings. -/
theorem exchange (c : LocalScene p N) (a : Apt N) :
    (g.cut A o).state c a 0 = c.D.record (0,0) id ⊔ g.state c a := by
  have band (q : Plane) (f : Plane → ℝ) (v : ℝ≥0∞) :
      ENNReal.ofReal (o.band.indicator f q) ≤ v ↔
        (q ∈ o.band → ENNReal.ofReal (f q) ≤ v) := by
    by_cases h : q ∈ o.band <;> simp [h]
  refine eq_of_forall_ge_iff fun s => ?_
  simp only [state,sup_le_iff,← c.held_iff,Cut.state_le,cut,band,
    Sum.forall,Prod.forall,Sum.elim_inl,Sum.elim_inr]
  refine and_congr_right fun h => ?_
  constructor
  · rintro ⟨hx,hy⟩
    obtain ⟨h',h''⟩ := (g.base_pass A o h).mp hx
    exact ⟨⟨h',fun i => (g.demand_pass o h h' i).mp (hy i)⟩,h''⟩
  rintro ⟨⟨h',hy⟩,h''⟩
  exact ⟨(g.base_pass A o h).mpr ⟨h',h''⟩, fun i => (g.demand_pass o h h' i).mpr (hy i)⟩

end Clip
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel
