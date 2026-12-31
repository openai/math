module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Projection
public import OAI.NumberTheory.Langlands.BlochKato.SW.TapeRate

/-!
# Basic extractions

Common environment and rate lemmas.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open _root_.MeasureTheory Filter Cal Probability.Langlands.Cov _root_.Matrix
open scoped Classical Topology ComplexOrder Norms.Frobenius _root_.OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius
open EN Lab Assay
open scoped RealInnerProductSpace
section

variable {I V : Type} {U : UFrame I}
  {Ω : I → Type} [∀ i, MeasurableSpace (Ω i)]
  {μ : ∀ i, Measure (Ω i)}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

lemma rates_congr {f g : V → ∀ i, Ω i → ℝ} {r}
    (h : U.Rates μ f r) (e : ∀ᶠ i in U.f, ∀ x z, g x i z = f x i z) :
    U.Rates μ g r := by
  have a (w : U.Spot μ) (x) : w.eval (g x) = w.eval (f x) :=
    w.eval_eq (((h.tame x).tendsto w).congr' ((w.fst.eventually e).mono fun _ h => (h x _).symm))
  refine ⟨fun x => (h.tame x).congr (e.mono fun _ h => .of_forall fun z => (h x z).symm),
    h.rates, fun w x => ?_, fun w x => ?_⟩
  · simp_rw [a]; exact h.concave w x
  · simp_rw [a]; exact h.deriv w x

lemma rates_zero : U.Rates μ (fun (_ : V) _ _ => 0) 0 := by
  refine ⟨fun _ => .const _, .const _, fun _ _ => concaveOn_const _ convex_univ, ?_⟩
  intro w x
  rw [show w.eval (0 : ∀ i, Ω i → V) = 0 from w.eval_eq tendsto_const_nhds, inner_zero_left]
  exact hasDerivAt_const ..

end

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {n : ℕ} {B : Movie K n 1} {T : Type} {H : Hall B T} {W : Wave B} [Fintype T] [NeZero n]
  {r : Roll K} {R : Theater B.C r} {E : Env H W R}

namespace Env.Sound

variable (h : E.Sound)
include h

lemma unit : W.Unit := h.calibrated.round_unit

lemma speed : ∀ᶠ i in W.U.f, UnitSpeed B (W.engine R i).X (W.k i) :=
  (h.calibrated.wide.eventually (eventually_gt_atTop 0)).mono fun _ g => h.theater.rate g

lemma fine (i) : (W.engine R i).Fine := h.theater.fine _

lemma core (i) : (W.engine R i).CoreLaw := (h.fine i).toCoreLaw

lemma basic (i a) : (W.eye R i a).Basic (W.μ a i) := by
  cases a
  · exact (h.core i).rel
  · exact (h.core i).axis ..

lemma read_off (y a x i) (z : W.X a i) (hz : z ∉ H.zone a) :
    E.readAt y a x i z = 0 := by
  rw [readAt,h.hall.sound_off _ _ hz,read,(h.basic i a).zero_right,(h.basic i a).zero_right,
    sub_self]

end Env.Sound

/-- Every patch, including inactive primes. -/
lemma Heard.all (h : E.Sound) {y S} (g : Heard E y S) (a) :
    W.U.Rates (W.μ a) (E.readAt y a) (S.R a) := by
  by_cases ha : a ∈ H.patches
  · exact g.rates a ha
  · rw [show E.readAt y a = (fun _ _ _ => 0) by funext; exact h.read_off _ _ _ _ _ fun hz => ha hz.1,
      show S.R a = 0 by funext; exact g.valid.tight.off _ _ _ fun hz => ha hz.1]
    exact rates_zero

end OAI.NumberTheory.Langlands.BlochKato.SW
