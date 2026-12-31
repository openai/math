module

public import OAI.ArithmeticGeometry.Langlands.LAND.CertificateAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Quiz
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
import OAI.NumberTheory.Langlands.RepeatBasic
import OAI.NumberTheory.Langlands.LMS.Centered

/-! # Encoding a landscape certificate in the closed quiz language -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND

open NumberTheory.Langlands Probability.Langlands


open ArithmeticIntersections.Sep

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {I : Type} [Finite I] {n : ℕ} (r : Ruler E) (y : I → E) (ε : ℝ)
  (G : Finset (MatIso (Word n I) (Word n I)))
variable {C : Ac.{0}} [Tensor C] [Rows C] [QLinear C]


def test (z : Quiz.Report (Word n I) Unit) : Prop :=
  (∀ g, Local (fun i ↦ y i = 0) g → z () g () none = 0) ∧
  (∀ g ∈ G, (∃ a, Local (fun i ↦ y i = a) g) → z () g () none ≤ ε) ∧
  (∀ σ, z () (move n σ) () none ≤ r.C * travel y σ + ε) ∧
  (∀ σ : Equiv.Perm I, Function.Involutive σ → ∀ t : ℝ, 0 ≤ t →
    |z () (move n σ).symm () (some t) - normalCall (z () (move n σ) () none) t| ≤ ε) ∧
  (∀ σ k a b, Swaps y σ k a b → |z () (move n σ) () none - r.s k (b - a)| ≤ ε)

private lemma cont (g : MatIso (Word n I) (Word n I)) (t : Option ℝ) :
    Continuous (fun z : Quiz.Report (Word n I) Unit => z () g () t) := by
  fun_prop

def certQuiz (cap : ℝ) : Quiz (Word n I) Unit where
  cap := cap
  test := {z | test r y ε G z}
  closed := by
    simp only [test, Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ ?_)))
    all_goals repeat' apply isClosed_iInter; intro
    · exact isClosed_eq (cont ..) continuous_const
    · exact isClosed_le (cont ..) continuous_const
    · exact isClosed_le (cont ..) continuous_const
    · exact isClosed_le ((cont ..).sub
        ((continuous_normalCall_left _).comp (cont ..))).abs continuous_const
    · exact isClosed_le ((cont ..).sub continuous_const).abs continuous_const

def parcel (cap : ℝ) : Parcel where
  I := Word n I
  T := Unit
  quiz := certQuiz r y ε G cap

variable {S : LMS C} {h : ℝ} {A : Row C}

private lemma rot (g : MatIso (Word n I) (Word n I))
    (x : S (A.reps (Word n I))) (h t : ℝ) :
    gap x (shift (S.gate g.symm x) (h*t)) = gap (S.gate g x) (shift x (t*h)) := by
  rw [← S.gap_gate g.symm (S.gate g x), S.gate_symm_gate, S.gate_shift, mul_comm t]

lemma test_iff (hh : 0 < h) (x : Unit → S (A.reps (Word n I))) :
    test r y ε G (Quiz.report h x) ↔ Cert S r y ε G h A (x ()) := by
  simp only [test, Quiz.report, rot, div_eq_zero_iff, hh.ne', or_false, dist_eq_zero,
    eq_comm (a := x ())]
  constructor
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨a, fun g hg h' ↦ (div_le_iff₀ hh).mp (b g hg h'), c,d,e⟩
  · rintro ⟨a,b,c,d,e⟩
    exact ⟨a, fun g hg h' ↦ (div_le_iff₀ hh).mpr (b g hg h'), c,d,e⟩

variable {r y ε G}

lemma cert_of_won (hh : 0 < h) {cap : ℝ}
    (hw : (parcel r y ε G cap).Won S A h) :
    ∃ x, Cert S r y ε G h A x := by
  obtain ⟨x, hx⟩ := hw
  exact ⟨_, (test_iff r y ε G hh x).mp hx.success⟩

omit [QLinear C] in
private lemma detected [S.Pure] (x : S A) : Quiz.Detect x := by
  rw [Quiz.Detect, ← S.mul_zero_zero A A, S.dist_mul_sq_of_pure, S.rk_zero]
  ring

lemma Cert.won [S.Pure] {cap : ℝ} {x : S (A.reps (Word n I))}
    (hx : Cert S r y ε G h A x) (hh : 0 < h)
    (hl : shift 0 (-(cap*h)) ≤ x) (hu : x ≤ shift 0 (cap*h)) :
    (parcel r y ε G cap).Won S A h :=
  ⟨fun _ ↦ x, (test_iff r y ε G hh (fun _ ↦ x)).mpr hx, fun _ ↦ hl, fun _ ↦ hu,
    fun _ ↦ detected _, fun _ _ _ _ ↦ detected _⟩

end OAI.ArithmeticGeometry.Langlands.LAND
