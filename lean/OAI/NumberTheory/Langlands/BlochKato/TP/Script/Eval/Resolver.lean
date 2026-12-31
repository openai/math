module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval.Platen
public import OAI.NumberTheory.Langlands.ED.Code.Shift
public import OAI.ArithmeticGeometry.Langlands.Script.Request
import OAI.NumberTheory.Langlands.ED.Width.WidthCone

/-!
# Resolving columns by samples
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval

open ED ED.Torsion ArithmeticGeometry.Langlands.Script Generic Sea
open scoped Ac Scalar
variable {C : Ac.{0}} [Tensor C] [Scalar C] [Sea C]
variable {d : Type} [Fintype d]

open ED.Code Filter
variable [Division] [TorsionData] [Phases] [Abel C]
variable {I : Type} [Fintype I] {Y : C}

section

open Classical in
def rewire {J : Type} (s : I → J) (r : Row d I) : Row d J where
  W := r.W
  nonneg := r.nonneg
  coeff j := ∑ i, if s i = j then r.coeff i else 0
  mem j := Submodule.sum_mem _ fun i _ => by
    split
    · exact r.mem i
    · exact Submodule.zero_mem _

end

variable [TorsionLaws]

namespace Still

/-- Passes a slot-read test. -/
def Tests (z : Still d Y) (c : Param d) (r : Row d I) (x : I → El Y) :=
  ∑ i, z.look r.W (shift r.W c (r.coeff i)) (x i) = 0

lemma test_rewire {J : Type} [Fintype J] (z : Still d Y) (c) (r : Row d I)
    (s : I → J) (x) :
    z.Tests c (rewire s r) x ↔ z.Tests c r (x ∘ s) := by
  classical
  simp only [Tests, rewire, map_sum, Mor.sum_apply]
  rw [Finset.sum_comm]
  refine eq_iff_eq_cancel_right.mpr ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (s i)]
  · simp
  · intro j _ h; simp [Ne.symm h]
  · simp

end Still

namespace Platen
variable (p : Platen d Y)

/-- A parameter-dependent constraint on Y-tuples can be read here
by finitely many shifted tests. Pass forward all solutions through
first reads; recognize solutions under the envelope E via second reads. -/
def Resolves (E : Sb Y) (G : Param d → Sb (Vec I Y)) : Prop :=
  ∃ S : Finset (Row d I),
    (∀ c v, v ∈ G c → ∀ j, ∀ r ∈ S, (p.x j).Tests c r (fun i => p.first j (proj Y i v))) ∧
    ∀ c v, (∀ i, proj Y i v ∈ E) →
      (v ∈ G c ↔ ∀ r ∈ S, p.back.Tests c r (fun i => proj Y i v))

variable (E : Sb Y)

lemma resolves_top : p.Resolves E (fun _ => (⊤ : Sb (Vec I Y))) :=
  ⟨∅, by simp⟩

variable {p E} {G H : Param d → Sb (Vec I Y)}

lemma Resolves.inf (h : p.Resolves E G) (k : p.Resolves E H) :
    p.Resolves E (fun c => G c ⊓ H c) := by
  classical
  obtain ⟨S, a, b⟩ := h
  obtain ⟨T, d, e⟩ := k
  refine ⟨S ∪ T, fun c v h j r hr => ?_, fun c v h => ?_⟩
  · rcases Finset.mem_union.mp hr with h'|h'
    · exact a c v h.1 j r h'
    · exact d c v h.2 j r h'
  · rw [Sb.mem_inf, b c v h, e c v h]
    simp only [Finset.mem_union, or_imp, forall_and]

lemma resolves_inf {α : Type*} (s : Finset α) (f : α → Param d → Sb (Vec I Y))
    (h : ∀ a ∈ s, p.Resolves E (f a)) :
    p.Resolves E (fun c => s.inf fun a => f a c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (p.resolves_top (I := I) E)
  | insert _ _ _ ih =>
    simp only [Finset.inf_insert]
    exact (h _ (by simp)).inf (ih fun a ha => h a (by simp [ha]))

lemma Resolves.pull {J : Type} [Fintype J] (h : p.Resolves E G) (s : I → J) :
    p.Resolves E (fun c => (Req.sel Y s).pull (G c)) := by
  classical
  obtain ⟨S, a, b⟩ := h
  have eq v i : proj Y i (Req.sel Y s v) = proj Y (s i) v := by
    simp [Req.sel, bipro.lift_apply, proj]
  refine ⟨S.image (rewire s), fun c v h j r hr => ?_, fun c v h => ?_⟩
  · obtain ⟨r, h', rfl⟩ := Finset.mem_image.mp hr
    rw [Still.test_rewire]
    rw [Mor.mem_pull] at h
    simpa only [eq, Function.comp_def] using a _ _ h j r h'
  · rw [Mor.mem_pull, b]
    · simp [Still.test_rewire, eq, Function.comp_def]
    · intro i
      rw [eq]
      exact h _

variable [PhaseLaws] (p E)

lemma resolves_scalar (c : I → K0) :
    p.Resolves E (fun _ => (Req.row Y c).ker) := by
  let r : Row d I :=
    ⟨0, Width.nonneg_zero, fun i => c i • 1, fun i => Submodule.smul_mem _ _ gamma_one⟩
  have test {D : C} (x : Still d D) (t : Param d) (v) :
      x.Tests t r v ↔ ∑ i, c i • v i = 0 := by
    have sh : shift 0 t 1 = 1 := by funext z; simp [shift_apply, hol]
    simp only [Still.Tests, r, map_smul, sh, x.look_one, Scalar.smul_act, Mor.one_apply]
  have eq (v) : v ∈ (Req.row Y c).ker ↔ ∑ i, c i • proj Y i v = 0 := by
    rw [Mor.mem_ker, Req.row, Mor.sum_apply]
    simp [Scalar.smul_act]
  refine ⟨{r}, fun t v h j r' hr => ?_, fun t v _ => by simp [eq, test]⟩
  rw [Finset.mem_singleton.mp hr, test]
  simp [← Scalar.act_smul _ (p.first j), ← Mor.map_sum, (eq _).mp h]

lemma resolves_sol
    {L : Type} {ar : L → Type} [∀ l, Fintype (ar l)] (R : Req ar I)
    (g : Param d → Pal ar Y)
    (h : ∀ t ∈ R.tests, p.Resolves E (fun c => g c t.1)) :
    p.Resolves E (fun c => R.sol (g c) (fun _ => ⊤)) := by
  simp only [Req.sol, Sb.prodPi_top, top_inf_eq]
  exact Resolves.inf
    (resolves_inf R.eqs (fun a _ => (Req.row Y a).ker) (fun _ _ => resolves_scalar ..))
    (resolves_inf R.tests (fun t c => (Req.sel Y t.2).pull (g c t.1))
      (fun t ht => (h t ht).pull t.2))

end Platen

end OAI.NumberTheory.Langlands.BlochKato.TP.Script.Eval
