module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Sea.World
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge.Moments
import OAI.Probability.Langlands.Orient.Coupling
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage

/-! # Coupling of evaluations for local worlds -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open MeasureTheory.Langlands Probability.Langlands

open scoped Ac Topology
open _root_.MeasureTheory Arith Filter Arith.PlaceBridge

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {p : Passage U R S} {v : ∀ i, (R i).Place} {w : S.Place}
  {R₀ : Arith} {v₀ : R₀.Place}

lemma bdd_probe (P : Probe p v) :
    ∃ r, ∀ᶠ i in U.f, ∀ e : (v i).Eval, |e.len (P.X i).obj| ≤ r := by
  obtain ⟨c, h⟩ := P.q.ui.rank
  refine ⟨width P.a P.b * c, h.mono fun i hi e ↦ ?_⟩
  rw [abs_of_nonneg (e.len_nonneg _)]
  calc
    _ ≤ e.len ((v i).reduce P.a P.b (P.A i).obj) := by
      rw [e.len_exact ((v i).isLocal_reduce _ _ _) (P.X i).short]
      exact le_add_of_nonneg_right (e.len_nonneg _)
    _ ≤ _ := by
      rw [e.len_reduce]
      have he : (R i).rk (P.A i).obj = (P.A i).rank := (R i).rank_iso (P.A i).iso
      rw [he]
      exact mul_le_mul_of_nonneg_left hi (by simp [width])

public theorem sea_exists (br : PlaceBridge p v w) (h : br.Moments)
    (δ : ∀ i, v₀.Eval → (v i).Eval) (c : ∀ i, Continuous (δ i))
    (mp : ∀ i, v₀.law.map (δ i) = (v i).law) :
    Nonempty (Sea br δ) := by
  let a (P : Probe p v) (i) : C(v₀.Eval, ℝ) :=
    ⟨_, (Place.Eval.continuous_len _ (P.X i).obj).comp (c i)⟩
  let b (P : Probe p v) : C(w.Eval, ℝ) :=
    ⟨_, Place.Eval.continuous_len _ (P.win br).obj⟩
  have cp : Nonempty (Orient.Coupling v₀.law w.law U.f a b) := by
    refine Orient.couple_moments a b (fun P ↦ ?_) (fun t ↦ ?_)
    · obtain ⟨r, hr⟩ := bdd_probe P
      exact ⟨r, hr.mono fun i hi x ↦ hi (δ i x)⟩
    · refine (h t).congr' (Eventually.of_forall fun i ↦ ?_)
      have cont (l : List (Probe p v)) :
          Continuous fun e : (v i).Eval ↦ (l.map fun P ↦ e.len (P.X i).obj).prod := by
        induction l with
        | nil => exact continuous_const
        | cons P l ih => exact (Place.Eval.continuous_len _ _).mul ih
      rw [← mp]
      exact integral_map (c i).aemeasurable (cont t).aestronglyMeasurable
  obtain ⟨C⟩ := cp
  exact ⟨{
    base := {
      sample := C.Ω
      law := C.law
      eval := C.left
      continuous_eval := C.left.continuous
      map_eval := (mapOrZero_eq_map C.left.continuous.measurable.aemeasurable).symm.trans C.map_left }
    atNew := C.right
    continuous := C.right.continuous
    map := (mapOrZero_eq_map C.right.continuous.measurable.aemeasurable).symm.trans C.map_right
    clock := C.clock
    proj := C.fst
    old := C.snd
    len := fun q s t X z ↦ C.tendsto z ⟨_, _, q, s, t, X⟩ }⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
