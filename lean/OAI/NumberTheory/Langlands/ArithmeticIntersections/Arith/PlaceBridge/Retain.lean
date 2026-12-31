module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SampleAPI

/-! # Examples of retained partitions for Ferry.patch

Finite events displayed by fixed distinct vectors of lengths of
subobjects in a window, for instance a decomposition displaying
indicators times a width. Transport the subobjects; then preserve
the display in the target (some events may disappear).
 -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge
open Filter Topology
open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
    {p : Passage U R S} {v : ∀ i, (R i).Place} {w : S.Place}
    {J K : Type} [Finite J]

lemma palette_open {Ω : Type} [TopologicalSpace Ω] {g : Ω → J}
    {d : J → K → ℝ} (hd : Function.Injective d) (ct : Continuous fun e => d (g e))
    (j) : IsOpen {e | g e = j} := by
  have o := ((Set.toFinite {k | k ≠ j}).image d).isClosed.isOpen_compl
  simpa only [Set.preimage, Set.mem_compl_iff, hd.mem_set_image,
    Set.mem_ofPred_eq, not_not] using o.preimage ct

theorem retain [SampleAPI] (br : PlaceBridge p v w)
    {A : ∀ i, (R i).Bundle} {B : S.Bundle}
    (q : Bridge p A B) {a b}
    (X : K → ∀ i, Sb ((v i).reduce a b (A i).obj))
    (f : ∀ i, (v i).Eval → J)
    {d : J → K → ℝ} (hd : Function.Injective d)
    (hf : ∀ᶠ i in U.f, ∀ (e : (v i).Eval) k, e.len (X k i).obj = d (f i e) k) :
    ∃ g : w.Eval → J,
      (∀ (e : w.Eval) k, e.len (br.win q a b (X k)).obj = d (g e) k) ∧
      (∀ j, IsOpen {e | g e = j}) ∧
      ∀ e (s : br.Sample e), ∀ᶠ z in s.V.f, f z.1 z.2 = g e := by
  let D (e : w.Eval) k := e.len (br.win q a b (X k)).obj
  have lim e (s : br.Sample e) : Tendsto (fun z => d (f z.1 z.2)) s.V.f (𝓝 (D e)) :=
    tendsto_pi_nhds.mpr fun k => (s.len q a b (X k)).congr'
      ((s.proj.eventually hf).mono fun _ h => h _ _)
  have hz e : D e ∈ Set.range d := by
    obtain ⟨s⟩ := SampleAPI.sample br e
    exact (Set.finite_range _).isClosed.mem_of_tendsto (lim e s)
      (.of_forall fun _ => Set.mem_range_self _)
  choose g eq using hz
  let U j := (d '' {k | k ≠ j})ᶜ
  have o j : IsOpen (U j) :=
    ((Set.toFinite _).image _).isClosed.isOpen_compl
  have m j k : d k ∈ U j ↔ k = j := by simp [U,hd.mem_set_image]
  refine ⟨g,fun e => congrFun (eq e).symm,?_,?_⟩
  · have ct : Continuous D := continuous_pi fun _ => Place.Eval.continuous_len w _
    exact palette_open hd (by simpa only [eq])
  · intro e s
    have h := lim e s
    rw [← eq] at h
    exact (h.eventually ((o _).mem_nhds ((m _ _).mpr rfl))).mono fun _ => (m _ _).mp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge
