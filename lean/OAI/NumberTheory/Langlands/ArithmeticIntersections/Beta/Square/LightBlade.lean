module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Square.LocalBlade
public import OAI.NumberTheory.Langlands.Rack.CellSigned
public import OAI.NumberTheory.Langlands.TestEmbedding

/-!
# Sample light

Run the full finite test in any scalar sample of an evaluation.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Square

open CategoryTheory.Langlands

open scoped Ac
open LForm Rack

variable {p : ℕ} [Fact p.Prime] [IsAlgClosed (C p)] {a : Params p} (D : Chamber a)

lemma finiteTest : Jensen.FiniteTest D.test (ends D) where
  nonempty := ends_ne D
  mean _ _ h := by
    rw [D.source, D.source]
    exact Finset.sum_congr rfl fun v _ => by rw [h (some v) (by simp [ends])]
  free f := by
    let g : D.Site → ℝ := Option.rec (D.test.source f) (fun v => f (some v))
    refine ⟨g, (D.shift_mem g).mpr rfl, fun _ h => ?_⟩
    obtain ⟨_,_,rfl⟩ := Finset.mem_map.mp h
    rfl

variable [GenericKit.{0}] {C : Ac} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
  [FBComplement C] [LMS.CompletionTheory.{0}]
  {P Q R : FG C} {L : LForm P}
  {C₀ : Ac} [Tensor C₀] [Rows C₀] {T : LMS C₀}
  {ρ : RowFun C₀ (FB C)} (f : T.Embedding ((FB.system C).pull ρ))
  {g : Gens T D.Site}

theorem light [Jensen.PrimitiveWorks.{0,0}] (hc : (FB.system C).Convolution) (h : Joint D.test T g) :
    ∃ m, Joint D.test (FB.system C) m ∧
      ∀ {A y}, y ∈ g A → CellMark D.test m (fun i => (ρ.row A).asCell (f (y i))) := by
  let m : Gens (FB.system C) D.Site := fun B => {x | ∃ A, ∃ y ∈ g A, ∃ j : (ρ.row A).Iso B,
    ∀ i, x i = (FB.system C).act j (f (y i))}
  refine ⟨m, h.of_embedding f (finiteTest D) hc (fun hx => hx), ?_⟩
  intro A y hy
  apply Mark.asCell
  exact Mark.of_mem ⟨_,_,hy,.refl _,fun _ => by rw [LMS.act_refl]⟩

theorem light_restrict [NatTransferWorks.{0,0}]
    {g : Gens (FB.system C) D.Site} (h : Joint D.test (FB.system C) g)
    {x : D.Site → Cell L} (hx : CellMark D.test g x)
    {j : Mor Q P} {q : Mor P R} (s : ShortExactA j q)
    (proj : ∀ i, Cell.project s.epic (x i) = 0) :
    CellMark D.test g (fun i => Cell.restrict s.monic (x i)) := by
  apply ((hx .neg).restrict s.monic).mark
  simpa only [Cell.rk_restrict_project s (x _), proj, EBT.Cell.rk_zero, add_zero]
    using le_antisymm ((hx .neg).le_rank h) ((hx .pos).rank_le h)

/-- Finite-test expression rule for uniform limits, d₁ variant. -/
lemma signed_limit {Ω : Type} [Finite Ω] {J : JensenTest Ω} {i : Side}
    {g : Gens (FB.system C) Ω} {x : Ω → Cell L}
    (h : ∀ ε > 0, ∃ w, CellSigned J g i w ∧ ∀ z, rdist (x z) (w z) ≤ ε) :
    CellSigned J g i x := by
  apply cellSigned_of_approx (.of_finite _)
  intro ε hε
  obtain ⟨w,hw,l⟩ := h _ (half_pos hε)
  have f (u v : Cell L) : i.gap u v ≤ rdist u v := by
    cases i
    · exact gap_le_rdist ..
    · rw [rdist_comm]
      exact gap_le_rdist ..
  refine ⟨w,hw,(add_le_add ((f ..).trans (l _)) ?_).trans (add_halves ε).le⟩
  refine Mean.le_const _ (.of_finite _) fun z => (f ..).trans ?_
  rw [rdist_comm]
  exact l z

lemma signed_order {Ω : Type} {J : JensenTest Ω} [NatTransferWorks.{0,0}]
    {g : Gens (FB.system C) Ω} (h : Joint J (FB.system C) g) {t : Finset Ω}
    (hf : Jensen.FiniteTest J t)
    {x y : Ω → Cell L} (hx : CellSigned J g .pos x) (hy : CellSigned J g .neg y)
    (ht : ∀ i ∈ t, x i ≤ y i) :
    x J.center ≤ y J.center := by
  apply gap_nonpos.mp
  refine (hx.gap hy h).trans ?_
  rw [hf.mean _ (fun _ => 0) (fun i hi => gap_eq_zero.mpr (ht i hi)), Mean.const]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Square
