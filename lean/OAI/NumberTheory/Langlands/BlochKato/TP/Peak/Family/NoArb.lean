module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Family.Change

/-! A family certifies tap no-arbitrage. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Spec.SE Tap Classical

variable {ι Ω A R I J K : Type} [Ring A]

namespace Family

open Filter MeasureTheory

variable [Algebra ℚ A] {μ : Measure (Mom ι)} {a : ℝ} (F : Family μ a A Ω)

theorem initial [Fintype I] (D : I → Stock ι) {row : I → R} (inj : Function.Injective row)
    (Z : Zone A R) :
    ∀ᶠ n in atTop, (F.w n).P (⋃ i, (D i).book.taps (X (row i))) =
      (↑((∑ i, F.bill (D i)) n) : EReal) := by
  let scene (s : Finset I) : Scene ι A R := ⋃ i ∈ s, (D i).book.taps (X (row i))
  filter_upwards [eventually_all.mpr (fun i => F.exact_bill (D i))] with n hn
  have h (s : Finset I) : Z.OK (scene s) ∧
      (F.w n).P (scene s) = (↑((∑ i ∈ s, F.bill (D i)) n) : EReal) := by
    induction s using Finset.induction with
    | empty =>
      have eq : scene ∅ = ∅ := by simp [scene]
      rw [eq,F.blank,Finset.sum_empty,Pi.zero_apply,EReal.coe_zero]
      exact ⟨.empty,rfl⟩
    | @insert i s hi ih =>
      have fr : Fresh (scene s) (row i) := by
        rw [fresh_iff]
        intro t ht
        obtain ⟨j,hj,_,rfl⟩ := Set.mem_iUnion₂.mp ht
        exact Avoid.X_of_ne (fun e => hi ((inj e).symm ▸ hj))
      have eq : scene (insert i s) = scene s ∪ (D i).book.taps (X (row i)) := by
        rw [Set.union_comm]; simp [scene]
      rw [eq]
      refine ⟨ih.1.book _ (Z.var _),?_⟩
      rw [(F.w n).independent ih.1 _ fr,ih.2, Finset.sum_insert hi,Pi.add_apply,EReal.coe_add,
        add_comm,← hn]
  simpa [scene] using (h Finset.univ).2

public theorem noArbitrage (families : ∀ a : ℝ, 0 < a → Nonempty (Family μ a A Ω)) :
    NoArbitrage μ A := by
  intro a ha I _ plots base cap lo R row inj c hc T cost run done_
  obtain ⟨F⟩ := families a ha
  let B (i) := seed (plots i) (base i)
  let S : Scene ι A R := ⋃ i, (B i).taps (X (row i))
  let G : Scene ι A R := Set.range fun i => (X (row i), .mark c, 0)
  have last : G ⊆ T := by rintro _ ⟨i,rfl⟩; exact done_ i
  have ok : Legal T ∧ T.Finite := by cases run <;> exact ⟨‹_›,‹_›⟩
  obtain ⟨Z, ht⟩ := Zone.exists_zone ok.1 ok.2
  have fresh j (h : Fresh S j) : Fresh G j := by
    rintro _ ⟨i,rfl⟩
    exact h (X (row i),.mark 0,(B i).base) (Set.mem_iUnion.mpr ⟨i,base_mem ..⟩)
  have change_ := F.run (ht.subset last) fresh run ht
  have scene : (⋃ i, (raise (B i) c 0).book.taps (X (row i))) = S ∪ G := by
    simp only [raise, Stock.book_cons, Book.cons_taps, stock_taps, Request.offer]
    rw [Set.union_comm]
    ext t
    simp only [S,G,Set.mem_iUnion,Set.mem_insert_iff,exists_or,Set.mem_union,Set.mem_range]
    exact or_congr (exists_congr (fun _ => eq_comm)) Iff.rfl
  have p := F.initial (fun i => stock (B i)) inj Z
  simp only [stock_taps] at p
  have q := F.initial (fun i => raise (B i) c 0) inj Z
  rw [scene] at q
  apply F.finish change_ last p q
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  exact Rate.sum _ fun i => F.init _ _ (cap i) (lo i) _ hc

end Family

end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
