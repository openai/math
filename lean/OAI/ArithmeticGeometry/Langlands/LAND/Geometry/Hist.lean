module

public import OAI.ArithmeticGeometry.Langlands.LAND.Geometry.Lens

/-!
# Histograms (multisets of colors)
-/

@[expose] public section

noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.LAND.Geometry

variable {α β I J : Type} [Fintype I] [Fintype J]

def hist (f : I → α) : Multiset α := Finset.univ.val.map f

@[simp] theorem card_hist (f : I → α) : (hist f).card = Fintype.card I := by
  simp [hist]

@[simp] theorem map_hist (f : I → α) (g : α → β) :
    (hist f).map g = hist (fun i => g (f i)) := by simp [hist]

theorem hist_equiv (e : I ≃ J) (g : J → α) :
    hist (fun i => g (e i)) = hist g := by
  unfold hist
  simpa only [Multiset.map_map, Function.comp_def] using
    congrArg (Multiset.map g) (Multiset.map_univ_val_equiv e)

theorem hist_count [DecidableEq α] (f : I → α) (a : α) [Fintype {i // f i = a}] :
    (hist f).count a = Fintype.card {i // f i = a} := by
  simp only [hist, Multiset.count_map, ← Finset.filter_val]
  rw [Fintype.card_subtype]
  simp [eq_comm]
  rfl

theorem align {f : I → α} {g : J → α} (h : hist f = hist g) :
    ∃ e : I ≃ J, ∀ i, g (e i) = f i := by
  classical
  let e (a : α) : {i // f i = a} ≃ {j // g j = a} :=
    Fintype.equivOfCardEq (by rw [← hist_count, ← hist_count, h])
  exact ⟨_, Equiv.ofFiberEquiv_map e⟩

theorem hist_sum (f : I ⊕ J → α) :
    hist f = hist (fun i => f (.inl i)) + hist (fun j => f (.inr j)) := by
  unfold hist
  rw [← Finset.univ_disjSum_univ]
  simp [Finset.disjSum, Multiset.disjSum]


theorem hist_const (a : α) :
    hist (fun _ : I => a) = Fintype.card I • ({a} : Multiset α) := by
  simp [hist, Multiset.nsmul_singleton]

theorem histogram (m : Multiset α) :
    ∃ (A : Type) (_ : Fintype A) (f : A → α), hist f = m := by
  induction m using Multiset.induction with
  | empty =>
    exact ⟨Empty, inferInstance, Empty.elim, by simp [hist]⟩
  | cons a m ih =>
    obtain ⟨A, _, f, rfl⟩ := ih
    refine ⟨Unit ⊕ A, inferInstance, Sum.elim (fun _ => a) f, ?_⟩
    rw [hist_sum]
    simp [hist_const]

theorem histogram_size (m : Multiset α) (h : m.card = Fintype.card I) :
    ∃ f : I → α, hist f = m := by
  obtain ⟨A, _, g, rfl⟩ := histogram m
  rw [card_hist] at h
  exact ⟨_, hist_equiv (Fintype.equivOfCardEq h.symm) g⟩

/-- Decode a histogram over prescribed base. -/
theorem histogram_lift (m : Multiset α) (g : α → β) (f : I → β)
    (h : m.map g = hist f) :
    ∃ y : I → α, hist y = m ∧ ∀ i, g (y i) = f i := by
  obtain ⟨A, _, x, rfl⟩ := histogram m
  rw [map_hist] at h
  obtain ⟨e, he⟩ := align h.symm
  exact ⟨_, hist_equiv e x, he⟩

end OAI.ArithmeticGeometry.Langlands.LAND.Geometry
