module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim.Rules
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Signal widths

`Fits b x` when x's observation can be done with b signals, i.e. there are
at most b *distinct* nonconstant signals among its observables.
`Thin b α` means this even unrestricted (`Fits b (id : α → α)`).
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim

variable {Ω Θ : Type} {b c : ℕ}
variable {α β : Type} [View α] [View β]

/-- x fits in b bits. -/
@[expose] def Fits (b : ℕ) (x : Ω → α) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ b ∧ ∃ basis : I → Ω → Bool,
    ∀ s, Obs s → (∃ i, ∀ ω, s (x ω) = basis i ω) ∨ (∃ v, ∀ ω, s (x ω) = v)

/-- Width of all values of α is bounded by b. -/
@[expose] def Thin (b : ℕ) (α : Type) [View α] : Prop :=
  Fits b (id : α → α)

namespace Fits

variable {x : Ω → α}

lemma mono (h : Fits b x) (l : b ≤ c) : Fits c x := by
  obtain ⟨I,i,k,h'⟩ := h
  exact ⟨I,i,k.trans l,h'⟩

lemma pull (h : Fits b x) (p : Θ → Ω) : Fits b (fun t ↦ x (p t)) := by
  obtain ⟨I,i,k,v,hv⟩ := h
  refine ⟨I,i,k,(fun j t ↦ v j (p t)),fun s hs ↦ ?_⟩
  rcases hv s hs with ⟨j,h⟩|⟨j,h⟩
  · exact .inl ⟨j, fun t ↦ h (p t)⟩
  · exact .inr ⟨j, fun t ↦ h (p t)⟩

lemma map (h : Fits b x) {u : α → β} (hu : Wired u) : Fits b (fun ω ↦ u (x ω)) := by
  obtain ⟨I,i,k,v,hv⟩ := h
  refine ⟨I,i,k,v,fun s hs ↦ ?_⟩
  rcases hu s hs with hs' | ⟨q,hq⟩
  · exact hv _ hs'
  · exact .inr ⟨q, fun ω ↦ hq (x ω)⟩

lemma pair {y : Ω → β} (hx : Fits b x) (hy : Fits c y) :
    Fits (b+c) (fun ω ↦ (x ω, y ω)) := by
  obtain ⟨I,i,k,r,h⟩ := hx
  obtain ⟨J,j,l,s,g⟩ := hy
  refine ⟨I ⊕ J, inferInstance, by simpa using Nat.add_le_add k l, Sum.elim r s, ?_⟩
  rintro _ (⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩)
  · exact (h _ ht).imp_left fun ⟨a,v⟩ ↦ ⟨.inl a,v⟩
  · exact (g _ ht).imp_left fun ⟨a,v⟩ ↦ ⟨.inr a,v⟩

lemma pi {I : Type} [Fintype I] {δ : I → Type} [∀ i, View (δ i)]
    {y : Ω → ∀ i, δ i} {m : I → ℕ} (h : ∀ i, Fits (m i) (fun ω ↦ y ω i)) :
    Fits (∑ i, m i) y := by
  choose J f H using h
  choose r g using fun i ↦ (H i).2
  refine ⟨(i : I) × J i, inferInstance, ?_, fun t ↦ r t.1 t.2, ?_⟩
  · rw [Fintype.card_sigma]
    exact Finset.sum_le_sum fun i _ ↦ (H i).1
  rintro _ ⟨i,t,ht,rfl⟩
  exact (g i _ ht).imp_left fun ⟨a,v⟩ ↦ ⟨⟨i,a⟩,v⟩

lemma of_comap {γ : Type} (e : γ → α) (he : Function.Injective e) {y : Ω → γ}
    (h : Fits b (fun ω ↦ e (y ω))) : letI := View.comap e he; Fits b y := by
  obtain ⟨I,i,k,r,h⟩ := h
  let := View.comap e he
  change Fits b y
  exact ⟨I,i,k,r,by rintro _ ⟨s,t,rfl⟩; exact h _ t⟩

lemma nat {z : Ω → ℕ} (h : ∀ ω, z ω < 2^b) : Fits b z := by
  refine ⟨Fin b, inferInstance, by simp, fun i ω ↦ (z ω).testBit i, ?_⟩
  rintro _ ⟨i,rfl⟩
  rcases lt_or_ge i b with k|k
  · exact .inl ⟨⟨i,k⟩,fun _ ↦ rfl⟩
  · exact .inr ⟨false, fun ω ↦ Nat.testBit_lt_two_pow
      ((h ω).trans_le (Nat.pow_le_pow_right (by decide) k))⟩

end Fits

namespace Thin
lemma mono (h : Thin b α) (l : b ≤ c) : Thin c α := Fits.mono h l

lemma fits (h : Thin b α) (x : Ω → α) : Fits b x := Fits.pull h x

lemma unit : Thin 0 Unit :=
  ⟨Empty,inferInstance,by simp, Empty.elim, fun _ h ↦ False.elim h⟩

lemma bool : Thin 1 Bool := by
  refine ⟨Unit,inferInstance,by simp,fun _ ↦ id, ?_⟩
  rintro _ rfl; exact .inl ⟨(), fun _ ↦ rfl⟩

lemma fin {n : ℕ} (h : n ≤ 2^b) : Thin b (Fin n) :=
  Fits.of_comap _ _ <| Fits.nat fun i ↦ i.isLt.trans_le h

lemma bitVec (n : ℕ) : Thin n (BitVec n) :=
  Fits.of_comap _ _ <| Fits.nat fun x ↦ x.isLt

lemma prod (h : Thin b α) (k : Thin c β) : Thin (b+c) (α × β) :=
  (h.fits Prod.fst).pair (k.fits Prod.snd)

lemma pi {I : Type} [Fintype I] {δ : I → Type} [∀ i, View (δ i)]
    (h : ∀ i, Thin b (δ i)) : Thin (Fintype.card I*b) (∀ i, δ i) := by
  unfold Thin; simpa using Fits.pi (y := id) (fun i ↦ (h i).fits _)

lemma comap (h : Thin b α) {γ : Type} (e : γ → α) (he : Function.Injective e) :
    letI := View.comap e he; Thin b γ := Fits.of_comap _ _ (h.fits e)

end Thin
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Flat.Dim
