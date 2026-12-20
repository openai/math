module

public import OAI.NumberTheory.HeckeWeil.Flats.Diag.Net

/-!
# Universal programs for short circuits
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Diag

open Scale
open scoped Classical

/-- Two operands and a truth table. -/
@[oom_inline] abbrev Eqn (V : Type) := (V × V) × (Bool → Bool → Bool)

/-- One equation per bit position, imposing that position's value. -/
def Sat {V : Type} (p : V → Eqn V) (d : V → Bool) : Prop :=
  ∀ v, d v = (p v).2 (d (p v).1.1) (d (p v).1.2)

/-- Inject one finite type into another. -/
def embed {A B : Type} [Finite A] [Finite B] (h : Nat.card A ≤ Nat.card B) : A ↪ B :=
  ((Finite.equivFin A).toEmbedding.trans (Fin.castLEEmb h)).trans
    (Finite.equivFin B).symm.toEmbedding

lemma extend_pos {A B V : Type} [Finite A] [Finite B] [Finite V] (i : A ↪ V)
    (h : Nat.card A + Nat.card B ≤ Nat.card V) :
    ∃ j : A ⊕ B ↪ V, ∀ a, j (.inl a) = i a := by
  let s := Set.range i
  let e : A ⊕ ↥(sᶜ) ≃ V :=
    (Equiv.sumCongr (Equiv.ofInjective i i.injective) (.refl _)).trans
      (Equiv.Set.sumCompl s)
  have hc := Nat.card_congr e
  rw [Nat.card_sum] at hc
  let j : B ↪ ↥(sᶜ) := embed (by omega)
  exact ⟨((Function.Embedding.refl A).sumMap j).trans e.toEmbedding, fun _ => rfl⟩

/-- One equation per bit. Encoding a cheap circuit so we can
sum database patterns instead of circuit inputs.
`D` need only know how to read valid output codes, at fixed positions. -/
lemma program {V α : Type} [Fintype V] [DecidableEq V] [Bus α] [Finite (Pin α)]
    {n k : ℕ} {f : Bits n → α} (cost : Gates f k)
    (room : width α + (n + k) ≤ Nat.card V)
    (loc : Pin α ↪ V)
    (D : (V → Bool) → α)
    (get : ∀ d a, (∀ p, d (loc p) = send a p) → D d = a) :
    ∃ p : V → Eqn V, ∀ w : α → ℚ,
      (∑ d, if Sat p d then w (D d) else 0) = ∑ x, w (f x) := by
  obtain ⟨pos, atOut⟩ := extend_pos (B := Fin n ⊕ Fin k) loc
    (by rw [Nat.card_sum, Nat.card_fin, Nat.card_fin]; exact room)
  have h := Makes.pull cost (fun s : Bits n × Unit => s.1)
    (N := slideMoves _ _) (fun _ hx => hx.elim)
  change Makes _ ((signals id).pull _) _ _ at h
  rw [signals_pull, signals_pull] at h
  obtain ⟨q, b, hq, hb⟩ := clauses (σ := Bits n) (x := fun i s => s.1 i)
    (y := fun p s => send (f s.1) p)
    (h.weaken (by rintro _ ⟨⟨i, _⟩, rfl⟩; exact ⟨i, rfl⟩)) pos
  let p (v : V) : Eqn V := (((q v).fst, (q v).snd), (q v).op)
  let put x v := b x v ()
  let read (d : V → Bool) i := d (pos (.inr (.inl i)))
  refine ⟨p, fun w => sum_cert put read ?_ ?_ ?_⟩
  · intro x
    exact funext fun i => ((hq x _).mpr rfl).1 i ()
  · intro x
    have ok : Sat p (put x) := fun v => congrFun (((hq x _).mpr rfl).2 v) ()
    have out : D (put x) = f x := get _ _ fun i => by rw [← atOut]; exact hb x i ()
    rw [ite_eq_left ok, out]
  · intro d hd
    have ok : Sat p d := by by_contra h; exact hd (ite_eq_right h)
    have he := (hq (read d) (fun v _ => d v)).mp
      ⟨fun _ _ => rfl, fun v => funext fun _ => ok v⟩
    exact funext fun v => congrFun (congrFun he v) ()

end OAI.NumberTheory.HeckeWeil.Flats.Diag
