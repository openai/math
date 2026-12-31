module
public import OAI.Geometry.Langlands.EF.TCGrid.All
import OAI.Geometry.Langlands.EF.DSLClosure

/-! Column transportation and ranking. -/

@[expose] public section
noncomputable section
namespace OAI.Geometry.Langlands.EF.TCGrid

variable {g : TCGrid} {γ X A ι κ : Type} [Bits X] [Bits A] [Finite ι] [Finite κ]
  {enc : γ → X} {p q r s : ℕ}

def seq (ι : Type) [Finite ι] : ι ≃ Fin (Nat.card ι) := by
  letI := Fintype.ofFinite ι
  exact Fintype.equivFinOfCardEq Nat.card_eq_fintype_card.symm

lemma seq_col (g : TCGrid) (enc : γ → X) (card : Nat.card ι ≤ g.N) :
    g.Col enc 1 (fun _ i => (seq ι i).val) :=
  g.col_const _ _ card (fun i => (seq ι i).isLt.trans (lt_of_le_of_lt card g.fits))

lemma ones_col (g : TCGrid) (enc : γ → X) (card : Nat.card ι ≤ g.N) :
    g.Col enc 1 (fun _ (_ : ι) => 1) :=
  g.col_const _ _ card (fun _ => Nat.one_lt_two_pow (by have := g.large; omega))

lemma finsum_hit {P : ι → Prop} [DecidablePred P] (v : ι → ℕ) {i} (h : ∀ j, P j ↔ j = i) :
    (∑ᶠ j, if P j then v j else 0) = v i := by
  classical
  let := Fintype.ofFinite ι
  simp [finsum_eq_sum_of_fintype, h]

lemma Col.fetch {x : γ → ι → ℕ} {k v : γ → κ → ℕ} {d z : γ → ι → ℕ}
    (hx : g.Col enc p x) (hk : g.Col enc q k)
    (hv : g.Col enc r v) (hd : g.Col enc s d)
    (spec : ∀ a i,
      ((∀ j, k a j ≠ x a i) ∧ d a i = z a i) ∨
      (∃ j, (∀ t, k a t = x a i ↔ t = j) ∧ v a j = z a i)) :
    g.Col enc (2*p+2*q+r+s+4) z := by
  have cnt := hx.sumEq hk (g.ones_col _ hk.card)
  refine ((cnt.iteEq (Col.zero _ _ hx.card) hd (hx.sumEq hk hv)).mono (by omega)).congr ?_
  intro a i
  rcases spec a i with ⟨h,e⟩ | ⟨j,h,e⟩
  · simp [h,e]
  · rw [finsum_hit _ h, finsum_hit _ h, e, ite_eq_right (by decide)]

lemma Col.tabulate {x : γ → ι → ℕ} (hx : g.Col enc p x) (N : ℕ) (f : ℕ → ℕ)
    (small : N ≤ g.N) (bound : ∀ a i, x a i < N) (cost : ∀ i < N, f i < 2^g.w) :
    g.Col enc (p+3) (fun a i => f (x a i)) := by
  have c : Nat.card (Fin N) ≤ g.N := by rwa [Nat.card_fin]
  refine (hx.sumEq (g.col_const _ Fin.val c
    (fun j => j.isLt.trans (lt_of_le_of_lt small g.fits)))
    (g.col_const _ (fun j => f j.val) c (fun j => cost _ j.isLt))).congr ?_
  exact fun a i => finsum_hit _ (i := ⟨x a i, bound a i⟩) (fun _ => Fin.ext_iff.symm)

lemma Has.field_bits {f : γ → ι → A} (hf : g.Has enc p f)
    (c : Nat.card (ι × pos A) ≤ g.N) :
    g.Col enc (p+1) (fun a (i : ι × pos A) => (EF.bits (f a i.1) i.2).toNat) :=
  (hf.rewire (j := fun u (i : ι × pos A) => EF.bits (u i.1) i.2)
    (.pi fun i => (.comp (.eval i.2) (.comp .bitFunc (.eval i.1))))).bool c

lemma Has.of_field_bits {f : γ → ι → A}
    (h : g.Col enc p (fun a (i : ι × pos A) => (EF.bits (f a i.1) i.2).toNat)) :
    g.Has enc p f :=
  ((Has.of_bool h).rewire (j := fun u i => EF.bits.symm (fun j => u (i,j)))
    (.pi fun i => .comp .ofBits (.pi fun j => .eval (i,j)))).congr
      fun a => funext fun i => EF.bits.symm_apply_apply (f a i)

private lemma bitpair {x : γ → ι → ℕ} (hx : g.Col enc p x)
    (width : width A ≤ g.N) (c : Nat.card (ι × pos A) ≤ g.N) :
    g.Col enc (6*(p+2))
      (fun a (i : ι × pos A) => Nat.pair (x a i.1) (seq (pos A) i.2).val) :=
  (hx.reindex Prod.fst c).pair ((g.seq_col enc width).reindex Prod.snd c)

lemma Has.fetch {x : γ → ι → ℕ} {k : γ → κ → ℕ} {f : γ → κ → A} {z : γ → ι → A}
    (hf : g.Has enc r f) (d : A) (hx : g.Col enc p x) (hk : g.Col enc q k)
    (w : width A ≤ g.N)
    (ci : Nat.card ι * width A ≤ g.N)
    (ck : Nat.card κ * width A ≤ g.N)
    (spec : ∀ a i,
      ((∀ j, k a j ≠ x a i) ∧ d = z a i) ∨
      (∃ j, (∀ t, k a t = x a i ↔ t = j) ∧ f a j = z a i)) :
    g.Has enc (12*p+12*q+r+54) z := by
  have i : Nat.card (ι × pos A) ≤ g.N := by rw [Nat.card_prod]; exact ci
  have j : Nat.card (κ × pos A) ≤ g.N := by rw [Nat.card_prod]; exact ck
  apply Has.of_field_bits
  refine ((bitpair hx w i).fetch (bitpair hk w j) (hf.field_bits j)
    ((g.has_const enc (fun _ : ι => d)).field_bits i) ?_).mono (by omega)
  rintro a ⟨v,b⟩
  rcases spec a v with ⟨h,e⟩|⟨q,h,e⟩
  · exact .inl ⟨fun t e => h _ (Nat.pair_eq_pair.mp e).1, by rw [e]⟩
  · refine .inr ⟨(q,b), ?_, by rw [e]⟩
    rintro ⟨t,b'⟩
    rw [Nat.pair_eq_pair, h, ← Fin.ext_iff, Equiv.apply_eq_iff_eq, Prod.mk.injEq]

/-! Ranks within a key. -/

open Finset
variable {J : Type} [Fintype J]

def seat (f : J → ℕ) (i : J) :=
  #{j | f j = f i ∧ (seq J j).val < (seq J i).val}

lemma seat_lt (f : J → ℕ) (i : J) :
    seat f i < #{j | f j = f i} := by
  refine card_lt_card ⟨monotone_filter_right _ fun _ _ h => h.1, ?_⟩
  intro h
  simpa using h (x := i) (by simp)

private lemma seat_strict {f : J → ℕ} {i j} (e : f i = f j)
    (h : (seq J i).val < (seq J j).val) : seat f i < seat f j := by
  rw [seat, seat, e]
  refine card_lt_card ⟨monotone_filter_right _ fun _ _ p => ⟨p.1,lt_trans p.2 h⟩, ?_⟩
  intro sub
  simpa using sub (x := i) (mem_filter.mpr ⟨mem_univ _, e,h⟩)

lemma seat_unique {f : J → ℕ} {i j} (e : f i = f j) (h : seat f i = seat f j) : i = j :=
  match lt_trichotomy (seq J i).val (seq J j).val with
  | .inl s => False.elim ((seat_strict e s).ne h)
  | .inr (.inl s) => (seq J).injective (Fin.ext s)
  | .inr (.inr s) => False.elim ((seat_strict e.symm s).ne h.symm)

lemma Col.seats {f : γ → J → ℕ} (hf : g.Col enc p f) :
    g.Col enc (2*p+4) (fun a => seat (f a)) := by
  have he := g.seq_col enc hf.card
  apply ((hf.sumEqLT he hf he (g.ones_col enc hf.card)).mono (by omega)).congr
  intro a i
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_filter, seat]
  simp

end OAI.Geometry.Langlands.EF.TCGrid
