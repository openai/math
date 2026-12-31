module

public import OAI.NumberTheory.Langlands.Ctx.Emb.Position
public import OAI.NumberTheory.Langlands.CouplingAttainment
import OAI.NumberTheory.Langlands.Ctx.PositionLaws
import OAI.NumberTheory.Langlands.Port.Laws
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Packing batteries

A pack coherently exhibits every finite tensor product on distinct labels
as a tensor factor of a single object. Coherence means modulo arbitrary
isomorphism on the complementary factor; hence when placing operators
or cuts in it, one can reason on a common finite label set supporting
all operators or cuts in question.

-/

open OAI.NumberTheory.Langlands

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands

open scoped Ac

variable {A : Ac} [Tensor A] {α : Type*}

/-- Packing into a single object. -/
structure BatteryPack (X : α → A) (W : A) where
  get (s : Ctx α) (h : Function.Injective s.lab) : Port (s.eval X) W
  get_extend {s t : Ctx α} (e : s.Emb t) (h k) :
    get s h = (e.port X).trans (get t k)

end OAI.CategoryTheory.Langlands

end

end

namespace OAI.CategoryTheory.Langlands.BatteryPack

open scoped Ac

variable {A : Ac} [Tensor A] {α : Type*}

structure Tower (α : Type*) where
  part : ℕ → Ctx α
  uniq : ∀ n, Function.Injective (part n).lab
  next : ∀ n, (part n).Emb (part (n+1))
  covers : ∀ s : Ctx α, Function.Injective s.lab → ∃ n, Nonempty (s.Emb (part n))

theorem ofTower {X : α → A}
    (T : Tower α) {W : A} (p : ∀ n, Port ((T.part n).eval X) W)
    (hp : ∀ n, p n = ((T.next n).port X).trans (p (n+1))) :
    Nonempty (BatteryPack X W) := by
  have hex (s : Ctx α) (hs : Function.Injective s.lab) :
      ∃ q : Port (s.eval X) W, ∀ n (e : s.Emb (T.part n)), q = (e.port X).trans (p n) := by
    have step (n m : ℕ) (h : n ≤ m) (e : s.Emb (T.part n)) :
        ∃ d : s.Emb (T.part m),
          (e.port X).trans (p n) = (d.port X).trans (p m) := by
      induction m, h using Nat.le_induction with
      | base => exact ⟨e, rfl⟩
      | succ m _ ih =>
        obtain ⟨d,ih⟩ := ih
        exact ⟨d.trans (T.next m), by rw [ih, hp m, Ctx.Emb.port_trans, Port.trans_assoc]⟩
    obtain ⟨n, ⟨e⟩⟩ := T.covers s hs
    refine ⟨(e.port X).trans (p n), fun m d => ?_⟩
    obtain ⟨e', he⟩ := step n _ (le_max_left n m) e
    obtain ⟨d', hd⟩ := step m _ (le_max_right n m) d
    rw [he, hd, show e' = d' from Ctx.Emb.ext (fun i =>
      T.uniq _ ((e'.lab i).trans (d'.lab i).symm))]
  choose q hq using hex
  refine ⟨⟨q, ?_⟩⟩
  intro s t e h k
  obtain ⟨n,⟨d⟩⟩ := T.covers t k
  rw [hq s h n (e.trans d), hq t k n d, Ctx.Emb.port_trans, Port.trans_assoc]

abbrev chain (t : ℕ → Ctx α) : ℕ → Ctx α
  | 0 => .one
  | n+1 => (chain t n).pair (t n)

variable [Abel A] [Measured A] [TensorMeasured A]

theorem listing [Countable α] (X : α → A) (hX : ∀ a, len A (X a) = 1) :
    ∃ t : ℕ → Ctx α, (∀ n, len A ((t n).eval X) = 1) ∧
      (∀ n, Function.Injective (chain t n).lab) ∧
      (∀ s : Ctx α, Function.Injective s.lab → ∃ n, Nonempty (s.Emb (chain t n))) := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat α
  have hex (n : ℕ) : ∃ s : Ctx α,
      len A (s.eval X) = 1 ∧ Function.Injective s.lab ∧
      ∀ a : α, a ∈ Set.range s.lab ↔ f a = n := by
    by_cases h : n ∈ Set.range f
    · obtain ⟨a,rfl⟩ := h
      exact ⟨.leaf a, hX a, fun | (),(),_ => rfl, fun b =>
        ⟨fun ⟨(),h⟩ => congrArg f h.symm, fun hb => ⟨(), hf hb.symm⟩⟩⟩
    · exact ⟨.one, len_tUnit _, fun i => Empty.elim i, fun a =>
        ⟨fun ⟨i,_⟩ => Empty.elim i, fun ha => (h ⟨a,ha⟩).elim⟩⟩
  choose t len uniq range using hex
  have span (n : ℕ) (a : α) : a ∈ Set.range (chain t n).lab ↔ f a < n := by
    induction n with
    | zero => exact ⟨fun ⟨i,_⟩ => Empty.elim i, by omega⟩
    | succ n ih =>
      rw [Nat.lt_succ_iff, le_iff_lt_or_eq, ← ih, ← range]
      change (∃ i, Sum.elim (chain t n).lab (t n).lab i = a) ↔ _
      exact Sum.exists
  refine ⟨t, len, ?_, ?_⟩
  · intro n
    induction n with
    | zero => exact fun i => Empty.elim i
    | succ n ih =>
      have disj (i) (j) : (chain t n).lab i ≠ (t n).lab j := by
        intro h
        exact Nat.ne_of_lt ((span n _).mp ⟨i,rfl⟩) ((range n _).mp ⟨j,h.symm⟩)
      rintro (i|i) (j|j) h
      · cases ih h; rfl
      · exact (disj i j h).elim
      · exact (disj j i h.symm).elim
      · cases uniq n h; rfl
  · intro s hs
    obtain ⟨N,h⟩ := (Set.finite_range (fun i => f (s.lab i))).bddAbove
    have incl (i : s.pos) : ∃ j, (chain t (N+1)).lab j = s.lab i :=
      (span _ _).mpr (Nat.lt_succ_of_le (h ⟨i,rfl⟩))
    choose j hj using incl
    exact ⟨N+1, ⟨⟨j, fun i k e => hs <| by rw [← hj i, ← hj k, e], hj⟩⟩⟩


variable (X : α → A) (t : ℕ → Ctx α) (E : ℕ → A)
  (e : ∀ n, IsoA (E n) ((t n).eval X ⊗ₒ E (n+1)))

noncomputable def decode :
    ∀ n, IsoA ((chain t n).eval X ⊗ₒ E n) (E 0)
  | 0 => tLUnit _
  | n+1 =>
    (tAssoc ((chain t n).eval X) _ _).trans
      (((IsoA.refl _).tensor (e n).symm).trans (decode n))


omit [Abel A] [Measured A] [TensorMeasured A] in
theorem decode_port (n) :
    Port.mk _ (decode X t E e n) =
    (Port.inl _ ((t n).eval X)).trans (Port.mk _ (decode X t E e (n+1))) := by
  rw [Port.inl, Port.trans_mk, Port.mk_eq_mk]
  refine ⟨e n, ?_⟩
  rw [decode]
  simp only [IsoA.trans_hom, IsoA.tensor_hom, IsoA.symm_hom, IsoA.refl_hom, tMap_aid,
    Mor.aid_seq]
  rw [← Mor.seq_assoc (tAssoc _ _ _).inv, IsoA.inv_hom, Mor.aid_seq,
    ← Mor.seq_assoc, tMap_seq_tMap, IsoA.hom_inv, Mor.aid_seq, tMap_aid, Mor.aid_seq]

public theorem exists_pack [Countable α] (hX : ∀ a, len A (X a) = 1)
    (h : BatterySequences A) :
    ∃ W : A, len A W = 1 ∧ Nonempty (BatteryPack X W) := by
  obtain ⟨t, hlen, hu, hc⟩ := listing X hX
  let T : Tower α := ⟨chain t, hu, fun n => .inl _ _, hc⟩
  obtain ⟨E,hE,ex⟩ := h _ hlen
  let e := fun n => (ex n).some
  refine ⟨E 0,hE 0, ofTower T (fun n => Port.mk _ (decode X t E e n)) ?_⟩
  intro n
  change Port.mk _ (decode X t E e n) =
    ((Ctx.Emb.inl (chain t n) (t n)).port X).trans _
  rw [Ctx.Emb.port_inl]
  exact decode_port ..

end OAI.CategoryTheory.Langlands.BatteryPack

