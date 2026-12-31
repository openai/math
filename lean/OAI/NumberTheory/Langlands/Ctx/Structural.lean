module

public import OAI.NumberTheory.Langlands.TensorCoherence
import OAI.NumberTheory.Langlands.SGBasic
import OAI.NumberTheory.Langlands.GA.SGUnit
import OAI.NumberTheory.Langlands.GA.CohMoves

/-!
# Uniqueness in the coherence theorem

In a symmetric monoidal groupoid, consider a formal tensor product of objects.
A structural isomorphism comes with a permutation of positions preserving labels;
see `TensorCoherence`. It is uniquely determined by this permutation (`Structural.unique`).

We give an elementary proof by reducing support, i.e. the positions with non-unit
label. Pick a position. Replace its label `A` by one and instead put an extra `A`
at the front of the whole product. We can compare via moves at each node on
the path to the marked position (`pluck`). These comparison maps commute with
all structural arrows (`pluck_structural`, via local identities of `GA.CohMoves`).
Thus to check that a structural loop with identity permutation is trivial, we
can erase a position. The base case, a product entirely of units, is easy.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Ctx

open scoped SG
open GA hiding id
local notation "I" => GA.id

variable {G : SG} {A : G} {X Y Z : Ctx G}

private abbrev erasedLab (s : Shape) : (s.pos → G) → s.pos → s.pos → G :=
  Shape.rec (motive := fun t => (t.pos → G) → t.pos → t.pos → G)
    (fun _ => Empty.elim) (fun _ _ _ => G.one)
    (fun _ _ l r f => Sum.rec
      (fun i => Sum.rec (l (fun j => f (.inl j)) i) (fun j => f (.inr j)))
      (fun i => Sum.rec (fun j => f (.inl j)) (r (fun j => f (.inr j)) i)))
    s

private abbrev erased (X : Ctx G) (i : X.pos) : Ctx G :=
  ⟨X.shape, erasedLab X.shape X.lab i⟩

private theorem erased_self (X : Ctx G) (i : X.pos) :
    (erased X i).lab i = G.one := by
  induction X using Ctx.induction with
  | one => exact Empty.elim i
  | leaf _ => rfl
  | pair _ _ l r =>
    cases i with
    | inl i => exact l i
    | inr i => exact r i

private theorem erased_other (X : Ctx G) (i k : X.pos) (h : k ≠ i) :
    (erased X i).lab k = X.lab k := by
  induction X using Ctx.induction with
  | one => exact Empty.elim i
  | leaf _ => exact (h rfl).elim
  | pair _ _ l r =>
    cases i <;> cases k
    · exact l _ _ (h <| congrArg Sum.inl ·)
    · rfl
    · rfl
    · exact r _ _ (h <| congrArg Sum.inr ·)

private def erasedIso (e : Iso X Y) (i : X.pos) (j : Y.pos) (h : e i = j) :
    Iso (erased X i) (erased Y j) :=
  ⟨e.equiv, by
    subst j
    intro k
    by_cases u : k = i
    · subst k; rw [erased_self, erased_self]
    · rw [erased_other _ _ _ (fun z => u (e.equiv.injective z)), erased_other X i k u]
      exact e.lab k⟩

private def pluck (A : G) (X : Ctx G) (i : X.pos) (h : X.lab i = A) :
    GA X.gobj (A ⋄₉ (erased X i).gobj) :=
  Shape.rec (motive := fun s => (f : s.pos → G) → (k : s.pos) → f k = A →
      GA (s.geval f) (A ⋄₉ s.geval (erasedLab s f k)))
    (fun _ => Empty.rec)
    (fun f _ p =>
      have c : GA (f ()) A := (show f () = A from p) ▸ I (f ())
      c ≫₉ (rUnit A).inv)
    (fun s t l r f =>
      let x := fun i => f (.inl i)
      let y := fun i => f (.inr i)
      Sum.rec
        (fun k p => l x k p ⊗₉ I (t.geval y) ≫₉ assoc ..)
        (fun k p => I (s.geval x) ⊗₉ r y k p ≫₉ shift ..))
    X.shape X.lab i h

private theorem pluck_left (A : G) (X Y : Ctx G) (i : X.pos) (h : X.lab i = A) :
    pluck A (X.pair Y) (.inl i) h =
      pluck A X i h ⊗₉ I Y.gobj ≫₉ assoc .. := rfl

private theorem pluck_right (A : G) (X Y : Ctx G) (i : Y.pos) (h : Y.lab i = A) :
    pluck A (X.pair Y) (.inr i) h =
      I X.gobj ⊗₉ pluck A Y i h ≫₉ shift .. := rfl

private def Plucks (e : Iso X Y) (a : GA X.gobj Y.gobj) : Prop :=
  ∀ (A : G) (i : X.pos) (j : Y.pos) (h : e i = j)
    (p : X.lab i = A) (q : Y.lab j = A),
    ∃ a', Structural (erasedIso e i j h) a' ∧
      pluck A X i p ≫₉ I A ⊗₉ a' = a ≫₉ pluck A Y j q

private theorem pluck_pair {W : Ctx G} {e : Iso W Y} {f : Iso X Z}
    {a : GA W.gobj Y.gobj} {b : GA X.gobj Z.gobj}
    (s : Structural e a) (t : Structural f b) (u : Plucks e a) (v : Plucks f b) :
    Plucks (e.pair f) (a ⊗₉ b) := by
  rintro A (i | i) j h p q
  · change Sum.inl (e i) = j at h
    subst j
    obtain ⟨a', s', r⟩ := u A i (e i) rfl p q
    refine ⟨a' ⊗₉ b, s'.pair t, ?_⟩
    rw [pluck_left, pluck_left, GA.seq_assoc, ← assoc_nat,
      ← ra₉% tensor_seq, r]
    rw [← ra₉% tensor_seq a, id_seq, seq_id]
  · change Sum.inr (f i) = j at h
    subst j
    obtain ⟨b', t', r⟩ := v A i (f i) rfl p q
    refine ⟨a ⊗₉ b', s.pair t', ?_⟩
    rw [pluck_right, pluck_right, GA.seq_assoc, ← shift_nat,
      ← ra₉% tensor_seq, r]
    rw [← ra₉% tensor_seq a, id_seq, seq_id]

private theorem pluck_assoc (X Y Z : Ctx G) :
    Plucks (.assoc X Y Z) (.assoc X.gobj Y.gobj Z.gobj) := by
  rintro A ((i | i) | i) j h p q
  · change Sum.inl i = j at h
    subst j
    refine ⟨_, Structural.assoc (erased X i) Y Z, ?_⟩
    rw [pluck_left, pluck_left, pluck_left, GA.seq_assoc, ra₉% seq_tensor_id,
      pentagon, ra₉% assoc_nat₁]
  · change Sum.inr (Sum.inl i) = j at h
    subst j
    refine ⟨_, Structural.assoc X (erased Y i) Z, ?_⟩
    rw [pluck_left, pluck_right, pluck_right, pluck_left, GA.seq_assoc,
      ra₉% seq_tensor_id, ra₉% id_tensor_seq, shift_pent_mid, ra₉% assoc_nat₂]
  · change Sum.inr (Sum.inr i) = j at h
    subst j
    refine ⟨_, Structural.assoc X Y (erased Z i), ?_⟩
    rw [pluck_right, pluck_right, pluck_right, GA.seq_assoc, ra₉% id_tensor_seq,
      shift_pent_end, ra₉% assoc_nat₃]

private theorem pluck_structural {e : Iso X Y} {a : GA X.gobj Y.gobj}
    (s : Structural e a) : Plucks e a := by
  induction s with
  | refl X =>
    intro A i j h p q
    change i = j at h
    subst j
    exact ⟨_, Structural.refl (erased X i), by rw [tensor_id, seq_id, id_seq]⟩
  | @trans X Y Z e f a b _ _ u v =>
    intro A i k h p q
    have m : Y.lab (e i) = A := (e.lab i).trans p
    obtain ⟨a', s', r⟩ := u A i (e i) rfl p m
    obtain ⟨b', t', r'⟩ := v A (e i) k h m q
    refine ⟨_, s'.trans t', ?_⟩
    rw [id_tensor_seq, ra₉% r, r', GA.seq_assoc]
  | @symm X Y e a _ u =>
    intro A j i h q p
    obtain ⟨a', s', r⟩ := u A i j (h ▸ e.apply_symm_apply j) p q
    refine ⟨_, s'.symm, ?_⟩
    symm
    rw [inv_seq_eq, ← ra₉% r, ← id_tensor_seq, seq_inv, tensor_id, seq_id]
  | pair s t u v => exact pluck_pair s t u v
  | assoc X Y Z => exact pluck_assoc X Y Z
  | braid X Y =>
    rintro A (i | i) j h p q
    · change Sum.inr i = j at h
      subst j
      refine ⟨_, Structural.braid (erased X i) Y, ?_⟩
      rw [pluck_left, pluck_right, GA.seq_assoc, shift_hex'', ra₉% braid_nat]
    · change Sum.inl i = j at h
      subst j
      refine ⟨_, Structural.braid X (erased Y i), ?_⟩
      rw [pluck_right, pluck_left, GA.seq_assoc, shift_hex, ra₉% braid_nat]
  | lunit X =>
    rintro A (i | i) j h p q
    · exact Empty.elim i
    · change i = j at h
      subst j
      refine ⟨_, Structural.lunit (erased X i), ?_⟩
      rw [pluck_right, GA.seq_assoc, shift_lUnit, lUnit_nat]
  | runit X =>
    rintro A (i | i) j h p q
    · change i = j at h
      subst j
      refine ⟨_, Structural.runit (erased X i), ?_⟩
      rw [pluck_left, GA.seq_assoc, assoc_rUnit, rUnit_nat]
    · exact Empty.elim i

/-! Reduction for unit-labelled trees. -/

private def AllOne (X : Ctx G) : Prop :=
  ∀ i, X.lab i = G.one

private def collapse (X : Ctx G) (h : AllOne X) : GA X.gobj G.one :=
  Shape.rec (motive := fun s => (f : s.pos → G) → (∀ i, f i = G.one) → GA (s.geval f) G.one)
    (fun _ _ => I G.one)
    (fun f p => (p ()) ▸ I (f ()))
    (fun _ _ l r f p =>
      l (fun i => f (.inl i)) (fun i => p (.inl i)) ⊗₉
      r (fun i => f (.inr i)) (fun i => p (.inr i)) ≫₉ lUnit G.one)
    X.shape X.lab h

private theorem collapse_pair (X Y : Ctx G) (h : AllOne (X.pair Y)) :
    collapse (X.pair Y) h =
    collapse X (fun i => h (.inl i)) ⊗₉ collapse Y (fun i => h (.inr i)) ≫₉ lUnit G.one :=
  rfl

private theorem collapse_one (h : AllOne (.one : Ctx G)) :
    collapse .one h = I G.one :=
  rfl

set_option backward.isDefEq.respectTransparency.types false in
private theorem collapse_structural {e : Iso X Y} {a : GA X.gobj Y.gobj}
    (s : Structural e a) (p : AllOne X) (q : AllOne Y) :
    collapse X p = a ≫₉ collapse Y q := by
  induction s with
  | refl => rw [id_seq]
  | @trans X Y Z e f a b _ _ u v =>
    have m : AllOne Y := fun j => (f.lab j).symm.trans (q (f j))
    rw [u p m, v m q, GA.seq_assoc]
  | symm _ u => rw [u q p, inv_seq_assoc]
  | pair _ _ u v =>
    rw [collapse_pair, collapse_pair, ← ra₉% tensor_seq, ← u, ← v]
  | assoc X Y Z =>
    rw [collapse_pair, collapse_pair, collapse_pair, collapse_pair]
    -- Factor out three copies of collapse.
    rw [ra₉% tensor_seq _ _ _ (I G.one),
      ra₉% tensor_seq _ (I G.one) _ _, ← ra₉% assoc_nat, ra₉% triangle, lUnit_one]
  | braid =>
    rw [collapse_pair, collapse_pair, ← ra₉% braid_nat, braid_lUnit, lUnit_one]
  | lunit =>
    rw [collapse_pair, collapse_one, lUnit_nat]
  | runit =>
    rw [collapse_pair, collapse_one, lUnit_one, rUnit_nat]

private theorem loop (s : Shape) (cover : Finset s.pos)
    (x : s.pos → G) (h : ∀ i ∉ cover, x i = G.one)
    (a : GA (gobj ⟨s, x⟩) (gobj ⟨s, x⟩))
    (st : Structural (.refl ⟨s, x⟩) a) : a = I (gobj ⟨s, x⟩) := by
  classical
  induction cover using Finset.induction_on generalizing x with
  | empty =>
    have p : AllOne ⟨s, x⟩ := fun i => h i (Finset.notMem_empty i)
    exact (cancel_right (collapse _ p)).mp ((collapse_structural st p p).symm.trans
      (id_seq _).symm)
  | @insert i cover _ ih =>
    obtain ⟨a', st', r⟩ := pluck_structural st (x i) i i rfl rfl rfl
    let X : Ctx G := ⟨s, x⟩
    have u := ih (erased X i).lab (by
      intro j hj
      by_cases v : j = i
      · subst j; exact erased_self X i
      · rw [erased_other X i j v]
        exact h j (by rw [Finset.mem_insert]; exact not_or.mpr ⟨v, hj⟩)) a' st'
    rw [u, tensor_id, seq_id] at r
    exact (cancel_right _).mp (r.symm.trans (id_seq _).symm)

/-- **Coherence.** Structural arrows are determined by their permutation. -/
public theorem Structural.unique {e : Iso X Y} {a b : GA X.gobj Y.gobj}
    (s : Structural e a) (t : Structural e b) : a = b := by
  have e' : e.trans e.symm = .refl X := Iso.ext fun i => e.symm_apply_apply i
  rw [← cancel_right b.inv, seq_inv]
  exact loop X.shape Finset.univ X.lab (by simp) _ (e' ▸ s.trans t.symm)

end OAI.NumberTheory.Langlands.Ctx
