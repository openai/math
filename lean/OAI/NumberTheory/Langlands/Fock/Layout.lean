module

public import OAI.NumberTheory.Langlands.Fock.Basic
public import OAI.NumberTheory.Langlands.TensorCoherence
import OAI.NumberTheory.Langlands.Ctx.Coherence

/-! Finite tensor in a symmetric monoidal groupoid, coherent under cuts. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Fock

open scoped SG

variable {ι : Type} {a b c : Finset ι}

/-- Layout of a finite set as a tensor context. -/
structure Layout (a : Finset ι) extends Ctx ι where
  inj : Function.Injective lab
  ran : ∀ x, x ∈ a ↔ ∃ i, lab i = x

namespace Layout

abbrev empty : Layout (∅ : Finset ι) :=
  ⟨.one, fun i => Empty.elim i, fun _ => iff_of_false (Finset.notMem_empty _) <|
    fun ⟨i, _⟩ => Empty.elim i⟩

abbrev leaf (i : ι) : Layout {i} :=
  ⟨.leaf i, fun _ _ _ => rfl, fun _ => Finset.mem_singleton.trans
    ⟨fun h => ⟨(), h.symm⟩, fun ⟨_, h⟩ => h.symm⟩⟩

theorem mem (A : Layout a) (i) : A.lab i ∈ a := (A.ran _).mpr ⟨i, rfl⟩

abbrev pair (A : Layout a) (B : Layout b) (p : Cut a b c) : Layout c where
  toCtx := A.toCtx.pair B.toCtx
  inj := by
    have ne (i j) : A.lab i ≠ B.lab j := fun h =>
      Finset.disjoint_left.mp p.disjoint (A.mem i) (h.symm ▸ B.mem j)
    rintro (i|i) (j|j) h
    · cases show i = j from A.inj h; rfl
    · exact absurd h (ne i j)
    · exact absurd h.symm (ne j i)
    · cases show i = j from B.inj h; rfl
  ran x := by
    rw [p.mem, A.ran, B.ran]
    constructor
    · rintro (⟨i,h⟩ | ⟨i,h⟩)
      exact ⟨.inl i,h⟩
      exact ⟨.inr i,h⟩
    · rintro ⟨i|i,h⟩
      exact .inl ⟨i,h⟩
      exact .inr ⟨i,h⟩

theorem nonempty (a : Finset ι) : Nonempty (Layout a) := by
  classical
  induction a using Finset.induction_on with
  | empty => exact ⟨empty⟩
  | insert i a hi ih =>
    obtain ⟨A⟩ := ih
    exact ⟨pair (leaf i) A ⟨by simpa using hi, by simp⟩⟩

abbrev leafOfEq (i : ι) (h : a = {i}) : Layout a :=
  { leaf i with ran := h.symm ▸ (leaf i).ran }

abbrev emptyOfEq (h : a = ∅) : Layout a :=
  { empty (ι := ι) with ran := h.symm ▸ empty.ran }

abbrev firstL : List ι → Option ι :=
  List.rec none (fun i t _ => List.casesOn t (some i) (fun _ _ => none))

theorem firstL_some (l : List ι) (i : ι) : firstL l = some i ↔ l = [i] := by
  match l with
  | [] | _::_::_ => constructor <;> intro h <;> cases h
  | [j] => constructor <;> intro h <;> cases h <;> rfl

@[instance_reducible] def first (m : Multiset ι) : Option ι :=
  Quotient.lift firstL (by
    intro a b h
    change a.Perm b at h
    apply Option.ext
    intro i
    rw [firstL_some, firstL_some]
    constructor
    · rintro rfl
      simpa using h.symm
    · rintro rfl
      simpa using h) m

theorem first_some (m : Multiset ι) (i : ι) (h : first m = some i) : m = {i} := by
  induction m using Quotient.inductionOn with
  | _ l =>
    obtain rfl := (firstL_some l i).mp h
    rfl

/-- Chosen layout. Computes strictly at empty and singleton sets. -/
@[instance_reducible] def of (a : Finset ι) : Layout a :=
  Nat.casesOn (motive := fun n => a.card = n → Layout a) a.card
    (fun h => emptyOfEq (Finset.card_eq_zero.mp h))
    (fun _ _ =>
      Option.casesOn (motive := fun o => first a.val = o → Layout a) (first a.val)
        (fun _ => (nonempty a).some)
        (fun i h => leafOfEq i (Finset.val_inj.mp (first_some _ i h)))
        rfl) rfl

theorem of_empty : of ∅ = empty (ι := ι) := rfl
theorem of_singleton (i : ι) : of {i} = leaf i := rfl

def emb (A B : Layout a) (i) : {j // B.lab j = A.lab i} :=
  Classical.indefiniteDescription _ ((B.ran _).mp (A.mem i))

def iso (A B : Layout a) : A.toCtx.Iso B.toCtx where
  equiv := {
    toFun i := (emb A B i).1
    invFun i := (emb B A i).1
    left_inv _ := A.inj ((emb _ _ _).2.trans (emb _ _ _).2)
    right_inv _ := B.inj ((emb _ _ _).2.trans (emb _ _ _).2)
  }
  lab i := (emb _ _ i).2

theorem uniq (A : Layout a) {Y : Ctx ι} (f g : A.toCtx.Iso Y) : f = g :=
  Ctx.Iso.ext fun i => g.equiv.symm.injective <| A.inj <| calc
    _ = Y.lab (f i) := g.symm.lab _
    _ = _ := by rw [f.lab, g.equiv.symm_apply_apply]

def cut (p : Cut a b c) :
    (of c).toCtx.Iso ((of a).toCtx.pair (of b).toCtx) :=
  (of c).iso (pair _ _ p)

end Layout

variable {G : SG} (F : ι → G)

/-- Tensor on a finite set. -/
abbrev batch (a : Finset ι) : G := (Layout.of a).toCtx.geval F

namespace batch

open Layout Ctx.Iso

theorem empty : batch F ∅ = G.one := rfl
theorem singleton (i : ι) : batch F {i} = F i := rfl

/-- Splitting at a cut. -/
def split (p : Cut a b c) : GA (batch F c) (batch F a ⋄₉ batch F b) :=
  (cut p).gcoh F

theorem braid (p : Cut a b c) :
    split F p ≫₉ GA.braid _ _ = split F p.flip := by
  unfold split batch
  rw [← gcoh_braid, ← gcoh_trans]
  exact congrArg (fun i => gcoh i F) (uniq _ _ _)

theorem lunit (a : Finset ι) :
    split F (.lunit a) = (GA.lUnit (batch F a)).inv := by
  unfold split batch
  rw [← gcoh_lunit, ← gcoh_symm]
  exact congrArg (fun i => gcoh i F) (uniq _ _ _)

theorem runit (a : Finset ι) :
    split F (.runit a) = (GA.rUnit (batch F a)).inv := by
  unfold split batch
  rw [← gcoh_runit, ← gcoh_symm]
  exact congrArg (fun i => gcoh i F) (uniq _ _ _)

theorem assoc {ab bc abc : Finset ι} (p : Cut a b ab) (q : Cut ab c abc)
    (r : Cut b c bc) (s : Cut a bc abc) :
    split F q ≫₉ split F p ⊗₉ GA.id _ ≫₉ GA.assoc _ _ _ =
      split F s ≫₉ GA.id _ ⊗₉ split F r := by
  unfold split batch
  rw [← gcoh_assoc, ← gcoh_refl, ← gcoh_refl, ← gcoh_pair, ← gcoh_pair,
    ← gcoh_trans, ← gcoh_trans, ← gcoh_trans]
  exact congrArg (fun i => gcoh i F) (uniq _ _ _)

end batch
end OAI.NumberTheory.Langlands.Fock
