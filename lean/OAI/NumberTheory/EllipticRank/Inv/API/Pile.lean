module

public import OAI.NumberTheory.EllipticRank.Inv.API.Same

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gems
open OAI.NumberTheory.RankCircuits.Flow

variable {W W' : Type*} {α : W → Type} {β : W' → Type} {ι : Type}

variable {P : Ports}

variable (α P) in
def Block.modSame : Setoid (Block α P) :=
  ⟨Same,⟨Same.refl,Same.symm,Same.trans⟩⟩

variable (α P) in
/-- Juxtapositions modulo `Block.Same`. -/
def Pile := Quotient (Block.modSame α P)

/-- Pass to the monoid of juxtapositions. -/
def Block.pile (A : Block α P) : Pile α P := Quotient.mk _ A

theorem Block.pile_eq {A B : Block α P} : A.pile = B.pile ↔ A.Same B :=
  ⟨Quotient.exact,@Quotient.sound _ (Block.modSame α P) A B⟩

namespace Pile

@[elab_as_elim] theorem induction {motive : Pile α P → Prop}
    (x : Pile α P) (h : ∀ A, motive (Block.pile A)) : motive x :=
  Quotient.inductionOn x h

def out (x : Pile α P) : Block α P := Quotient.out x

@[simp] theorem pile_out (x : Pile α P) : x.out.pile = x := Quotient.out_eq x

instance : Zero (Pile α P) := ⟨Block.nil.pile⟩

instance : Add (Pile α P) :=
  ⟨Quotient.lift₂ (fun A B => (A.prod B).pile)
    fun _ _ _ _ h k => Block.pile_eq.mpr (Block.Same.prod h k)⟩

instance : AddCommMonoid (Pile α P) where
  zero_add x := induction x fun _ => Block.pile_eq.mpr (Block.nil_prod _)
  add_zero x := induction x fun _ => Block.pile_eq.mpr (Block.prod_nil _)

  add_comm x y := induction x fun _ => induction y fun _ =>
    Block.pile_eq.mpr (Block.prod_comm ..)
  add_assoc x y z := induction x fun _ => induction y fun _ => induction z fun _ =>
    Block.pile_eq.mpr (Block.prod_assoc ..)
  nsmul := nsmulRec

end Pile

namespace Block

@[simp] theorem nil_pile : (nil : Block α P).pile = 0 := rfl

@[simp] theorem prod_pile (A B : Block α P) : (A.prod B).pile = A.pile+B.pile := rfl

/-- Equivalence splitting off a sigma index. -/
def splitEquiv [DecidableEq ι] (I : ι → Type) (j : ι) :
    (Σ i, I i) ≃ I j ⊕ (Σ i : {i // i ≠ j}, I i) where
  toFun p := if h : p.1 = j then Sum.inl (h ▸ p.2) else Sum.inr ⟨⟨p.1,h⟩,p.2⟩
  invFun := Sum.elim (Sigma.mk j) fun p => ⟨p.1,p.2⟩
  left_inv := by
    rintro ⟨i,x⟩
    by_cases h : i = j
    · subst i; simp
    · simp [h]
  right_inv := by
    rintro (x|⟨⟨i,h⟩,x⟩)
    · simp
    · simp [h]

variable [Fintype ι]

/-- Split one block from an indexed juxtaposition. -/
theorem split [DecidableEq ι] (A : ι → Block α P) (j : ι) :
    Same (pi A) ((A j).prod (pi (fun i : {i // i ≠ j} => A i))) := by
  let e := splitEquiv (fun i => (A i).c.I) j
  let f := Equiv.piSplitAt j (fun i => (A i).c.Ω)

  let C := (pi A).c
  let B := ((A j).prod (pi (fun i : {i // i ≠ j} => A i)))
  have slots (i : B.c.I) : C.slot (e.symm i) = B.c.slot i := by cases i <;> rfl
  have cells (i : B.c.I) (x : C.Ω) :
      Ctx.Reindex.cell C (e.symm i) x = Ctx.Reindex.cell B.c i (f x) := by cases i <;> rfl
  have starts (i : B.c.I) : (pi A).s (e.symm i) = B.s i := by cases i <;> rfl
  let e' : C.I ≃ B.c.I := e
  change Same (pi A) B
  let r : C.Reindex B.c := .ofCell e' f
    (fun i => (show C.slot i = C.slot (e'.symm (e' i)) by rw [e'.symm_apply_apply]).trans (slots _))
    (fun i x => by
      have h : Ctx.Reindex.cell C (e'.symm (e' i)) x =
          Ctx.Reindex.cell B.c (e' i) (f x) := cells _ _
      rwa [e'.symm_apply_apply] at h)
  refine Same.of_eq r (fun i => ?_) ?_
  · have h : (pi A).s (e'.symm (e' i)) = B.s (e' i) := starts _
    rwa [e'.symm_apply_apply] at h
  · change (∑ i, (A i).t.pull (fun x : (∀ i, (A i).c.Ω) => x i)) =
        ((A j).t.pull Prod.fst + (∑ i : {i // i ≠ j}, (A i).t.pull
          (fun x : (∀ i : {i // i ≠ j}, (A i).c.Ω) => x i)).pull Prod.snd).pull f

    rw [Fintype.sum_eq_add_sum_subtype_ne _ j, Test.add_pull,Test.pull_pull,Test.pull_pull,Test.sum_pull]
    simp only [Test.pull_pull]
    rfl

theorem pi_empty [IsEmpty ι] (A : ι → Block α P) : Same (pi A) nil := by
  let C := (pi A).c
  let D := (nil : Block α P).c
  have : IsEmpty C.I := ⟨fun i => isEmptyElim i.1⟩
  have : IsEmpty D.I := inferInstanceAs (IsEmpty Empty)
  let e : C.Ω ≃ D.Ω := {
    toFun _ i := Empty.elim i
    invFun _ i := isEmptyElim i
    left_inv _ := funext (fun i => isEmptyElim i)
    right_inv _ := funext (fun i => Empty.elim i) }
  let r : C.Reindex D := ⟨Equiv.equivOfIsEmpty ..,e,isEmptyElim,isEmptyElim⟩
  refine Same.of_eq r (fun i => isEmptyElim (α := C.I) i) ?_
  exact Fintype.sum_empty _

private theorem pi_pile_aux (n : ℕ) (h : Fintype.card ι ≤ n) (A : ι → Block α P) :
    (pi A).pile = ∑ i, (A i).pile := by
  classical
  induction n generalizing ι with
  | zero =>
    have := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    rw [Fintype.sum_empty, ← nil_pile]
    exact pile_eq.mpr (pi_empty A)
  | succ n ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      rw [Fintype.sum_empty, ← nil_pile]
      exact pile_eq.mpr (pi_empty A)
    | inr hne =>
      let j := hne.some
      have lt := Fintype.card_subtype_lt (p := fun i => i ≠ j) (x := j) (by simp)

      rw [pile_eq.mpr (split A j),prod_pile,Fintype.sum_eq_add_sum_subtype_ne _ j,
        ih (Nat.le_of_lt_succ (lt.trans_le h))]

/-- Indexed juxtaposition computes monoid sum. -/
@[simp] theorem pi_pile (A : ι → Block α P) : (pi A).pile = ∑ i, (A i).pile :=
  pi_pile_aux _ le_rfl A

theorem Same.pi {A B : ι → Block α P} (h : ∀ i, Same (A i) (B i)) :
    Same (Block.pi A) (Block.pi B) := by
  rw [← pile_eq,pi_pile,pi_pile]
  exact Finset.sum_congr rfl (fun i _ => pile_eq.mpr (h i))

end Block
end OAI.NumberTheory.EllipticRank.Gems
