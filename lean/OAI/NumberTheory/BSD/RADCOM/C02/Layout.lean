module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

/-- Finite set of positions, each with a tag. -/
structure Layout (τ : Type*) where
  idx : Type
  [fin : Fintype idx]
  tag : idx → τ

attribute [instance] Layout.fin

namespace Layout

variable {τ : Type*}

abbrev empty : Layout τ := ⟨Empty, Empty.elim⟩
abbrev one (t : τ) : Layout τ := ⟨Unit, fun _ => t⟩
abbrev append (L M : Layout τ) : Layout τ :=
  ⟨L.idx ⊕ M.idx, Sum.elim L.tag M.tag⟩

scoped infixr:65 " ++ₗ " => Layout.append

/-- Assignment of one letter per position. -/
abbrev Letters (L : Layout τ) (A : τ → Type*) := (i : L.idx) → A (L.tag i)

/-- Type-preserving permutation of layouts. -/
structure Hom (L M : Layout τ) where
  e : L.idx ≃ M.idx
  tag_map : ∀ i, M.tag (e i) = L.tag i

variable {L L' M M' N P : Layout τ}

namespace Hom

@[ext] lemma ext (g h : Hom L M) (e : ∀ i, g.e i = h.e i) : g = h := by
  cases g; cases h; congr; exact Equiv.ext e

instance : Fintype (Hom L M) := by
  classical
  exact Fintype.ofInjective (fun g => (g.e : L.idx → M.idx)) fun g h e =>
    ext g h (congrFun e)

def refl (L : Layout τ) : Hom L L := ⟨Equiv.refl _, fun _ => rfl⟩

def symm (g : Hom L M) : Hom M L :=
  ⟨g.e.symm, fun j => by rw [← g.tag_map, g.e.apply_symm_apply]⟩

def trans (g : Hom L M) (h : Hom M N) : Hom L N :=
  ⟨g.e.trans h.e, fun i => (h.tag_map _).trans (g.tag_map i)⟩

def append (g : Hom L L') (h : Hom M M') : Hom (L ++ₗ M) (L' ++ₗ M') :=
  ⟨Equiv.sumCongr g.e h.e, by rintro (_|_); exact g.tag_map _; exact h.tag_map _⟩

def left (L : Layout τ) : Hom (empty ++ₗ L) L :=
  ⟨Equiv.emptySum Empty _, by rintro (x|_); cases x; rfl⟩

def right (L : Layout τ) : Hom (L ++ₗ empty) L :=
  ⟨Equiv.sumEmpty _ Empty, by rintro (_|x); rfl; cases x⟩

def swap (L M : Layout τ) : Hom (L ++ₗ M) (M ++ₗ L) :=
  ⟨Equiv.sumComm .., by rintro (_|_) <;> rfl⟩

def assoc (L M N : Layout τ) : Hom ((L ++ₗ M) ++ₗ N) (L ++ₗ M ++ₗ N) :=
  ⟨Equiv.sumAssoc .., by rintro ((_|_)|_) <;> rfl⟩

instance : Nonempty (Hom L L) := ⟨refl L⟩

@[simp] lemma refl_e : (refl L).e = Equiv.refl _ := rfl
@[simp] lemma symm_e (g : Hom L M) : g.symm.e = g.e.symm := rfl
@[simp] lemma trans_e (g : Hom L M) (h : Hom M N) :
    (g.trans h).e = g.e.trans h.e := rfl
@[simp] lemma append_e (g : Hom L L') (h : Hom M M') :
    (g.append h).e = Equiv.sumCongr g.e h.e := rfl
@[simp] lemma left_e : (left L).e = Equiv.emptySum Empty _ := rfl
@[simp] lemma right_e : (right L).e = Equiv.sumEmpty _ Empty := rfl
@[simp] lemma swap_e : (swap L M).e = Equiv.sumComm .. := rfl
@[simp] lemma assoc_e : (assoc L M N).e = Equiv.sumAssoc .. := rfl

@[simp] lemma refl_trans (g : Hom L M) : (refl L).trans g = g := rfl
@[simp] lemma trans_refl (g : Hom L M) : g.trans (refl M) = g := rfl
@[simp] lemma symm_trans (g : Hom L M) : g.symm.trans g = refl M :=
  ext _ _ g.e.apply_symm_apply
@[simp] lemma trans_symm (g : Hom L M) : g.trans g.symm = refl L :=
  ext _ _ g.e.symm_apply_apply
lemma trans_assoc (g : Hom L M) (h : Hom M N) (i : Hom N P) :
    (g.trans h).trans i = g.trans (h.trans i) := rfl

/-- Carry the letter at position `i` to position `g.e i`. -/
def relabel (g : Hom L M) (A : τ → Type*) : L.Letters A ≃ M.Letters A :=
  Equiv.piCongr' g.e fun j => Equiv.cast (congrArg A (g.symm.tag_map j))

end Hom

/-- Combine assignments of letters. -/
def pack (L M : Layout τ) (A : τ → Type*) :
    L.Letters A × M.Letters A ≃ (L ++ₗ M).Letters A :=
  (Equiv.sumPiEquivProdPi (fun i => A ((L ++ₗ M).tag i))).symm

variable {A : τ → Type*}

@[simp] lemma pack_inl (x : L.Letters A × M.Letters A) (i) :
    pack L M A x (.inl i) = x.1 i := rfl

@[simp] lemma pack_inr (x : L.Letters A × M.Letters A) (j) :
    pack L M A x (.inr j) = x.2 j := rfl

lemma forall_pack (P : (L ++ₗ M).Letters A → Prop) :
    (∀ x, P x) ↔ ∀ a b, P (pack L M A (a, b)) :=
  (pack L M A).surjective.forall.trans Prod.forall

namespace Hom

lemma relabel_apply (g : Hom L M) (x : L.Letters A) (j) :
    g.relabel A x j = cast (congrArg A (g.symm.tag_map j)) (x (g.e.symm j)) := rfl

/-- Tag-packaged value of letter, useful for avoiding casts. -/
lemma relabel_sigma (g : Hom L M) (x : L.Letters A) (j) :
    (⟨_, g.relabel A x j⟩ : Sigma A) = ⟨_, x (g.e.symm j)⟩ := by
  rw [relabel_apply]
  exact Sigma.ext (g.symm.tag_map j).symm (cast_heq ..)

@[simp] lemma relabel_refl : (refl L).relabel A = Equiv.refl _ := rfl

@[simp] lemma relabel_trans (g : Hom L M) (h : Hom M N) :
    (g.trans h).relabel A = (g.relabel A).trans (h.relabel A) := by
  ext x j
  simp [relabel_apply]

@[simp] lemma relabel_symm (g : Hom L M) :
    g.symm.relabel A = (g.relabel A).symm := by
  refine Equiv.ext fun y => ?_
  rw [Equiv.eq_symm_apply (g.relabel A)]
  rw [← Equiv.trans_apply, ← relabel_trans, symm_trans, relabel_refl]
  rfl

@[simp] lemma relabel_append (g : Hom L L') (h : Hom M M')
    (x : L.Letters A) (y : M.Letters A) :
    (g.append h).relabel A (pack L M A (x, y)) =
      pack L' M' A (g.relabel A x, h.relabel A y) := by
  funext i; cases i <;> rfl

@[simp] lemma relabel_left (x : empty.Letters A) (y : L.Letters A) :
    (left L).relabel A (pack empty L A (x, y)) = y := rfl

@[simp] lemma relabel_right (x : L.Letters A) (y : empty.Letters A) :
    (right L).relabel A (pack L empty A (x, y)) = x := rfl

@[simp] lemma relabel_swap (x : L.Letters A) (y : M.Letters A) :
    (swap L M).relabel A (pack L M A (x, y)) = pack M L A (y, x) := by
  funext i; cases i <;> rfl

@[simp] lemma relabel_assoc (x : L.Letters A) (y : M.Letters A) (z : N.Letters A) :
    (assoc L M N).relabel A (pack _ N A (pack L M A (x, y), z)) =
      pack L _ A (x, pack M N A (y, z)) := by
  funext i; rcases i with _|(_|_) <;> rfl

end Hom

end Layout

end OAI.NumberTheory.BSD.RADCOM
