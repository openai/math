module

public import OAI.NumberTheory.BSD.RADCOM.C10.PinSum.Word
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.GoodSplit

/-!
# Gather slot contexts

We gather a family of contexts with one displayed pin system P
into a context with P repeated across slots. The gather is by literal
sigma type, depending only on arbitrary fresh colors; it admits a
decomposition relative to *every* partition of the slots.

Later the resulting table inclusions will be independent of these
choices up to retagging.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

namespace Gather

open Function

/-! ### Sigma embeddings -/

section

variable {C D E : Type} (I : E → Type)

def atSig (a : E) : I a ↪ Sigma I :=
  ⟨Sigma.mk a, by intro i j h; cases h; rfl⟩

def onSig (l : C ↪ E) : Sigma (fun c => I (l c)) ↪ Sigma I where
  toFun x := ⟨l x.1, x.2⟩
  inj' := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    have : a = b := l.injective (congrArg Sigma.fst h)
    subst b
    have : i = j := (atSig I (l a)).injective h
    subst j; rfl

theorem split_sig {l : C ↪ E} {r : D ↪ E} (s : Split l r) :
    Split (onSig I l) (onSig I r) where
  disj _ _ h := s.disj _ _ (congrArg Sigma.fst h)
  cover := by
    rintro ⟨e,i⟩
    rcases s.cover e with ⟨c,rfl⟩ | ⟨d,rfl⟩
    · exact .inl ⟨⟨c,i⟩,rfl⟩
    · exact .inr ⟨⟨d,i⟩,rfl⟩

def intoSig {A : Type} (g : ∀ a, A ↪ I a) : E × A ↪ Sigma I where
  toFun x := ⟨x.1, g x.1 x.2⟩
  inj' := by
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    have : a = b := congrArg Sigma.fst h
    subst b
    have : i = j := (g a).injective ((atSig I a).injective h)
    subst j; rfl

theorem atSig_surj [Subsingleton E] (a : E) : Surjective (atSig I a) := by
  rintro ⟨b,j⟩; obtain rfl : a = b := Subsingleton.elim ..
  exact ⟨j,rfl⟩

end

/-! ### Gathered pins and subfamily maps -/

variable {I : Type} [Finite I] {P : Pins I}
variable {C D E : Type} [Fintype C] [Fintype D] [Fintype E]
variable (x : E → Ctx P)

abbrev Anc := Sigma (fun a => (x a).I)
abbrev Pin := Sigma (fun a => (x a).P.J)

open scoped Classical in
@[instance_reducible]
def pins : Pins (Anc x) where
  J := Pin x
  mat := QMat.ofMatrix (Matrix.of (fun ⟨a,i⟩ ⟨b,j⟩ =>
    if h : a = b then (x a).P.mat i (h.symm ▸ j) else 0))

open scoped Classical in
theorem mat (a i b j) :
    (pins x).mat ⟨a,i⟩ ⟨b,j⟩ =
      if h : a = b then (x a).P.mat i (h.symm ▸ j) else 0 := rfl

def place (a : E) : PinEmb (x a).P (pins x) where
  anc := atSig (fun a => (x a).I) a
  pin := atSig (fun a => (x a).P.J) a
  compat := by
    apply PinEmb.compat_iff.mpr
    constructor
    · intro i j
      exact (mat x a i a j).trans (dite_eq_left rfl)
    · rintro ⟨b,i⟩ h j
      have hba : b ≠ a := by rintro rfl; exact h ⟨i,rfl⟩
      exact (mat x b i a j).trans (dite_eq_right hba)
def part (l : C ↪ E) : PinEmb (pins (x ∘ l)) (pins x) where
  anc := onSig (fun a => (x a).I) l
  pin := onSig (fun a => (x a).P.J) l
  compat := by
    apply QMat.ext
    rintro i ⟨a,j⟩
    rw [show (⟨a,j⟩ : (pins (x ∘ l)).J) = (place (x ∘ l) a).pin j from rfl,
      ← QMat.mul_adj_select_apply, ← QMat.mul_adj_select_apply]
    congr 1
    exact (place (x ∘ l) a).compat_cols (place x (l a)) rfl rfl

def display : PinEmb (P.repeat E) (pins x) where
  anc := intoSig _ (fun a => (x a).incl.anc)
  pin := intoSig _ (fun a => (x a).incl.pin)
  compat := by
    apply QMat.ext
    rintro i ⟨a,j⟩
    rw [show (⟨a,j⟩ : (P.repeat E).J) = (P.slot a).pin j from rfl,
      ← QMat.mul_adj_select_apply, ← QMat.mul_adj_select_apply]
    congr 1
    exact (P.slot a).compat_cols ((x a).incl.trans (place x a)) rfl rfl

/-! ### Colors -/

/-- Coloring data for the gathered context. -/
structure Palette where
  shade : Anc x ↪ ℕ
  paint : Pin x ↪ ℕ

def choose : Palette x :=
  ⟨(freshColors (Set.finite_empty (α := ℕ)) (Anc x)).choose,
    (freshColors (Set.finite_empty (α := ℕ)) (Pin x)).choose⟩

namespace Palette

variable {x} (p : Palette x)

/-- Induced coloring of subfamily. -/
def restrict (l : C ↪ E) : Palette (x ∘ l) :=
  ⟨(part x l).anc.trans p.shade, (part x l).pin.trans p.paint⟩

/-- Gathered context. -/
@[instance_reducible]
def gather : Ctx (P.repeat E) where
  I := Anc x
  P := pins x
  shade := p.shade
  paint := p.paint
  incl := display x

/-- Slot context with induced coloring. -/
@[instance_reducible]
def leaf (a : E) : Ctx P :=
  { x a with
    shade := (place x a).anc.trans p.shade
    paint := (place x a).pin.trans p.paint }

def colorIso (a : E) : Desk.Iso (x a).toDesk (p.leaf a).toDesk :=
  ⟨.refl _, surjective_id, surjective_id⟩

def leafEmb (a : E) : Desk.Emb (p.leaf a).toDesk p.gather.toDesk :=
  ⟨place x a, fun _ => rfl, fun _ => rfl⟩

def subEmb (l : C ↪ E) :
    Desk.Emb (p.restrict l).gather.toDesk p.gather.toDesk :=
  ⟨part x l, fun _ => rfl, fun _ => rfl⟩

/-- Any partition. -/
def split {l : C ↪ E} {r : D ↪ E} (s : Split l r) :
    Ctx.Sum (P.repeatEmb l) (P.repeatEmb r)
      (p.restrict l).gather (p.restrict r).gather p.gather where
  left := p.subEmb l
  right := p.subEmb r
  anc := split_sig (fun a => (x a).I) s
  pin := split_sig (fun a => (x a).P.J) s
  left_comm := rfl
  right_comm := rfl

/-- Change colors. -/
def iso (q : Palette x) : p.gather.Iso q.gather :=
  ⟨⟨.refl _, surjective_id, surjective_id⟩, rfl⟩

theorem weighs_leaf (a : E) {X} (h : (x a).Weighs X) : (p.leaf a).Weighs X :=
  ⟨h.pos, h.free, h.covariance⟩

/-- Single slot: retag all the way to the gather. -/
def single [Subsingleton E] (a : E) :
    Desk.Iso (x a).toDesk p.gather.toDesk :=
  ⟨place x a, atSig_surj _ _, atSig_surj _ _⟩

end Palette

/-! ### Context weight: base cases -/

namespace Palette

variable {x} (p : Palette x)

theorem weighs_empty [IsEmpty E] (Z : HMat (E × I)) :
    p.gather.Weighs Z := by
  let : IsEmpty p.gather.I := ⟨fun a => isEmptyElim a.1⟩
  constructor
  · intro v hv
    exact (hv (QMat.ext fun a _ => isEmptyElim a)).elim
  · exact p.gather.incl.free_of_surjective fun a => isEmptyElim a.1
  · exact ⟨0, QMat.ext (fun a _ => isEmptyElim a),
      HMat.ext (QMat.ext (fun a _ => isEmptyElim a.1))⟩

private theorem split_full {A B S : Type} {l : A ↪ S} {r : B ↪ S} (hl : Surjective l)
    (h : IsEmpty B) : Split l r where
  disj _ b := isEmptyElim b
  cover s := .inl (hl s)

private theorem slotSurj {A E : Type} [Subsingleton E] (a : E) :
    Surjective (Prod.mk a : A → E × A) := by
  rintro ⟨b,j⟩; obtain rfl : a = b := Subsingleton.elim ..
  exact ⟨j,rfl⟩

private theorem ext_select {A B : Type} [Finite A] {f : A → B} (hf : Surjective f)
    {X Y : HMat B} (h : X.select f = Y.select f) : X = Y := by
  apply HMat.ext
  apply QMat.ext
  intro i j
  obtain ⟨i,rfl⟩ := hf i
  obtain ⟨j,rfl⟩ := hf j
  simpa using congrArg (fun H : HMat A => H.mat i j) h

/-- One-slot weight via the same binary lemma, using an empty second family. -/
theorem weighs_single [Subsingleton E] (a : E) (X : E → HMat I) (h : (x a).Weighs (X a)) :
    p.gather.Weighs (HMat.blockDiag X) := by
  let r : Empty ↪ E := .ofIsEmpty
  let u := P.slot a
  let v := P.repeatEmb r
  have s : PinSum u v :=
    ⟨split_full (slotSurj a) ⟨fun b => isEmptyElim b.1⟩,
     split_full (slotSurj a) ⟨fun b => isEmptyElim b.1⟩⟩
  let j : Ctx.Sum u v (p.leaf a) (p.restrict r).gather p.gather := {
    left := p.leafEmb a
    right := p.subEmb r
    anc := split_full (p.single a).anc_surj ⟨fun b => isEmptyElim b.1⟩
    pin := split_full (p.single a).pin_surj ⟨fun b => isEmptyElim b.1⟩
    left_comm := rfl
    right_comm := rfl
  }
  have he : HMat.blockDiag X = s.anc.block (X a) 0 :=
    ext_select (f := u.anc) (slotSurj a) ((HMat.blockDiag_select_slot ..).trans
      (s.anc.select_left ..).symm)
  rw [he]
  exact j.weighs s (p.weighs_leaf a h) ((p.restrict r).weighs_empty 0)

/-- Weight of the gather. -/
theorem weighs (X : E → HMat I) (h : ∀ a, (x a).Weighs (X a)) :
    p.gather.Weighs (HMat.blockDiag X) := by
  cases isEmpty_or_nonempty E
  · exact p.weighs_empty _
  refine GoodSplit.induction (fun S _ _ =>
    ∀ (u : S → Ctx P) (q : Palette u) (Y : S → HMat I),
      (∀ a, (u a).Weighs (Y a)) → q.gather.Weighs (HMat.blockDiag Y)) ?_ ?_ E x p X h
  · intro S _ _ u q Y H
    exact q.weighs_single default Y (H default)
  · intro S A B _ _ _ _ _ _ ih₁ ih₂ e _ u q Y H
    have s := Split.ofEquiv e
    rw [← s.block_blockDiag]
    exact (q.split s).weighs (s.repeat P)
      (ih₁ _ _ _ (fun _ => H _)) (ih₂ _ _ _ (fun _ => H _))

end Palette
end Gather
end OAI.NumberTheory.BSD.RADCOM.C10
