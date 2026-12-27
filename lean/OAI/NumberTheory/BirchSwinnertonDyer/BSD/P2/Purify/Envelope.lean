module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Model
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify.Match
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Volume
public import OAI.NumberTheory.BirchSwinnertonDyer.Blocks


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits SharedCat MonoidalCategory
open BirchSwinnertonDyer.CategoryTheory.Subobject (cylinder tensorAll push)

variable {P : Blueprint.{0}} {t : ℝ}
  {C : Type*} [Category* C] [Abelian C] [Length C] {X : C}

section
variable {I : Type} {M : Model P I X}

def Model.transport (M : Model P I X) {Y : C} (e : X ≅ Y) : Model P I Y :=
  ⟨push e.hom ∘ M⟩

lemma Model.table_transport (M : Model P I X) {Y : C} (e : X ≅ Y) :
    Table 1 M (M.transport e) := by
  have h : Table 1 M M := ⟨by simp, by simp⟩
  exact h.post (push e.hom) (Subobject.push_inf _) (Subobject.push_sup _)
    ((Subobject.push_iso e _).trans (Subobject.pull_top _)) (size_push_of_mono _)

variable [Length.Complete C]

/-- All the prescriptions in one ambient subobject lattice. -/
structure Model.Fills (M : Model P I X) : Prop extends M.Laws where
  entropy : EntropyLaw M.flags

lemma Model.Legal.fills (h : M.Legal) : M.Fills :=
  ⟨h.toLaws, h.entropy⟩

lemma Model.Fills.transfer (h : M.Fills)
    {D : Type*} [Category* D] [Abelian D] [Length D] [Length.Complete D]
    {Y : D} {N : Model P I Y} (tab : Table t M N) (ht : 0 ≤ t) : N.Fills := by
  have L : N.Laws := {
    lengths l := by
      rw [tab.atom, h.lengths, ← size_top, ← size_top, tab.top, mul_assoc]
    anti i x _ _ le := square_le.mp (tab.square (square_le.mpr (h.anti i x le)))
    square f _ _ _ _ sq := tab.square (h.square f sq) }
  exact ⟨L, tab.entropy ht (fun j x => .one j.1 (P.level j.2 x))
    h.hasFlags.level L.hasFlags.level h.entropy⟩

lemma Model.Fills.transport (h : M.Fills) {Y : C} (e : X ≅ Y) :
    (M.transport e).Fills :=
  h.transfer (M.table_transport _) zero_le_one

end

variable [MonoidalCategory C] [SymmetricCategory C] [Length.Complete C]

/-- Realization on the tensor powers of X, coherently for all finite axis sets. -/
structure Envelope (P : Blueprint.{0}) (t : ℝ) (X : C) where
  length : len X = t
  axes (I : Type) [Finite I] : Model P I (tensorPi (fun _ : I => X))
  fills (I : Type) [Finite I] : (axes I).Fills
  place {I J : Type} [Finite I] [Finite J] (f : I ↪ J) (l) :
    Subobject.inflate f (fun _ => X) (axes I l) = axes J (l.rename f)


def HasEnvelope (P : Blueprint.{0}) (t : ℝ) : Prop :=
  ∃ (C : Type 1) (_ : SmallCategory C) (_ : Abelian C) (_ : Length C) (_ : Length.Complete C)
    (_ : MonoidalCategory C) (_ : SymmetricCategory C)
    (_ : TensorExact C) (_ : Length.Multiplicative C) (X : C),
    Nonempty (Envelope P t X) ∧ (P.rational → Nonempty (Linear ℚ C))

namespace Envelope

variable (E : Envelope P t X)
  {I : Type} [Finite I]

/-- Read a power in isomorphic coordinates. -/
def via {Y : C} (e : tensorPi (fun _ : I => X) ≅ Y) : Model P I Y :=
  (E.axes I).transport e

lemma via_fills {Y : C} (e : tensorPi (fun _ : I => X) ≅ Y) : (E.via e).Fills :=
  (E.fills I).transport e

def unary (l : P.U) : Subobject X :=
  E.via (tensorPi.singleton () _) (.one () l)

variable [TensorExact C]

lemma one (i : I) (l : P.U) :
    E.axes I (.one i l) = cylinder (fun _ => X) i (E.unary l) := by
  let f : Unit ↪ I := ⟨fun _ => i, fun _ _ _ => rfl⟩
  exact (E.place f (.one () l)).symm.trans (Subobject.inflate_singleton _ _ () _)

end Envelope

section
omit [Length.Complete C]

def side (b : Bool) (A : Subobject X) : Subobject (X ⊗ X) :=
  cond b (Subobject.tensor ⊤ A) (A.tensor ⊤)

local instance : Subsingleton {b : Bool // b ≠ false} where
  allEq x y := by
    rcases x with ⟨(_|_),hx⟩ <;> rcases y with ⟨(_|_),hy⟩ <;> simp_all

def boolIso (X : C) : tensorPi (fun _ : Bool => X) ≅ X ⊗ X :=
  tensorPi.extract false _ ≪≫
    whiskerLeftIso X (tensorPi.singleton ⟨true, by decide⟩ _)

variable [TensorExact C]

omit [Length C] in
lemma push_boolIso (A : Bool → Subobject X) :
    push (boolIso X).hom (tensorAll A) = (A false).tensor (A true) := by
  rw [boolIso, Iso.trans_hom, Subobject.push_comp, Subobject.push_tensorAll_extract]
  erw [Subobject.push_tensor_whiskerLeft, Subobject.push_tensorAll_singleton]

omit [Length C] in
lemma side_eq (b : Bool) (A : Subobject X) :
    side b A = push (boolIso X).hom (cylinder (fun _ => X) b A) := by
  rw [Subobject.cylinder_def, push_boolIso]
  cases b <;> simp [side]

end

namespace Envelope
variable [TensorExact C] (E : Envelope P t X)

lemma pair (b : Bool) (l : P.U) :
    E.via (boolIso X) (.one b l) = side b (E.unary l) := by
  rw [side_eq, ← E.one]
  rfl

lemma entropy {I : Type} [Finite I] {Y : C} (f : Y ⟶ tensorPi (fun _ : I => X)) [IsIso f]
    (s : I × P.F → Score (Subobject Y))
    (hs : ∀ i a x, push f ((s (i,a)).level x) =
      cylinder (fun _ => X) i (E.unary (P.level a x))) :
    EntropyLaw s := by
  let e := (asIso f).symm
  have eq : s = (E.via e).flags := by
    funext j
    obtain ⟨i,a⟩ := j
    refine Score.ext fun x => ?_
    rw [(E.via_fills e).hasFlags.level]
    change _ = push (inv f) (E.axes I _)
    rw [E.one, ← hs, ← Subobject.push_comp, IsIso.hom_inv_id, Subobject.push_id]
  rw [eq]
  exact (E.via_fills e).entropy

end Envelope

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Purify
