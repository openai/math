module
public import OAI.NumberTheory.BSD.RADCOM.C07.C.Cable.Grid
public import OAI.NumberTheory.BSD.RADCOM.Pencil.Sound
public import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Basic

/-!
# Cables

A bookkeeping device when assembling a rank-variation diagram out of
smaller pieces.

A cable has objects indexed by tuples of (rational) widths and arrows
for sections in single axes. It's a compressed description of a Pen on
its diagonal grid, tracking only steps in the positive axis directions.
We allow off-support axes to vary, with the convention that all the arrows
for such axes are identities (including zero sections). This convention
lets us define all the tensor operations pointwise.

Validity means having a representation on the tail under consideration:
a Pen whose data on this grid agrees exactly. Maps likewise are only tested
on the tail.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Braid

open Sheet

@[ext] structure Cable (T : Tower) (C : Sheet) where
  obj : Widths → C.Ob
  map : Widths → ℕ → ℚ → T.A → C.Arr
  map_on (c i q s) : map c i q s :ₒ obj c ⟶ obj (step c i q)

namespace Cable

variable {T : Tower} {C : Sheet} (X Y : Cable T C)

@[simp] lemma src_map (c i q s) : (X.map c i q s).src = X.obj c := (X.map_on ..).src
@[simp] lemma tgt_map (c i q s) : (X.map c i q s).tgt = X.obj (step c i q) := (X.map_on ..).tgt

/-- Morphism on tail above b. -/
structure Hom (b : ℚ) (f : Widths → C.Arr) : Prop where
  on {c} : Above b c → f c :ₒ X.obj c ⟶ Y.obj c
  natural {c i q s} : Above b c → 0 < q → s ∈ T.H (q • HMat.diagId {i}) →
    Y.map c i q s ⊚ f c = f (step c i q) ⊚ X.map c i q s

/-- Epic morphism on tail above b. -/
structure Epic (b : ℚ) (f : Widths → C.Arr) : Prop extends X.Hom Y b f where
  epi {c} : Above b c → (f c).Epi

/-- Representation on tail above b. -/
structure Rep [C.Linear KB] (S : Finset ℕ) (b : ℚ) (F : Pen T C) : Prop extends F.Fine where
  supp : F.supp = S
  mem {c} : Above b c → diag S c ∈ F.dom
  obj {c} : Above b c → F.obj (diag S c) = X.obj c
  map {c i q s} : Above b c → 0 < q → s ∈ T.H (q • HMat.diagId {i}) → i ∈ S →
    F.map (diag S c) (diag S c + q • HMat.diagId {i}) s = X.map c i q s
  off {c i q s} : Above b c → 0 < q → s ∈ T.H (q • HMat.diagId {i}) → i ∉ S →
    X.map c i q s = (X.obj c).id

/-- Representability and a condition on grid values. -/
structure Sound [C.Linear KB] (P : C.Ob → Prop) (S : Finset ℕ) (b : ℚ) : Prop where
  rep : ∃ F, X.Rep S b F
  all {c} : Above b c → P (X.obj c)

def id (c : Widths) : C.Arr := (X.obj c).id

section
variable [C.Tensor]

instance : Mul (Cable T C) where
  mul X Y := {
    obj := X.obj * Y.obj
    map := X.map * Y.map
    map_on := fun _ _ _ _ => (X.map_on ..).mul (Y.map_on ..) }

@[simp] lemma obj_mul (c) : (X*Y).obj c = X.obj c * Y.obj c := rfl
@[simp] lemma map_mul (c i q s) : (X*Y).map c i q s = X.map c i q s * Y.map c i q s := rfl

instance : Semigroup (Cable T C) where
  mul_assoc X Y Z := Cable.ext (mul_assoc X.obj Y.obj Z.obj) (mul_assoc X.map Y.map Z.map)

def swap (c : Widths) : C.Arr := (X.obj c).swap (Y.obj c)

end

/-- Construct from a Pen, reading off grid data. -/
def fromPen (S : Finset ℕ) (F : Pen T C) : Cable T C where
  obj c := F.obj (diag S c)
  map c i q s :=
    if i ∈ S then F.map (diag S c) (diag S c + q • HMat.diagId {i}) s
    else (F.obj (diag S c)).id
  map_on c i q s := by
    split
    · next hi => rw [diag_step hi]; exact F.map_on ..
    · next hi => rw [diag_step' hi]; exact ⟨rfl,rfl⟩

lemma rep_fromPen [C.Linear KB] {S b} {F : Pen T C} (hf : F.Fine) (hs : F.supp = S)
    (hm : ∀ {c}, Above b c → diag S c ∈ F.dom) :
    (fromPen S F).Rep S b F where
  toFine := hf
  supp := hs
  mem h := hm h
  obj _ := rfl
  map _ _ _ hi := (ite_eq_left hi).symm
  off _ _ _ hi := ite_eq_right hi

variable {X Y} {b b' : ℚ} {S : Finset ℕ}

lemma Hom.mono {f} (h : X.Hom Y b f) (le : b ≤ b') : X.Hom Y b' f where
  on hc := h.on (hc.mono le)
  natural hc := h.natural (hc.mono le)

lemma Epic.mono {f} (h : X.Epic Y b f) (le : b ≤ b') : X.Epic Y b' f where
  toHom := h.toHom.mono le
  epi hc := h.epi (hc.mono le)

variable [C.Linear KB] {F : Pen T C}

lemma Rep.mono (h : X.Rep S b F) (le : b ≤ b') : X.Rep S b' F where
  toFine := h.toFine
  supp := h.supp
  mem hc := h.mem (hc.mono le)
  obj hc := h.obj (hc.mono le)
  map hc := h.map (hc.mono le)
  off hc := h.off (hc.mono le)

lemma Sound.mono {P} (h : X.Sound P S b) (le : b ≤ b') : X.Sound P S b' where
  rep := h.rep.imp fun _ h => h.mono le
  all hc := h.all (hc.mono le)

lemma Rep.grid_subset (h : X.Rep S b F) : grid S b ⊆ F.dom := by
  rintro _ ⟨_,hc,rfl⟩; exact h.mem hc

lemma Rep.hull_subset (h : X.Rep S b F) : hull S b ⊆ F.dom := by
  rintro _ ⟨hw,_,ha,hle⟩
  exact h.upper (h.grid_subset ha) (h.supp.symm ▸ hw) hle

end Cable
end OAI.NumberTheory.BSD.RADCOM.Braid
