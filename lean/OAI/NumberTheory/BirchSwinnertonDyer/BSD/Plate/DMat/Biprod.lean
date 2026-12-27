module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DMat

/-!
# Matrix biproduct decompositions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']
  {I J K L : Type} {X : I → C} {Y : J → C} {Z : K → C} {W : L → C}

namespace DMat

/-- Reassociate a matrix formula for rewriting in longer composites. -/
lemma after {a : DMat X Y} {b : DMat Y Z} {c : DMat X Z} (h : a ≫ₘ b = c)
    {L : Type} {W : L → C} (d : DMat Z W) : a ≫ₘ b ≫ₘ d = c ≫ₘ d := by
  rw [← seq_assoc, h]

structure Biprod (X : I → C) (Y : J → C) (Z : K → C) where
  inl : DMat X Z
  inr : DMat Y Z
  fst : DMat Z X
  snd : DMat Z Y
  inl_fst : inl ≫ₘ fst = id X
  inl_snd : inl ≫ₘ snd = 0
  inr_fst : inr ≫ₘ fst = 0
  inr_snd : inr ≫ₘ snd = id Y
  total : fst ≫ₘ inl + snd ≫ₘ inr = id Z

namespace Biprod

attribute [simp] inl_fst inl_snd inr_fst inr_snd

variable (b : Biprod X Y Z)

lemma ext {m n : DMat Z W}
    (h : b.inl ≫ₘ m = b.inl ≫ₘ n) (k : b.inr ≫ₘ m = b.inr ≫ₘ n) : m = n := by
  rw [← id_seq m, ← id_seq n, ← b.total]
  simp [h,k]

lemma ext' {m n : DMat W Z}
    (h : m ≫ₘ b.fst = n ≫ₘ b.fst) (k : m ≫ₘ b.snd = n ≫ₘ b.snd) : m = n := by
  rw [← seq_id m, ← seq_id n, ← b.total]
  simp [after h, after k]

@[simp] lemma inl_fst_assoc (m : DMat X W) :
    b.inl ≫ₘ b.fst ≫ₘ m = m := by rw [after b.inl_fst]; simp

@[simp] lemma inl_snd_assoc (m : DMat Y W) :
    b.inl ≫ₘ b.snd ≫ₘ m = 0 := by rw [after b.inl_snd]; simp

@[simp] lemma inr_fst_assoc (m : DMat X W) :
    b.inr ≫ₘ b.fst ≫ₘ m = 0 := by rw [after b.inr_fst]; simp

@[simp] lemma inr_snd_assoc (m : DMat Y W) :
    b.inr ≫ₘ b.snd ≫ₘ m = m := by rw [after b.inr_snd]; simp


def descend (m : DMat X W) (n : DMat Y W) : DMat Z W :=
  b.fst ≫ₘ m + b.snd ≫ₘ n

def lift (m : DMat W X) (n : DMat W Y) : DMat W Z :=
  m ≫ₘ b.inl + n ≫ₘ b.inr

@[simp] lemma inl_descend (m : DMat X W) (n : DMat Y W) :
    b.inl ≫ₘ b.descend m n = m := by simp [descend]

@[simp] lemma lift_fst (m : DMat W X) (n : DMat W Y) :
    b.lift m n ≫ₘ b.fst = m := by simp [lift]

@[simp] lemma inr_descend (m : DMat X W) (n : DMat Y W) :
    b.inr ≫ₘ b.descend m n = n := by simp [descend]

@[simp] lemma lift_snd (m : DMat W X) (n : DMat W Y) :
    b.lift m n ≫ₘ b.snd = n := by simp [lift]


variable {p : I → ℤ} {q : J → ℤ} {r : K → ℤ} {s : L → ℤ} {k l a : ℤ}

lemma deg_descend (hf : b.fst.Deg r p k) (hg : b.snd.Deg r q l)
    {m : DMat X W} {n : DMat Y W} (hm : m.Deg p s (a-k)) (hn : n.Deg q s (a-l)) :
    (b.descend m n).Deg r s a :=
  Deg.add ((hf.seq hm).of_eq (by omega)) ((hg.seq hn).of_eq (by omega))

lemma deg_of_inl_inr (hf : b.fst.Deg r p k) (hg : b.snd.Deg r q l)
    {m : DMat Z W} (hm : (b.inl ≫ₘ m).Deg p s (a-k)) (hn : (b.inr ≫ₘ m).Deg q s (a-l)) :
    m.Deg r s a := by
  have e : b.descend (b.inl ≫ₘ m) (b.inr ≫ₘ m) = m := b.ext (by simp) (by simp)
  rw [← e]
  exact b.deg_descend hf hg hm hn

lemma deg_lift (hf : b.inl.Deg p r k) (hg : b.inr.Deg q r l)
    {m : DMat W X} {n : DMat W Y} (hm : m.Deg s p (a-k)) (hn : n.Deg s q (a-l)) :
    (b.lift m n).Deg s r a :=
  Deg.add ((hm.seq hf).of_eq (by omega)) ((hn.seq hg).of_eq (by omega))

variable {I' J' K' : Type} {X' : I' → C} {Y' : J' → C} {Z' : K' → C}
  (c : Biprod X' Y' Z')

def block (x : DMat X X') (y : DMat Y Y') : DMat Z Z' :=
  b.descend (x ≫ₘ c.inl) (y ≫ₘ c.inr)

@[simp] lemma inl_block (x : DMat X X') (y : DMat Y Y') :
    b.inl ≫ₘ b.block c x y = x ≫ₘ c.inl := b.inl_descend ..

@[simp] lemma inr_block (x : DMat X X') (y : DMat Y Y') :
    b.inr ≫ₘ b.block c x y = y ≫ₘ c.inr := b.inr_descend ..

@[simp] lemma block_fst (x : DMat X X') (y : DMat Y Y') :
    b.block c x y ≫ₘ c.fst = b.fst ≫ₘ x := by
  apply b.ext <;> simp [after (b.inl_block c x y), after (b.inr_block c x y)]

@[simp] lemma block_snd (x : DMat X X') (y : DMat Y Y') :
    b.block c x y ≫ₘ c.snd = b.snd ≫ₘ y := by
  apply b.ext <;> simp [after (b.inl_block c x y), after (b.inr_block c x y)]


@[instance_reducible] def map (F : C ⥤ C') :
    Biprod (fun i => F.obj (X i)) (fun j => F.obj (Y j)) (fun k => F.obj (Z k)) where
  inl := b.inl.map F
  inr := b.inr.map F
  fst := b.fst.map F
  snd := b.snd.map F
  inl_fst := by rw [← map_seq, b.inl_fst]; simp
  inl_snd := by rw [← map_seq, b.inl_snd]; simp
  inr_fst := by rw [← map_seq, b.inr_fst]; simp
  inr_snd := by rw [← map_seq, b.inr_snd]; simp
  total := by rw [← map_seq, ← map_seq, ← map_add, b.total, map_id]

end Biprod

section Sum

/-- As `Sum.elim`, transparent to instance reduction. -/
@[instance_reducible] def join (X : I → C) (Y : J → C) : I ⊕ J → C := Sum.rec X Y

@[instance_reducible] def elim (m : DMat X Z) (n : DMat Y Z) :
    DMat (join X Y) Z :=
  Sum.rec m n

@[simp] lemma elim_inl (m : DMat X Z) (n : DMat Y Z) (i) : elim m n (.inl i) = m i := rfl

@[simp] lemma elim_inr (m : DMat X Z) (n : DMat Y Z) (j) : elim m n (.inr j) = n j := rfl

@[instance_reducible] def left (X : I → C) (Y : J → C) : DMat X (join X Y) :=
  single Sum.inl (fun _ => 𝟙 _)

@[instance_reducible] def right (X : I → C) (Y : J → C) : DMat Y (join X Y) :=
  single Sum.inr (fun _ => 𝟙 _)

lemma left_seq_apply (m : DMat (join X Y) Z) (i) :
    (left X Y ≫ₘ m) i = m (.inl i) := by
  simp [seq_apply, left]

lemma right_seq_apply (m : DMat (join X Y) Z) (j) :
    (right X Y ≫ₘ m) j = m (.inr j) := by
  simp [seq_apply, right]

lemma sum_ext {m n : DMat (join X Y) Z}
    (l : left X Y ≫ₘ m = left X Y ≫ₘ n) (r : right X Y ≫ₘ m = right X Y ≫ₘ n) : m = n := by
  funext i; cases i with
  | inl i => rw [← left_seq_apply m, l, left_seq_apply]
  | inr j => rw [← right_seq_apply m, r, right_seq_apply]

lemma left_elim (m : DMat X Z) (n : DMat Y Z) : left X Y ≫ₘ elim m n = m := by
  funext i; rw [left_seq_apply, elim_inl]

lemma right_elim (m : DMat X Z) (n : DMat Y Z) : right X Y ≫ₘ elim m n = n := by
  funext i; rw [right_seq_apply, elim_inr]

@[instance_reducible] def sumBiprod (X : I → C) (Y : J → C) : Biprod X Y (join X Y) where
  inl := left X Y
  inr := right X Y
  fst := elim (id _) 0
  snd := elim 0 (id _)
  inl_fst := left_elim ..
  inl_snd := left_elim ..
  inr_fst := right_elim ..
  inr_snd := right_elim ..
  total := by
    apply sum_ext
    · simp [after (left_elim (id X) (0 : DMat Y X)), after (left_elim (0 : DMat X Y) (id Y))]
    · simp [after (right_elim (id X) (0 : DMat Y X)), after (right_elim (0 : DMat X Y) (id Y))]

@[simp] lemma inl_elim (m : DMat X Z) (n : DMat Y Z) :
    (sumBiprod X Y).inl ≫ₘ elim m n = m := left_elim ..

@[simp] lemma inr_elim (m : DMat X Z) (n : DMat Y Z) :
    (sumBiprod X Y).inr ≫ₘ elim m n = n := right_elim ..

variable {p : I → ℤ} {q : J → ℤ} {r : K → ℤ} {s : I ⊕ J → ℤ} {d : ℤ}

lemma Deg.elim {m : DMat X Z} {n : DMat Y Z}
    (hm : m.Deg (fun i => s (.inl i)) r d)
    (hn : n.Deg (fun j => s (.inr j)) r d) : (elim m n).Deg s r d := by
  rintro (i|j)
  · exact hm i
  · exact hn j

lemma Deg.inl (h : ∀ i, p i = s (.inl i) + d) :
    (sumBiprod X Y).inl.Deg p s d :=
  Deg.single h

lemma Deg.inr (h : ∀ j, q j = s (.inr j) + d) :
    (sumBiprod X Y).inr.Deg q s d :=
  Deg.single h

lemma Deg.fst (h : ∀ i, s (.inl i) = p i + d) :
    (sumBiprod X Y).fst.Deg s p d :=
  Deg.elim (Deg.single h) .zero

lemma Deg.snd (h : ∀ j, s (.inr j) = q j + d) :
    (sumBiprod X Y).snd.Deg s q d :=
  Deg.elim .zero (Deg.single h)

/-- Include into a left summand, strictly preserving the arrows (no composition with id). -/
@[instance_reducible] def toLeft (m : DMat Z X) (Y : J → C) : DMat Z (join X Y) :=
  fun i => (m i).map fun a => ⟨.inl a.1, a.2⟩

@[instance_reducible] def toRight (m : DMat Z Y) (X : I → C) : DMat Z (join X Y) :=
  fun i => (m i).map fun a => ⟨.inr a.1, a.2⟩

lemma toLeft_eq (m : DMat Z X) (Y : J → C) :
    m.toLeft Y = m ≫ₘ (sumBiprod X Y).inl := by
  change _ = m ≫ₘ left X Y
  funext i
  simp [seq_apply, toLeft, left]

lemma toRight_eq (m : DMat Z Y) (X : I → C) :
    m.toRight X = m ≫ₘ (sumBiprod X Y).inr := by
  change _ = m ≫ₘ right X Y
  funext i
  simp [seq_apply, toRight, right]

@[instance_reducible] def block (m : DMat Z X) (n : DMat W Y) :
    DMat (join Z W) (join X Y) :=
  elim (m.toLeft Y) (n.toRight X)

lemma block_eq (m : DMat Z X) (n : DMat W Y) :
    block m n = (sumBiprod Z W).block (sumBiprod X Y) m n := by
  apply (sumBiprod Z W).ext <;> simp [block, toLeft_eq, toRight_eq]

end Sum
end DMat
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
