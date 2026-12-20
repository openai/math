module
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
public import OAI.NumberTheory.BSD.RADCOM.Cat.Hom
public import Mathlib.Algebra.Ring.Idempotent
import OAI.NumberTheory.BSD.RADCOM.Cat.Image

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11.CAL

open Sheet OAI.NumberTheory.HeckeWeil.AR

variable {C : Sheet} {V : C.Ob}

abbrev Lat (V : C.Ob) := Set.Iic V.full

def act (a : V.End) (X : Lat V) : Lat V :=
  ⟨a.arr.map X, (a.arr.map_le_full X).trans (by simp)⟩

variable {a b c : V.End} {X Y : Lat V}

lemma act_mono (a : V.End) : Monotone (act a) :=
  fun _ _ h => a.arr.map_mono h

lemma act_sup (a : V.End) (X Y : Lat V) :
    act a (X ⊔ Y) = act a X ⊔ act a Y :=
  Subtype.ext (a.arr.map_sup _ _)

lemma act_mul (a b : V.End) (X : Lat V) :
    act (a * b) X = act a (act b X) :=
  Subtype.ext (a.arr.map_comp b.arr X)

@[simp] lemma act_bot (a : V.End) : act a ⊥ = ⊥ :=
  Subtype.ext (a.arr.map_bot)

@[simp] lemma act_one (X : Lat V) : act 1 X = X :=
  Subtype.ext ((V.map_id X).trans (inf_eq_left.mpr X.2))

@[simp] lemma act_zero (X : Lat V) : act 0 X = ⊥ :=
  Subtype.ext (V.map_zero_arr V X)

lemma act_add (a b : V.End) (X : Lat V) :
    act (a + b) X ≤ act a X ⊔ act b X := by
  rw [Subtype.mk_le_mk]
  apply Arr.map_le_iff.mpr
  intro x hx
  rw [Ob.Hom.arr_add, Arr.add_apply (a.par b)]
  exact Cut.mem_sup.mpr ⟨_, a.arr.mem_map_of_mem hx, _, b.arr.mem_map_of_mem hx, rfl⟩

lemma act_neg (a : V.End) (X : Lat V) :
    act (-a) X = act a X := by
  have h (b : V.End) : act (-b) X ≤ act b X :=
    Arr.map_le_iff.mpr fun _ hx => Cut.neg_mem _ (b.arr.mem_map_of_mem hx)
  exact (h a).antisymm (by simpa using h (-a))

/-- Stability of a cut under an endomorphism. -/
def Stable (a : V.End) (X : Lat V) : Prop := act a X ≤ X

lemma Stable.add (h : Stable a X) (k : Stable b X) : Stable (a+b) X :=
  (act_add a b X).trans (sup_le h k)

lemma Stable.neg (h : Stable a X) : Stable (-a) X :=
  (act_neg a X).le.trans h

lemma Stable.sub (h : Stable a X) (k : Stable b X) : Stable (a-b) X := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma Stable.mul (h : Stable a X) (k : Stable b X) : Stable (a*b) X :=
  (act_mul a b X).le.trans ((act_mono a k).trans h)

lemma Stable.sup (h : Stable a X) (k : Stable a Y) : Stable a (X ⊔ Y) :=
  (act_sup a X Y).le.trans (sup_le_sup h k)

lemma Stable.inf (h : Stable a X) (k : Stable a Y) : Stable a (X ⊓ Y) :=
  le_inf ((act_mono a inf_le_left).trans h) ((act_mono a inf_le_right).trans k)

def stabilizer (X : Lat V) : Subring V.End where
  carrier := {a | Stable a X}
  add_mem' := Stable.add
  zero_mem' := (act_zero X).le.trans bot_le
  neg_mem' := Stable.neg
  mul_mem' := Stable.mul
  one_mem' := (act_one X).le

lemma act_semi (h : SemiconjBy a b c) (X : Lat V) :
    act a (act b X) = act c (act a X) := by
  rw [← act_mul, h.eq, act_mul]

lemma Stable.map (h : Stable b X) (hs : SemiconjBy a b c) : Stable c (act a X) :=
  (act_semi hs X).ge.trans (act_mono a h)

section Length
variable [C.Length]

lemma len_act_le (a : V.End) (X : Lat V) : len (act a X) ≤ len X := by
  change len (a.arr.map X) ≤ len (X : C.Cut)
  have h := (Length.charge C).map a.arr (U := X) (by rw [a.on.src]; exact X.2)
  refine le_trans (le_add_of_nonneg_right ?_) h.le
  exact (Length.charge C).zero ▸ Length.mono bot_le

lemma len_act_eq (h : X ≤ act b (act a X)) : len (act a X) = len X :=
  (len_act_le a X).antisymm ((len_mono h).trans (len_act_le b _))

lemma len_pair [C.Complete] {X Y : Lat V} (h : X ⊓ Y = ⊥) :
    len (X ⊔ Y) = len X + len Y := by
  simpa only [h, len_bot_eq, zero_add] using len_val X Y

end Length

lemma len_act_unit [C.Length] (h : IsUnit a) (X : Lat V) :
    len (act a X) = len X := by
  obtain ⟨b, _, hb⟩ := isUnit_iff_exists.mp h
  exact len_act_eq (b := b) (by rw [← act_mul, hb, act_one])

/-- A not-necessarily-central idempotent. -/
@[ext]
structure Mask (V : C.Ob) where
  p : V.End
  idem : IsIdempotentElem p

namespace Mask

variable (m : Mask V)

instance : Compl (Mask V) where compl m := ⟨1 - m.p, m.idem.one_sub⟩

lemma compl_p : mᶜ.p = 1 - m.p := rfl

@[simp] lemma compl_compl : mᶜᶜ = m := by
  ext : 1
  simp [compl_p]

lemma plus : m.p + mᶜ.p = 1 := by simp [compl_p]

@[simp] lemma mul_self : m.p * m.p = m.p := m.idem

@[simp] lemma mul_compl : m.p * mᶜ.p = 0 := by simp [compl_p, mul_sub]

@[simp] lemma compl_mul : mᶜ.p * m.p = 0 := by simp [compl_p, sub_mul]

def space : Lat V := act m.p ⊤

lemma le_space (X : Lat V) : act m.p X ≤ m.space :=
  act_mono _ le_top

lemma act_le_space (h : m.p * a = a) (X : Lat V) : act a X ≤ m.space := by
  calc act a X = act m.p (act a X) := by rw [← act_mul, h]
       _ ≤ m.space := m.le_space _

lemma kills (h : a * m.p = 0) (hX : X ≤ m.space) : act a X = ⊥ := by
  refine le_bot_iff.mp ((act_mono a hX).trans ?_)
  rw [space, ← act_mul, h, act_zero]

lemma kills_compl (hX : X ≤ m.space) : act mᶜ.p X = ⊥ := m.kills m.compl_mul hX

lemma kills_of_le_compl (hX : X ≤ mᶜ.space) : act m.p X = ⊥ := mᶜ.kills m.mul_compl hX

lemma le_parts (X : Lat V) : X ≤ act m.p X ⊔ act mᶜ.p X := by
  simpa only [m.plus, act_one] using act_add m.p mᶜ.p X

lemma kills_compl_iff : act mᶜ.p X = ⊥ ↔ X ≤ m.space := by
  refine ⟨fun h => (m.le_parts X).trans ?_, m.kills_compl⟩
  rw [h, sup_bot_eq]
  exact m.le_space _

lemma act_fixed (hX : X ≤ m.space) : act m.p X = X := by
  have h := act_add (1 : V.End) (-mᶜ.p) X
  rw [act_one, act_neg, m.kills_compl hX, sup_bot_eq,
    ← sub_eq_add_neg, ← compl_p, compl_compl] at h
  refine h.antisymm ?_
  simpa only [m.kills_compl hX, sup_bot_eq] using m.le_parts X

@[simp] lemma disjoint : m.space ⊓ mᶜ.space = ⊥ := by
  rw [← m.act_fixed (X := _ ⊓ _) inf_le_left]
  exact m.kills_of_le_compl inf_le_right

@[simp] lemma cover : m.space ⊔ mᶜ.space = ⊤ :=
  top_le_iff.mp (m.le_parts _)

lemma part_fixed (hX : X ≤ m.space) (hY : Y ≤ mᶜ.space) :
    act m.p (X ⊔ Y) = X := by
  rw [act_sup, m.act_fixed hX, m.kills_of_le_compl hY, sup_bot_eq]

lemma stable_compl (h : Stable m.p X) : Stable mᶜ.p X :=
  Stable.sub (act_one X).le h

lemma stable_sup (hX : X ≤ m.space) (hY : Y ≤ mᶜ.space) :
    Stable m.p (X ⊔ Y) :=
  (m.part_fixed hX hY).le.trans le_sup_left

lemma inf_space_le (X : Lat V) : X ⊓ m.space ≤ act m.p X := by
  rw [← m.act_fixed inf_le_right]
  exact act_mono _ inf_le_left

lemma act_of_stable (h : Stable m.p X) :
    act m.p X = X ⊓ m.space :=
  (le_inf h (m.le_space _)).antisymm (m.inf_space_le X)

lemma of_stable (h : Stable m.p X) : X ⊓ m.space ⊔ X ⊓ mᶜ.space = X := by
  refine (sup_le inf_le_left inf_le_left).antisymm ?_
  rw [← m.act_of_stable h, ← mᶜ.act_of_stable (m.stable_compl h)]
  exact m.le_parts X

lemma stable_space (h : Commute a m.p) : Stable a m.space :=
  (act_semi h _).le.trans (m.le_space _)

lemma commute_compl (h : Commute a m.p) : Commute a mᶜ.p :=
  (Commute.one_right a).sub_right h

lemma commute_compl_left (h : Commute m.p a) : Commute mᶜ.p a :=
  (m.commute_compl h.symm).symm

lemma ker : mᶜ.p.arr.ker = m.space := by
  let Z : Lat V := ⟨mᶜ.p.arr.ker,
    mᶜ.p.arr.ker_le_full.trans (by simp)⟩
  have h (X : Lat V) : X ≤ Z ↔ X ≤ m.space := by
    rw [← m.kills_compl_iff, Subtype.ext_iff]
    exact (Arr.map_eq_bot_iff (by rw [mᶜ.p.on.src]; exact X.2)).symm
  exact congrArg Subtype.val ((h Z).mp le_rfl |>.antisymm ((h _).mpr le_rfl))

lemma lengths [C.Length] (X : Lat V) :
    len (X ⊓ m.space) + len (act mᶜ.p X) = len X := by
  have h := (Length.charge C).map mᶜ.p.arr (U := X) (by rw [mᶜ.p.on.src]; exact X.2)
  rw [m.ker] at h
  exact (add_comm _ _).trans h

/-- Binary grading, keeping both outputs in place. -/
def grade (X : Lat V) : Lat V :=
  X ⊓ m.space ⊔ act mᶜ.p X

lemma grade_mono : Monotone m.grade :=
  fun _ _ h => sup_le_sup (inf_le_inf_right _ h) (act_mono _ h)

lemma stable_grade (X : Lat V) : Stable m.p (m.grade X) :=
  m.stable_sup inf_le_right (mᶜ.le_space _)

lemma grade_of_stable (h : Stable m.p X) : m.grade X = X := by
  unfold grade
  rw [mᶜ.act_of_stable (m.stable_compl h), m.of_stable h]

@[simp] lemma grade_top : m.grade ⊤ = ⊤ :=
  m.grade_of_stable le_top

@[simp] lemma grade_bot : m.grade ⊥ = ⊥ :=
  m.grade_of_stable (act_bot _).le

@[simp] lemma len_grade [C.Length] [C.Complete] (X : Lat V) :
    len (m.grade X) = len X := by
  rw [grade, len_pair, m.lengths]
  exact le_bot_iff.mp ((inf_le_inf inf_le_right (mᶜ.le_space _)).trans m.disjoint.le)

lemma grade_act_le (h : Commute a m.p) (ha : act a X ≤ Y) :
    act a (m.grade X) ≤ m.grade Y := by
  unfold grade
  rw [act_sup]
  apply sup_le_sup
  · exact le_inf ((act_mono _ inf_le_left).trans ha)
      ((act_mono _ inf_le_right).trans (m.stable_space h))
  · rw [act_semi (m.commute_compl h)]
    exact act_mono _ ha

lemma stable_grade_comm (h : Commute a m.p) (ha : Stable a X) :
    Stable a (m.grade X) :=
  m.grade_act_le h ha

lemma grade_act [C.Length] [C.Complete] (h : Commute a m.p) (ha : IsUnit a)
    (X : Lat V) : act a (m.grade X) = m.grade (act a X) :=
  eq_of_len_eq (m.grade_act_le h le_rfl)
    (by simp only [len_grade, len_act_unit ha])

end Mask

lemma act_below_inf (a : V.End) (X Y : Lat V) :
    act a (X ⊓ Y) ≤ act a X ⊓ act a Y :=
  le_inf (act_mono _ inf_le_left) (act_mono _ inf_le_right)

end OAI.NumberTheory.BSD.RADCOM.C11.CAL
