module

public import OAI.NumberTheory.BSD.Cat.Interchange
public import OAI.NumberTheory.BSD.C08.Slot.Core
public import OAI.NumberTheory.BSD.C08.Slot.JointDefs

/-!
# Slot calculus, binary operations

The slot calculus, under the core laws of `Slot.Core`, including
pairing of apart slots.

`simp` right-associates composition, decomposes isomorphism slots with
transitivity and tensor, and carries component slots through tensor slots,
pairs and canonical isos. E.g.

```
(p.tens q).comp ((left ..).comp r) = (left ..).comp (p.comp r)
```

Thus a typical way to check equality is to use `ext_lr` recursively
(and `ext_unit`) to reduce to components with atomic source, then `simp`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Slot

variable {C : Stage} [C.Tensor] {A B X Y Z S T : C.Obj}

@[simp] theorem iso_refl (X : C.Obj) : iso (.refl X) = id X := rfl

section Core

variable [Core C]

instance : Subsingleton (Slot C.unit X) := ⟨ext_unit⟩

@[simp] theorem comp_unit (p : Slot X A) : p.comp (unit X) = unit A :=
  ext_unit _ _

@[simp] theorem iso_comp_symm (e : X ≅ₒ Y) :
    (iso e).comp (iso e.symm) = id Y := by
  rw [← iso_trans, show e.symm.trans e = .refl Y from Obj.Iso.ext e.apply_symm_apply, iso_refl]

@[simp] theorem iso_symm_comp (e : X ≅ₒ Y) :
    (iso e.symm).comp (iso e) = id X := by
  rw [← iso_trans, show e.trans e.symm = .refl X from Obj.Iso.ext e.symm_apply_apply, iso_refl]

@[simp] theorem iso_comp_symm_assoc (e : X ≅ₒ Y) (r : Slot A Y) :
    (iso e).comp ((iso e.symm).comp r) = r := by
  rw [← comp_assoc, iso_comp_symm, id_comp]

@[simp] theorem iso_symm_comp_assoc (e : X ≅ₒ Y) (r : Slot A X) :
    (iso e.symm).comp ((iso e).comp r) = r := by
  rw [← comp_assoc, iso_symm_comp, id_comp]

theorem comp_iso_injective (e : X ≅ₒ Y) :
    Function.Injective (fun p : Slot Y A => p.comp (iso e)) := by
  intro p q h
  simpa using congrArg (fun r => r.comp (iso e.symm)) h

theorem iso_comp_injective (e : X ≅ₒ Y) :
    Function.Injective ((iso e).comp : Slot A X → Slot A Y) := by
  intro p q h
  simpa using congrArg (iso e.symm).comp h

@[simp] theorem tens_comp_left_assoc (p : Slot X A) (q : Slot Y B) (r : Slot Z X) :
    (p.tens q).comp ((left X Y).comp r) = (left A B).comp (p.comp r) := by
  rw [← comp_assoc, tens_comp_left, comp_assoc]

@[simp] theorem tens_comp_right_assoc (p : Slot X A) (q : Slot Y B) (r : Slot Z Y) :
    (p.tens q).comp ((right X Y).comp r) = (right A B).comp (q.comp r) := by
  rw [← comp_assoc, tens_comp_right, comp_assoc]

@[simp] theorem tens_id_id (X Y : C.Obj) : (id X).tens (id Y) = id (X ⊗ₒ Y) := by
  apply ext_lr <;> simp

theorem tens_comp (p : Slot X A) (f : Slot S X) (q : Slot Y B) (g : Slot T Y) :
    (p.comp f).tens (q.comp g) = (p.tens q).comp (f.tens g) := by
  apply ext_lr <;> simp

@[simp] theorem iso_unitLeft_comp_right_assoc (X : C.Obj) (p : Slot A X) :
    (iso X.unitLeft).comp ((right C.unit X).comp p) = p := by
  rw [← comp_assoc, iso_unitLeft_comp_right, id_comp]

@[simp] theorem iso_unitRight_comp_left_assoc (X : C.Obj) (p : Slot A X) :
    (iso X.unitRight).comp ((left X C.unit).comp p) = p := by
  rw [← comp_assoc, iso_unitRight_comp_left, id_comp]

@[simp] theorem iso_unitLeft_symm (X : C.Obj) :
    iso X.unitLeft.symm = right C.unit X := by
  apply iso_comp_injective X.unitLeft
  simp

@[simp] theorem iso_unitRight_symm (X : C.Obj) :
    iso X.unitRight.symm = left X C.unit := by
  apply iso_comp_injective X.unitRight
  simp

@[simp] theorem iso_braid_comp_left_assoc (X Y : C.Obj) (p : Slot A X) :
    (iso (X.braid Y)).comp ((left _ _).comp p) = (right _ _).comp p := by
  simpa only [comp_assoc] using
    congrArg (fun q => q.comp p) (iso_braid_comp_left X Y)

@[simp] theorem iso_braid_comp_right_assoc (X Y : C.Obj) (p : Slot A Y) :
    (iso (X.braid Y)).comp ((right _ _).comp p) = (left _ _).comp p := by
  simpa only [comp_assoc] using
    congrArg (fun q => q.comp p) (iso_braid_comp_right X Y)

@[simp] theorem iso_braid_symm (X Y : C.Obj) :
    iso (X.braid Y).symm = iso (Y.braid X) := by
  apply iso_comp_injective (X.braid Y)
  rw [iso_comp_symm]
  apply ext_lr <;> simp

@[simp] theorem iso_assoc_comp_ll_assoc (X Y Z : C.Obj) (p : Slot A X) :
    (iso (X.assoc Y Z)).comp ((left _ _).comp ((left _ _).comp p)) = (left _ _).comp p := by
  simpa only [comp_assoc] using
    congrArg (fun q => q.comp p) (iso_assoc_comp_ll X Y Z)

@[simp] theorem iso_assoc_comp_lr_assoc (X Y Z : C.Obj) (p : Slot A Y) :
    (iso (X.assoc Y Z)).comp ((left _ _).comp ((right _ _).comp p)) =
    (right _ _).comp ((left _ _).comp p) := by
  simpa only [comp_assoc] using
    congrArg (fun q => q.comp p) (iso_assoc_comp_lr X Y Z)

@[simp] theorem iso_assoc_comp_r_assoc (X Y Z : C.Obj) (p : Slot A Z) :
    (iso (X.assoc Y Z)).comp ((right _ _).comp p) =
    (right _ _).comp ((right _ _).comp p) := by
  simpa only [comp_assoc] using
    congrArg (fun q => q.comp p) (iso_assoc_comp_r X Y Z)

@[simp] theorem iso_assoc_symm_comp_l (X Y Z : C.Obj) :
    (iso (X.assoc Y Z).symm).comp (left _ _) = (left _ _).comp (left _ _) := by
  apply iso_comp_injective (X.assoc Y Z)
  simp

@[simp] theorem iso_assoc_symm_comp_l_assoc (X Y Z : C.Obj) (p : Slot A X) :
    (iso (X.assoc Y Z).symm).comp ((left _ _).comp p) =
    (left _ _).comp ((left _ _).comp p) := by
  simpa only [comp_assoc] using
    congrArg (fun q => q.comp p) (iso_assoc_symm_comp_l X Y Z)

@[simp] theorem iso_assoc_symm_comp_rl (X Y Z : C.Obj) :
    (iso (X.assoc Y Z).symm).comp ((right _ _).comp (left _ _)) =
    (left _ _).comp (right _ _) := by
  apply iso_comp_injective (X.assoc Y Z)
  simp

@[simp] theorem iso_assoc_symm_comp_rl_assoc (X Y Z : C.Obj) (p : Slot A Y) :
    (iso (X.assoc Y Z).symm).comp ((right _ _).comp ((left _ _).comp p)) =
    (left _ _).comp ((right _ _).comp p) := by
  simpa only [comp_assoc] using
    congrArg (fun q => q.comp p) (iso_assoc_symm_comp_rl X Y Z)

@[simp] theorem iso_assoc_symm_comp_rr (X Y Z : C.Obj) :
    (iso (X.assoc Y Z).symm).comp ((right _ _).comp (right _ _)) = right _ _ := by
  apply iso_comp_injective (X.assoc Y Z)
  simp

@[simp] theorem iso_assoc_symm_comp_rr_assoc (X Y Z : C.Obj) (p : Slot A Z) :
    (iso (X.assoc Y Z).symm).comp ((right _ _).comp ((right _ _).comp p)) =
    (right _ _).comp p := by
  simpa only [comp_assoc] using
    congrArg (fun q => q.comp p) (iso_assoc_symm_comp_rr X Y Z)

@[simp] theorem iso_interchange_comp_left (X Y Z T : C.Obj) :
    (iso (X.interchange Y Z T)).comp (left _ _) = (left X Z).tens (left Y T) := by
  apply ext_lr <;> simp [Obj.interchange]

@[simp] theorem iso_interchange_comp_right (X Y Z T : C.Obj) :
    (iso (X.interchange Y Z T)).comp (right _ _) = (right X Z).tens (right Y T) := by
  apply ext_lr <;> simp [Obj.interchange]

@[simp] theorem iso_interchange_comp_left_assoc
    (X Y Z T : C.Obj) (p : Slot A (X ⊗ₒ Y)) :
    (iso (X.interchange Y Z T)).comp ((left _ _).comp p) =
      ((left X Z).tens (left Y T)).comp p := by
  rw [← comp_assoc, iso_interchange_comp_left]

@[simp] theorem iso_interchange_comp_right_assoc
    (X Y Z T : C.Obj) (p : Slot A (Z ⊗ₒ T)) :
    (iso (X.interchange Y Z T)).comp ((right _ _).comp p) =
      ((right X Z).tens (right Y T)).comp p := by
  rw [← comp_assoc, iso_interchange_comp_right]

@[simp] theorem iso_interchange_symm (X Y Z T : C.Obj) :
    iso (X.interchange Y Z T).symm = iso (X.interchange Z Y T) := by
  apply iso_comp_injective (X.interchange Y Z T)
  rw [iso_comp_symm]
  apply ext_lr <;> apply ext_lr <;> simp

theorem of_change (e : S ≅ₒ T) (f : X ⊗ₒ T ≅ₒ Y) :
    of (((Obj.Iso.refl X).tens e).trans f) = of f := by
  rw [← iso_comp_left, ← iso_comp_left]
  simp

theorem iso_comp_of (e : Y ≅ₒ Z) (f : X ⊗ₒ S ≅ₒ Y) :
    (iso e).comp (of f) = of (f.trans e) := by
  rw [← iso_comp_left, ← iso_comp_left]
  simp

theorem of_comp_iso (f : X ⊗ₒ S ≅ₒ Y) (e : Z ≅ₒ X) :
    (of f).comp (iso e) = of ((e.tens (.refl S)).trans f) := by
  rw [← iso_comp_left, ← iso_comp_left]
  simp

end Core

section Backed

theorem backed_left (X Y : C.Obj) : (left X Y).Backed Y :=
  backed_of _

theorem backed_right (X Y : C.Obj) : (right X Y).Backed X :=
  backed_of _

theorem backed_unit (X : C.Obj) : (unit X).Backed X :=
  backed_of _

theorem backed_iso (e : X ≅ₒ Y) : (iso e).Backed C.unit :=
  backed_of _

theorem backed_id (X : C.Obj) : (id X).Backed C.unit :=
  backed_iso _

variable [Core C]

theorem Backed.iso {p : Slot X Y} (hp : p.Backed S) (e : S ≅ₒ T) : p.Backed T := by
  obtain ⟨f, rfl⟩ := hp
  exact ⟨_, of_change e.symm f⟩

theorem Backed.comp {p : Slot X A} {q : Slot Y X}
    (hp : p.Backed S) (hq : q.Backed T) :
    (p.comp q).Backed (T ⊗ₒ S) := by
  obtain ⟨f, rfl⟩ := hp
  obtain ⟨e, rfl⟩ := hq
  exact ⟨_, (comp_of f e).symm⟩

theorem Backed.iso_comp {p : Slot X Y} (hp : p.Backed S) (e : Y ≅ₒ Z) :
    ((Slot.iso e).comp p).Backed S :=
  ((backed_iso e).comp hp).iso S.unitRight

theorem Backed.comp_iso {p : Slot X Y} (hp : p.Backed S) (e : Z ≅ₒ X) :
    (p.comp (Slot.iso e)).Backed S :=
  (hp.comp (backed_iso e)).iso S.unitLeft

theorem Backed.tens {p : Slot X A} {q : Slot Y B}
    (hp : p.Backed S) (hq : q.Backed T) :
    (p.tens q).Backed (S ⊗ₒ T) := by
  obtain ⟨e, rfl⟩ := hp
  obtain ⟨f, rfl⟩ := hq
  exact ⟨_, (tens_of e f).symm⟩

theorem backed_unit_iff (p : Slot X Y) :
    p.Backed C.unit ↔ ∃ e : X ≅ₒ Y, iso e = p := by
  constructor
  · rintro ⟨f, rfl⟩
    exact ⟨X.unitRight.symm.trans f, by rw [iso_trans, iso_unitRight_symm, iso_comp_left]⟩
  · rintro ⟨e, rfl⟩
    exact backed_iso e

end Backed

section Pair
variable [Core C]
variable {p : Slot X A} {q : Slot Y A}

@[simp] theorem pair_comp_left_assoc (p : Slot X A) (q : Slot Y A) (h : p.Apart q)
    (r : Slot Z X) :
    (p.pair q h).comp ((left X Y).comp r) = p.comp r := by
  rw [← comp_assoc, pair_comp_left]

@[simp] theorem pair_comp_right_assoc (p : Slot X A) (q : Slot Y A) (h : p.Apart q)
    (r : Slot Z Y) :
    (p.pair q h).comp ((right X Y).comp r) = q.comp r := by
  rw [← comp_assoc, pair_comp_right]

theorem Apart.symm (h : p.Apart q) : q.Apart p :=
  ⟨(p.pair q h).comp (iso (Y.braid X)), by simp, by simp⟩

theorem apart_comm : p.Apart q ↔ q.Apart p :=
  ⟨Apart.symm, Apart.symm⟩

theorem Apart.pre (h : p.Apart q) (f : Slot S X) (g : Slot T Y) :
    (p.comp f).Apart (q.comp g) :=
  ⟨(p.pair q h).comp (f.tens g), by simp, by simp⟩

theorem Apart.pre_left (h : p.Apart q) (f : Slot S X) :
    (p.comp f).Apart q := by
  simpa using h.pre f (id Y)

theorem Apart.pre_right (h : p.Apart q) (g : Slot T Y) :
    p.Apart (q.comp g) := by
  simpa using h.pre (id X) g

theorem Apart.post (h : p.Apart q) (f : Slot A B) :
    (f.comp p).Apart (f.comp q) :=
  ⟨f.comp (p.pair q h), by simp, by simp⟩

theorem comp_pair (f : Slot A B) (p : Slot X A) (q : Slot Y A) (h : p.Apart q) :
    f.comp (p.pair q h) = (f.comp p).pair (f.comp q) (h.post f) := by
  apply ext_lr <;> simp

theorem pair_comp_tens (p : Slot X A) (q : Slot Y A) (h : p.Apart q)
    (f : Slot S X) (g : Slot T Y) :
    (p.pair q h).comp (f.tens g) = (p.comp f).pair (q.comp g) (h.pre f g) := by
  apply ext_lr <;> simp

theorem Apart.tens {s : Slot S B} {t : Slot T B} (h : p.Apart q) (k : s.Apart t) :
    (p.tens s).Apart (q.tens t) := by
  refine ⟨((p.pair q h).tens (s.pair t k)).comp (iso (X.interchange S Y T)), ?_, ?_⟩
  all_goals apply ext_lr <;> simp

theorem pair_tens {s : Slot S B} {t : Slot T B} (h : p.Apart q) (k : s.Apart t) :
    (p.tens s).pair (q.tens t) (h.tens k) =
    ((p.pair q h).tens (s.pair t k)).comp (iso (X.interchange S Y T)) := by
  apply ext_lr <;> apply ext_lr <;> simp

theorem apart_left_right (X Y : C.Obj) : (left X Y).Apart (right X Y) :=
  ⟨id _, id_comp _, id_comp _⟩

@[simp] theorem pair_left_right (X Y : C.Obj) :
    (left X Y).pair (right X Y) (apart_left_right X Y) = id _ := by
  apply ext_lr <;> simp

theorem apart_left_right_comp (p : Slot X A) (q : Slot Y B) :
    ((left A B).comp p).Apart ((right A B).comp q) :=
  (apart_left_right A B).pre p q

@[simp] theorem pair_left_right_comp (p : Slot X A) (q : Slot Y B) :
    ((left A B).comp p).pair ((right A B).comp q) (apart_left_right_comp p q) = p.tens q := by
  apply ext_lr <;> simp

theorem apart_unit_left (p : Slot X A) : (unit A).Apart p :=
  ⟨p.comp (iso X.unitLeft), ext_unit _ _, by simp⟩

theorem apart_unit_right (p : Slot X A) : p.Apart (unit A) :=
  (apart_unit_left p).symm

theorem pair_unit_left (p : Slot X A) :
    (unit A).pair p (apart_unit_left p) = p.comp (iso X.unitLeft) :=
  ext_lr (ext_unit _ _) (by simp)

theorem pair_unit_right (p : Slot X A) :
    p.pair (unit A) (apart_unit_right p) = p.comp (iso X.unitRight) :=
  ext_lr (by simp) (ext_unit _ _)

end Pair

/-- `p` is a subslot of `q` if it is obtained by precomposition. -/
def Subslot (p : Slot X A) (q : Slot Y A) : Prop :=
  ∃ f : Slot X Y, q.comp f = p

section Subslot
variable {p : Slot X A} {q : Slot Y A} {r : Slot Z A}
variable {s : Slot S A} {t : Slot T A}

theorem subslot_comp (p : Slot X A) (f : Slot Y X) : (p.comp f).Subslot p :=
  ⟨_, rfl⟩

variable [Core C]

theorem Subslot.refl (p : Slot X A) : p.Subslot p :=
  ⟨_, comp_id p⟩

theorem subslot_id (p : Slot X A) : p.Subslot (id A) :=
  ⟨_, id_comp p⟩

theorem unit_subslot (p : Slot X A) : (unit A).Subslot p :=
  ⟨_, comp_unit p⟩

theorem Subslot.trans (h : p.Subslot q) (k : q.Subslot r) : p.Subslot r := by
  obtain ⟨f, rfl⟩ := h
  obtain ⟨g, rfl⟩ := k
  exact ⟨_, (comp_assoc r g f).symm⟩

theorem Subslot.pre (h : p.Subslot q) (f : Slot Z X) : (p.comp f).Subslot q :=
  (subslot_comp p f).trans h

theorem Subslot.post (h : p.Subslot q) (f : Slot A B) :
    (f.comp p).Subslot (f.comp q) := by
  obtain ⟨g, rfl⟩ := h
  exact ⟨g, comp_assoc f q g⟩

theorem Apart.mono (h : p.Apart q) (l : s.Subslot p) (r : t.Subslot q) :
    s.Apart t := by
  obtain ⟨f, rfl⟩ := l
  obtain ⟨g, rfl⟩ := r
  exact h.pre f g

theorem Subslot.pair (l : s.Subslot p) (r : t.Subslot q) (h : p.Apart q) :
    (s.pair t (h.mono l r)).Subslot (p.pair q h) := by
  obtain ⟨f, rfl⟩ := l
  obtain ⟨g, rfl⟩ := r
  exact ⟨_, pair_comp_tens p q h f g⟩

theorem Subslot.tens {s : Slot S B} {t : Slot T B}
    (l : p.Subslot q) (r : s.Subslot t) : (p.tens s).Subslot (q.tens t) := by
  obtain ⟨f, rfl⟩ := l
  obtain ⟨g, rfl⟩ := r
  exact ⟨_, (tens_comp q f t g).symm⟩

end Subslot

end OAI.NumberTheory.ShaFiniteness.Stage.Slot
