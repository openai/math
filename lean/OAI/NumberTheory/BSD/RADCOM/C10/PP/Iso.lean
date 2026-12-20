module

public import OAI.NumberTheory.BSD.RADCOM.C10.PP.Split

/-!
# Isomorphisms of desks and contexts

Basic combinatorics. Any context can be recolored so all colors avoid
a given finite set, except for prescribed colors on displayed pins.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10

variable {I J K : Type}

section

/-- Lift across an embedding whose range contains the range. -/
def liftRange (f : I ↪ K) (e : J ↪ K) (h : Set.range f ⊆ Set.range e) : I ↪ J where
  toFun i := (h ⟨i, rfl⟩).choose
  inj' := by
    intro i i' eq
    exact f.injective (((h ⟨i, rfl⟩).choose_spec.symm.trans (congrArg e eq)).trans
      (h ⟨i', rfl⟩).choose_spec)

theorem liftRange_spec (f : I ↪ K) (e : J ↪ K) (h : Set.range f ⊆ Set.range e) (i) :
    e (liftRange f e h i) = f i := (h ⟨i, rfl⟩).choose_spec

/-- Complement of an embedding. -/
@[instance_reducible] def offEmb (f : I ↪ J) : {j // j ∉ Set.range f} ↪ J :=
  .subtype _

open scoped Classical in
theorem split_offEmb (f : I ↪ J) : Split f (offEmb f) where
  disj i j e := j.2 ⟨i,e⟩
  cover j := if h : j ∈ Set.range f then .inl h else .inr ⟨⟨j,h⟩, rfl⟩

/-- Extend an injection with fresh colors. -/
theorem extend_fresh [Finite I] [Finite J] [Infinite K] (f : I ↪ J) (a : I ↪ K)
    {S : Set K} (hs : S.Finite) :
    ∃ b : J ↪ K, f.trans b = a ∧ ∀ j, b j ∈ S → j ∈ Set.range f := by
  obtain ⟨c,hc⟩ := freshColors (hs.union (Set.finite_range a)) {j // j ∉ Set.range f}
  have sep : Sep a c := fun i j eq => hc j (.inr ⟨i,eq⟩)
  refine ⟨(split_offEmb f).glue a c sep,
    Function.Embedding.ext ((split_offEmb f).glue_left _ _ sep), ?_⟩
  intro j
  induction j using (split_offEmb f).eliminate with
  | left i => exact fun _ => ⟨i,rfl⟩
  | right j =>
    rw [Split.glue_right]
    exact fun h => False.elim (hc j (.inl h))

end

variable [Finite I] [Finite J] {P : Pins I} {Q : Pins J}

namespace PinEmb
variable {R : Pins K}

theorem trans_injective (e : PinEmb Q R) :
    Function.Injective (fun f : PinEmb P Q => f.trans e) := by
  intro f g h
  apply PinEmb.ext
  · ext i; exact e.anc.injective (congrArg (fun x => x.anc i) h)
  · ext j; exact e.pin.injective (congrArg (fun x => x.pin j) h)

variable (f : PinEmb P R) (e : PinEmb Q R)
  (ha : Set.range f.anc ⊆ Set.range e.anc)
  (hp : Set.range f.pin ⊆ Set.range e.pin)

/-- Lift a pin embedding when both anchors and pins factor. -/
def lift : PinEmb P Q where
  anc := liftRange f.anc e.anc ha
  pin := liftRange f.pin e.pin hp
  compat := by
    apply compat_iff.mpr
    constructor
    · intro i j
      rw [← e.mat_at, liftRange_spec, liftRange_spec, f.mat_at]
    · intro i hi j
      rw [← e.mat_at, liftRange_spec, f.mat_off]
      rintro ⟨k,hk⟩
      exact hi ⟨k, e.anc.injective ((liftRange_spec _ _ ha k).trans hk)⟩

@[simp] theorem lift_trans : (f.lift e ha hp).trans e = f := by
  apply PinEmb.ext
  · ext i; exact liftRange_spec _ _ ha i
  · ext j; exact liftRange_spec _ _ hp j

end PinEmb

namespace Desk

variable {a b c : Desk}

def Emb.refl (a : Desk) : a.Emb a := ⟨.refl _, fun _ => rfl, fun _ => rfl⟩

def Emb.trans (e : a.Emb b) (f : b.Emb c) : a.Emb c :=
  ⟨e.toPinEmb.trans f.toPinEmb,
    fun i => (f.shade_eq _).trans (e.shade_eq i),
    fun j => (f.paint_eq _).trans (e.paint_eq j)⟩

instance : Subsingleton (a.Emb b) where
  allEq e f := by
    apply Emb.ext
    · ext i; exact b.shade.injective ((e.shade_eq i).trans (f.shade_eq i).symm)
    · ext j; exact b.paint.injective ((e.paint_eq j).trans (f.paint_eq j).symm)

def Emb.toIso (e : a.Emb b) (ha : Function.Surjective e.anc)
    (hp : Function.Surjective e.pin) : a.Iso b := ⟨e.toPinEmb, ha, hp⟩

@[simp] theorem Emb.trans_toPinEmb (e : a.Emb b) (f : b.Emb c) :
    (e.trans f).toPinEmb = e.toPinEmb.trans f.toPinEmb := rfl

@[simp] theorem Emb.refl_toPinEmb (a : Desk) : (Emb.refl a).toPinEmb = .refl _ := rfl

namespace Iso

def refl (a : Desk) : a.Iso a :=
  ⟨.refl _, Function.surjective_id, Function.surjective_id⟩

def trans (e : a.Iso b) (f : b.Iso c) : a.Iso c :=
  ⟨e.toPinEmb.trans f.toPinEmb, f.anc_surj.comp e.anc_surj, f.pin_surj.comp e.pin_surj⟩

@[simp] theorem trans_toPinEmb (e : a.Iso b) (f : b.Iso c) :
    (e.trans f).toPinEmb = e.toPinEmb.trans f.toPinEmb := rfl

@[simp] theorem refl_toPinEmb (a : Desk) : (refl a).toPinEmb = .refl _ := rfl

theorem free (e : a.Iso b) : e.toPinEmb.Free := e.free_of_surjective e.pin_surj

def symm (e : a.Iso b) : b.Iso a where
  toPinEmb := (PinEmb.refl _).lift e.toPinEmb (fun _ _ => e.anc_surj _) (fun _ _ => e.pin_surj _)
  anc_surj := by
    intro i
    refine ⟨e.anc i, e.anc.injective ?_⟩
    exact liftRange_spec (PinEmb.refl b.P).anc _ (fun _ _ => e.anc_surj _) _
  pin_surj := by
    intro i
    refine ⟨e.pin i, e.pin.injective ?_⟩
    exact liftRange_spec (PinEmb.refl b.P).pin _ (fun _ _ => e.pin_surj _) _

@[simp] theorem symm_trans_toPinEmb (e : a.Iso b) :
    e.symm.toPinEmb.trans e.toPinEmb = .refl _ := PinEmb.lift_trans ..

@[simp] theorem trans_symm_toPinEmb (e : a.Iso b) :
    e.toPinEmb.trans e.symm.toPinEmb = .refl _ := by
  apply e.trans_injective
  beta_reduce
  rw [PinEmb.trans_assoc, symm_trans_toPinEmb, PinEmb.trans_refl, PinEmb.refl_trans]

theorem ext_pinEmb {e f : a.Iso b} (h : e.toPinEmb = f.toPinEmb) : e = f :=
  Iso.ext (congrArg PinEmb.anc h) (congrArg PinEmb.pin h)

@[simp] theorem symm_trans (e : a.Iso b) : e.symm.trans e = refl _ :=
  ext_pinEmb e.symm_trans_toPinEmb

@[simp] theorem trans_symm (e : a.Iso b) : e.trans e.symm = refl _ :=
  ext_pinEmb e.trans_symm_toPinEmb

end Iso

/-- Change colors only. -/
@[instance_reducible]
def recolor (d : Desk) (u : d.I ↪ ℕ) (v : d.P.J ↪ ℕ) : Desk :=
  { d with shade := u, paint := v }

def reIso (d : Desk) (u : d.I ↪ ℕ) (v : d.P.J ↪ ℕ) : d.Iso (d.recolor u v) :=
  ⟨.refl _, Function.surjective_id, Function.surjective_id⟩

end Desk

namespace Ctx

namespace Iso

variable {a b c : Ctx P}

theorem ext_deskIso {e f : a.Iso b} (h : e.toIso = f.toIso) : e = f := by
  cases e; cases f; cases h; rfl

def refl (a : Ctx P) : a.Iso a := ⟨.refl _, rfl⟩

def trans (e : a.Iso b) (f : b.Iso c) : a.Iso c :=
  ⟨e.toIso.trans f.toIso, by
    rw [Desk.Iso.trans_toPinEmb, ← PinEmb.trans_assoc, e.comm, f.comm]⟩

def symm (e : a.Iso b) : b.Iso a :=
  ⟨e.toIso.symm, by
    rw [← e.comm, PinEmb.trans_assoc, Desk.Iso.trans_symm_toPinEmb, PinEmb.trans_refl]⟩

@[simp] theorem refl_toIso (a : Ctx P) : (refl a).toIso = .refl _ := rfl
@[simp] theorem symm_toIso (e : a.Iso b) : e.symm.toIso = e.toIso.symm := rfl
@[simp] theorem trans_toIso (e : a.Iso b) (f : b.Iso c) :
    (e.trans f).toIso = e.toIso.trans f.toIso := rfl

def restrict (e : a.Iso b) (f : PinEmb Q P) :
    (a.restrict f).Iso (b.restrict f) :=
  ⟨e.toIso, by
    change (f.trans a.incl).trans _ = f.trans b.incl
    rw [PinEmb.trans_assoc, e.comm]⟩

@[simp] theorem restrict_toIso (e : a.Iso b) (f : PinEmb Q P) :
    (e.restrict f).toIso = e.toIso := rfl

end Iso

@[instance_reducible]
def recolor (a : Ctx P) (u : a.I ↪ ℕ) (v : a.P.J ↪ ℕ) : Ctx P :=
  ⟨a.toDesk.recolor u v, a.incl⟩

def reIso (a : Ctx P) (u : a.I ↪ ℕ) (v : a.P.J ↪ ℕ) : a.Iso (a.recolor u v) :=
  ⟨a.toDesk.reIso u v, rfl⟩

@[simp] theorem recolor_weighs (a : Ctx P) (u : a.I ↪ ℕ) (v : a.P.J ↪ ℕ) (X : HMat I) :
    (a.recolor u v).Weighs X ↔ a.Weighs X :=
  ⟨fun h => ⟨h.pos,h.free,h.covariance⟩, fun h => ⟨h.pos,h.free,h.covariance⟩⟩

theorem exists_iso_colors_uses (a : Ctx P) (α : P.J ↪ ℕ) (S : Finset ℕ) :
    ∃ b : Ctx P, Nonempty (a.Iso b) ∧ b.colors = α ∧ b.Uses S := by
  obtain ⟨v,hv,hu⟩ := extend_fresh a.incl.pin α S.finite_toSet
  exact ⟨_, ⟨a.reIso a.shade v⟩, hv, hu⟩

theorem exists_iso_colors (a : Ctx P) (α : P.J ↪ ℕ) :
    ∃ b : Ctx P, Nonempty (a.Iso b) ∧ b.colors = α := by
  obtain ⟨b,h,v,_⟩ := a.exists_iso_colors_uses α ∅
  exact ⟨b,h,v⟩

theorem exists_iso_fresh (a : Ctx P) (u : J ↪ ℕ) :
    ∃ b : Ctx P, Nonempty (a.Iso b) ∧ b.Fresh u := by
  obtain ⟨v,hv⟩ := exists_sep (κ := a.P.J) u
  exact ⟨_, ⟨a.reIso a.shade v⟩, hv.symm⟩

end Ctx
end OAI.NumberTheory.BSD.RADCOM.C10
