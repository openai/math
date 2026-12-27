module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Residue

/-! Finite tensor products. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.Filter Filter

namespace BSD.Ad.Macro

variable {I : Type} {e : Macro I}
variable {ι : Type}

/-- A family of wires in parallel. -/
abbrev Stack (X : ι → I → Type) := fun i => ∀ t, X t i

variable {X : ι → I → Type} [∀ t i, AddCommGroup (X t i)]

namespace Wire

@[expose] def atSlot (X : ι → I → Type) [∀ t i, AddCommGroup (X t i)] (t : ι) :
    Wire (Stack X) (X t) :=
  fun _ => Pi.evalAddMonoidHom _ t

open Classical in
def oneSlot (X : ι → I → Type) [∀ t i, AddCommGroup (X t i)] (t : ι) :
    Wire (X t) (Stack X) :=
  fun i => AddMonoidHom.single (fun u => X u i) t

@[simp] lemma atSlot_apply (t : ι) (i) (x) : atSlot X t i x = x t := rfl

@[simp] lemma oneSlot_self (t : ι) (i) (x) : oneSlot X t i x t = x := by
  simp [oneSlot]

@[simp] lemma oneSlot_ne {t u : ι} (h : u ≠ t) (i) (x) : oneSlot X t i x u = 0 := by
  simp [oneSlot,h]

lemma oneSlot_apply [DecidableEq ι] (t : ι) (i) (x) : oneSlot X t i x = Pi.single t x := by
  ext u
  by_cases h : u = t
  · subst u; simp
  · simp [h]

lemma slot_sum [Fintype ι] (i) (x : Stack X i) :
    ∑ t, oneSlot X t i (x t) = x := by
  ext u
  rw [Finset.sum_apply, Finset.sum_eq_single u]
  · simp
  · intro v _ h; exact oneSlot_ne h.symm ..
  · simp

abbrev exceptAt (X : ι → I → Type) (t : ι) : {u // u ≠ t} → I → Type := fun u => X u

@[expose] def splitAt (X : ι → I → Type) [∀ t i, AddCommGroup (X t i)] (t : ι) :
    Wire (Stack X) (Pair (X t) (Stack (exceptAt X t))) :=
  fun _ => ⟨⟨fun x => (x t, fun u => x u),rfl⟩,fun _ _ => rfl⟩

@[simp] lemma splitAt_apply (t : ι) (i) (x) :
    splitAt X t i x = (x t,fun u : {v // v ≠ t} => x u) := rfl

lemma bij_splitAt (t : ι) : e.Bij (splitAt X t) := by
  classical
  exact Eventually.of_forall fun i => (Equiv.piSplitAt t (fun u => X u i)).bijective

end Wire

namespace Obj

variable {Y Z : I → Type}
variable [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)]
variable [∀ i, AddCommGroup (Z i)] [∀ i, Finite (Z i)]

lemma arrow_sum {y : e.Obj Y} {z : e.Obj Z} (f : ι → Wire Y Z)
    (h : ∀ t, y.Arrow (f t) z) (s : Finset ι) :
    y.Arrow (∑ t ∈ s, f t) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert t s ht ih => rw [Finset.sum_insert ht]; exact (h t).add ih

section
variable [Finite ι] [∀ t i, Finite (X t i)]

open Wire (atSlot oneSlot exceptAt splitAt)

/-- Biproducing the states on individual slots. -/
structure Ensemble (x : ∀ t, e.Obj (X t)) (w : e.Obj (Stack X)) : Prop where
  eval : ∀ t, w.Arrow (atSlot X t) (x t)
  incl : ∀ t, (x t).Arrow (oneSlot X t) w

variable {x x' : ∀ t, e.Obj (X t)} {w w' : e.Obj (Stack X)} {y : e.Obj Y}

lemma Ensemble.arrow_from (h : Ensemble x w) {f : Wire (Stack X) Y} :
    w.Arrow f y ↔ ∀ t, (x t).Arrow (f.comp (oneSlot X t)) y := by
  refine ⟨fun a t => a.comp (h.incl t), fun a => ?_⟩
  let := Fintype.ofFinite ι
  refine (arrow_sum _ (fun t => (a t).comp (h.eval t)) Finset.univ).change ?_
  intro i u
  simp only [Finset.sum_apply, AddMonoidHom.finsetSum_apply, Wire.comp_apply, Wire.atSlot_apply]
  rw [← map_sum, Wire.slot_sum]

lemma Ensemble.arrow_to (h : Ensemble x w) {f : Wire Y (Stack X)} :
    y.Arrow f w ↔ ∀ t, y.Arrow ((atSlot X t).comp f) (x t) := by
  refine ⟨fun a t => (h.eval t).comp a, fun a => ?_⟩
  let := Fintype.ofFinite ι
  refine (arrow_sum _ (fun t => (h.incl t).comp (a t)) Finset.univ).change ?_
  intro i u
  simp only [Finset.sum_apply, AddMonoidHom.finsetSum_apply, Wire.comp_apply, Wire.atSlot_apply]
  exact Wire.slot_sum ..

lemma Ensemble.unique (h : Ensemble x w) (k : Ensemble x w') : w = w' :=
  le_antisymm (arrow_id.mp (h.arrow_to.mpr k.eval)) (arrow_id.mp (k.arrow_to.mpr h.eval))

lemma Ensemble.split (x : ∀ t, e.Obj (X t)) (t : ι)
    {r : e.Obj (Stack (exceptAt X t))} (h : Ensemble (fun u : {u // u ≠ t} => x u) r) :
    Ensemble x (((x t).tensor r).ins (splitAt X t)) where
  eval u := by
    have a := ((x t).tensor r).arrow_ins (Wire.bij_splitAt t).inj
    by_cases hu : u = t
    · subst u; exact (arrow_fst _ _).comp a
    · exact (h.eval ⟨u,hu⟩).comp ((arrow_snd _ _).comp a)
  incl u := by
    rw [to_ins (Wire.bij_splitAt t).inj,to_tensor]
    constructor
    · by_cases hu : t = u
      · subst u; exact (id_arrow _).change (by simp)
      · exact (arrow_zero _ _).change (by simp [hu])
    · rw [h.arrow_to]
      intro v
      by_cases hv : (v:ι) = u
      · subst u; exact (id_arrow _).change (by simp)
      · exact (arrow_zero _ _).change (by simp [hv])

lemma except_card_lt (t : ι) : Nat.card {u // u ≠ t} < Nat.card ι := by
  classical
  let := Fintype.ofFinite ι
  simp only [Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt (x := t) (not_not.mpr rfl)

lemma exists_ensemble (x : ∀ t, e.Obj (X t)) : ∃ w, Ensemble x w := by
  induction hn : Nat.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ => exact ⟨e.anchor _ 0, fun t => isEmptyElim t, fun t => isEmptyElim t⟩
    | inr h =>
      obtain ⟨t⟩ := h
      obtain ⟨_,k⟩ := ih _ ((except_card_lt t).trans_eq hn)
        (X := exceptAt X t) (fun u => x u) rfl
      exact ⟨_, Ensemble.split x t k⟩

/-- Tensor product on an arbitrary finite family. -/
def multi (x : ∀ t, e.Obj (X t)) : e.Obj (Stack X) := (exists_ensemble x).choose

lemma ensemble (x : ∀ t, e.Obj (X t)) : Ensemble x (multi x) := (exists_ensemble x).choose_spec

lemma Ensemble.eq_multi (h : Ensemble x w) : w = multi x := h.unique (ensemble x)

lemma from_multi {f : Wire (Stack X) Y} :
    (multi x).Arrow f y ↔ ∀ t, (x t).Arrow (f.comp (oneSlot X t)) y :=
  (ensemble x).arrow_from

lemma to_multi {f : Wire Y (Stack X)} :
    y.Arrow f (multi x) ↔ ∀ t, y.Arrow ((atSlot X t).comp f) (x t) :=
  (ensemble x).arrow_to

@[simp] lemma multi_le_multi : multi x ≤ multi x' ↔ ∀ t, x t ≤ x' t := by
  rw [← arrow_id,to_multi]
  refine ⟨fun h t => ?_, fun h t => ((ensemble x').eval t).mono le_rfl (h t)⟩
  exact arrow_id.mp (((h t).comp ((ensemble x').incl t)).change (by simp))

section
variable (x x')

lemma anchor_stack (t : ℝ) :
    e.anchor (Stack X) t = multi (fun u => e.anchor (X u) t) :=
  Ensemble.eq_multi ⟨fun _ => anchor_arrow _ _ le_rfl,fun _ => anchor_arrow _ _ le_rfl⟩

lemma multi_shift (s : ℝ) :
    (multi x).shift s = multi (fun t => (x t).shift s) :=
  Ensemble.eq_multi ⟨fun t => ((ensemble x).eval t).shift s, fun t => ((ensemble x).incl t).shift s⟩

lemma multi_inf :
    multi x ⊓ multi x' = multi (fun t => x t ⊓ x' t) :=
  Ensemble.eq_multi
    ⟨fun t => ((ensemble x).eval t).inf ((ensemble x').eval t),
     fun t => ((ensemble x).incl t).inf ((ensemble x').incl t)⟩

lemma multi_sup :
    multi x ⊔ multi x' = multi (fun t => x t ⊔ x' t) :=
  Ensemble.eq_multi
    ⟨fun t => ((ensemble x).eval t).sup ((ensemble x').eval t),
     fun t => ((ensemble x).incl t).sup ((ensemble x').incl t)⟩

lemma multi_clip (a b : ℝ) :
    (multi x).clip a b = multi (fun t => (x t).clip a b) :=
  Ensemble.eq_multi
    ⟨fun t => ((ensemble x).eval t).clip _ _,fun t => ((ensemble x).incl t).clip _ _⟩

lemma caps_multi {a b : ℝ} :
    (multi x).Caps a b ↔ a ≤ b ∧ ∀ t, (x t).Caps a b := by
  constructor
  · intro h
    have l := h.lo
    have r := h.hi
    rw [anchor_stack,multi_le_multi] at l r
    exact ⟨h.le, fun t => ⟨h.le,l t,r t⟩⟩
  · rintro ⟨le,h⟩
    exact ⟨le, by rw [anchor_stack,multi_le_multi]; intro t; exact (h t).lo,
      by rw [anchor_stack,multi_le_multi]; intro t; exact (h t).hi⟩

lemma multi_split (t : ι) : (multi x).Iso (splitAt X t)
    ((x t).tensor (multi (fun u : {u // u ≠ t} => x u))) := by
  rw [← (Ensemble.split x t (ensemble _)).eq_multi]
  exact Iso.mk_ins _ (Wire.bij_splitAt t)

end

end

variable [Fintype ι] [∀ t i, Finite (X t i)]
variable (x x' : ∀ t, e.Obj (X t))
open Wire (exceptAt)

lemma len_multi : (multi x).len = ∑ t, (x t).len := by
  classical
  induction hn : Nat.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      have h : e.anchor (Stack X) 0 = multi x :=
        Ensemble.eq_multi ⟨fun t => isEmptyElim t,fun t => isEmptyElim t⟩
      rw [← h,len_anchor]
      simp
    | inr h =>
      obtain ⟨t⟩ := h
      rw [(multi_split x t).len,len_tensor,Fintype.sum_eq_add_sum_subtype_ne _ t]
      exact congrArg (_ + ·) (ih _ ((except_card_lt t).trans_eq hn)
        (X:=exceptAt X t) (fun u => x u) rfl)

lemma d2_multi : (multi x).d2 (multi x') = ∑ t, (x t).d2 (x' t) := by
  classical
  induction hn : Nat.card ι using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      have h : x = x' := funext (fun t => isEmptyElim t)
      simp [h]
    | inr h =>
      obtain ⟨t⟩ := h
      rw [(multi_split x t).d2 (multi_split x' t),d2_tensor,
          Fintype.sum_eq_add_sum_subtype_ne _ t]
      exact congrArg (_ + ·) (ih _ ((except_card_lt t).trans_eq hn)
        (X:=exceptAt X t) (fun u => x u) (fun u => x' u) rfl)

lemma D_multi : (multi x).D (multi x') = ∑ t, (x t).D (x' t) := by
  simp only [D_len_inf,multi_inf,len_multi,Finset.sum_sub_distrib]

lemma span_stack : e.span (Stack X) = ∑ t, e.span (X t) := by
  simpa [len_anchor,len_multi] using congrArg len (anchor_stack (e:=e) (X:=X) 1)

lemma size_multi (a b : ℝ) : (multi x).size a b = ∑ t, (x t).size a b := by
  simp only [size,len_multi,span_stack,Finset.smul_sum,← Finset.sum_sub_distrib]

end BSD.Ad.Macro.Obj

end OAI.NumberTheory.BirchSwinnertonDyer
