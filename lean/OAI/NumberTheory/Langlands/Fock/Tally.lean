module

public import OAI.NumberTheory.Langlands.Fock.Screen
public import OAI.NumberTheory.Langlands.Fock.Pile
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.BiproConcrete
import OAI.NumberTheory.Langlands.AFBasic
import Mathlib.Algebra.BigOperators.Option

/-!
Additivity calculus.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Fock

variable {C D : Ac.{0}} {I A : Type}

lemma Counts.tally [Abel C] [AddCommGroup A] {f : C → A} (c : Counts f) : Tally f := by
  have h {X Y : C} (e : IsoA X Y) : f Y = f X + f 0 :=
    c (show ShortExactA e.hom (0 : Mor Y 0) from {
      monic := e.hom_monic
      epic := fun _ => ⟨0, Subsingleton.elim ..⟩
      exact := ExactA.iff_range.mpr (by rw [e.hom_epic.range, Mor.ker_zero])
    })
  have z : f 0 = 0 := add_left_cancel ((h (.refl 0)).symm.trans (add_zero _).symm)
  exact ⟨z, fun X Y => c (bip.short_inl X Y), fun e => by simpa only [z, add_zero] using (h e).symm⟩

lemma Adds.counts [Abel C] {f : C → ℝ} (h : Adds f) : Counts f := h

lemma length_counts [Abel C] (f : Length C ℝ) : Counts f := fun _ _ _ _ _ s => f.add s

lemma Span.tally [Abel C] {f : C → Ink} (c : Span f) : Tally f :=
  c.adds.tally

def Span.length [Abel C] {f : C → Ink} (c : Span f) : Length C Ink :=
  ⟨f, c.tally.zero, fun s => c.adds s, c.nonneg⟩

namespace Tally

variable [AddCommMonoid A] {f g : C → A}

lemma isZero (t : Tally f) {X} (z : IsZeroA X) : f X = 0 :=
  (t.iso z.isoZero).trans t.zero

lemma af (t : Tally f) (F : AF D C) : Tally (fun X => f (F X)) where
  zero := t.isZero (F.map_isZero (.zero _))
  add _ _ := (t.iso (F.bipIso ..)).trans (t.add ..)
  iso e := t.iso (F.iso e)

lemma sum [Fintype I] (t : Tally f) (X : I → C) : f (bipro X) = ∑ i, f (X i) := by
  refine Fintype.induction_empty_option (P := fun I _ =>
    ∀ X : I → C, f (bipro X) = ∑ i, f (X i)) ?_ ?_ ?_ I X
  · intro I J _ e ih X
    let := Fintype.ofEquiv J e.symm
    rw [t.iso (bipro.reindex X e).symm, ih]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  · intro X; rw [t.isZero (bipro.isZero_of_empty X), Fintype.sum_empty]
  · intro I _ ih X
    exact (t.iso (BiproData.option X (biproData _)).iso.symm).trans
      ((t.add ..).trans (by rw [Fintype.sum_option]; exact congrArg _ (ih _)))

lemma pile [Fintype I] (t : Tally f) (F : I → AF D C) (X) :
    f (pile F X) = ∑ i, f (F i X) :=
  t.sum _

lemma rel (t : Tally f) (s : Tally g)
    (R : A → A → Prop) (z : R 0 0)
    (a : ∀ {x y x' y'}, R x y → R x' y' → R (x+x') (y+y')) :
    AddClosed (fun X => R (f X) (g X)) where
  zero := by rw [t.zero,s.zero]; exact z
  add h k := by rw [t.add,s.add]; exact a h k
  iso e h := by rw [t.iso e,s.iso e]; exact h

lemma eq (t : Tally f) (s : Tally g) : AddClosed (fun X => f X = g X) :=
  t.rel s _ rfl (by rintro _ _ _ _ rfl rfl; rfl)

lemma convL {f : C → Ink} (t : Tally f) (x : Ink) :
    Tally (fun X => conv (f X) x) where
  zero := by rw [t.zero, zero_conv]
  add _ _ := by rw [t.add, add_conv]
  iso e := by rw [t.iso e]

lemma convR {f : C → Ink} (t : Tally f) (x : Ink) :
    Tally (fun X => conv x (f X)) where
  zero := by rw [t.zero, conv_zero]
  add _ _ := by rw [t.add, conv_add]
  iso e := by rw [t.iso e]

end Tally

/-- Equality or an upper bound. -/
def Check (weak : Bool) {A : Type} [LE A] (x y : A) : Prop :=
  if weak then x ≤ y else x = y

variable {w : Bool}

lemma Check.refl [Preorder A] (x : A) : Check w x x := by cases w <;> simp [Check]

lemma Check.add {x y z t : Ink} (h : Check w x y) (k : Check w z t) :
    Check w (x+z) (y+t) := by
  cases w <;> simp [Check] at *
  · rw [h,k]
  · exact add_le_add h k

lemma Check.spike {x y : ℝ} (h : Check w x y) (u) :
    Check w (spike u x) (spike u y) := by
  cases w <;> simp [Check] at *
  · rw [h]
  · exact spike_mono u h

lemma detect_conv {E : Ac.{0}} {J : Type} {i : I → C} {j : J → D}
    (l : Generates i) (r : Generates j)
    (m : BiAF C D E) {f : E → Ink} {g : C → Ink} {h : D → Ink}
    (tf : Tally f) (tg : Tally g) (th : Tally h)
    (ok : ∀ a b, Check w (f (m (i a) (j b))) (conv (g (i a)) (h (j b)))) (X Y) :
    Check w (f (m X Y)) (conv (g X) (h Y)) :=
  l _ ((tf.af (m.right Y)).rel (tg.convL _) (Check w) (.refl _) Check.add) (fun a =>
    r _ ((tf.af (m.left (i a))).rel (th.convR _) (Check w) (.refl _) Check.add)
      (ok a) Y) X

inductive Side where
  | hi
  | lo

def Belt.on (B : Belt C) : Side → ℝ → C → Prop
  | .hi => B.hi
  | .lo => B.lo

def Bill.on (B : Bill C) : Side → ℝ → C → Prop
  | .hi => B.hi
  | .lo => B.lo

lemma Belt.Valid.closed [Abel C] {B : Belt C} {r} (v : B.Valid r) (s t) : AddClosed (B.on s t) := by
  cases s
  · exact ⟨v.hi_zero t, v.hi_bip, fun e => v.hi_epi e.inv_epic⟩
  · exact ⟨v.lo_zero t, v.lo_bip, fun e => v.lo_monoMap e.hom_monic⟩

lemma Belt.Valid.tally [Abel C] {B : Belt C} {r} (v : B.Valid r) : Tally B.mass :=
  ⟨v.mass_zero, v.mass_bip, v.mass_iso⟩

lemma Belt.Scales.on {B : Belt C} {B' : Belt D} {F r} (k : B.Scales B' F r)
    {s t X} : B.on s t X → B'.on s t (F X) := by
  cases s
  · exact k.hi
  · exact k.lo

namespace Bill.Valid

variable [Abel C] {B : Bill C} (v : B.Valid)
include v

lemma closed (s t) : AddClosed (B.on s t) := by
  cases s
  · exact ⟨v.hi_zero t, v.hi_bip, fun e => v.hi_epi e.inv_epic⟩
  · exact ⟨v.lo_zero t, v.lo_bip, fun e => v.lo_monoMap e.hom_monic⟩

lemma nonneg (X) : 0 ≤ B.mass X :=
  (v.span.nonneg X).trans (v.rank_le X)

end Bill.Valid

variable [Abel C] [Abel D] {X Y : C} {F : AF C D}

lemma ker_iso (e : F.Exact) (f : Mor X Y) :
    Nonempty (IsoA (F f.ker.obj) (F.map f).ker.obj) := by
  rw [← e.sub_ker]
  exact ⟨(e.leftExact.objComp_isIso f.ker).iso⟩

lemma coker_iso (e : F.Exact) (f : Mor X Y) :
    Nonempty (IsoA (F f.range.quot) (F.map f).range.quot) := by
  rw [← e.sub_range]
  exact ⟨(e.rightExact.quotComp_isIso f.range).iso.symm⟩

end OAI.NumberTheory.Langlands.Fock
