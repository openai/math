module

import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.PushPull
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Descended
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.DigitBall
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Box.Fast
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Joint
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.SplitCut.Separate

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

/-!
# Dispatching two-way splittings

A raw rectangle arrow `g`. At each finite modulus suppose the
output class of `g` is a sum of classes readable in `U` and `T`,
where `U ⊓ T` is quiet and both lie in the output rectangle `E`.
We ask for the first summand as an arrow to `E`. Here we give the
problem specification and prove uniqueness.
-/

namespace BSD.P2.Realization
open Probe Stone P3 P3.CoeffMod Log

variable (R : Realization)
variable {D E : R.Rect} {U T : R.B.Privacy}

/-- Split problem data. -/
structure SplitWitness (D E : R.Rect) (g : R.rectW.obj D ⟶ R.rectW.obj E)
    (U T : R.B.Privacy) : Prop where
  left : U ≤ R.rect E
  right : T ≤ R.rect E
  apart : U.up ⊓ T.up = R.q.up
  range (m : ℕ) [NeZero m] :
    imageSubobject (R.readOut g m) ≤ U.up.group R.q.up (ZMod m) ⊔ T.up.group R.q.up (ZMod m)

/-- Specification of an arrow solving a split problem. -/
structure Dispatch (D E : R.Rect) (g : R.rectW.obj D ⟶ R.rectW.obj E)
    (f : R.rectW.obj D ⟶ R.rectW.obj E) (U T : R.B.Privacy) : Prop where
  first (m : ℕ) [NeZero m] :
    imageSubobject (R.readOut f m) ≤ U.up.group R.q.up (ZMod m)
  second (m : ℕ) [NeZero m] :
    imageSubobject (R.readOut g m - R.readOut f m) ≤ T.up.group R.q.up (ZMod m)

variable {f f' : R.rectW.obj D ⟶ R.rectW.obj E} {g : R.rectW.obj D ⟶ R.rectW.obj E}

variable {R}

lemma SplitWitness.quiet_first (w : R.SplitWitness D E g U T) :
    R.q.up ≤ U.up := w.apart.ge.trans inf_le_left

lemma SplitWitness.quiet_second (w : R.SplitWitness D E g U T) :
    R.q.up ≤ T.up := w.apart.ge.trans inf_le_right

open Subobject

lemma Dispatch.unique (w : R.SplitWitness D E g U T)
    (d : R.Dispatch D E g f U T) (d' : R.Dispatch D E g f' U T) : f = f' := by
  refine R.readOut_joint fun m _ => ?_
  have e : U.up.group R.q.up (ZMod m) ⊓ T.up.group R.q.up (ZMod m) = ⊥ := by
    rw [← Privacy.group_inf w.quiet_second, w.apart, Privacy.group_self]
  exact SplitCut.unique e (d.first m) (d.second m) (d'.first m) (d'.second m)

private theorem integral {S : R.B.up.Privacy} (hs : R.q.up ≤ S)
    (k : ∀ m : ℕ, (R.label D).obj (cyc m) ⟶ R.q.up.W (ZMod m))
    (range : ∀ (m : ℕ) [NeZero m], imageSubobject (k m) ≤ S.group R.q.up (ZMod m))
    (nat : ∀ m,
      k 0 ≫ R.q.up.push (CoeffMod.cast (dvd_zero m)).hom.toAddMonoidHom =
        (R.label D).map (CoeffMod.cast (dvd_zero m)) ≫ k m) :
    imageSubobject (k 0) ≤ S.group R.q.up (ZMod 0) := by
  rw [← Privacy.kernel_modulo hs, image_le_kernel_iff]
  apply Privacy.push_joint_mono S
    (fun i : ℕ => (CoeffMod.cast (dvd_zero (i+1))).hom.toAddMonoidHom)
    (cast_joint Nat.succ fun i => ⟨i,Nat.lt_succ_self i⟩)
  intro i
  have := range (i+1)
  rw [← Privacy.kernel_modulo hs, image_le_kernel_iff] at this
  rw [Category.assoc, ← push_modulo, ← Category.assoc, nat, Category.assoc, this, comp_zero, zero_comp]


lemma Dispatch.first_int (d : R.Dispatch D E g f U T) (w : R.SplitWitness D E g U T) :
    imageSubobject (R.readOut f 0) ≤ U.up.group R.q.up (ZMod 0) :=
  integral w.quiet_first _ d.first (fun _ => R.readOut_cast ..)

lemma Dispatch.second_int (d : R.Dispatch D E g f U T) (w : R.SplitWitness D E g U T) :
    imageSubobject (R.readOut g 0 - R.readOut f 0) ≤ T.up.group R.q.up (ZMod 0) :=
  integral w.quiet_second _ d.second (fun _ => by
    rw [Preadditive.sub_comp,readOut_cast,readOut_cast,Preadditive.comp_sub])

lemma readOut_inc (l : D ≤ E) (m : ℕ) :
    R.readOut (Box.inc R.rectW l) m = R.embed D (cyc m) :=
  R.readPanel_inc _ l

end BSD.P2.Realization

end OAI.NumberTheory.BirchSwinnertonDyer
