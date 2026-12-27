module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.NoethDNoeth
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.Generator
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box.DerivedTrunc
import Mathlib.Data.Int.Interval

/-!
Basic stability properties of `DNoeth`. Equivalence with
boundedness + noetherianity on each individual cohomology.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box

open Plate CategoryTheory CategoryTheory.Limits

variable {X Y : Land} {A B C : Box X}
variable {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ A} {i : ℤ}

theorem Noeth.derived (a : Noeth A) : DNoeth A :=
  (a.sub _).of_epic A.epic_classMap

theorem RawZeroD.dNoeth_iff (h : A.RawZeroD) : DNoeth A ↔ Noeth A :=
  (Noeth.of_bij h.bij_classIso).symm

protected theorem DNoeth.const (X : Land) (M : DG) [Module.Finite ℤ M] (b : M.BddBelow) :
    DNoeth (const X M b) :=
  (Noeth.const X M b).derived

protected theorem DNoeth.constant (X : Land) (M : Type) [AddCommGroup M] [Module.Finite ℤ M] :
    DNoeth (constant X M) :=
  (Noeth.constant X M).derived

theorem DNoeth.zero (h : IsZero A) : DNoeth A :=
  Noeth.zero fun x => DG.acyclic_iff.mp (isZero_iff.mp h x)

theorem dNoeth_iso (f : A ⟶ B) [IsIso f] : DNoeth A ↔ DNoeth B :=
  Noeth.of_bij (bij_Hmap f)

theorem DNoeth.iso (a : DNoeth A) (f : A ⟶ B) [IsIso f] : DNoeth B :=
  (dNoeth_iso f).mp a

theorem DNoeth.of_iso (a : DNoeth A) (f : B ⟶ A) [IsIso f] : DNoeth B :=
  (dNoeth_iso f).mpr a

theorem DNoeth.retract (b : DNoeth B) {j : A ⟶ B} {q : B ⟶ A}
    (e : j ≫ q = 𝟙 A) : DNoeth A :=
  b.noeth.of_epic (u := Hmap q) fun x t => ⟨Hmap j x t,by
    rw [← Hmap_comp_apply,e,Hmap_id]; rfl⟩

theorem Exact.dNoeth (s : Exact f g) (df : Deg i f)
    (a : DNoeth A) (c : DNoeth C) : DNoeth B :=
  a.noeth.of_exact c.noeth (s.hmap df)

theorem Triangle.dNoeth (s : Triangle f g h)
    (a : DNoeth A) (c : DNoeth C) : DNoeth B :=
  s.middle.dNoeth s.df a c

theorem Triangle.dNoeth_left (s : Triangle f g h)
    (b : DNoeth B) (c : DNoeth C) : DNoeth A :=
  s.left.dNoeth s.dh c b

theorem Triangle.dNoeth_right (s : Triangle f g h)
    (a : DNoeth A) (b : DNoeth B) : DNoeth C :=
  s.right.dNoeth s.dg b a

protected theorem DNoeth.prod (a : DNoeth A) (b : DNoeth B) : DNoeth (A.prod B) :=
  (Box.prod.ses A B).triangle.dNoeth a b

protected theorem DNoeth.raise (a : DNoeth A) (j) : DNoeth (A.raise j) :=
  have := ((A.closed_raiser j).qi_of_bij (A.bij_raiser j)).iso
  a.iso (dcl (A.raiser j))

protected theorem DNoeth.pull (a : DNoeth A) (k : Y ⟶ X) : DNoeth (pull k A) :=
  a.noeth.pull k

theorem Cut.dNoethL (s : Cut i f g h) (b : DNoeth B) : DNoeth A :=
  b.noeth.of_monic s.monic

theorem Cut.dNoethR (s : Cut i f g h) (b : DNoeth B) : DNoeth C :=
  b.noeth.of_epic s.epic

protected theorem DNoeth.τle (a : DNoeth A) (i) : DNoeth (τle i A) :=
  (τcut i A).dNoethL a

protected theorem DNoeth.τgt (a : DNoeth A) (i) : DNoeth (τgt i A) :=
  (τcut i A).dNoethR a

protected theorem DNoeth.τge (a : DNoeth A) (i) : DNoeth (τge i A) :=
  (lowCut i A).dNoethR a

theorem DNoeth.bdd (a : DNoeth A) : ∃ i, A.LE i := a.noeth.bdd

protected theorem Noeth.slice (a : Noeth A) (i) : Noeth (A.slice i) :=
  a.of_monic (A.monic_sliceIn i)

protected theorem DNoeth.Hi (a : DNoeth A) (i) : Noeth (A.Hi i) :=
  a.noeth.slice i

theorem Noeth.of_slice (l : A.RawLE i) (h : ∀ j, Noeth (A.slice j)) : Noeth A := by
  obtain ⟨b,g⟩ := A.bdd
  refine of_joint_gen (fun j : Set.Icc b i => A.sliceIn j.val) (fun _ => h _) ?_
  intro x S m t
  induction t using DG.induction with
  | add _ _ p q => exact S.add_mem p q
  | deg j t d =>
    obtain e | e := lt_or_ge j b
    · rw [g x e d]; exact S.zero_mem
    obtain e' | e' := lt_or_ge i j
    · rw [l x e' d]; exact S.zero_mem
    exact m ⟨j,e,e'⟩ ⟨t,d⟩

theorem noeth_iff_slice : Noeth A ↔ (∃ i, A.RawLE i) ∧ ∀ j, Noeth (A.slice j) :=
  ⟨fun a => ⟨a.bdd,a.slice⟩, fun ⟨⟨_,l⟩,h⟩ => Noeth.of_slice l h⟩

theorem DNoeth.of_Hi (l : A.LE i) (h : ∀ j, Noeth (A.Hi j)) : DNoeth A :=
  Noeth.of_slice l.raw h

theorem dNoeth_iff_Hi : DNoeth A ↔ (∃ i, A.LE i) ∧ ∀ j, Noeth (A.Hi j) :=
  @noeth_iff_slice _ A.H

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Moon.Box
