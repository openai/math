module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Lattice.BaseChange

/-!
The residue toolkit (cf. PeriodBounds DigitWindows.Pattern).

This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard
variable [M : World]

/-- A residue pattern from A to B. -/
structure DropSpec (A B : Wire) where
  via : Wire
  q : Hom A via
  i : Hom B via
  surj : q.Surj
  inj : i.Inj

variable [ExactWireKit M] {A B C D : Wire}

namespace DropSpec

def ofSurj (f : Hom A B) (h : f.Surj) : DropSpec A B :=
  ⟨_,f,.id _,h,(Hom.bij_id _).inj⟩

def ofInj (f : Hom B A) (h : f.Inj) : DropSpec A B :=
  ⟨_,.id _,f,(Hom.bij_id _).surj,h⟩

def prod (p : DropSpec A C) (r : DropSpec B D) : DropSpec (A.prod B) (C.prod D) :=
  ⟨_,p.q.prodMap r.q,p.i.prodMap r.i,p.surj.prodMap r.surj,p.inj.prodMap r.inj⟩

/-- Push any object given also ⊥ at B. -/
def row (f : Hom A B) : DropSpec (A.prod B) B :=
  .ofSurj (f.coprod (.id B)) (Hom.surj_of_rightInverse (Hom.coprod_inr ..))

/-- Pull any object given also ⊤ at A. -/
def col (f : Hom A B) : DropSpec (A.prod B) A :=
  .ofInj ((Hom.id A).prod f) (Hom.inj_of_leftInverse (Hom.fst_prod ..))

theorem narrow [Arith M] (p : DropSpec A B) {ρ : ★ ℝ} (hρ : 0 ≤ ρ)
    (a : A.Narrow ρ) : B.Narrow ρ :=
  p.inj.narrow hρ (p.surj.narrow hρ a)

end DropSpec

namespace ValuedLattice
variable [Arith M] {ρ : ★ ℝ} {b : ValuedLattice ρ}

def residue (p : DropSpec A B) (x : b.Obj A) : b.Obj B := pull p.i (push p.q x)

lemma joint_residue (p : DropSpec A B) : Joint (residue (b := b) p) :=
  (joint_pull p.i).comp (joint_push p.q)

@[gcongr] lemma residue_mono (p : DropSpec A B) : Monotone (residue (b := b) p) :=
  (joint_residue p).mono

@[simp] lemma residue_bot (p : DropSpec A B) : residue (b := b) p ⊥ = ⊥ := by
  rw [residue,push_bot,pull_bot p.inj]

@[simp] lemma residue_top (p : DropSpec A B) : residue (b := b) p ⊤ = ⊤ := by
  rw [residue,push_top p.surj,pull_top]

lemma residue_prod (p : DropSpec A C) (r : DropSpec B D) (x : b.Obj A) (y : b.Obj B) :
    residue (p.prod r) (prod x y) = prod (residue p x) (residue r y) := by
  simp [residue,DropSpec.prod,push_prodMap,pull_prodMap]

@[simp] lemma residue_ofSurj (f : Hom A B) (h : f.Surj) (x : b.Obj A) :
    residue (.ofSurj f h) x = push f x := pull_id _

@[simp] lemma residue_ofInj (f : Hom B A) (h : f.Inj) (x : b.Obj A) :
    residue (.ofInj f h) x = pull f x := by simp [residue,DropSpec.ofInj]

lemma residue_row (f : Hom A B) (x : b.Obj A) (y : b.Obj B) :
    residue (.row f) (prod x y) = push f x ⊔ y := by simp [DropSpec.row,push_coprod]

lemma residue_col (f : Hom A B) (x : b.Obj A) (y : b.Obj B) :
    residue (.col f) (prod x y) = x ⊓ pull f y := by simp [DropSpec.col,pull_pair]

lemma residue_compose (p : DropSpec A B) (r : DropSpec B C) :
    ∃ t : DropSpec A C, ∀ {ρ : ★ ℝ} {b : ValuedLattice ρ} (x : b.Obj A),
      residue t x = residue r (residue p x) := by
  obtain ⟨P,f,g,s,i,sq⟩ := Hom.pushout p.inj r.surj
  refine ⟨⟨P,f.comp p.q,g.comp r.i,s.comp p.surj,i.comp r.inj⟩, ?_⟩
  intros
  simp only [residue,pull_comp,push_comp,beck sq]

end ValuedLattice

end OAI.AlgebraicGeometry.ZilberPink.Grid
