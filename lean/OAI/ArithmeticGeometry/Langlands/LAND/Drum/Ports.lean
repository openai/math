module

import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge
public import OAI.ArithmeticGeometry.Langlands.LAND.Drum.Path
public import OAI.ArithmeticGeometry.Langlands.LAND.CertificateAPI

/-! # Active and passive port bundles -/

@[expose] public section
noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology Classical

namespace OAI.ArithmeticGeometry.Langlands.LAND


open NumberTheory.Langlands.ArithmeticIntersections.Sep NumberTheory.Langlands.Tensor

namespace Drum

open NumberTheory.Langlands

variable {S I : Type} {n : ℕ}

/-- Slots passing a mask. -/
abbrev Port (A : Type) (P : I → Prop) := {i // P i} → A

/-- Join the two sets of ports. -/
def join (A : Type) (P : I → Prop) [DecidablePred P] :
    Port A P × Port A (fun i ↦ ¬P i) ≃ (I → A) :=
  (Equiv.piEquivPiSubtypeProd P (fun _ ↦ A)).symm

variable [Fintype I] (P : I → Prop) [DecidablePred P]

def wires (A : Type) (y : I → S) : Format S (Port A P) :=
  slots A (fun i ↦ y i.val)

lemma join_fit (A : Type) (y : I → S) (z : S) (hz : ∀ i, ¬P i → y i = z) :
    FitTape ((wires P A y).prod (.single z)) (slots A y) (join A P) := by
  apply FitTape.symm
    (e := (join A P).symm)
  intro s i j
  simp [wires, join, funext_iff]
  constructor
  · rintro ⟨h,h'⟩ k e
    by_cases p : P k
    · exact h k p e
    · exact h' ((e).trans (hz k p)) k p
  · intro h
    exact ⟨fun k _ ↦ h k, fun e k p ↦ h k ((e).trans (hz k p).symm)⟩

variable {F : Type} [Field F] [CharZero F]

local notation "U" => Port (Letter n) P
local notation "V" => Port (Letter n) (fun i ↦ ¬P i)
local notation "e" => join (Letter n) P

omit [CharZero F] in
lemma reduce_gate {m : MatIso (Word n I) (Word n I)}
    (hm : Local (fun i ↦ ¬P i) m) :
    ∃ N : Matrix V V F, ∀ a b,
      (m.mat a b : F) =
        if ((e).symm a).1 = ((e).symm b).1 then N ((e).symm a).2 ((e).symm b).2 else 0 := by
  let s : U := fun _ _ ↦ false
  refine ⟨Matrix.of fun i j ↦ m.mat (e (s,i)) (e (s,j)), fun a b ↦ ?_⟩
  obtain ⟨⟨r,a⟩,rfl⟩ := (e).surjective a
  obtain ⟨⟨t,b⟩,rfl⟩ := (e).surjective b
  simp only [Equiv.symm_apply_apply, Matrix.of_apply]
  have right (p : U) (q : V) : ∀ i (h : ¬P i), e (p,q) i = q ⟨i,h⟩ := fun i h ↦
    congrFun (congrArg Prod.snd ((e).symm_apply_apply (p,q))) ⟨i,h⟩
  have left (p : U) (q : V) : ∀ i (h : P i), e (p,q) i = p ⟨i,h⟩ := fun i h ↦
    congrFun (congrArg Prod.fst ((e).symm_apply_apply (p,q))) ⟨i,h⟩
  split
  · subst t
    congr 1
    refine hm.same _ _ _ _ ?_ ?_
    · intro i h; simp [right _ _ i h]
    · intro i h; simp [left _ _ i (not_not.mp h)]
  · rename_i h
    obtain ⟨⟨i,p⟩,hi⟩ := Function.ne_iff.mp h
    rw [hm.zero _ _ i (not_not.mpr p) (by rw [left _ _ i p,left _ _ i p]; exact hi), Rat.cast_zero]

variable [DecidableEq I]

lemma passive_free {m : MatIso (Word n I) (Word n I)}
    (hm : Local (fun i ↦ ¬P i) m) :
    ((cable F e).gate m).Free (cable F e) := by
  obtain ⟨N,hN⟩ := reduce_gate (F := F) P hm
  refine ⟨N,?_,fun _ _ _ ↦ le_refl 0⟩
  ext ⟨a,d⟩ c
  simp [Tri.gate, Tri.row, cable, Matrix.mul_apply]
  rw [hN,(e).symm_apply_apply]
  simp [← Equiv.symm_apply_eq, Prod.ext_iff]
  split <;> simp [*]


variable {D C : Type}

private def side (X : Tri F (Word n I) D C) (p : V × U × D × C) : F :=
  X.entries (e (p.2.1,p.1),p.2.2)

private lemma side_act {m : MatIso (Word n I) (Word n I)}
    (hm : Local (fun i ↦ ¬P i) m) (X : Tri F (Word n I) D C) :
    ∃ N : Matrix V V F, side P (X.gate m) = act N (side P X) := by
  obtain ⟨N,hN⟩ := reduce_gate (F := F) P hm
  refine ⟨N,?_⟩
  funext p
  simp [side, Tri.gate, Tri.entries, Tri.row, act, finsum_eq_sum_of_fintype]
  rw [← (e).sum_comp, Fintype.sum_prod_type]
  simp [hN, Finset.sum_ite_irrel]

lemma path_gate [Finite D] [Finite C] {g : Price S F} (law : g.ScoreLaw .trivial)
    (X : Tri F (Word n I) D C) {m : MatIso (Word n I) (Word n I)}
    (hm : Local (fun i ↦ ¬P i) m) (d : Format S D) (y : I → S)
    (z w : S) (hy : ∀ i, ¬P i → y i = w) :
    path g z (slots (Letter n) y) d (X.gate m) ≤ path g z (slots (Letter n) y) d X := by
  let fmt : Format S (V × U × D × C) :=
    (Format.single w).prod ((wires P (Letter n) y).prod (d.prod (.single z)))
  have loc (t : C → ℝ) : fmt.LocalSum (fun p ↦ t p.2.2.2) :=
    .site z fun _ _ h ↦ congrArg t ((Format.single_eqAt ..).mp h.2.2.2 rfl)
  have view (Y : Tri F (Word n I) D C) :
      g.score fmt (side P Y) (fun p ↦ Y.score p.2.2.2) =
        path g z (slots (Letter n) y) d Y := by
    refine score_eqv law (loc _) (path_local ..) (fun p ↦ (e (p.2.1,p.1),p.2.2)) ?_ ?_
      (fun _ ↦ rfl) (fun _ ↦ rfl)
    · rintro ⟨r,t⟩
      exact ⟨(((e).symm r).2,((e).symm r).1,t),by simp⟩
    · intro s i j
      rw [Format.prod_eqAt, join_fit P _ y w hy]
      simp [fmt]
      tauto
  obtain ⟨N,hN⟩ := side_act P hm X
  rw [← view, ← view, hN, ← add_zero (g.score fmt (side P X) _)]
  apply law.matrix_le rfl w _ _ _ _ (loc _)
  intro i j k _
  by_cases h : N j i = 0
  · simp [h]
  · rw [Tariff.charge_trivial h, zero_add, add_zero]
    exact le_rfl

end Drum

end OAI.ArithmeticGeometry.Langlands.LAND
