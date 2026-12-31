module

public import OAI.NumberTheory.Langlands.ED.Family
public import OAI.NumberTheory.Langlands.ED.Splitting
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AFExact

/-!
# Bundle kernel edge
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open ED
open scoped Ac
variable {R : Arith} {A B A' B' : R.B}
@[expose] public section

local instance (X : R.B) : IsBundle (R.obj X) := Bundle.isBundle X

def edge (f : Mor A B) : R.B := Bundle.of (R.obj.map f).ker.obj

def enter (f : Mor A B) : Mor (edge f) A := (R.obj.map f).ker.incl

structure Wing {K : R.B} (i : Mor K A) (f : Mor A B) : Prop where
  mono : (R.obj.map i).Monic
  exact : ExactA (R.obj.map i) (R.obj.map f)

lemma wing_enter (f : Mor A B) : Wing (enter f) f :=
  ⟨(R.obj.map f).ker.incl_monic, (R.obj.map f).exact_ker⟩

variable {K K' : R.B} {i : Mor K A} {j : Mor K' A'} {f : Mor A B} {g : Mor A' B'}

lemma Wing.zero (h : Wing i f) : i ≫ₐ f = 0 := h.exact.seq_eq_zero

lemma Wing.lift (h : Wing i f) (a : Mor A' A) (ha : a ≫ₐ f = 0) :
    ∃ x, x ≫ₐ i = a :=
  ⟨_,h.exact.lift_seq h.mono (R.obj.map a) ha⟩

lemma Wing.whisker (h : Wing i f) (X : R.B) : Wing (i ▷ₐ X) (f ▷ₐ X) :=
  ⟨(R.exact_right (R.obj X)).map_monic h.mono, (R.exact_right (R.obj X)).map_exact h.exact⟩

lemma Wing.equations (h : Wing i f) (hf : (R.obj.map f).Epic) :
    brank A = brank K + brank B ∧ bdeg A = bdeg K + bdeg B := by
  have s := ShortExactA.mk h.mono h.exact hf
  rw [← rk_obj,← rk_obj,← rk_obj]
  exact ⟨R.rk_exact s,R.deg_exact s⟩

lemma Wing.liftSq (h : Wing i f) (k : Wing j g)
    {a b} (he : f ≫ₐ b = a ≫ₐ g) : ∃ x, i ≫ₐ a = x ≫ₐ j := by
  obtain ⟨x,hx⟩ := k.lift (i ≫ₐ a) (by
    rw [Mor.seq_assoc,← he,← Mor.seq_assoc,h.zero,Mor.zero_seq])
  exact ⟨x,hx.symm⟩

lemma Wing.cancel (h : Wing i f) {x y : Mor A' K}
    (e : x ≫ₐ i = y ≫ₐ i) : x = y := by
  change R.obj.map x = R.obj.map y
  exact h.mono.cancel.mp e

lemma Wing.fits (h : Wing i f) (k : Wing j g)
    {a b} (e : ED.Fits a b f g) : ∃ w, ED.Fits w a i j := by
  obtain ⟨x,hx⟩ := h.liftSq k e.eq
  obtain ⟨y,hy⟩ := k.liftSq h e.symm.eq
  change j ≫ₐ a.inv = _ at hy
  refine ⟨⟨x,y,h.cancel ?_,k.cancel ?_⟩,hx⟩
  · rw [Mor.seq_assoc, ← hy, ← Mor.seq_assoc, ← hx,Mor.seq_assoc,a.hom_inv,
      Mor.seq_aid,Mor.aid_seq]
  · rw [Mor.seq_assoc, ← hx, ← Mor.seq_assoc, ← hy,Mor.seq_assoc,a.inv_hom,
      Mor.seq_aid,Mor.aid_seq]

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
