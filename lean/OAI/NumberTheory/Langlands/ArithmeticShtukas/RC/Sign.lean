module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Probe
public import OAI.NumberTheory.Langlands.Law.InkAPI
import OAI.NumberTheory.Langlands.AcBasic
import Mathlib.Data.Fintype.BigOperators

/-! # Probe stamps as word signatures -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC

open scoped Ac
open Law

variable {N I L K H : Ac.{0}} [Tensor N] [Tensor I] [Tensor L] [Tensor K]

/-- Signature: Ink certificate with word coefficients and a wire idempotent. -/
structure Sign (i : TFun N I) (l : TFun N L) (ι : Type) where
  Y : N
  b : Option ι → Word i l Y Y
  e : Mor Y Y
  idem : e ≫ₐ e = e

variable {i : TFun N I} {l : TFun N L} {ι κ : Type}

def Sign.ink (c : Sign i l ι) (r : Arena i l K) : Ink ι (r.wire c.Y) where
  b a := r.sub.eval (c.b a)
  e := r.wire.map c.e
  idem := by rw [← r.wire.map_seq,c.idem]

namespace Probe

variable (q : Probe i l ι)

def paddedWord : Option (Dots ι κ) → Word i l q.Y q.Y
  | some (.inl a) => q.word a
  | _ => .wire 0

def plateWord (t : κ) (a : Option (Dots ι κ)) : Word i l (quad q.Y) (quad q.Y) :=
  .add (.seq (.wire bip.fst) (.seq (q.paddedWord a) (.wire bip.inl))) (.wire (dummy q.Y t a))

def stamp (s : Stamp q.Y) (t : κ) : Sign i l (Dots ι κ) where
  Y := s.Z
  b a := (q.plateWord t a).whisker s.C
  e := s.e
  idem := s.idem

variable (r : Arena i l K)

def coeff : Option ι → Mor (r.wire q.Y) (r.wire q.Y)
  | none => 0
  | some a => r.sub.eval (q.word a)

private theorem eval_pad (a : Option (Dots ι κ)) :
    r.sub.eval (q.paddedWord a) = padded (q.coeff r) a := by
  rcases a with _|(_|_)
  · exact (r.eval_wire _).trans (r.wire.map_zero ..)
  · rfl
  · exact (r.eval_wire _).trans (r.wire.map_zero ..)

private theorem eval_plate (t : κ) (a : Option (Dots ι κ)) :
    r.sub.eval (q.plateWord t a) = plate r.wire (q.coeff r) t a := by
  simp only [plateWord,Subst.eval_add,Subst.eval_seq,Arena.eval_wire,eval_pad,plate]

theorem ink_stamp (s : Stamp q.Y) (t : κ) :
    (q.stamp s t).ink r = s.ink r.wire (q.coeff r) t := by
  unfold Sign.ink Stamp.ink
  congr 1
  funext a
  rw [← eval_plate,← r.eval_whisker,IsoA.inv_hom_seq]
  rfl

theorem eval_coeff [Fintype ι] (S : BiAF H K H) {X : H} (x : ι → Mor X X) :
    Ink.eval S x (q.coeff r) = Fmt.pair S ⟨X,X,x⟩ (q.fmt r) := by
  have e : S.map (Ink.adjoin x none) (q.coeff r none) = 0 := (S.left X).map_zero ..
  rw [Ink.eval,Fintype.sum_option,e,zero_add]
  rfl

end Probe

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC
