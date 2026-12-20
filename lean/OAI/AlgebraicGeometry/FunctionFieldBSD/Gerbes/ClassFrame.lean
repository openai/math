module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassMeasures
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.SubframeEuler
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Polarized
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundEval

/-! # Framing neutral classes -/

@[expose] public section

open CategoryTheory Filter OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme.TC

variable {X : Scheme.{0}} {A B C : X.TC} {L : X.Line}

/-- Dual generated with t twists. -/
structure Ready (A : X.TC) (L : X.Line) (t : ℤ) : Prop where
  neutral : A.Neutral
  gen : (A.sheaf.dual.twist (L ^ t)).Generated

lemma eventually_ready (pol : L.Polarized) :
    ∀ᶠ c in atTop, ∀ {A : X.TC} {b t}, A.Bound L b → b + c ≤ t → A.Ready L t := by
  obtain ⟨c,_,g⟩ := pol.regular_generated
  filter_upwards [eventually_ge_atTop c] with d hd A b t h le
  exact ⟨h.neutral,g h.bd.vb.dual.fp h.bd.regular_dual t (by omega)⟩

section

variable [IrreducibleSpace X]

/-- Subframe of A by r copies of B. -/
structure Subframe (A B : X.TC) (r : ℕ) : Prop where
  source : A.Neutral
  target : B.Neutral
  rank : A.rank = r * B.rank
  frame : A.sheaf.Subframe B.sheaf r

lemma Ready.subframe {t : ℤ} (ha : A.Ready L t) :
    A.Subframe (tag L t) A.rank :=
  ⟨ha.neutral,neutral_tag ..,by simp,
    (ha.gen.subframe ha.neutral.rank).of_equiv (.refl _) (sheafLine _).symm⟩

lemma Subframe.mul {r} (h : A.Subframe B r) (hc : C.Neutral) :
    (A * C).Subframe (B * C) r := by
  rw [mul_comm A C, mul_comm B C]
  exact ⟨hc.mul h.source, hc.mul h.target,
    by rw [map_mul,map_mul,h.rank,mul_left_comm],
    (h.frame.tensor_left C.sheaf).of_equiv
      (hc.mulSheaf h.source).symm (hc.mulSheaf h.target).symm⟩

end

variable {k : Type} [Field k] (π : X ⟶ Sp k) [IsProjective π] {r : ℕ}

lemma Subframe.h_top [IrreducibleSpace X]
    (s : A.Subframe B r) {d : ℕ} (hd : Order.krullDim X ≤ d) (hd' : 0 < d) :
    r * B.h π d ≤ A.h π d :=
  s.frame.h_top π s.source.vb s.target.vb hd hd'

lemma Subframe.euler_le [IsIntegral X]
    (s : A.Subframe B r) (hd : Order.krullDim X ≤ 1) :
    A.euler π ≤ r * B.euler π :=
  s.frame.euler_le π s.source.vb s.target.vb hd

end AlgebraicGeometry.Scheme.TC
