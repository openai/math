module
public import OAI.NumberTheory.BSD.RADCOM.EC.Unary.Sections
public import OAI.NumberTheory.BSD.RADCOM.EC.H.Defs

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM
open AG Module

variable {E : Curve} {F : Type} [Field F] [E.Smooth F]

namespace AG.Line.HasDiv

def hq (d : ℤ) (a : E.Point F) : ℕ → ℕ
  | 0 => h0 d a
  | 1 => h0 (-d) a
  | _ + 2 => 0

end AG.Line.HasDiv
open Line.HasDiv

class UnaryRR : Prop where
  table : ∀ {E : Curve} {F : Type} [Field F] [E.Smooth F]
    {L : Line (E.X F)} {d : ℤ} {a : E.Point F}, L.HasDiv d a →
    ∀ q, Module.Finite F (L.H q) ∧ finrank F (L.H q) = hq d a q

namespace AG.Line.HasDiv

variable [UnaryRR] {L : Line (E.X F)} {d : ℤ} {a : E.Point F} (h : L.HasDiv d a)
include h

lemma finite_H (q : ℕ) : Module.Finite F (L.H q) := (UnaryRR.table h q).1

lemma finrank_H (q : ℕ) : finrank F (L.H q) = hq d a q := (UnaryRR.table h q).2

lemma subsingleton_H_iff (q : ℕ) : Subsingleton (L.H q) ↔ hq d a q = 0 := by
  have := finite_H h q
  rw [← finrank_zero_iff (R := F), finrank_H h]

lemma acyclic (hd : 0 < d) : L.Acyclic
  | 0, e => (e rfl).elim
  | 1, _ => (subsingleton_H_iff h _).mpr (by
      simp [hq, h0, hd.ne', Int.toNat_of_nonpos (neg_nonpos.mpr hd.le)])
  | _ + 2, _ => (subsingleton_H_iff h _).mpr rfl

lemma finrank_H_pos (hd : 0 < d) : finrank F (L.H 0) = d.toNat := by
  simp [finrank_H h, hq, h0, hd.ne']

lemma concentrated_one (hd : d < 0) : L.Concentrated 1
  | 0, _ => (subsingleton_H_iff h _).mpr (by simp [hq, h0, hd.ne, Int.toNat_of_nonpos hd.le])
  | 1, e => (e rfl).elim
  | _ + 2, _ => (subsingleton_H_iff h _).mpr rfl

lemma finrank_H_neg (hd : d < 0) : finrank F (L.H 1) = (-d).toNat := by
  simp [finrank_H h, hq, h0, hd.ne]

lemma vanishes (hd : d = 0) (ha : a ≠ 0) : L.Vanishes := by
  intro q
  apply (subsingleton_H_iff h _).mpr
  match q with
  | 0 | 1 => simp [hq, h0, hd, ha]
  | _ + 2 => rfl

end AG.Line.HasDiv
end OAI.NumberTheory.BSD.RADCOM
