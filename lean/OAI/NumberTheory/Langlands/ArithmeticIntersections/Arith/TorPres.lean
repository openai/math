module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
public import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.WeakPullback
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Bundle presentations of torsion objects
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

structure TorPres (X : R.C) where
  A : R.Bundle
  B : R.Bundle
  i : Mor A.obj B.obj
  p : Mor B.obj X
  short : ShortExactA i p
  isTorsion : IsTorsion X

namespace TorPres

variable {X Y Z : R.C}

def ofEpic [h : IsTorsion X] (B : R.Bundle) (p : Mor B.obj X) (hp : p.Epic) :
    TorPres X :=
  ⟨.of p.ker.obj, B, p.ker.incl, p, ⟨p.ker.incl_monic, p.exact_ker, hp⟩, h⟩

instance [IsTorsion X] : Nonempty (TorPres X) := by
  obtain ⟨B, p, hb, hp⟩ := R.cover' X
  have : IsBundle B := ⟨hb⟩
  exact ⟨ofEpic (.of B) p hp⟩

def chosen (X : R.C) [IsTorsion X] : TorPres X := Classical.ofNonempty

variable (P : TorPres X) (Q : TorPres Y)

theorem zero : P.i ≫ₐ P.p = 0 := P.short.exact.seq_eq_zero

/-- A morphism of presentations. -/
structure Comm (a : Mor P.A.obj Q.A.obj) (b : Mor P.B.obj Q.B.obj)
    (f : Mor X Y) : Prop where
  left : P.i ≫ₐ b = a ≫ₐ Q.i
  right : P.p ≫ₐ f = b ≫ₐ Q.p

theorem comm_id : P.Comm P (aid _) (aid _) (aid _) := ⟨by simp, by simp⟩

theorem exists_comm {b : Mor P.B.obj Q.B.obj} {f : Mor X Y}
    (h : P.p ≫ₐ f = b ≫ₐ Q.p) : ∃ a, P.Comm Q a b f :=
  ⟨_, (Q.short.exact.lift_seq Q.short.monic (P.i ≫ₐ b)
    (by rw [Mor.seq_assoc, ← h, ← Mor.seq_assoc, P.zero, Mor.zero_seq])).symm, h⟩

/-- Refine source presentation (by an epic) to lift a map. -/
theorem refine (f : Mor X Y) :
    ∃ S : TorPres X, ∃ a b c d, S.Comm P a b (aid X) ∧ S.Comm Q c d f ∧ b.Epic := by
  obtain ⟨W, u, v, e, g⟩ := (P.p ≫ₐ f).exists_weakPull Q.p
  have hu : u.Epic := by rw [Mor.epic_iff_range, g, Mor.epic_iff_range.mp Q.short.epic, Mor.pull_top]
  obtain ⟨B, t, hb, ht⟩ := R.cover' W
  have : IsBundle B := ⟨hb⟩
  have := P.isTorsion
  let S := ofEpic (.of B) _ ((ht.seq hu).seq P.short.epic)
  have e' : S.p = (t ≫ₐ u) ≫ₐ P.p := rfl
  obtain ⟨a, ha⟩ := S.exists_comm P (f := aid X) ((Mor.seq_aid S.p).trans e')
  obtain ⟨c, hc⟩ := S.exists_comm Q (f := f) (b := t ≫ₐ v)
    (by
      change (((t ≫ₐ u) ≫ₐ P.p) ≫ₐ f) = (t ≫ₐ v) ≫ₐ Q.p
      rw [Mor.seq_assoc, Mor.seq_assoc, e, Mor.seq_assoc])
  exact ⟨S, _, _, _, _, ha, hc, ht.seq hu⟩

variable {P Q} {a : Mor P.A.obj Q.A.obj} {b : Mor P.B.obj Q.B.obj} {f : Mor X Y}

theorem Comm.seq (h : P.Comm Q a b f) {T : TorPres Z} {a' b' g}
    (h' : Q.Comm T a' b' g) : P.Comm T (a ≫ₐ a') (b ≫ₐ b') (f ≫ₐ g) :=
  ⟨by rw [← Mor.seq_assoc, h.left, Mor.seq_assoc, h'.left, Mor.seq_assoc],
   by rw [← Mor.seq_assoc, h.right, Mor.seq_assoc, h'.right, Mor.seq_assoc]⟩

theorem Comm.add (h : P.Comm Q a b f) {a' b' f'}
    (h' : P.Comm Q a' b' f') : P.Comm Q (a + a') (b + b') (f + f') :=
  ⟨by rw [Mor.seq_add, Mor.add_seq, h.left, h'.left],
   by rw [Mor.seq_add, Mor.add_seq, h.right, h'.right]⟩

/-- Lifts of a common arrow differ by homotopy. -/
theorem Comm.diff (h : P.Comm Q a b f) {a' b'} (h' : P.Comm Q a' b' f) :
    ∃ g : Mor P.B.obj Q.A.obj, a - a' = P.i ≫ₐ g := by
  have e : (b - b') ≫ₐ Q.p = 0 := by rw [Mor.sub_seq, ← h.right, ← h'.right, sub_self]
  refine ⟨Q.short.exact.lift Q.short.monic _ e, Q.short.monic.cancel.mp ?_⟩
  rw [Mor.seq_assoc, ExactA.lift_seq, Mor.seq_sub, Mor.sub_seq, h.left, h'.left]

-- Epicity of left arrow at vertical refinement
theorem Comm.epic_left (h : P.Comm Q a b f) (hf : f.Monic) (hb : b.Epic) : a.Epic := by
  intro y
  obtain ⟨x, hx⟩ := hb (Q.i y)
  have hz : P.p x = 0 := by
    apply hf.eq_zero.mp
    rw [← Mor.seq_apply, h.right, Mor.seq_apply, hx, Q.short.exact.apply_eq_zero]
  obtain ⟨z, rfl⟩ := P.short.exact.exists_of_eq_zero hz
  exact ⟨z, Q.short.monic (by rw [← Mor.seq_apply, ← h.left, Mor.seq_apply, hx])⟩

theorem Comm.ker_lift (h : P.Comm Q a b f) (hf : f.Monic) :
    ∃ k : Mor b.ker.obj P.A.obj, k ≫ₐ P.i = b.ker.incl ∧ k ≫ₐ a = 0 := by
  have hz : b.ker.incl ≫ₐ P.p = 0 := by
    apply hf.cancel.mp
    rw [Mor.seq_assoc, h.right, ← Mor.seq_assoc, Mor.ker_incl_seq, Mor.zero_seq, Mor.zero_seq]
  refine ⟨_, P.short.exact.lift_seq P.short.monic _ hz, Q.short.monic.cancel.mp ?_⟩
  rw [Mor.seq_assoc, ← h.left, ← Mor.seq_assoc, ExactA.lift_seq, Mor.ker_incl_seq, Mor.zero_seq]

/-- Values unchanged on vertical maps don't depend on the presentation. -/
theorem constant {α : Sort*} (u : TorPres X → α)
    (h : ∀ (P Q : TorPres X), ∀ a b, P.Comm Q a b (aid X) → u P = u Q)
    (P Q : TorPres X) : u P = u Q := by
  obtain ⟨_, _, _, _, _, h₁, h₂, _⟩ := P.refine Q (aid X)
  exact (h _ _ _ _ h₁).symm.trans (h _ _ _ _ h₂)

/-- A claim about an arrow may be proved by lifting to presentations. -/
@[elab_as_elim] theorem lift_induction [IsTorsion X] [IsTorsion Y]
    {motive : Mor X Y → Prop}
    (step : ∀ (P : TorPres X) (Q : TorPres Y), ∀ a b f, P.Comm Q a b f → motive f)
    (f : Mor X Y) : motive f := by
  obtain ⟨_, _, _, _, _, _, h, _⟩ := (chosen X).refine (chosen Y) f
  exact step _ _ _ _ _ h

end TorPres

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
