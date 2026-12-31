module
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner
public import OAI.NumberTheory.Langlands.Based

/-! Trimming the domain of collision data to be based; a step in
restricting collision geometry to the based arithmetic. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner

open scoped Ac
open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor] {N M : Ac.{0}} [Tensor N] [Tensor M]
  {U V : N} {m : TFun N M} {c : Corner R m}

theorem Atom.dress (a : c.Atom) :
    ∃ b : c.Atom, Based b.aux ∧ ∀ r, b.Z r = a.Z r := by
  refine ⟨{ a with aux := a.a.range.obj, a := a.a.range.incl },
    (Based.neutral (c.wire a.n)).of_mono a.a.range.incl_monic, fun r => ?_⟩
  dsimp only [Z]
  rw [bip.range_desc, Sb.range_incl, bip.range_desc]


theorem Roof.dress {g : Mor (m U) (m V)} (a : c.Roof g) :
    ∃ b : c.Roof g, Based b.P ∧ ∀ r, b.block r = a.block r := by
  let f := bip.lift a.den a.num
  let d := f.range.incl ≫ₐ bip.fst
  let n := f.range.incl ≫ₐ bip.snd
  have hd : f.factor ≫ₐ d = a.den := by simp [d, ← Mor.seq_assoc, f]
  have hn : f.factor ≫ₐ n = a.num := by simp [n, ← Mor.seq_assoc, f]
  have ep := R.exact.map_epic f.factor_epic
  have iso : (R.η.map f.factor ≫ₐ R.η.map d).IsIso := by
    rw [← AF.map_seq, hd]; exact a.isIso
  refine ⟨⟨_,d,n,iso.of_seq_right (iso.monic.of_seq.isIso ep),?_⟩,
          ((Based.neutral (c.wire U)).add (Based.neutral (c.wire V))).of_mono f.range.incl_monic,
          fun r => ?_⟩
  · unfold Bundle.Roof Bundle.mapIn
    apply ep.cancel.mp
    simp only [← Mor.seq_assoc, ← AF.map_seq, hd, hn]
    exact a.roof
  · dsimp only [block]
    rw [← f.factor_epic.range_seq, Mor.seq_sub, hn, ← Mor.seq_assoc, hd]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.RC.Corner
