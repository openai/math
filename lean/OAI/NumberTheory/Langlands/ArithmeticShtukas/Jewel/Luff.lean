module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Rod.Chord
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley.Lease

/-! # Lease and its exposed waxing cord -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel

open scoped Ac

open _root_.CategoryTheory Filter LatticeModifications DG Emission Supply PIT Cuisine Cache Cache.Freight

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {M : Type}
  {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
  {x : Years K S} {y : Years K T}
  {F G : Face} {m : S.Records} {n : T.Records}
  {h : Perch x U F G m} {h' : Perch y V F G n}

variable [GeneralizedBooleanAlgebra M]
  {c : Trolley h M} {c' : Trolley h' M} {v : h.seed} {p : h.tX.Packet}
  {v' : h'.seed} {p' : h'.tX.Packet}

structure Luff (c : Trolley h M) (v : h.seed) (p : h.tX.Packet) where
  hot : c.HotX v p
  row : Cache.Row M h.Y.Obj
  lease : c.LeaseY v p row

namespace Luff
open Rod

variable (l : Luff c v p)

abbrev land : Net U h.ey G m := ⟨_, l.lease.here⟩

abbrev core : Live U h.ey G m c.moon := live l.land

abbrev wax0 (h : Perch x U F G m) (v : h.seed) (p : h.tX.Packet) :=
  (x.machine m).value (Trolley.wx h v p)

abbrev wax : Cord U h.ey :=
  ⟨wax0 h v p, by
    obtain ⟨b, f⟩ := (cord l.land).2
    refine ⟨b, f.mono fun i hi => ?_⟩
    let X := (wax0 h v p) i
    let k := (x i).bench
    change k.rank (tUnit _ ⊗ₒ X) ≤ b at hi
    rw [k.rank_tensor, k.rank_unit, one_mul] at hi
    exact hi⟩

abbrev payload : Cord U h.ey := tUnit _ ⊗ₒ l.wax

abbrev tgt := l.row.tgt

abbrev arrow (μ : M) : Strum l.land l.tgt :=
  l.lease.iso.inv ≫ l.row.cash μ
end Luff
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel
