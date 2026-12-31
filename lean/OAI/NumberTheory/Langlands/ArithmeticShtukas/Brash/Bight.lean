module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Buoy

/-! Rowwise bounded cord and rowwise supported lines. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash

open scoped Ac
open Filter LatticeModifications Emission Diagonal Jewel Buoy Bench

variable {K : Ac.{0}} [Tensor K] {σ : SpoolData K} {S : Store.{0}}
  {s : Stage σ S} [QLinear s.D.C] [Wires.ExtensionKit.{0, 0}]
  {y : Yard s} {L : Lock y}
  {J : Type} {W : UFrame J} {H : J → Type} {Z : ∀ j, UFrame (H j)}

structure Bight (π : (W.bind Z).Reindex L.U) where
  spool : L.Wire
  bound j : ∃ c : ℝ, ∀ᶠ i in (Z j).f,
    s.D.bench.rank (spool.1 (π.piece j i)) ≤ c

abbrev pin (π : (W.bind Z).Reindex L.U) (P : K) : Bight π :=
  ⟨L.hilum P, fun j => ((row π j).hilum P).2⟩

variable {π : (W.bind Z).Reindex L.U}

abbrev Bight.tag (B : Bight π) (j : J) : (row π j).Wire :=
  ⟨_, B.bound j⟩

variable (A B : Bight π)
abbrev ThreadLine (j : J) := (row π j).Line (A.tag j) (B.tag j)

structure Knot where
  line : L.Line A.spool B.spool
  held j : ∀ᶠ i in (Z j).f,
    s.D.bench.s.Supports y.region (line.1 (π.piece j i))

theorem threadLine_nonempty (j : J) : Nonempty (ThreadLine A B j) :=
  ⟨⟨fun _ => 0, .of_forall fun _ => Stored.supports_zero ..⟩⟩

abbrev Knot.cross {A B : Bight π} (f : Knot A B) (j : J) :
    ThreadLine A B j :=
  ⟨_, f.held j⟩

theorem splice (bij : Function.Bijective π) (f : ∀ j, ThreadLine A B j) :
    ∃ k : Knot A B, k.cross = f := by
  let T i := s.D.bench.Arr (A.spool.1 i) (B.spool.1 i)
  obtain ⟨g,eq⟩ := ((Equiv.ofBijective _ bij).symm.piCongrLeft' T).surjective
    (fun p => (f p.1).1 p.2)
  have e (j i) : g (π.piece j i) = (f j).1 i := congrFun eq ⟨j,i⟩
  have held (j) : ∀ᶠ i in (Z j).f, s.D.bench.s.Supports y.region (g (π.piece j i)) := by
    filter_upwards [(f j).2] with i h; rw [e]; exact h
  exact ⟨⟨⟨g, π.eventually_iff.mp (W.eventually_bind.mpr (.of_forall held))⟩, held⟩,
    funext fun j => Subtype.ext (funext (e j))⟩

theorem knot_stamp {P : K} (q : Sirocco) (n : Knot (pin π P) (pin π P)) :
    (∀ᶠ j in W.f, Stamp q P (n.cross j)) → Stamp q P n.line := fun h =>
  π.eventually_iff.mp (W.eventually_bind.mpr h)

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Brash
