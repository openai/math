module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Panel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Air
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium.Stamp

/-!
# Seated panels

Basic eligibility: yes to use bare emission and yes to match the *canonical*
stamps. These are needed not only on each individual panel, but to compare
the joint frames.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium

open LatticeModifications Supply PIT Emission _root_.CategoryTheory DG Filter Galley
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {S : Store} {r : S.Routes}
variable {a o : Room K r}

namespace Link

variable (e : Link a o) (s : ℕ → ℕ)

structure Held (F : Face) : Prop where
  air : e.Air s F
  sync : e.Matches F

structure Seat (d : ℕ) (x : Panel) : Prop extends Held e s x.F where
  ready : x.Ready s d

structure Beside (d : ℕ) (x y : Panel) : Prop where
  xseat : Seat e s d x
  yseat : Seat e s d y
  ne : x.slot ≠ y.slot
  joint : e.Held s (x.twin y).face

variable {e s} {d : ℕ} {x y : Panel}

lemma Beside.twin (h : e.Beside s d x y) : (x.twin y).Good :=
  ⟨h.ne,h.xseat.ready.slots,h.yseat.ready.slots⟩

lemma Beside.slots (h : e.Beside s d x y) : Disjoint x.F.slots y.F.slots := by
  rw [h.xseat.ready.slots, h.yseat.ready.slots]
  simpa using h.ne

lemma Beside.flip (h : e.Beside s d x y) : e.Beside s d y x := by
  refine ⟨h.yseat, h.xseat, Ne.symm h.ne, ?_⟩
  rw [show (y.twin x).face = (x.twin y).face from Finset.union_comm ..]
  exact h.joint

end Link
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Podium
