module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Latch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Ruby
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Chi
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacitySb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Owes.LatchOwes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LatchCapacity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.OwesBound
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.KoszulUpper
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Debt estimate for the Koszul kernel at a fixed focus
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Arith Filter
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {l : t.Label G}

variable [R.Coherent]

variable {p q : Nat.Primes} {u v z : ℝ}
    {X Y : R.C} {S T : Sb X} {g : Mor S.obj Y}
    {D : Sb (bip ((t.T u).obj ⊗ₒ X) ((t.T v).obj ⊗ₒ X))}

theorem Red.pair_estimate {f : Profile G}
    (hp : l.Red p u z f) (hq : l.Red q v z f)
    (cp : (P.place p).Coprime (P.place q))
    {d : ℝ} (hd : 0 ≤ d)
    (van : (P.place q).VanishesTo (l.ruby q v z f) d)
    (wt : (P.place q).weight = 1)
    (hg : S.incl.push g.ker = T) (hn : NeutralObj D.obj)
    {ν ε : ℝ} (hν : 0 ≤ ν)
    (h1 : R.Owes ν (bip.fst.push D) (l.source.cage u f S) ε)
    (h2 : R.Owes ν (bip.snd.push D) (l.source.cage v f S) ε)
    (h3 : R.Owes ν ((deltaPair (t.radT p u z) (t.radT q v z) X).push D)
      (l.source.cage z f T) ε)
    (k1 : R.capacity ν (l.source.slotProj u f ▷ₐ X).ker.obj = 0)
    (k2 : R.capacity ν (l.source.slotProj v f ▷ₐ X).ker.obj = 0) :
    ν * R.rk D.obj ≤ R.capacity (ν - d) ((l.source.slot u f).obj ⊗ₒ Y) +
      (R.capacity ν ((l.source.slot u f).obj ⊗ₒ T.obj) +
       R.capacity ν ((l.source.slot v f).obj ⊗ₒ T.obj)) + (ε + ε + ε) := by
  let m := bip.map (l.source.slotProj u f ▷ₐ X) (l.source.slotProj v f ▷ₐ X)
  have k0 : R.capacity ν m.ker.obj = 0 := by
    rw [bip.ker_map, R.capacity_prod, k1, k2, add_zero]
  have h : R.Owes ν D
      (m.pull (deltaLatch (l.ruby p u z f) (l.ruby q v z f) S T)) (ε + ε + ε) := by
    rw [deltaLatch, pull_latch (deltaPair_via hp.eval hq.eval X),
      ← l.source.cage_slotProj, ← l.source.cage_slotProj, ← l.source.cage_slotProj]
    exact h1.latch h2 h3 hν hn
  obtain ⟨O,hO,a,b,s⟩ := hp.sharp.exists_koszul hq.sharp cp
  have hu := hp.sharp.koszul_upper hq.sharp cp hd van s ν Y
  rw [wt, one_mul] at hu
  rw [← hn.chi]
  exact (h.bound k0).trans (add_le_add
    ((R.capacity_deltaLatch_le ν s hg).trans (add_le_add hu le_rfl)) le_rfl)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label
