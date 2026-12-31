module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Gain
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Resonance

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Till

/-! The concrete tape including a pair of split primes. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith Toric
open scoped Ac

variable {B : Base} [Venue B] {L : ℝ} {G : Type} [Fintype G] {Y : Yard B L} {s : Shirt Y G}
  {ι : Type} [Fintype ι]

structure Bobbin.Pod (b : Bobbin s ι) (p q : Nat.Primes) where
  d : s.Valid
  good : b.Good
  wire : Shirt.Spool Y b.base
  law : (b.stave d wire).Laws
  hp : p ∈ s.split
  hq : q ∈ s.split
  apart : p ≠ q

namespace Bobbin.Pod
variable {b : Bobbin s ι} {p q : Nat.Primes} (z : b.Pod p q)

@[implicit_reducible]
def tape : Cable B L := ⟨_,p,q,z.hp,z.hq,z.apart,z.law⟩

lemma inc {I K : Box L} (w) (l : K ≤ I) : z.tape.resG I K w = s.inc I K (b.base+w) :=
  z.good.stave_res z.d z.wire w l

lemma chords [ETape.DepthAPI] : z.tape.Chords := by
  intro I K k w hw
  rw [z.inc _ k,z.inc _ k]

  have l : b.base+0 ≤ b.base+w := add_le_add le_rfl hw
  have r I : z.tape.lft I 0 w = _ := z.good.stave_rad z.d z.wire q I hw
  rw [r,r]
  conv_lhs => rw [← Mor.aid_seq (s.inc _ _ _), ←z.d.erase_grow q K l, Mor.seq_assoc (s.erase ..),
    ← z.d.grow_inc q k l]
  rw [Mor.seq_assoc,Mor.seq_assoc,z.d.grow_erase,Mor.seq_aid]

lemma make [Nonempty G] [ETape.StructureAPI] [ETape.DepthAPI]
    [SectorTwist] [Grouping B.R]
    (d : s.Valid) (pulse : Pulse s.split s.g)
    (hp : p ∈ s.split) (hq : q ∈ s.split) (apart : p ≠ q)
    (g : b.Good) : Nonempty (b.Pod p q) := by
  obtain ⟨w,h⟩ := g.toInsert.spool g.nn
  exact ⟨d,g,w,g.reed_laws d h pulse,hp,hq,apart⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Bobbin.Pod
