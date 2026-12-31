module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Dial.Offer
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Dial.AccentAngle
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Cable.Show.Reverb

/-! Practical comparison bound at any feasible parameters. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith ArithmeticIntersections.Toric FundamentalCurve.Toric Cable
open scoped Ac
variable {B : Base} [Venue B] {L : ℝ} {G : Type} [Fintype G] {Y : Yard B L} {σ : Shirt Y G}
  {s : Spin} {P : Program s B G} {p q : Nat.Primes}
  {b : Bobbin σ (Fin s.d)} (t : Dial) (z : b.Pod p q)
  {I : Box L}

namespace Dial
open MDS
variable [ETape.StructureAPI] [ETape.DepthAPI] [B.Regular] [GroupingKit B.R] (f : P.Proper p)
    (v : Scene P)

variable [Nonempty G] [SectorTwist] [PNT.DiscBound]

include f
lemma success (ray : σ.ray = P.S)
    (fit : b.center = fun i => (P.cen i : ℝ))
    (a : Offer t σ p q b.mesh s P.hi (t.ratio*v.c)) :
    Toric.Bill P.H P.S p P.cen P.D (t.desk z).booth v.c v.E v.F ≤ 1/s.u := by
  let r := t.program z f
  let R := r.trio v
  have mass : z.tape.mass a.I = r.mass v := a.mass
  obtain ⟨e,he,out⟩ := z.outlay f ray fit a.next a.xp a.sx a.tiny a.span
  have staff := (z.staff a.rows).amp R.range.alive
  let j := Tax.tight a.I
  apply le_trans (r.admission v (κ:=a.rows.index) (capital:=σ.quote a.I s.d s.A a.x 3 b.mesh)
    (budget:=a.budget) _ mass)
  · rw [←mass]; exact a.limit
  refine ⟨r.fitting v,z.chords.amp _,t.step_pos,P.time,a.n,?_,_,staff.sub,staff.mass,
    a.safe,staff.plumb,staff.split,_,r.warrant v a.rows out,fun i => ?_⟩
  · exact lt_of_lt_of_eq a.last a.finish.symm

  have g := t.sweep z f v (j.zoom (a.rows.sub i)) a.bz a.pace a.thin a.price
    (a.slack.trans_lt he.1) a.step a.fat
  rw [show a.n*r.desk.d = _ from a.finish]
  exact g.price (fun _ l => P.small _ (l.trans (he.2.trans a.tiny))) a.wp
    (fun _ => by rw [f.width]; exact a.wide) a.nz a.excess a.ez (a.pay i) (a.total i)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Dial
