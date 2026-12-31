module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Dial.Access
public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.TwistAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Dial.Mix.Window.Allotted
import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Pulse.Pop

/-! Simultaneous comparison. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith FundamentalCurve.Toric Cable Filter
open scoped Dial
variable {B : Base} [B.Valid] [Venue B] {L : ℝ} {G : Type} [Fintype G] [Nonempty G]
  {Y : Yard B L} {σ : Shirt Y G}

public theorem broadcast [B.Regular] [GroupingKit B.R]
    [ETape.DepthAPI] [ETape.StructureAPI] [ETape.RankAPI]
    [SectorTwist] [PNT.DiscBound] [TwistAPI]
    (H : Axes B.R) (law : ∀ w, 0 ≤ w → (H w).Law)
    (loc : ∀ w, HB.Local B (H w))
    (d : σ.Valid) (pulse : Pulse σ.split σ.g) :
    Beacon H σ.ray σ.split := by
  have gp : 0 < σ.g := Nat.cast_pos.mpr Nat.card_pos
  let l := min L 1
  have lp : 0 < l := lt_min (Y.valid 1).pos zero_lt_one
  intro M
  have big (M : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, M ≤ p.val :=
    ((Set.finite_Iio M).preimage Subtype.val_injective.injOn).subset
      (fun x h => show x.val < M from lt_of_not_ge h)
  obtain ⟨p,hp,Mp⟩ := ((pulse.often gp).and_eventually (big (max M 5))).exists
  obtain ⟨q,hq,n⟩ := ((pulse.often gp).and_eventually (eventually_cofinite_ne p)).exists
  refine ⟨p,hp,(le_max_left ..).trans Mp,Dial.floor σ p q l,?_⟩
  intro s ok u cen D good lo hi lo_pos span

  let m : Dial.Mix σ p q s := ⟨ok,gp,l,lp,min_le_left ..,min_le_right ..,u⟩
  obtain ⟨w⟩ := Dial.Mix.Window.make m lo_pos span
  obtain ⟨b,g,-,fit,mesh⟩ := Bobbin.get d (Fin.valEmbedding (n:=s.d))
    (fun i => (cen i : ℝ)) w.mp
  obtain ⟨z⟩ := Bobbin.Pod.make d pulse hp hq n.symm g
  let P : Program s B G := ⟨H s.A,σ.ray,cen,D,lo,hi,ok,good,lo_pos,span⟩
  have o := law _ P.apos.le
  have f : P.Proper p :=
    ⟨o,loc _,TwistAPI.translation o d.ray,by omega,d.away hp⟩
  refine ⟨(w.t.desk z).booth,(w.t.desk z).laws,?_⟩
  intro c l r E e F a bound _
  let v : Scene P := ⟨c,l,r,E,e,F,a,bound⟩
  have h : Nonempty (w.t.Offer σ p q b.mesh s P.hi (w.t.ratio*v.c)) := by
    rw [mesh]; exact w.offer l r
  exact w.t.success z f v rfl fit h.some

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
