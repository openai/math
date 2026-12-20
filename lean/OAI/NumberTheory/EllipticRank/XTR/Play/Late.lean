module
public import OAI.NumberTheory.EllipticRank.XTR.Play.Pay
public import OAI.NumberTheory.EllipticRank.XTR.Play.Watch
public import OAI.NumberTheory.EllipticRank.XTR.Play.Dance

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C}
open Gain
namespace Deck

/-- Program deck ready for CLT (active exchangeability supplied separately):
variance stabilized in addition to tails, tiny mean and binary sums. -/
structure Late (d : Deck E) (f : Fuel) : Prop where
  plays : d.Plays
  melt : d.Melt
  mild (u s) : (d.X u s).Mild (dGoal G)
  tail (u s) : burn (d.X u s) clip ≺ₐ[dGoal G] 1
  mean (s) : d.M live s ≈ᵣ[jGoal G] 0
  vane : d.Vane live plus ≈ᵣ[aim G] f.constant E

theorem Band.inside {d : Deck E} (b : d.Band) :
    (Deck.slice b.slice).Vane spare plus ≈ᵣ[aim G] b.fuel.constant _ := by
  let S := b.slice.tray.lab
  let R : S.Ray := b.slice.tray.see (d.raw plus)
  have m : G.Mod (divisor.val*b.j - b.fuel.val) := by trop [b.narrow]
  change divisor.on R ≈ᵣ[aim G] b.fuel.constant S
  have dist : (divisor.on R).d2 (b.fuel.constant S) ≤
      G.res' (divisor.val*b.j - b.fuel.val) m ^ 2 := by
    unfold Fuel.constant; pilot S; intro w
    have h : (R w).Within b.i b.j := b.slice.within w
    stage (R w) (R w) [h]
    rintro x _ _ _ ⟨lo,hi⟩
    change (divisor.val*x - b.fuel.val)^2 ≤ _; xtrop only [b.center,lo,hi]
  rtrop only [dist,b.narrow]

variable {H : Scale} [Deep H] {μ : HX.Sig H} {B : HX H μ} {D : Lab B}
variable {e : Deck D} {L : ℝˢ}

theorem Band.sent {d : Deck E} (b : d.Band) (k : (Deck.slice b.slice).Expense e L)
    (m : accuracy.Mod L) :
    e.Vane spare plus ≈ᵣ[aim H] b.fuel.constant D := by
  have h : ((e.Vane spare plus).d2 (b.fuel.constant D)).val ≤ₐ[polish.v]
      L * (((Deck.slice b.slice).Vane spare plus).d2 (b.fuel.constant _)).val :=
    k.center _ _ _
  xrtrop only [h,b.inside,m]

theorem Expense.melt {d : Deck E} (k : d.Expense e L) (n : L ≼ₐ[δ] 1)
    (u : d.Melt) : e.Melt := by
  intro b v h
  have dist : ((e.run b v plus N).d2 (e.Y (marks b v N) plus)).val ≤ₐ[polish.v]
      L * ((d.run b v plus N).d2 (d.Y (marks b v N) plus)).val :=
    k.distance _ _ _
  xrtrop only [dist,n,u b v h]

variable {Ω : NSA.Obj.{0}} [HFinite Ω] [Testable Ω] [Nonempty Ω]
variable {V : C.Obj} {pos : 0 < V.dim}

/-- Establish Late given final Plays and Expense at moderate accuracy
cost from sliced deck. Variance stabilization via Band and pre-slice
Vane comparison; overall cost moderate at δ. -/
theorem First.late {d : Deck (room Ω pos)}
    (h : d.First) (p : d.Plays) (ev : d.Even)
    (b : d.Band) (k : (Deck.slice b.slice).Expense e L) (m : accuracy.Mod L)
    (q : e.Plays) : e.Late b.fuel := by
  let cost := L * b.slice.tray.share⁻¹.val
  have n : cost ≼ₐ[δ] 1 := by unfold cost; rtrop only [m,b.thick]
  have t : d.Expense e cost := (slice_expense b.slice).trans k
  refine ⟨q,t.melt n (h.melt p),?_,?_,?_,?_⟩
  · intro u s
    have : (e.X u s).energy.val ≤ₐ[polish.v] cost * (d.X u s).energy.val := t.power _ _
    xrtrop only [this,n,h.mild u s]
  · intro u s
    have : (burn (e.X u s) clip).val ≤ₐ[polish.v] cost * (burn (d.X u s) clip).val :=
      t.excess _ _ _
    xrtrop only [this,n,h.burn_clip u s]
  · intro s
    have : (e.M live s).energy.val ≤ₐ[polish.v] cost * (d.M live s).energy.val := t.power _ _
    rw [Ray.near_zero]; xrtrop only [this,n,Ray.near_zero.mp (h.mean p live s)]
  · refine Ray.Near.trans ?_ (b.sent k m)
    have : ((e.Vane live plus).d2 (e.Vane spare plus)).val ≤ₐ[polish.v]
        cost * ((d.Vane live plus).d2 (d.Vane spare plus)).val :=
      t.distance _ _ _
    xrtrop only [this,n,h.vane p ev live spare plus]

end Deck
end OAI.NumberTheory.RankCircuits.XTR.Player
