module

public import OAI.NumberTheory.EllipticRank.LEX.Deploy
public import OAI.NumberTheory.EllipticRank.LEX.Trampoline
public import OAI.NumberTheory.EllipticRank.LEX.Skim

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.LEX
open OAI.NumberTheory.RankCircuits
open DeskTheory DeskTheory.Proof
open Flow (Test Read Ctx)
open Filter
open scoped Topology NumberField

namespace Env
variable {E : Env}

namespace Trampoline
open Trace
variable {X Y F : Type} [AddCommGroup X] [AddCommGroup Y]
  {fuel : Station E.C F} {f : E.Seat fuel} {p : Station E.C X}
  {x : E.Ω → X} {y : E.Ω → Y} {yp : E.Seat p → E.Ω → Y}
  {m b cap loss ε : ℝ} {A : Exact E.Ω}

/-- Simultaneous pad move: upgrade x, and simultaneously upgrade the spectator
z and its translate. The second bid is an appropriate unit advance of z. -/
lemma joint (h : Trampoline f p x y yp m b cap loss ε) (z : E.Seat p)
    {τ : E.Trace} {u v}
    (l : τ.Bid none (A + tap x + tap f.sym m + tap y (1+b) + tap z.sym) u)
    (r : τ.Bid none (A.stamp 0 + tap x + tap f.sym + tap z.sym 1) v) :
    τ.Bid none
      (A + tap x 1 + tap f.sym m + tap z.sym 1 + tap (yp z) (2+b))
      (u + cap + ε + (v + ε)) := by
  have i := l.use (h.copy z _) (Test.tap_add (by skim) (by skim))
  have j := i.use (h.forward z _) (by skim)
  have left : τ.Bid none
      (A + tap (x + z.sym) 1 + tap f.sym m + tap z.sym + tap (yp z) (1+b))
      (u + cap + ε) :=
    j.down (Test.both (by skim) (Test.tap_of_sum y (by skim) (by skim)))

  have right := r.use (h.up z _) (by skim)
  let B := A.stamp 0 + tap x + tap f.sym + tap z.sym 1 +
    tap (yp z) 1 + tap (x + z.sym)
  have right' : τ.Bid none B (v + ε) :=
    right.down (Test.both le_rfl (Test.tap_add (by skim) (by skim; norm_num)))
  apply left.stitch right'
  refine Test.Stitch.down
    (T := A + tap f.sym m + tap z.sym 1 + tap (x + z.sym) 1 + tap (yp z) (2+b))
    (by skim <;> linarith only) ?_
  exact Test.both (Test.both (Test.both (Test.both (by skim)
    (Test.tap_of_add z.sym (by skim) (by skim))) (by skim)) (by skim)) (by skim)

lemma bounce (h : Trampoline f p x y yp m b cap loss ε) :
    Bounce f x y m b (loss + 3*ε) := by
  classical
  intro τ fresh A g
  let ρ := τ.enlarge {f.root}
  let M := A + tap x + tap f.sym m + tap y (1+b)
  have base : ρ.Good M := by
    refine (f.add_good g fresh m).tap ((h.xknown _).trans ?_) _
    exact .blind (by simp only [tap,Test.add_stamp,Test.exact_stamp]; skim)
  obtain ⟨z,out⟩ := Seat.exists_fresh p ρ.roots
  let σ := ρ.enlarge {z.root}
  let c := E.rate p
  let e := E.rate fuel

  -- Starting bid with free spectator.
  have startBid : σ.Bid none (M + tap z.sym) (ρ.p M) := by
    simpa [z.add_p base out] using (z.add_good base out 0).bid

  -- Bids used for advancing and retracting.
  have shift (d s) : σ.Bid none
      (A.stamp 0 + tap x + tap f.sym d + tap z.sym s)
      (d*e + s*c) := by
    have r := (z.add_good (f.add_good (g.stamp 0) fresh d) out s).bid
    rw [z.add_p _ out, f.add_p _ fresh,g.zero,zero_add] at r
    simpa [tap,e,c] using r
    · exact g.stamp 0
    · exact f.add_good (g.stamp 0) fresh d

  -- Joint move then retract.
  let T := tap z.sym + tap f.sym + tap (yp z) 1
  have finalBid : σ.Bid none ((A + tap x 1) + T)
      (ρ.p M + cap + 3*ε - m*e) := by
    have l := h.joint z startBid (shift 0 1)
    have r := (shift (-m) (-1)).use (h.down z _) (by skim)
    refine (l.stitch r ?_).mono (by linarith only)
    skim <;> linarith only

  -- The spectator and fuel together recover the extra charge by activation.
  have zv : z.root ∉ τ.roots ∧ f.root ≠ z.root := by
    simp [ρ] at out
    exact ⟨out.1,Ne.symm out.2⟩
  let s : Finset E.Root := {f.root,z.root}
  have d : Disjoint τ.roots s := by simp [s,fresh,zv.1]
  have σ_eq : σ = τ.enlarge s := by simp [σ,ρ,s, ← enlarge_union]
  have feet : (start s).Good (tap z.sym + tap f.sym) := by
    have a := f.add_good (z.good 0) (by simp [zv.2]) 0
    rw [start_enlarge, Finset.union_comm, Finset.singleton_union] at a
    exact a
  have r : (start s).Good T := feet.tap (h.pknown z _) _
  have act : cap ≤ (start s).p T + loss := by
    simpa [H,tap] using h.active z zv.2

  have l : τ.Good (A + tap x 1) :=
    g.transfer (.blind (by simp [tap])) (.blind (by simp [tap]))
  rw [σ_eq] at finalBid
  have price := finalBid.cold (l.enlarge r d)
  rw [l.enlarge_p r d] at price
  change _ + m*e ≤ ρ.p M + _
  linarith only [price,act]

end Trampoline
end Env
end OAI.NumberTheory.EllipticRank.LEX
