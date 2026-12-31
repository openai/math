module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo.Anchor
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.TravelKit.Travel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Thermo.Traverse

/-!
# Transporting raw Era payouts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain

set_option autoImplicit false
open LatticeModifications Supply PIT Emission Cache Cuisine Stereo Sweep Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J : Type} {U : UFrame I} {V : UFrame J}
  {A : Theme I} {B : Theme J}
  {c : Crew K A} {m : A.Records} {d : Crew K B} {n : B.Records}
variable {L : Type} {W : UFrame L} {H : L → Type} {R : ∀ i, UFrame (H i)}
  {π : (W.bind R).Reindex V}
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {t : Twin} {o : Thermo t}

namespace Thermo

variable {w : S.clock.Panel → ℝ}

namespace Motor

variable [TravelKit] (h : o.Motor S w)
include h

section
variable (c)
  {m' : A.Records}
  {g : Roll S c.years U m} {g' : Roll S c.years U m'}
  (src : o.Anchor c.years U c.p m g) (tgt : o.Anchor c.years U c.p m' g')
  (rise : ∀ j, 0 < j → Tide.RiseCross c.years t.face m m' (o.canal j).Wide (g j) (g' j))

include src tgt rise

omit [TravelKit] in
lemma elevate {τ : Task (Worth.Mask S)} (u : τ.Priced S) :
    o.Elevate c.p (fun _ => S.clock.totalDim) (g.bids w τ) (g'.bids w τ) τ where
  src := src.charter h u
  tgt := tgt.charter h u
  rate := rfl
  cross := by rw [strait_eq]; exact rise τ.a u.1.1
  switching := by rw [strait_eq]; exact (tgt.active τ.a u.1.1).switching

lemma incl
    (x : c.years.Incl U c.p (fun _ => S.clock.totalDim) t.fx m m' 1)
    (y : c.years.Incl U c.p (fun _ => S.clock.totalDim) t.fy m m' 1) :
    o.Highway S (.incl c U m m') (g.bids w) (g'.bids w) :=
  highway (PavingLaw.incl h.ready.x x) (PavingLaw.incl h.ready.y y)
    (HomeMover.incl h.ready.x x) (HomeMover.incl h.ready.y y)
    (fun _ u => (h.elevate c src tgt rise u).incl x y)

lemma back
    (x : Fast c U (fun _ => S.clock.totalDim) t.fx m m')
    (y : Fast c U (fun _ => S.clock.totalDim) t.fy m m') :
    o.Highway S (.back c U m m') (g'.bids w) (g.bids w) :=
  highway (PavingLaw.back h.ready.x x) (PavingLaw.back h.ready.y y)
    (HomeMover.back h.ready.x x) (HomeMover.back h.ready.y y)
    (fun _ u => (h.elevate c src tgt rise u).back x y)
end

variable (c d) in
lemma emit
    {g : Roll S c.years U m} {g' : Roll S d.years V n} {b : U.Branch V}
    (σ : Shift c.years b d.years)
    (src : o.Anchor c.years U c.p m g) (tgt : o.Anchor d.years V d.p n g')
    (adj : σ.Adjusts c.streets d.streets)
    (x : σ.Air c.p d.p (fun _ => S.clock.totalDim) t.fx m n 1)
    (y : σ.Air c.p d.p (fun _ => S.clock.totalDim) t.fy m n 1)
    (closed : ∀ᶠ i in U.f, ∀ r, ((σ.calendar.scope m n).foot i r).lens.Closed)
    (cross : ∀ j, 0 < j → ∀ plug : (σ.calendar.harbor t.face m n).Plugged,
      Tide.Cross plug (o.canal j).Wide (g j) (g' j)) :
    o.Highway S (.emit σ m n) (g.bids w) (g'.bids w) := by
  refine highway (PavingLaw.emit h.ready.x adj x) (PavingLaw.emit h.ready.y adj y)
    (HomeMover.emit h.ready.x adj x) (HomeMover.emit h.ready.y adj y) ?_
  intro τ u
  refine LiftOff.emit ⟨src.charter h u, tgt.charter h u, rfl, closed, ?_⟩ adj x y
  intro plug
  rw [strait_eq]
  exact cross τ.a u.1.1 plug

variable (d) in
lemma scan (π : (W.bind R).Reindex V)
    (q : ∀ i, Roll S (d.years.pull (π.piece i)) (R i) (n.pull (π.piece i)))
    {g : Roll S d.years V n}
    (src : o.Anchor d.years V d.p n g)
    (tgt : ∀ τ : Task (Worth.Mask S), τ.Priced S → ∀ᶠ i in W.f,
      o.Charter (d.p.pull (π.piece i)) (fun _ => S.clock.totalDim) ((q i).bids w τ) τ)
    (ci : W.CI) (bij : Function.Bijective π)
    (x : d.years.Choir π d.p (fun _ => S.clock.totalDim) t.fx n)
    (y : d.years.Choir π d.p (fun _ => S.clock.totalDim) t.fy n)
    (cross : ∀ j, 0 < j →
      Tide.SampleCross π d.years t.face n (Tide.Both W (o.canal j).Wide) (g j) (fun i => q i j))
    (fees : ∀ j, 0 < j → Fees π t.face (o.canal j).Wide (g j) (fun i => q i j)) :
    o.Passage S (.scan d π n) (g.bids w) (fun i => (q i).bids w) := by
  refine passage (PavingLaw.scan h.ready.x x) (PavingLaw.scan h.ready.y y)
    (HomeMover.scan h.ready.x x) (HomeMover.scan h.ready.y y) ?_
  intro τ u
  refine Cableway.land ⟨src.charter h u, tgt τ u, ?_, ?_, ?_⟩ ci bij
  · exact tendsto_const_nhds
  · rw [strait_eq]; exact cross τ.a u.1.1
  · rw [strait_eq]; exact fees τ.a u.1.1

end Motor

end Thermo

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain
