module

public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Standard
public import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Lantern.Unwind

/-!
# Catalyst cargo

Identify pop paths with the matrix-style formula. Relate
kindled pairs to standard rack generators, and conversely
use rack epicity for pop paths.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
open Scale Studio Twist

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {I : Batch}

open _root_.OAI.NumberTheory.Langlands.BlochKato.TP.CX.Path Fabric Fabric.Op

variable {x y : ℕ} {b : Trip I G x y} {K : Set (HD I G)} {d : HD I G}
variable {D ι : Type} [Fintype ι]

section
variable {R : Type} [Ring R] {F : Fabric R (HD I G)}

abbrev charge (r : Roll F (D × ι)) (b : Trip I G x y) :=
  Rotor.gCount (r.move x y b.line b.fee)

omit [Fintype ι] in
private theorem give_charge (r : Roll F (D × ι)) :
    b.raw r (b.add K) = mcut (charge r b) (layer b.flag K) := by
  rw [Trip.raw, b.arr_eq _ (b.added F K)]
  rfl

theorem pop_cargo (r : Roll F (D × ι)) (c : b.Clear F K)
    (v : ι → (F.slot (b.add K) (d-b.fee+b.flag)).H d1) :
    Lands (b.pop r K d1) v (mpop (charge r b) K d d2 v) := by
  rw [Trip.pop, Trip.give, give_charge]
  refine ⟨_, (mat_runs _ _ (bill ..)).seq ((drop_exact c rfl d1).pow _), ?_⟩
  exact (funext (mpop_mh (charge r b) K d d2 v)).symm

end

variable {E : Point} {U P X : Hull E I G} {l : Lantern U P X D ι}
variable {v : l.V K d d2}

theorem cargo
    (c : l.Kindled b (d-b.fee+b.flag) v)
    (h : b.Clear P.F K) (k : b.Clear X.F K) :
    ∃ z : ι → U.co (b.add K) (d-b.fee+b.flag) d1,
      mpop (charge l.gP.r b) K d d2 (l.dock.pH _ _ d1 ∘ z) = v.1 ∧
      mpop (charge l.gX.r b) K d d2 (l.dock.xH _ _ d1 ∘ z) = v.2 := by
  obtain ⟨vp,vx,pair,p,q⟩ := c.pair
  choose z ez ez' using pair
  have ep : l.dock.pH _ _ d1 ∘ z = vp := funext ez
  have ex : l.dock.xH _ _ d1 ∘ z = vx := funext ez'
  rw [← ep] at p
  rw [← ex] at q
  exact ⟨z, (pop_cargo _ h _).uniq p, (pop_cargo _ k _).uniq q⟩

omit [Fintype ι] in
/-- Trace preserves locked input. -/
theorem cash_τ (s : Spread I.all K) (a : Laid I.all d)
    (lock : Locks (l.clip K d2) v) :
    (P.τH K d d2 ∘ v.1, X.τH K d d2 ∘ v.2) = v := by
  apply Prod.ext
  · funext j
    exact P.spin.act_τ_of_mem (s.of_all _) (a.of_all _)
      ((P.lock_iff _).mp ((locks_zip.mp lock).1.coeff j))
  · funext j
    exact X.spin.act_τ_of_mem (s.of_all _) (a.of_all _)
      ((X.lock_iff _).mp ((locks_zip.mp lock).2.coeff j))

abbrev hold (p : Panel G) (S : Finset (Place ℚ)) (π : I.Blocks)
    (l : Lantern U P X D ι) (x y : ℕ) :=
  standard p S π l.dock l.gP.r l.gX.r x y

variable {p : Panel G} {S : Finset (Place ℚ)} {π : I.Blocks}
local notation "rk" => hold p S π l x y

private theorem take_tau {J : Type} {a r : HD I G}
    (g : Matrix J ι (P.F.Op P.F {a} r)) (w) :
    P.take g K d d2 w = P.τH K d d2 ∘ mpop g K d d2 w :=
  rfl

private theorem cash_map (A : HS I G) (allowed : (rk).allowed A)
    (z : (rk).seed U A K d d2) :
    (P.τH K d d2 ∘ mpop ((rk).gmP A) K d d2 (l.dock.pH _ _ _ ∘ z),
     X.τH K d d2 ∘ mpop ((rk).gmX A) K d d2 (l.dock.xH _ _ _ ∘ z)) ∈ (rk).gamma K d d2 := by
  rw [← take_tau, ← take_tau]
  exact (rk).lift allowed z

theorem cash
    (c : l.Kindled b (d-b.fee+b.flag) v)
    (allowed : Pencil π p.P b.line)
    (fare : b.fee = mark x (HP.stamp S HB.cubeFee))
    (h : b.Clear P.F K) (k : b.Clear X.F K)
    (s : Spread I.all K) (a : Laid I.all d) :
    v ∈ (rk).gamma K d d2 := by
  obtain ⟨_,price⟩ := b
  change price = _ at fare
  subst price
  obtain ⟨z,ep,ex⟩ := cargo c h k
  rw [← cash_τ s a c.lock, ← ep, ← ex]
  exact cash_map _ allowed z

theorem via_cargo (epic : (rk).Epic b.line K d d2)
    (fare : b.fee = mark x (HP.stamp S HB.cubeFee))
    (h : b.Clear X.F K) (w : l.A X K d d2) (lock : Locks (l.spot X K d2) w) :
    ∃ y : ι → X.co (b.add K) (d-b.fee+b.flag) d1,
      Lands (b.pop l.gX.r K d1) y w := by
  obtain ⟨_,price⟩ := b
  change price = _ at fare
  subst price
  obtain ⟨y,eq⟩ := epic w (fun a => (X.lock_iff _).mp (lock.coeff a))
  rw [← eq]
  exact ⟨y,pop_cargo _ h y⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.CX.Beacon
