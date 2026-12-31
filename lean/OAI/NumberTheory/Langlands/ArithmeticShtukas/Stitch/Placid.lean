module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Ticketing
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Tied.Breeze
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Smooth
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Clutch

/-!
# Cheaping pilots, controlling drift
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch

set_option autoImplicit false

open DG _root_.CategoryTheory
open LatticeModifications Cache Sweep Detect Mountain Bill Replay
open Filter _root_.Topology MeasureTheory UpperHalfPlane

variable {W : Type} {X Y : Cast}

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
  {L : Sweep.Grid}

variable [NormedAddCommGroup W] [NormedSpace ℝ W]

variable [Probe.PricingAPI]
  {i : Poster W L.d X} {j : Poster W L.d Y}
  {K : Set W} {b : Booth W (Jordan μ) Y.base.toDial}
  {p : Bridge X.base.toDial b.cache}
  {n : ℕ} {Ω : Jordan μ}

/-- The scale bill. -/
abbrev Pilot.radius (d : Pilot L i j K b p n Ω) :=
  thresholdCost b.badge.meter d.a d.offset

lemma radius_cheap {c : ℝ} (hc : 0 < c) (ok : b.badge.meter.OK) :
    ∃ δ > 0, ∀ {n Ω} (d : Pilot L i j K b p n Ω),
      d.Tiny δ → d.radius ≤ c := by
  let r := b.badge.meter.R
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one ok.2
  refine ⟨(c/r)/2,by positivity,fun d h => ?_⟩
  unfold Pilot.radius thresholdCost
  rw [abs_of_nonneg d.nonneg, mul_comm]
  exact (le_div_iff₀ hr).mp (by linarith [h.1,h.2.1])

namespace Pilot

variable (d : Pilot L i j K b p n Ω) {ε : ℝ}

structure Placid (d : Pilot L i j K b p n Ω) (ε : ℝ) : Prop where
  stage (k : ℕ) (v) :
    Drift (X.H.P (L.gap k)) (Y.H.P (L.gap k)) 1 ε v (d.D.stage.S.obj v)
  cost (k : ℕ) (v) :
    Drift (X.H.P (L.gap k)) (X.H.P (L.gap k)) 1 ε v (d.D.stage.bow.T.obj v)

lemma placid
    (pos : 0 < ε) (le : ε ≤ 1) (h : d.radius ≤ ε ^ b.badge.meter.g) : d.Placid ε := by
  have hr : 0 ≤ b.badge.meter.R := zero_le_one.trans d.ok.ready.1.2
  have m (k : ℕ) {r : ℝ} (hr' : |r| ≤ |d.offset|) :
      b.badge.meter.Small (L.gap k) d.flight.a r ε := by
    refine ⟨pos, le, ?_⟩
    have hi : (L.gap k).im = 1 := by cases k <;> rfl
    have ha : d.flight.a = d.a := d.opens.aperture
    rw [hi, one_mul, ha]
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hr') hr).trans h
  let x := footing (L := L) d.left.bright 1
  let y := footing (L := L) d.right.bright 1
  constructor
  · intro k v
    apply Drift.pull (x.disp k) (y.disp k)
    obtain ⟨_,_,j,_⟩ := d.matched.square 1
    have t := d.tied.edge_wind d.taut d.left.report.prices d.right.report.prices
      (m k (r := 0) (by rw [abs_zero]; positivity)) (x.active.obj v)
    exact t.iso (Iso.refl _) (j v).symm
  · intro k v
    apply Drift.pull (x.disp k) (x.disp k)
    obtain ⟨_,j,_⟩ := d.matched.sync 1
    have hi : d.offset = d.flight.offset := d.offset_line
    have t := d.tied.box_wind d.taut d.left.report.prices
      (m k (by rw [hi])) (x.active.obj v)
    exact t.iso (Iso.refl _) (j.app v).symm

lemma Placid.mass {d : Pilot L i j K b p n Ω} (h : d.Placid ε) (v) :
    (Y.H.P I).mass (d.D.stage.S.obj v) ≤ (1+ε) * (X.H.P I).mass v := by
  simpa only [one_mul,Grid.gap] using (h.stage 0 v).mass

end Pilot

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
