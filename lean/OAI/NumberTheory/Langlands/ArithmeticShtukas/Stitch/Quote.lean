module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Placid
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Sharding

/-!
# Reimbursements needed for a pilot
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

def Poster.OK.fare (h : i.OK L) (w : Watch) (n : ℕ) : Fare X.H :=
  ⟨(footing (L := L) h.bright 1).port (port i.inn L w n), X.portable⟩

def patrons (L : Sweep.Grid) (i : Poster W L.d X) (K : Set W) :
    Set (X.H.Act → ℝ) :=
  (Submodule.span ℝ {q | ∃ w ∈ K, ∃ σ, q = i.pay σ w} : Submodule ℝ _)

structure Pilot.Quote (d : Pilot L i j K b p n Ω)
    (w : Watch) (c ε : ℝ) (k : ℕ) : Prop where
  regular : Regular (d.left.fare w (n+1)) (d.right.fare w n) d.D.stage.edge c ε
  ready : Ready (d.left.fare w (n+1)) (d.right.fare w n) d.D.stage.edge d.D.stage.bow c ε
  sparks : Sparks (patrons L i K) d.D.stage.bow c ε k
  placid : d.Placid ε

def Offers (L : Sweep.Grid)
    (i : Poster W L.d X) (j : Poster W L.d Y) (K : Set W)
    (b : Booth W (Jordan μ) Y.base.toDial)
    (p : Bridge X.base.toDial b.cache) (w : Watch) (c : ℝ) : Prop :=
  ∀ n, n < dawn L → ∀ k, 0 < k → ∀ ε, 0 < ε → ε ≤ 1 →
    ∃ δ > 0, ∀ Ω (d : Pilot L i j K b p n Ω), d.Tiny δ → d.Quote w c ε k

def OfficeHours : Prop :=
  ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] {μ : Measure G}
    {X Y : Cast} {L : Sweep.Grid}
    {i : Poster W L.d X} {j : Poster W L.d Y}
    {K : Set W} {b : Booth W (Jordan μ) Y.base.toDial}
    {p : Bridge X.base.toDial b.cache} {w : Watch},
    b.OK K j.house → w.Fits b.badge.meter →
      ∀ᶠ c in atTop, Offers L i j K b p w c


end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
