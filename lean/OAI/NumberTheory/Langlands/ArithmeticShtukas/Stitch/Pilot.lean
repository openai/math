module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch.Collect

/-!
# One eligible flight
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

structure Pilot (L : Sweep.Grid)
    (i : Poster W L.d X) (j : Poster W L.d Y)
    (K : Set W) (b : Booth W (Jordan μ) Y.base.toDial)
    (p : Bridge X.base.toDial b.cache) (n : ℕ) (Ω : Jordan μ) where
  a : ℚ
  y : ℚ
  ξ : ℝ
  lot : Lotron L.d (Jordan μ) b.cache Y.base.toDial
  D : Duplex (Jordan μ) X Y (L.label n)
  x : X.base.C ⟶ X.base.C
  z : Y.base.C ⟶ Y.base.C
  left : i.OK L
  right : j.OK L
  ok : b.OK K j.house
  fits : p.Fits i.house b.house
  pos : 0 < μ.real Ω
  opens : b.Opens j.sonar ⟨a,L.label n,Ω⟩ y ξ lot
  matched : D.Matched Ω
  claim : Collect j.house.home p Ω y lot D x z

namespace Pilot
variable (d : Pilot L i j K b p n Ω)

abbrev task : Mountain.Task (Jordan μ) := ⟨d.a,L.label n,Ω⟩
abbrev rate := (b.parcel d.task).rate
abbrev offset := (d.y : ℝ) - L.label n

lemma rate_line : d.rate = d.lot.line.r := d.opens.rate.symm

lemma positive : 0 < d.rate := d.rate_line.symm ▸ d.opens.taut.pos

lemma offset_line : d.offset = d.lot.line.offset := by
  unfold offset Cable.offset
  rw [d.opens.y,d.opens.label]

lemma nonneg : 0 ≤ d.offset := by
  rw [d.offset_line]
  exact sub_nonneg.mpr (by exact_mod_cast d.opens.taut.ty)

lemma domain : d.task ∈ b.terms.domain := d.opens.domain Ω le_rfl d.pos

lemma engine :
    ∃ s, Engine b.cache (cashBow Ω d.lot.T) b.badge.meter d.rate d.a d.offset s :=
  d.opens.engine _ _ d.opens.T

/-- small flight -/
def Tiny (δ : ℝ) : Prop :=
  (d.a : ℝ) ≤ δ ∧ d.offset ≤ δ ∧ d.ξ ≤ δ

lemma tiny_mono {δ ε : ℝ} (h : d.Tiny δ) (le : δ ≤ ε) : d.Tiny ε :=
  ⟨h.1.trans le,h.2.1.trans le,h.2.2.trans le⟩

end Pilot

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Stitch
