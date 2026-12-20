module
public import OAI.NumberTheory.BSD.C07.Pair.One.Results
public import OAI.NumberTheory.BSD.C07.Pair.Simplex

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR Set MeasureTheory
namespace OAI.NumberTheory.BSD.C07

/-- Index for a cone generator (physical depth convention). -/
structure MultiIdx (ι G : Type*) [Fintype ι] (r l e : ℝ) where
  u : ℝ
  hu : u ∈ Icc 0 r
  g : ι → G
  d : ι → ℝ
  k : ι → ℝ
  hd : ∀ i, 0 ≤ d i
  hk : ∀ i, 0 ≤ k i
  bound : l * u + ∑ i, (d i + k i) ≤ e

variable {ι G : Type*} {L : Type*} [RankLat L]

/-- Rectangle cut. -/
def multiRect (p : ι → Coupling L G) (g : ι → G) (d k : ι → ℝ) : L :=
  ⨅ i, (p i).rect (g i) (d i) (k i)

variable [Fintype ι]

/-- Multi-pair cone cut. -/
def multi (p : ι → Coupling L G) (a : Age L) (r l e : ℝ) : L :=
  ⨆ j : MultiIdx ι G r l e, a.boxlet j.u ⊓ multiRect p j.g j.d j.k

section

variable {p : ι → Coupling L G} {a : Age L} {r l e : ℝ}

lemma le_multi {u : ℝ} {g : ι → G} {d k : ι → ℝ}
    (hu : u ∈ Icc 0 r) (hd : ∀ i, 0 ≤ d i) (hk : ∀ i, 0 ≤ k i)
    (h : l * u + ∑ i, (d i + k i) ≤ e) :
    a.boxlet u ⊓ multiRect p g d k ≤ multi p a r l e :=
  le_iSup_of_le (⟨u, hu, g, d, k, hd, hk, h⟩ : MultiIdx ι G r l e) le_rfl

lemma multi_le {X : L}
    (h : ∀ j : MultiIdx ι G r l e, a.boxlet j.u ⊓ multiRect p j.g j.d j.k ≤ X) :
    multi p a r l e ≤ X :=
  iSup_le h

lemma multi_mono {e' : ℝ} (h : e ≤ e') :
    multi p a r l e ≤ multi p a r l e' :=
  multi_le fun j => le_multi j.hu j.hd j.hk (j.bound.trans h)

end

/-- Index for the grid estimate output. -/
structure MultiGridIdx (S : ι → Finset G) (d : ι → ℝ) (r l e : ℝ) where
  u : ℝ
  hu : u ∈ Icc 0 r
  g : ι → G
  mem : ∀ i, g i ∈ S i
  k : ι → ℝ
  hk : ∀ i, 0 ≤ k i
  bound : l * u + ∑ i, max (k i - d i) 0 ≤ e

/-- Input to multi-pair geometry. -/
structure MultiInput (p : ι → Coupling L G) (a : Age L) (ν : ℝ) : Prop where
  pos : 0 < ν
  vh (i : ι) : (p i).v.Comm (p i).h
  stable (i : ι) (u : ℝ) : (p i).Stable (a.boxlet u)
  good (i : ι) : (p i).DiagGood a ν
  comm : Pairwise (fun i j => (p i).Comm (p j))

/-- Output, at fixed age cap, slope and budget. -/
structure MultiOutput (p : ι → Coupling L G) (a : Age L) (r l e : ℝ) : Prop where
  law (W : L) (hW : ∀ i, (p i).Stable W) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ u ∈ Icc 0 r, len (a.boxlet u ⊓ W) = μ.real (Ioc 0 u)) :
    len (multi p a r l e ⊓ W) =
      ∫ u in Ioc 0 r, simplex (Fintype.card ι) (e - l*u) /
        (∏ i, harm (p i).v.width (p i).h.width) ∂μ
  gen (W : L) (hW : ∀ i, (p i).Stable W) :
    multi p a r l e ⊓ W =
      ⨆ j : MultiIdx ι G r l e, (a.boxlet j.u ⊓ multiRect p j.g j.d j.k) ⊓ W
  grid (he : ∀ i, e ≤ harm (p i).v.width (p i).h.width / 4)
    (S : ι → Finset G) (d : ι → ℝ)
    (pos : ∀ i, 0 < d i)
    (fine : ∀ i, d i ≤ harm (p i).v.width (p i).h.width / 4)
    (size : ∀ i, (p i).v.width + (p i).h.width ≤ (S i).card * d i) :
    multi p a r l e ≤
      ⨆ j : MultiGridIdx S d r l e, a.boxlet j.u ⊓ multiRect p j.g d j.k
  drop (he : ∀ i, e ≤ harm (p i).v.width (p i).h.width / 4)
    (u : ℝ) (g : ι → G) (d k : ι → ℝ) (D : ℝ) (hu : u ∈ Icc 0 r)
    (hd : ∀ i, 0 ≤ d i) (hk : ∀ i, 0 ≤ k i)
    (small : ∀ i, d i ≤ (p i).v.width / 4)
    (bound : l * u + (∑ i, k i) + D < e) :
    a.boxlet u ⊓ multiRect p g d k ≤
      multi p a r l e ⊔
        (⨆ j : DropIdx d D, a.boxlet u ⊓ (⨅ i, (p i).v.pkt (g i) (j.z i)))

class MultiLaw : Prop where
  get {ι G : Type} [Fintype ι] [Infinite G] {L : Type 1} [RankLat L]
    {p : ι → Coupling L G} {a : Age L} {ν r l e : ℝ}
    (h : MultiInput p a ν) (hr : r ∈ Icc 0 a.height) (hl : ν ≤ l)
    (he : ∀ i, e ≤ harm (p i).v.width (p i).h.width) :
    MultiOutput p a r l e

end OAI.NumberTheory.BSD.C07
