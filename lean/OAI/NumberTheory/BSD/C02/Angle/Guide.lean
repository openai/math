module
public import OAI.NumberTheory.BSD.C02.Angle.Geometry

/-!
# Bookkeeping for packet choices

This file fixes the numerical data shared between local analysis and
asymptotic geometry.

* `quoteCap`: per-sector upper bound for unit copy price.
* `Guide`: track layout for one stamp along one source dilation.
* `Prepared`: having such guides uniformly enough, including
  bounds for the aggregate packet expenses.
-/

set_option autoImplicit false
@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.C02.Angle

open Packet

variable {K : NF} {s : Scale} {n : ℕ+} {P : Stamp K s}

/-- Gross unit cost before multiplying by sector mass. -/
def gross (r : Request K) (I : RankCircuits.Band) (save : ℝ) : ℝ :=
  r.F.deg * Real.log (2 * r.side) - r.order * save * I.ell

def quoteCap (r : Request K) (S : Slice r.band) :=
  S.B.mass * gross r S.I S.s

def Cleared (r : Request K) (v : K.Pl) : Prop :=
  (v.1 : ℕ) ^ (r.order : ℕ) ∣ (r.side : ℕ)

/-- The rail grid used in the comparison. -/
abbrev grid : Grid := fun n => ⟨(rails n).I, (rails n).d⟩

/-- Total base-repetition multiplicity per target slot, before d². -/
def Stamp.baseCount (P : Stamp K s) (n : ℕ+) : ℝ :=
  batches n * (Fintype.card (P.t.X n) : ℝ)

lemma Stamp.baseCount_nonneg (P : Stamp K s) : 0 ≤ P.baseCount n := by
  unfold baseCount; positivity

lemma Stamp.sum_occ (P : Stamp K s) (f : (rails n).I → ℝ) :
    ∑ i : P.Occ grid n, f i.1.2.1 =
      ∑ k, ((rails n).d k : ℝ)^2 * (P.baseCount n * f k) := by
  rw [Fintype.sum_prod_type_right]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [(grid n).sum_rep f, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  change _ * (_ * (((rails n).d k : ℝ) ^ 2 * _)) = _
  unfold baseCount
  ring

/-- A band choice giving a packet request corresponding to the stamp. -/
structure Sleeve (P : Stamp K s) (n : ℕ+) where
  band : RankCircuits.Band
  ratio : band.b ≤ 2*band.a
  pos : 0 < P.order n

def Sleeve.req (s : Sleeve P n) : Request K where
  F := P.t.F
  emb := P.emb
  basis := P.basis
  side := ⟨_, P.N.pos n⟩
  order := ⟨_, s.pos⟩
  band := s.band
  ratio := s.ratio

/-- Track layout. At parameter x the sector is `wedgeAt x e θ Δ`. -/
structure Guide (P : Stamp K s) (n : ℕ+) extends Sleeve P n where
  e : ℝ
  θ : ℝ
  /-- Number of points per track. -/
  p : ℕ+
  inner : RankCircuits.Band
  save : ℝ
  subset : inner ⊆ band
  bounds : save ∈ Set.Icc (0 : ℝ) 1
  t : ℝ
  nonneg : 0 ≤ t
  g : ℝ
  precision : 1 ≤ g

namespace Guide

variable (G : Guide P n)

def slice (B : Sector) : Slice G.band :=
  ⟨B, G.inner, G.subset, G.save, G.bounds⟩

abbrev step := (rails n).step G.p

def sector (x : ℝ) := wedgeAt x G.e G.θ G.step

abbrev here (x : ℝ) := G.slice (G.sector x)

/-- Budget implied by the packet library for total expense over
one track, including endpoint wedges. -/
def budget (c : Constants) (W : ℝ) : ℝ :=
  G.req.fee c G.g +
    W * G.t * (gross G.req G.inner G.save - G.req.yield (G.p+2) G.g)

/-- Serving any snapped request. -/
def Serves (J L lam l : ℝ) : Prop :=
  ∀ (i : P.Occ grid n) (x : ℝ),
    Snap x (rails n).R⁻¹ l (P.d i) →
    (P.midbox i (turn x) J L lam).Served (G.here x) G.t

end Guide

/-- Preparedness with a given per-slot budget bound. -/
def Prepared (P : Stamp K s) (n : ℕ+) (c : Constants)
    (W J L lam bill : ℝ) : Prop :=
  0 ≤ bill ∧
    ∀ j : (rails n).J, ∃ G : Guide P n,
      G.Serves J L lam ((rails n).L j) ∧
      G.step * ((rails n).L j : ℝ)^2 * G.budget c W ≤ bill

/-- Budget bound after averaging. -/
def allot (P : Stamp K s) (n : ℕ+) (bill : ℝ) : ℝ :=
  Fintype.card (rails n).I * ((rails n).coeff * (P.baseCount n * bill))

end OAI.NumberTheory.BSD.C02.Angle
