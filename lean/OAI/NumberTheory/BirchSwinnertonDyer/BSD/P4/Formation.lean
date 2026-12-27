module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Action
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.OpenPortAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.Marks
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Fold.Endpoint
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Short
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Action


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative

open _root_.CategoryTheory CategoryTheory Common P3 Paired Vol Fold Depth OpenPort
open scoped TensorProduct Topology

/-- Square root depth allowance with coefficient one. -/
def gauge : Speed := ⟨1, zero_lt_one⟩

section

variable {P : Probe} [P.Saturated]
variable (Q : Pair (EntCat (Ban ℂ P)) ℤ)

/-- Pivots after realizing the lanes. -/
abbrev pivots := (realize Q gauge).blocks.p

/-- The potential: alternating sum of log determinants. As with
`Jensen.pot`, defined as a total function, considering pointwise values
only where the sum converges absolutely. -/
def potential : ℂ → ℝ := Jensen.pot (pivots Q)

/-- Absolute convergence (no singular summands). -/
def Good (z : ℂ) : Prop := Jensen.Regular (pivots Q) z

/-- Fold at zero. -/
abbrev centerPair : Pair (Ban ℂ P) (ZMod 2) := terminal Q gauge 0

variable {Q}

lemma good_iff (z : ℂ) : Good Q z ↔ Jensen.absSum (pivots Q) z < ⊤ :=
  Jensen.regular_iff

end

section

variable (B : Basin) {S : Finset Nat.Primes} (hs : Guarded S)
  {Y : GS ℚ} [Y.IsSplitSemiAV] (hy : Entry S Y.primary)
  {b : ℂ ⊗[ℤ] End Y} (hb : IsIdempotentElem b)

/-- The ambient recurrence. -/
abbrev ambient : Pair (EntCat (Ban ℂ B.R.P.up)) ℤ :=
  (analytic B S hs).obj (present Y hy)

/-- Recurrence used for the projected potential.
Expanded mask model: `d₀ + b (d - d₀)`. -/
abbrev sheet : Pair (EntCat (Ban ℂ B.R.P.up)) ℤ :=
  (ambient B hs hy).mask _ (entryProj_sq (analytic B S hs) hy hb)

lemma ambient_strict : Fold.Strict Ban.rank (ambient B hs hy) :=
  (analytic_ready B S hs).strict _

lemma sheet_strict : Fold.Strict Ban.rank (sheet B hs hy hb) :=
  (analytic_ready B S hs).strict_mask (entryProj_mem _ hy b) _

lemma sheet_one :
    sheet B hs hy .one = ambient B hs hy := by
  simp only [sheet, entryProj_one, Pair.mask_id]

end

/-- Whole central fold for the marked complex. -/
abbrev atCenter (B : Basin) (A : AV ℚ) [A.BlochSetup] (S : Finset Nat.Primes)
    (hs : Guarded S) (hg : Entry S A.G.primary) :=
  centerPair (ambient B hs hg)

section
variable (B : Basin)

open Classical in
/-- All split coefficients and projectors, returning potential.
Totalized by zero. -/
def entryValues (Y : GS ℚ) (b : ℂ ⊗[ℤ] End Y) (S : Finset Nat.Primes) :
    ℂ → ℝ :=
  if _ : Y.IsSplitSemiAV then
    if h : Guarded S ∧ Entry S Y.primary ∧ IsIdempotentElem b then
      potential (sheet B h.1 h.2.1 h.2.2)
    else 0
  else 0

/-- Primary potential Φ. -/
def _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.primary (Y : GS ℚ) (b : ℂ ⊗[ℤ] End Y) (S : Finset Nat.Primes) : ℂ → ℝ :=
  entryValues B Y b S

/-- Marked potential Ψ. Input the AV, not its extension. -/
def _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.marked (A : AV ℚ) [A.BlochSetup] (b : ℂ ⊗[ℤ] End A.toGS) (S : Finset Nat.Primes) : ℂ → ℝ :=
  primary B A.G (A.Gact b) S

/-- Central torsion of the marked fold, projected analytically. -/
def _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.torsion (A : AV ℚ) [A.BlochSetup] (b : ℂ ⊗[ℤ] End A.toGS) (S : Finset Nat.Primes) : ℝ :=
  Filter.limUnder (Potential.ap 0) (marked B A b S)

variable {S : Finset Nat.Primes}

section

variable (hs : Guarded S) {Y : GS ℚ} [Y.IsSplitSemiAV]
  (hy : Entry S Y.primary) {b : ℂ ⊗[ℤ] End Y} (hb : IsIdempotentElem b)

lemma primary_eq :
    primary B Y b S =
      potential (sheet B hs hy hb) := by
  rw [primary, entryValues, dite_eq_left ‹Y.IsSplitSemiAV›, dite_eq_left ⟨hs,hy,hb⟩]

end

section

variable (A : AV ℚ) [A.BlochSetup] (hs : Guarded S)
  (hg : Entry S A.G.primary)
  {b : ℂ ⊗[ℤ] End A.toGS} (hb : IsIdempotentElem b)

/-- Masked Bloch recurrence. -/
abbrev markedSheet := sheet B hs hg (hb.map A.Gact)

lemma marked_eq_potential :
    marked B A b S =
      potential (markedSheet B A hs hg hb) :=
  primary_eq B hs hg (hb.map A.Gact)

lemma markedSheet_one :
    markedSheet B A hs hg .one = ambient B hs hg := by
  simp only [markedSheet, map_one, sheet_one]

end

end

section

open Jensen Potential Filter MeasureTheory

/-- Outside a polar set. -/
def Copolar (p : ℂ → Prop) : Prop :=
  ∃ u, Subharmonic u ∧ (∀ᵐ z ∂volume, u z ≠ ⊥) ∧ ∀ z, u z ≠ ⊥ → p z

variable {p q : ℂ → Prop}

lemma Copolar.mono (h : Copolar p) (hpq : ∀ z, p z → q z) : Copolar q :=
  let ⟨_,hu,ha,hp⟩ := h
  ⟨_,hu,ha,fun z hz => hpq z (hp z hz)⟩

lemma Copolar.ae (h : Copolar p) : ∀ᵐ z ∂volume, p z :=
  let ⟨_,_,ha,hp⟩ := h
  ha.mono hp

lemma Copolar.and (h : Copolar p) (h' : Copolar q) : Copolar (fun z => p z ∧ q z) := by
  obtain ⟨u,hu,ha,hp⟩ := h
  obtain ⟨v,hv,hb,hq⟩ := h'
  refine ⟨_, hu.add hv, (ha.and hb).mono (by simp), ?_⟩
  intro z hz
  replace hz : u z ≠ ⊥ ∧ v z ≠ ⊥ := by simpa using hz
  exact ⟨hp z hz.1,hq z hz.2⟩

variable {P : Probe} [P.Saturated]

/-- The normalized, determinant-series potential of a strict recurrence.
Values at convergence points are also approximate limits; the central
value when the fold is acyclic is likewise given as an approximate limit,
even if some pivot degenerates there. -/
structure SeriesResult (Q : Pair (EntCat (Ban ℂ P)) ℤ) (φ : ℂ → ℝ) : Prop where
  formula : φ = potential Q
  strict : Fold.Strict Ban.rank Q
  subharmonic (i : ℤ) : Subharmonic (ld (pivots Q i))
  majorant : Normalized (fun z => (absSum (pivots Q) z).toReal)
  converges : Copolar (Good Q)
  normalized : Normalized φ
  ap_value {z : ℂ} (hz : Good Q z) : Tendsto φ (ap z) (𝓝 (φ z))

lemma SeriesResult.ap_center {Q : Pair (EntCat (Ban ℂ P)) ℤ} {φ : ℂ → ℝ}
    (hs : SeriesResult Q φ) (h : Dyad.Acyclic (centerPair Q)) :
    Tendsto φ (ap 0) (𝓝 (Dyad.τ (centerPair Q))) := by
  rw [hs.formula]
  exact hs.strict.pot_ap gauge h

/-- Compute this series at any fixed realization giving these log determinants. -/
lemma SeriesResult.of_rapidBounds {Q : Pair (EntCat (Ban ℂ P)) ℤ}
    {A : Pair (Entire (Ban ℂ P)) ℤ}
    (h : Fold.Strict Ban.rank Q) (hb : RapidBounds A)
    (e : ∀ n, ld (A.blocks.p n) = ld (pivots Q n)) :
    SeriesResult Q (pot A.blocks.p) := by
  have ep : pot A.blocks.p = potential Q := by
    funext z; simp_rw [potential, pot, e]
  have ea : absSum A.blocks.p = absSum (pivots Q) := by
    funext z; simp_rw [absSum, e]
  have r (z) : Good Q z ↔ Jensen.Regular A.blocks.p z := by
    rw [Good, Jensen.regular_iff, Jensen.regular_iff, ea]
  have w := hb.summary
  exact {
    formula := ep
    strict := h
    subharmonic n := by rw [← e]; exact w.subharmonic n
    majorant := by rw [← ea]; exact w.majorant
    converges := (show Copolar _ from w.converges).mono (fun z => (r z).mpr)
    normalized := w.normalized
    ap_value hz := w.precise ((r _).mp hz) }

lemma seriesResult {Q : Pair (EntCat (Ban ℂ P)) ℤ} (h : Fold.Strict Ban.rank Q) :
    SeriesResult Q (potential Q) :=
  .of_rapidBounds h (h.rapidBounds gauge) (fun _ => rfl)


/-- Exact decomposition with multiplicity r. -/
structure Decomposes (Qm Qa Qt : Pair (EntCat (Ban ℂ P)) ℤ)
    (ψ φ θ : ℂ → ℝ) (r : ℕ) : Prop where
  marked : SeriesResult Qm ψ
  primary : SeriesResult Qa φ
  torus : SeriesResult Qt θ
  ae : ψ =ᵐ[volume] fun z => φ z + (r : ℝ) * θ z
  copolar : Copolar (fun z => ψ z = φ z + (r : ℝ) * θ z)
  pointwise {z : ℂ} (hm : Good Qm z) (ha : Good Qa z)
    (ht : r ≠ 0 → Good Qt z) : ψ z = φ z + (r : ℝ) * θ z

lemma Decomposes.of_ae {Qm Qa Qt : Pair (EntCat (Ban ℂ P)) ℤ}
    {ψ φ θ : ℂ → ℝ} {r : ℕ}
    (hm : SeriesResult Qm ψ) (ha : SeriesResult Qa φ) (ht : SeriesResult Qt θ)
    (he : ψ =ᵐ[volume] φ + (r : ℝ) • θ) :
    Decomposes Qm Qa Qt ψ φ θ r := by
  have hp (z) (gm : Good Qm z) (ga : Good Qa z) (gt : r ≠ 0 → Good Qt z) :
      ψ z = φ z + (r : ℝ) * θ z := by
    refine tendsto_nhds_unique_of_eventuallyEq (hm.ap_value gm)
      ((ha.ap_value ga).add ?_) (he.filter_mono (ap_le_ae _))
    by_cases hr : r = 0
    · simp [hr]
      exact tendsto_const_nhds
    exact (ht.ap_value (gt hr)).const_mul _
  refine ⟨hm,ha,ht,he,?_,hp _⟩
  exact (hm.converges.and (ha.converges.and ht.converges)).mono
    (fun z h => hp z h.1 h.2.1 (fun _ => h.2.2))

end
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative
