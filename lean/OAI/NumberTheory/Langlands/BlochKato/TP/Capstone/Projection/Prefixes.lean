module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Visit
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Swell
import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Nominal
import OAI.NumberTheory.Langlands.BlochKato.TP.CX.Arc.Skinny

/-!
A prefix theorem on a visit.

The inlay's drop detects peeks at strictly lesser depths. Thus after
passage through the carousel, the projection to nominal detects
prefixes at strictly lesser depths. By continuity and the length
computations, it is precisely projecting to prefix (up to identification).
-/

@[expose] public section

noncomputable section

open Set Filter Function
open scoped NNReal ENNReal
open OAI.NumberTheory.Langlands.BlochKato.TP Studio CMP FIN Crown Palace CX

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection

private lemma stamp_test {epochIndex : Unit} [epoch : TP.Epoch epochIndex]
    {K : Type} [Group K] [TopologicalSpace K]
    [GalCompact K] [MeasurableSpace K] [BorelSpace K]
    {I : Scale.Batch} {R : Type} [Ring R] {F : Fabric R (HD I K)} {S : Finset VPlace}
    {spin : F.Spin} {J U V : Type} [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
    {i : ℕ} {D : ℝ} {seat : U →ₗ[R] Carousel.seat S J spin i} {g : U →ₗ[R] V}
    (eq : (Palace.stamp i D D ∘ₗ seat).ker = g.ker) (u : U) :
    g u = 0 ↔ Arc.Dry ((seat u).val 6) D D := by
  rw [← LinearMap.mem_ker, ← eq, LinearMap.mem_ker]
  exact funext_iff

private lemma cont (I : Type) [Fintype I] (S : Finset VPlace) : Continuous (mass I S) := by
  have r : Continuous fun D : ℝ≥0 => (S.card:ℝ) * D - 1 := by fun_prop
  have q := ENNReal.continuous_ofReal.comp r
  exact (ENNReal.continuous_const_mul (a := Fintype.card I) (by simp)).comp q

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  {R : Rates K} {p : ℕ} [Fact p.Prime]
  {Δ ι d : Type} [Fintype Δ] [DecidableEq Δ] [Fintype ι] [DecidableEq ι] [Fintype d]
  {c : Cargo K p Δ ι d} {A : Aura K} {e : Court A.S} {S : Finset VPlace}
  {tr : Routes c S} {h : A.Sound R}
  {X : Type} [AddCommGroup X] [Module A.Z.R X]

namespace Visit
variable {a : Axes A.b} {f : Orb h c.q S} {d₀ : Dress e tr}
    {b : Board} {m : Mooring A.Z (Seam K) X} (t : Visit a f d₀ b m)

include t

private lemma null (i : ↥a.J) {D : ℝ≥0} (lo : 1 ≤ D) (x : m.cabin i) :
    m.through i D x = 0 ↔ Arc.Dry ((t.seat i x).val 6) D D :=
  stamp_test (t.floats.preview i i.2 D lo).2.2.2 x

private lemma detect (i : ↥a.J) :
    ∀ᶠ L : ℝ≥0 in atTop, ∀ D, L < D →
      (m.through i D).ker ≤ (m.through i L).ker ∧
      ∀ x, (t.tower.link D).nominal i x = 0 → ∀ j, m.through i L (x j) = 0 := by
  have tend : Tendsto (fun D : ℝ≥0 => (D:ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  filter_upwards [tend.eventually (t.inlay.see i), eventually_ge_atTop 1]
    with L see lo D lt
  constructor
  · intro x hx
    exact (t.null i lo x).mpr (((t.null i (lo.trans lt.le) x).mp hx).mono lt.le lt.le)
  · intro x hx j
    have pe := see D lt (t.enter i x) fun j k => congrFun (congrFun hx j) k
    apply (t.null i lo _).mpr
    change Arc.Dry ((t.localize i x j).val 6) _ _
    rw [← t.enter_here]
    exact fun k => pe (k,j)

private lemma source (i : ↥a.J) : ∀ᶠ D in atTop,
    A.Z.Stone (m.box i D) ∧
    A.Z.length (m.box i D) = 2 * mass (Δ × ι) S D ∧
    Surjective (m.through i D) := by
  filter_upwards [eventually_ge_atTop 1] with D lo
  obtain ⟨onto, stone, length, -⟩ := t.floats.preview i i.2 D lo
  refine ⟨stone, ?_, onto⟩
  rw [length, mul_comm _ (2:ℝ), mul_assoc, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  rfl

private lemma target (i : ↥a.J) : ∀ᶠ D in atTop,
    A.Z.Stone ((t.tower.slots D).Nom i) ∧
    A.Z.length ((t.tower.slots D).Nom i) = mass (Δ × ι) S D := by
  have cs : 1 ≤ (S.card:ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨_,(here tr.safe).2⟩
  filter_upwards [eventually_ge_atTop 1] with D lo
  exact glass_rank A.T (Q := (yard a d₀ b).q D) (x := i) d₀.main.seated.toCrew
    e.ready.toPrimed (a.wide _ i.2) (one_le_mul_of_one_le_of_one_le cs lo)

theorem identifies : ∀ᶠ D in atTop, ∀ i : ↥a.J,
    (t.tower.link D).Prefix i D (mass (Δ × ι) S D) := by
  rw [Filter.eventually_all]
  intro i
  have sw := swell_batch (E := A.Z)
    (f := m.through i) (g := fun D => (t.tower.link D).nominal i)
    (mass (Δ × ι) S) (by intro; unfold mass; finiteness)
    (cont _ _) (t.source i) (t.target i) (t.detect i)
  filter_upwards [t.source i, t.target i, sw] with D s y iso
  exact ⟨s.2.2, y.1, y.2, iso⟩

end Visit

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection
