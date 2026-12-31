module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.SumWire
public import OAI.NumberTheory.Langlands.Meter.Categorical
public import OAI.NumberTheory.Langlands.Meter.ProjSum
import OAI.NumberTheory.Langlands.ThermometerLift

/-!
# Spectral grading of a pair of recovered charges

The wires are the arbitrary finite sums of pure wires; flags extend by
direct sum (`SumWire.extend`).
We prescribe `Meter`s (cell decompositions on all Borel events,
equivalently commuting event projections onto cell along complementary
cell), on the **neutral bundles themselves**, hence also on the generic
fibre by `nGen`. `Meter.proj_empty`, `proj_univ`, `proj_compl`, `proj_inter`,
`proj_hasSum` (in image rank metric) apply to either. This includes the
unique spectral variable in computations on the generic fibre obtained
by pushing the grading, also unique there by `Meter.ext_score`.

This treats an arbitrary pair *given* opposition, not the rigidity
argument that supplies opposition under the arithmetic hypotheses.
No simultaneous grading on multiple pairs is claimed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped Ac
open Arith ProbabilityTheory

variable {I : Type} {c : Clock I} {R : Arith} {F : Frame c R.B} [Full R]

namespace SumWire

variable {g : F.Ground}

abbrev spectra (g : F.Ground) := ∀ A : SumWire g, Meter (Sb A.data.obj) ℝ

abbrev spectra.fibre (m : spectra g) (A : SumWire g) :=
  (m A).push (R.scales_nGen.rankHom _)

end SumWire

open SumWire

variable {g : F.Ground}

/-- Real spectral grading with the prescribed flags on wires. Here
`.measure` counts rank; on positive-rank wires, normalize for the
probability law. -/
structure PairGrading (x y : Assignment F.generic) (m : spectra g) : Prop where
  high A : (m.fibre A).score = (A.direct x).toScore
  low A : (m.fibre A).negScore = (A.direct y).toScore
  natural A B f s : (m A).proj s ≫ₐ A.arrow B f = A.arrow B f ≫ₐ (m B).proj s
  add A B : m (A.tensor B) = (m A).tensorAdd (m B)
  gaussian X : (m (single g X)).measure =
    ENNReal.ofReal X.mass • gaussianReal 0 X.duration.toNNReal

def PairSpectral (g : F.Ground) (x y : Assignment F.generic) : Prop :=
  ∃! m : spectra g, PairGrading x y m

variable {x y : Assignment F.generic}

/-- Fibre flag identification already suffices for uniqueness. -/
theorem PairGrading.unique {m : spectra g} (h : PairGrading x y m) {n : spectra g}
    (high : ∀ A, (n.fibre A).score = (A.direct x).toScore)
    (low : ∀ A, (n.fibre A).negScore = (A.direct y).toScore) :
    n = m :=
  funext fun A => Meter.push_injective (f := R.scales_nGen.rankHom _) one_pos <|
    Meter.ext_score ((high A).trans (h.high A).symm) ((low A).trans (h.low A).symm)

private theorem direct_opp (opp : x + y = 0) (A : SumWire g) :
    (A.direct x).toScore + (A.direct y).toScore = 0 := by
  let p i := (x.flag (A.wire i)).toScore
  let q i := (y.flag (A.wire i)).toScore
  have e : (fun i => p i + q i) = fun _ => 0 :=
    funext fun i => congrArg (fun z => (Assignment.flag z (A.wire i)).toScore) opp
  let f := carryRank A.fibre.iso.symm
  change f.mapScore (Score.direct p) + f.mapScore (Score.direct q) = 0
  rw [← RankHom.mapScore_add, ← Score.direct_add, e, Score.direct_zero, RankHom.mapScore_zero]

private theorem exists_spectra (hx : x.Clear) (hy : y.Clear) (opp : x + y = 0) :
    ∃ m : spectra g, ∀ A, (m.fibre A).score = (A.direct x).toScore ∧
      (m.fibre A).negScore = (A.direct y).toScore := by
  have local_m (A : SumWire g) : ∃ m : Meter (Sb A.data.obj) ℝ,
      let f := m.push (R.scales_nGen.rankHom _)
      f.score = (A.direct x).toScore ∧ f.negScore = (A.direct y).toScore := by
    obtain ⟨f,p,q⟩ := Meter.exists_score (direct_opp opp A)
    have l := f.lift_of_ge (R.scales_nGen.rankHom _) one_pos
    erw [p,q] at l
    obtain ⟨m,rfl⟩ := l (fun t => (R.exists_sub_nGen_iff _ _).mpr (A.clear x hx t))
      (fun t => (R.exists_sub_nGen_iff _ _).mpr (A.clear y hy t))
    exact ⟨m,p,q⟩
  choose m hm using local_m
  exact ⟨m,hm⟩

private theorem spectra_add (m : spectra g) (hx : x.Charge) (hy : y.Charge)
    (high : ∀ A, (m.fibre A).score = (A.direct x).toScore)
    (low : ∀ A, (m.fibre A).negScore = (A.direct y).toScore)
    (A B : SumWire g) :
    m (A.tensor B) = (m A).tensorAdd (m B) := by
  have ef : m.fibre (A.tensor B) = (m.fibre A).tensorAdd (m.fibre B) := by
    apply Meter.ext_score
    · erw [high, Meter.score_tensorAdd, high, high, A.adds B x hx]; rfl
    · erw [low, Meter.negScore_tensorAdd, low, low, A.adds B y hy]; rfl
  apply Meter.push_injective (f := R.scales_nGen.rankHom _) one_pos
  have eq := Meter.push_tensorAdd R.nGenT R.scales_nGen (Meter.boxJoint (m A) (m B))
  exact ef.trans (eq.trans (Meter.via_refl _)).symm

private theorem spectra_natural (m : spectra g) (hx : x.Charge) (hy : y.Charge)
    (high : ∀ A, (m.fibre A).score = (A.direct x).toScore)
    (low : ∀ A, (m.fibre A).negScore = (A.direct y).toScore)
    (A B : SumWire g) (f : A.Mat B) (s) :
    (m A).proj s ≫ₐ A.arrow B f = A.arrow B f ≫ₐ (m B).proj s := by
  apply R.faithful_nGen
  rw [AF.map_seq, AF.map_seq, ← Meter.proj_push _ R.scales_nGen,
    ← Meter.proj_push _ R.scales_nGen]
  refine Meter.intertwines_flags (m.fibre A) (m.fibre B) (A.map B f) ?_ ?_ s
  · rw [high, high]
    exact A.natural B x hx f
  · rw [low, low]
    exact A.natural B y hy f

/-- Pairwise spectral conclusion of D:star, given rigidity (opposition). -/
theorem pairSpectral (g : F.Ground)
    (hx : x.Gaussian 1) (hy : y.Charge) (cx : x.Clear) (cy : y.Clear)
    (opp : x + y = 0) : PairSpectral g x y := by
  obtain ⟨m,hm⟩ := exists_spectra (g := g) cx cy opp
  have p := fun A => (hm A).1
  have q := fun A => (hm A).2
  have h : PairGrading x y m := by
    refine ⟨p,q,spectra_natural m hx.toCharge hy p q, spectra_add m hx.toCharge hy p q,?_⟩
    intro X
    have e : (m.fibre (single g X)).measure = (m (single g X)).measure := by
      simp [spectra.fibre, Meter.measure_push]
    erw [← e, ← Meter.law_score, p, restrict]
    have k := hx.law X
    rw [mul_one] at k
    exact k
  exact ⟨m,h,fun _ k => h.unique k.high k.low⟩

theorem Recovered.pairSpectral {n : ℕ} {z : Fin n → Assignment F.generic}
    (r : Recovered g.valid.toLaw z)
    (clear : ∀ i, (z i).Clear)
    (i j : Fin n) (opp : z i + z j = 0) :
    PairSpectral g (z i) (z j) :=
  Measurements.pairSpectral g (r.gaussian i) (r.gaussian j).toCharge (clear i) (clear j) opp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements
