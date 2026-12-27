module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Transfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.Higher
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Dim
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Shows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RankCompare
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Plot.Shows
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.TestF
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ShowsColumns
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead.Jet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.MarkChart


noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead

open _root_.CategoryTheory CategoryTheory Common Module Log
open Proj.Hom

variable {C : Context} (B : Bead C)

section UnitProjection
variable {U V : Primary} (π : V ⟶ Primary.unit)

/-- Any integral section along the lower cutoff gives a lift to F,
whose Betti coordinates augment to 1. -/
lemma lower_augmentation (j : B.L .unit ⟶ B.L V)
    (hj : j ≫ B.lmap V .unit π.hom.geo = 𝟙 _) :
    let v := B.Lunit.inv ≫ j ≫ B.lowerF V
    ∑ i, π.hom.matrix () i • (v.real ≫ (B.incF V).real ≫ B.psi V i) = 𝟙 _ := by
  dsimp only
  simp only [← Preadditive.comp_zsmul, ← Preadditive.comp_sum,
    ← hom_psi, psi_unit, ← real_comp]
  rw [Category.assoc, Category.assoc, lower_inc_assoc, ← Category.assoc (B.asc V),
    ← asc_naturality, Category.assoc, asc_unit,
    ← Category.assoc j, hj, Category.id_comp, Iso.inv_hom_id, real_id]

variable (C) in
lemma exists_augmentation (s : Spec) (i : U ⟶ V)
    (h : Coeff.Designated i.hom π.hom) :
    ∃ v, Shows C v ∧ ∀ x,
      ∑ k, π.hom.matrix () k •
        ((v x : (s.on C x).S ⟶ (s.on C x).F V).real ≫
          ((s.on C x).incF V).real ≫ (s.on C x).psi V k) = 𝟙 _ := by
  obtain ⟨j,r,hj⟩ := (family C s).pmap_exact i π h s.lo 1
  refine ⟨fun x => (s.on C x).Lunit.inv ≫
    (s.on C x).peek.map j ≫ (s.on C x).lowerF V, ?_, ?_⟩
  · exact (s.shows_Lunit_inv C).comp ((VP.Hom.shows j
      ((family C s).word_concrete ..) ((family C s).word_concrete ..)).comp
        (s.shows_lowerF C _))
  · intro x
    exact (s.on C x).lower_augmentation π _ ((hj.map (s.on C x).peek).jp)

end UnitProjection

/-- Given a column S→F on which the imaginary component is the identity,
the negative of the real component must play the role of i. -/
lemma height_graph (V : Primary) (r : V.obj.ι → ℂ) (π : V.obj.ι → ℤ)
    (h : ∀ i, (r i).im = π i)
    (v : B.S ⟶ B.F V)
    (hv : ∑ i, π i • (v.real ≫ (B.incF V).real ≫ B.psi V i) = 𝟙 _)
    (z : ℂ) (transfer : B.rowY V (fun i => z * r i) = 0) :
    (-(∑ i, (r i).re • (v.real ≫ (B.incF V).real ≫ B.psi V i))) ≫ B.stampY z =
      B.stampY (Complex.I * z) := by
  have e (i : V.obj.ι) :
      B.stampY (z * r i) =
        (r i).re • B.stampY z + π i • B.stampY (Complex.I * z) := by
    rw [← map_smul, ← map_zsmul, ← map_add]
    congr 1
    rw [Complex.real_smul, zsmul_eq_mul, ← Complex.ofReal_intCast, ← h,
      ← mul_assoc, ← add_mul, Complex.re_add_im, mul_comm]
  have t : v.real ≫ B.rowY V (fun i => z * r i) = 0 := by rw [transfer, Limits.comp_zero]
  rw [Preadditive.neg_comp, neg_eq_iff_add_eq_zero,
    ← Category.id_comp (B.stampY (Complex.I * z)), ← hv]
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc]
  simpa only [rowY, e, Preadditive.comp_sum, Preadditive.comp_add, Linear.comp_smul,
    Preadditive.comp_zsmul, Finset.sum_add_distrib] using t

variable (C) in
lemma height_shows (s : Spec) :
    ∃ f, ArchShows C f ∧ ∀ x (z : ℂ),
      f x ≫ (s.on C x).stampY z = (s.on C x).stampY (Complex.I * z) := by
  obtain ⟨G,_,M,l,h⟩ := Y.height
  obtain ⟨v,hv,p⟩ := exists_augmentation C M.primaryπ s M.primaryι M.designated
  refine ⟨fun x => -(∑ i, (l (M.perCol i)).re •
    ((v x).real ≫ ((s.on C x).incF M.primary).real ≫ (s.on C x).psi M.primary i)),
    ?_, fun x z => ?_⟩
  · unfold ArchShows
    apply Plot.Shows.neg
    apply Plot.Shows.sum
    · exact (s.shows_S C).fits
    · exact (s.shows_S C).fits
    intro i _
    apply Plot.Shows.rsmul
    exact hv.real.comp ((s.shows_incF C _).real.comp (shows_psi C s M.primary i 1))
  · exact (s.on C x).height_graph _ _ _ h (v x) (p x) z
      ((s.on C x).rowY_low M (z • l))

def graphI : B.S.real ⟶ B.S.real := (height_shows C B.toSpec).choose B.x

/-- Complex action constructed from height transfer alone. -/
public noncomputable def graph (z : ℂ) : B.S.real ⟶ B.S.real :=
  z.re • (𝟙 _) + z.im • B.graphI

public lemma graph_add (z w : ℂ) : B.graph (z + w) = B.graph z + B.graph w := by
  simp only [graph, Complex.add_re, Complex.add_im, add_smul]
  exact add_add_add_comm ..

public lemma graph_smul (a : ℝ) (z : ℂ) : B.graph (a • z) = a • B.graph z := by
  simp [graph, smul_add, mul_smul]

public lemma graph_one : B.graph 1 = 𝟙 _ := by
  simp [graph]

variable (C) in
public lemma shows_graph (s : Spec) (z : ℂ) :
    ArchShows C (fun x => (s.on C x).graph z) := by
  unfold ArchShows graph
  apply Plot.Shows.add
  · exact (s.shows_S C).id.real.rsmul _
  · exact (height_shows C s).choose_spec.left.rsmul _

public lemma graph_stampY (z w : ℂ) :
    B.graph z ≫ B.stampY w = B.stampY (z * w) := by
  rw [graph, Preadditive.add_comp, Linear.smul_comp, Linear.smul_comp, Category.id_comp]
  have h : B.graphI ≫ B.stampY w = B.stampY (Complex.I * w) :=
    (height_shows C B.toSpec).choose_spec.right B.x w
  rw [h, ← map_smul, ← map_smul, ← map_add, Complex.real_smul, Complex.real_smul,
    ← mul_assoc, ← add_mul, Complex.re_add_im]

public lemma graph_stampY_one (z : ℂ) : B.graph z ≫ B.stampY 1 = B.stampY z := by
  rw [graph_stampY, mul_one]

def stampMate : (B.J Y.letter).real ⟶ B.S.real :=
  ∑ i, (B.incJ Y.letter).real ≫ B.psi Y.letter i ≫
    B.graph (Y.period (Pi.single i 1))

lemma mate_stamp : B.stampMate ≫ B.stampY 1 = 𝟙 _ := by
  simp only [stampMate, Preadditive.sum_comp, Category.assoc, graph_stampY_one,
    stampY_single]
  exact B.sum_register

lemma stamp_mate (p : Nat.Primes) : B.stampY 1 ≫ B.stampMate = 𝟙 _ := by
  apply C.R.real_comp_self _ _ _ B.mate_stamp
  let b : Basis (Fin 1) ℚ_[p] (Y.letter.tangent p) :=
    Y.curve.emptyMotive.tangentBasis p (finBasisOfFinrankEq _ _
      (Y.curve.toGS.finrank_lie.trans Y.curve.dim_eq_one))
  let j := B.jetJ Y.letter p
  exact C.R.rankA_le_of_finite_retract p (j.col (b 0)) (j.row (b.coord 0))
    (by rw [Columns.col_row]; simp)

public theorem stampY_iso : IsIso (B.stampY 1) :=
  ⟨B.stampMate, B.stamp_mate Y.dyad, B.mate_stamp⟩
attribute [local instance] stampY_iso

public lemma graph_mul (z w : ℂ) : B.graph z ≫ B.graph w = B.graph (z * w) := by
  rw [← cancel_mono (B.stampY 1), Category.assoc,
    graph_stampY_one, graph_stampY_one, graph_stampY]

/-- Thus real row transfer is equivalent to the complex row Hodge equation,
using the jointly tame complex action just constructed. -/
public lemma rowY_iff (V : Primary) (r : V.obj.ι → ℂ) :
    B.rowY V r = 0 ↔
      (B.incF V).real ≫ ∑ i, B.psi V i ≫ B.graph (r i) = 0 := by
  rw [← cancel_mono (B.stampY 1), Limits.zero_comp]
  simp only [Category.assoc, Preadditive.sum_comp, graph_stampY_one]
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Bead
