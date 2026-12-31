module

public import OAI.NumberTheory.Langlands.BlochKato.Assay.Book
public import OAI.NumberTheory.Langlands.UFrame.SpotSpace
import OAI.NumberTheory.Langlands.PhaseUnfold

/-! # Bands and phase changes for assay scenes -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Assay

open TimeGroup _root_.MeasureTheory Filter

namespace Scene

open MeasureTheory.Langlands

variable (S : Scene)

lemma meas (G : Type) [MeasurableSpace G] : MeasurableSet (S.band G) :=
  (show Measurable (fun z : TimeGroup G => z.1.toAdd) from measurable_fst) measurableSet_Icc

/-- Finite uniform range of legs able to reach the band. -/
def legs (p : Nat.Primes) : Finset ℤ :=
  Finset.Icc ⌈(S.left - logPrime p) / logPrime p⌉ ⌊(S.right + logPrime p) / logPrime p⌋

lemma leg_miss {p : Nat.Primes} {n} (hn : n ∉ S.legs p)
    {G : Type} [Group G] (φ : G) (z : PhasePair G p) :
    phaseLeg φ n z ∉ S.band G := by
  intro h
  apply hn
  rw [legs, Finset.mem_Icc, Int.ceil_le, Int.le_floor, div_le_iff₀ (logPrime_pos p),
    le_div_iff₀ (logPrime_pos p)]
  rw [band, Set.mem_ofPred_eq, phaseLeg_time] at h
  constructor <;>
    linarith only [h.1, h.2, z.1.property.1, z.1.property.2, z.2.property.1, z.2.property.2]

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

abbrev μ : Measure (TimeGroup G) :=
  (kappa G).restrict (S.band G)


lemma mass : S.μ G Set.univ = ENNReal.ofReal (S.right - S.left) := by
  rw [μ, Measure.restrict_apply_univ]
  have h : MeasurePreserving (fun z => z.1.toAdd) (kappa G) volume :=
    preserving_toAdd.comp (measurePreserving_fst (ν := haarProb G))
  rw [← Real.volume_Icc]
  exact h.measure_preimage measurableSet_Icc.nullMeasurableSet

instance : IsFiniteMeasure (S.μ G) :=
  ⟨by rw [S.mass]; exact ENNReal.ofReal_lt_top⟩

def width : ℝ := (ENNReal.ofReal (S.right - S.left)).toReal

lemma real_mass : (S.μ G).real Set.univ = S.width := by rw [Measure.real, S.mass, width]

lemma integral_band {f : TimeGroup G → ℝ} (hf : ∀ z, z ∉ S.band G → f z = 0) :
    ∫ z, f z ∂(S.μ G) = ∫ z, f z ∂kappa G :=
  setIntegral_eq_integral_of_forall_compl_eq_zero hf

end Scene

variable {I : Type} (U : UFrame I)
  (G : I → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] [∀ i, CompactSpace (G i)]
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  (p : Nat.Primes)

lemma Scene.thick (S : Scene) : U.Thick (fun i => S.μ (G i)) :=
  ⟨(S.right - S.left).toNNReal, Eventually.of_forall fun _ => (S.mass _).le⟩

lemma thick_axis : U.Thick (fun i => phaseMeasure (G i) p) :=
  ⟨(logPrime p).toNNReal, Eventually.of_forall fun _ => (phaseMeasure_univ ..).le⟩


lemma thick_pair : U.Thick (fun i => legMeasure (G i) p) := by
  refine ⟨(logPrime p).toNNReal * (logPrime p).toNNReal, Eventually.of_forall fun i => ?_⟩
  dsimp only [legMeasure]
  rw [← Set.univ_prod_univ, Measure.prod_prod, phaseMeasure_univ, ENNReal.coe_mul]
  exact le_rfl

lemma Scene.slide (S : Scene) :
    U.Slide (fun i => S.μ (G i)) (fun i => kappa (G i)) (fun _ => id) :=
  .of_map_le 1 (Eventually.of_forall fun _ => ⟨measurable_id,
    by rw [Measure.map_id, ENNReal.coe_one, one_smul]; exact Measure.restrict_le_self⟩)

lemma slide_fst :
    U.Slide (fun i => legMeasure (G i) p) (fun i => phaseMeasure (G i) p) (fun _ => Prod.fst) :=
  .of_map_le (logPrime p).toNNReal (Eventually.of_forall fun _ => ⟨measurable_fst,
    by rw [legMeasure, Measure.map_fst_prod, phaseMeasure_univ]; exact le_rfl⟩)

lemma slide_snd :
    U.Slide (fun i => legMeasure (G i) p) (fun i => phaseMeasure (G i) p) (fun _ => Prod.snd) :=
  .of_map_le (logPrime p).toNNReal (Eventually.of_forall fun _ => ⟨measurable_snd,
    by rw [legMeasure, Measure.map_snd_prod, phaseMeasure_univ]; exact le_rfl⟩)

lemma slide_leg [∀ i, SecondCountableTopology (G i)] (φ : ∀ i, G i) (n : ℤ) :
    U.Slide (fun i => legMeasure (G i) p) (fun i => kappa (G i)) (fun i => phaseLeg (φ i) n) :=
  .of_map_le (logPrime p).toNNReal (Eventually.of_forall fun _ =>
    ⟨(continuous_phaseLeg ..).measurable, map_phaseLeg_le p _ n⟩)

end OAI.NumberTheory.Langlands.BlochKato.Assay
