module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator.Dirichlet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Spoke
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PaddingCut
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Nulls

/-!
# Monochrome seam of the annihilating signal
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator

open P1 P2 P4 Stars Filter MeasureTheory
open scoped Classical Topology

variable {F : Level}

namespace Signal

def col (γ : F.G) (g : GQ) := if F.res g = γ then signal F else 0

lemma col_level (γ : F.G) : Function.FactorsThrough (col γ) F.res := by
  intro g g' e
  simp [col,e]

lemma col_decay (γ : F.G) (a : ℝ) :
    HasDecay a (col γ) := by
  refine ⟨fun g ↦ ?_, fun k ↦ ?_⟩
  · unfold col
    split
    · exact (signal_decay F a).smooth ()
    · exact contDiff_const
  · obtain ⟨C, hC⟩ := (signal_decay F a).bound k
    refine ⟨max C 0, fun g t ↦ ?_⟩
    unfold col
    split
    · exact le_max_of_le_left (hC () t)
    · simp

variable (γ : F.G)

def seam : Seam :=
  Seam.ofSignal (col γ) ⟨_, col_level γ⟩ ⟨1, by norm_num, col_decay γ _⟩

lemma seam_apply (z : TimeAxis) :
    seam γ z = if F.res z.g = γ then Real.exp (-(z.t/2)) * signal F z.t else 0 := by
  by_cases hz : F.res z.g = γ <;> simp [seam,col,hz]

lemma seam_decay (a : ℝ) : (seam γ).HasDecay a := by
  change HasDecay a (seam γ).signal
  simpa [seam] using col_decay γ a

lemma atLevel : (seam γ).AtLevel F :=
  Seam.atLevel_ofSignal (col_level γ)

private lemma down (g : F.G) (t : ℝ) :
    (seam γ).down F ⟨t,g⟩ = if g = γ then Real.exp (-(t/2)) * signal F t else 0 := by
  obtain ⟨g,rfl⟩ := F.surjective_res g
  rw [← seam_apply γ ⟨t,g⟩]
  exact (atLevel γ).down_resTime ⟨t,g⟩

lemma null : seam γ ∈ nulls Seam := by
  rw [Seam.mem_nulls, (atLevel γ).isNull_iff]
  intro r y hy
  rw [Profile.fourier, P1.fourier, fourierC, ← map_zero r.fourier]
  congr 1
  funext g
  simp only [Profile.signalDown, down]
  by_cases e : g = γ
  · simpa [e, center, ← mul_assoc, ← Real.exp_add] using signal_kill F r y (Nat.pos_of_ne_zero hy)
  · simp [e, laplace]

lemma mu_pos : 0 < (seam γ).mu := by
  let := Fintype.ofFinite F.G
  rw [(atLevel γ).mu_eq, TimeType.integral_eq_sum ((seam γ).integrable_down F),
    Finset.sum_eq_single_of_mem γ (Finset.mem_univ _)]
  · apply mul_pos (by positivity)
    apply lt_of_lt_of_eq (signal_positive F)
    simp [down, div_eq_mul_inv, mul_comm]
  · intro g _ hne
    simp [down, hne]

lemma nu_pos : 0 < (seam γ).nu := by
  let := Fintype.ofFinite F.G
  rw [(atLevel γ).nu_eq, TimeType.integral_eq_sum ((seam γ).integrable_R_down F),
    Finset.sum_eq_single_of_mem γ (Finset.mem_univ _)]
  · apply mul_pos (by positivity)
    rw [← integral_neg_eq_self]
    apply lt_of_lt_of_eq (signal_positive F)
    simp only [TimeType.R, down, _root_.ite_true, ← mul_assoc, ← Real.exp_add, signal_even F _]
    ring_nf
  · intro g _ hne
    simp [down, hne]

end Signal

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Annihilator
