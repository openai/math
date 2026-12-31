module

public import OAI.NumberTheory.Langlands.FlagReadout
public import OAI.NumberTheory.Langlands.EnergyGrading
public import OAI.NumberTheory.Langlands.Degree.DegreeMesh

/-!
# Grading and tight cells
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped ENNReal NNReal
open _root_.MeasureTheory Set

namespace Degree

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (D : Degree L)

open _root_.Filter Topology

theorem ge_finite_of_step {F : Score L} (hf : F.FiniteStep)
    (h : D.lovasz F ≠ ⊥) (t) : D (F.ge t) ≠ ⊥ := by
  let := Ranked.metricSpace L
  obtain ⟨u,_,hu,ht⟩ := (Measure.dense_of_ae (D.ae_ne_bot_ge h)).exists_seq_strictMono_tendsto t
  have lim : Tendsto (fun n => F.ge (u n)) atTop (𝓝 (F.ge t)) :=
    (F.tendsto_ge_left t).comp (tendsto_nhdsWithin_iff.mpr
      ⟨ht, .of_forall fun n => (hu n).1⟩)
  have c : IsClosed (range F.ge ∩ {x | D x ≠ ⊥}) :=
    ((show (range F.ge).Finite from hf).subset inter_subset_left).isClosed
  exact (c.mem_of_tendsto lim (.of_forall fun n => ⟨mem_range_self _,(hu n).2⟩)).2

variable {n : ℕ} (C : FlagChain L n)

theorem gridEnergy_fuel (hc : ∀ k, D (C.cut k) ≠ ⊥) :
    D.gridEnergy C = C.chainFuel D.rawP D.rawD := by
  rw [D.gridEnergy_eq C hc]
  exact Finset.sum_congr rfl fun i _ => by
    rw [D.cellFuel_eq_energy (C.le i) (hc _) (hc _),D.slice'_eq (C.le i) (hc _) (hc _)]

theorem tight_of_samples (h : C.Samples D.hn) (k) : D.Tight (C.cut k) := by
  rcases h k with e|e|⟨t,e⟩|⟨t,e⟩
  · rw [e]; exact D.tight_bot
  · rw [e]; exact D.tight_top
  · rw [← e]; exact (D.opt_hn_ge t).tight
  · rw [← e]; exact (D.opt_hn_gt t).tight

variable (hD : D.hn.L2) {s : Fin n → ℝ}

include hD

theorem chain_point (hc : ∀ k, D (C.cut k) ≠ ⊥) (hs : Antitone s) :
    C.point s ∈ D.potential.dom ∧ D.potential (C.point s) = C.readout D.rawD s :=
  D.potential_at hD (D.lovasz_point C hc hs)

theorem chain_slice (h : C.Samples D.hn) (i) :
    D.hn2.slice2 (C.le i) = (D.slice' (C.le i)).hn2 := by
  have t := D.tight_of_samples C h
  have r k := D.regular_tight hD (t k)
  apply Score2.ext
  rw [Score2.toScore_slice2,D.hn2_eq hD,hn2_eq _ (D.chain_l2 C r i),
    D.hn_slice' (C.le i) (t _) (t _)]

theorem energy_minus_flat (t : ℝ) :
    (D + flat (-t)).energy =
      ENNReal.ofReal (dist D.hn2 (.constant t) ^ 2) := by
  let X : Score2 L := .constant t
  have p : pairing D.hn2 X = D.total * t := by
    rw [Score2.pairing_eq,D.hn2_eq hD, show X.toScore = .constant t from rfl,
      Score.pair_constant,D.mean_hn]
  have q : pairing X X = rk (⊤ : L) * t * t := by
    rw [Score2.pairing_eq, show X.toScore = .constant t from rfl, Score.pair_constant,
      Score.mean_constant]
  rw [pairing] at p
  rw [pairing,dist_self] at q
  obtain ⟨l,e⟩ := D.energy_add_flat (-t) hD
  rw [← ENNReal.ofReal_toReal ((energy_ne_top _).mpr l), e, D.energy_toReal_dist hD]
  congr 1
  change _ = dist D.hn2 X ^ 2
  linarith

theorem gradingFacts : D.GradingFacts C where
  mem_point {s} hs := by
    refine ⟨fun hm k => ?_, fun hc => (D.chain_point C hD hc hs.antitone).1⟩
    have u := mem_range_self (f := C.cut) k
    rw [← C.range_ge_point hs] at u
    obtain ⟨t,e⟩ := u
    rw [← e]
    exact D.ge_finite_of_step (C.finiteStep_point s) ((D.mem_potential hD _).mp hm) t
  point_mem hc _ hs := (D.chain_point C hD hc hs).1
  point_val hc _ hs := by
    rw [(D.chain_point C hD hc hs).2]
    exact Finset.sum_congr rfl fun i _ => by rw [D.total_slice' (C.le i) (hc _) (hc _)]; rfl
  grade_mem hc := D.grade_slice_mem C hc hD
  grade_le hc _ hx := (D.grade_potential C hc hD hx).1
  grade_eq hc _ hx := (D.grade_potential C hc hD hx).2
  hn_grid h := by
    have t := D.tight_of_samples C h
    rw [D.gridEnergy_fuel C (fun k => (t k).ne_bot),D.chainFuel_tight C t]
  hn_slice := D.chain_slice C hD
  hn_point_val h _ hs := by
    have t := D.tight_of_samples C h
    rw [(D.chain_point C hD (fun k => (t k).ne_bot) hs).2,D.hn2_eq hD,Score.pair_comm,
      D.pair_point_hn C t hD hs]
  hn_residual h s hs := by
    have r k := D.regular_tight hD (D.tight_of_samples C h k)
    have a : C.Aligned D.hn2 := by rw [D.hn2_eq hD]; exact h.aligned
    rw [C.dist_sq_sum_slice _ _ a, ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
    exact Finset.sum_congr rfl fun i _ => by
      rw [D.chain_slice C hD h,C.slice2_point hs,energy_minus_flat _ (D.chain_l2 C r i)]

end Degree

end OAI.NumberTheory.Langlands
