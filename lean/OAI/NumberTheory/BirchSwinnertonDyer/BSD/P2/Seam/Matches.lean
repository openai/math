module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Density

/-!
# Matching phases and a thickness bound

Pairs are in the coordinate convention of the edge profile: first phase
minus second, degree `d` measured in the same difference convention.
Thus transporting from the second axis to the first axis on a degree
`d` will use Frobenius to the **negative** of this degree.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam
open MeasureTheory P3

variable {p : Nat.Primes}

/-- A winding carrying positive thickness. -/
def Matches (E : Seam) (z : PhasePair p) (d : ℤ) : Prop :=
  ∃ w : WeilGroup p, w.deg = d ∧ 0 < E.density z w

/-- Sufficient thickness condition, with the duration of the pins
in ordinary units. This uses an entire winding. In compensation,
it is especially easy to state for uncolored seams. -/
def Heavy (E : Seam) (a b : ℝ) (z : PhasePair p) : Prop :=
  ∃ d : ℤ, ∀ w : WeilGroup p, w.deg = d →
    Real.exp z.1.time * a / Phase.period p +
      (p : ℝ)^(-d) * Real.exp z.2.time * b / Phase.period p ≤ E.density z w

variable {E F : Seam} {z : PhasePair p} {d : ℤ} {a b : ℝ}

lemma Matches.mono (h : E.Matches z d) (le : E ≤ F) :
    F.Matches z d :=
  let ⟨_,e,h⟩ := h
  ⟨_,e,h.trans_le (density_mono le ..)⟩

lemma Matches.spoke (h : E.Matches z d) :
    ∃ g, 0 < E ⟨z.1.time - z.2.time + d * Phase.period p,g⟩ := by
  obtain ⟨w,rfl,m⟩ := h
  rw [density_pos] at m
  exact ⟨_, by rwa [← Phase.label_t z w]⟩

lemma Matches.transpose (h : E.Matches z d) :
    E.transpose.Matches z.swap (-d) := by
  obtain ⟨w,rfl,h⟩ := h
  refine ⟨w⁻¹, rfl, ?_⟩
  rw [density_transpose]
  exact mul_pos (zpow_pos (by exact_mod_cast p.2.pos) _) h

@[simp] lemma transpose_matches_swap :
    E.transpose.Matches z.swap d ↔ E.Matches z (-d) :=
  ⟨fun h => by simpa using h.transpose, fun h => by simpa using h.transpose⟩

lemma measurableSet_matches (E : Seam) (p : Nat.Primes) (d : ℤ) :
    MeasurableSet {z : PhasePair p | E.Matches z d} := by
  rw [← compl_compl {z : PhasePair p | E.Matches z d}]
  apply MeasurableSet.compl
  have ld : IsLocallyConstant (WeilGroup.deg (p := p)) :=
    (IsLocallyConstant.of_discrete id).comp_continuous WeilGroup.continuous_deg
  simp only [Matches,_root_.Set.compl_ofPred, not_exists]
  refine EdgeProfile.measurableSet_all_loc ?_ ?_
  · exact (ld.prodMk E.density_loc_all).comp (fun x z => ¬ (x.1 = d ∧ 0 < x.2 z))
  · intro w
    by_cases h : w.deg = d
    · simp only [h,true_and]
      exact (measurableSet_lt (measurable_const (a := 0))
        (E.measurable_density measurable_id (measurable_const (a := w)))).compl
    · simp [h]

lemma measurableSet_any_matches (E : Seam) (p : Nat.Primes) :
    MeasurableSet {z : PhasePair p | ∃ d, E.Matches z d} := by
  rw [_root_.Set.ofPred_exists]
  exact MeasurableSet.iUnion (measurableSet_matches E p)

lemma measurableSet_only_matches (E : Seam) (p : Nat.Primes) (d : ℤ) :
    MeasurableSet {z : PhasePair p | ∀ k, E.Matches z k → k = d} := by
  rw [_root_.Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro k
  apply MeasurableSet.imp (measurableSet_matches ..)
  by_cases h : k = d <;> simp [h]

lemma heavy_of_spoke {R t : ℝ} (hb : 0 ≤ b)
    (ht : t = z.1.time - z.2.time + d * Phase.period p)
    (hr : -R ≤ t)
    (h : ∀ g, (a + Real.exp R * b) / Phase.period p ≤ E ⟨t,g⟩) :
    E.Heavy a b z := by
  refine ⟨d, fun w hw => ?_⟩
  rw [← hw, ← Phase.label_t] at ht
  have eqn : (p : ℝ) ^ (-d) * Real.exp z.2.time =
      Real.exp z.1.time * Real.exp (-t) := by
    rw [← Real.exp_add, ← Real.exp_log (zpow_pos
      (show (0:ℝ) < p by exact_mod_cast p.2.pos) (-d)), ← Real.exp_add,
      Real.log_zpow, ht, Phase.label_t, hw]
    simp only [Phase.period, Int.cast_neg]
    ring_nf
  rw [eqn, density]
  calc
    _ = Real.exp z.1.time * ((a + Real.exp (-t) * b) / Phase.period p) := by ring
    _ ≤ Real.exp z.1.time * ((a + Real.exp R * b) / Phase.period p) := by
        have := Phase.period_pos p
        gcongr
        linarith
    _ ≤ _ := by
        subst t
        exact mul_le_mul_of_nonneg_left (h _) (Real.exp_nonneg _)

lemma measurableSet_heavy (E : Seam) (p : Nat.Primes) (a b : ℝ) :
    MeasurableSet {z : PhasePair p | E.Heavy a b z} := by
  simp only [Heavy, _root_.Set.ofPred_exists]
  refine MeasurableSet.iUnion fun d => ?_
  refine EdgeProfile.measurableSet_all_loc ?_ ?_
  · have ld : IsLocallyConstant (WeilGroup.deg (p := p)) :=
      (IsLocallyConstant.of_discrete id).comp_continuous WeilGroup.continuous_deg
    exact (ld.prodMk E.density_loc_all).comp (fun x z => x.1 = d →
      Real.exp z.1.time * a / Phase.period p +
        (p : ℝ)^(-d) * Real.exp z.2.time * b / Phase.period p ≤ x.2 z)
  · intro w
    apply MeasurableSet.imp
    · by_cases h : w.deg = d <;> simp [h]
    · exact measurableSet_le (by fun_prop) (by fun_prop)

lemma Heavy.mono (h : E.Heavy a b z) (le : E ≤ F) : F.Heavy a b z :=
  let ⟨_,h⟩ := h
  ⟨_,fun w e => (h w e).trans <| density_mono le ..⟩

lemma Heavy.bound (h : E.Heavy a b z) :
    ∃ d : ℤ,
      Real.exp z.1.time * a / Phase.period p +
        (p : ℝ)^(-d) * Real.exp z.2.time * b / Phase.period p ≤
        ∫ w in {w : WeilGroup p | w.deg = d}, E.density z w := by
  obtain ⟨d,h⟩ := h
  refine ⟨d, ?_⟩
  have hc := WeilGroup.isCompact_deg (p := p) d
  simpa [measureReal_def, WeilGroup.volume_deg] using
    setIntegral_ge_of_const_le_real (μ := volume) hc.measurableSet
      hc.measure_ne_top h
      ((E.density_loc z).continuous.continuousOn.integrableOn_compact hc)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam
