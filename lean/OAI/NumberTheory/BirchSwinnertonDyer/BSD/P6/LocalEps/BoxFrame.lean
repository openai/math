module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Box.BoxOps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Frame
public import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Expand in one tensor slot
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps

variable (p : Nat.Primes)

open IsUltrametricDist Filter Topology

namespace Box

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace ℚ_[p] X] [NormedSpace ℚ_[p] Y]

section

variable [CompleteSpace Y] [IsUltrametricDist Y]

def probe (f : X →L[ℚ_[p]] ℚ_[p]) : Box X Y →L[ℚ_[p]] Y :=
  lift p ((ContinuousLinearMap.lsmul ℚ_[p] ℚ_[p]).comp f)

@[simp] lemma probe_tmul (f : X →L[ℚ_[p]] ℚ_[p]) (x : X) (y : Y) :
    probe p f (tmul x y) = f x • y := by
  rw [probe, lift_tmul]; rfl

lemma probe_norm_le (f : X →L[ℚ_[p]] ℚ_[p]) : ‖probe (Y := Y) p f‖ ≤ ‖f‖ := by
  refine op_le p _ (norm_nonneg _) ?_
  intro x y
  rw [probe_tmul, ← mul_assoc, norm_smul]
  exact mul_le_mul_of_nonneg_right (f.le_opNorm _) (norm_nonneg _)

variable {c : ℝ} {ι : Type} {e : ι → X}

lemma probe_coord_le (h : Frame p c e) (i) (z : Box X Y) :
    ‖e i‖ * ‖probe p (h.coord i) z‖ ≤ c * ‖z‖ := by
  rw [mul_comm, ← le_div_iff₀ (norm_pos_iff.mpr (h.ne i)), ← div_mul_eq_mul_div]
  refine ((probe p (h.coord i)).le_opNorm z).trans ?_
  exact mul_le_mul_of_nonneg_right ((probe_norm_le ..).trans (h.norm_coord i)) (norm_nonneg _)

lemma expand [IsUltrametricDist X] (h : Frame p c e) (z : Box X Y) :
    HasSum (fun i => tmul (e i) (probe p (h.coord i) z)) z := by
  refine tendsto_dense (fun s z => ∑ i ∈ s, tmul (e i) (probe p (h.coord i) z))
    (by simp [tmul_add, Finset.sum_add_distrib]) h.one_le ?_ _ dense ?_ z
  · exact fun _ z => norm_sum_le_of_forall_le_of_nonneg (mul_nonneg h.pos.le (norm_nonneg _))
      (fun i _ => (norm_tmul_le ..).trans (probe_coord_le p h i z))
  rintro _ ⟨t, rfl⟩
  change HasSum _ _
  induction t with
  | tmul x y =>
    change HasSum _ (tmul x y)
    let l := (mkL (X := X) (Y := Y) p).flip y
    have := (h.hasSum x).map l l.cont
    rw [← tmul]
    simpa [l, Function.comp_def, tmul_smul_right p] using this
  | add _ _ i j =>
    simpa [tmul_add] using i.add j

lemma ext_probe [IsUltrametricDist X] {z z' : Box X Y}
    (h : ∀ f : X →L[ℚ_[p]] ℚ_[p], probe p f z = probe p f z') : z = z' := by
  obtain ⟨_, e, F⟩ := Frame.exists_frame p X one_lt_two
  exact (expand p F z).unique (by simpa [h] using expand p F z')

end

section

variable [NormedAddCommGroup Z] [NormedSpace ℚ_[p] Z]

lemma probe_map [CompleteSpace Y] [CompleteSpace Z] [IsUltrametricDist Y]
    [IsUltrametricDist Z] (g : Y →L[ℚ_[p]] Z) (f : X →L[ℚ_[p]] ℚ_[p]) (t : Box X Y) :
    probe p f (map p (.id _ _) g t) = g (probe p f t) := by
  revert t; exact ext_cont (by fun_prop) (by fun_prop) (by simp) (by simp) (by simp)

variable [CompleteSpace Y] [CompleteSpace Z] [IsUltrametricDist X] [IsUltrametricDist Y]
    [IsUltrametricDist Z]

lemma le_map (g : Y →L[ℚ_[p]] Z) {d : ℝ} (hd : 0 ≤ d)
    (lb : ∀ y, ‖y‖ ≤ d * ‖g y‖) (t : Box X Y) :
    ‖t‖ ≤ d * ‖map p (.id _ _) g t‖ := by
  let z := map p (.id _ _) g t
  suffices ∀ c > 1, ‖t‖ ≤ d * (c * ‖z‖) by
    have hi : (1:ℝ) ∈ closure (Set.Ioi (1:ℝ)) := by simp
    have hf : IsClosed {c | ‖t‖ ≤ d * (c * ‖z‖)} := isClosed_le continuous_const (by fun_prop)
    exact (show ‖t‖ ≤ d * (1 * ‖z‖) from (closure_minimal this hf) hi).trans (by rw [one_mul])
  intro c hc
  obtain ⟨_,e,h⟩ := Frame.exists_frame p X hc
  refine le_of_tendsto' ((expand p h t).norm) ?_
  have := h.pos
  intro s
  refine norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun i _ => (norm_tmul_le ..).trans ?_)
  refine (mul_le_mul_of_nonneg_left (lb _) (norm_nonneg _)).trans ?_
  rw [← probe_map, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (probe_coord_le p h i z) hd

lemma map_mem (g : Y →L[ℚ_[p]] Z) {d : ℝ} (hd : 0 ≤ d)
    (lb : ∀ y, ‖y‖ ≤ d * ‖g y‖) (t : Box X Z)
    (h : ∀ f, probe p f t ∈ Set.range g) :
    t ∈ Set.range (map p (.id _ X) g) := by
  have ah : AntilipschitzWith ⟨d,hd⟩ (map p (.id _ X) g) := by
    rw [antilipschitzWith_iff_le_mul_dist]
    intro x y; rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact le_map p g hd lb _
  obtain ⟨_,e,E⟩ := Frame.exists_frame p X one_lt_two
  refine (ah.isClosed_range (map p _ g).uniformContinuous).mem_of_tendsto
    (expand p E t) (Eventually.of_forall fun s => ?_)
  choose y hy using h
  exact ⟨∑ i ∈ s, tmul (e i) (y (E.coord i)), by simp [hy]⟩

end

end Box

/-- Topological projectivity with arbitrarily small norm loss. -/
lemma exists_lift {X Y Z : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedAddCommGroup Z]
    [NormedSpace ℚ_[p] X] [NormedSpace ℚ_[p] Y] [NormedSpace ℚ_[p] Z]
    [IsUltrametricDist X] [IsUltrametricDist Y] [CompleteSpace Y]
    (f : X →L[ℚ_[p]] Z) (g : Y →L[ℚ_[p]] Z) (d : ℝ) (hd : 0 ≤ d)
    (H : ∀ x, ∃ y, g y = f x ∧ ‖y‖ ≤ d * ‖x‖)
    (c : ℝ) (hc : 1 < c) :
    ∃ l : X →L[ℚ_[p]] Y, (∀ x, g (l x) = f x) ∧ ‖l‖ ≤ d * c := by
  obtain ⟨_,e,E⟩ := Frame.exists_frame p X hc
  choose y eq le using fun i => H (e i)
  let l := E.extend y
  refine ⟨l, ?_, E.op_le _ hd (by simpa [l, E.extend_e y le] using le)⟩
  have : g.comp l = f := E.ext fun i => by simp [l, E.extend_e y le, eq]
  intro x
  exact DFunLike.congr_fun this x

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps
