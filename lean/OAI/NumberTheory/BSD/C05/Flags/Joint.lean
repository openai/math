module

public import OAI.NumberTheory.BSD.C05.Flags.Scut

/-!
# Joint law of any two flags

Upper-rectangle characterization at closed levels. Moments; interface
with ScoreLaw. Also strict levels.
-/

public section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness MeasureTheory Filter Set
open scoped Topology ENNReal

variable {X : Type*} [Flags X] {S : Set X} {x y : X}
variable {μ : Measure (X → ℝ)} {c : ℝ}

namespace OAI.NumberTheory.BSD

open MeasurableSpace

lemma ext_Ici_prod {ν ρ : Measure (ℝ × ℝ)} [IsFiniteMeasure ν]
    (h : ∀ s t, ν (Ici s ×ˢ Ici t) = ρ (Ici s ×ˢ Ici t)) : ν = ρ := by
  have hc : IsCountablySpanning (range (Ici (α := ℝ))) := by
    refine ⟨fun n => Ici (-n), fun _ => mem_range_self _, eq_univ_of_forall fun x => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    exact mem_iUnion.mpr ⟨n, by simpa using (neg_le.mpr hn.le)⟩
  obtain ⟨B, hB, hB'⟩ := hc.prod hc
  have hg : generateFrom (range (Ici (α := ℝ))) = (inferInstance : MeasurableSpace ℝ) :=
    (borel_eq_generateFrom_Ici ℝ).symm
  refine Measure.ext_of_generateFrom_of_iUnion _ B
    (generateFrom_eq_prod hg hg hc hc).symm (isPiSystem_Ici.prod isPiSystem_Ici)
    hB' hB (fun _ => measure_ne_top _ _) ?_
  rintro _ ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩
  exact h s t

private lemma score_tail (p : ScoreLaw S μ c) (h : MaxFlat S)
    (hx : x ∈ S) (hy : y ∈ S) (s t : ℝ) :
    (μ.map fun ω => (ω x, ω y)).real (Ici s ×ˢ Ici t) =
      c * len (cut x s ⊓ cut y t) := by
  have hx' := h.cut_mem hx s
  have hy' := h.cut_mem hy t
  rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    ← p.measure_seen (h.patch.inf_mem hx' hy')]
  exact measureReal_congr (((p.seen_cut hx s).inter (p.seen_cut hy t)).symm.trans
    (p.seen_inf hx' hy').symm)

lemma joint_tail (x y : X) (s t : ℝ) :
    (joint x y).real (Ici s ×ˢ Ici t) = len (cut x s ⊓ cut y t) := by
  obtain ⟨S, μ, h, p, hx, hy, e⟩ := joint_spec x y
  rw [← e, score_tail p h hx hy, one_mul]

lemma joint_tail' (x y : X) (s t : ℝ) :
    joint x y (Ici s ×ˢ Ici t) = ENNReal.ofReal (len (cut x s ⊓ cut y t)) := by
  rw [← joint_tail, ofReal_measureReal]

lemma eq_joint {ν : Measure (ℝ × ℝ)}
    (h : ∀ s t, ν (Ici s ×ˢ Ici t) = ENNReal.ofReal (len (cut x s ⊓ cut y t))) :
    ν = joint x y :=
  (ext_Ici_prod fun s t => (joint_tail' x y s t).trans (h s t).symm).symm

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.ScoreLaw.map_pair_scale (p : ScoreLaw S μ c) (h : MaxFlat S)
    (hx : x ∈ S) (hy : y ∈ S) :
    μ.map (fun ω => (ω x, ω y)) = ENNReal.ofReal c • joint x y := by
  have := p.finite
  refine ext_Ici_prod fun s t => ?_
  rw [← ofReal_measureReal, score_tail p h hx hy,
    ENNReal.ofReal_mul' (len_nonneg _), Measure.smul_apply, smul_eq_mul, joint_tail']

lemma _root_.OAI.NumberTheory.HeckeWeil.AR.ScoreLaw.map_pair (p : ScoreLaw S μ) (h : MaxFlat S)
    (hx : x ∈ S) (hy : y ∈ S) :
    μ.map (fun ω => (ω x, ω y)) = joint x y := by
  rw [p.map_pair_scale h hx hy, ENNReal.ofReal_one, one_smul]

variable (x y)

lemma joint_mass : (joint x y).real univ = rate X := by
  obtain ⟨S, μ, -, p, -, -, e⟩ := joint_spec x y
  rw [← e, map_measureReal_apply (by fun_prop) MeasurableSet.univ, preimage_univ, p.mass,
    one_mul]

lemma map_fst_joint : (joint x y).map Prod.fst = displ 0 x := by
  obtain ⟨S, μ, -, p, hx, -, e⟩ := joint_spec x y
  rw [← e, Measure.map_map (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def] using p.map_eval hx

lemma map_snd_joint : (joint x y).map Prod.snd = displ 0 y := by
  obtain ⟨S, μ, -, p, -, hy, e⟩ := joint_spec x y
  rw [← e, Measure.map_map (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def] using p.map_eval hy

lemma map_swap_joint : (joint x y).map Prod.swap = joint y x := by
  obtain ⟨S, μ, h, p, hx, hy, e⟩ := joint_spec x y
  rw [← e, Measure.map_map (by fun_prop) (by fun_prop)]
  exact p.map_pair h hy hx

lemma map_sub_joint : (joint x y).map (fun z => z.2 - z.1) = displ x y := by
  obtain ⟨S, μ, -, p, hx, hy, e⟩ := joint_spec x y
  rw [← e, Measure.map_map (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def] using p.map_diff hx hy

lemma lp_fst_joint : MemLp Prod.fst 2 (joint x y) := by
  obtain ⟨S, μ, -, p, hx, -, e⟩ := joint_spec x y
  rw [← e, memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  exact p.lp hx

lemma lp_snd_joint : MemLp Prod.snd 2 (joint x y) := by
  obtain ⟨S, μ, -, p, -, hy, e⟩ := joint_spec x y
  rw [← e, memLp_map_measure_iff (by fun_prop) (by fun_prop)]
  exact p.lp hy

lemma integrable_mul_joint : Integrable (fun z => z.1 * z.2) (joint x y) :=
  (lp_fst_joint x y).integrable_mul (lp_snd_joint x y)

lemma integral_mul_joint : (∫ z, z.1 * z.2 ∂joint x y) = pair x y := by
  obtain ⟨S, μ, -, p, hx, hy, e⟩ := joint_spec x y
  rw [← e, integral_map (by fun_prop) (by fun_prop)]
  exact (p.integral_mul hx hy).trans (one_mul _)

end OAI.NumberTheory.BSD

open OAI.NumberTheory.BSD

lemma OAI.NumberTheory.HeckeWeil.AR.MaxFlat.scut_mem (h : MaxFlat S) (hx : x ∈ S) (t : ℝ) :
    ind (scut x t) ∈ S :=
  h.closed.mem_of_tendsto ((continuous_ind.tendsto _).comp (tendsto_cut_right x t))
    (Eventually.of_forall fun s => h.cut_mem hx s)

lemma OAI.NumberTheory.HeckeWeil.AR.ScoreLaw.seen_scut (p : ScoreLaw S μ c) (h : MaxFlat S)
    (hx : x ∈ S) (t : ℝ) :
    seen (scut x t) =ᵐ[μ] {ω | t < ω x} := by
  have := p.finite
  have m := h.scut_mem hx t
  refine (ae_eq_of_ae_subset_of_measure_ge ?_ ?_
    (measurableSet_lt measurable_const (measurable_pi_apply x)).nullMeasurableSet
    (measure_ne_top _ _)).symm
  · have hr : ∀ᵐ ω ∂μ, ∀ q : ℚ, t < q → (q : ℝ) ≤ ω x → ω ∈ seen (scut x t) := by
      rw [ae_all_iff]
      intro q
      rw [ae_all_iff]
      intro ht
      exact (p.seen_cut hx q).ge.trans
        (p.seen_mono (h.cut_mem hx q) m (cut_le_scut _ ht))
    filter_upwards [hr] with ω hω
    intro (ht : t < ω x)
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn ht
    exact hω q hq hq'.le
  · rw [← ofReal_measureReal, ← ofReal_measureReal]
    apply ENNReal.ofReal_le_ofReal
    rw [p.measure_seen m]
    refine le_of_tendsto ((tendsto_cut_right x t).len.const_mul c) ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    rw [← p.measure_seen (h.cut_mem hx s), measureReal_congr (p.seen_cut hx s)]
    exact measureReal_mono fun _ hω => hs.trans_le hω

namespace OAI.NumberTheory.BSD

lemma joint_stail (x y : X) (s t : ℝ) :
    (joint x y).real (Ioi s ×ˢ Ioi t) = len (scut x s ⊓ scut y t) := by
  obtain ⟨S, μ, h, p, hx, hy, e⟩ := joint_spec x y
  have hx' := h.scut_mem hx s
  have hy' := h.scut_mem hy t
  rw [← e, map_measureReal_apply (by fun_prop) (measurableSet_Ioi.prod measurableSet_Ioi),
    ← one_mul (len _), ← p.measure_seen (h.patch.inf_mem hx' hy')]
  exact measureReal_congr (((p.seen_scut h hx s).inter (p.seen_scut h hy t)).symm.trans
    (p.seen_inf hx' hy').symm)

lemma stail_displ (x : X) (t : ℝ) :
    (displ 0 x).real (Ioi t) = len (scut x t) := by
  obtain ⟨S, μ, h, p, hx, -⟩ := joint_spec x x
  have e : μ.map (fun ω => ω x) = displ 0 x := by
    simpa using p.map_eval hx
  rw [← e, map_measureReal_apply (by fun_prop) measurableSet_Ioi,
    ← one_mul (len _), ← p.measure_seen (h.scut_mem hx t)]
  exact measureReal_congr (p.seen_scut h hx t).symm

lemma atom_displ (x : X) (t : ℝ) :
    (displ 0 x).real {t} = len (cut x t) - len (scut x t) := by
  rw [← tail_displ, ← stail_displ, ← measureReal_sdiff Ioi_subset_Ici_self measurableSet_Ioi]
  simp

lemma continuousAt_cut_iff :
    ∀ t, ContinuousAt (cut x) t ↔ displ 0 x {t} = 0 := by
  intro t
  rw [← scut_eq_cut_iff, ← measureReal_eq_zero_iff, atom_displ, sub_eq_zero]
  exact ⟨fun h => by rw [h], fun h => eq_of_len_eq (scut_le_cut _ _) h.symm⟩

end OAI.NumberTheory.BSD
