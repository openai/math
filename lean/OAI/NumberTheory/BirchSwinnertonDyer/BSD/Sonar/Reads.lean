module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Tile

/-!
# Approximation by phase functions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar

open BSDSpec.Sonar MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate

variable {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
variable [MeasurableSpace E] [MeasurableSpace F]
variable {x x' : ℝ → E} {z z' : Ω → E} {y : ℝ → F} {w : Ω → F} {l : Filter ℝ}

/-- Common continuous approximants in all finite Lp norms;
on the left we use unit intervals. The filter applies to their starting points.
With `⊤` the estimates must work on *every* unit interval. -/
structure ReadsAt (l : Filter ℝ) (x : ℝ → E) (z : Ω → E) : Prop where
  left : Measurable x
  right : Measurable z
  approx {p : ℕ} (hp : p ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Ω → E, Continuous g ∧ Pays μ p (fun ω => z ω - g ω) ε ∧
      ∀ᶠ a in l, Pays (tile a) p (fun t => x t - g (phase t)) ε

/-- A function which reads out a phase statistic in the late unit blocks.
We also ask for local boundedness from 1 to simplify small-time issues. -/
structure Reads (x : ℝ → E) (z : Ω → E) : Prop extends ReadsAt atTop x z where
  bdd (b : ℝ) : ∃ C, ∀ t ∈ Set.Icc 1 b, ‖x t‖ ≤ C

lemma ReadsAt.mono (h : ReadsAt l x z) {l' : Filter ℝ} (hl : l' ≤ l) : ReadsAt l' x z := by
  refine ⟨h.left, h.right, ?_⟩
  intro p hp ε hε
  obtain ⟨g,hg,hz,hx⟩ := h.approx hp hε
  exact ⟨g,hg,hz,hx.filter_mono hl⟩

lemma ReadsAt.perturb (h : ReadsAt l x z) (hx' : Measurable x')
    (he : ∀ {p : ℕ}, p ≠ 0 → ∀ {ε : ℝ}, 0 < ε →
      ∀ᶠ a in l, Pays (tile a) p (fun t => x' t - x t) ε) : ReadsAt l x' z := by
  refine ⟨hx', h.right, ?_⟩
  intro p hp ε hε
  obtain ⟨g,hg,hz,hx⟩ := h.approx hp (half_pos hε)
  refine ⟨g, hg, hz.weaken (by linarith), ?_⟩
  filter_upwards [hx, he hp (half_pos hε)] with a ha he
  simpa using he.add ha

lemma ReadsAt.congr (h : ReadsAt l x z) (hx' : Measurable x') (he : x =ᵐ[volume] x') :
    ReadsAt l x' z := by
  refine h.perturb hx' ?_
  intro p hp ε hε
  refine .of_forall fun a => ((pays_zero hp).weaken hε.le).congr ?_
  exact (ae_restrict_of_ae he).mono (fun t ht => (sub_eq_zero.mpr ht.symm).symm)

lemma ReadsAt.shift (h : ReadsAt l x z) {b : ℝ} {l' : Filter ℝ}
    (hl : Tendsto (· + b) l' l) :
    ReadsAt l' (fun t => x (t+b)) (fun ω => z (ω * phase b)) := by
  refine ⟨h.left.comp (by fun_prop), h.right.comp (by fun_prop), ?_⟩
  intro p hp ε hε
  obtain ⟨g,hg,hz,hx⟩ := h.approx hp hε
  refine ⟨fun ω => g (ω * phase b), by fun_prop,
    hz.comp (measurePreserving_mul_right μ (phase b)), ?_⟩
  simp only [← phase_add]
  exact (hl.eventually hx).mono fun a ha => ha.comp (tile_shift a b)

lemma Reads.shift (h : Reads x z) {b : ℝ} (hb : 0 ≤ b) :
    Reads (fun t => x (t+b)) (fun ω => z (ω * phase b)) := by
  refine ⟨h.toReadsAt.shift (tendsto_atTop_add_const_right _ _ tendsto_id), fun a => ?_⟩
  obtain ⟨C,hC⟩ := h.bdd (a+b)
  exact ⟨C, fun t ht => hC _ ⟨ht.1.trans (le_add_of_nonneg_right hb), add_le_add_left ht.2 b⟩⟩

lemma Reads.prodMk (h : Reads x z) (k : Reads y w) :
    Reads (fun t => (x t, y t)) (fun ω => (z ω, w ω)) := by
  refine ⟨⟨h.left.prodMk k.left, h.right.prodMk k.right, ?_⟩, ?_⟩
  · intro p hp ε hε
    obtain ⟨g,hg,hz,hx⟩ := h.approx hp (half_pos hε)
    obtain ⟨f,hf,hw,hy⟩ := k.approx hp (half_pos hε)
    refine ⟨_, hg.prodMk hf, (hz.prodMk hw).weaken (by linarith), ?_⟩
    filter_upwards [hx, hy] with a ha ka using (ha.prodMk ka).weaken (by linarith)
  · intro b
    obtain ⟨C,hC⟩ := h.bdd b
    obtain ⟨D,hD⟩ := k.bdd b
    exact ⟨max C D, fun t ht => max_le_max (hC t ht) (hD t ht)⟩

lemma reads_pi {ι : Type} [Fintype ι] {G : ι → Type}
    [∀ i, NormedAddCommGroup (G i)] [∀ i, MeasurableSpace (G i)]
    {x : ∀ i, ℝ → G i} {z : ∀ i, Ω → G i} (h : ∀ i, Reads (x i) (z i)) :
    Reads (fun t i => x i t) (fun ω i => z i ω) := by
  refine ⟨⟨_root_.Measurable.of_eval (fun i => (h i).left),
    _root_.Measurable.of_eval (fun i => (h i).right), ?_⟩, ?_⟩
  · intro p hp ε hε
    let d := ε / (Fintype.card ι + 1)
    have hd : ∑ _ : ι, d ≤ ε := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, d, ← mul_div_assoc]
      rw [div_le_iff₀ (by positivity)]
      linarith
    choose g hg hz hx using (fun i => (h i).approx hp (show 0 < d by positivity))
    refine ⟨_, continuous_pi hg, (pays_pi hp hz).weaken hd, ?_⟩
    filter_upwards [eventually_all.mpr hx] with a ha using (pays_pi hp ha).weaken hd
  · intro b
    choose c hc using fun i => (h i).bdd b
    refine ⟨∑ i, |c i|, fun t ht => (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => abs_nonneg (c i)))).mpr fun i => ?_⟩
    exact (hc i t ht).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (c j)) (Finset.mem_univ i)))

variable [BorelSpace E]

lemma readsAt_of_continuous (hz : Continuous z) :
    ReadsAt l (fun t => z (phase t)) z := by
  refine ⟨(hz.comp continuous_phase).measurable, hz.measurable, ?_⟩
  intro p hp ε hε
  refine ⟨z,hz,?_,.of_forall fun _ => ?_⟩ <;>
    simp only [sub_self] <;> exact (pays_zero hp).weaken hε.le

lemma reads_of_continuous (hz : Continuous z) :
    Reads (fun t => z (phase t)) z :=
  ⟨readsAt_of_continuous hz,
    fun _ => ⟨_, fun _ _ => ContinuousMap.norm_coe_le_norm ⟨z,hz⟩ _⟩⟩

lemma reads_const (c : E) : Reads (fun _ => c) (fun _ => c) :=
  reads_of_continuous continuous_const

lemma ReadsAt.neg (h : ReadsAt l x z) : ReadsAt l (fun t => -x t) (fun ω => -z ω) := by
  refine ⟨h.left.neg, h.right.neg, ?_⟩
  intro p hp ε hε
  obtain ⟨g,hg,hz,hx⟩ := h.approx hp hε
  refine ⟨_, hg.neg, ?_, ?_⟩
  · simpa [sub_eq_add_neg, add_comm] using hz.neg
  · filter_upwards [hx] with a ha
    simpa [sub_eq_add_neg, add_comm] using ha.neg

lemma Reads.neg (h : Reads x z) : Reads (fun t => -x t) (fun ω => -z ω) :=
  ⟨h.toReadsAt.neg, by simpa using h.bdd⟩

variable [ProperSpace E]

lemma ReadsAt.add (h : ReadsAt l x z) (k : ReadsAt l x' z') :
    ReadsAt l (fun t => x t + x' t) (fun ω => z ω + z' ω) := by
  refine ⟨h.left.add k.left, h.right.add k.right, ?_⟩
  intro p hp ε hε
  obtain ⟨g,hg,hz,hx⟩ := h.approx hp (half_pos hε)
  obtain ⟨f,hf,hw,hy⟩ := k.approx hp (half_pos hε)
  refine ⟨_, hg.add hf, ?_, ?_⟩
  · simpa only [add_halves, sub_add_sub_comm, Pi.add_apply] using hz.add hw
  · filter_upwards [hx,hy] with a ha ka
    simpa only [add_halves, sub_add_sub_comm, Pi.add_apply] using ha.add ka

lemma Reads.add (h : Reads x z) (k : Reads x' z') :
    Reads (fun t => x t + x' t) (fun ω => z ω + z' ω) := by
  refine ⟨h.toReadsAt.add k.toReadsAt, fun b => ?_⟩
  obtain ⟨C,hC⟩ := h.bdd b
  obtain ⟨D,hD⟩ := k.bdd b
  exact ⟨C+D, fun t ht => (norm_add_le ..).trans (add_le_add (hC t ht) (hD t ht))⟩

lemma ReadsAt.sub (h : ReadsAt l x z) (k : ReadsAt l x' z') :
    ReadsAt l (fun t => x t - x' t) (fun ω => z ω - z' ω) := by
  simpa [sub_eq_add_neg] using h.add k.neg

lemma Reads.sub (h : Reads x z) (k : Reads x' z') :
    Reads (fun t => x t - x' t) (fun ω => z ω - z' ω) := by
  simpa [sub_eq_add_neg] using h.add k.neg

lemma Reads.perturb (h : Reads x z) (hx' : Measurable x')
    (hb : ∀ b : ℝ, ∃ C, ∀ t ∈ Set.Icc 1 b, ‖x' t‖ ≤ C)
    (he : Tendsto (fun t => x' t - x t) atTop (𝓝 0)) : Reads x' z := by
  refine ⟨h.toReadsAt.perturb hx' ?_, hb⟩
  intro p hp ε hε
  have : ∀ᶠ t in atTop, ‖x' t - x t‖ ≤ ε := he.norm.eventually (ge_mem_nhds (by simpa))
  filter_upwards [eventually_forall_ge_atTop.mpr this] with a ha
  exact pays_bound hp (hx'.sub h.left).aestronglyMeasurable
    ((tile_mem a).mono fun t ht => ha t ht.1.le)

omit [BorelSpace E] in
lemma ReadsAt.cost (h : ReadsAt l x z) {p : ℕ} (hp : p ≠ 0) :
    ∃ C, Pays μ p z C ∧ ∀ᶠ a in l, Pays (tile a) p x C := by
  obtain ⟨g,hg,hz,hx⟩ := h.approx hp zero_lt_one
  let C := ‖(⟨g,hg⟩ : C(Ω,E))‖
  have hc : ∀ ω, ‖g ω‖ ≤ C := ContinuousMap.norm_coe_le_norm ⟨g,hg⟩
  refine ⟨1+C, ?_, ?_⟩
  · simpa using hz.add (pays_bound hp hg.aestronglyMeasurable (.of_forall hc))
  · filter_upwards [hx] with a ha
    simpa [Function.comp_def] using ha.add (pays_bound hp
      (hg.comp continuous_phase).aestronglyMeasurable (.of_forall fun t => hc _))

lemma Reads.tiles (h : Reads x z) {p : ℕ} (hp : p ≠ 0) :
    ∃ C, ∀ a : ℝ, 1 ≤ a → Pays (tile a) p x C := by
  obtain ⟨C,-,hx⟩ := h.toReadsAt.cost hp
  obtain ⟨b,hb⟩ := eventually_atTop.mp hx
  obtain ⟨D,hD⟩ := h.bdd (b+1)
  refine ⟨max C D, fun a ha => ?_⟩
  rcases le_total b a with ba | ab
  · exact (hb a ba).weaken (le_max_left ..)
  refine pays_bound hp h.left.aestronglyMeasurable ?_
  filter_upwards [tile_mem a] with t ht
  exact (hD t ⟨ha.trans ht.1.le, ht.2.trans (add_le_add_left ab 1)⟩).trans (le_max_right ..)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar
