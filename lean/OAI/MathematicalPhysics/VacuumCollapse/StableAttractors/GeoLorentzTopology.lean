module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzSlice
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCurv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas

/-!
# Stability of Lorentzian cones; temporal compact sets

Openness and coercivity by compactness on unit spheres, carrying the metric
and orientation as parameters. Closedness of signature among nonsingular
forms: reverse Cauchy passes to the limit in the presence of a timelike
vector; the resulting positivity on its orthogonal complement is strict
since the form is nonsingular. Absence of timelike vectors is ruled out by
openness of positive definiteness. Then bounded-inverse and temporal-size
compact sets and uniform estimates; elementary regularity lemmas.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set Filter Topology
open Mat

/-! ## Openness and local estimates -/

section
variable {d : ℕ} {g : Mat d} {τ σ v : X d}

private lemma sphere_pos {Y : Type} [TopologicalSpace Y] {y : Y}
    {P : Y × X d → Prop} {f : Y × X d → ℝ}
    (hP : IsClosed {z | P z}) (hf : Continuous f)
    (hp : ∀ v ≠ 0, P (y, v) → 0 < f (y, v)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b in 𝓝 y, ∀ v, ‖v‖ = 1 → P (b, v) → c < f (b, v) := by
  have compact : IsCompact {v : X d | ‖v‖ = 1} := by
    simpa [Metric.sphere] using isCompact_sphere (0 : X d) 1
  have : ∀ᶠ p in 𝓝 (0, y), ∀ v, ‖v‖ = 1 → P (p.2, v) → p.1 < f (p.2, v) := by
    apply compact.eventually_forall_of_forall_eventually
    intro v hv
    apply IsOpen.mem_nhds
    · simp only [imp_iff_not_or]
      apply IsOpen.union
      · exact (hP.preimage (continuous_fst.snd.prodMk continuous_snd)).isOpen_compl
      exact isOpen_lt continuous_fst.fst (hf.comp (continuous_fst.snd.prodMk continuous_snd))
    have ne : ‖v‖ ≠ 0 := (show ‖v‖ = 1 from hv) ▸ one_ne_zero
    exact hp v (norm_ne_zero_iff.mp ne)
  rw [nhds_prod_eq] at this
  exact (eventually_mem_nhdsWithin.and (this.curry.filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0)))).exists

private lemma unit {z : X d} (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

private lemma cbil {Y : Type*} [TopologicalSpace Y] {f : Y → Mat d} {u v : Y → X d}
    (hf : Continuous f) (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun y => (f y).bil (u y) (v y)) := by
  have c := smooth_bil.continuous.comp (hf.prodMk (hu.prodMk hv))
  exact c

lemma IsLorentz.ortho_norm_le (h : IsLorentz g) (hv : g.bil v v < 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : Mat d × X d in 𝓝 (g, v),
      ∀ z, p.1.bil z p.2 = 0 → ‖z‖^2 ≤ C * p.1.bil z z := by
  obtain ⟨c, pos, H⟩ := sphere_pos (y := (g, v)) (P := fun z => z.1.1.bil z.2 z.1.2 = 0)
    (isClosed_eq (cbil continuous_fst.fst continuous_snd continuous_fst.snd) continuous_const)
    (cbil continuous_fst.fst continuous_snd continuous_snd)
    (fun z ne e => h.pos hv ne ((h.symm.bil v z).trans e))
  refine ⟨c⁻¹, inv_pos.mpr pos, ?_⟩
  filter_upwards [H] with p hp z e
  obtain rfl | ne := eq_or_ne z 0
  · simp
  have b := hp _ (unit ne) (by rw [bil_smul_left, e, smul_zero])
  rw [bil_smul_left, bil_smul_right, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, inv_pow] at b
  rw [le_inv_mul_iff₀ pos, mul_comm, ← le_inv_mul_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr ne))]
  exact b.le

lemma IsLorentz.eventually (h : IsLorentz g) : ∀ᶠ b in 𝓝 g, b.Symm → IsLorentz b := by
  obtain ⟨v, hv⟩ := h.exists_neg
  obtain ⟨c, pos, H⟩ := h.ortho_norm_le hv
  have neg : ∀ᶠ b in 𝓝 g, b.bil v v < 0 :=
    (cbil continuous_id continuous_const continuous_const).continuousAt.eventually
      (gt_mem_nhds hv)
  filter_upwards [neg, (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually H]
    with b neg hp sym
  refine ⟨sym, v, neg, fun z ne e => ?_⟩
  exact pos_of_mul_pos_right
    ((sq_pos_of_pos (norm_pos_iff.mpr ne)).trans_le (hp z ((sym.bil z v).trans e))) pos.le

lemma Oriented.eventually (h : Oriented g τ) :
    ∀ᶠ b : Mat d × X d in 𝓝 (g, τ), b.1.Symm → Oriented b.1 b.2 := by
  have ct : Tendsto (fun b : Mat d × X d => (b.1.inv, b.2, b.2)) (𝓝 (g, τ)) (𝓝 (g.inv, τ, τ)) :=
    ((Mat.continuousAt_inv h.lorentz.det).tendsto.comp (continuous_fst.tendsto (g, τ))).prodMk_nhds
      (continuousAt_snd.tendsto.prodMk_nhds continuousAt_snd)
  have ct := smooth_bil.continuous.continuousAt.tendsto.comp ct
  filter_upwards [ct.eventually (gt_mem_nhds h.neg),
    (continuous_fst.tendsto (g, τ)).eventually h.lorentz.eventually] with b neg hb sym
  exact ⟨hb sym, neg⟩

private lemma closed_future : IsClosed
    {p : Mat d × X d × X d | Future p.1 p.2.1 p.2.2} :=
  (isClosed_le (cbil continuous_fst continuous_snd.snd continuous_snd.snd)
    continuous_const).inter (isClosed_le continuous_const
      (continuous_snd.fst.dotProduct continuous_snd.snd))

lemma Oriented.norm_le_time (h : Oriented g τ) (ht : IsTime g τ σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : Mat d × X d × X d in 𝓝 (g, τ, σ),
      ∀ u, Future b.1 b.2.1 u → ‖u‖ ≤ C * (b.2.2 ⬝ᵥ u) := by
  obtain ⟨c, pos, H⟩ := sphere_pos (y := (g, τ, σ))
    (P := fun z => Future z.1.1 z.1.2.1 z.2)
    (closed_future.preimage (continuous_fst.fst.prodMk
      (continuous_fst.snd.fst.prodMk continuous_snd)))
    (continuous_fst.snd.snd.dotProduct continuous_snd)
    (fun v ne f => h.isTime_iff.mp ht v f ne)
  refine ⟨c⁻¹, inv_pos.mpr pos, ?_⟩
  filter_upwards [H] with b hb u f
  obtain rfl | ne := eq_or_ne u 0
  · simp
  have p := hb _ (unit ne) (f.smul (by positivity))
  rw [dotProduct_smul, smul_eq_mul] at p
  rw [le_inv_mul_iff₀ pos, mul_comm, ← le_inv_mul_iff₀ (norm_pos_iff.mpr ne)]
  exact p.le

lemma Oriented.norm_le (h : Oriented g τ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ b : Mat d × X d in 𝓝 (g, τ),
      ∀ u, Future b.1 b.2 u → ‖u‖ ≤ C * (b.2 ⬝ᵥ u) := by
  obtain ⟨c, pos, H⟩ := h.norm_le_time h.isTime
  exact ⟨c, pos, ((continuous_fst.prodMk (continuous_snd.prodMk continuous_snd)).tendsto
    (g, τ)).eventually H⟩

lemma Timelike.eventually (h : Timelike g τ v) :
    ∀ᶠ b : Mat d × X d × X d in 𝓝 (g, τ, v), Timelike b.1 b.2.1 b.2.2 := by
  refine IsOpen.mem_nhds ?_ h
  exact (isOpen_lt (cbil continuous_fst continuous_snd.snd continuous_snd.snd)
    continuous_const).inter (isOpen_lt continuous_const
      (continuous_snd.fst.dotProduct continuous_snd.snd))

lemma IsTime.eventually (h : IsTime g τ σ) :
    ∀ᶠ b : Mat d × X d × X d in 𝓝 (g, τ, σ), IsTime b.1 b.2.1 b.2.2 := by
  have hd : g.det ≠ 0 := by
    intro e
    have z : g.inv = 0 := by
      apply toMatrix_injective
      rw [toMatrix_inv, toMatrix_zero, Matrix.nonsing_inv_apply_not_isUnit]
      exact fun u => u.ne_zero e
    exact Timelike.ne h (by rw [z, zero_mv, neg_zero])
  have inv := (Mat.continuousAt_inv hd).tendsto.comp (continuous_fst.tendsto (g, τ, σ))
  have mv := smooth_mv.continuous.continuousAt.tendsto.comp
    (inv.prodMk_nhds (continuous_snd.snd.tendsto (g, τ, σ)))
  exact ((continuous_fst.tendsto (g, τ, σ)).prodMk_nhds
    ((continuous_snd.fst.tendsto _).prodMk_nhds mv.neg)).eventually (Timelike.eventually h)

/-! ## Closedness -/

variable {α : Type*} {l : Filter α} [l.NeBot] {G : α → Mat d} {T V : α → X d}

lemma future_of_tendsto (hg : Tendsto G l (𝓝 g)) (ht : Tendsto T l (𝓝 τ))
    (hv : Tendsto V l (𝓝 v)) (h : ∀ᶠ a in l, Future (G a) (T a) (V a)) : Future g τ v := by
  have mem := closed_future.mem_of_tendsto (hg.prodMk_nhds (ht.prodMk_nhds hv))
  exact mem h

/-- If a nondegenerate form is bounded below on each line parallel to `v`, it can't have
`v` as a null direction (the linear term would also have to vanish). -/
private lemma strict {v : X d} (hs : g.Symm) (hd : g.det ≠ 0) (hne : v ≠ 0)
    (nn : 0 ≤ g.bil v v)
    (bound : ∀ x, ∃ b : ℝ, ∀ t : ℝ, b ≤ g.bil (x + t • v) (x + t • v)) :
    0 < g.bil v v := by
  refine lt_of_le_of_ne nn fun e => hne (mv_injective hd ?_)
  rw [mv_zero]
  funext i
  rw [← bil_axis_left]
  generalize axis (X d) i = x
  obtain ⟨b, h⟩ := bound x
  simp only [bil_add_left, bil_add_right, bil_smul_left, bil_smul_right, ← e,
    mul_zero, smul_eq_mul, add_zero, hs.bil v x] at h
  change g.bil x v = 0
  by_contra ne
  specialize h (((b - g.bil x x) / 2 - 1) / g.bil x v)
  rw [div_mul_cancel₀ _ ne] at h
  linarith only [h]

lemma isLorentz_of_tendsto (hg : Tendsto G l (𝓝 g)) (hd : g.det ≠ 0)
    (h : ∀ᶠ a in l, IsLorentz (G a)) : IsLorentz g := by
  have hs : g.Symm := isClosed_symm.mem_of_tendsto hg (h.mono fun _ hv => hv.symm)
  obtain ⟨u, hu⟩ : ∃ u, g.bil u u < 0 := by
    by_contra! nn
    have pos : g.PosDef :=
      ⟨hs, fun x ne => strict hs hd ne (nn x) fun _ => ⟨0, fun _ => nn _⟩⟩
    obtain ⟨a, hg', hp⟩ := (h.and (hg.eventually pos.eventually)).exists
    obtain ⟨u, hu⟩ := hg'.exists_neg
    exact hu.not_ge ((hp hg'.symm).nonneg u)
  have ct (x y) : Tendsto (fun a => (G a).bil x y) l (𝓝 (g.bil x y)) :=
    ((cbil continuous_id' (continuous_const (y := x))
      (continuous_const (y := y))).tendsto g).comp hg
  have cs (x) : g.bil u x ^ 2 / g.bil u u ≤ g.bil x x := by
    rw [div_le_iff_of_neg hu, mul_comm]
    refine le_of_tendsto_of_tendsto ((ct u u).mul (ct x x)) ((ct u x).pow 2) ?_
    filter_upwards [h, (ct u u).eventually (gt_mem_nhds hu)] with a hg' ha
    exact hg'.reverse_cauchy (le_of_lt ha)
  refine ⟨hs, u, hu, fun x ne e => strict hs hd ne ?_ ?_⟩
  · simpa [e] using cs x
  intro y
  refine ⟨g.bil u y ^ 2 / g.bil u u, fun t => ?_⟩
  simpa only [bil_add_right _ u, bil_smul_right, e, smul_zero, add_zero] using cs (y + t • x)

end

/-! ## Smoothness -/

variable {n : ℕ} {g : Mat (n+1)}

lemma Temporal.eventually (h : Temporal g) : ∀ᶠ b in 𝓝 g, b.Symm → Temporal b := by
  exact (tendsto_id.prodMk_nhds tendsto_const_nhds).eventually (Oriented.eventually h)

lemma Temporal.lapse_reg (h : Temporal g) : CAt ⊤ Mat.lapse g := by
  have p : 0 < -g.inv 0 0 := neg_pos.mpr h.inv_zero_neg
  exact (((smoothAt_inv h.lorentz.det).entry 0 0).neg.sqrt p.ne').inv
    (Real.sqrt_pos.mpr p).ne'

lemma Temporal.shift_reg (h : Temporal g) : CAt ⊤ Mat.shift g := by
  have t := smoothAt_inv h.lorentz.det
  exact contDiffAt_pi.mpr fun i =>
    (t.entry 0 i.succ).neg.div (t.entry 0 0) h.inv_zero_neg.ne

lemma Temporal.normal_reg (h : Temporal g) : CAt ⊤ Mat.normal g := by
  exact h.lapse_reg.neg.smul ((smoothAt_inv h.lorentz.det).mv contDiffAt_const)

lemma Mat.slice_reg (g : Mat (n+1)) : CAt ⊤ Mat.slice g := by
  have hi : CAt ⊤ id g := contDiffAt_id
  exact CAt.mat_iff.mpr fun i j => hi.entry i.succ j.succ

lemma Mat.adm_reg (p : ℝ × X n × Mat n) : CAt ⊤ (fun q => Mat.adm q.1 q.2.1 q.2.2) p := by
  have β : CAt ⊤ (fun q => q.2.1) p := contDiffAt_snd.fst
  have h : CAt ⊤ (fun q => q.2.2) p := contDiffAt_snd.snd
  apply CAt.mat_iff.mpr
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [adm, Fin.cons_zero, Fin.cons_succ, X.cons_zero, X.cons_succ]
  · exact (contDiffAt_fst.pow 2).neg.add (h.bil β β)
  · exact contDiffAt_pi.mp (h.tp.mv β) _
  · exact contDiffAt_pi.mp (h.mv β) _
  · exact h.entry _ _

lemma Temporal.temporalSize_cont (h : Temporal g) : ContinuousAt temporalSize g := by
  exact (continuousAt_id.norm.add (Mat.continuousAt_inv h.lorentz.det).norm).add
    h.lapse_reg.continuousAt

/-! ## Compact sets and uniform estimates -/

private lemma closed {Y : Type} [TopologicalSpace Y] {P : Y → Prop}
    (h : ∀ y (l : Filter Y), l.NeBot → Tendsto id l (𝓝 y) → (∀ᶠ z in l, P z) → P y) :
    IsClosed {y | P y} :=
  isClosed_of_closure_subset fun _ hy =>
    h _ _ (mem_closure_iff_nhdsWithin_neBot.mp hy)
      (tendsto_id.mono_left nhdsWithin_le_nhds) eventually_mem_nhdsWithin

lemma isCompact_lorentz (d : ℕ) (C : ℝ) :
    IsCompact {g : Mat d | IsLorentz g ∧ ‖g‖ + ‖g.inv‖ ≤ C} := by
  have ball := isCompact_closedBall (0 : Mat d) C
  obtain ⟨B, hB⟩ := ball.bddAbove_image Mat.continuous_det.abs.continuousOn
  refine ball.of_isClosed_subset (closed ?_) (fun g h => ?_)
  · intro g l hl ct ev
    have p : 1 ≤ |g.det| * B := by
      apply ge_of_tendsto (((continuous_det.tendsto _).comp ct).abs.mul_const B)
      filter_upwards [ev] with b hb
      have mem : b.inv ∈ Metric.closedBall 0 C :=
        mem_closedBall_zero_iff.mpr ((le_add_of_nonneg_left (norm_nonneg b)).trans hb.2)
      calc
        1 = |b.det| * |b.inv.det| := by
          rw [det_inv, ← abs_mul, mul_inv_cancel₀ hb.1.det, abs_one]
        _ ≤ |b.det| * B := mul_le_mul_of_nonneg_left (hB ⟨_, mem, rfl⟩) (abs_nonneg _)
    have hd : g.det ≠ 0 := by
      intro e
      rw [e, abs_zero, zero_mul] at p
      exact one_pos.not_ge p
    exact ⟨isLorentz_of_tendsto ct hd (ev.mono fun _ h => h.1), le_of_tendsto
      (ct.norm.add (((Mat.continuousAt_inv hd).tendsto.comp ct).norm))
      (ev.mono fun _ h => h.2)⟩
  · exact mem_closedBall_zero_iff.mpr ((le_add_of_nonneg_right (norm_nonneg _)).trans h.2)

lemma isCompact_temporal (n : ℕ) (C : ℝ) :
    IsCompact {g : Mat (n+1) | Temporal g ∧ temporalSize g ≤ C} := by
  have sub : {g : Mat (n+1) | Temporal g ∧ temporalSize g ≤ C} ⊆
      {g | IsLorentz g ∧ ‖g‖ + ‖g.inv‖ ≤ C} := fun g h =>
    ⟨h.1.lorentz, (le_add_of_nonneg_right h.1.lapse_pos.le).trans h.2⟩
  have compact := isCompact_lorentz (n+1) C
  refine compact.of_isClosed_subset (closed ?_) sub
  intro g l hl ct ev
  obtain ⟨hg, _⟩ := compact.isClosed.mem_of_tendsto ct (ev.mono fun _ h => sub h)
  have p : 1 ≤ -g.inv 0 0 * C^2 := by
    have lim := ((smoothAt_inv hg.det).entry 0 0).continuousAt.tendsto.comp ct
    apply ge_of_tendsto (lim.neg.mul_const _)
    filter_upwards [ev] with b hb
    have le : b.lapse ≤ C := (le_add_of_nonneg_left (by positivity)).trans hb.2
    change 1 ≤ -b.inv 0 0 * C^2
    rw [hb.1.inv_zero, neg_neg, le_inv_mul_iff₀ (pow_pos hb.1.lapse_pos _), mul_one]
    exact pow_le_pow_left₀ hb.1.lapse_pos.le le _
  have hp : 0 < -g.inv 0 0 :=
    pos_of_mul_pos_left (one_pos.trans_le p) (sq_nonneg _)
  rw [← bil_axis_axis g.inv, neg_pos] at hp
  have ht : Temporal g := ⟨hg, hp⟩
  exact ⟨ht, le_of_tendsto (ht.temporalSize_cont.tendsto.comp ct) (ev.mono fun _ h => h.2)⟩

lemma exists_uniform_of_compact {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    (h : IsCompact K) {P : ℝ → Y → Prop}
    (hp : ∀ y ∈ K, ∃ C : ℝ, ∀ᶠ z in 𝓝 y, z ∈ K → ∀ B ≥ C, P B z) :
    ∃ B : ℝ, 0 < B ∧ ∀ y ∈ K, P B y := by
  have ev : ∀ᶠ p in atTop ×ˢ 𝓝ˢ K, p.2 ∈ K → P p.1 p.2 := by
    apply h.mem_prod_nhdsSet_of_forall
    intro y hy
    obtain ⟨C, e⟩ := hp y hy
    change ∀ᶠ p in atTop ×ˢ 𝓝 y, _
    filter_upwards [tendsto_fst.eventually (eventually_ge_atTop C), tendsto_snd.eventually e]
      with p le hp hz
    exact hp hz _ le
  obtain ⟨B, pos, e⟩ := ((eventually_gt_atTop 0).and ev.curry).exists
  exact ⟨B, pos, fun y hy => subset_of_mem_nhdsSet e hy hy⟩

lemma temporal_norm_le (n : ℕ) (C : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ g : Mat (n+1), Temporal g → temporalSize g ≤ C →
      ∀ v, Future g dtCov v → ‖v‖ ≤ B * v 0 := by
  simp only [← and_imp]
  apply exists_uniform_of_compact (isCompact_temporal n C)
  intro g hg
  obtain ⟨B, _, e⟩ := Oriented.norm_le hg.1
  refine ⟨B, ?_⟩
  filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually e]
    with b eb _ B' le v f
  rw [← dtCov_dot v]
  exact (eb v f).trans (mul_le_mul_of_nonneg_right le f.2)

lemma temporal_slice_coercive (n : ℕ) (C : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ g : Mat (n+1), Temporal g → temporalSize g ≤ C →
      ∀ v : X (n+1), v 0 = 0 → ‖v‖^2 ≤ B * g.bil v v := by
  simp only [← and_imp]
  apply exists_uniform_of_compact (isCompact_temporal n C)
  intro g hg
  obtain ⟨B, pos, e⟩ := hg.1.lorentz.ortho_norm_le hg.1.normal_timelike.1
  refine ⟨B, ?_⟩
  filter_upwards [(tendsto_id.prodMk_nhds hg.1.normal_reg.continuousAt).eventually e]
    with b eb hb B' le v h
  have orth : b.bil v b.normal = 0 := by
    rw [hb.1.isMetric.symm.bil, hb.1.bil_normal, h, mul_zero]
  have nn := hb.1.lorentz.nonneg hb.1.normal_timelike.1.le hb.1.normal_timelike.ne
    ((hb.1.isMetric.symm.bil _ v).trans orth)
  exact (eb v orth).trans (mul_le_mul_of_nonneg_right le nn)

/-- Quantitative stability in the symmetric matrices. -/
lemma temporal_stable (n : ℕ) (C : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g b : Mat (n+1), Temporal g → temporalSize g ≤ C →
      b.Symm → dist b g < ε → Temporal b ∧ temporalSize b ≤ C + 1 := by
  let P (g : Mat (n+1)) := g.Symm → Temporal g ∧ temporalSize g ≤ C + 1
  have ev : ∀ᶠ d in 𝓝 0, ∀ g, Temporal g ∧ temporalSize g ≤ C → P (d + g) := by
    apply (isCompact_temporal n C).eventually_forall_of_forall_eventually
    intro g hg
    have e : ∀ᶠ b in 𝓝 g, P b := (hg.1.eventually.and
      (hg.1.temporalSize_cont.eventually
        (ge_mem_nhds (hg.2.trans_lt (lt_add_one C))))).mono fun _ h s => ⟨h.1 s, h.2⟩
    exact (continuous_add.tendsto (0, g)).eventually (by simpa using e)
  obtain ⟨ε, pos, h⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨ε, pos, fun g b t le s d => ?_⟩
  have hb := h (show dist (b - g) 0 < ε by rwa [dist_zero_right, ← dist_eq_norm]) g ⟨t, le⟩
  rw [sub_add_cancel] at hb
  exact hb s

/-! ## API for `TemporalAt` -/

namespace TemporalAt

variable {k : ℕ∞} {G : X (n+1) → Mat (n+1)} {x : X (n+1)}

lemma temporal (h : TemporalAt k G x) : Temporal (G x) := h.eventually_temporal.self_of_nhds

lemma metricAt (h : TemporalAt k G x) : MetricAt k G x := by
  exact ⟨h.smooth, h.eventually_temporal.mono fun _ t => t.isMetric.symm, h.temporal.lorentz.det⟩

lemma of_symm (hg : CAt k G x) (ht : Temporal (G x)) (hs : ∀ᶠ y in 𝓝 x, (G y).Symm) :
    TemporalAt k G x := by
  exact ⟨hg, hs.mp (hg.continuousAt.eventually ht.eventually)⟩

lemma of_metricAt (h : MetricAt k G x) (ht : Temporal (G x)) : TemporalAt k G x := by
  exact of_symm h.reg ht h.symm

lemma of_le {j : ℕ∞} (h : TemporalAt k G x) (hj : j ≤ k) : TemporalAt j G x := by
  exact ⟨h.smooth.of_le (WithTop.coe_le_coe.mpr hj), h.eventually_temporal⟩

lemma eventually (h : TemporalAt k G x) (hk : k ≠ ⊤) :
    ∀ᶠ y in 𝓝 x, TemporalAt k G y := by
  filter_upwards [h.smooth.eventually (by simpa using hk), h.eventually_temporal.eventually_nhds]
    with y hy ht
  exact ⟨hy, ht⟩

lemma smul (h : TemporalAt k G x) {f : X (n+1) → ℝ} (hf : CAt k f x) (hp : 0 < f x) :
    TemporalAt k (fun y => f y • G y) x := by
  refine ⟨hf.smul h.smooth, ?_⟩
  filter_upwards [h.eventually_temporal, hf.continuousAt.eventually (lt_mem_nhds hp)]
    with y t p
  exact t.smul p

lemma congr (h : TemporalAt k G x) {G' : X (n+1) → Mat (n+1)} (he : G' =ᶠ[𝓝 x] G) :
    TemporalAt k G' x := by
  refine ⟨h.smooth.congr_of_eventuallyEq he, ?_⟩
  filter_upwards [h.eventually_temporal, he] with y t e
  rwa [e]

end TemporalAt

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
