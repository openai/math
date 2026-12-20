module
public import OAI.NumberTheory.BSD.C05.Frame.Change
public import OAI.NumberTheory.BSD.C05.Frame.Quad
import OAI.NumberTheory.BSD.C05.Gauss.Av
import Mathlib.Analysis.Convex.Integral
/-!
# Finite moment sampling

A complete bipartite family of pairs all satisfying moment bounds occurs
with fixed positive probability for each fixed frame size, independently
of the cutoff on the moments. Thus we can impose further conditions taking
total expected error small.
-/
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.GFrame.Cov.Sample
open MeasureTheory
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private structure Kernel (f : X → ℝ) : Prop where
  meas : Measurable f
  pos : ∀ x, 0 ≤ f x
  le : ∀ x, f x ≤ 1

private theorem Kernel.int {f : X → ℝ} (h : Kernel f) {μ : Measure X} [IsFiniteMeasure μ] :
    Integrable f μ :=
  .of_bound h.meas.aestronglyMeasurable 1 (.of_forall fun x => by
    simpa [abs_of_nonneg (h.pos x)] using h.le x)

private theorem Kernel.comp {f : X → ℝ} (h : Kernel f) {q : Y → X} (hq : Measurable q) :
    Kernel (fun y => f (q y)) :=
  ⟨h.meas.comp hq, fun _ => h.pos _, fun _ => h.le _⟩

private def clone (f : X × Y → ℝ) (m : ℕ) : ((Fin m → Y) × X) → ℝ :=
  fun z => ∏ i, f (z.2, z.1 i)

private theorem Kernel.cloned {f : X × Y → ℝ} (h : Kernel f) (m : ℕ) :
    Kernel (clone f m) where
  meas := Finset.measurable_fun_prod _ fun i _ => h.meas.comp (by fun_prop)
  pos _ := Finset.prod_nonneg fun _ _ => h.pos _
  le _ := Finset.prod_le_one₀ (fun _ _ => h.pos _) (fun _ _ => h.le _)

variable {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem clone_mass {f : X × Y → ℝ} (h : Kernel f) (m : ℕ) :
    (∫ z, f z ∂μ.prod ν) ^ m ≤
      ∫ z, clone f m z ∂(Measure.pi (fun _ => ν)).prod μ := by
  have hi : Integrable f (μ.prod ν) := h.int
  have hj : Integrable (clone f m) ((Measure.pi (fun _ => ν)).prod μ) := (h.cloned m).int
  rw [integral_prod _ hi, integral_prod_symm _ hj]
  have ee (x) : (∫ y, clone f m (y,x) ∂(Measure.pi (fun _ => ν))) = (∫ y, f (x,y) ∂ν) ^ m := by
    simpa [clone] using (integral_fintype_prod_eq_pow (ι := Fin m) (μ := ν) fun y => f (x,y))
  simp_rw [ee]
  refine (convexOn_pow m).map_integral_le (by fun_prop) isClosed_Ici
    (.of_forall fun _ => Set.mem_Ici.mpr $ integral_nonneg fun _ => h.pos _) hi.integral_prod_left ?_
  exact hj.integral_prod_right.congr (.of_forall ee)

private theorem bipartite (m : ℕ) {f : X × Y → ℝ} (h : Kernel f)
    (hf : 1/2 ≤ ∫ z, f z ∂μ.prod ν) (ε : ℝ) (hε : 0 ≤ ε)
    (err : (Fin m → X × Y) → ℝ)
    (he : Integrable err (.pi fun _ => μ.prod ν)) (he0 : ∀ z, 0 ≤ err z)
    (hs : (∫ z, err z ∂(.pi fun _ => μ.prod ν)) < ε * (((1/2)^m)^m)) :
    ∃ z, err z < ε ∧ ∀ i j, f ((z i).1, (z j).2) ≠ 0 := by
  let g := clone (clone f m) m
  let t := MeasurableEquiv.arrowProdEquivProdArrow X Y (Fin m)
  have hg : Kernel (g ∘ t) := ((h.cloned m).cloned m).comp t.measurable
  obtain ⟨z,hz⟩ : ∃ z, err z < ε * g (t z) := by
    by_contra! hge
    apply hs.not_ge
    refine le_trans ?_ (integral_mono (hg.int.const_mul ε) he hge)
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hε
    change _ ≤ ∫ z, g (MeasurableEquiv.arrowProdEquivProdArrow X Y (Fin m) z)
      ∂(Measure.pi fun _ => μ.prod ν)
    rw [(measurePreserving_arrowProdEquivProdArrow ..).integral_comp']
    refine le_trans ?_ (clone_mass (h.cloned m) m)
    refine pow_le_pow_left₀ (by positivity) ?_ _
    exact (pow_le_pow_left₀ (by norm_num) hf m).trans (clone_mass h m)
  refine ⟨z,hz.trans_le (mul_le_of_le_one_right hε (hg.le z)), fun i j => ?_⟩
  have hp := right_ne_zero_of_mul ((he0 z).trans_lt hz).ne'
  change (∏ i, ∏ j, f ((z i).1, (z j).2)) ≠ 0 at hp
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left] at hp
  exact hp i j

private theorem pick (m K : ℕ) (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε)
    (T : ℕ → X × Y → ℝ) (hT : ∀ k, Measurable (T k)) (h0 : ∀ k z, 0 ≤ T k z)
    (hI : ∀ k, Integrable (T k) (μ.prod ν))
    (mom : ∀ k, 1 ≤ k → k ≤ K → av (μ.prod ν) (T k) ≤ C * (8 * k : ℝ) ^ (2*k))
    (err : (Fin m → X × Y) → ℝ)
    (he : Integrable err (.pi fun _ => μ.prod ν)) (he0 : ∀ z, 0 ≤ err z)
    (hs : av (.pi fun _ => μ.prod ν) err < ε * (((1/2)^m)^m)) :
    ∃ z, err z < ε ∧ ∀ k, 1 ≤ k → k ≤ K → ∀ i j,
      T k ((z i).1, (z j).2) < (16 * (C+1) * k : ℝ) ^ (2*k) := by
  let cost (k : ℕ) := (16 * (C+1) * k : ℝ) ^ (2*k)
  let r (k : ℕ) (z) := T k z / cost k
  have rI (k) : Integrable (r k) (μ.prod ν) := (hI k).div_const _
  have rp (k z) : 0 ≤ r k z := div_nonneg (h0 _ _) (by unfold cost; positivity)
  let s := Finset.Ico 1 (K+1)
  have cost_pos (k) (hk : k ∈ s) : 0 < cost k := by
    have hk' : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    unfold cost; positivity

  let raw z := 1 - ∑ k ∈ s, r k z
  let f z := max (raw z) 0
  have h : Kernel f :=
    ⟨by unfold f raw r; fun_prop,
     fun _ => le_max_right _ _,
     fun z => max_le (sub_le_self _ (Finset.sum_nonneg fun _ _ => rp _ z)) zero_le_one⟩
  have base : 1/2 ≤ ∫ z, f z ∂μ.prod ν := by
    have ri : Integrable (fun z => ∑ k ∈ s, r k z) (μ.prod ν) := integrable_finsetSum s fun _ _ => rI _
    have iraw : Integrable raw (μ.prod ν) := (integrable_const _).sub ri
    refine le_trans ?_ (integral_mono iraw h.int fun _ => le_max_left _ _)
    unfold raw
    rw [integral_sub (integrable_const _) ri, integral_const, probReal_univ, one_smul,
      integral_finsetSum _ (fun _ _ => rI _), le_sub_comm]
    have geo : ∑ k ∈ s, (1/4 : ℝ) ^ k ≤ 1 - 1/2 := by
      unfold s
      rw [geom_sum_Ico (by norm_num) (by omega), div_le_iff_of_neg (by norm_num)]
      linarith only [pow_nonneg (show (0:ℝ) ≤ 1 / 4 by norm_num) (K+1)]
    refine le_trans (Finset.sum_le_sum fun k hk => ?_) geo
    unfold r
    rw [integral_div, ← av_eq (hI k), div_le_iff₀ (cost_pos k hk)]
    obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hk
    refine (mom k hl (by omega)).trans ?_
    have ck : C ≤ (C+1) ^ (2*k) := by
      have : C + 1 ≤ (C+1) ^ (2*k) := le_self_pow₀ (by linarith) (by omega)
      linarith
    refine (mul_le_mul_of_nonneg_right ck (by positivity)).trans (le_of_eq ?_)
    rw [← mul_pow]
    unfold cost
    rw [pow_mul, pow_mul, ← mul_pow]
    congr 1
    ring
  rw [av_eq he] at hs
  obtain ⟨z,g,hf⟩ := bipartite m h base ε hε.le err he he0 hs
  refine ⟨z,g,fun k hl hu i j => ?_⟩
  have hk : k ∈ s := Finset.mem_Ico.mpr ⟨hl,by omega⟩
  let u := ((z i).1,(z j).2)
  have : 0 < raw u := lt_of_not_ge fun hle => hf i j (max_eq_right hle)
  have lt : r k u < 1 := lt_of_le_of_lt (Finset.single_le_sum (fun i _ => rp i u) hk)
    (sub_pos.mp this)
  exact (div_lt_one (cost_pos k hk)).mp lt

/-!
## Deterministic frame selection

Given a sequence of experiments on random frames (after input substitutions),
finitely many errors with vanishing first moments, and bounds on all fixed
moments for a single column pair, find a deterministic sequence of frames
(after taking a subsequence). Allow a density constraint in the original
input space.
-/

set_option synthInstance.maxSize 512
open Filter Topology
variable {m : ℕ} {ι : ℕ → Type}
variable (L : ∀ n, Setup (ι n))

public structure Error (e : ∀ n, Frame (ι n) m → ℝ) : Prop where
  nonneg : ∀ n z, 0 ≤ e n z
  cont : ∀ n, Continuous (e n)
  int : ∀ n, Integrable (fun z => e n ((L n).change.onFrame z)) (cols _ m)
  small : Tendsto (fun n => av (cols _ m) (fun z => e n ((L n).change.onFrame z))) atTop (𝓝 0)

public structure Moments (C : ℝ) (T : ∀ n, ℕ → Pair (ι n) → ℝ) : Prop where
  nonneg : ∀ n k z, 0 ≤ T n k z
  cont : ∀ n k, Continuous (T n k)
  int : ∀ n k, Integrable (fun z => T n k ((L n).change.map z)) (base _)
  bound : ∀ k, 1 ≤ k → ∀ᶠ n in atTop,
    av (base _) (fun z => T n k ((L n).change.map z)) ≤ C * (8 * k : ℝ) ^ (2*k)

variable {L} {C : ℝ} {T : ∀ n, ℕ → Pair (ι n) → ℝ}
variable {D : ∀ n, Set (Frame (ι n) m)}

private theorem often {e : ∀ n, Frame (ι n) m → ℝ} (he : Error L e)
    (hC : 0 < C) (hm : Moments L C T) (hd : ∀ n, Dense (D n)) (K : ℕ) :
    ∀ᶠ n in atTop, ∃ F ∈ D n, e n F < 1 / (K + 1 : ℝ) ∧
      ∀ k ∈ Finset.Icc 1 K, ∀ i j,
        T n k ((F i).1, (F j).2) < (16 * (C+1) * k : ℝ) ^ (2*k) := by
  have bounds : ∀ᶠ n in atTop, ∀ k ∈ Finset.Icc 1 K,
      av (base _) (fun z => T n k ((L n).change.map z)) ≤ C * (8*k : ℝ) ^ (2*k) :=
    (Finset.eventually_all _).mpr fun k hk => hm.bound k (Finset.mem_Icc.mp hk).1
  let ε : ℝ := 1 / (K + 1 : ℝ)
  have hε : 0 < ε := by unfold ε; positivity
  have hp : 0 < ε * (((1/2)^m)^m) := by positivity
  filter_upwards [he.small.eventually (gt_mem_nhds hp), bounds] with n hn h
  obtain ⟨z,hz,hT⟩ := pick m K C ε hC hε (fun k u => T n k ((L n).change.map u))
    (fun k => ((hm.cont n k).comp ((L n).change.map.continuous_of_finiteDimensional)).measurable)
    (fun _ _ => hm.nonneg ..) (hm.int n) (fun k a b => h k (Finset.mem_Icc.mpr ⟨a,b⟩))
    _ (he.int n) (fun _ => he.nonneg ..) hn
  let F := (L n).change.onFrame z
  have dens := mem_closure_iff_frequently.mp (hd n F)
  refine (dens.and_eventually ?_).exists
  refine Filter.Eventually.and
    ((he.cont n).continuousAt.eventually_lt continuousAt_const hz)
    ((Finset.eventually_all _).mpr fun k hk => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_)
  have hc : Continuous (fun y : Frame (ι n) m => T n k ((y i).1, (y j).2)) :=
    (hm.cont n k).comp (by fun_prop)
  obtain ⟨a,b⟩ := Finset.mem_Icc.mp hk
  exact hc.continuousAt.eventually_lt continuousAt_const (x₀ := F) (hT k a b i j)

public theorem select {α : Type*} [Finite α] (E : α → ∀ n, Frame (ι n) m → ℝ)
    (he : ∀ a, Error L (E a)) (hC : 0 < C) (hm : Moments L C T) (hd : ∀ n, Dense (D n)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F : ∀ n, Frame (ι (φ n)) m,
      (∀ n, F n ∈ D (φ n)) ∧
      (∀ a, Tendsto (fun n => E a (φ n) (F n)) atTop (𝓝 0)) ∧
      (∀ k, 1 ≤ k → ∀ᶠ n in atTop, ∀ i j,
        T (φ n) k ((F n i).1, (F n j).2) ≤ (16 * (C+1) * k : ℝ) ^ (2*k)) := by
  let := Fintype.ofFinite α
  let e n z := ∑ a, E a n z
  have h : Error L e :=
    { nonneg := fun _ _ => Finset.sum_nonneg fun a _ => (he a).nonneg ..
      cont := fun _ => continuous_finsetSum _ fun a _ => (he a).cont _
      int := fun _ => integrable_finsetSum _ fun a _ => (he a).int _
      small := by
        simp_rw [e,av_sum]
        simpa only [Finset.sum_const_zero] using
          tendsto_finsetSum Finset.univ (fun a _ => (he a).small) }
  obtain ⟨φ,g,hφ⟩ := extraction_forall_of_eventually (often h hC hm hd)
  choose F hF using hφ
  refine ⟨φ,g,F,fun n => (hF n).1, ?_, ?_⟩
  · intro a
    refine squeeze_zero (fun _ => (he a).nonneg ..) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_trans (Finset.single_le_sum (fun b _ => (he b).nonneg ..) (Finset.mem_univ a))
      (hF n).2.1.le
  · intro k hk
    exact (eventually_ge_atTop k).mono fun n hn i j =>
      ((hF n).2.2 k (Finset.mem_Icc.mpr ⟨hk,hn⟩) i j).le

/-! Interpolating estimates at the deterministic frames -/

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
variable {V : ℕ → Type*} [∀ n, SeminormedAddCommGroup (V n)] [∀ n, NormedSpace ℝ (V n)]

public theorem uniform {q : ∀ n, P → V n} (hq : ∀ n, Quad (q n))
    (small : ∀ i, Tendsto (fun n => ‖q n (QGrid.point P i)‖) atTop (𝓝 0))
    (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, ‖x‖ ≤ R → ‖q n x‖ ≤ ε := by
  have p := QGrid.cost_pos P R
  have hp := div_pos hε p
  have g : ∀ᶠ n in atTop, ∀ i, ‖q n (QGrid.point P i)‖ ≤ ε / QGrid.cost P R :=
    eventually_all.mpr fun i => (small i).eventually (ge_mem_nhds hp)
  filter_upwards [g] with n hn x hx
  exact ((hq n).bound hp.le hn hx).trans (mul_div_cancel₀ _ p.ne').le

public theorem uniform₂ {q : ∀ n, P → P → V n}
    (hl : ∀ n y, Quad (fun x => q n x y)) (hr : ∀ n x, Quad (q n x))
    (small : ∀ i j, Tendsto (fun n => ‖q n (QGrid.point P i) (QGrid.point P j)‖) atTop (𝓝 0))
    (R ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖q n x y‖ ≤ ε := by
  have p := QGrid.cost_pos P R
  have hp := div_pos hε p
  have g : ∀ᶠ n in atTop, ∀ i y, ‖y‖ ≤ R → ‖q n (QGrid.point P i) y‖ ≤ ε / QGrid.cost P R :=
    eventually_all.mpr fun i => uniform (fun n => hr n _) (small i) R _ hp
  filter_upwards [g] with n hn x y hx hy
  exact ((hl n y).bound hp.le (fun _ => hn _ _ hy) hx).trans (mul_div_cancel₀ _ p.ne').le

public theorem bound_bilin {j : Type*} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (B : (j → ℝ) →ₗ[ℝ] (j → ℝ) →ₗ[ℝ] E) (F : Frame j m) {C R : ℝ}
    (h : ∀ i k, ‖B (F i).1 (F k).2‖ ≤ C)
    {s : Pair (Fin m)} (hs : ‖s‖ ≤ R) :
    ‖B (run F s).1 (run F s).2‖ ≤ m * (R * (m * (R * C))) := by
  have hR : 0 ≤ R := (norm_nonneg _).trans hs
  rw [Prod.norm_def] at hs
  rw [run_def]
  dsimp only
  rw [map_sum B, LinearMap.sum_apply,
    show (m : ℝ) * (R * (m * (R * C))) = ∑ _ : Fin m, R * (m * (R * C)) by simp]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, norm_smul]
  refine mul_le_mul ((norm_le_pi_norm _ _).trans (max_le_iff.mp hs).1) ?_ (norm_nonneg _) hR
  rw [map_sum, show (m : ℝ) * (R * C) = ∑ _ : Fin m, R * C by simp]
  refine norm_sum_le_of_le _ fun k _ => ?_
  rw [map_smul, norm_smul]
  exact mul_le_mul ((norm_le_pi_norm _ _).trans (max_le_iff.mp hs).2)
    (h i k) (norm_nonneg _) hR

end OAI.NumberTheory.BSD.GFrame.Cov.Sample
