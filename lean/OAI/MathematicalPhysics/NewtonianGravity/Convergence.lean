module

public import OAI.MathematicalPhysics.NewtonianGravity.EstimatesDefs
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import OAI.MathematicalPhysics.NewtonianGravity.Bound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# $C^k$ convergence on neighborhoods

This is convergence with every derivative (through order `k`) uniformly on
**one neighborhood**, independent of derivative order and tolerance.
In finite-dimensional source the criterion `CConv.of_pt` is convenient:
on some fixed neighborhood with the desired regularity, each derivative
needs only to have the expected combined limit (`l ×ˢ 𝓝 y`) at every point.
This is what we use to prove stability under composition.
-/

public section
noncomputable section

open Set Filter Metric
open scoped ContDiff Topology

namespace OAI.MathematicalPhysics.NewtonianGravity

variable {E F G H ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  {k k' : ℕ∞ω} {l : Filter ι} {x : E}
  {f f' : ι → E → F} {p p' : E → F}

/-! ### Basic API -/

theorem eventually_prod_uniform_right {X : Type*} {m : Filter X} {P : ι × X → Prop} :
    (∀ᶠ z in l ×ˢ m, P z) ↔ ∃ s ∈ m, ∀ᶠ i in l, ∀ y ∈ s, P (i,y) := by
  rw [eventually_prod_iff]
  constructor
  · rintro ⟨_, ha, _, hb, h⟩
    exact ⟨_, hb, ha.mono fun _ hi _ hy => h hi hy⟩
  · rintro ⟨s, hs, h⟩
    exact ⟨_, h, _, eventually_mem_set.mpr hs, fun {_} hi {_} hy => hi _ hy⟩

theorem CConv.of_le (h : CConv k l x f p) (h' : k' ≤ k) : CConv k' l x f p := by
  obtain ⟨s, hs, hp, hf, hb⟩ := h
  exact ⟨s, hs, fun y hy => (hp y hy).of_le h',
    hf.mono fun _ hi y hy => (hi y hy).of_le h', fun j hj => hb j (hj.trans h')⟩

theorem CConv.reindex {ι' : Type*} {l' : Filter ι'} {s : ι' → ι}
    (h : CConv k l x f p) (hs : Tendsto s l' l) : CConv k l' x (fun i => f (s i)) p := by
  obtain ⟨t, ht, hp, hf, hb⟩ := h
  exact ⟨t, ht, hp, hs.eventually hf, fun j hj ε hε => hs.eventually (hb j hj ε hε)⟩

theorem CConv.eventually (h : CConv k l x f p) :
    ∀ᶠ y in 𝓝 x, CConv k l y f p := by
  obtain ⟨s, hs, hp, hf, hb⟩ := h
  exact (eventually_eventually_nhds.mpr hs).mono fun _ hy => ⟨s, hy, hp, hf, hb⟩

theorem CConv.contDiffAt (h : CConv k l x f p) : ContDiffAt ℝ k p x := by
  obtain ⟨s, hs, hp, _⟩ := h
  exact hp _ (mem_of_mem_nhds hs)

theorem CConv.eventually_contDiffAt (h : CConv k l x f p) :
    ∀ᶠ z in l ×ˢ 𝓝 x, ContDiffAt ℝ k (f z.1) z.2 := by
  obtain ⟨s, hs, _, hf, _⟩ := h
  exact eventually_prod_uniform_right.mpr ⟨s, hs, hf⟩

theorem CConv.eventually_sub (h : CConv k l x f p) (j : ℕ) (hj : j ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in l ×ˢ 𝓝 x, CBound j (f z.1 - p) z.2 ε := by
  obtain ⟨s, hs, _, _, hb⟩ := h
  exact eventually_prod_uniform_right.mpr ⟨s, hs, hb j hj ε hε⟩

theorem CConv.eventually_bound (h : CConv k l x f p) (j : ℕ) (hj : j ≤ k) :
    ∃ M > 0, ∀ᶠ z in l ×ˢ 𝓝 x, CBound j (f z.1) z.2 M := by
  obtain ⟨M, hM⟩ := exists_gt (jNorm j p x)
  have hp := (cBound_jNorm (h.contDiffAt.of_le hj)).eventually hM
  refine ⟨1 + M, add_pos one_pos (jNorm_nonneg.trans_lt hM),
    ((h.eventually_sub j hj one_pos).and (tendsto_snd.eventually hp)).mono fun z hz => ?_⟩
  simpa only [Pi.sub_apply, sub_add_cancel] using hz.1.add hz.2

theorem CConv.tendsto (h : CConv k l x f p) :
    Tendsto (fun z => f z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (p x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp := h.contDiffAt.continuousAt (ball_mem_nhds _ (half_pos hε))
  refine ((h.eventually_sub 0 (by simp) (half_pos hε)).and (tendsto_snd hp)).mono
    fun z hz => (dist_triangle _ (p z.2) _).trans_lt ?_
  have hd : dist (f z.1 z.2) (p z.2) ≤ ε / 2 := (dist_eq_norm ..).trans_le hz.1.norm_le
  exact (add_lt_add_of_le_of_lt hd (mem_ball.mp hz.2)).trans_eq (add_halves _)

theorem CConv.tendsto_nhds (h : CConv k l x f p) :
    Tendsto (fun z => (z.1, f z.1 z.2)) (l ×ˢ 𝓝 x) (l ×ˢ 𝓝 (p x)) :=
  tendsto_fst.prodMk h.tendsto

theorem CConv.tendsto_apply (h : CConv k l x f p) {u : ι → E} (hu : Tendsto u l (𝓝 x)) :
    Tendsto (fun i => f i (u i)) l (𝓝 (p x)) :=
  h.tendsto.comp (tendsto_id.prodMk hu)

theorem CConv.tendsto_center (h : CConv k l x f p) :
    Tendsto (fun i => f i x) l (𝓝 (p x)) :=
  h.tendsto_apply tendsto_const_nhds

theorem CConv.unique [l.NeBot] (h : CConv k l x f p) (h' : CConv k l x f p') :
    p =ᶠ[𝓝 x] p' :=
  (h.eventually.and h'.eventually).mono fun _ ⟨hy, hy'⟩ =>
    tendsto_nhds_unique hy.tendsto_center hy'.tendsto_center

theorem CConv.lipschitz (h : CConv k l x f p) (hk : 1 ≤ k) :
    ∃ C > 0, ∃ r > 0, ∀ᶠ i in l, ∀ y ∈ ball x r, ∀ z ∈ ball x r,
      dist (f i y) (f i z) ≤ C * dist y z := by
  obtain ⟨C, hc, hb⟩ := h.eventually_bound 1 (by simpa only [Nat.cast_one])
  obtain ⟨s, hs, hf⟩ := eventually_prod_uniform_right.mp hb
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨C, hc, r, hr, hf.mono fun i hi y hy z hz => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le
    (fun a ha => (hi a (hrs ha)).contDiffAt.differentiableAt (by simp))
    (fun a ha => (hi a (hrs ha)).norm_fderiv_le le_rfl) hz hy

theorem CConv.congr (h : CConv k l x f p)
    (hf : ∀ᶠ z in l ×ˢ 𝓝 x, f' z.1 z.2 = f z.1 z.2)
    (hp : p' =ᶠ[𝓝 x] p) : CConv k l x f' p' := by
  obtain ⟨s, hs, hp₁, hf₁, hb⟩ := h
  obtain ⟨t, ht, he⟩ := eventually_prod_uniform_right.mp hf
  let u := {y | y ∈ s ∧ t ∈ 𝓝 y ∧ p' =ᶠ[𝓝 y] p}
  have hu : u ∈ 𝓝 x := (eventually_mem_set.mpr hs).and
    ((eventually_eventually_nhds.mpr ht).and (eventually_eventually_nhds.mpr hp))
  have he' : ∀ᶠ i in l, ∀ y ∈ u, f' i =ᶠ[𝓝 y] f i :=
    he.mono fun _ hi _ hy => mem_of_superset hy.2.1 fun _ hz => hi _ hz
  refine ⟨u, hu, fun y hy => (hp₁ y hy.1).congr_of_eventuallyEq hy.2.2,
    (hf₁.and he').mono fun _ hi y hy => (hi.1 y hy.1).congr_of_eventuallyEq (hi.2 y hy), ?_⟩
  exact fun j hj ε hε => ((hb j hj ε hε).and he').mono
    fun _ hi y hy => (hi.1 y hy.1).congr ((hi.2 y hy).sub hy.2.2)

theorem cConv_fixed (hp : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k p y) : CConv k l x (fun _ => p) p := by
  refine ⟨_, hp, fun _ hy => hy, .of_forall fun _ _ hy => hy,
    fun _ _ ε hε => .of_forall fun _ _ _ => ?_⟩
  rw [sub_self]
  exact CBound.zero.mono hε.le

theorem cConv_id : CConv k l x (fun _ y => y) (fun y => y) :=
  cConv_fixed (.of_forall fun _ => contDiffAt_id)

theorem cConv_zero : CConv k l x (fun _ _ => 0) (fun _ => (0 : F)) :=
  cConv_fixed (.of_forall fun _ => contDiffAt_const)

theorem cConv_const {a : ι → F} {b : F} (h : Tendsto a l (𝓝 b)) :
    CConv k l x (fun i _ => a i) (fun _ => b) := by
  refine ⟨univ, univ_mem, fun _ _ => contDiffAt_const,
    .of_forall fun _ _ _ => contDiffAt_const, fun j _ ε hε => ?_⟩
  exact (Metric.tendsto_nhds.mp h ε hε).mono fun i hi _ _ =>
    (CBound.const (a i - b)).mono ((dist_eq_norm ..).symm.trans_le hi.le)

theorem cConv_nat {k : ℕ} :
    CConv k l x f p ↔ ContDiffAt ℝ k p x ∧
    ∃ s ∈ 𝓝 x, ∀ ε > 0, ∀ᶠ i in l, ∀ y ∈ s, CBound k (f i - p) y ε := by
  constructor
  · rintro ⟨s, hs, hp, _, hb⟩
    exact ⟨hp x (mem_of_mem_nhds hs), s, hs, hb k le_rfl⟩
  · rintro ⟨hp, s, hs, hb⟩
    refine ⟨_, inter_mem hs (hp.eventually (by simp)), fun _ hy => hy.2,
      (hb 1 one_pos).mono fun _ hi y hy => ?_,
      fun _ hj ε hε => (hb ε hε).mono fun _ hi y hy =>
        (hi y hy.1).of_le (Nat.cast_le.mp hj)⟩
    simpa only [Pi.sub_apply, sub_add_cancel] using (hi y hy.1).contDiffAt.add hy.2

/-! ### Algebra -/

theorem CConv.prodMk {g : ι → E → G} {q : E → G}
    (hf : CConv k l x f p) (hg : CConv k l x g q) :
    CConv k l x (fun i y => (f i y, g i y)) (fun y => (p y, q y)) := by
  obtain ⟨s, hs, hp, hf, hb⟩ := hf
  obtain ⟨t, ht, hq, hg, hc⟩ := hg
  refine ⟨_, inter_mem hs ht, fun y hy => (hp y hy.1).prodMk (hq y hy.2),
    (hf.and hg).mono fun _ hi y hy => (hi.1 y hy.1).prodMk (hi.2 y hy.2), ?_⟩
  exact fun j hj ε hε => ((hb j hj ε hε).and (hc j hj ε hε)).mono
    fun _ hi y hy => ((hi.1 y hy.1).prodMk (hi.2 y hy.2)).mono (max_self ε).le

private theorem choose_eps (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, c * δ ≤ ε := by
  have h : 0 < max c 1 := lt_max_of_lt_right zero_lt_one
  exact ⟨_, div_pos hε h,
    (mul_le_mul_of_nonneg_right (le_max_left ..) (div_pos hε h).le).trans_eq
      (mul_div_cancel₀ _ h.ne')⟩

theorem CConv.clm (A : F →L[ℝ] G) (hf : CConv k l x f p) :
    CConv k l x (fun i y => A (f i y)) (fun y => A (p y)) := by
  obtain ⟨s, hs, hp, hf, hb⟩ := hf
  refine ⟨s, hs, fun y hy => A.contDiff.contDiffAt.comp y (hp y hy),
    hf.mono fun _ hi y hy => A.contDiff.contDiffAt.comp y (hi y hy),
    fun j hj ε hε => ?_⟩
  obtain ⟨δ, hd, hde⟩ := choose_eps ‖A‖ hε
  refine (hb j hj δ hd).mono fun _ hi y hy => ?_
  simpa only [Pi.sub_apply, map_sub] using! ((hi y hy).clm A).mono hde

theorem CConv.comp_clm {z : G} (A : G →L[ℝ] E) (hf : CConv k l (A z) f p) :
    CConv k l z (fun i y => f i (A y)) (fun y => p (A y)) := by
  obtain ⟨s, hs, hp, hf, hb⟩ := hf
  refine ⟨A ⁻¹' s, A.continuous.continuousAt hs, fun y hy => (hp _ hy).comp y A.contDiff.contDiffAt,
    hf.mono fun _ hi y hy => (hi _ hy).comp y A.contDiff.contDiffAt, fun j hj ε hε => ?_⟩
  obtain ⟨δ, hd, hde⟩ := choose_eps (j.factorial * max 1 ‖A‖ ^ j) hε
  rw [mul_right_comm] at hde
  refine (hb j hj δ hd).mono fun _ hi y hy => (CBound.comp' (f := A) (hi _ hy) ?_).mono hde
  simpa only [mul_one, map_sub] using ((CBound.sub_id (k := j) (x := y)).clm A)

theorem CConv.fst {f : ι → E → F × G} {p : E → F × G}
    (hf : CConv k l x f p) :
    CConv k l x (fun i y => (f i y).1) (fun y => (p y).1) :=
  hf.clm (.fst ..)

theorem CConv.snd {f : ι → E → F × G} {p : E → F × G}
    (hf : CConv k l x f p) :
    CConv k l x (fun i y => (f i y).2) (fun y => (p y).2) :=
  hf.clm (.snd ..)

theorem CConv.add (hf : CConv k l x f p) (hf' : CConv k l x f' p') :
    CConv k l x (fun i y => f i y + f' i y) (fun y => p y + p' y) :=
  (hf.prodMk hf').clm (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F)

theorem CConv.sub (hf : CConv k l x f p) (hf' : CConv k l x f' p') :
    CConv k l x (fun i y => f i y - f' i y) (fun y => p y - p' y) :=
  (hf.prodMk hf').clm (ContinuousLinearMap.fst ℝ F F - ContinuousLinearMap.snd ℝ F F)

theorem CConv.neg (hf : CConv k l x f p) :
    CConv k l x (fun i y => -f i y) (fun y => -p y) :=
  hf.clm (-ContinuousLinearMap.id ℝ F)

theorem CConv.sum {J : Type*} {s : Finset J} {f : J → ι → E → F} {p : J → E → F}
    (hf : ∀ j ∈ s, CConv k l x (f j) (p j)) :
    CConv k l x (fun i y => ∑ j ∈ s, f j i y) (fun y => ∑ j ∈ s, p j y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact cConv_zero
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self ..)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

section
variable {J : Type*} [Fintype J] {V : J → Type*}
    [∀ j, NormedAddCommGroup (V j)] [∀ j, NormedSpace ℝ (V j)]
    {f : ι → E → (j : J) → V j} {p : E → (j : J) → V j}

theorem CConv.pi
    (hf : ∀ j, CConv k l x (fun i y => f i y j) (fun y => p y j)) :
    CConv k l x f p := by
  choose s hs hp hr hb using hf
  refine ⟨⋂ j, s j, iInter_mem.mpr hs,
    fun y hy => contDiffAt_pi.mpr fun j => hp j y (mem_iInter.mp hy j),
    (eventually_all.mpr hr).mono fun _ hi y hy =>
      contDiffAt_pi.mpr fun j => hi j y (mem_iInter.mp hy j),
    fun n hn ε he => ?_⟩
  exact (eventually_all.mpr fun j => hb j n hn ε he).mono
    fun _ hi y hy => CBound.pi he.le fun j => hi j y (mem_iInter.mp hy j)

theorem CConv.apply (hf : CConv k l x f p) (j : J) :
    CConv k l x (fun i y => f i y j) (fun y => p y j) :=
  hf.clm (.proj j)

end

/-! ### Derivatives -/

private theorem iter_sub {p q : E → F} {n : ℕ}
    (hp : ContDiffAt ℝ n p x) (hq : ContDiffAt ℝ n q x) :
    iteratedFDeriv ℝ n p - iteratedFDeriv ℝ n q =ᶠ[𝓝 x] iteratedFDeriv ℝ n (p - q) :=
  ((hp.eventually (by simp)).and (hq.eventually (by simp))).mono fun _ h =>
    (iteratedFDeriv_sub_apply h.1 h.2).symm

protected theorem CConv.iteratedFDeriv (hf : CConv k l x f p) (n : ℕ) (hk : k' + n ≤ k) :
    CConv k' l x (fun i => iteratedFDeriv ℝ n (f i)) (iteratedFDeriv ℝ n p) := by
  obtain ⟨s, hs, hp, hf, hb⟩ := hf
  refine ⟨s, hs, fun y hy => (hp y hy).iteratedFDeriv_right hk,
    hf.mono fun _ hi y hy => (hi y hy).iteratedFDeriv_right hk,
    fun j hj ε hε => ?_⟩
  have hjn : (↑(j+n) : ℕ∞ω) ≤ k := (Nat.cast_add ..).trans_le
    ((add_le_add_left hj _).trans hk)
  have hn : (↑n : ℕ∞ω) ≤ k := le_add_self.trans hk
  exact (hf.and (hb (j+n) hjn ε hε)).mono fun _ h y hy =>
    ((h.2 y hy).iteratedFDeriv n le_rfl).congr
      (iter_sub ((h.1 y hy).of_le hn) ((hp y hy).of_le hn))

theorem CConv.tendsto_iteratedFDeriv (hf : CConv k l x f p) (n : ℕ) (hn : n ≤ k) :
    Tendsto (fun z => iteratedFDeriv ℝ n (f z.1) z.2) (l ×ˢ 𝓝 x) (𝓝 (iteratedFDeriv ℝ n p x)) :=
  (hf.iteratedFDeriv (k' := 0) n (by rwa [zero_add])).tendsto

protected theorem CConv.fderiv (hf : CConv k l x f p) (hk : k' + 1 ≤ k) :
    CConv k' l x (fun i => fderiv ℝ (f i)) (fderiv ℝ p) := by
  let A : (E [×1]→L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
    (continuousMultilinearCurryFin1 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap
  have hA (p : E → F) (x : E) : fderiv ℝ p x = A (iteratedFDeriv ℝ 1 p x) := by
    ext y
    change _ = continuousMultilinearCurryFin1 ℝ E F _ y
    rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    rfl
  exact ((hf.iteratedFDeriv 1 (k' := k') (by rwa [Nat.cast_one])).clm A).congr
    (.of_forall fun _ => hA ..) (.of_forall fun _ => hA ..)

private theorem cast_pred_le {j : ℕ} (h : (↑j : ℕ∞ω) ≤ k + 1) :
    (↑j.pred : ℕ∞ω) ≤ k := by
  cases j with
  | zero => simp
  | succ j =>
    have hc : AddLECancellable (1 : ℕ∞ω) :=
      (Contravariant.AddLECancellable (a := (1 : ℕ))).withTop.withTop
    rw [Nat.cast_succ] at h
    exact hc.add_le_add_iff_right.mp h

private theorem smooth_step {s : Set E} (hs : IsOpen s) (hk : k ≠ ω)
    (hp : ∀ y ∈ s, DifferentiableAt ℝ p y)
    (hd : ∀ y ∈ s, ContDiffAt ℝ k (fderiv ℝ p) y) :
    ∀ y ∈ s, ContDiffAt ℝ (k+1) p y := by
  have h : ContDiffOn ℝ (k+1) p s :=
    (contDiffOn_succ_iff_fderiv_of_isOpen hs).mpr
      ⟨fun y hy => (hp y hy).differentiableWithinAt, fun he => (hk he).elim,
        fun y hy => (hd y hy).contDiffWithinAt⟩
  exact fun _ hy => h.contDiffAt (hs.mem_nhds hy)

private theorem bound_step {r ε : ℝ} {p q : E → F} {j : ℕ}
    (hr : 0 < r) (hr' : r ≤ 1) (he : 0 < ε) (hx : dist (p x) (q x) ≤ ε/2)
    (hp : ∀ y ∈ ball x r, DifferentiableAt ℝ p y)
    (hq : ∀ y ∈ ball x r, DifferentiableAt ℝ q y)
    (hd : ∀ y ∈ ball x r, CBound j.pred (fderiv ℝ p - fderiv ℝ q) y (ε/2)) :
    ∀ y ∈ ball x r, CBound j (p - q) y ε := by
  have hdiff y hy : DifferentiableAt ℝ (p - q) y := (hp y hy).sub (hq y hy)
  have hb y (hy : y ∈ ball x r) : CBound j.pred (fderiv ℝ (p - q)) y (ε/2) :=
    (hd y hy).congr <| mem_of_superset (isOpen_ball.mem_nhds hy)
      fun z hz => fderiv_sub (hp z hz) (hq z hz)
  intro y hy
  refine (CBound.of_fderiv ((hb y hy).mono (half_le_self he.le))
    (mem_of_superset (isOpen_ball.mem_nhds hy) fun z hz => hdiff z hz)
    ?_).of_le (by cases j <;> simp)
  have hy' : ‖y - x‖ ≤ 1 := by
    rw [← dist_eq_norm]
    exact (mem_ball.mp hy).le.trans hr'
  have hl := (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le hdiff
    (fun z hz => (hb z hz).norm_le) (mem_ball_self hr) hy
  exact (norm_le_norm_sub_add _ ((p - q) x)).trans <|
    (add_le_add (hl.trans (mul_le_of_le_one_right (half_pos he).le hy'))
      ((dist_eq_norm ..).symm.trans_le hx)).trans_eq (add_halves ε)

theorem CConv.of_fderiv (hk : k ≠ ω)
    (hp : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ p y)
    (hf : ∀ᶠ z in l ×ˢ 𝓝 x, DifferentiableAt ℝ (f z.1) z.2)
    (ht : Tendsto (fun i => f i x) l (𝓝 (p x)))
    (hd : CConv k l x (fun i => fderiv ℝ (f i)) (fderiv ℝ p)) :
    CConv (k + 1) l x f p := by
  obtain ⟨s, hs, hpd, hfd, hb⟩ := hd
  obtain ⟨t, ht', hf⟩ := eventually_prod_uniform_right.mp hf
  obtain ⟨r, hr, hrst⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (inter_mem ht' hp))
  let u := ball x (min r 1)
  have hm := lt_min hr one_pos
  have us : u ⊆ s := fun _ hy => (hrst (ball_subset_ball (min_le_left ..) hy)).1
  have ut : u ⊆ t := fun _ hy => (hrst (ball_subset_ball (min_le_left ..) hy)).2.1
  have hp' : ∀ y ∈ u, DifferentiableAt ℝ p y :=
    fun _ hy => (hrst (ball_subset_ball (min_le_left ..) hy)).2.2
  refine ⟨u, ball_mem_nhds _ hm, smooth_step isOpen_ball hk hp' (fun _ hy => hpd _ (us hy)),
    (hf.and hfd).mono fun _ hi =>
      smooth_step isOpen_ball hk (fun _ hy => hi.1 _ (ut hy)) (fun _ hy => hi.2 _ (us hy)),
    fun j hj ε he => ?_⟩
  have hc := Metric.tendsto_nhds.mp ht _ (half_pos he)
  exact ((hc.and hf).and (hb _ (cast_pred_le hj) _ (half_pos he))).mono fun _ h =>
    bound_step hm (min_le_right ..) he h.1.1.le
      (fun _ hy => h.1.2 _ (ut hy)) hp' (fun _ hy => h.2 _ (us hy))

/-! ### Pointwise criterion and composition -/

theorem CConv.of_pt [FiniteDimensional ℝ E]
    (hp : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ k p y)
    (hf : ∀ᶠ z in l ×ˢ 𝓝 x, ContDiffAt ℝ k (f z.1) z.2)
    (h : ∀ᶠ y in 𝓝 x, ∀ j : ℕ, j ≤ k →
      Tendsto (fun z => iteratedFDeriv ℝ j (f z.1) z.2) (l ×ˢ 𝓝 y)
        (𝓝 (iteratedFDeriv ℝ j p y))) :
    CConv k l x f p := by
  obtain ⟨s, hs, hf⟩ := eventually_prod_uniform_right.mp hf
  obtain ⟨u, hus, ou, xu⟩ := _root_.mem_nhds_iff.mp (inter_mem hs (hp.and h))
  obtain ⟨t, ct, xt, htu⟩ := exists_compact_subset ou xu
  have hp' : ∀ y ∈ t, ContDiffAt ℝ k p y := fun _ hy => (hus (htu hy)).2.1
  have hf' : ∀ᶠ i in l, ∀ y ∈ t, ContDiffAt ℝ k (f i) y :=
    hf.mono fun _ hi _ hy => hi _ (hus (htu hy)).1
  refine ⟨t, mem_interior_iff_mem_nhds.mp xt, hp', hf', fun j hj ε he => ?_⟩
  have hb : ∀ᶠ i in l, ∀ n ∈ Iic j, ∀ y ∈ t,
      dist (iteratedFDeriv ℝ n (f i) y) (iteratedFDeriv ℝ n p y) < ε := by
    refine (eventually_all_finite (finite_Iic j)).mpr fun n hn =>
      IsCompact.ng_eventually_forall ct fun y hy => ?_
    have hnk := (Nat.cast_le.mpr (show n ≤ j from hn)).trans hj
    have ht := (hus (htu hy)).2.2 n hnk
    have hd := ht.dist (((hp' y hy).continuousAt_iteratedFDeriv hnk).tendsto.comp tendsto_snd)
    rw [dist_self] at hd
    exact hd.eventually (gt_mem_nhds he)
  refine (hf'.and hb).mono fun i hi y hy =>
    ⟨((hi.1 y hy).sub (hp' y hy)).of_le hj, fun n hn => ?_⟩
  have hnk := (Nat.cast_le.mpr hn).trans hj
  rw [iteratedFDeriv_sub_apply ((hi.1 y hy).of_le hnk) ((hp' y hy).of_le hnk),
      ← dist_eq_norm]
  exact (hi.2 n hn y hy).le

/-- Each term in Faà di Bruno is continuous in the finitely many derivatives involved. -/
private theorem taylor_comp_limit {n : ℕ}
    {a : ι → FormalMultilinearSeries ℝ E F} {b : ι → FormalMultilinearSeries ℝ F G}
    {p : FormalMultilinearSeries ℝ E F} {q : FormalMultilinearSeries ℝ F G}
    (ha : ∀ j ≤ n, Tendsto (fun i => a i j) l (𝓝 (p j)))
    (hb : ∀ j ≤ n, Tendsto (fun i => b i j) l (𝓝 (q j))) :
    Tendsto (fun i => (b i).taylorComp (a i) n) l (𝓝 (q.taylorComp p n)) := by
  refine tendsto_sub_nhds_zero_iff.mp ((Asymptotics.isLittleO_one_iff ℝ).mp ?_)
  exact FormalMultilinearSeries.taylorComp_sub_taylorComp_isLittleO
    (p₁ := b) (p₂ := fun _ => q) (q₁ := a) (q₂ := fun _ => p)
    (fun j hj => (hb j hj).norm.isBoundedUnder_le)
    (fun j hj => (Asymptotics.isLittleO_one_iff ℝ).mpr (tendsto_sub_nhds_zero_iff.mpr (hb j hj)))
    (fun j hj => (ha j hj).norm.isBoundedUnder_le)
    (fun _ _ => tendsto_const_nhds.isBoundedUnder_le)
    (fun j hj => (Asymptotics.isLittleO_one_iff ℝ).mpr (tendsto_sub_nhds_zero_iff.mpr (ha j hj)))

private theorem comp_iterated_limit {g : ι → F → G} {q : F → G}
    (hf : CConv k l x f p) (hg : CConv k l (p x) g q) (n : ℕ) (hn : n ≤ k) :
    Tendsto (fun z => iteratedFDeriv ℝ n (g z.1 ∘ f z.1) z.2) (l ×ˢ 𝓝 x)
      (𝓝 (iteratedFDeriv ℝ n (q ∘ p) x)) := by
  rw [iteratedFDeriv_comp hg.contDiffAt hf.contDiffAt hn]
  have ht := hf.tendsto_nhds
  refine (taylor_comp_limit
    (a := fun z => ftaylorSeries ℝ (f z.1) z.2)
    (b := fun z => ftaylorSeries ℝ (g z.1) (f z.1 z.2))
    ?_ ?_).congr' ?_
  · exact fun j hj => hf.tendsto_iteratedFDeriv j ((Nat.cast_le.mpr hj).trans hn)
  · exact fun j hj => (hg.tendsto_iteratedFDeriv j ((Nat.cast_le.mpr hj).trans hn)).comp ht
  · exact (hf.eventually_contDiffAt.and (ht.eventually hg.eventually_contDiffAt)).mono
      fun z h => (iteratedFDeriv_comp (f := f z.1) h.2 h.1 hn).symm

section
variable [FiniteDimensional ℝ E]

theorem CConv.comp {g : ι → F → G} {q : F → G}
    (hg : CConv k l (p x) g q) (hf : CConv k l x f p) :
    CConv k l x (fun i y => g i (f i y)) (fun y => q (p y)) := by
  have h := hf.eventually.and (hf.contDiffAt.continuousAt.eventually hg.eventually)
  exact .of_pt
    (h.mono fun y hy => hy.2.contDiffAt.comp y hy.1.contDiffAt)
    ((hf.eventually_contDiffAt.and
        (hf.tendsto_nhds.eventually hg.eventually_contDiffAt)).mono
      fun z hz => hz.2.comp z.2 hz.1)
    (h.mono fun _ hy => comp_iterated_limit hy.1 hy.2)

/-- Composition with arguments in the opposite order for elaboration. -/
theorem CConv.post {g : ι → F → G} {q : F → G}
    (hf : CConv k l x f p) (hg : CConv k l (p x) g q) :
    CConv k l x (fun i y => g i (f i y)) (fun y => q (p y)) :=
  hg.comp hf

theorem CConv.comp_left {q : F → G}
    (hf : CConv k l x f p) (hq : ∀ᶠ y in 𝓝 (p x), ContDiffAt ℝ k q y) :
    CConv k l x (fun i y => q (f i y)) (fun y => q (p y)) :=
  hf.post (cConv_fixed hq)

theorem CConv.smul {g : ι → E → ℝ} {q : E → ℝ}
    (hg : CConv k l x g q) (hf : CConv k l x f p) :
    CConv k l x (fun i y => g i y • f i y) (fun y => q y • p y) :=
  (hg.prodMk hf).comp_left (q := fun z => z.1 • z.2)
    (.of_forall fun _ => contDiffAt_fst.smul contDiffAt_snd)

section
variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {a b : ι → E → R} {u v : E → R}

theorem CConv.mul (ha : CConv k l x a u) (hb : CConv k l x b v) :
    CConv k l x (fun i y => a i y * b i y) (fun y => u y * v y) :=
  (ha.prodMk hb).comp_left (q := fun z => z.1 * z.2)
    (.of_forall fun _ => contDiffAt_fst.mul contDiffAt_snd)

theorem CConv.pow (ha : CConv k l x a u) (n : ℕ) :
    CConv k l x (fun i y => a i y ^ n) (fun y => u y ^ n) :=
  ha.comp_left (q := fun z => z ^ n)
    (.of_forall fun _ => contDiffAt_id.pow n)

end

section
variable {a b : ι → E → ℝ} {u v : E → ℝ}

theorem CConv.inv (ha : CConv k l x a u) (h : u x ≠ 0) :
    CConv k l x (fun i y => (a i y)⁻¹) (fun y => (u y)⁻¹) :=
  ha.comp_left (q := fun z => z⁻¹)
    ((eventually_ne_nhds h).mono fun _ hz => contDiffAt_id.inv hz)

theorem CConv.div (ha : CConv k l x a u) (hb : CConv k l x b v) (h : v x ≠ 0) :
    CConv k l x (fun i y => a i y / b i y) (fun y => u y / v y) := by
  simp only [div_eq_mul_inv]
  exact ha.mul (hb.inv h)

end

theorem CConv.clm_apply {g : ι → E → F →L[ℝ] G} {q : E → F →L[ℝ] G}
    (hg : CConv k l x g q) (hf : CConv k l x f p) :
    CConv k l x (fun i y => g i y (f i y)) (fun y => q y (p y)) :=
  (hg.prodMk hf).comp_left (q := fun z => z.1 z.2)
    (.of_forall fun _ => contDiffAt_fst.clm_apply contDiffAt_snd)

end

/-- Parameter specialization. Requires compactness of small balls to use one common
neighborhood for all tolerances and derivative orders. -/
theorem cConv_param [FiniteDimensional ℝ E] {g : F × E → G} {b : F} {a : ι → F}
    (hg : ∀ᶠ y in 𝓝 (b, x), ContDiffAt ℝ k g y)
    (ha : Tendsto a l (𝓝 b)) :
    CConv k l x (fun i y => g (a i, y)) (fun y => g (b, y)) :=
  ((cConv_const ha).prodMk cConv_id).comp_left (q := g) hg

/-! ### Convergence on sets -/

variable {s : Set E}

theorem CConvOn.mono (h : CConvOn k l s f p) {t : Set E} (ht : t ⊆ s) :
    CConvOn k l t f p :=
  fun _ hx => h _ (ht hx)

theorem CConvOn.of_le (h : CConvOn k l s f p) (hk : k' ≤ k) : CConvOn k' l s f p :=
  fun x hx => (h x hx).of_le hk

theorem CConvOn.reindex {ι' : Type*} {l' : Filter ι'} {a : ι' → ι}
    (h : CConvOn k l s f p) (ha : Tendsto a l' l) :
    CConvOn k l' s (fun i => f (a i)) p :=
  fun x hx => (h x hx).reindex ha

theorem CConvOn.comp [FiniteDimensional ℝ E] {t : Set F} {g : ι → F → G} {q : F → G}
    (hg : CConvOn k l t g q) (hf : CConvOn k l s f p) (hm : MapsTo p s t) :
    CConvOn k l s (fun i y => g i (f i y)) (fun y => q (p y)) :=
  fun x hx => (hg _ (hm hx)).comp (hf x hx)

theorem CConvOn.uniform (h : CConvOn k l s f p) (hs : IsCompact s) :
    ∃ U, IsOpen U ∧ s ⊆ U ∧
      (∀ y ∈ U, ContDiffAt ℝ k p y) ∧
      (∀ᶠ i in l, ∀ y ∈ U, ContDiffAt ℝ k (f i) y) ∧
      ∀ j : ℕ, j ≤ k → ∀ ε > 0, ∀ᶠ i in l, ∀ y ∈ U, CBound j (f i - p) y ε := by
  refine hs.induction_on ?_ ?_ ?_ ?_
  · exact ⟨∅, isOpen_empty, subset_rfl, fun _ h => h.elim,
      .of_forall fun _ _ h => h.elim, fun _ _ _ _ => .of_forall fun _ _ h => h.elim⟩
  · rintro _ _ hst ⟨u, ou, tu, hu⟩
    exact ⟨u, ou, hst.trans tu, hu⟩
  · rintro _ _ ⟨u, ou, su, hp, hf, hb⟩ ⟨v, ov, tv, hp', hf', hb'⟩
    refine ⟨u ∪ v, ou.union ov, union_subset_union su tv,
      fun y hy => hy.elim (hp y) (hp' y),
      (hf.and hf').mono fun _ hi y hy => hy.elim (hi.1 y) (hi.2 y), ?_⟩
    exact fun j hj ε hε => ((hb j hj ε hε).and (hb' j hj ε hε)).mono
      fun _ hi y hy => hy.elim (hi.1 y) (hi.2 y)
  · intro x hx
    obtain ⟨u, hu, hp, hf, hb⟩ := h x hx
    obtain ⟨v, vu, ov, xv⟩ := _root_.mem_nhds_iff.mp hu
    exact ⟨v, mem_nhdsWithin_of_mem_nhds (ov.mem_nhds xv), v, ov, subset_rfl, fun _ hy => hp _ (vu hy),
      hf.mono fun _ hi _ hy => hi _ (vu hy),
      fun j hj ε hε => (hb j hj ε hε).mono fun _ hi _ hy => hi _ (vu hy)⟩

/-- Diagonal sequence lemma. Note openness ensures data with nonuniform neighborhood
sizes still give convergence on a common neighborhood of each point. -/
theorem CConvOn.diagonal [FiniteDimensional ℝ E]
    {ι : Type*} {l : Filter ι} [l.NeBot] {f : ℕ → E → F} {g : ℕ → ι → E → F}
    (hf : CConvOn k atTop s f p) (hs : IsOpen s)
    (hg : ∀ n, CConvOn k l s (g n) (f n)) {P : ℕ → ι → Prop}
    (hP : ∀ n, ∀ᶠ i in l, P n i) :
    ∃ a : ℕ → ι, (∀ n, P n (a n)) ∧ CConvOn k atTop s (fun n => g n (a n)) p := by
  have := hs.locallyCompactSpace
  let K := CompactExhaustion.choice s
  let S (n : ℕ) := Subtype.val '' (K n)
  let d (n : ℕ) : ℝ := 1 / (n + 1)
  have step (n : ℕ) : ∃ i, P n i ∧
      (∀ x ∈ S n, ContDiffAt ℝ k (g n i) x) ∧
      (∀ j ∈ Iic n, (↑j : ℕ∞ω) ≤ k → ∀ x ∈ S n, CBound j (g n i - f n) x (d n)) := by
    have hs' : S n ⊆ s := by rintro _ ⟨x, _, rfl⟩; exact x.property
    obtain ⟨_, _, su, _, hr, hb⟩ := ((hg n).mono hs').uniform
      ((K.isCompact n).image continuous_subtype_val)
    have hd : 0 < d n := one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) one_pos)
    exact ((hP n).and ((hr.mono fun _ hi _ hx => hi _ (su hx)).and
      ((eventually_all_finite (finite_Iic n)).mpr fun j _ =>
        eventually_all.mpr fun hj => (hb j hj _ hd).mono fun _ hi _ hx => hi _ (su hx)))).exists
  choose a hpa hreg hb using step
  refine ⟨a, hpa, fun x hx => ?_⟩
  obtain ⟨m, hm⟩ := K.exists_mem_nhds ⟨x, hx⟩
  have hm' : S m ∈ 𝓝 x := hs.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hm
  have mono : Monotone S := fun _ _ h => image_mono (K.subset h)
  obtain ⟨_, hu, hp, _, hc⟩ := hf x hx
  refine ⟨_, inter_mem hu hm', fun _ hy => hp _ hy.1,
    (eventually_ge_atTop m).mono fun n hn _ hy => hreg n _ (mono hn hy.2),
    fun j hj ε he => ?_⟩
  have hd : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop j,
    hd.eventually (ge_mem_nhds (half_pos he)), hc j hj _ (half_pos he)]
    with n hmn hjn hd hc y hy
  have h₁ := (hb n j hjn hj y (mono hmn hy.2)).mono hd
  simpa only [Pi.sub_apply, sub_add_sub_cancel, add_halves] using! h₁.add (hc y hy.1)

end OAI.MathematicalPhysics.NewtonianGravity
