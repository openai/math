module

public import OAI.NumberTheory.Langlands.CompactBasic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Rademacher

/-!
# Regularity of continuous homomorphisms

We use only coordinates at the identity.

1. In local coordinates, small powers grow linearly, by strict
   differentiability. In particular, no small subgroups.
2. Comparing linear growth in source and target, a continuous
   homomorphism is locally Lipschitz.
3. Therefore differentiable somewhere by Rademacher, hence smooth.
-/

open Function Filter Metric Topology
open scoped ContDiff

noncomputable section

namespace OAI.GroupTheory.Langlands

/-- A coordinate germ, centred at the identity, with smooth group law. -/
public structure LieCoord (G E : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  read : G → E
  put : E → G
  read_one : read 1 = 0
  tendsto_read : Tendsto read (𝓝 1) (𝓝 0)
  tendsto_put : Tendsto put (𝓝 0) (𝓝 1)
  read_put : ∀ᶠ x in 𝓝 0, read (put x) = x
  put_read : ∀ᶠ a in 𝓝 1, put (read a) = a
  smooth_mul : ContDiffAt ℝ ∞ (fun p : E × E ↦ read (put p.1 * put p.2)) 0
  smooth_sub : ContDiffAt ℝ ∞ (fun p : E × E ↦ read ((put p.1)⁻¹ * put p.2)) 0

namespace LieCoord

open NumberTheory.Langlands

variable {G E : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] (C : LieCoord G E)

public lemma put_zero : C.put 0 = 1 := by simpa [C.read_one] using C.put_read.self_of_nhds

private def op (p : E × E) := C.read (C.put p.1 * C.put p.2)
private def delta (p : E × E) := C.read ((C.put p.1)⁻¹ * C.put p.2)

private lemma add_estimate :
    ∀ᶠ p : G × G in 𝓝 (1, 1),
      ‖C.read (p.1 * p.2) - C.read p.1 - C.read p.2‖ ≤ (1 / 2 : ℝ) * ‖C.read p.2‖ := by
  let L := fderiv ℝ C.op 0
  have d : HasStrictFDerivAt C.op L 0 := C.smooth_mul.hasStrictFDerivAt (by simp)
  let i := ContinuousLinearMap.inr ℝ E E
  have e : L.comp i = ContinuousLinearMap.id ℝ E := by
    have do' : HasFDerivAt C.op L (i 0) := by rw [i.map_zero]; exact d.hasFDerivAt
    apply (do'.comp _ i.hasFDerivAt).unique
    apply (hasFDerivAt_id _).congr_of_eventuallyEq
    filter_upwards [C.read_put] with x hx
    change C.read (C.put 0 * C.put x) = x
    rwa [C.put_zero, one_mul]
  have e' x : L (0, x) = x := DFunLike.congr_fun e x
  let l := 𝓝 ((1 : G), (1 : G))
  have t1 : Tendsto Prod.fst l (𝓝 1) := continuous_fst.tendsto _
  have t2 : Tendsto Prod.snd l (𝓝 1) := continuous_snd.tendsto _
  have v := C.tendsto_read.comp t1
  have t : Tendsto (fun p ↦ ((C.read p.1, C.read p.2), (C.read p.1, (0 : E)))) l (𝓝 (0, 0)) :=
    (v.prodMk_nhds (C.tendsto_read.comp t2)).prodMk_nhds (v.prodMk_nhds tendsto_const_nhds)
  filter_upwards [t.eventually (d.isLittleO.bound (show 0 < (1 / 2 : ℝ) by norm_num)),
    t1.eventually C.put_read, t2.eventually C.put_read] with p hp h1 h2
  simpa [op, h1, h2, C.put_zero, e', Prod.norm_def] using hp

private structure Small (U : Set G) : Prop where
  n : U ∈ 𝓝 1
  local_est : ∀ a ∈ U, ∀ b ∈ U,
    ‖C.read (a * b) - C.read a - C.read b‖ ≤ (1 / 2 : ℝ) * ‖C.read b‖
  good : ∀ a ∈ U, ∀ b ∈ U,
    C.put (C.read (a * b)) = a * b ∧ ‖C.read (a * b)‖ ≤ 1

private lemma small [IsTopologicalGroup G] {V : Set G} (hV : V ∈ 𝓝 1) :
    ∃ U ⊆ V, C.Small U := by
  have t : Tendsto (fun p : G × G ↦ p.1 * p.2) (𝓝 (1, 1)) (𝓝 1) := by
    simpa using continuous_mul.tendsto ((1 : G), (1 : G))
  have h : ∀ᶠ a in 𝓝 1, ‖C.read a‖ ≤ 1 :=
    C.tendsto_read.norm.eventually (ge_mem_nhds (by simp))
  have e := C.add_estimate.and (t.eventually (C.put_read.and h))
  rw [nhds_prod_eq] at e
  obtain ⟨s, hs, t, ht, p⟩ := mem_prod_iff.mp e
  exact ⟨_, Set.inter_subset_left, inter_mem hV (inter_mem hs ht),
    fun a ha b hb ↦ (@p (a,b) ⟨ha.2.1, hb.2.2⟩).1,
    fun a ha b hb ↦ (@p (a,b) ⟨ha.2.1, hb.2.2⟩).2⟩

namespace Small

variable {C} {U : Set G}

private lemma estimate (h : C.Small U) {a} (ha : a ∈ U) {n : ℕ} (hn : ∀ i < n, a ^ i ∈ U) :
    ‖C.read (a ^ n) - (n : ℝ) • C.read a‖ ≤ n * ‖C.read a‖ / 2 := by
  induction n with
  | zero => simp [C.read_one]
  | succ n ih =>
    have l := h.local_est _ (hn n (Nat.lt_succ_self _)) _ ha
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    convert! norm_add_le_of_le l (ih (fun i hi ↦ hn _ (by omega))) using 1
    · congr 1; abel
    · ring

private lemma bounds (h : C.Small U) {a} (ha : a ∈ U) {n : ℕ} (hn : ∀ i < n, a ^ i ∈ U) :
    C.put (C.read (a ^ n)) = a ^ n ∧
    ‖C.read (a ^ n)‖ ≤ 2 * (n * ‖C.read a‖) ∧ n * ‖C.read a‖ ≤ 2 := by
  have g : C.put (C.read (a ^ n)) = a ^ n ∧ ‖C.read (a ^ n)‖ ≤ 1 := by
    cases n with
    | zero => simp [C.read_one, C.put_zero]
    | succ n =>
      rw [pow_succ]
      exact h.good _ (hn n (Nat.lt_succ_self _)) _ ha
  have e := abs_le.mp ((abs_norm_sub_norm_le ..).trans (h.estimate ha hn))
  rw [norm_smul, Real.norm_natCast] at e
  exact ⟨g.1, by linarith, by linarith [g.2]⟩

private lemma trivial_of_powers (h : C.Small U) {a} (ha : ∀ n : ℕ, a ^ n ∈ U) : a = 1 := by
  have hm : a ∈ U := by simpa using ha 1
  have hz : C.read a = 0 := by
    by_contra hn
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / ‖C.read a‖)
    exact ((div_lt_iff₀ (by positivity)).mp hn).not_ge
      (h.bounds hm (fun i (_ : i < n) ↦ ha i)).2.2
  simpa [hz, C.put_zero] using (h.bounds hm (fun i (_ : i < 1) ↦ ha i)).1.symm

end Small

variable [IsTopologicalGroup G]

include C in
public lemma isLie : IsLie G := by
  obtain ⟨U, -, h⟩ := C.small univ_mem
  exact IsLie.of_zpow h.n fun _ ha ↦ h.trivial_of_powers (fun n ↦ by simpa using ha n)

private lemma compare :
    ∀ᶠ p : G × G in 𝓝 (1, 1),
      dist (C.read p.1) (C.read p.2) ≤ 2 * ‖C.read (p.1⁻¹ * p.2)‖ ∧
      ‖C.read (p.1⁻¹ * p.2)‖ ≤ 2 * dist (C.read p.1) (C.read p.2) := by
  have t : Tendsto (fun p : G × G ↦ (p.1, p.1⁻¹ * p.2)) (𝓝 (1, 1)) (𝓝 (1, 1)) := by
    simpa using (continuous_fst.prodMk (continuous_fst.inv.mul continuous_snd)).tendsto
      ((1 : G), (1 : G))
  filter_upwards [t.eventually C.add_estimate] with p hp
  rw [mul_inv_cancel_left] at hp
  have e := abs_le.mp ((abs_norm_sub_norm_le ..).trans hp)
  rw [dist_comm, dist_eq_norm]
  exact ⟨by linarith, by linarith⟩

variable {H F : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (D : LieCoord H F) (f : G →ₜ* H)

private lemma radial :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ a in 𝓝 1, ‖D.read (f a)‖ ≤ c * ‖C.read a‖ := by
  obtain ⟨V, -, hv⟩ := D.small univ_mem
  obtain ⟨U, hu, hs⟩ := C.small (f.continuous.continuousAt.preimage_mem_nhds
    (by simpa using hv.n))
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp (C.tendsto_put hs.n)
  refine ⟨4 / r, by positivity, ?_⟩
  filter_upwards [hs.n] with a ha
  by_contra! hn
  have hall (n : ℕ) : a ^ n ∈ U := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      obtain ⟨hp, hlt, -⟩ := hs.bounds ha ih
      have hi (i : ℕ) (hi : i < n) : f a ^ i ∈ V := by
        rw [← map_pow]; exact hu (ih i hi)
      have hb := (hv.bounds (a := f a) (hu ha) hi).2.2
      have hl : (4 / r) * (n * ‖C.read a‖) ≤ 2 := by
        rw [mul_left_comm]
        exact (mul_le_mul_of_nonneg_left hn.le (by positivity)).trans hb
      rw [div_mul_eq_mul_div, div_le_iff₀ hr] at hl
      have : C.read (a ^ n) ∈ closedBall 0 r :=
        mem_closedBall_zero_iff.mpr (hlt.trans (by linarith))
      rw [← hp]
      exact h this
  rw [hs.trivial_of_powers hall] at hn
  simp [C.read_one, D.read_one] at hn

private def loc (x : E) := D.read (f (C.put x))

private lemma loc_lip :
    ∃ s, IsOpen s ∧ (0 : E) ∈ s ∧ ∃ c, LipschitzOnWith c (C.loc D f) s := by
  obtain ⟨c, hc, h⟩ := C.radial D f
  have e : ∀ᶠ p : E × E in 𝓝 (0, 0),
      dist (C.loc D f p.1) (C.loc D f p.2) ≤ (4 * c) * dist p.1 p.2 := by
    let l := 𝓝 ((0 : E), (0 : E))
    have t1 : Tendsto Prod.fst l (𝓝 0) := continuous_fst.tendsto _
    have t2 : Tendsto Prod.snd l (𝓝 0) := continuous_snd.tendsto _
    have u1 := C.tendsto_put.comp t1
    have u2 := C.tendsto_put.comp t2
    have tf : Tendsto f (𝓝 1) (𝓝 1) := by simpa using f.continuous.tendsto 1
    have ts : Tendsto (fun p ↦ (C.put p.1)⁻¹ * C.put p.2) l (𝓝 1) := by
      simpa using u1.inv.mul u2
    filter_upwards [(u1.prodMk_nhds u2).eventually C.compare,
      ((tf.comp u1).prodMk_nhds (tf.comp u2)).eventually D.compare,
      ts.eventually h, t1.eventually C.read_put, t2.eventually C.read_put]
      with p hp hq he h1 h2
    simp only [comp_apply, h1, h2] at hp hq
    apply hq.1.trans
    rw [← map_inv, ← map_mul]
    have := he.trans (mul_le_mul_of_nonneg_left hp.2 hc.le)
    linarith
  rw [nhds_prod_eq] at e
  obtain ⟨s, hs, t, ht, h⟩ := mem_prod_iff.mp e
  obtain ⟨u, hu, ho, h0⟩ := _root_.mem_nhds_iff.mp (inter_mem hs ht)
  exact ⟨u, ho, h0, ⟨4 * c, by positivity⟩, lipschitzOnWith_iff_dist_le_mul.mpr
    (fun x hx y hy ↦ @h (x,y) ⟨(hu hx).1, (hu hy).2⟩)⟩

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
private lemma send : Tendsto (f ∘ C.put) (𝓝 0) (𝓝 1) := by
  simpa using (f.continuous.tendsto _).comp C.tendsto_put

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
private lemma send_loc : Tendsto (C.loc D f) (𝓝 0) (𝓝 0) :=
  D.tendsto_read.comp (C.send f)

omit [IsTopologicalGroup G] [IsTopologicalGroup H] in
private lemma loc_zero : C.loc D f 0 = 0 := by
  simp [loc, C.put_zero, D.read_one]

omit [IsTopologicalGroup H] in
private lemma identities :
    ∀ᶠ p : E × E in 𝓝 (0, 0),
      C.loc D f p.2 = D.op (C.loc D f p.1, C.loc D f (C.delta p)) ∧
      C.loc D f p.2 = D.delta (C.loc D f p.1, C.loc D f (C.op p)) := by
  let l := 𝓝 ((0 : E), (0 : E))
  have t1 : Tendsto Prod.fst l (𝓝 0) := continuous_fst.tendsto _
  have u1 := C.tendsto_put.comp t1
  have u2 := C.tendsto_put.comp (show Tendsto Prod.snd l (𝓝 0) from continuous_snd.tendsto _)
  have tm : Tendsto (fun p ↦ C.put p.1 * C.put p.2) l (𝓝 1) := by simpa using u1.mul u2
  have ts : Tendsto (fun p ↦ (C.put p.1)⁻¹ * C.put p.2) l (𝓝 1) := by simpa using u1.inv.mul u2
  have h : ∀ᶠ x in 𝓝 0, D.put (C.loc D f x) = f (C.put x) :=
    (C.send f).eventually D.put_read
  have vm : Tendsto C.op l (𝓝 0) := C.tendsto_read.comp tm
  have vs : Tendsto C.delta l (𝓝 0) := C.tendsto_read.comp ts
  filter_upwards [tm.eventually C.put_read, ts.eventually C.put_read, t1.eventually h,
    vm.eventually h, vs.eventually h] with p hm hs h1 hop hd
  constructor
  · rw [op, h1, hd, delta, hs, map_mul, map_inv, mul_inv_cancel_left]
    rfl
  · rw [delta, h1, hop, op, hm, map_mul, inv_mul_cancel_left]
    rfl

private lemma eventually_diff {V W : Type*} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedSpace ℝ V] [NormedSpace ℝ W] {g : V → W} (h : ContDiffAt ℝ ∞ g 0) :
    ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ g x := by
  filter_upwards [(h.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with x hx
  exact hx.differentiableAt (by simp)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

open _root_.MeasureTheory in
private lemma frequently_diff :
    ∃ᶠ x in 𝓝 0, DifferentiableAt ℝ (C.loc D f) x := by
  borelize E
  obtain ⟨s, hs, h0, _, h⟩ := C.loc_lip D f
  intro hn
  obtain ⟨t, ht, ho, ht0⟩ := _root_.mem_nhds_iff.mp (inter_mem (hs.mem_nhds h0) hn)
  have p : ∃ᵐ x ∂Measure.addHaar, x ∈ t :=
    frequently_ae_iff.mpr (ho.measure_pos _ ⟨_, ht0⟩).ne'
  obtain ⟨x, hx, e⟩ := (p.and_eventually h.ae_differentiableWithinAt_of_mem).exists
  exact (ht hx).2 ((e (ht hx).1).differentiableAt (hs.mem_nhds (ht hx).1))

private lemma diff :
    DifferentiableAt ℝ (C.loc D f) 0 := by
  let v := C.loc D f
  suffices h : ∀ᶠ x in 𝓝 0, DifferentiableAt ℝ v x → DifferentiableAt ℝ v 0 by
    obtain ⟨x, hx, h⟩ := ((C.frequently_diff D f).and_eventually h).exists
    exact h hx
  have t : Tendsto (fun x : E ↦ (x, (0 : E))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have u : Tendsto (fun x ↦ (v x, v x)) (𝓝 0) (𝓝 0) :=
    (C.send_loc D f).prodMk_nhds (C.send_loc D f)
  filter_upwards [C.read_put, t.eventually (eventually_diff C.smooth_mul),
    u.eventually (eventually_diff D.smooth_sub),
    t.eventually (C.identities D f).eventually_nhds] with x hx hc hd he hv
  let m (y) := C.op (x, y)
  have hm : DifferentiableAt ℝ m 0 :=
    hc.comp (f := fun y ↦ (x, y)) 0 (differentiableAt_const _ |>.prodMk differentiableAt_id)
  have m0 : m 0 = x := by simp [m, op, C.put_zero, hx]
  let w (y) := (v x, v (m y))
  have hw : DifferentiableAt ℝ w 0 :=
    (differentiableAt_const _).prodMk ((show DifferentiableAt ℝ v (m 0) by rwa [m0]).comp _ hm)
  have hk : DifferentiableAt ℝ D.delta (w 0) := by unfold w; rw [m0]; exact hd
  apply (hk.comp _ hw).congr_of_eventuallyEq
  filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he] with y hy
  exact hy.2

public lemma regular :
    ContDiffAt ℝ ∞ (fun x ↦ D.read (f (C.put x))) 0 := by
  let v := C.loc D f
  change ContDiffAt ℝ ∞ v 0
  rw [contDiffAt_infty]
  intro n
  induction n with
  | zero =>
    obtain ⟨s, hs, h0, _, h⟩ := C.loc_lip D f
    rw [Nat.cast_zero, contDiffAt_zero]
    exact ⟨_, hs.mem_nhds h0, h.continuousOn⟩
  | succ n ih =>
    rw [Nat.cast_succ, contDiffAt_succ_iff_hasFDerivAt]
    let A x := fderiv ℝ (fun y ↦ C.delta (x, y)) x
    let B t := fderiv ℝ (fun z ↦ D.op (t, z)) 0
    let L := fderiv ℝ v 0
    have hn : (n : ℕ∞ω) + 1 ≤ ∞ := by rw [← Nat.cast_succ]; exact WithTop.coe_le_coe.mpr le_top
    have ha : ContDiffAt ℝ n A 0 :=
      ContDiffAt.fderiv (f := fun x y ↦ C.delta (x, y)) C.smooth_sub contDiffAt_id hn
    have hb : ContDiffAt ℝ n B (v 0) := by
      rw [show v 0 = 0 from C.loc_zero D f]
      exact ContDiffAt.fderiv (f := fun t z ↦ D.op (t, z)) D.smooth_mul contDiffAt_const hn
    refine ⟨fun x ↦ (B (v x)).comp (L.comp (A x)), ?_,
      (hb.comp _ ih).clm_comp (contDiffAt_const.clm_comp ha)⟩
    simp only [← Filter.eventually_iff_exists_mem]
    have t : Tendsto (fun x : E ↦ (x, x)) (𝓝 0) (𝓝 0) := tendsto_id.prodMk_nhds tendsto_id
    have u : Tendsto (fun x ↦ (v x, (0 : F))) (𝓝 0) (𝓝 0) :=
      (C.send_loc D f).prodMk_nhds tendsto_const_nhds
    filter_upwards [t.eventually (eventually_diff C.smooth_sub),
      u.eventually (eventually_diff D.smooth_mul),
      t.eventually (C.identities D f).eventually_nhds] with x hc hd he
    let m y := C.delta (x, y)
    let g z := D.op (v x, z)
    have mx : m x = 0 := by simp [m, delta, C.read_one]
    have hm : HasFDerivAt m (A x) x :=
      (hc.comp (f := fun y ↦ (x, y)) x ((differentiableAt_const _).prodMk differentiableAt_id)).hasFDerivAt
    have hv : HasFDerivAt v L (m x) := by rw [mx]; exact (C.diff D f).hasFDerivAt
    have hg : HasFDerivAt g (B (v x)) ((v ∘ m) x) := by
      rw [comp_apply, mx, show v 0 = 0 from C.loc_zero D f]
      exact (hd.comp (f := fun z ↦ (v x, z)) 0
        ((differentiableAt_const _).prodMk differentiableAt_id)).hasFDerivAt
    apply (hg.comp _ (hv.comp _ hm)).congr_of_eventuallyEq
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually he] with y hy
    exact hy.1

end LieCoord

end OAI.GroupTheory.Langlands
