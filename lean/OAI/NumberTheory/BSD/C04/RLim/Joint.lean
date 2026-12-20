module

public import OAI.NumberTheory.BSD.C04.RLim.Cuts
public import OAI.NumberTheory.BSD.C04.RLim.Lower
public import OAI.NumberTheory.BSD.C05.Flags.Joint
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Limits of joint laws

Weak convergence, integral lower bounds, and convergence of integrals under
quadratic growth control with corresponding moment budget.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter
open scoped Topology

namespace OAI.NumberTheory.BSD.RLim

variable {ι : Type*} {U : Ultrafilter ι} {k : ι → ℝ}
variable {L : ι → Type*} {K : Type*} [∀ i, RankLat (L i)] [RankLat K]
variable {r : RLim U k L K} {x y : ∀ i, F (L i)} {a b : F K}

open MeasureTheory
open Set (univ) -- Ici shadowed by RLim.Ici

private def quadrants (s t : Set ℝ) : Set (Set (ℝ × ℝ)) :=
  {q | q = univ ∨ ∃ a ∈ s, ∃ b ∈ t, q = Set.Ici a ×ˢ Set.Ici b}

private lemma dense_box {s v : Set ℝ} (hs : Dense s) {x : ℝ} (h : v ∈ 𝓝 x) :
    ∃ a ∈ s, ∃ b ∈ s, a < x ∧ x < b ∧ Set.Ico a b ⊆ v := by
  obtain ⟨l, u, ⟨hl, hu⟩, h⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  obtain ⟨a, ha, ha₀, ha₁⟩ := hs.exists_between hl
  obtain ⟨b, hb, hb₀, hb₁⟩ := hs.exists_between hu
  exact ⟨a, ha, b, hb, ha₁, hb₀, fun _ hy => h ⟨ha₀.trans_le hy.1, hy.2.trans hb₁⟩⟩

private lemma resolves {s t : Set ℝ} (hs : Dense s) (ht : Dense t) :
    Resolves (quadrants s t) := by
  classical
  rintro ⟨x, y⟩ w hw
  obtain ⟨u, hu, v, hv, h⟩ := mem_nhds_prod_iff.mp hw
  obtain ⟨a, ha, b, hb, ha', hb', hu⟩ := dense_box hs hu
  obtain ⟨c, hc, d, hd, hc', hd', hv⟩ := dense_box ht hv
  let Q {a c} (h : a ∈ s) (k : c ∈ t) : quadrants s t :=
    ⟨_, Or.inr ⟨a, h, c, k, rfl⟩⟩
  refine ⟨{Q ha hc, Q hb hc, Q ha hd}, ?_⟩
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq, Q, Set.mem_prod,
    Set.mem_Ici, ha'.le, hc'.le, hb'.not_ge, hd'.not_ge, true_and, false_and,
    true_iff, false_iff]

  constructor
  · refine mem_nhds_prod_iff.mpr ⟨_, Ico_mem_nhds ha' hb', _, Ico_mem_nhds hc' hd', ?_⟩
    rintro z ⟨hz, hz'⟩
    exact ⟨⟨hz.1, hz'.1⟩, fun h => hz.2.not_ge h.1, fun h => hz'.2.not_ge h.2⟩
  · rintro z ⟨⟨hx, hy⟩, hx', hy'⟩
    exact h ⟨hu ⟨hx, lt_of_not_ge fun h => hx' ⟨h, hy⟩⟩,
      hv ⟨hy, lt_of_not_ge fun h => hy' ⟨hx, h⟩⟩⟩

private lemma quadrants_inter {s t : Set ℝ} :
    ∀ p ∈ quadrants s t, ∀ q ∈ quadrants s t, p ∩ q ∈ quadrants s t := by
  have m {s : Set ℝ} {a b} (ha : a ∈ s) (hb : b ∈ s) : a ⊔ b ∈ s :=
    (le_total a b).elim (fun h => by rwa [sup_eq_right.mpr h]) (fun h => by rwa [sup_eq_left.mpr h])
  intro p hp q hq
  rcases hp with rfl | ⟨a, ha, b, hb, rfl⟩
  · rwa [Set.univ_inter]
  rcases hq with rfl | ⟨c, hc, d, hd, rfl⟩
  · rw [Set.inter_univ]; exact Or.inr ⟨_, ha, _, hb, rfl⟩
  rw [Set.prod_inter_prod, Set.Ici_inter_Ici, Set.Ici_inter_Ici]
  exact Or.inr ⟨_, m ha hc, _, m hb hd, rfl⟩

lemma dense_cut (a : F K) : Dense {t | ContinuousAt (cut a) t} :=
  Measure.dense_of_ae (μ := volume) (ae_iff.mpr ((countable_cut a).measure_zero _))

lemma tendsto_total (r : RLim U k L K) :
    Tendsto (fun i => k i * total (L i)) U (𝓝 (total K)) := by
  simpa only [total, r.lim_top] using r.tendsto_len (fun _ => ⊤)

lemma tendsto_rate (r : RLim U k L K) :
    Tendsto (fun i => k i * rate (F (L i))) U (𝓝 (rate (F K))) := by
  simp only [rate_F]; exact r.tendsto_total

namespace FLim

variable {f : ℝ × ℝ → ℝ}

lemma lower_joint (hx : r.FLim x a) (hy : r.FLim y b)
    (hc : Continuous f) (hn : ∀ z, 0 ≤ f z)
    (hf : Integrable f (joint a b)) (hi : ∀ i, Integrable f (joint (x i) (y i))) :
    Lower U (fun i => k i * ∫ z, f z ∂joint (x i) (y i)) (∫ z, f z ∂joint a b) := by
  refine lower_integral (Or.inl rfl) ?_ quadrants_inter
    (resolves (dense_cut a) (dense_cut b)) r.nonneg ?_ hc hn hf hi
  · rintro _ (rfl | ⟨_, _, _, _, rfl⟩)
    · exact MeasurableSet.univ
    · exact measurableSet_Ici.prod measurableSet_Ici
  · rintro _ (rfl | ⟨s, hs, t, ht, rfl⟩)
    · simp only [joint_mass]; exact r.tendsto_rate
    · simp only [joint_tail]
      rw [← hx.lim_cut hs, ← hy.lim_cut ht, ← r.lim_inf]
      exact r.tendsto_len _

lemma integral_displ_joint (a b : F K) {g : ℝ → ℝ} (hc : Continuous g) :
    (∫ t, g t ∂displ a b) = ∫ z, g (z.2 - z.1) ∂joint a b := by
  rw [← map_sub_joint]
  exact integral_map (by fun_prop) hc.aestronglyMeasurable

lemma lower_displ (hx : r.FLim x a) (hy : r.FLim y b)
    {g : ℝ → ℝ} (hc : Continuous g) (hn : ∀ t, 0 ≤ g t)
    (hf : Integrable g (displ a b)) (hi : ∀ i, Integrable g (displ (x i) (y i))) :
    Lower U (fun i => k i * ∫ t, g t ∂displ (x i) (y i)) (∫ t, g t ∂displ a b) := by
  simp only [integral_displ_joint _ _ hc]
  simp only [← map_sub_joint] at hf hi
  exact hx.lower_joint hy (by fun_prop) (fun _ => hn _) (hf.comp_measurable (by fun_prop))
    (fun i => (hi i).comp_measurable (by fun_prop))

lemma lower_dist_sq (hx : r.FLim x a) (hy : r.FLim y b) :
    Lower U (fun i => k i * dist (x i) (y i) ^ 2) (dist a b ^ 2) := by
  simpa only [displ_area, area_bt] using hx.lower_displ hy (g := fun t => t ^ 2)
    (by fun_prop) (fun _ => sq_nonneg _) (displ_sq ..) (fun _ => displ_sq ..)

lemma lower_size_sq (hx : r.FLim x a) :
    Lower U (fun i => k i * size (x i) ^ 2) (size a ^ 2) :=
  hx.lower_dist_sq r.FLim_zero

lemma lower_call (hx : r.FLim x a) (hy : r.FLim y b) (s) :
    Lower U (fun i => k i * call (x i) (y i) s) (call a b s) := by
  simp only [← displ_call, strike]
  exact hx.lower_displ hy (by fun_prop) (fun _ => le_max_right ..)
    (((displ_int ..).sub (integrable_const _)).sup (integrable_const _))
    (fun _ => ((displ_int ..).sub (integrable_const _)).sup (integrable_const _))

lemma lower_gap (hx : r.FLim x a) (hy : r.FLim y b) :
    Lower U (fun i => k i * gap (x i) (y i)) (gap a b) := by
  simpa [call] using hy.lower_call hx 0

lemma lower_d1 (hx : r.FLim x a) (hy : r.FLim y b) :
    Lower U (fun i => k i * d1 (x i) (y i)) (d1 a b) := by
  simp only [d1_eq, mul_add]
  exact (hx.lower_gap hy).add (hy.lower_gap hx)

end FLim

namespace Lower

variable {l : Filter ι} {f g : ι → ℝ} {s t : ℝ}

lemma le_of_upper [NeBot l] (hf : Lower l f s) (h : ∀ᶠ i in l, f i ≤ t) :
    s ≤ t := le_of_not_gt fun ht =>
  let ⟨_, h, h'⟩ := (h.and (hf _ ht)).exists
  h.not_gt h'

lemma le_of_tendsto [NeBot l] (hf : Lower l f s) (h : Tendsto f l (𝓝 t)) :
    s ≤ t :=
  le_of_forall_gt_imp_ge_of_dense fun _ hb => hf.le_of_upper (h.eventually (ge_mem_nhds hb))

lemma tendsto (hf : Lower l f s) (hn : Lower l (fun i => -f i) (-s)) : Tendsto f l (𝓝 s) := by
  exact tendsto_order.2 ⟨hf, fun c hc => (hn _ (neg_lt_neg hc)).mono fun _ => neg_lt_neg_iff.mp⟩

lemma tendsto_of_add (hf : Lower l f s) (hg : Lower l g t)
    (h : Tendsto (fun i => f i + g i) l (𝓝 (s + t))) : Tendsto f l (𝓝 s) :=
  hf.tendsto ((hg.add (of_tendsto h.neg)).mono
    (.of_forall fun _ => le_of_eq (by ring)) (le_of_eq (by ring)))

end Lower

lemma FLim.le_of_gap (hx : r.FLim x a) (hy : r.FLim y b)
    (h : Tendsto (fun i => k i * gap (x i) (y i)) U (𝓝 0)) :
    a ≤ b :=
  gap_eq_zero.mp (le_antisymm ((hx.lower_gap hy).le_of_tendsto h) (gap_nonneg ..))

section Quad

private def q (C A B : ℝ) (z : ℝ × ℝ) := C + A * z.1 ^ 2 + B * z.2 ^ 2

private lemma int_fst (a b : F K) : Integrable (fun z => z.1 ^ 2) (joint a b) :=
  (show Integrable (fun t => t ^ 2) ((joint a b).map Prod.fst) by
    rw [map_fst_joint]; exact displ_sq ..).comp_measurable measurable_fst

private lemma val_fst (a b : F K) : (∫ z, z.1 ^ 2 ∂joint a b) = size a ^ 2 := by
  rw [← integral_map (f := fun t => t ^ 2) measurable_fst.aemeasurable (by fun_prop),
    map_fst_joint, displ_area, area_bt, dist_comm]
  rfl

private lemma int_snd (a b : F K) : Integrable (fun z => z.2 ^ 2) (joint a b) :=
  (show Integrable (fun t => t ^ 2) ((joint a b).map Prod.snd) by
    rw [map_snd_joint]; exact displ_sq ..).comp_measurable measurable_snd

private lemma val_snd (a b : F K) : (∫ z, z.2 ^ 2 ∂joint a b) = size b ^ 2 := by
  rw [← integral_map (f := fun t => t ^ 2) measurable_snd.aemeasurable (by fun_prop),
    map_snd_joint, displ_area, area_bt, dist_comm]
  rfl

private lemma int_q (C A B : ℝ) (a b : F K) : Integrable (q C A B) (joint a b) :=
  ((integrable_const _).add ((int_fst ..).const_mul _)).add ((int_snd ..).const_mul _)

private lemma val_q (C A B : ℝ) (a b : F K) :
    (∫ z, q C A B z ∂joint a b) = rate (F K) * C + A * size a ^ 2 + B * size b ^ 2 := by
  unfold q
  have h := (int_fst a b).const_mul A
  rw [integral_add (show Integrable (fun z => C + A * z.1 ^ 2) _ from (integrable_const C).add h) ((int_snd ..).const_mul _),
    integral_add (integrable_const _) h, integral_const, smul_eq_mul, joint_mass,
    integral_const_mul, integral_const_mul, val_fst, val_snd]

variable {f : ℝ × ℝ → ℝ}

lemma integrable_quad (hc : Continuous f) {C A B : ℝ}
    (h : ∀ z, |f z| ≤ C + A * z.1 ^ 2 + B * z.2 ^ 2) (a b : F K) :
    Integrable f (joint a b) :=
  (int_q C A B a b).mono' hc.aestronglyMeasurable (.of_forall h)

/-- Lower bound with explicit defect terms. -/
lemma FLim.lower_quad (hx : r.FLim x a) (hy : r.FLim y b)
    (hc : Continuous f) (hf : Integrable f (joint a b)) (hi : ∀ i, Integrable f (joint (x i) (y i)))
    {C A B : ℝ} (h : ∀ z, -f z ≤ C + A * z.1 ^ 2 + B * z.2 ^ 2) :
    Lower U (fun i =>
      k i * (∫ z, f z ∂joint (x i) (y i)) +
        (A * (k i * size (x i) ^ 2 - size a ^ 2) + B * (k i * size (y i) ^ 2 - size b ^ 2)))
      (∫ z, f z ∂joint a b) := by
  have ht := hx.lower_joint hy (hc.add (show Continuous (q C A B) by unfold q; fun_prop))
    (fun z => neg_le_iff_add_nonneg'.mp (h z)) (hf.add (int_q ..))
    (fun i => (hi i).add (int_q ..))
  simp only [Pi.add_apply, integral_add hf (int_q ..), fun i => integral_add (hi i) (int_q C A B _ _), val_q] at ht
  have hs := ((r.tendsto_rate.mul_const C).add_const (A * size a ^ 2) |>.add_const (B * size b ^ 2)).neg
  exact (ht.add (Lower.of_tendsto hs)).mono (.of_forall fun _ => le_of_eq (by ring))
    (le_of_eq (by ring))

lemma FLim.tendsto_joint_of_budget (hx : r.FLim x a) (hy : r.FLim y b)
    (hc : Continuous f)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C A B : ℝ, (∀ z, |f z| ≤ C + A * z.1 ^ 2 + B * z.2 ^ 2) ∧
      ∀ᶠ i in (U : Filter ι), A * (k i * size (x i) ^ 2 - size a ^ 2) +
        B * (k i * size (y i) ^ 2 - size b ^ 2) < ε) :
    Tendsto (fun i => k i * ∫ z, f z ∂joint (x i) (y i)) U (𝓝 (∫ z, f z ∂joint a b)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨C,A,B,hf,hε⟩ := h _ (half_pos he)
  have h₁ := hx.lower_quad hy hc (integrable_quad hc hf ..) (fun _ => integrable_quad hc hf ..)
    (fun z => (neg_le_abs _).trans (hf z)) _ (sub_lt_self _ (half_pos he))
  have h₂ := hx.lower_quad hy hc.neg (integrable_quad hc hf ..).neg
    (fun _ => (integrable_quad hc hf ..).neg)
    (C := C) (A := A) (B := B)
    (fun z => by simpa using (le_abs_self _).trans (hf z)) _ (sub_lt_self _ (half_pos he))
  simp only [Pi.neg_apply, integral_neg, mul_neg] at h₂
  have aux (v w d : ℝ) (hd : d < ε / 2) (h₁ : w - ε / 2 < v + d)
      (h₂ : -w - ε / 2 < -v + d) : dist v w < ε := by
    rw [Real.dist_eq]; cash only [hd,h₁,h₂]

  filter_upwards [hε,h₁,h₂] using fun _ hd => aux _ _ _ hd

lemma FLim.tendsto_joint (hx : r.FLim x a) (hy : r.FLim y b)
    (hc : Continuous f) {C : ℝ} (h : ∀ z, |f z| ≤ C) :
    Tendsto (fun i => k i * ∫ z, f z ∂joint (x i) (y i)) U (𝓝 (∫ z, f z ∂joint a b)) :=
  hx.tendsto_joint_of_budget hy hc fun _ he => ⟨C, 0, 0, by simpa using h, by simp [he]⟩

lemma FLim.tendsto_displ (hx : r.FLim x a) (hy : r.FLim y b)
    {g : ℝ → ℝ} (hc : Continuous g) {C : ℝ} (h : ∀ t, |g t| ≤ C) :
    Tendsto (fun i => k i * ∫ t, g t ∂displ (x i) (y i)) U (𝓝 (∫ t, g t ∂displ a b)) := by
  simp only [integral_displ_joint _ _ hc]
  exact hx.tendsto_joint hy (by fun_prop) (fun _ => h _)

lemma FLim2.tendsto_joint_quad (hx : r.FLim2 x a) (hy : r.FLim2 y b)
    (hc : Continuous f) {C A B : ℝ} (h : ∀ z, |f z| ≤ C + A * z.1 ^ 2 + B * z.2 ^ 2) :
    Tendsto (fun i => k i * ∫ z, f z ∂joint (x i) (y i)) U (𝓝 (∫ z, f z ∂joint a b)) := by
  refine hx.toFLim.tendsto_joint_of_budget hy.toFLim hc (fun ε he => ⟨C,A,B,h,?_⟩)

  exact (((hx.tendsto_size_sq.sub_const _).const_mul A).add
    ((hy.tendsto_size_sq.sub_const _).const_mul B)).eventually (gt_mem_nhds (by simpa using he))

lemma FBdd2.small (hx : FBdd2 U k x) (s : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ᶠ i in (U : Filter ι), δ * (k i * size (x i) ^ 2 - s) < ε := by
  obtain ⟨M,h⟩ := hx
  have t : Tendsto (fun δ : ℝ => δ * (M-s)) (𝓝[>] 0) (𝓝 (0 * (M-s))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _)
  filter_upwards [self_mem_nhdsWithin, t.eventually (gt_mem_nhds (by simpa using he))]
    with δ (hd : 0 < δ) hd'
  exact (show ∀ᶠ i in (U : Filter ι), k i * size (x i) ^ 2 ≤ M from h).mono fun _ hi =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub_right hi s) hd.le) hd'

lemma FLim.tendsto_joint_subquadratic (hx : r.FLim x a) (hy : r.FLim y b)
    (bx : FBdd2 U k x) (by' : FBdd2 U k y) (hc : Continuous f)
    (h : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ z, |f z| ≤ C + δ * z.1 ^ 2 + δ * z.2 ^ 2) :
    Tendsto (fun i => k i * ∫ z, f z ∂joint (x i) (y i)) U (𝓝 (∫ z, f z ∂joint a b)) := by
  refine hx.tendsto_joint_of_budget hy hc fun ε he => ?_
  obtain ⟨δ,hδ,hx,hy⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    ((bx.small (size a ^ 2) (half_pos he)).and (by'.small (size b ^ 2) (half_pos he)))).exists
  obtain ⟨C,h⟩ := h δ hδ
  exact ⟨C,δ,δ,h,(hx.and hy).mono fun _ h => (add_lt_add h.1 h.2).trans_eq (add_halves ε)⟩

lemma FLim.tendsto_displ_subquadratic (hx : r.FLim x a) (hy : r.FLim y b)
    (bx : FBdd2 U k x) (by' : FBdd2 U k y) {g : ℝ → ℝ} (hc : Continuous g)
    (h : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ t, |g t| ≤ C + δ * t ^ 2) :

    Tendsto (fun i => k i * ∫ t, g t ∂displ (x i) (y i)) U (𝓝 (∫ t, g t ∂displ a b)) := by
  simp only [integral_displ_joint _ _ hc]
  refine hx.tendsto_joint_subquadratic hy bx by' (by fun_prop) fun δ hd => ?_
  obtain ⟨C,h⟩ := h _ (half_pos hd)
  exact ⟨C, fun z => (h _).trans (by cash only [hd, sq_nonneg (z.1 + z.2)])⟩

private lemma prod_bound (u v δ : ℝ) (h : 0 < δ) :
    |u * v| ≤ δ⁻¹ * u ^ 2 + δ * v ^ 2 := by
  cash only [h, sq_nonneg (u - δ * v), sq_nonneg (u + δ * v)]

lemma FLim2.tendsto_pair_left (hx : r.FLim2 x a) (hy : r.FLim y b) (by' : FBdd2 U k y) :
    Tendsto (fun i => k i * pair (x i) (y i)) U (𝓝 (pair a b)) := by
  simp only [← integral_mul_joint]
  refine hx.toFLim.tendsto_joint_of_budget hy (by fun_prop) fun ε he => ?_
  obtain ⟨δ,hδ,hy⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (by'.small (size b ^ 2) (half_pos he))).exists
  refine ⟨0, δ⁻¹, δ, fun z => by rw [zero_add]; exact prod_bound _ _ _ hδ, ?_⟩
  filter_upwards [((hx.tendsto_size_sq.sub_const (size a ^ 2)).const_mul δ⁻¹).eventually
    (gt_mem_nhds (show _ < ε / 2 by simpa using half_pos he)), hy] with i hx hy
  exact (add_lt_add hx hy).trans_eq (add_halves ε)

lemma FLim.tendsto_call (hx : r.FLim x a) (hy : r.FLim y b)
    (bx : FBdd2 U k x) (by' : FBdd2 U k y) (s : ℝ) :
    Tendsto (fun i => k i * call (x i) (y i) s) U (𝓝 (call a b s)) := by
  simp only [← displ_call, strike]
  refine hx.tendsto_displ_subquadratic hy bx by' (by fun_prop) fun δ hd =>
    ⟨|s| + δ⁻¹, fun t => ?_⟩
  have h : |t| ≤ δ⁻¹ + δ * t ^ 2 := by simpa using prod_bound 1 t δ hd
  exact le_trans (show |max (t-s) 0| ≤ |s| + |t| by cash only)
    (by rw [add_assoc]; exact add_le_add le_rfl h)

lemma FLim.tendsto_gap (hx : r.FLim x a) (hy : r.FLim y b)
    (bx : FBdd2 U k x) (by' : FBdd2 U k y) :
    Tendsto (fun i => k i * gap (x i) (y i)) U (𝓝 (gap a b)) := by
  simpa [call] using hy.tendsto_call hx by' bx 0

lemma FLim.tendsto_d1 (hx : r.FLim x a) (hy : r.FLim y b)
    (bx : FBdd2 U k x) (by' : FBdd2 U k y) :
    Tendsto (fun i => k i * d1 (x i) (y i)) U (𝓝 (d1 a b)) := by
  simp only [d1_eq, mul_add]
  exact (hx.tendsto_gap hy bx by').add (hy.tendsto_gap hx by' bx)

end Quad

private lemma val_min_sq {M} (ha : InCap (-M) M a) :
    (∫ t, min (t ^ 2) (M ^ 2) ∂displ 0 a) = size a ^ 2 := by
  have h : ∀ᵐ t ∂displ 0 a, -t ≤ M := by
    apply (ae_map_iff (p := fun t => t ≤ M) (f := fun t : ℝ => -t)
      (by fun_prop) measurableSet_Iic).mp
    rw [displ_rev]
    apply displ_le
    simpa only [neg_neg] using shift_le_iff.mp ha.1
  rw [size, dist_comm, ← area_bt, ← displ_area]
  apply integral_congr_ae
  filter_upwards [displ_le ha.2, h] with t ht ht'
  exact min_eq_left (by cash only [ht,ht'])

lemma FLim.strong (hx : r.FLim x a) (h : FCapped U x) : r.FLim2 x a where
  toFLim := hx
  tendsto_size_sq := by
    obtain ⟨M, -, hm⟩ := h.symm
    have hb (t : ℝ) : |min (t ^ 2) (M ^ 2)| ≤ M ^ 2 := by cash only
    rw [← val_min_sq (hx.inCap hm)]
    exact (r.FLim_zero.tendsto_displ hx (by fun_prop) hb).congr'
      (hm.mono fun _ hi => congrArg _ (val_min_sq hi))

lemma FLim2_capped (r : RLim U k L K) (h : FCapped U x) :
    r.FLim2 x (r.flim x) :=
  (r.FLim_capped h).strong h

end OAI.NumberTheory.BSD.RLim
