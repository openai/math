module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Sky.ApiPeel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.World.Pad.Api

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad

/-!
# Length

The first-order length on local states, renormalized by the step
background in each window. Peeling gives convergence and continuity
on common-rate sets.
-/

open CAT _root_.Filter Filter Topology Set Labels

/-- Mediated convergence: `f i` and `g b` have a common limit if
for each ε, eventually in b, eventually in i they are within ε. -/
lemma exists_common_target {M : Type*} [MetricSpace M] [CompleteSpace M]
    {A B : Type*} {l : Filter A} {k : Filter B} [l.NeBot] [k.NeBot]
    {f : A → M} {g : B → M}
    (h : ∀ ε > 0, ∀ᶠ b in k, ∀ᶠ i in l, dist (f i) (g b) ≤ ε) :
    ∃ x, Tendsto f l (𝓝 x) ∧ Tendsto g k (𝓝 x) := by
  have cf : Cauchy (map f l) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨b,hb⟩ := (h (ε/3) (by positivity)).exists
    refine ⟨{x | dist x (g b) ≤ ε/3},hb,fun x hx y hy => ?_⟩
    exact (dist_triangle_right x y (g b)).trans_lt
      ((add_le_add hx hy).trans_lt (by linarith only [hε]))
  obtain ⟨x,hx⟩ := cauchy_map_iff_exists_tendsto.mp cf
  refine ⟨x,hx,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [h (ε/2) (by positivity)] with b hb
  rw [dist_comm]
  exact (le_of_tendsto (hx.dist tendsto_const_nhds) hb).trans_lt (half_lt_self hε)

lemma tendsto_decay_offset (K a : ℝ) :
    Tendsto (fun n : ℕ => decay K (n - a)) atTop (𝓝 0) :=
  (decay_tendsto K).comp (tendsto_atTop_add_const_right _ (-a) tendsto_natCast_atTop_atTop)

private lemma exists_depth (K a M : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, a ≤ n ∧ 4 * decay (decay.total K) (n - a) * M < ε := by
  have h := ((tendsto_decay_offset (decay.total K) a).const_mul 4).mul_const M
  rw [mul_zero, zero_mul] at h
  exact ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a)).and
    (h.eventually (gt_mem_nhds he))).exists

namespace World.Pad

variable {S : World} {I : Span} {α β : Type} [Finite α] [Finite β]
  {x y : S.Pad I α} {b : ℕ → α → Band} {X : ∀ n, S.Sky (Labels (b n))}

private lemma commonLen (hx : x.Rated X) :
    Tendsto (fun i => (X i).netLen I) atTop (𝓝 x.len) ∧
    Tendsto (fun c => (x.view c).netLen I) atTop (𝓝 x.len) := by
  have h : ∃ L, Tendsto (fun i => (X i).netLen I) atTop (𝓝 L) ∧
      Tendsto (fun c => (x.view c).netLen I) atTop (𝓝 L) := by
    apply exists_common_target
    intro ε he
    obtain ⟨K,hK⟩ := hx.rate
    obtain ⟨n,hn,he'⟩ := exists_depth K 0 (Nat.card α) (half_pos he)
    filter_upwards [eventually_ge_atTop (window α n)] with c hc
    have hr : Tendsto (fun i => ((X i).restrict c).netLen I) atTop
        (𝓝 ((x.view c).netLen I)) :=
      ((Sky.continuous_netLen I).tendsto _).comp (hx.restrict_lim c)
    filter_upwards [hx.wide.eventually (eventually_ge_atTop c), hx.bounded, hK,
      Metric.tendsto_nhds.mp hr _ (half_pos he)] with i le cap hrate hnear
    refine (dist_triangle ..).trans ((add_le_add ?_ hnear.le).trans_eq (add_halves ε))
    rw [Real.dist_eq]
    exact ((Sky.peel_window cap (by simpa using hrate.1) hrate.2 hn hc le).2.trans he'.le)
  obtain ⟨L,h1,h2⟩ := h
  rw [len,h2.limUnder_eq]
  exact ⟨h1,h2⟩

lemma Rated.len_lim (hx : x.Rated X) :
    Tendsto (fun n => (X n).netLen I) atTop (𝓝 x.len) :=
  (commonLen hx).1

lemma Local.tendsto_len (hx : x.Local) :
    Tendsto (fun b => (x.view b).netLen I) atTop (𝓝 x.len) :=
  (commonLen hx.rated_window).2

lemma len_ten {y : S.Pad I β} (hx : x.Local) (hy : y.Local) :
    (x.ten y).len = x.len + y.len := by
  apply tendsto_nhds_unique (hx.ten hy).rated_window.len_lim
  simp only [view_ten, Sky.netLen_pairBand]
  exact
    hx.rated_window.len_lim.add hy.rated_window.len_lim

lemma len_perm (e : α ≃ β) (hx : x.Local) :
    (x.perm e).len = x.len := by
  apply tendsto_nhds_unique (hx.perm e).rated_window.len_lim
  simp only [view_perm, Sky.netLen_relabel]
  exact hx.rated_window.len_lim

lemma len_grade {z : S.Pad I (α ⊕ β)} (hz : z.Local) :
    z.head.len + z.tail.len = z.len := by
  apply tendsto_nhds_unique
    (hz.rated_window.head.len_lim.add hz.rated_window.tail.len_lim)
  simpa only [Sky.netLen_gradeBand] using hz.rated_window.len_lim

lemma len_mix (hx : x.Local) (hy : y.Local) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (mix t x y).len = (1-t) * x.len + t * y.len := by
  apply tendsto_nhds_unique (hx.rated_window.mix hy.rated_window ht).len_lim
  simpa only [Sky.netLen_mix _ ht] using
    (hx.rated_window.len_lim.const_mul (1-t)).add (hy.rated_window.len_lim.const_mul t)

@[simp] lemma len_empty [IsEmpty α] (x : S.Pad I α) : x.len = 0 := by
  have e := len_perm (Equiv.sumEmpty α α) ((local_empty x).ten (local_empty x))
  rw [ten_empty_right, len_ten (local_empty x) (local_empty x)] at e
  linarith

variable {c : α → Band} {n : ℕ} {a K : ℝ}

lemma len_view_error (hc : x.Cool K (-a)) (hw : x.Warm K a)
    (ha : a ≤ n) (hn : window α n ≤ c) :
    |x.len - (x.view c).netLen I| ≤
      4 * decay (decay.total K) (n - a) * Nat.card α := by
  have h := (local_of_rates hc hw).rated_window
  refine le_of_tendsto ((h.len_lim.sub
    (((Sky.continuous_netLen I).tendsto _).comp (h.restrict_lim c))).abs) ?_
  filter_upwards [h.wide.eventually (eventually_ge_atTop c)] with i hi
  exact (Sky.peel_window (x.caps_view _) (hc _) (hw _) ha hn hi).2

lemma dist_view_error (hc : x.Cool K (-a)) (hw : x.Warm K a)
    (ha : a ≤ n) (hn : window α n ≤ c) :
    dist x.val (Ambient.insertBand I (x.view c)) ≤
      8 * decay (decay.total K) (n - a) * √(Nat.card α) := by
  have h := x.approx_window
  refine le_of_tendsto (h.tends.dist
    (((Ambient.isometry_insertBand I).continuous.tendsto _).comp (h.restrict_lim c))) ?_
  filter_upwards [h.wide.eventually (eventually_ge_atTop c)] with i hi
  dsimp only [Function.comp_apply]
  rw [← Ambient.insertBand_expand hi I ((x.view _).restrict c), Ambient.dist_insertBand]
  exact (Sky.peel_window (x.caps_view _) (hc _) (hw _) ha hn hi).1

lemma uniform_len (K h g : ℝ) :
    TendstoUniformlyOn (fun b (x : S.Pad I α) => (x.view b).netLen I)
      len atTop {x | x.Cool K h ∧ x.Warm K g} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε he
  obtain ⟨n,hn,hn'⟩ := exists_depth K (max (-h) g) (Nat.card α) he
  filter_upwards [eventually_ge_atTop (window α n)] with b hb x hx
  rw [Real.dist_eq]
  exact (len_view_error (hx.1.mono le_rfl (neg_le.mp (le_max_left ..)))
    (hx.2.mono le_rfl (le_max_right ..)) hn hb).trans_lt hn'

lemma continuousOn_len (K h g : ℝ) :
    ContinuousOn len {x : S.Pad I α | x.Cool K h ∧ x.Warm K g} :=
  (uniform_len K h g).continuousOn (Eventually.frequently (Eventually.of_forall fun b =>
    ((Sky.continuous_netLen I).comp (continuous_view b)).continuousOn))

lemma isClosed_len_le (K h g L : ℝ) :
    IsClosed {x : S.Pad I α | (x.Cool K h ∧ x.Warm K g) ∧ x.len ≤ L} :=
  ((cool_stable K h).closed.inter (warm_stable K g).closed).isClosed_le
    (continuousOn_len K h g) continuousOn_const

lemma Local.tendsto_rpow_dist (hx : x.Local) (s : ℝ) :
    Tendsto (fun n : ℕ =>
      (n : ℝ) ^ s * dist x.val (Ambient.insertBand I (x.view (window α n))))
      atTop (𝓝 0) := by
  obtain ⟨K,hc,hw⟩ := hx
  let M := max 1 (decay.total K)
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s M⁻¹
    (by unfold M; positivity)).comp tendsto_natCast_atTop_atTop).mul_const
      (8 * M * √(Nat.card α))
  rw [zero_mul] at h
  refine squeeze_zero (fun _ => by positivity) (fun n => ?_) h
  have d := dist_view_error (by simpa) hw
    (show (0:ℝ) ≤ n by positivity) le_rfl
  rw [decay, sub_zero, max_eq_right (Nat.cast_nonneg n),
    div_eq_inv_mul, mul_neg, ← neg_mul] at d
  refine (mul_le_mul_of_nonneg_left d (Real.rpow_nonneg (Nat.cast_nonneg n) s)).trans_eq ?_
  dsimp only [Function.comp_apply,M]
  ring

variable {k : ℤ}

lemma Cool.len_step (hc : x.Cool K k) (hx : x.Local) :
    x.len ≤ I.stepLen α k + 2 * max 1 (decay.total K) * Nat.card α := by
  refine le_of_tendsto hx.tendsto_len ?_
  filter_upwards [eventually_ge_atTop (nil (fun _ => k))] with b hb
  exact (hc b).len_step (x.caps_view b) hb

lemma Warm.len_step (hw : x.Warm K k) (hx : x.Local) :
    I.stepLen α k ≤ x.len + 2 * max 1 (decay.total K) * Nat.card α := by
  refine ge_of_tendsto (hx.tendsto_len.add_const _) ?_
  filter_upwards [eventually_ge_atTop (nil (fun _ => k))] with b hb
  exact (hw b).len_step (x.caps_view b) hb

lemma Warm.dist_step (hw : x.Warm K k) (hx : x.Local) :
    dist x.val (S.step I α k) ≤
      6 * max 1 (decay.total K) * √(Nat.card α) +
        √(x.len - I.stepLen α k) := by
  refine le_of_tendsto_of_tendsto (x.val.tendsto_view.dist tendsto_const_nhds)
    ((hx.tendsto_len.sub_const _).sqrt.const_add _) ?_
  filter_upwards [eventually_ge_atTop (nil (fun _ => k))] with b hb
  rw [← Ambient.insertBand_stepBand I k hb, Ambient.dist_insertBand]
  exact (hw b).dist_step (x.caps_view b) hb

lemma dist_step (hc : x.Cool K k) (hw : x.Warm K k) :
    dist x.val (S.step I α k) ≤
      8 * max 1 (decay.total K) * √(Nat.card α) := by
  refine le_of_tendsto (x.approx_window.dist_lim (.step k (tendsto_window α))) ?_
  exact Eventually.of_forall fun _ => Sky.dist_step (x.caps_view _) (hc _) (hw _)

omit [Finite α] in
private lemma step_close (I : Span) {h h' : ℝ} (le : h' < h + 1) :
    I.stepLen α h ≤ I.stepLen α h' + Nat.card α := by
  rw [Span.stepLen, Span.stepLen, ← sub_le_iff_le_add']
  calc
    _ = I.width * (Nat.card α * (h'-h)) * Real.log 2 := by ring
    _ ≤ I.width * (Nat.card α * 1) * Real.log 2 := by
      have := I.width_nonneg
      gcongr
      linarith
    _ ≤ 1 * (Nat.card α * 1) * 1 := by
      gcongr
      · exact I.width_le
      · exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    _ = Nat.card α := by ring

lemma Cool.len_bound {h : ℝ} (hc : x.Cool K h) (hx : x.Local) :
    x.len ≤ I.stepLen α h + (2 * max 1 (decay.total K) + 1) * Nat.card α := by
  linarith only [(hc.mono le_rfl (Int.floor_le h)).len_step hx,
    step_close (α:=α) I (Int.lt_floor_add_one h)]

lemma Warm.len_bound {h : ℝ} (hw : x.Warm K h) (hx : x.Local) :
    I.stepLen α h ≤ x.len + (2 * max 1 (decay.total K) + 1) * Nat.card α := by
  linarith only [(hw.mono le_rfl (Int.le_ceil h)).len_step hx,
    step_close (α:=α) I (Int.ceil_lt_add_one h)]

end World.Pad
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad
