module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Localize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count.Pair
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pole.Pins
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Below

/-!
# Tightening bounds by negligible partitions

In the pair filter, differences of vectors in a bounded list meet
even the exact radius bounds, and locally any fixed tighter constants.
This gives a common centering for finite systems.
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2


open Filter Topology

namespace Count

variable {σ : Scale}

/-- Slow scalar labels have rate zero even on all coordinates. -/
theorem Slow.rate_pow {m : ℕ → ℕ} (h : Slow σ m) (c : Coords σ) :
    rate σ (fun n => m n ^ c.card n) = 0 := by
  have ht := (Slow.iff_tendsto.mp h).mul c.tendsto
  rw [zero_mul] at ht

  rw [← ENNReal.ofReal_zero]
  apply rate_of_tendsto
  apply ht.congr
  intro n
  have hk : (σ.k n : ℝ) ≠ 0 := by exact_mod_cast (σ.k_pos n).ne'
  rw [Nat.cast_pow, Real.log_pow, ← mul_div_assoc, ← mul_assoc, div_mul_cancel₀ _ hk,
    mul_comm _ (c.card n : ℝ)]

variable {K : Type} [NontriviallyNormedField K] [ProperSpace K]

variable (K) in
private theorem cover_step :
    ∃ s : Finset K, s.Nonempty ∧
      ∀ R : ℝ, 0 < R → ∃ f : s → K, ∀ x : K, ‖x‖ ≤ R →
        ∃ i, ‖x - f i‖ ≤ Real.exp (-1) * R := by
  obtain ⟨a,ha⟩ := NormedField.exists_one_lt_norm K
  have ha' : 0 < ‖a‖ := zero_lt_one.trans ha
  obtain ⟨t,-,ht,h⟩ :=
    (isCompact_closedBall (0 : K) ‖a‖).finite_cover_balls (Real.exp_pos (-1))
  have hc (x : K) (hx : ‖x‖ ≤ ‖a‖) : ∃ i : ht.toFinset, ‖x - i.1‖ ≤ Real.exp (-1) := by
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp (h (show x ∈ Metric.closedBall 0 ‖a‖ by simpa))
    exact ⟨⟨i,ht.mem_toFinset.mpr hi⟩, by rw [← dist_eq_norm]; exact (Metric.mem_ball.mp hx).le⟩
  obtain ⟨i,-⟩ := hc 0 (by simp)
  refine ⟨_, ⟨_,i.2⟩, ?_⟩
  intro R hR
  obtain ⟨z,hz,hz'⟩ := exists_mem_Ico_zpow hR ha
  let b := a ^ z
  have hb : 0 < ‖b‖ := by rw [norm_zpow]; positivity
  refine ⟨fun i => i.1 * b, ?_⟩
  intro x hx
  have : ‖x / b‖ ≤ ‖a‖ := by
    rw [norm_div, div_le_iff₀ hb, norm_zpow, mul_comm, ← zpow_add_one₀ ha'.ne']
    exact hx.trans hz'.le
  obtain ⟨j,hj⟩ := hc _ this
  refine ⟨j,?_⟩
  calc
    ‖x - j.1 * b‖ = ‖x/b - j.1‖ * ‖b‖ := by
      rw [← norm_mul, sub_mul, div_mul_cancel₀ _ (norm_pos_iff.mp hb)]
    _ ≤ _ := mul_le_mul hj (by rwa [norm_zpow]) hb.le (Real.exp_pos _).le

variable (K) in
private theorem cover_exp :
    ∃ s : Finset K, s.Nonempty ∧ ∀ r : ℝ, 0 < r → ∀ m : ℕ,
      ∃ f : (Fin m → s) → K, ∀ x : K, ‖x‖ ≤ Real.exp m * r → ∃ i, ‖x-f i‖ ≤ r := by
  obtain ⟨s,hs,h⟩ := cover_step K
  refine ⟨s,hs,?_⟩
  intro r hr m
  induction m with
  | zero =>
    exact ⟨fun _ => 0, fun _ hx => ⟨Fin.elim0, by simpa using hx⟩⟩
  | succ m ih =>
    obtain ⟨f,hf⟩ := ih
    obtain ⟨g,hg⟩ := h (Real.exp (m+1 : ℕ) * r) (by positivity)
    refine ⟨fun i => g (i 0) + f (Fin.tail i), fun x hx => ?_⟩
    obtain ⟨i,hi⟩ := hg x hx
    rw [← mul_assoc, ← Real.exp_add, Nat.cast_add, Nat.cast_one, add_comm (m : ℝ), neg_add_cancel_left] at hi
    obtain ⟨j,hj⟩ := hf _ hi
    exact ⟨Fin.cons i j, by simpa [← sub_sub]⟩

variable {I : ℕ → Type} [∀ n, Finite (I n)] {h : ℝ}

omit [ProperSpace K] in
theorem LocalBound.exists_sublinear {x : ∀ n, I n → K} (hx : LocalBound σ h x)
    {a : ℝ} (ha : 0 < a) :
    ∃ m : ℕ → ℕ, Tendsto (fun n => (m n : ℝ) / σ.k n) σ.f (𝓝 0) ∧
      ∀ n i, ‖x n i‖ ≤ Real.exp (m n) * (a * σ.rad n h) := by
  classical
  have hh (n) : ∃ m : ℕ, ∀ i, ‖x n i‖ ≤ Real.exp m * (a * σ.rad n h) :=
    (eventually_all.mpr (fun i => (((Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)
      |>.atTop_mul_const' (mul_pos ha (σ.rad_pos n h))).eventually
        (eventually_ge_atTop ‖x n i‖)))).exists
  refine ⟨fun n => Nat.find (hh n), ?_, fun n => Nat.find_spec (hh n)⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hx (ε/4) (by positivity),
    σ.mul_rad_le (show h+ε/4 < h+ε/2 by linarith) a⁻¹,
    σ.k_real.eventually (eventually_gt_atTop (1/(ε/2)))] with n hn hn' hn''
  rw [inv_mul_le_iff₀ ha, Scale.rad_add σ n h (ε/2), mul_comm (σ.rad n h), mul_left_comm] at hn'
  have hm : Nat.find (hh n) ≤ ⌈σ.k n * (ε/2)⌉₊ :=
    Nat.find_min' (hh n) (fun i => ((hn i).trans hn').trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (Nat.le_ceil _))
        (mul_pos ha (σ.rad_pos ..)).le))
  rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity),
    div_lt_iff₀ (by exact_mod_cast σ.k_pos n)]
  rw [div_lt_iff₀ (by positivity)] at hn''
  exact (Nat.cast_le (α := ℝ)|>.mpr hm).trans_lt
    ((Nat.ceil_lt_add_one (by positivity)).trans (by linarith))

theorem LocalBB.tight (c : Coords σ) {x : Lists I c K} (hx : LocalBB σ h x)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ r in pairs σ I, ∀ j, ‖delta x r j‖ ≤ a * σ.rad r.n h := by
  obtain ⟨m,hm,hx'⟩ := LocalBound.exists_sublinear hx (half_pos ha)
  obtain ⟨s,-,hs⟩ := cover_exp K
  let R n := a/2 * σ.rad n h
  let A n := Fin (m n) → s
  have hc (n) : ∃ f : A n → K, ∀ i j, ∃ b, ‖x n i j - f b‖ ≤ R n := by
    obtain ⟨f,hf⟩ := hs (R n) (mul_pos (half_pos ha) (σ.rad_pos ..)) (m n)
    exact ⟨f,fun i j => hf _ (hx' n (i,j))⟩
  choose f hf using hc
  choose z hz using hf
  have hd : Slow σ (fun n => s.card ^ m n) := by
    apply Slow.iff_tendsto.mpr
    have ht := hm.mul_const (Real.log s.card)
    rw [zero_mul] at ht
    simpa only [Nat.cast_pow, Real.log_pow, div_mul_eq_mul_div] using ht
  classical
  have hz' : cost σ z = 0 := by
    apply le_antisymm _ zero_le
    rw [← hd.rate_pow c]
    apply rate_mono
    exact Eventually.of_forall fun n => (Set.ncard_le_card _).trans (by
      simp [A,Nat.card_eq_fintype_card, Index.card])
  filter_upwards [pairs_tag hz'] with r hr j
  have h₁ := hz r.n r.i j
  rw [hr] at h₁
  have h₂ := hz r.n r.j j
  rw [norm_sub_rev] at h₂
  exact (norm_sub_le_norm_sub_add_norm_sub ..).trans
    ((add_le_add h₁ h₂).trans (by dsimp [R]; rw [← add_mul,add_halves]))

variable {F : Level} {p q : Pole}

omit [∀ n, Finite (I n)] in
theorem delta_localLists {A : ℕ → Type} (x : Lists I A) (v : Place F) (r j) :
    delta (localLists F v x) r j = localize F v (delta x r j) :=
  (map_sub ..).symm

theorem Exact.norm_localize {x : Qbar} {n} (hx : Exact σ F p n x) (v : Place F) :
    ‖localize F v x‖ ≤ σ.rad n (p.down F v) := by
  rw [Pole.down_eq]
  have he := Count.norm_localize F (F.above v) hx.1
  rw [Level.res_above] at he
  exact he.trans_le (hx.2 _)

namespace BB

variable {A : ℕ → Type} {x : Lists I A}

/-- A pointwise family of assertions of exact control at places can be
combined into a single assertion at all places simultaneously. -/
theorem exact_iff (hx : BB σ F p x) (hq : q.Valid F) :
    (∀ᶠ r in pairs σ I, ∀ j, Exact σ F q r.n (delta x r j)) ↔
    ∀ v : Place F, ∀ᶠ r in pairs σ I, ∀ j,
      ‖delta (localLists F v x) r j‖ ≤ σ.rad r.n (q.down F v) := by
  simp only [delta_localLists]
  refine ⟨fun h v => h.mono fun _ hr j => (hr j).norm_localize v, ?_⟩
  intro h
  let y : Lists (fun n => I n × I n) A := fun n ij => x n ij.1 - x n ij.2
  have hy : BB σ F p y := (hx.reindex fun _ => Prod.fst).sub (hx.reindex fun _ => Prod.snd)
  obtain ⟨s,hs⟩ := hy.outside
  classical
  let t := s ∪ q.finite_baseSupport.toFinset
  have hh : ∀ᶠ r in pairs σ I, ∀ w ∈ t, ∀ v : {v : Place F // v.below ℚ = w},
      ∀ j, ‖localize F v (delta x r j)‖ ≤ σ.rad r.n (q.down F v) :=
    (eventually_all_finset _).mpr fun _ _ => eventually_all.mpr fun _ => h _
  filter_upwards [hh, (pairs_tendsto σ I).eventually hs,
    (pairs_tendsto σ I).eventually hy.mem] with r hh hs hm j
  have hm : delta x r j ∈ F.toIntermediateField := hm ((r.i,r.j),j)
  refine ⟨hm, fun v => ?_⟩
  by_cases hv : v.base ∈ t
  · rw [← hq.2.down_res, ← norm_localize F v hm]
    exact hh _ hv ⟨_,v.below F⟩ j
  · have he : q (.inl v) = 0 := by_contra fun hn =>
      hv (Finset.mem_union_right _ (q.finite_baseSupport.mem_toFinset.mpr
        (Pole.mem_baseSupport hn)))
    rw [he, Scale.rad_zero]
    exact hs ((r.i,r.j),j) v (fun h => hv (Finset.mem_union_left _ h))

variable (c : Coords σ) {x : Lists I c}

theorem pairs_exact (hx : BB σ F p x) (hp : p.Valid F) :
    ∀ᶠ r in pairs σ I, ∀ j, Exact σ F p r.n (delta x r j) :=
  (hx.exact_iff hp).mpr fun v => by simpa using LocalBB.tight c (hx.loc v) zero_lt_one

end BB

/-- Membership modulo negligible range via exact bounds on pairs. -/
theorem near_bb_iff_exact (c : Coords σ) {x : Lists I c} (hp : p.Valid F) :
    (∃ y, cost σ (x-y) = 0 ∧ BB σ F p y) ↔
      ∀ᶠ r in pairs σ I, ∀ j, Exact σ F p r.n (delta x r j) := by
  constructor
  · rintro ⟨y,h,hy⟩
    filter_upwards [BB.pairs_exact c hy hp, (cost_sub_zero_iff_pairs ..).mp h] with r hr he
    rwa [he]
  · intro h
    obtain ⟨g,hg,hg'⟩ := pairs_center h
    refine ⟨center g x,cost_sub_center hg x,Bound.of_exact ?_⟩
    exact hg'.mono fun _ hn _ => hn _ _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Count
