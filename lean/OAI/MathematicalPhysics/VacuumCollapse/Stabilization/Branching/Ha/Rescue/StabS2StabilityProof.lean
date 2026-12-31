module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rescue.StabS2Rope
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabS2Trail
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rescue

open scoped Names

open_stabilization_methods

/-!
# Persistence and a priori estimates by record normalization

Turn rejection estimates on ancient (or whole-line) histories into
uniform power and forcing bounds. Apply at high and low regularity,
and conclude `StabilityAPI` and `LowStabilityAPI`.

For Ha2-4.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Ha

open Set Filter Branching.Micro SmoothBranching.Micro Branching.Ground SmoothBranching.Ground Branching.Ultra SmoothBranching.Ultra Machine
open SmoothBranching.Green (weight w_nn w_pos)

open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} [Fintype I]
  {l : Machine I} {c : Shop} {P s α β : ℝ}

/-! ## Record argument for powers -/

def zone (whole : Prop) : Set ℤ := {i | whole ∨ i ≤ 0}

section

variable {i j : ℤ} {whole : Prop} {T : Set ℝ} {x : X I}

theorem zone_past : Iic 0 ⊆ zone whole := fun _ hi => .inr hi

/-- Internal witness sought when power bounds fail.
Peak at time `t`; starts at relative time `d`. -/
structure Peak (l : Machine I) (c : Shop) (P s : ℝ) (T : Set ℝ) (whole : Prop)
    (β ε : ℝ) (t d : ℤ) (x : ℤ → X I) : Prop where
  depth : d ≤ 0
  high : (Phase.gauge s).norm (x 0) = 1
  low : Phase.gauge s (x d) (ε * weight (β * P) d)
  at_tick : ∀ i ∈ zone whole, d ≤ i →
    (c.state 20 (tick P (t + i))).mem (x i) ∧
    Phase.gauge s (x i) (2 * weight (β * P) i)
  jump : ∀ i, i + 1 ∈ zone whole → d ≤ i →
    Slot P T (t + i) ∧ x (i + 1) = hop l c P (t + i) (x i)

def forward (l : Machine I) (c : Shop) (P : ℝ) (i : ℤ) (x : X I) (k : ℤ) : X I :=
  if i < k then l.cycle c (tick P i) (tick P k) x else x

theorem w_rate (β P : ℝ) (i j : ℤ) :
    weight (β * P) (j - i) = Real.exp (β * (tick P j - tick P i)) := by
  simp only [weight, tick, Int.cast_sub]
  ring_nf

theorem peak_pick {F : ℤ → ℝ} {Z : Set ℤ} {A : ℝ} (ha : 0 ≤ A)
    (hb : BddAbove (F '' Z)) (hj : j ∈ Z) (hf : A < F j) :
    ∃ t ∈ Z, A < F t ∧ ∀ k ∈ Z, F k ≤ 2 * F t := by
  let M := sSup (F '' Z)
  have high k (hk : k ∈ Z) : F k ≤ M := le_csSup hb ⟨k, hk, rfl⟩
  have : max A (M / 2) < M := by rw [max_lt_iff]; constructor <;> linarith [high j hj]
  obtain ⟨_, ⟨t, ht, rfl⟩, hf⟩ := exists_lt_of_lt_csSup (s := F '' Z) ⟨F j, j, hj, rfl⟩ this
  exact ⟨_, ht, (le_max_left ..).trans_lt hf, fun k hk =>
    (high k hk).trans (by linarith [(le_max_right ..).trans_lt hf])⟩

variable [RunAPI] (hp : 0 < P) (ha : l.Aligned P) (hc : l.Can c s T)
  (hx : (c.state 20 (tick P i)).mem x)
include hp ha hc hx

theorem forward_mem (h : i ≤ j) (ht : Icc (tick P i) (tick P j) ⊆ T) :
    (c.state 20 (tick P j)).mem (forward l c P i x j) := by
  rcases h.eq_or_lt with rfl | h
  · simpa [forward] using hx
  rw [forward, ite_eq_left h]
  exact (hc.ready.mono ht).cycle_mem (tick_mono hp h) (ha.int_mul i) hx

theorem forward_phase (hg : (Phase.gauge s).mem x)
    (h : i ≤ j) (ht : Icc (tick P i) (tick P j) ⊆ T) :
    (Phase.gauge s).mem (forward l c P i x j) := by
  rcases le_total s 20 with hs | hs
  · obtain ⟨_, h⟩ := forward_mem hp ha hc hx h ht
    exact ⟨_, Phase.gauge_of_le h.2 hs⟩
  rcases h.eq_or_lt with rfl | h
  · simpa [forward]
  rw [forward, ite_eq_left h]
  obtain ⟨_, hy⟩ := (hc.mono ht).cycle_mem (tick_mono hp h) (ha.int_mul i) hs
    (show (c.state s (tick P i)).mem x from ⟨_, hx.choose_spec.1, hg.choose_spec⟩)
  exact ⟨_, hy.2⟩

theorem forward_hop (h : i ≤ j) (ht : Icc (tick P i) (tick P (j + 1)) ⊆ T) :
    Slot P T j ∧ forward l c P i x (j + 1) = hop l c P j (forward l c P i x j) := by
  have hj := tick_mono hp (show j < j + 1 by omega)
  have hj' := tick_mono hp |>.monotone h
  have hs : Slot P T j := (Icc_subset_Icc_left hj').trans ht
  refine ⟨hs, ?_⟩
  rw [← cycle_hop hp ha hc.ready hs
    (forward_mem hp ha hc hx h ((Icc_subset_Icc_right hj.le).trans ht)),
    forward, ite_eq_left (by omega), forward]
  rcases h.eq_or_lt with rfl | h
  · simp
  rw [ite_eq_left h]
  exact (hc.ready.mono ht).cycle_split (tick_mono hp h) hj (ha.int_mul i) (ha.int_mul j) hx

omit hx

/-- Extract a normalized peak. For whole trajectories, the prior power
bound (possibly with a huge constant) ensures we can maximize up to a factor. -/
theorem peak {ε : ℝ} (he : 0 < ε) (hw : whole → T = univ ∧ ∃ C, l.Power c P s T β C)
    (h : ¬ l.Power c P s T β ε⁻¹) :
    ∃ t d x, Peak l c P s T whole β ε t d x := by
  unfold Power at h
  push Not at h
  obtain ⟨i, j, hij, ht, y, A, hx, hg, fail⟩ := h
  have hA := Phase.gauge_valid.nonneg hg
  -- Absolute indices we will use to choose a peak.
  let Z : Set ℤ := {k | i ≤ k ∧ (whole ∨ k ≤ j)}
  let z := forward l c P i y
  let N k := (Phase.gauge s).norm (z k)
  let w := weight (β * P)
  let F k := N k / w (k - i)
  have pos k : 0 < w k := w_pos ..
  have time k (hk : k ∈ Z) : Icc (tick P i) (tick P k) ⊆ T := by
    rcases hk.2 with h | h
    · rw [(hw h).1]; exact subset_univ _
    · exact (Icc_subset_Icc_right ((tick_mono hp).monotone h)).trans ht
  have price k (hk : k ∈ Z) : (Phase.gauge s).mem (z k) :=
    forward_phase hp ha hc hx ⟨_, hg⟩ hk.1 (time k hk)
  have hj : j ∈ Z := ⟨hij.le, .inr le_rfl⟩
  have high : A / ε < F j := by
    rw [show F j = N j / w (j - i) from rfl, lt_div_iff₀ (pos _)]
    by_contra! hlo
    have hg' := Phase.gauge_valid.mono (Phase.gauge_valid.self (price _ hj)) hlo
    dsimp only [z, w] at hg'
    rw [forward, ite_eq_left hij, w_rate] at hg'
    exact fail (Phase.gauge_valid.mono hg' (le_of_eq (by unfold tick; ring)))
  -- F is the norm divided by the weight from i. Choose the center t;
  -- it suffices to know that F is bounded and high at j.
  obtain ⟨t, ht, hf, hf'⟩ := peak_pick (by positivity) (by
    by_cases h : whole
    · obtain ⟨_, C, g⟩ := hw h
      use max (F i) (C * A)
      rintro _ ⟨k, hk, rfl⟩
      rcases hk.1.eq_or_lt with he | hk'
      · rw [← he]; exact le_max_left ..
      refine le_trans ((div_le_iff₀ (pos _)).mpr ?_) (le_max_right ..)
      dsimp only [N, z, w]
      rw [forward, ite_eq_left hk', w_rate, mul_right_comm]
      exact Phase.gauge_valid.norm_le (g hk' (time k hk) hx hg)
    · have : Z = Icc i j := by ext; simp [Z, h]
      rw [this]
      exact ((finite_Icc ..).image _).bddAbove) hj high
  let d := i - t
  have hd : d ≤ 0 := sub_nonpos.mpr ht.1
  have posF : 0 < F t := lt_of_le_of_lt (by positivity) hf
  have inv k : F k * w (k - i) = N k := div_mul_cancel₀ _ (pos _).ne'
  have nt : 0 < N t := by rw [← inv]; exact mul_pos posF (pos _)
  have move k (hk : k ∈ zone whole) (hk' : d ≤ k) : t + k ∈ Z := by
    refine ⟨by dsimp [d] at hk'; omega, ?_⟩
    rcases hk with h | h
    · exact .inl h
    · exact ht.2.imp_right fun _ => by omega
  have step k : F t * w (t + k - i) = N t * w k := by
    rw [show t + k - i = (t - i) + k by omega, ← inv t]
    rw [show w ((t - i) + k) = _ from Green.w_add _ _ _, ← mul_assoc]
  refine ⟨t, d, fun k => (N t)⁻¹ • z (t + k), hd, ?_, ?_, ?_, ?_⟩
  · rw [add_zero, Phase.gauge_valid.norm_smul _ (price t ht), abs_of_pos (inv_pos.mpr nt)]
    exact inv_mul_cancel₀ nt.ne'
  · have heq : t + d = i := by dsimp [d]; omega
    have hstep := step d
    rw [heq, sub_self, show w 0 = 1 by simp [w], mul_one] at hstep
    rw [heq, show z i = y by simp [z, forward]]
    refine Phase.gauge_valid.mono (Phase.gauge_valid.smul _ hg) ?_
    rw [abs_of_pos (inv_pos.mpr nt), inv_mul_le_iff₀ nt, mul_left_comm]
    exact (by simpa only [hstep] using ((div_lt_iff₀' he).mp hf).le)
  · intro k hk hk'
    have hk := move k hk hk'
    refine ⟨Shop.state_valid.smul_mem _ (forward_mem hp ha hc hx hk.1 (time _ hk)),
      Phase.gauge_valid.mono
        (Phase.gauge_valid.smul _ (Phase.gauge_valid.self (price _ hk))) ?_⟩
    rw [abs_of_pos (inv_pos.mpr nt), inv_mul_le_iff₀ nt, mul_left_comm]
    change N (t + k) ≤ 2 * (N t * w k)
    rw [← step, ← mul_assoc, ← inv (t + k)]
    exact mul_le_mul_of_nonneg_right (hf' _ hk) (pos _).le
  · intro k hk hk'
    have ht := time _ (move _ hk (by omega))
    rw [← add_assoc] at ht ⊢
    obtain ⟨hs, eq⟩ := forward_hop hp ha hc hx (by dsimp [d] at hk'; omega) ht
    exact ⟨hs, by dsimp only [z]; rw [eq, map_smul]⟩

end

/-- Ancient-history rejection criterion. Bounds and dynamics at standard
relative indices suffice; we use a fixed harmless factor of four. -/
def Reject (m : Hy (Machine I)) (c : Shop) (c' : Hy Shop) (P s : ℝ) (T : Hy (Set ℝ))
    (α : ℝ) (whole weak : Prop) : Prop :=
  ∀ (t : Hy ℤ) (x : Hy (ℤ → X I)),
    (∀ i ∈ zone whole,
      Ev ((c'.state 20 (tick P (t + i))).mem (x i) ∧
        Phase.gauge s (x i) (4 * weight (α * P) i))) →
    (∀ i ∈ zone whole, i + 1 ∈ zone whole →
      Ev (Slot P T (t + i)) ∧ Close s (x (i + 1)) (hop m c P (t + i) (x i))) →
    (weak → ∀ i ∈ zone whole, x i ≺₀g[Phase.gauge 0] 1) →
    x 0 ≺₀g[Phase.gauge s] 1

variable {m : Hy (Machine I)} {c' : Hy Shop} {T : Hy (Set ℝ)} {whole weak : Prop}

namespace Reject

theorem not_tiny {E : Type} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} (hp : p.Valid) {x : Hy E} (h : Ev (p.norm x = 1)) :
    ¬ x ≺₀g[p] 1 := by
  intro ht
  obtain ⟨i, h, g⟩ := (h.and (hp.evValid.little_one.mp ht (1 / 2) (by norm_num))).exists
  linarith [hp.norm_le g]

variable [RunAPI]

theorem no_peak (h : Reject m c c' P s T α whole False)
    (hp : Partner m c P s T) (he : Ev (c'.erase = c.erase))
    {β ε : Hy ℝ} (hb : Near (𝓝 α) β) (ht : Near (𝓝 0) ε)
    {t d : Hy ℤ} {x : Hy (ℤ → X I)} (g : Ev (Peak m c' P s T whole β ε t d x)) :
    False := by
  have wt (i : ℤ) : Near (𝓝 (weight (α * P) i)) (weight (β * P) i) :=
    hb.map (f := fun b => weight (b * P) i)
      ((by unfold weight; fun_prop : Continuous _).tendsto _)
  have high := not_tiny Phase.gauge_valid (show Ev ((Phase.gauge s).norm (x 0) = 1) by
    filter_upwards [g] with _ g using g.high)
  have jump i (hi : i + 1 ∈ zone whole) (hd : Ev (d ≤ i)) :
      Ev (Slot P T (t + i) ∧ x (i + 1) = hop m c P (t + i) (x i)) := by
    filter_upwards [g, hd, he] with _ g hd he
    have eq : hop m c' P (t + i) = hop m c P (t + i) := by
      change hop m c'.erase P _ = hop m c.erase P _
      rw [he]
    rw [← eq]
    exact g.jump i hi hd
  -- We can descend to each standard predecessor: it cannot have
  -- been the starting point, since there it would have been tiny.
  have deep i (hi : i ≤ (0 : ℤ)) : Ev (d ≤ i) ∧ ¬ x i ≺₀g[Phase.gauge s] 1 := by
    induction i, hi using Int.leInductionDown with
    | base => exact ⟨by filter_upwards [g] with _ g using g.depth, high⟩
    | pred i hi ih =>
      have hd : Ev (d ≤ i - 1) := by
        by_contra hh
        refine ih.2 (vx.little_one.mpr fun a ha => ?_)
        have hn : Near (𝓝 0) (ε * weight (β * P) i) := by
          simpa [Near] using Tendsto.mul ht (wt i)
        filter_upwards [ev_not.mpr hh, ih.1, g, hn.ev (gt_mem_nhds ha)] with _ hh hd g hlo
        have he : d = i := by omega
        have hl := g.low
        rw [he] at hl
        exact Phase.gauge_valid.mono hl hlo.le
      refine ⟨hd, fun hlow => ih.2 ?_⟩
      have hj := jump (i - 1) (.inr (by omega)) hd
      simp only [sub_add_cancel] at hj
      refine ((hp.offer _ (ev_and.mp hj).1).cycle ?_ hlow).congr ?_
      · filter_upwards [g, he, hd] with _ g he hd
        exact erase_ok he (g.at_tick (i - 1) (.inr (by omega)) hd).1
      · filter_upwards [hj] with _ hj using hj.2.symm
  have depth (i : ℤ) : Ev (d ≤ i) := by
    filter_upwards [(deep (min i 0) (min_le_right ..)).1] with _ hd using hd.trans (min_le_left ..)
  refine high (h t x (fun i hi => ?_) (fun i _ hi => ?_) False.elim)
  · have lt : weight (α * P) i < 2 * weight (α * P) i := by linarith [w_pos (α * P) i]
    filter_upwards [depth i, g, (wt i).ev (gt_mem_nhds lt)] with _ hd g hw
    exact ⟨(g.at_tick i hi hd).1, Phase.gauge_valid.mono (g.at_tick i hi hd).2 (by linarith)⟩
  · obtain ⟨hs, hj⟩ := ev_and.mp (jump i hi (depth i))
    exact ⟨hs, .of_ev hj⟩

/-- Allow the exponent to drift as the test prefactor increases. -/
theorem power (h : Reject m c c' P s T α whole False)
    (hp : Partner m c P s T) (he : Ev (c'.erase = c.erase)) (hc : Ev (m.Can c' s T))
    (β : ℕ → ℝ) (hb : Tendsto β atTop (𝓝 α))
    (hw : whole → ∀ n, Ev (T = univ ∧ ∃ C, m.Power c' P s T (β n) C)) :
    ∃ (n : ℕ) (C : ℝ), Ev (m.Power c' P s T (β n) C) := by
  by_contra! bad
  obtain ⟨n, hn, g⟩ := overspill
    (fun n => ∃ t d x, Peak m c' P s T whole (β n) (1 / (n + 1)) t d x) (by
      intro n
      have hw := ev_imp.mpr (fun (h : Ev whole) => hw h.exists.choose_spec n)
      filter_upwards [ev_not.mpr (bad n (1 / (n + 1))⁻¹), hp.aligned, hc, hw]
        with _ h ha hc hw using peak hp.pos ha hc (by positivity) hw h)
  obtain ⟨t, g⟩ := ev_exists.mp g
  obtain ⟨d, g⟩ := ev_exists.mp g
  obtain ⟨x, g⟩ := ev_exists.mp g
  exact h.no_peak hp he (hn.map hb) (hn.map tendsto_one_div_add_atTop_nhds_zero_nat) g

theorem brisk (h : Reject m c c' P s T α False False)
    (hp : Partner m c P s T) (he : Ev (c'.erase = c.erase)) (hc : Ev (m.Can c' s T)) :
    Brisk m c' P s T α := by
  obtain ⟨A, ha⟩ := hp.price
  obtain ⟨n, C, hw⟩ := h.power hp he hc (fun n => α - 1 / (n + 1))
    (by simpa using (tendsto_const_nhds (x := α)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
    False.elim
  refine ⟨α - 1 / (n + 1), sub_lt_self _ (by positivity), max A C, ?_⟩
  filter_upwards [he, hc, ha, hw, hp.aligned] with _ he hc ha hw hal
  refine ⟨hp.pos, hal, hp.level, hc, ?_, hw.mono (le_max_right ..)⟩
  unfold Price
  rw [he]
  exact ha.mono hp.pos (le_max_left ..)

end Reject

/-! ## Forcing -/

structure Test (l : Machine I) (c : Shop) (s : ℝ) (weak : Prop) (f u : W I)
    (A : ℝ) : Prop where
  sol : l.Sol c (max s 20) univ f u
  mem : (c.erase.force (max s 20) univ).mem f
  price : WS (s - 1) 0 univ f A
  low : weak → Wave 0 univ u A

def Holds (l : Machine I) (c : Shop) (s : ℝ) (weak : Prop) (C : ℝ) : Prop :=
  ∀ ⦃f u A⦄, Test l c s weak f u A → Wave s univ u (C * A)

section

theorem Holds.grasp {C : ℝ} (h : Holds l c s False C) (hs : 20 ≤ s) :
    l.Grasp c s C := by
  intro f u hu A hf
  exact h ⟨by rwa [max_eq_left hs], by rw [max_eq_left hs]; exact ⟨_, hf⟩,
    (Shop.forceBall hf).ws, False.elim⟩

theorem Holds.weak_price {C : ℝ} (h : Holds l c 1 True C) :
    l.Weak c C := by
  intro f u A B hu hf ha hb
  apply h
  exact ⟨by norm_num; exact hu, by norm_num; exact hf,
    by rw [sub_self]; exact WS_valid.mono ha (le_add_of_nonneg_right (Wave_valid.nonneg hb)),
    fun _ => Wave_valid.mono hb (le_add_of_nonneg_left (WS_valid.nonneg ha))⟩

theorem burst {ε : ℝ} (he : 0 < ε) (h : ¬ Holds l c s weak ε⁻¹) :
    ∃ f u, Test l c s weak f u ε ∧ Wave s univ u 1 ∧ (Wave s univ).norm u = 1 := by
  unfold Holds at h
  push Not at h
  obtain ⟨f, u, A, g, hu⟩ := h
  let N := (Wave s univ).norm u
  have hm := (g.sol.of_le (le_max_left ..)).wave
  have ha := WS_valid.nonneg g.price
  have high : ε⁻¹ * A < N := lt_of_not_ge fun hlo =>
    hu (Wave_valid.mono (Wave_valid.self hm) hlo)
  have hn : 0 < N := lt_of_le_of_lt (by positivity) high
  have le : |N⁻¹| * A ≤ ε := by
    rw [abs_of_pos (inv_pos.mpr hn), inv_mul_le_iff₀ hn, mul_comm, ← inv_mul_le_iff₀ he]
    exact high.le
  have eq : (Wave s univ).norm (N⁻¹ • u) = 1 := by
    rw [Wave_valid.norm_smul _ hm, abs_of_pos (inv_pos.mpr hn)]
    exact inv_mul_cancel₀ hn.ne'
  exact ⟨_, _, ⟨g.sol.smul _, Shop.force_valid.smul_mem _ g.mem,
    WS_valid.mono (WS_valid.smul _ g.price) le,
    fun h => Wave_valid.mono (Wave_valid.smul _ (g.low h)) le⟩,
    eq ▸ Wave_valid.self (Wave_valid.smul_mem _ hm), eq⟩

theorem all_time {u : W I} {A : ℝ} (hp : 0 < P) (ha : 0 ≤ A)
    (hu : (Wave s univ).mem u)
    (h : ∀ i : ℤ, Wave s (slab P) (Ground.advance (tick P i) u) A) :
    Wave s univ u A := by
  refine ⟨ha, (waveBall hu.choose_spec).smooth, fun t _ => ?_⟩
  let i := ⌊t / P⌋
  have h₁ : tick P i ≤ t := (le_div_iff₀ hp).mp (Int.floor_le _)
  have h₂ : t - tick P i ≤ P := by
    have ht : t < (i + 1 : ℝ) * P := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)
    unfold tick
    linarith
  simpa only [pair_advance, sub_add_cancel] using
    (waveBall (h i)).pair _ ⟨sub_nonneg.mpr h₁, h₂⟩

end

/-- Forces that are tiny seen on individual slabs would, by ancient
rejection around every seam, make the solution tiny too. -/
theorem Reject.holds [RunAPI] (h : Reject m c c' P s univ α False weak)
    (hp : Partner m c P s univ) (he : Ev (c'.erase = c.erase)) (ha : α ≤ 0) :
    ∃ C : ℝ, Ev (Holds m c' s weak C) := by
  by_contra! bad
  obtain ⟨ε, ht, g⟩ := tiny_witness
    (fun ε => ∃ f u, Test m c' s weak f u ε ∧ Wave s univ u 1 ∧ (Wave s univ).norm u = 1)
    (fun _ ht => by filter_upwards [ev_not.mpr (bad _)] with _ h using burst ht h)
  obtain ⟨f, g⟩ := ev_exists.mp g
  obtain ⟨u, g⟩ := ev_exists.mp g
  obtain ⟨gu, high⟩ := ev_and.mp (ev_and.mp g).2
  let x : Hy (ℤ → X I) := fun i => u.pair (tick P i)
  let v : Hy (ℤ → W I) := fun i => Ground.advance (tick P i) u
  let b : Hy (ℤ → W I) := fun i => Ground.advance (tick P i) f
  have slot (i : Hy ℤ) : Ev (Slot P univ i) := .of_forall (fun _ => trivial)
  have run (i : Hy ℤ) :
      Ev ((shift m P i).Sol c.erase 20 (slab P) (b i) (v i)) := by
    filter_upwards [g, he, hp.ready, hp.aligned] with _ g he hr hd
    have hv := g.1.sol.erase.of_le (le_max_right ..)
    rw [he] at hv
    exact hv.advance hr (hd.int_mul i) (fun _ _ => trivial)
      (Delay.window_Icc Delay.aligned_zero)
  have fee (i : Hy ℤ) : Cost c P s Budget.base.Little (b i) 1 := by
    refine ⟨?_, ε, ?_, ht⟩
    · filter_upwards [g, he] with _ g he
      have hg := g.1.mem
      rw [he] at hg
      exact ⟨_, Shop.force_advance hg.choose_spec (fun _ _ => trivial)⟩
    · filter_upwards [g] with _ g using WS_advance g.1.price (fun _ _ => trivial)
  have start (i : Hy ℤ) : Ev (x i = Ground.trace 0 (v i)) := by
    filter_upwards [run i] with _ hr
    rw [hr.class_one.trace_eq (left_mem_Icc.mpr hp.pos.le)]
    simp only [v, x, pair_advance, zero_add]
  have mem (i : Hy ℤ) : Ev ((c'.state 20 (tick P i)).mem (x i)) := by
    filter_upwards [g] with _ g using
      (g.1.sol.of_le (le_max_right ..)).pair_mem (mem_univ _)
  have jump (i : Hy ℤ) : Close s (x (i + 1)) (hop m c P i (x i)) := by
    apply Close.trans (y := Ground.trace P (v i))
    · apply Close.of_ev
      filter_upwards [run i] with _ hr
      rw [hr.class_one.trace_eq (right_mem_Icc.mpr hp.pos.le)]
      simp only [x, v, tick_succ, pair_advance]
    refine (hp.offer i (slot i)).compare (run i) ?_ (Close.symm (.of_ev (start i))) (fee i)
    filter_upwards [mem i, he] with _ hx he using erase_ok he hx
  have tiny (t : Hy ℤ) : x t ≺₀g[Phase.gauge s] 1 := by
    suffices x (t + 0) ≺₀g[Phase.gauge s] 1 by simpa only [add_zero]
    refine h t (fun i => x (t + i)) (fun i hi => ev_and.mpr ⟨mem _, ?_⟩)
      (fun i _ _ => ⟨slot _, ?_⟩) (fun hw i _ => ⟨ε, ?_, ht⟩)
    · have hi : (i : ℝ) ≤ 0 := Int.cast_nonpos.mpr (hi.resolve_left id)
      have : 1 ≤ weight (α * P) i := Real.one_le_exp
        (mul_nonneg_of_nonpos_of_nonpos hi (mul_nonpos_of_nonpos_of_nonneg ha hp.pos.le))
      filter_upwards [gu] with _ gu using
        Phase.gauge_valid.mono ((waveBall gu).pair _ trivial) (by linarith)
    · simpa only [← add_assoc] using jump (t + i)
    · filter_upwards [g] with _ g using (waveBall (g.1.low hw)).pair _ trivial
  refine Reject.not_tiny Wave_valid high (Wave_valid.evValid.little_one.mpr fun a ha => ?_)
  have hv : Ev (∀ i : ℤ, Wave s (slab P) (v i) a) :=
    ev_forall.mpr fun i => vw.little_one.mp
      ((hp.offer i (slot i)).price (run i) ((tiny i).congr (start i)) (fee i)) a ha
  filter_upwards [hv, gu] with _ hv gu using all_time hp.pos ha.le ⟨_, gu⟩ hv

/-! ## High regularity -/

abbrev slots (P : ℝ) (T : Set ℝ) (t : ℤ) := {i : ℤ | Slot P T (t + i)}
abbrev steps (l : Machine I) (P : ℝ) (t : ℤ) : Series I :=
  fun i => shift l P (t + i)

omit [Fintype I] in
theorem connects {Z : Set ℤ} {t : ℤ} : Connects P Z (steps l P t) := by
  intro i _ _
  change (l.w (P + tick P (t + i))).a = (l.w (0 + tick P (t + (i + 1)))).a
  rw [zero_add, ← add_assoc, tick_succ]

theorem halo (h : c.Halo P c') (i : Hy ℤ) : HaloAt c c' (tick P i) := by
  refine ⟨h.fixed, fun x hx y hy => h.inner x hx y ?_ i⟩
  refine Little.strict ?_ (.of_forall one_ne_zero)
  intro ε he
  filter_upwards [hy.ev (Metric.ball_mem_nhds x he)] with _ hy
  simpa [dist_eq_norm] using (Metric.mem_ball.mp hy).le

theorem extinguish {E : Type} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} (hp : p.Valid) {A : Module.End ℝ E} {y : ℤ → E}
    (h : Green.Past p A α = ⊥ ∨ whole ∧ Green.Gap p A α)
    (hy : ∀ i ∈ zone whole, p (y i) (4 * weight α i))
    (hd : ∀ i ∈ zone whole, i + 1 ∈ zone whole → y (i + 1) = A (y i)) :
    ∀ i ≤ 0, y i = 0 := by
  rcases h with h|⟨hw, h⟩
  · obtain ⟨z, he, hz⟩ := extend_past (fun i hi => hd i (.inr hi.le) (.inr hi))
    have hpast : Green.past p α z 4 :=
      ⟨by norm_num, fun i hi => by rw [he i hi]; exact hy i (.inr hi)⟩
    intro i hi
    suffices y i ∈ Green.Past p A α by rwa [h, Submodule.mem_bot] at this
    refine (Green.mem_past hp).mpr
      ⟨Green.advance i z, ⟨_, Green.window_advance hpast i (fun _ hj => add_nonpos hj hi)⟩,
        by rw [Green.defect_advance, hz, map_zero], ?_⟩
    show z (0 + i) = _
    simpa using he i hi
  · have he := (Green.gap_iff hp).mp h y
      ⟨4, by norm_num, fun i _ => hy i (.inl hw)⟩
      (Green.homogeneous_iff.mpr fun i => hd i (.inl hw) (.inl hw))
    subst y
    exact fun _ _ => rfl

namespace Book

variable [RunAPI] [DecidableEq I] {r : ℝ}
  (h : Book l c P r s α)
include h

theorem stations (hu : Upper l c P r s m T) (t : Hy ℤ) :
    Stations l c P r s α (slots P T t) (steps m P t) :=
  ⟨h, fun _ hi => strong_shift h.ref hu hi, .of_forall (by exact connects)⟩

variable [DelayAPI]

theorem partner (hu : Upper l c P r s m T) : Partner m c P s T :=
  upper_partner h.ref hu h.high h.level

variable [StateAPI] [BoxAPI] [TransferAPI] [RegAPI] [TorBoxAPI] [WaveRegAPI] [He.RenewalAPI]

theorem reject (hu : Upper l c P r s m T) (hh : c.Halo P c')
    (hg : l.Zero c P s α ∨ whole ∧ Green.Gap (c.state s 0) (l.monoMap c P) (α * P)) :
    Reject m c c' P s T α whole False := by
  intro t x hx hd _
  have v : Route c P s α (slots P T t) (steps m P t)
      c' (fun i => tick P (t + i)) (zone whole) 4 x := by
    refine ⟨fun _ _ => halo hh _, fun i hi => ?_, hd⟩
    filter_upwards [hx i hi] with _ hx using (show _ from ⟨hx.1.choose_spec.1, hx.2⟩)
  have g := h.stations hu t
  obtain ⟨y, hy, he, ht⟩ := g.shadow v
  refine g.zero v zone_past (fun i hi => Close.zero.mp ?_) 0 le_rfl
  simpa only [extinguish Shop.state_valid hg hy he i hi] using ht i (.inr hi)

theorem high_brisk (hu : Upper l c P r s m T) (hz : l.Zero c P s α)
    (hh : c.Halo P c') (hw : Ev (m.Ready c' r T)) :
    Brisk m c' P s T α :=
  (h.reject hu hh (.inl hz)).brisk (h.partner hu) hh.fixed (by
    filter_upwards [hw] with _ hw using hw.can (.inl h.level))

theorem high_grasp (hu : Upper l c P r s m univ) (hz : l.Zero c P s α) (ha : α ≤ 0)
    (hh : c.Halo P c') :
    ∃ C : ℝ, Ev (m.Grasp c' s C) := by
  obtain ⟨C, g⟩ := (h.reject hu hh (.inl hz)).holds (h.partner hu) hh.fixed ha
  refine ⟨C, ?_⟩
  filter_upwards [g] with _ g using g.grasp h.twenty

/-- Converse persistence: any power bounds imply uniform ones by
whole-line rejection. Then take shadows on standard future intervals
and apply the reference gap. -/
theorem converse (hu : Upper l c P r s m univ)
    (hg : Green.Gap (c.state s 0) (l.monoMap c P) (α * P))
    (hw : Ev (m.Ready c r univ)) (hb : Ev (∃ C, m.Power c P s univ α C)) :
    l.Zero c P s α := by
  have hp := h.partner hu
  have hh := h.shop.halo h.ref.periodic_shop
  have hc : Ev (m.Can c s univ) := by filter_upwards [hw] with _ hw using hw.can (.inl h.level)
  obtain ⟨_, C, g⟩ := (h.reject hu hh (whole := True) (.inr ⟨trivial, hg⟩)).power hp
    (.of_forall rfl) hc (fun _ => α) tendsto_const_nhds
    (fun _ _ => ev_and.mpr ⟨.of_forall rfl, hb⟩)
  apply bot_unique
  intro x hx
  suffices x ∈ Green.Stable (c.state s 0) (l.monoMap c P) (α * P) from
    (disjoint_iff.mp hg) ▸ (show x ∈ _ ⊓ _ from ⟨hx, this⟩)
  obtain ⟨A, hx⟩ := Green.past_mem Shop.state_valid hx
  have hx' : (c.state 20 (tick P 0)).mem x := by simpa [tick] using h.fitted hx
  let B := max C 1
  have v : Route c P s α (slots P univ 0) (steps m P 0)
      c (tick P) (Ici 0) (B * A) (forward m c P 0 x) := by
    refine ⟨fun _ _ => halo hh _, fun i hi => ?_, fun i hi _ =>
      ⟨.of_forall (by intro _; exact subset_univ _), .of_ev ?_⟩⟩
    · filter_upwards [g, hp.aligned, hc] with _ g ha hc
      rcases (show 0 ≤ i from hi).eq_or_lt with rfl | hi
      · simpa [tick, forward] using Shop.state_valid.mono hx
          (le_mul_of_one_le_left (Shop.state_valid.nonneg hx) (show 1 ≤ B from le_max_right ..))
      refine ⟨(forward_mem hp.pos ha hc hx' hi.le (subset_univ _)).choose_spec.1, ?_⟩
      rw [forward, ite_eq_left hi, ← sub_zero i, w_rate, mul_right_comm, sub_zero]
      exact g.mono (le_max_left ..) hi (subset_univ _) hx' hx.2
    · filter_upwards [hp.aligned, hc] with _ ha hc
      simp only [steps, zero_add]
      exact (forward_hop hp.pos ha hc hx' hi (subset_univ _)).2
  obtain ⟨y, hy, he, ht⟩ := (h.stations hu 0).shadow v
  have pow (n : ℕ) : (l.monoMap c P ^ n) x = y n := by
    induction n with
    | zero =>
      simp only [pow_zero, Nat.cast_zero]
      exact Close.eq (s := s - 1) (by simpa [forward] using ht 0 (by simp))
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, Nat.cast_succ,
        he n (Int.natCast_nonneg n) (by simp; positivity)]
  exact (Green.mem_stable Shop.state_valid).mpr
    ⟨_, fun n => pow n ▸ hy n (Int.natCast_nonneg n)⟩

end Book

theorem makeStabilityAPI [RunAPI] [DelayAPI] [StateAPI] [BoxAPI] [TransferAPI]
    [RegAPI] [TorBoxAPI] [WaveRegAPI] [He.RenewalAPI] [ResponseAPI]
    [Green.Dichotomy] [TrailAPI] : StabilityAPI where
  zero_iff := TrailAPI.zero_iff
  spectrum h hst h₁ h₂ _ := spectrum h hst h₁ h₂
  high h hs hr hc hz := fun hu => Book.high_brisk ⟨h, hs, hr, hc⟩ hu hz
  grasp h hs hr hc hz ha := fun hu => Book.high_grasp ⟨h, hs, hr, hc⟩ hu hz ha
  converse h hs hr hc hg := fun hu => Book.converse ⟨h, hs, hr, hc⟩ hu hg
  upgrade_para h hp hn hk hw := upgrade_para h hp hn hk hw

/-! ## Low regularity -/

section

variable [RunAPI] [DelayAPI] [StateAPI] [BoxAPI] [TransferAPI]
  [RegAPI] [TorBoxAPI] [He.RenewalAPI] [He.NearAPI]

theorem low_reject [DecidableEq I]
    (h : l.Post c P threshold) (ht : c.Tight) (hc : l.Cold c P 1 α)
    (hl : Lower l c P m T)
    (hg : weak ∧ l.NoDelay ∨ ∃ β < α, ∃ C, l.Power c P 32 univ β C) :
    Reject m c c P 1 T α False weak := by
  intro t x hx hd hw
  have v : LowPast l c P α 4 (slots P T t) (steps m P t) x := by
    refine ⟨h, ht, hc, fun _ hi => light h hl hi, fun i hi => ?_,
      fun i hi => (hd i (.inr hi.le) (.inr hi)).1, fun i hi => (hd i (.inr hi.le) (.inr hi)).2⟩
    filter_upwards [hx i (.inr hi)] with _ hx
    unfold tick at hx
    rwa [state_period (h.periodic_shop.int_mul _)] at hx
  rcases hg with ⟨hw', hn⟩ | hp
  · exact v.weak hn (fun i hi => hw hw' i (.inr hi))
  · exact v.strong hp

theorem makeLowStabilityAPI [StabilityAPI] : LowStabilityAPI where
  price h := fun hl => (lower_partner h hl).price
  weak h ht hn hc := fun hl => by
    obtain ⟨C, g⟩ := (low_reject (weak := True) h ht hc hl (.inl ⟨trivial, hn⟩)).holds
      (lower_partner h hl) (.of_forall rfl) le_rfl
    refine ⟨C, ?_⟩
    filter_upwards [g] with _ g using g.weak_price
  brisk h ht hc hc' hz := fun hl => by
    obtain ⟨β, hb, C, g⟩ := h.grid (by norm_num) (by norm_num [threshold]) hc' hz
    refine (low_reject h ht hc hl (.inr ⟨β, hb, C, g.power⟩)).brisk
      (lower_partner h hl) (.of_forall rfl) ?_
    filter_upwards [hl.ready] with _ hw using hw.can (.inl (by norm_num [threshold]))

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Ha.Rescue.makeStabilityAPI
  Stabilization.Branching.Ha.Rescue.makeLowStabilityAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rescue
