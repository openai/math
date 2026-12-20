module

public import OAI.NumberTheory.BSD.RADCOM.C11.Sec.Random.Center

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Grid
open C11EC Sheet SectCode OAI.NumberTheory.HeckeWeil.AR Rand OAI.NumberTheory.RankCircuits.Mean Filter Topology

variable {C : Sheet} [C.Linear KB] [C.Length] [C.Complete] [C.Reg] {V : C.Ob}
  {I Λ J : Type} [Fintype I] [Fintype Λ] [Fintype J] [CodeFacts] [Clamp]
  (g : Grid V I Λ) (A : Atlas I Λ) (x : I → ℤ)
  (F : J → C.Cut) {a : J → ℝ}

local notation "D" => Deg.addCuts (g.delta A x) F a

private lemma forecast (ha : ∀ j, 0 ≤ a j) (t u) {ε} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ⦃H Y⦄, g.Center A x F a t n H Y →
      g.RL A x F a n H ≤ (D).H t + ε ∧
      (t-u) * 𝖤 (fun b ↦ gap (Y b) ((D).hi u)) ≤ ε ∧
      (u-t) * 𝖤 (fun b ↦ gap ((D).hi u) (Y b)) ≤ ε := by
  obtain ⟨T,h⟩ := Trial.exists_seq g A x
  have pos : 0 < ε/3 := by positivity
  have calls v := h.eventually_call F ha v (lt_add_of_pos_right _ pos)
  obtain ⟨k,kt,ku,high⟩ := ((calls t).and ((calls u).and
    (h.high.eventually (Twist.high_ge ⌈mass a - t⌉)))).exists
  have hd := Clamp.addCuts (g.delta_fullOn A x) F ha
  let d := ((T k).degree g).addCuts F a
  let X := (D).hi u
  have ht : d.FullOn V.full := Clamp.addCuts ((T k).degree_full g) F ha
  have hx : d.Reg X := hd.le (hd.hi_reg _)
  have lx : (D).H u ≤ d.score u X :=
    (hd.hi_opt u).2.symm.trans_le ((T k).score_lower g F u (hd.hi_reg u))
  filter_upwards [g.eventually_RL_le A x F a ha (t := t) (T k) (Int.ceil_le.mp high) pos]
    with n hn H Y hy
  have lb := g.le_RL A x F a ha ((le_add_of_nonneg_right (by norm_num)).trans hy.lower)
  have ub := hn hy
  have bd : Bounded (fun b ↦ d.score t (Y b)) := g.trial_bdd A x F a (T k) t hy.bal.le
  have ry b : d.Reg (Y b) := hy.bal.le _
  change d.H _ < _ at kt ku
  change _ ≤ 𝖤 (fun b ↦ d.score t (Y b)) + _ at ub
  constructor
  · have up := law.le_const bd fun b ↦ ht.score_le_H t (ry b)
    linarith only [up, ub, kt, pos]
  have sl : 𝖤 (fun b ↦ d.H u - d.score u X + (d.H t - d.score t (Y b))) ≤ ε := by
    rw [law.add, law.const, law.sub, law.const]
    linarith only [kt, ku, ub, lb, lx]
  constructor
  · rw [← law.const_mul]
    exact (law.mono ((bdd_gap hy.bal.le).const_mul _)
      (.add (.const _) (.sub (.const _) bd)) fun b ↦ ht.gap_le hx (ry b) u t).trans sl
  · rw [← law.const_mul]
    exact (law.mono ((bdd_gap fun _ ↦ ht.le hx).const_mul _)
      (.add (.const _) (.sub (.const _) bd)) fun b ↦
        (ht.gap_le (ry b) hx t u).trans_eq (add_comm ..)).trans sl

omit [C.Complete] [C.Reg] [Fintype Λ] [CodeFacts] [Clamp] in
private lemma Center.high {g : Grid V I Λ} {A x F t n H Y}
    (h : g.Center A x F a t n H Y) {G : Twist}
    (hle : (G.deg : ℝ) ≤ (mass a - t) * vol n + 2) :
    G.deg + 2 ≤ H.deg := by
  have : (G.deg : ℝ) + 2 ≤ H.deg := by linarith only [h.lower, hle]
  exact_mod_cast this

theorem eventually_load (ha : ∀ j, 0 ≤ a j) (t : ℝ) {ε} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ⦃H : Twist⦄, (H.deg : ℝ) ≤ (mass a - t) * vol n + 2 →
      g.RL A x F a n H ≤ (D).H t + ε := by
  filter_upwards [g.forecast A x F ha t t hε] with n h H hH
  obtain ⟨G,Y,hy⟩ := g.center A x F a t n
  exact (div_le_div_of_nonneg_right (g.load_mono _ _ _ (hy.high hH)) (vol_pos n).le).trans
    (h hy).1

theorem eventually_seen_high (ha : ∀ j, 0 ≤ a j) (t : ℝ) {ε} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ⦃H : Twist⦄, (H.deg : ℝ) ≤ (mass a - t) * vol n + 2 →
      ∀ z, 𝖤 (fun b ↦ gap (g.seen A (amp n • x) (fun i : Batch a n ↦ F i.1) H b z)
        ((D).hi t)) ≤ ε := by
  have hd := Clamp.addCuts (g.delta_fullOn A x) F ha
  have lim := (hd.hi_left t).gap (tendsto_const_nhds (x := (D).hi t))
  rw [gap_of_le le_rfl] at lim
  have pos : 0 < ε/3 := by positivity
  obtain ⟨u,small,hu⟩ := ((lim.eventually (ge_mem_nhds pos)).and eventually_mem_nhdsWithin).exists
  have tu := sub_pos.mpr (show u < t from hu)
  filter_upwards [g.forecast A x F ha t u (mul_pos tu pos),
    (fee_zero ha (len V.full)).eventually (ge_mem_nhds pos)] with n h fee H hH z
  obtain ⟨G,Y,hy⟩ := g.center A x F a t n
  let X b := g.seen A (amp n • x) (fun i : Batch a n ↦ F i.1) G b z
  calc
    _ ≤ 𝖤 (fun b ↦ gap (X b) (Y b) + (gap (Y b) ((D).hi u) + gap ((D).hi u) ((D).hi t))) :=
      law.mono (bdd_gap fun _ ↦ seen_le_full ..)
        ((bdd_gap fun _ ↦ seen_le_full ..).add ((bdd_gap hy.bal.le).add (.const _)))
        fun b ↦ (gap_mono_left (g.seen_mono _ _ _ (hy.high hH) b z).1 _).trans
          ((gap_triangle ..).trans (add_le_add le_rfl (gap_triangle ..)))
    _ ≤ ε/3 + (ε/3 + ε/3) := by
      rw [law.add, law.add, law.const]
      exact add_le_add ((hy.bal.high (.fixed z)).trans fee)
        (add_le_add (le_of_mul_le_mul_left (h hy).2.1 tu) small)
    _ = _ := by ring

theorem eventually_seen_low (ha : ∀ j, 0 ≤ a j) {u v : ℝ} (hvu : v < u) {ε} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ⦃H : Twist⦄, (mass a - v) * vol n ≤ H.deg →
      ∀ z, 𝖤 (fun b ↦ gap ((D).hi u)
        (g.seen A (amp n • x) (fun i : Batch a n ↦ F i.1) H b z)) ≤ ε := by
  obtain ⟨t,hvt,htu⟩ := exists_between hvu
  have ut := sub_pos.mpr htu
  have lim := slack_ratio.add (const_div_vol 2)
  simp only [add_zero, ← add_div] at lim
  filter_upwards [g.forecast A x F ha t u (mul_pos ut (half_pos hε)),
    (fee_zero ha (len V.full)).eventually (ge_mem_nhds (half_pos hε)),
    lim.eventually (ge_mem_nhds (sub_pos.mpr hvt))] with n h fee hw H hH z
  obtain ⟨G,Y,hy⟩ := g.center A x F a t n
  have hi : G.deg + 2 ≤ H.deg := by
    have : (G.deg : ℝ) + 2 ≤ H.deg := by
      linarith only [hy.upper, hH, (div_le_iff₀ (vol_pos n)).mp hw]
    exact_mod_cast this
  calc
    _ ≤ 𝖤 (fun b ↦ gap ((D).hi u) (Y b) +
        gap (Y b) (g.seen A (amp n • x) (fun i : Batch a n ↦ F i.1) G b z)) :=
      law.mono (bdd_gap fun _ ↦ le_rfl) ((bdd_gap fun _ ↦ le_rfl).add (bdd_gap hy.bal.le))
        fun b ↦ (gap_anti_right _ (g.seen_mono _ _ _ hi b z).1).trans (gap_triangle ..)
    _ ≤ ε/2 + ε/2 := by
      rw [law.add]
      exact add_le_add (le_of_mul_le_mul_left (h hy).2.2 ut) ((hy.bal.low z).trans fee)
    _ = _ := add_halves _

end OAI.NumberTheory.BSD.RADCOM.C11.Grid
