module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tilt.Bundle
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.TiltRecover


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tilt

open Score SharedCat MeasureTheory Filter Topology

variable {L : LL} {R c : ℝ}

/-- A short window at the breakpoint. -/
def window (R a c : ℝ) := Set.Ioc (R*a-c) (R*a+c)

/-- Score mass on twice the radius. -/
def cost (Z : B L) (R a c : ℝ) :=
  size ((Z.scale R).val.level (R*a-2*c)) - size ((Z.scale R).val.level (R*a+2*c))

def err (Z : B L) (R a c : ℝ) :=
  (window R a c).indicator (fun _ => cost Z R a c)

variable {Z : B L} {a : ℝ}

lemma cost_nonneg (hc : 0 ≤ c) : 0 ≤ cost Z R a c :=
  sub_nonneg.mpr (size_strictMono.monotone (antitone _ (by linarith)))

lemma err_nonneg (hc : 0 ≤ c) (t) : 0 ≤ err Z R a c t :=
  Set.indicator_nonneg (fun _ _ => cost_nonneg hc) _


lemma err_int : Integrable (err Z R a c) := by
  rw [err, window, integrable_indicator_iff measurableSet_Ioc]
  exact integrableOn_const (by simp)

lemma err_val (hc : 0 ≤ c) :
    ∫ t, err Z R a c t = 2*c * cost Z R a c := by
  rw [err, window, integral_indicator measurableSet_Ioc, setIntegral_const,
    Real.volume_real_Ioc, show R*a+c-(R*a-c)=2*c by ring,
    max_eq_left (by positivity), smul_eq_mul]

lemma cost_small (ha : ContinuousAt Z.val.level a) (c) :
    Tendsto (fun R => cost Z R a c) atTop (𝓝 0) := by
  have side (b : ℝ) : Tendsto (fun R => size ((Z.scale R).val.level (R*a+b)))
      atTop (𝓝 (size (Z.val.level a))) := by
    have h : Tendsto (fun R => a + b/R) atTop (𝓝 a) := by
      simpa using (tendsto_const_nhds (x:=b)).div_atTop tendsto_id |>.const_add a
    apply (continuous_size.continuousAt.tendsto.comp (ha.tendsto.comp h)).congr'
    filter_upwards [eventually_gt_atTop 0] with R hR
    simp [level_scale _ hR, add_div, hR.ne']
  simpa only [cost, sub_eq_add_neg, add_neg_cancel] using (side (-(2*c))).sub (side (2*c))

lemma window_cost {t} (h : t ∈ window R a c) :
    size ((Z.scale R).val.level (t-c)) - size ((Z.scale R).val.level (t+c)) ≤ cost Z R a c :=
  sub_le_sub
    (size_strictMono.monotone (antitone _ (by linarith [h.1])))
    (size_strictMono.monotone (antitone _ (by linarith [h.2])))


lemma Near.upper {x y : B L} (h : Near x y c) (t) :
    x.val.level t ≤ y.val.level (t-c) := h.le t

lemma Near.lower {x y : B L} (h : Near x y c) (t) :
    y.val.level (t+c) ≤ x.val.level t := by simpa using h.lo t

namespace Mesh

variable (G : Mesh Z a) {x y : B L}

lemma outside (hR : 0 < R) (hx : Near x (Z.scale R) c) (v : L) (t)
    (out : ∀ i, t ∉ window R (G.hi i) c) :
    G.cut (x.val.level t ⊓ v) = G.cut (x.val.level t) ⊓ G.cut v := by
  apply Bundle.ext
  intro i
  apply gradeMap_inf
  rw [P, ← scaled hR]
  rcases le_or_gt t (R * G.hi i - c) with h|h
  · exact .inl ((antitone _ (by linarith)).trans (hx.lower t))
  · have ht : R * G.hi i + c < t := lt_of_not_ge fun p => out i ⟨h,p⟩
    exact .inr ((hx.upper t).trans (antitone _ (by linarith)))

def fee (R c : ℝ) := ∑ i, 2*c * cost Z R (G.hi i) c

lemma loss (hR : 0 < R) (hc : 0 ≤ c)
    (hx : Near x (Z.scale R) c) (hy : Near y (Z.scale R) c)
    {r : ℝ} (hr : 0 ≤ r) :
    x.val.excess y.val r - (G.D x).val.excess (G.D y).val r ≤ G.fee R c := by
  have ei (i) (_ : i ∈ Finset.univ) : Integrable (err Z R (G.hi i) c) := err_int
  have rhs : G.fee R c = ∫ t, ∑ i, err Z R (G.hi i) c t := by
    rw [integral_finsetSum _ ei]
    simp only [err_val hc, fee]
  rw [rhs, G.D.loss, trace_sub (B.l1 _) (B.l1 _)]
  apply integral_mono (integrable_level_sub (B.l1 _) (B.l1 _)) (integrable_finsetSum _ ei)
  intro t
  simp only [B.val_inf, level_inf, G.level]
  by_cases out : ∀ i, t ∉ window R (G.hi i) c
  · rw [G.outside hR hx _ t out, sub_self]
    exact Finset.sum_nonneg fun _ _ => err_nonneg hc _
  push Not at out
  obtain ⟨i, hi⟩ := out
  apply le_trans _ (Finset.single_le_sum (fun j _ => err_nonneg hc t) (Finset.mem_univ i))
  rw [err, Set.indicator_of_mem hi, G.size_cut]
  refine le_trans ?_ (window_cost hi)
  apply sub_le_sub
  · rw [← G.size_cut ((Z.scale R).val.level (t-c))]
    exact size_strictMono.monotone (inf_le_left.trans (G.isMap_cut.mono (hx.upper t)))
  · exact size_strictMono.monotone (le_inf (hx.lower t)
      ((hy.lower t).trans (y.val.antitone (sub_le_self t hr))))

lemma energy (near : Near x y c) :
    dist x y ^ 2 = 2 * ∫ r in Set.Ioc 0 c, x.val.excess y.val r + y.val.excess x.val r := by
  rw [B.dist_def, d₂_excess x.l2 y.l2]
  congr 1
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    measurableSet_Ioi Set.Ioc_subset_Ioi_self
  intro r h
  have p := near.mono (le_of_not_gt (fun e : r < c => h.2 ⟨h.1,e.le⟩))
  rw [excess_eq_zero p.le, excess_eq_zero p.ge, add_zero]

lemma coarse_bound (hR : 0 < R) (hc : 0 ≤ c)
    (hx : Near x (Z.scale R) c) (hy : Near y (Z.scale R) c) :
    dist x y ^ 2 - dist (G.D x) (G.D y) ^ 2 ≤
      2 * ((c+c) * (G.fee R c + G.fee R c)) := by
  have near := hx.trans hy.symm
  have h := (integrableOn_excess_add x.l2 y.l2).mono_set
    (Set.Ioc_subset_Ioi_self (a:=c+c))
  have h' := (integrableOn_excess_add (G.D x).l2 (G.D y).l2).mono_set
    (Set.Ioc_subset_Ioi_self (a:=c+c))
  rw [energy near, energy (G.D.near near), ← mul_sub, ← integral_sub h h']
  apply mul_le_mul_of_nonneg_left _ (by norm_num)

  have e (s : ℝ) : (c+c) * s = ∫ _ in Set.Ioc 0 (c+c), s := by
    rw [setIntegral_const, Real.volume_real_Ioc, sub_zero, max_eq_left (add_nonneg hc hc),
      smul_eq_mul]
  rw [e]
  refine setIntegral_mono_on (h.sub h') (integrableOn_const (by simp)) measurableSet_Ioc ?_
  intro r hr
  rw [add_sub_add_comm]
  exact add_le_add (G.loss hR hc hx hy hr.1.le) (G.loss hR hc hy hx hr.1.le)

lemma fee_small (c) : Tendsto (fun R => G.fee R c) atTop (𝓝 0) := by
  simpa [fee] using tendsto_finsetSum Finset.univ (fun i _ =>
    (cost_small (G.regular i) c).const_mul (2*c))

end Mesh

/-! ### Separation -/

def half (q : ℝ) : Bool → Set ℝ
| true => Set.Ioi q
| false => Set.Iic q

lemma measurable_half (q) (s) : MeasurableSet (half q s) := by
  cases s
  · exact measurableSet_Iic
  · exact measurableSet_Ioi

lemma integral_close (x y u : B L) (s) :
    |integral s x.val u.val - integral s y.val u.val| ≤ x.val.d₁ y.val := by
  rw [Tilt.integral, integral, ← integral_sub (integrable_level_sub x.l1 u.l1).restrict
    (integrable_level_sub y.l1 u.l1).restrict]
  simp only [sub_sub_sub_cancel_right]

  apply abs_integral_le_integral_abs.trans
  apply le_trans _ (setIntegral_le_integral (s:=s) (integrable_gap x.l1 y.l1)
    (.of_forall fun _ => dist_nonneg))
  exact integral_mono (integrable_level_sub x.l1 y.l1).abs.restrict
    (integrable_gap x.l1 y.l1).restrict (fun _ => dist_size_le _ _)

namespace Mesh

variable (G : Mesh Z a)

/-- Weighted contribution of one cell on a side, pointwise. -/
def gap (x u : B G.All) (t) (i) :=
  size ((Bundle.part i x.val).level t) - size ((Bundle.part i u.val).level t)

def sideTrace (s) (x : B G.All) :=
  ∑ i with G.side i = s, (Bundle.part i x.val).trace

lemma sum_gap (x u : B G.All) (t) :
    ∑ i, G.gap x u t i = size (x.val.level t) - size (u.val.level t) := by
  simp only [gap, Bundle.level_part, Finset.sum_sub_distrib, Bundle.size_eq]

lemma gap_int (x u : B G.All) (i) : Integrable (fun t => G.gap x u t i) :=
  integrable_level_sub (Bundle.part_bounded _ x.b).l1 (Bundle.part_bounded _ u.b).l1


lemma cell_int (x u : B G.All) (p) :
    Tilt.integral p x.val u.val = ∑ i, ∫ t in p, G.gap x u t i := by
  rw [← integral_finsetSum _ (fun i _ => (G.gap_int x u i).restrict)]
  simp only [Tilt.integral, G.sum_gap]

section
variable {y : B G.All}

lemma cell_trace (r i) :
    ∫ t, G.gap (G.shift r y) (G.V r) t i = (Bundle.part i y.val).trace := by
  simp only [gap]
  rw [← trace_sub (Bundle.part_bounded _ (G.shift r y).b).l1
    (Bundle.part_bounded _ (G.V r).b).l1]
  change (Bundle.part i (G.V r + y).val).trace - _ = _
  rw [B.val_add, Bundle.part_add,
    trace_add (Bundle.part_bounded _ (G.V r).b).l1 (Bundle.part_bounded _ y.b).l1]
  abel

lemma gap_zero (hc : 0 ≤ c) (h : Near y 0 c) (i t)
    (far : t ≤ R*G.lo i-c ∨ R*G.lo i+c < t) :
    G.gap (G.shift R y) (G.V R) t i = 0 := by
  have h' : Near (G.shift R y) (G.V R) c := by
    simpa [shift,Action.plus] using (G.shift R).near h
  rcases far with l|l
  · have g := (G.part_V R i).ge
    have e : (Bundle.part i (G.shift R y).val).level t = ⊤ :=
      top_unique ((level_top_of_le g (by linarith)).ge.trans (h'.lower t i))
    rw [gap, e, level_top_of_le g (by linarith), sub_self]

  · have g := (G.part_V R i).le
    have e : (Bundle.part i (G.shift R y).val).level t = ⊥ :=
      bot_unique ((h'.upper t i).trans (level_bot_of_lt g (by linarith)).le)
    rw [gap, e, level_bot_of_lt g (by linarith), sub_self]

lemma cell (hR : 0 < R) (hm : R*G.mesh ≤ 1) (hc : 0 ≤ c)
    (h : Near y 0 c) (s i) :
    |(∫ t in half (R*a) s, G.gap (G.shift R y) (G.V R) t i) -
      (if G.side i = s then (Bundle.part i y.val).trace else 0)| ≤
      2*c * (size ((G.D (Z.scale R)).val.level (R*a-2*(c+1)) i) -
             size ((G.D (Z.scale R)).val.level (R*a+2*(c+1)) i)) := by
  let p := half (R*a) s
  let g (t) := G.gap (G.shift R y) (G.V R) t i
  let q (t) := if G.side i = s then g t else 0
  have ig : Integrable (p.indicator g) := (G.gap_int ..).indicator (measurable_half ..)
  have iq : Integrable q := by
    unfold q
    split_ifs
    · exact G.gap_int ..
    · simp
  have e : (∫ t, q t) = if G.side i = s then (Bundle.part i y.val).trace else 0 := by
    unfold q
    split_ifs
    · exact G.cell_trace ..
    · simp
  rw [← e, ← integral_indicator (measurable_half ..), ← integral_sub ig iq]

  by_cases close : |R * G.lo i - R*a| ≤ c
  · have ⟨b,d⟩ := abs_le.mp close
    rw [← Bundle.level_part, ← Bundle.level_part,
      level_top_of_le (G.lower hR i) (by linarith),
      level_bot_of_lt (G.upper hR i) (by
        have t := mul_le_mul_of_nonneg_left (G.short i) hR.le
        rw [mul_add] at t
        linarith), size_bot, sub_zero]
    have cost : (∫ t, (window R (G.lo i) c).indicator (fun _ => (G.Cell i).mass) t) =
        2*c * (G.Cell i).mass := by
      rw [window, integral_indicator measurableSet_Ioc, setIntegral_const,
        Real.volume_real_Ioc, show R*G.lo i+c-(R*G.lo i-c) = 2*c by ring,
        max_eq_left (by positivity), smul_eq_mul]
    rw [← cost]
    refine abs_integral_le_integral_abs.trans (integral_mono (ig.sub iq).abs ?_ ?_)
    · exact (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
    intro t
    have pt : |p.indicator g t - q t| ≤ |g t| := by
      simp only [Set.indicator,q]
      split_ifs <;> simp
    apply pt.trans
    by_cases h' : t ∈ window R (G.lo i) c
    · rw [Set.indicator_of_mem h']
      exact abs_sub_le_iff.mpr ⟨sub_le_self _ (size_nonneg _) |>.trans
        (size_strictMono.monotone le_top), sub_le_self _ (size_nonneg _) |>.trans
          (size_strictMono.monotone le_top)⟩
    have z : g t = 0 := G.gap_zero hc h i t (by
      simpa only [window, Set.mem_Ioc, not_and_or, not_lt, not_le] using h')
    rw [Set.indicator_of_notMem h', z, abs_zero]
  have eq (t) : p.indicator g t - q t = 0 := by
    by_cases w : t ∈ window R (G.lo i) c
    · cases hi : G.side i
      · have lo := mul_le_mul_of_nonneg_left ((G.le i).trans (G.below i hi)) hR.le
        rw [abs_of_nonpos (by linarith)] at close
        have b : t ≤ R*a := by linarith [w.2]
        cases s <;> simp [q,p,half,b,b.not_gt,hi]
      · have lo := mul_le_mul_of_nonneg_left (G.above i hi) hR.le
        rw [abs_of_nonneg (by linarith)] at close
        have b : R*a < t := by linarith [w.1]
        cases s <;> simp [q,p,half,b,b.not_ge,hi]
    have z : g t = 0 := G.gap_zero hc h i t (by
      simpa only [window, Set.mem_Ioc, not_and_or, not_lt, not_le] using w)
    simp [Set.indicator,q,z]
  simp only [eq, integral_zero, abs_zero]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (size_strictMono.monotone
    ((G.D (Z.scale R)).val.antitone (by linarith) i)))

lemma separate₁ (hR : 0 < R) (hm : R*G.mesh ≤ 1) (hc : 0 ≤ c)
    (h : Near y 0 c) (s) :
    |Tilt.integral (half (R*a) s) (G.shift R y).val (G.V R).val -
      G.sideTrace s y| ≤ 2*c * cost Z R a (c+1) := by
  rw [G.cell_int, sideTrace, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  apply (Finset.sum_le_sum (fun i _ => G.cell hR hm hc h s i)).trans
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Bundle.size_eq, ← Bundle.size_eq,
    G.level, G.level, G.size_cut, G.size_cut, cost]

lemma rev (x z : B L) (p) : Tilt.integral p x.val z.val = -Tilt.integral p z.val x.val := by
  rw [Tilt.integral, Tilt.integral, ← integral_neg]
  simp

lemma separate (hR : 0 < R) (hm : R*G.mesh ≤ 1) (hc : 0 ≤ c)
    (f : B L) (h : Near y 0 c) (s) :
    |Tilt.integral (half (R*a) s) f.val (Z.scale R).val - G.sideTrace s y| ≤
      (G.D f).val.d₁ (G.shift R y).val +
      ((G.D (Z.scale R)).val.d₁ (G.V R).val + 2*c * cost Z R a (c+1)) := by
  have e (p) : Tilt.integral p (G.D f).val (G.D (Z.scale R)).val =
      Tilt.integral p f.val (Z.scale R).val := by
    simp only [Tilt.integral, G.level, G.size_cut]

  rw [← e]
  refine (abs_sub_le ..).trans (add_le_add (integral_close (G.D f) (G.shift R y) _ _) ?_)
  refine (abs_sub_le ..).trans (add_le_add ?_ (G.separate₁ hR hm hc h s))
  rw [rev, rev (G.shift R y), neg_sub_neg, abs_sub_comm]
  exact integral_close ..
end
end Mesh

/-! ### Two scales -/

lemma slow (u : ℕ → ℕ → ℝ) (h : ∀ i, Tendsto (u i) atTop (𝓝 0)) :
    ∃ j : ℕ → ℕ, j ≤ id ∧ Monotone j ∧ Tendsto j atTop atTop ∧
      Tendsto (fun k => u (j k) k) atTop (𝓝 0) := by
  choose b hb using fun i => Metric.tendsto_atTop.mp (h i)
    (1 / (i+1)) (by positivity)
  let j (k) := Nat.findGreatest (fun i => b i ≤ k) k
  have le (k) : j k ≤ k := Nat.findGreatest_le _
  have t : Tendsto j atTop atTop := by
    refine tendsto_atTop.2 fun i => ?_
    filter_upwards [eventually_ge_atTop i, eventually_ge_atTop (b i)] with k hk g
    exact Nat.le_findGreatest hk g
  refine ⟨j,le,?_,t,?_⟩
  · exact fun k l g => Nat.findGreatest_mono (fun _ bk => le_trans bk g) g
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp t)
  filter_upwards [eventually_ge_atTop (b 0)] with k g
  exact (hb _ k (Nat.findGreatest_spec (P:=fun i => b i ≤ k) (Nat.zero_le k) g)).le


variable (S : Scheme Z a)

structure Speed where
  r : ℕ → ℝ
  pos : ∀ k, 0 < r k
  grows : Tendsto r atTop atTop
  fine : Tendsto (fun k => r k * (S.G k).mesh) atTop (𝓝 0)

lemma speed : Nonempty (Speed S) := by
  obtain ⟨j,_,_,t,f⟩ := slow (fun i k => (i+1) * (S.G k).mesh)
    (fun i => by simpa using S.fine.const_mul (i+1 : ℝ))
  exact ⟨⟨fun k => j k + 1, fun _ => by positivity,
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      (tendsto_natCast_atTop_atTop.comp t), f⟩⟩

variable {S} (p : Speed S)

structure Coarse where
  j : ℕ → ℕ
  le : ∀ k, j k ≤ k
  tends : Tendsto j atTop atTop
  mono : Monotone j
  loss : ∀ (x y : ℕ → B L) (b d : ℝ),
    (∀ k, Near (x k) (Z.scale (p.r k)) b) → (∀ k, Near (y k) (Z.scale (p.r k)) d) →
    Tendsto (fun k => dist (x k) (y k) ^ 2 -
      dist ((S.G (j k)).D (x k)) ((S.G (j k)).D (y k)) ^ 2) atTop (𝓝 0)

lemma Speed.coarse : Nonempty (Coarse p) := by
  let f (i k : ℕ) := (S.G i).fee (p.r k) i
  obtain ⟨j,l,m,t,h⟩ := slow (fun i k => 2 * (((i:ℝ)+i) * (f i k + f i k)))
    (fun i => by
      have e : Tendsto (f i) atTop (𝓝 0) := ((S.G i).fee_small i).comp p.grows
      simpa using ((e.add e).const_mul ((i:ℝ)+i)).const_mul 2)
  refine ⟨⟨j,l,t,m,?_⟩⟩
  intro x y b d hx hy
  refine squeeze_zero' (.of_forall fun _ => sub_nonneg.mpr
    (pow_le_pow_left₀ dist_nonneg (Action.contract ..) 2)) ?_ h
  have u := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp t
  filter_upwards [u.eventually (eventually_ge_atTop b),
    u.eventually (eventually_ge_atTop d)] with k b d
  exact (S.G (j k)).coarse_bound (p.pos k) (Nat.cast_nonneg _) ((hx k).mono b) ((hy k).mono d)

lemma Speed.fine_leaf (x : ∀ k, B (S.G k).All) :
    Close atTop (fun k => (S.G k).shift (-p.r k)
      ((S.G k).D (Z.scale (p.r k)) + x k)) x :=
  squeeze_zero (fun _ => dist_nonneg) (fun k => (S.G k).close_V (p.pos k) _)
    (by simpa using p.fine.mul_const √L.mass)

lemma Speed.separate (x : ℕ → B L) {y : ∀ k, B (S.G k).All}
    (h : Close atTop (fun k => (S.G k).D (x k)) (fun k => (S.G k).shift (p.r k) (y k)))
    (hc : 0 ≤ c) (hy : ∀ k, Near (y k) 0 c) (s) :
    Tendsto (fun k => Tilt.integral (half (p.r k * a) s) (x k).val (Z.scale (p.r k)).val -
      (S.G k).sideTrace s (y k)) atTop (𝓝 0) := by
  have v : Close atTop (fun k => (S.G k).D (Z.scale (p.r k))) (fun k => (S.G k).V (p.r k)) :=
    squeeze_zero (fun _ => dist_nonneg)
      (fun k => ((S.G k).near_V (p.pos k)).bound (mul_nonneg (p.pos k).le (S.G k).nn))
      (by simp only [Mesh.mass]; simpa using p.fine.mul_const √L.mass)
  have e := (h.one (fun _ => Mesh.mass _)).add ((v.one (fun _ => Mesh.mass _)).add
    (((cost_small S.regular (c+1)).comp p.grows).const_mul (2*c)))
  rw [mul_zero, add_zero, add_zero] at e
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ e
  filter_upwards [p.fine.eventually (ge_mem_nhds zero_lt_one)] with k short
  exact (S.G k).separate (p.pos k) short hc _ (hy k) s
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tilt
