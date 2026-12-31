module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.SystemAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Boxes
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasConservation

/-!
# Joint system estimates

We prove the C-scale system estimates of `SystemAPI`, by composing
estimates for the geometric parts and for gas. This includes
compatibility with local shadows and logarithmic growth on linearization.
We also supply the gas conservation input to the gauge argument.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl Damping Filter Ultra Set
open scoped ContDiff Topology Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped ModuleShortcut SystemCache

variable {c : Mode} {D n m : ℕ}

theorem tiny_norm_iff {F : Type*} [NormedAddCommGroup F] {x : Hy F} :
    ‖x‖ ≺₀ 1 ↔ Near (𝓝 0) x := by
  rw [little_iff_isLittleO, Asymptotics.isLittleO_one_iff]
  exact tendsto_zero_iff_norm_tendsto_zero.symm

theorem tiny_iff {x : Hy ℝ} : x ≺₀ 1 ↔ Near (𝓝 0) x := by
  rw [little_iff_isLittleO, Asymptotics.isLittleO_one_iff]; rfl

section
variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]
  [TopologicalSpace E] [TopologicalSpace F] {u : Gauge E} {v : Gauge F}
  {x y : Hy (E × F)}

theorem Matched.fst (h : Matched (u.prod v) x y) : Matched u x.1 y.1 :=
  ⟨h.left.map (.of_forall fun _ => And.left), h.right.map (.of_forall fun _ => And.left),
   h.close.map continuous_fst.continuousAt⟩

theorem Matched.snd (h : Matched (u.prod v) x y) : Matched v x.2 y.2 :=
  ⟨h.left.map (.of_forall fun _ => And.right), h.right.map (.of_forall fun _ => And.right),
   h.close.map continuous_snd.continuousAt⟩
end

/-! ## Gas -/

theorem gas_close {x y : Hy Seed} (h : Near (𝓝 0) (x - y)) : Gas.Close x y :=
  ⟨fun a => tiny_norm_iff.mpr
      (tendsto_pi_nhds.mp (h.map continuous_fst.continuousAt) a),
   fun a b => tiny_iff.mpr
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (h.map continuous_snd.continuousAt) a) b)⟩

namespace Gas

theorem Match.snd_matched {f g : Hy (Light × Tensor)} (h : Match m f g)
    (hf : f ≲g[outG m] 1) (hg : g ≲g[outG m] 1) :
    Matched (cdGauge m) f.2 g.2 := by
  refine ⟨out_snd hf, out_snd hg, tendsto_pi_nhds.mpr fun x => ?_⟩
  have hc := ((cdGauge_valid _).evValid.sub (out_snd hf) (out_snd hg)).mem
  by_cases hx : x = 0
  · subst x
    exact tendsto_const_nhds.congr' (hc.mono fun h' => h'.choose_spec.1.at_zero.symm)
  · have hh := (h x (.of_forall hx) (.const _)).2
    apply tiny_norm_iff.mp
    exact (Bound.of_le (.of_forall (norm_nonneg _))
      (.of_forall (norm_le_cnorm _ _ _))).trans_little hh

variable [BoxAPI] [StabilityAPI]

theorem stress_couples_gas {x y : Hy Seed} (hn : 10 + m + D ≤ n)
    (hx : Modeled (Gentle n) x.1) (hy : Modeled (Gentle n) y.1) :
    Couples D (srcG 1 n) (cdGauge m) stressSeed x y where
  tgt := cdGauge_valid _
  smooth' h := (ev_smooth (j := m) (D := max 1 D) (.inl rfl) hx h (by omega) (by omega)).mono
    fun hh => hh.stress
  matched h := by
    have hl : m + 8 ≤ n := by omega
    have gx := Gate.of_higher (.inl rfl) hx h.left hl hl
    have gy := Gate.of_higher (.inl rfl) hy h.right hl hl
    exact (StabilityAPI.matches_out gx gy (gas_close h.close)).snd_matched gx.bound gy.bound

omit [BoxAPI] in
theorem Gate.d_bound_one {x e : Hy Seed} (g : Gate 1 m x)
    (h : e ≲g[srcG 1 (m + 8)] 1) :
    dOutput 1 x e ≲g[outG m] 1 :=
  g.d_bound (lower_src h (by omega)).mem (lower_src h (by omega))

theorem dStress_couples_gas {x y : Hy (Seed × Seed)} (hn : 10 + m + D ≤ n)
    (hx : Modeled (Gentle n) x.1.1) (hy : Modeled (Gentle n) y.1.1) :
    Couples D ((srcG 1 n).prod (srcG 1 n)) (cdGauge m)
      (fun z => dStressSeed z.1 z.2) x y where
  tgt := cdGauge_valid _
  smooth' h := by
    simp only [mem_prod srcG_valid srcG_valid] at h
    have hs := ev_smooth (j := m) (D := max 1 D) (.inl rfl) hx (h.mono And.left)
      (by omega) (by omega)
    filter_upwards [hs, h] with _ hs h using hs.d_stress h.2
  matched h := by
    have hl : m + 8 ≤ n := by omega
    have gx := Gate.of_higher (.inl rfl) hx h.fst.left hl hl
    have gy := Gate.of_higher (.inl rfl) hy h.fst.right hl hl
    have ex := lower_src h.snd.left hl
    have ey := lower_src h.snd.right hl
    exact (StabilityAPI.matches_d gx gy (gas_close h.fst.close) ex ey
      (gas_close h.snd.close)).snd_matched (gx.d_bound_one ex) (gy.d_bound_one ey)

theorem stress_couples {x y : Hy Seed} (hn : 10 + m + D ≤ n)
    (hx : Climate c n x.1) (hy : Climate c n y.1) :
    Couples D (seedC c n) (cdGauge m) stressSeed x y := by
  cases hc : c.gas
  · exact (Couples.zero seedC_solid.valid (cdGauge_valid _)).congr fun z hz => by
      rw [seedC_eq_vac hc hz, stressSeed_zero]
  · exact (stress_couples_gas hn (hx.gentle hc) (hy.gentle hc)).comp (f := fun z => z)
      ((Couples.id seedC_solid.valid).drop seedC_srcG)

theorem dStress_couples {x y : Hy (Seed × Seed)} (hn : 10 + m + D ≤ n)
    (hx : Climate c n x.1.1) (hy : Climate c n y.1.1) :
    Couples D ((seedC c n).prod (seedC c n)) (cdGauge m)
      (fun z => dStressSeed z.1 z.2) x y := by
  have hv := (seedC_solid (c := c) (k := n)).valid
  cases hc : c.gas
  · exact (Couples.zero (hv.prod hv) (cdGauge_valid _)).congr fun z hz => by
      rw [seedC_eq_vac hc ((mem_prod hv hv).mp hz).1, dStressSeed_zero]
  · exact (dStress_couples_gas hn (hx.gentle hc) (hy.gentle hc)).comp (f := fun z => z)
      ((Couples.id (hv.prod hv)).drop (seedC_srcG.prod seedC_srcG))

end Gas

/-! ## A normalized estimate for log growth -/

def height {q : ℕ} (a : V q) := 1 + |ell a|

def forceNorm (m : ℕ) (f : Force) (a : V 4) :=
  max (cnorm m f.1 a) (cnorm m f.2 a)

theorem forceNorm_smul {f : Force} (hf : (forceC c m).mem f) (b : ℝ)
    {a : V 4} (ha : a ≠ 0) :
    forceNorm m (b • f) a = |b| * forceNorm m f a := by
  obtain ⟨h1, h2⟩ := mem_forceC.mp hf
  simp only [forceNorm, Prod.smul_fst, Prod.smul_snd]
  rw [cnorm_const_smul _ (cd_of_mem h1 le_rfl) ha,
      cnorm_const_smul _ (cd_of_mem (mem_capG.mp h2).2 le_rfl) ha,
      mul_max_of_nonneg _ _ (abs_nonneg b)]

theorem LogBound.smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} {r : ℝ} (h : LogBound n f r) (hf : (cdGauge n).mem f) (b : ℝ) :
    LogBound n (b • f) (|b| * r) := by
  intro a ha
  rw [cnorm_const_smul _ (cd_of_mem hf le_rfl) ha, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h a ha) (abs_nonneg b)

theorem LogCtrl.smul {x : Ctrl} {r : ℝ} (h : LogCtrl n x r) (hx : (ctrlC c n).mem x) (b : ℝ) :
    LogCtrl n (b • x) (|b| * r) := by
  obtain ⟨h₀, hs, hg⟩ := mem_ctrlC.mp hx
  obtain ⟨hm, hf⟩ := mem_seedC.mp h₀
  refine ⟨h.metric.smul hm b, ?_, h.stress.smul (mem_capG.mp hs).2 b, h.gauge.smul hg b⟩
  intro a p ha
  rw [Prod.smul_fst, Prod.smul_snd, Gas.pnorm_smul (F := x.1.2) hf.choose_spec.2.1 _ ha, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.launch a p ha) (abs_nonneg b)

theorem unnormalize_real {C t z : ℝ} (ht : 0 ≤ t)
    (h : ∀ b : ℝ, |b| * t ≤ 1 → |b| * z ≤ C) :
    z ≤ C * t := by
  rcases ht.eq_or_lt with h0|hp
  · subst t
    rw [mul_zero]
    by_contra! hz
    have he := h ((|C| + 1) / z) (by simp)
    rw [abs_of_pos (by positivity), div_mul_cancel₀ _ hz.ne'] at he
    linarith only [le_abs_self C, he]
  · have he := h t⁻¹ (by rw [abs_of_pos (by positivity), inv_mul_cancel₀ hp.ne'])
    rw [abs_of_pos (by positivity), inv_mul_le_iff₀ hp, mul_comm] at he
    exact he

theorem renormalize {L : Ctrl → Force} (hl : BoundOp (ctrlC c n) (forceC c m) L) {C : ℝ}
    (h : ∀ x r a, (ctrlC c n).mem x → LogCtrl n x r → a ≠ 0 → r * height a ≤ 1 →
      forceNorm m (L x) a ≤ C)
    {x : Ctrl} {r : ℝ} (hx : (ctrlC c n).mem x) (hr : LogCtrl n x r) :
    LogForce m (L x) (C * r) := by
  have hh (a : V 4) (ha : a ≠ 0) : forceNorm m (L x) a ≤ C * r * height a := by
    rw [mul_assoc]
    refine unnormalize_real ((cnorm_nonneg ..).trans (hr.metric a ha)) ?_
    intro b hb
    rw [← forceNorm_smul (hl.mem hx) b ha, ← hl.smul b hx]
    exact h _ _ _ (hl.src.smul_mem b hx) (hr.smul hx b) ha (by rwa [mul_assoc])
  exact ⟨fun a ha => le_trans (le_max_left ..) (hh a ha),
    fun a ha => le_trans (le_max_right ..) (hh a ha)⟩

theorem normalized_uniform {S : Set Data} {L : Data → Ctrl → Force}
    (hl : ∀ d ∈ S, BoundOp (ctrlC c n) (forceC c m) (L d))
    (h : ∀ (d : Hy Data) (x : Hy Ctrl) (r : Hy ℝ) (a : Hy (V 4)), Ev (d ∈ S) →
      Ev ((ctrlC c n).mem x) → Ev (LogCtrl n x r) → Ev (a ≠ 0) →
      Ev (r * height a ≤ 1) → ∃ C : ℝ, Ev (forceNorm m (L d x) a ≤ C)) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃d⦄, d ∈ S → ∀ ⦃x⦄, (ctrlC c n).mem x →
      ∀ ⦃r⦄, LogCtrl n x r → LogForce m (L d x) (C * r) := by
  let W := Data × Ctrl × ℝ × V 4
  let ok (w : W) := w.1 ∈ S ∧ (ctrlC c n).mem w.2.1 ∧ LogCtrl n w.2.1 w.2.2.1 ∧
      w.2.2.2 ≠ 0 ∧ w.2.2.1 * height w.2.2.2 ≤ 1
  let f (w : W) := forceNorm m (L w.1 w.2.1) w.2.2.2
  have aux : ∃ C : ℝ, 0 < C ∧ Ev (∀ w, ok w → f w ≤ C) := by
    apply uniform_constant (fun C w => ok w → f w ≤ C)
    intro w
    by_cases hw : Ev (ok w)
    · simp only [ok, ev_and] at hw
      obtain ⟨hd, hx, hr, ha, he⟩ := hw
      obtain ⟨C, hC⟩ := h _ _ _ _ hd hx hr ha he
      exact ⟨C, hC.mono fun hh _ hle _ => hh.trans hle⟩
    · exact ⟨0, (ev_not.mpr hw).mono fun hw _ _ hw' => (hw hw').elim⟩
  obtain ⟨C, hC, hh⟩ := aux
  refine ⟨C, hC, fun d hd x hx r hr => renormalize (hl d hd) ?_ hx hr⟩
  exact fun x r a hx hr ha he => ev_const.mp hh (d, x, r, a) ⟨hd, hx, hr, ha, he⟩

open Gas

theorem seed_growth {x : Hy Ctrl} {r : Hy ℝ} (h : Ev (LogCtrl n x r)) (hm : m ≤ n) :
    SrcGrowth m x.1 r := by
  constructor
  · intro a ha
    apply Bound.of_le (.of_forall (cnorm_nonneg ..))
    filter_upwards [h, ha] with _ hh ha using (cnorm_mono hm).trans (hh.metric _ ha)
  · intro y p hy
    apply Bound.of_le (.of_forall pnorm_nonneg)
    filter_upwards [h, hy] with _ hh hy using (pnorm_mono hm).trans (hh.launch _ _ hy)

theorem gas_growth [Gas.StabilityAPI] {y : Hy Seed} (hy : y ≲g[seedC c n] 1)
    (hc : Climate c n y.1) {x : Hy Ctrl} {r : Hy ℝ} (h : Ev (LogCtrl n x r))
    (hx : Ev ((ctrlC c n).mem x)) (hn : m + 8 ≤ n)
    {a : Hy (V 4)} (ha : Ev (a ≠ 0)) (hr : Ev (r * height a ≤ 1)) :
    cnorm m (dStressSeed y x.1) a ≲ 1 := by
  cases hg : c.gas
  · have he : Ev (cnorm m (dStressSeed y x.1) a = 0) :=
      hy.mem.mono fun hm => by rw [seedC_eq_vac hg hm, dStressSeed_zero, cnorm_zero_fun]
    exact (Bound.of_ev_eq he).trans (.const _)
  · have g := Gas.Gate.of_higher (.inl rfl) (hc.gentle hg) (seedC_srcG.gbound hy) hn hn
    have he : Ev ((srcG 1 (m + 8)).mem x.1) := hx.mono fun hmx =>
      seedC_srcG.mem ((seedC_drop hn).mem (mem_ctrlC.mp hmx).1)
    apply ((Gas.StabilityAPI.growth g he (seed_growth h hn)) a ha).2.trans
    refine Bound.of_le ?_ hr
    filter_upwards [h, ha] with _ hh ha using
      (cnorm_nonneg ..).trans (hh.metric _ ha)

/-! ## From geometric estimates to coupled maps

Passing to a `Gravity.Source` includes its quantitative domain condition and
brings jet control for matched pairs. -/

section Passage

open Gravity

local notation "X" => V 4
variable {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : Source A} {t : Source B}

/-- Domain condition with all sufficiently large constants. -/
def Clear (s : Source A) (x : Hy A) :=
  ∃ N : ℝ, ∀ M ≥ N, Ev (∀ a, a ≠ 0 → s.safe a M x)

theorem Clear.field (x : Hy (X → F)) : Clear (.field n) x :=
  ⟨0, fun _ _ => .of_forall fun _ _ => trivial⟩

theorem Clear.metric {x : Hy Tensor} (h : Modeled Base x) : Clear (.metric n) x := by
  obtain ⟨N, -, hN⟩ := det_bound_modeled h
  exact ⟨N, fun _ hM => hN.mono fun h a ha =>
    (h a ha).trans (mul_le_mul_of_nonneg_right hM (abs_nonneg _))⟩

theorem Gravity.Controls.ultra_bound {x : Hy A} {f : A → X → F}
    (hf : Controls s m f) (hs : Clear s x) (h : x ≲g[s.space] 1) :
    f x ≲g[cdGauge m] 1 := by
  obtain ⟨N, hN⟩ := hs
  obtain ⟨M, -, hM⟩ := s.valid.evValid.bound_one.mp h
  obtain ⟨C, hC, h'⟩ := hf.bound M N
  exact (cdGauge_valid _).evValid.bound_one.mpr ⟨C, hC,
    by filter_upwards [hM, hN _ le_rfl] with _ hM hN using h' hM hN⟩

theorem Gravity.Controls.near {x y : Hy A} {f : A → X → F}
    (hf : Controls s m f) (hx : Clear s x) (hy : Clear s y)
    (h : x ≲g[s.space] 1) (l : y ≲g[s.space] 1)
    (hd : ∀ a, a ≠ 0 → x - y ≺₀g[s.loc a] 1) :
    Near (𝓝 0) (f x - f y) := by
  refine tendsto_pi_nhds.mpr fun a => ?_
  by_cases ha : a = 0
  · subst a
    apply tendsto_const_nhds.congr'
    filter_upwards [h.mem, l.mem] with _ h l
    rw [Pi.sub_apply, hf.at_zero h, hf.at_zero l, sub_self]
    rfl
  obtain ⟨N₁, h₁⟩ := hx
  obtain ⟨N₂, h₂⟩ := hy
  have v := s.valid.evValid
  obtain ⟨M, -, hM⟩ := (s.valid.prod s.valid).evValid.bound_one.mp
    ((v.prod_iff v (z := (x, y))).mpr ⟨h, l⟩)
  obtain ⟨C, hC, h'⟩ := hf.lip M (max N₁ N₂)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hM, h₁ _ (le_max_left ..), h₂ _ (le_max_right ..),
    (s.locValid ha).evValid.little_one.mp (hd a ha) ((ε / 2) / C) (by positivity)]
    with _ hM hx hy hd
  have hr := h' ha (s.drop ha hM.1) (hx a ha) (s.drop ha hM.2) (hy a ha) hd
  rw [mul_div_cancel₀ _ hC.ne'] at hr
  rw [Pi.zero_apply, dist_zero_right]
  exact ((norm_le_cnorm ..).trans hr.2).trans_lt (half_lt_self hε)

variable [TopologicalSpace A] [TopologicalSpace B]
  {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {u : Gauge E} {x y : Hy E} {f : E → A}

structure Passage (D : ℕ) (u : Gauge E) (s : Source A) (f : E → A) (x y : Hy E) : Prop where
  couples : Couples D u s.space f x y
  left : Clear s (f x)
  right : Clear s (f y)
  jets : Matched u x y → ∀ a, a ≠ 0 → f x - f y ≺₀g[s.loc a] 1

theorem Passage.pair {g : E → B} (h : Passage D u s f x y) (k : Passage D u t g x y) :
    Passage D u (s.withRight t) (fun z => (f z, g z)) x y where
  couples := h.couples.pair k.couples
  left := h.left
  right := h.right
  jets hm a ha := ((s.locValid ha).evValid.prod_iff (t.locValid ha).evValid).mpr
    ⟨h.jets hm a ha, k.jets hm a ha⟩

theorem Gravity.Controls.after {g : A → X → F} (hg : Controls s m g)
    (h : Passage D u s f x y) :
    Couples D u (cdGauge m) (fun z => g (f z)) x y where
  tgt := cdGauge_valid _
  smooth' hx := by
    obtain ⟨N, hN⟩ := h.left
    filter_upwards [h.couples.smooth' hx, hN _ le_rfl] with _ hf hN using
      (hg.smooth _ hf.apply_mem ⟨N, hN⟩).comp hf (le_max_left ..)
  matched hm := by
    have hx := (h.couples.matched hm).left
    have hy := (h.couples.matched hm).right
    exact ⟨hg.ultra_bound h.left hx, hg.ultra_bound h.right hy,
      hg.near h.left h.right hx hy (h.jets hm)⟩

theorem Couples.field [FiniteDimensional ℝ F] {g : E → X → F}
    (h : Couples D u (cdGauge n) g x y) (hm : m < n) :
    Passage D u (.field m) g x y where
  couples := h.drop (cdGauge_drop hm.le)
  left := .field _
  right := .field _
  jets hh a ha := by
    have hr := h.matched hh
    have hz := (cdGauge_valid _).evValid.sub hr.left hr.right
    have hcn := cnorm_tiny_ultra hz hr.close hm (x := a) (B := {a})
      isCompact_singleton ha.symm (.of_forall rfl)
    refine ⟨cnorm m (g x - g y) a, ?_, ?_⟩
    · exact hz.mem.mono fun h => ⟨(cd_of_mem h (Nat.cast_le.mpr hm.le)).contDiffAt ha, le_rfl⟩
    · exact Budget.little_base.mpr (tiny_iff.mpr hcn)

theorem Couples.metric {g : E → Tensor}
    (h : Couples D u (cdGauge n) g x y)
    (hx : Modeled Base (g x)) (hy : Modeled Base (g y)) (hm : m < n) :
    Passage D u (.metric m) g x y :=
  ⟨(h.field hm).couples, .metric hx, .metric hy, (h.field hm).jets⟩

end Passage

/-! ## Coupled operators -/

theorem canonical_est {x y : Hy Tensor} (hn : m + 4 ≤ n)
    (hx : Modeled Base x) (hy : Modeled Base y) :
    Couples D (cdGauge n) (cdGauge m) canonical x y := by
  have h := Couples.id (D := D) (x := x) (y := y) (cdGauge_valid n)
  have h := (canonical_controls m).after (h.metric hx hy (by omega))
  exact h

theorem divert_est {x y : Hy (Tensor × Tensor)} (hn : m + 4 ≤ n)
    (hx : Modeled Base x.1) (hy : Modeled Base y.1) :
    Couples D ((cdGauge n).prod (cdGauge n)) (cdGauge m)
      (fun z => divert z.1 z.2) x y := by
  have v := cdGauge_valid (E := EAlg.Ten ℝ) (n := 4) n
  have h := Couples.id (D := D) (x := x) (y := y) (v.prod v)
  have h := (divert_controls m).after
    (((h.fst v).metric hx hy (by omega)).pair ((h.snd v).field (by omega)))
  exact h

section
variable [BoxAPI] [StabilityAPI]

theorem stressOp_est {x y : Hy Seed}
    (hn : 10 + m + D ≤ n) (hx : Climate c n x.1) (hy : Climate c n y.1) :
    Couples D (seedC c n) (cdGauge m) stressOp x y := by
  have h := (Couples.id (D := D) (x := x) (y := y)
    (seedC_solid (c := c) (k := n)).valid).fst (cdGauge_valid _)
  have hg := (grav_controls m).after (h.metric hx.base hy.base (by omega))
  unfold stressOp
  exact hg.sub (Gas.stress_couples hn hx hy)

theorem stressLin_est {x y : Hy (Seed × Seed)}
    (hn : 10 + m + D ≤ n) (hx : Climate c n x.1.1) (hy : Climate c n y.1.1) :
    Couples D ((seedC c n).prod (seedC c n)) (cdGauge m)
      (fun z => stressLin z.1 z.2) x y := by
  have v := (seedC_solid (c := c) (k := n)).valid
  have h := Couples.id (D := D) (x := x) (y := y) (v.prod v)
  have hg := (h.fst v).fst (cdGauge_valid _)
  have hk := (h.snd v).fst (cdGauge_valid _)
  have hl := (gravLin_controls m).after
    ((hg.metric hx.base hy.base (by omega)).pair (hk.field (by omega)))
  unfold stressLin
  exact hl.sub (Gas.dStress_couples hn hx hy)
end

section

abbrev trio (c : Mode) (n : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Gauge (Seed × Tensor × (V 4 → F)) :=
  (seedC c n).prod ((capG c.α (cdGauge n)).prod (cdGauge n))

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  {u : Gauge E} {x y : Hy E}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Couples

variable {f : E → Seed × Tensor × (V 4 → F)} (h : Couples D u (trio c n) f x y)
include h

theorem seed : Couples D u (seedC c n) (fun z => (f z).1) x y :=
  h.fst seedC_solid.valid

theorem g : Couples D u (cdGauge n) (fun z => (f z).1.1) x y :=
  h.seed.fst (cdGauge_valid _)

theorem stress : Couples D u (cdGauge n) (fun z => (f z).2.1) x y :=
  ((h.snd ((capG_valid (cdGauge_valid _)).prod (cdGauge_valid _))).fst
    (capG_valid (cdGauge_valid _))).unrestrict (cdGauge_valid _)

theorem last : Couples D u (cdGauge n) (fun z => (f z).2.2) x y :=
  (h.snd ((capG_valid (cdGauge_valid _)).prod (cdGauge_valid _))).snd (cdGauge_valid _)

end Couples

theorem Couples.post {A B : Type} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A]
    [AddCommGroup B] [Module ℝ B] [TopologicalSpace B]
    {v : Gauge A} {w : Gauge B} {f : E → A} {g : A → B}
    (h : Couples D u v f x y) (k : Couples D v w g (f x) (f y)) :
    Couples D u w (fun z => g (f z)) x y := k.comp h

variable {d : E → Data} {a : E → Ctrl}
  (hd : Couples D u (dataC c n) d x y) (ha : Couples D u (ctrlC c n) a x y)
include hd ha

theorem via_driver (hn : m + 2 ≤ n) :
    Couples D u (cdGauge m) (fun z => driver (d z) (a z)) x y := by
  have h := (gaugeC_controls m).after ((hd.last.field (by omega)).pair (ha.g.field (by omega)))
  unfold driver
  exact h.sub (ha.last.drop (cdGauge_drop (by omega)))

theorem via_gauge (hn : m + 4 ≤ n) :
    Couples D u (cdGauge m) (fun z => gaugeZ (d z).2.2 (driver (d z) (a z))) x y := by
  have h := via_driver hd ha (m := m + 2) (by omega)
  have h := (gaugeZ_controls m).after ((hd.last.field (by omega)).pair (h.field (by omega)))
  exact h

variable [BoxAPI] [StabilityAPI]
  (hn : 10 + m + D ≤ n)
  (hx : Climate c n (d x).1.1) (hy : Climate c n (d y).1.1)
  (hs : ∀ z, u.mem z → Cap c.α (d z).2.1 ∧ Cap c.α (a z).2.1)
include hn hx hy hs

theorem via_linOp : Couples D u (forceC c m) (fun z => linOp (d z) (a z)) x y := by
  have h₁ := (hd.seed.pair ha.seed).post (stressLin_est hn hx hy)
  have h₁ := (h₁.sub (ha.stress.drop (cdGauge_drop (by omega)))).add
    (via_gauge hd ha (by omega))
  have hg := hd.g.metric hx.base hy.base (show m + 1 < n by omega)
  have h₂ := ((divert_controls m).after (hg.pair (ha.stress.field (by omega)))).add
    ((divertLin_controls m).after
      (hg.pair ((ha.g.field (by omega)).pair (hd.stress.field (by omega)))))
  have h := h₁.pair (h₂.restrict (capG_valid (cdGauge_valid _)) fun z hz => by
    simpa only [linOp] using cap_linOp (hs z hz).1 (hs z hz).2)
  unfold linOp
  exact h

theorem via_modOp (hu : u.Valid) {j : E → Tensor} (hj : Couples D u (cdGauge n) j x y)
    (hx' : Modeled Base ((d x).1.1 + j x)) (hy' : Modeled Base ((d y).1.1 + j y)) :
    Couples D u (forceC c m) (fun z => modOp (d z) (j z) (a z)) x y := by
  have h := via_linOp hd ha hn hx hy hs
  have hp := gravPrin_controls m
  have hg := ha.g.field (show m + 2 < n by omega)
  have hm := (hp.after (((hd.g.add hj).metric hx' hy' (by omega)).pair hg)).sub
    (hp.after ((hd.g.metric hx.base hy.base (by omega)).pair hg))
  unfold modOp
  exact h.add (hm.pair (Couples.zero hu (capG_valid (cdGauge_valid _))))

theorem via_remainder (hu : u.Valid)
    (hx' : Climate c n ((d x).1.1 + (a x).1.1)) (hy' : Climate c n ((d y).1.1 + (a y).1.1)) :
    Couples D u (forceC c m) (fun z => remainder (d z) (a z)) x y := by
  have h₁ := ((hd.seed.add ha.seed).post (stressOp_est hn hx' hy')).sub
    (hd.seed.post (stressOp_est hn hx hy))
  have h₁ := (h₁.sub (ha.stress.drop (cdGauge_drop (by omega)))).add
    (via_gauge hd ha (by omega))
  have hl : m + 4 ≤ n := by omega
  have h₂ := (((hd.g.add ha.g).pair (hd.stress.add ha.stress)).post
    (divert_est hl hx'.base hy'.base)).sub
      ((hd.g.pair hd.stress).post (divert_est hl hx.base hy.base))
  have h := h₁.pair (h₂.restrict (capG_valid (cdGauge_valid _)) fun z hz => by
    simpa only [incOp] using cap_incOp (hs z hz).1 (hs z hz).2)
  have h := h.sub (via_modOp hd ha hn hx hy hs hu ha.g hx'.base hy'.base)
  unfold remainder incOp
  exact h

end

theorem driver_mem_est {d : Data} {x : Ctrl}
    (hd : (dataC c 8).mem d) (hx : (ctrlC c 8).mem x) :
    (cdGauge 3).mem (driver d x) := by
  have hd' := (dataC_solid (c := c) (k := 8)).valid
  have hx' := (ctrlC_solid (c := c) (k := 8)).valid
  have h := Couples.id (D := 0) (x := (d, x)) (y := (d, x)) (hd'.prod hx')
  have hs := (via_driver (h.fst hd') (h.snd hx') (m := 3) (by decide)).smooth
    (.of_forall ((mem_prod hd' hx').mpr ⟨hd, hx⟩))
  exact (ev_const.mp hs).apply_mem

section
variable [BoxAPI] [StabilityAPI]

theorem modOp_est {x y : Hy (Data × Tensor × Ctrl)}
    (hn : 10 + m + D ≤ n) (hx : Climate c n x.1.1.1) (hy : Climate c n y.1.1.1)
    (hx' : Modeled Base (x.1.1.1 + x.2.1)) (hy' : Modeled Base (y.1.1.1 + y.2.1)) :
    Couples D ((dataC c n).prod ((cdGauge n).prod (ctrlC c n))) (forceC c m)
      (fun z => modOp z.1 z.2.1 z.2.2) x y := by
  have hd := (dataC_solid (c := c) (k := n)).valid
  have hk := (ctrlC_solid (c := c) (k := n)).valid
  have hj := cdGauge_valid (E := EAlg.Ten ℝ) (n := 4) n
  have hv := hd.prod (hj.prod hk)
  have h := Couples.id (D := D) (x := x) (y := y) hv
  have hk' := h.snd (hj.prod hk)
  have hh := via_modOp (h.fst hd) (hk'.snd hk) hn hx hy
    (fun _ hm => ⟨hm.choose_spec.1.2.1.1, hm.choose_spec.2.2.2.1.1⟩) hv (hk'.fst hj) hx' hy'
  exact hh

theorem remainder_est {x y : Hy (Data × Ctrl)}
    (hn : 10 + m + D ≤ n) (hx : Climate c n x.1.1.1) (hy : Climate c n y.1.1.1)
    (hx' : Climate c n (x.1.1.1 + x.2.1.1)) (hy' : Climate c n (y.1.1.1 + y.2.1.1)) :
    Couples D ((dataC c n).prod (ctrlC c n)) (forceC c m)
      (fun z => remainder z.1 z.2) x y := by
  have hd := (dataC_solid (c := c) (k := n)).valid
  have hk := (ctrlC_solid (c := c) (k := n)).valid
  have h := Couples.id (D := D) (x := x) (y := y) (hd.prod hk)
  have hh := via_remainder (h.fst hd) (h.snd hk) hn hx hy
    (fun _ hm => ⟨hm.choose_spec.1.2.1.1, hm.choose_spec.2.2.1.1⟩) (hd.prod hk) hx' hy'
  exact hh

theorem linOp_est {d : Data}
    (hn : 10 + m ≤ n) (hc : Climate c n d.1.1) (hd : (dataC c n).mem d) (ht : Tune c d) :
    BoundOp (ctrlC c n) (forceC c m) (linOp d) := by
  have vd := (dataC_solid (c := c) (k := n)).valid
  have vk := (ctrlC_solid (c := c) (k := n)).valid
  have h := Couples.id (D := 0) (x := (d, 0)) (y := (d, 0)) (vd.prod vk)
  have hh := via_linOp (h.fst vd) (h.snd vk) hn hc hc
    (fun _ hm => ⟨hm.choose_spec.1.2.1.1, hm.choose_spec.2.2.1.1⟩)
  exact ev_const.mp (hh.boundOp vd (.of_forall hd) (.of_forall
    (ht.linOp_linear.pre vk (fun _ => (ctrlC_drop (by omega)).mem))))

end

/-! ## Checking the growth estimate

Assume normalized log growth. Evaluate at a point `a` with
`r (1 + |ell a|) ≤ 1`. The geometric part acts on jets there,
and for matter we can use the global growth premise directly. -/

section
open Gravity

variable {a : Hy (V 4)} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f g : Hy (V 4 → F)}
  {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
  {s : Source A} {t : Source B}

structure Focus (a : Hy (V 4)) (m : ℕ) (f : Hy (V 4 → F)) : Prop where
  ne : Ev (a ≠ 0)
  bound : f ≲g[here m a] 1

structure Spot (a : Hy (V 4)) (s : Source A) (x : Hy A) : Prop where
  ne : Ev (a ≠ 0)
  bound : x ≲g[s.loc a] 1
  clear : Clear s x

theorem here_ev (ha : Ev (a ≠ 0)) : EvValid (here (E := F) m a) :=
  ha.mono (here_valid _)

theorem spot_ev (s : Source A) (ha : Ev (a ≠ 0)) : EvValid (s.loc a) :=
  ha.mono s.locValid

namespace Focus

theorem drop (h : Focus a n f) (hm : m ≤ n) : Focus a m f :=
  ⟨h.ne, h.bound.map (.of_forall fun _ l =>
    ⟨l.1.of_le (Nat.cast_le.mpr hm), (cnorm_mono hm).trans l.2⟩)⟩

theorem field (h : Focus a n f) (hm : m ≤ n) : Spot a (.field m) f :=
  ⟨h.ne, (h.drop hm).bound, .field _⟩

theorem metric {g : Hy Tensor} (h : Focus a n g) (hg : Modeled Base g) (hm : m ≤ n) :
    Spot a (.metric m) g :=
  ⟨h.ne, (h.drop hm).bound, .metric hg⟩

theorem add (h : Focus a m f) (l : Focus a m g) : Focus a m (f + g) :=
  ⟨h.ne, (here_ev h.ne).add h.bound l.bound⟩

theorem sub (h : Focus a m f) (l : Focus a m g) : Focus a m (f - g) :=
  ⟨h.ne, (here_ev h.ne).sub h.bound l.bound⟩

theorem of_cd (ha : Ev (a ≠ 0)) (h : f ≲g[cdGauge m] 1) : Focus a m f :=
  ⟨ha, h.map (ha.mono fun ha _ hf => ⟨hf.1.contDiffAt ha, hf.3 ha⟩)⟩

theorem of_cnorm (ha : Ev (a ≠ 0)) (hf : Ev ((cdGauge m).mem f))
    (h : cnorm m f a ≲ 1) : Focus a m f := by
  refine ⟨ha, cnorm m f a, ?_, Budget.base.of_bound h⟩
  filter_upwards [ha, hf] with _ ha hf using ⟨(cd_of_mem hf le_rfl).contDiffAt ha, le_rfl⟩

theorem cnorm_bound (h : Focus a m f) : ∃ C : ℝ, Ev (cnorm m f a ≤ C) :=
  let ⟨C, _, hC⟩ := (here_ev h.ne).bound_one.mp h.bound
  ⟨C, hC.mono fun h => h.2⟩

theorem of_log {r : Hy ℝ} (ha : Ev (a ≠ 0)) (hr : Ev (r * height a ≤ 1))
    (h : Ev (LogBound m f r)) (hf : Ev ((cdGauge m).mem f)) : Focus a m f := by
  apply of_cnorm ha hf (Bound.of_le (.of_forall (cnorm_nonneg ..)) ?_)
  filter_upwards [h, ha, hr] with _ h ha hr using (h _ ha).trans hr

end Focus

theorem Spot.pair {x : Hy A} {y : Hy B} (h : Spot a s x) (l : Spot a t y) :
    Spot a (s.withRight t) (x, y) :=
  ⟨h.ne, ((spot_ev s h.ne).prod_iff (spot_ev t h.ne)).mpr ⟨h.bound, l.bound⟩, h.clear⟩

theorem Gravity.Controls.focus {x : Hy A} {g : A → V 4 → F}
    (hg : Controls s m g) (h : Spot a s x) : Focus a m (g x) := by
  obtain ⟨N, hN⟩ := h.clear
  obtain ⟨M, -, hM⟩ := (spot_ev s h.ne).bound_one.mp h.bound
  obtain ⟨C, hC, h'⟩ := hg.point M N
  refine ⟨h.ne, (here_ev h.ne).bound_one.mpr ⟨C, hC, ?_⟩⟩
  filter_upwards [h.ne, hM, hN _ le_rfl] with _ ha hM hN using h' ha hM (hN _ ha)

variable [BoxAPI] [StabilityAPI]

theorem gas_focus {y : Hy Seed} (hc : Climate c n y.1) (hy : y ≲g[seedC c n] 1)
    {x : Hy Ctrl} {r : Hy ℝ} (hx : Ev ((ctrlC c n).mem x)) (h : Ev (LogCtrl n x r))
    (ha : Ev (a ≠ 0)) (hr : Ev (r * height a ≤ 1)) (hn : 10 + m ≤ n) :
    Focus a m (dStressSeed y x.1) := by
  apply Focus.of_cnorm ha _ (gas_growth hy hc h hx (by omega) ha hr)
  have v := (seedC_solid (c := c) (k := n)).valid
  have hs := (dStress_couples (D := 0) (x := (y, x.1)) (y := (y, x.1)) hn hc hc).smooth (by
    filter_upwards [hy.mem, hx] with _ hy hx using (mem_prod v v).mpr ⟨hy, (mem_ctrlC.mp hx).1⟩)
  exact hs.mono fun h => h.apply_mem

theorem lin_focus {d : Hy Data} (hc : Climate c n d.1.1) (hd : d ≲g[dataC c n] 1)
    {x : Hy Ctrl} {r : Hy ℝ} (hx : Ev ((ctrlC c n).mem x)) (h : Ev (LogCtrl n x r))
    (ha : Ev (a ≠ 0)) (hr : Ev (r * height a ≤ 1)) (hn : 10 + m ≤ n) :
    Focus a m (linOp d x).1 ∧ Focus a m (linOp d x).2 := by
  have hy : d.1 ≲g[seedC c n] 1 := hd.map (.of_forall fun _ h => h.1)
  have hg : Focus a n d.1.1 := .of_cd ha (hy.map (.of_forall fun _ h => h.1))
  have hs : Focus a n d.2.1 := .of_cd ha (hd.map (.of_forall fun _ h => h.2.1.2))
  have hb : Focus a n d.2.2 := .of_cd ha (hd.map (.of_forall fun _ h => h.2.2))
  have hg' : Focus a n x.1.1 := .of_log ha hr (h.mono LogCtrl.metric)
    (hx.mono fun hx => (mem_seedC.mp (mem_ctrlC.mp hx).1).1)
  have hs' : Focus a n x.2.1 := .of_log ha hr (h.mono LogCtrl.stress)
    (hx.mono fun hx => (mem_capG.mp (mem_ctrlC.mp hx).2.1).2)
  have hz : Focus a n x.2.2 := .of_log ha hr (h.mono LogCtrl.gauge)
    (hx.mono fun hx => (mem_ctrlC.mp hx).2.2)
  have h0 : m ≤ n := by omega
  have h1 : m + 1 ≤ n := by omega
  have h2 : m + 2 ≤ n := by omega
  unfold linOp stressLin driver
  constructor
  · have hf := (gravLin_controls m).focus ((hg.metric hc.base h2).pair (hg'.field h2))
    have hf := (hf.sub (gas_focus hc hy hx h ha hr hn)).sub (hs'.drop h0)
    have hq := ((gaugeC_controls (m + 1)).focus ((hb.field h2).pair (hg'.field h2))).sub (hz.drop h1)
    have hv := (gaugeZ_controls m).focus ((hb.field h0).pair (hq.field le_rfl))
    exact hf.add hv
  · have hm := hg.metric hc.base h1
    have hv := (divert_controls m).focus (hm.pair (hs'.field h1))
    have hl := (divertLin_controls m).focus (hm.pair ((hg'.field h1).pair (hs.field h0)))
    exact hv.add hl

theorem growth_est [TransferAPI] {p k : ℕ} {K} (h : Setup c p k K)
    (hn : 10 + m ≤ n) (hl : n ≤ 1100 + baseLevel) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃d⦄, d ∈ K → ∀ ⦃x⦄, (ctrlC c n).mem x →
      ∀ ⦃r⦄, LogCtrl n x r → LogForce m (linOp d x) (C * r) := by
  have hv := dataC_drop (c := c) (show n ≤ baseReg c k by have := h.le_baseReg; omega)
  have hc {d : Hy Data} (hd : Ev (d ∈ K)) : Climate c n d.1.1 :=
    (h.climate_near (h.near hd)).drop (hl.trans h.le_budget)
  apply normalized_uniform
  · intro d hd
    exact linOp_est hn (hc (.of_forall hd)) (hv.mem (h.mem hd)) (h.tune_station hd)
  · intro d x r a hd hx hlog ha hr
    obtain ⟨h₁, h₂⟩ := lin_focus (hc hd) (hv.gbound (h.near hd).bound) hx hlog ha hr hn
    obtain ⟨B, hB⟩ := h₁.cnorm_bound
    obtain ⟨C, hC⟩ := h₂.cnorm_bound
    exact ⟨max B C, by filter_upwards [hB, hC] with _ hB hC using max_le_max hB hC⟩

end

public theorem provideSystem [TransferAPI] [BoxAPI] [StabilityAPI] : SystemAPI where
  canonical_couples := canonical_est
  divert_couples := divert_est
  driver_mem := driver_mem_est
  stressOp_couples := stressOp_est
  stressLin_couples := stressLin_est
  modOp_couples := modOp_est
  remainder_couples := remainder_est
  lin_growth h := growth_est h (by omega) (by omega)

public theorem provideConservation : Gas.Conservation where
  divert_stressField h hB := by
    have hu := h.sol hB
    funext x
    by_cases hx : x = 0
    · simp [hx]
    rw [stressField, stressOf, divert_congr (.refl _ _) (puncture_ev _ hx)]
    exact divert_stress ((cd_of_mem h.cd (by norm_num)).contDiffAt hx)
      ((eventually_ne_nhds hx).mono fun _ hy => h.base.good _ hy)
      (fun _ _ => hu.phase.contDiffAt hx)
      (.of_forall hu.phase.profile) (fun p => hu.eq _ p hx)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Render.provideSystem SmoothBranching.Render.provideConservation

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render
