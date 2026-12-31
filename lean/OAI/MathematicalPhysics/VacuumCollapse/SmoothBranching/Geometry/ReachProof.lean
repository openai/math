module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GraphBarrier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorNormalAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPush
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Reach
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetric
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GateAuxiliaryRamp
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Prompt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lite
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManLinear

/-!
# Reaching and trapping

Cf. Xd1.2, Xg1.3, Ac2.2; implements ReachAPI.

Work mostly with endpoint pairs inside a punctured or solid
cylinder bounded by outflow barriers, not individual curves.
In particular:

* By slab compactness the reachable relation is closed.
* By the barrier property we can move to a prompt endpoint
  at fixed time (move outward at the starting end or inward
  at the finishing end).
* Promptness gives a connecting ray, through a middle point
  if specified on a causal path.
* Use periodicity and/or long-segment limits and take
  direction limits to generate trapped rays.
* In the case with a unique trapping ray use recurrence to
  see the attraction. This uses absence of chronological loops
  (by approximation by metrics without trapping).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry

set_option autoImplicit false

noncomputable section

open Set Filter Lor Bichar
open scoped Topology Matrix.Norms.Elementwise

variable {g : Met} {a b : ℝ} {x y z : V 4}

namespace ReachAux

@[expose] public section

def Ω (g : Met) := {x | Bichar.Regular g x}

lemma open_Ω : IsOpen (Ω g) := isOpen_iff_mem_nhds.mpr fun _ h =>
  Bichar.Regular.eventually h

lemma reg : (ofSlice g).Regular 2 (Ω g) :=
  regular_ofSlice (fun _ h => Bichar.Regular.sliced h) open_Ω
    (fun _ h => (Bichar.Regular.cd h).contDiffWithinAt)

lemma temp : (ofSlice g).TemporalOn (fun x => x 0) (Ω g) :=
  temporalOn_ofSlice (fun _ h => Bichar.Regular.sliced h)

lemma closed_shell : IsClosed (shell a b) :=
  isClosed_Icc.preimage (continuous_rad.comp (txCLE 3).symm.continuous.snd)

lemma compact_shell {I : Set ℝ} (hI : IsCompact I) :
    IsCompact {x ∈ shell a b | x 0 ∈ I} := by
  refine ((hI.prod (isCompact_rad_le b)).image (txCLE 3).continuous).of_isClosed_subset
    (closed_shell.inter (hI.isClosed.preimage (continuous_apply 0))) ?_
  exact fun x hx => ⟨(x 0, sp x), ⟨hx.2, hx.1.2⟩, tx_sp x⟩

end

end ReachAux

open ReachAux

lemma limit_exists {ι X : Type} [TopologicalSpace X] {l : Ultrafilter ι}
    {S : Set X} (hc : IsCompact S) {f : ι → X}
    (h : ∀ᶠ i in (l : Filter ι), f i ∈ S) :
    ∃ x ∈ S, Tendsto f l (𝓝 x) :=
  hc.ultrafilter_le_nhds' (l.map f) h

lemma limit_shell {ι : Type} {l : Ultrafilter ι} {p : ι → V 4} {t : ℝ}
    (h : ∀ᶠ i in (l : Filter ι), p i ∈ shell a b)
    (ht : Tendsto (fun i => p i 0) l (𝓝 t)) :
    ∃ x : V 4, x 0 = t ∧ Tendsto p l (𝓝 x) := by
  obtain ⟨u, hu⟩ := exists_lt t
  obtain ⟨v, hv⟩ := exists_gt t
  obtain ⟨x, _, lim⟩ := limit_exists (compact_shell isCompact_Icc)
    (show ∀ᶠ i in (l : Filter ι), p i ∈ {x ∈ shell a b | x 0 ∈ Icc u v} from
      h.and (ht.eventually (Icc_mem_nhds hu hv)))
  exact ⟨x, tendsto_nhds_unique (((continuous_apply 0).tendsto x).comp lim) ht, lim⟩

lemma select {ι α : Type} [Nonempty α] {l : Filter ι} {R : ι → α → Prop}
    (h : ∀ᶠ i in l, ∃ x, R i x) : ∃ f : ι → α, ∀ᶠ i in l, R i (f i) :=
  ⟨fun i => Classical.epsilon (R i), h.mono (fun _ hi => Classical.epsilon_spec hi)⟩

namespace Setup

variable (s : Setup g a b)

local notation "G" => (ofSlice g)
local notation "K" => shell a b
local notation "J" => Lor.Causal (ofSlice g) (shell a b)

include s

public section

lemma sub : K ⊆ Ω g := fun _ h => s.regular _ h

lemma time_le (h : J x y) : x 0 ≤ y 0 :=
  (h.mono s.sub).temporal_le temp

/-- Endpoint relation is closed: locally in time we can work in a compact slab. -/
lemma closed_J [LimitAPI] : IsClosed {z : V 4 × V 4 | J z.1 z.2} := by
  apply isClosed_of_closure_subset
  rintro ⟨x, y⟩ h
  obtain ⟨c, hc⟩ := exists_lt (x 0)
  obtain ⟨d, hd⟩ := exists_gt (y 0)
  let S := {x ∈ K | x 0 ∈ Icc c d}
  have sub : S ⊆ Ω g := fun _ h => s.sub h.1
  have good := reg.toGoodOn.mono sub
  have cl := ((temp.mono sub).stronglyCausal good).isClosed_causal good (compact_shell isCompact_Icc)
  let U := {z : V 4 × V 4 | c < z.1 0 ∧ z.2 0 < d}
  have ho : IsOpen U :=
    (isOpen_lt continuous_const ((continuous_apply 0).comp continuous_fst)).inter
      (isOpen_lt ((continuous_apply 0).comp continuous_snd) continuous_const)
  have h' : (G).Causal S x y := by
    refine closure_minimal ?_ cl (ho.inter_closure ⟨⟨hc, hd⟩, h⟩)
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, p, hp, hm, hx', hy'⟩
    refine ⟨p, hp, fun t ht => ⟨hm ht, ?_⟩, hx', hy'⟩
    change p 0 = x at hx'
    change p 1 = y at hy'
    subst x y
    exact ⟨hx.le.trans (s.time_le (hp.causal_of_le hm ht.1 (Icc_subset_Icc le_rfl ht.2))),
      (s.time_le (hp.causal_of_le hm ht.2 (Icc_subset_Icc ht.1 le_rfl))).trans hy.le⟩
  exact h'.mono (fun _ h => h.1)

section Barriers
variable [Graph.BarrierAPI]

lemma barrier {r} {V : Set (V 4)}
    (hr : 0 < r) (mem : r ∈ Icc a b) (out : Radial g r) (h : (G).Causal V x y) :
    (r ≤ rad (sp x) → r ≤ rad (sp y)) ∧ (rad (sp y) ≤ r → rad (sp x) ≤ r) := by
  have reg : (RadGraph.const r).RegularNear g univ := by
    intro p _ hp
    have : rad (sp p) ∈ Icc a b := (show rad (sp p) = r from sub_eq_zero.mp hp).symm ▸ mem
    have hp' := s.regular p this
    exact ⟨hp'.cd.of_le (by decide), hp'.sliced_near⟩
  obtain ⟨h1, h2⟩ := (RadGraph.outflow_const out).causal_gap (RadGraph.reg_const hr)
    reg (fun _ _ => trivial) h
  simp only [RadGraph.gap_const, sub_neg, sub_nonpos] at h1 h2
  exact ⟨fun hx => le_of_not_gt (fun hy => hx.not_gt (h1 hy)), h2⟩

lemma lower {V : Set (V 4)} (h : (G).Causal V x y) (hx : x ∈ K) : a ≤ rad (sp y) := by
  rcases s.inner_nonneg.eq_or_lt with h0 | ha
  · rw [← h0]; exact rad_nonneg _
  · exact (s.barrier ha ⟨le_rfl, s.lt.le⟩ (s.inner ha.ne') h).1 hx.1

lemma upper {V : Set (V 4)} (h : (G).Causal V x y) (hy : y ∈ K) : rad (sp x) ≤ b :=
  (s.barrier (s.inner_nonneg.trans_lt s.lt) ⟨s.lt.le, le_rfl⟩ s.outer h).2 hy.2

lemma stays {p : ℝ → V 4} (hp : (G).CausalOn p (Icc 0 1))
    (hx : p 0 ∈ K) (hy : p 1 ∈ K) : MapsTo p (Icc 0 1) K := by
  intro t ht
  exact ⟨s.lower (hp.causal_of_le (mapsTo_univ ..) ht.1 (Icc_subset_Icc le_rfl ht.2)) hx,
    s.upper (hp.causal_of_le (mapsTo_univ ..) ht.2 (Icc_subset_Icc ht.1 le_rfl)) hy⟩

lemma causal {V : Set (V 4)} (h : (G).Causal V x y) (hx : x ∈ K) (hy : y ∈ K) :
    J x y := by
  obtain ⟨p, hp, _, rfl, rfl⟩ := h
  exact ⟨p, hp, s.stays hp hx hy, rfl, rfl⟩

lemma chron [PathTheory] (h : (G).Chron (Ω g) x y) (hx : x ∈ K) (hy : y ∈ K) :
    (G).Chron K x y := by
  obtain ⟨p, hp, hm, rfl, rfl⟩ := h
  exact ⟨p, hp, s.stays (hp.causalOn (fun _ ht => reg.good _ (hm ht))) hx hy, rfl, rfl⟩

end Barriers

omit s in
/-- Split at a time level. -/
lemma split {t : ℝ} (h : J x y) (ht : t ∈ Icc (x 0) (y 0)) :
    ∃ z : V 4, z 0 = t ∧ J x z ∧ J z y := by
  obtain ⟨p, hp, hm, rfl, rfl⟩ := h
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc zero_le_one
    ((continuous_apply 0).comp_continuousOn hp.continuousOn) ht
  exact ⟨_, e, hp.causal_of_le hm hu.1 (Icc_subset_Icc le_rfl hu.2),
    hp.causal_of_le hm hu.2 (Icc_subset_Icc hu.1 le_rfl)⟩

end

/-! ### Making finite bounds uniform -/

section Compact
variable [LimitAPI]

lemma compact_past {L : Set (V 4)} (hc : IsCompact L)
    (h : ∀ y ∈ L, ∃ D, ∀ x, J x y → y 0 - x 0 ≤ D) :
    ∃ D, ∀ y ∈ L, ∀ x, J x y → y 0 - x 0 ≤ D := by
  by_contra! bad
  choose y my x hJ hD using bad
  let l := Ultrafilter.of (atTop (α := ℝ))
  obtain ⟨z, hz, lim⟩ := limit_exists hc (f := y)
    (show ∀ᶠ n in (l : Filter ℝ), y n ∈ L from .of_forall my)
  obtain ⟨D, h⟩ := h z hz
  obtain ⟨d, hd⟩ := exists_gt (max D 0)
  obtain ⟨hD', hd⟩ := max_lt_iff.mp hd
  have he : ∀ᶠ n in (l : Filter ℝ), ∃ w : V 4, w 0 = y n 0 - d ∧ J w (y n) := by
    filter_upwards [(eventually_ge_atTop d).filter_mono (Ultrafilter.of_le _)] with n hn
    obtain ⟨w, hw, _, c⟩ := split (t := y n 0 - d) (hJ n)
      ⟨by linarith only [hn, hD n], sub_le_self _ hd.le⟩
    exact ⟨w, hw, c⟩
  obtain ⟨w, hw⟩ := select he
  obtain ⟨w', hw', lim'⟩ := limit_shell (hw.mono (fun _ h => h.2.left_mem))
    ((((continuous_apply 0).tendsto z).comp lim).sub_const d |>.congr'
      (hw.mono (fun _ h => h.1.symm)))
  have := h w' (s.closed_J.mem_of_tendsto (lim'.prodMk_nhds lim)
    (hw.mono (fun _ h => h.2)))
  rw [hw', sub_sub_cancel] at this
  exact hD'.not_ge this

lemma compact_future {L : Set (V 4)} (hc : IsCompact L)
    (h : ∀ y ∈ L, ∃ D, ∀ x, J y x → x 0 - y 0 ≤ D) :
    ∃ D, ∀ y ∈ L, ∀ x, J y x → x 0 - y 0 ≤ D := by
  by_contra! bad
  choose y my x hJ hD using bad
  let l := Ultrafilter.of (atTop (α := ℝ))
  obtain ⟨z, hz, lim⟩ := limit_exists hc (f := y)
    (show ∀ᶠ n in (l : Filter ℝ), y n ∈ L from .of_forall my)
  obtain ⟨D, h⟩ := h z hz
  obtain ⟨d, hd⟩ := exists_gt (max D 0)
  obtain ⟨hD', hd⟩ := max_lt_iff.mp hd
  have he : ∀ᶠ n in (l : Filter ℝ), ∃ w : V 4, w 0 = y n 0 + d ∧ J (y n) w := by
    filter_upwards [(eventually_ge_atTop d).filter_mono (Ultrafilter.of_le _)] with n hn
    obtain ⟨w, hw, c, _⟩ := split (t := y n 0 + d) (hJ n)
      ⟨le_add_of_nonneg_right hd.le, by linarith only [hn, hD n]⟩
    exact ⟨w, hw, c⟩
  obtain ⟨w, hw⟩ := select he
  obtain ⟨w', hw', lim'⟩ := limit_shell (hw.mono (fun _ h => h.2.right_mem))
    ((((continuous_apply 0).tendsto z).comp lim).add_const d |>.congr'
      (hw.mono (fun _ h => h.1.symm)))
  have := h w' (s.closed_J.mem_of_tendsto (lim.prodMk_nhds lim')
    (hw.mono (fun _ h => h.2)))
  rw [hw', add_sub_cancel_left] at this
  exact hD'.not_ge this

end Compact

/-! ### Moving to a prompt endpoint -/

omit s in
lemma radial {x : V 4} {P : V 4 → Prop} (h : ∀ᶠ w in 𝓝 x, P w) :
    ∀ᶠ r in 𝓝 (rad (sp x)), 0 ≤ r →
      ∃ w : V 4, w 0 = x 0 ∧ rad (sp w) = r ∧ P w := by
  have hlim : Tendsto (fun r => tx (x 0) (r • angle (sp x))) (𝓝 (rad (sp x))) (𝓝 x) := by
    have hc : Continuous (fun r : ℝ => tx (x 0) (r • angle (sp x))) :=
      (txCLE 3).continuous.comp (continuous_const.prodMk (continuous_id.smul continuous_const))
    simpa using hc.tendsto (rad (sp x))
  filter_upwards [hlim.eventually h] with r hr hr0
  exact ⟨tx (x 0) (r • angle (sp x)), rfl,
    by rw [sp_tx, rad_smul, abs_of_nonneg hr0, rad_angle, mul_one], hr⟩

section Move
variable [PathTheory] [LimitAPI] [Graph.BarrierAPI]

lemma move_start (h : J x y) :
    ∃ z : V 4, z 0 = x 0 ∧ J z y ∧ ¬ (G).Chron (Ω g) z y := by
  let S := {z : V 4 | (z ∈ K ∧ z 0 = x 0) ∧ J z y}
  have hc : IsCompact S :=
    (compact_shell isCompact_singleton).inter_right
      (s.closed_J.preimage (continuous_id.prodMk continuous_const))
  obtain ⟨z, ⟨⟨hz, ht⟩, hzy⟩, hmax⟩ := hc.exists_isMaxOn
    ⟨x, ⟨h.left_mem, rfl⟩, h⟩
    (continuous_rad.comp (txCLE 3).symm.continuous.snd).continuousOn
  refine ⟨z, ht, hzy, fun ch => ?_⟩
  obtain ⟨r, hr, he⟩ := ((eventually_mem_nhdsWithin (s := Ioi (rad (sp z)))).and
    ((radial (ch.eventually_left reg.toGoodOn open_Ω)).filter_mono nhdsWithin_le_nhds)).exists
  change rad (sp z) < r at hr
  obtain ⟨w, hwt, hwr, chw⟩ := he ((rad_nonneg _).trans hr.le)
  have cw := chw.causal reg.toGoodOn
  have hw : w ∈ K := ⟨hwr.symm ▸ hz.1.trans hr.le, s.upper cw h.right_mem⟩
  exact hr.not_ge (hwr.symm.trans_le <| hmax (show w ∈ S from
    ⟨⟨hw, hwt.trans ht⟩, s.causal cw hw h.right_mem⟩))

lemma move_end (h : J x y) (hpos : ∀ z, J x z → 0 < rad (sp z)) :
    ∃ z : V 4, z 0 = y 0 ∧ J x z ∧ ¬ (G).Chron (Ω g) x z := by
  let S := {z : V 4 | (z ∈ K ∧ z 0 = y 0) ∧ J x z}
  have hc : IsCompact S :=
    (compact_shell isCompact_singleton).inter_right
      (s.closed_J.preimage (continuous_const.prodMk continuous_id))
  obtain ⟨z, ⟨⟨hz, ht⟩, hxz⟩, hmin⟩ := hc.exists_isMinOn
    ⟨y, ⟨h.right_mem, rfl⟩, h⟩
    (continuous_rad.comp (txCLE 3).symm.continuous.snd).continuousOn
  refine ⟨z, ht, hxz, fun ch => ?_⟩
  obtain ⟨r, ⟨hr0, hr⟩, he⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT (hpos z hxz))).and
    ((radial (ch.eventually_right reg.toGoodOn open_Ω)).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨w, hwt, hwr, chw⟩ := he hr0.le
  have cw := chw.causal reg.toGoodOn
  have hw : w ∈ K := ⟨s.lower cw h.left_mem, hwr.trans_le <| hr.le.trans hz.2⟩
  exact hr.not_ge ((hmin (show w ∈ S from
    ⟨⟨hw, hwt.trans ht⟩, s.causal cw h.left_mem hw⟩)).trans hwr.le)

end Move

/-! ### Periodicity -/

variable {P : ℝ}

local notation "σ" => (tx P (0 : V 3))

omit s in
public lemma moveK (k : ℤ) : MapsTo (· + k • σ) K K := by
  intro x hx
  have h : sp (x + k • σ) = sp x := by
    change sp x + k • sp σ = _
    rw [sp_tx, smul_zero, add_zero]
  change rad (sp (x + k • σ)) ∈ Icc a b
  rwa [h]

omit s in
public lemma move [PathTheory] (per : Function.Periodic g σ)
    (k : ℤ) (h : J x y) : J (x + k • σ) (y + k • σ) := by
  apply h.map (moveK k)
  · intro x _
    exact (cdAt_iff_contDiffAt (flat 4) (flat 4)).mpr (contDiffAt_id.add contDiffAt_const)
  · intro x _ v hv
    change (Cone.ofSlice (g _)).causal _
    rw [per.zsmul k x, jac_mulVec, fderiv_add_const, fderiv_fun_id]
    exact hv

/-! ### Excluding loops -/

section Loop
open Cone.Extensions

variable [PathTheory]

omit s in
lemma no_loop (per : Function.Periodic g σ)
    (short : ∃ T, ∀ x y, J x y → y 0 - x 0 ≤ T)
    (k : ℤ) (h : J x (x + k • σ)) :
    ¬ 0 < k • P := by
  intro hpos
  have all (n : ℕ) : J x (x + ((n : ℤ) * k) • σ) := by
    induction n with
    | zero =>
      rw [Nat.cast_zero, zero_mul, zero_smul, add_zero]
      exact Causal.refl h.left_mem
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_smul, ← add_assoc]
      exact h.trans (move per k ih)
  obtain ⟨T, short⟩ := short
  obtain ⟨n, hn⟩ := exists_nat_gt (T / (k • P))
  have := short _ _ (all n)
  rw [Pi.add_apply, add_sub_cancel_left, Pi.smul_apply, tx_zero, mul_smul, natCast_zsmul,
    nsmul_eq_mul] at this
  exact ((div_lt_iff₀ hpos).mp hn).not_ge this

lemma stable {m : ℕ → Met}
    (conv : ∀ x ∈ K, Tendsto (fun z => Cone.ofSlice (m z.1 z.2))
      (atTop ×ˢ 𝓝 x) (𝓝 (Cone.ofSlice (g x))))
    (h : (G).Chron K x y) :
    ∀ᶠ n in atTop, (ofSlice (m n)).Causal univ x y := by
  let R n := (ofSlice (m n)).Causal univ
  obtain ⟨A, hA, B, hB, ev⟩ := h.stable_of_local (l := atTop) R
    (fun _ _ _ _ h1 h2 => h1.trans h2) (by
      intro x hx v hv
      have good := (s.regular x hx).sliced.good
      let l := (atTop (α := ℕ) ×ˢ 𝓝 x) ×ˢ 𝓝 v
      let C (z : (ℕ × V 4) × V 4) := Cone.ofSlice (m z.1.1 z.1.2)
      have lim : Tendsto C l (𝓝 (Cone.ofSlice (g x))) := (conv x hx).comp tendsto_fst
      have ev : ∀ᶠ z in l, (C z).causal z.2 := by
        filter_upwards [lim.eventually_good good, lim.eventually_time tendsto_snd good hv] with z hz ht
        exact hz.causal_of_time ht
      obtain ⟨_, ha, D, hD, he⟩ := eventually_prod_iff.mp ev
      obtain ⟨_, hn, _, hB, hsub⟩ := eventually_prod_iff.mp ha
      obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hB
      refine ⟨Metric.ball x r, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr), D, hD, ?_⟩
      filter_upwards [hn] with n hn y hy z hz c hc hd
      apply Causal.of_segment (subset_univ _)
      intro w hw
      have i := hb ((convex_ball x r).segment_subset hy hz hw)
      exact ((Cone.ofSlice (m n w)).causal_smul_iff hc).mp (he (hsub hn i) hd))
  exact ev.mono fun _ h' => h' x (mem_of_mem_nhdsWithin h.left_mem hA)
      y (mem_of_mem_nhdsWithin h.right_mem hB)

public lemma no_chron_loop [Graph.BarrierAPI] {m : ℕ → Met}
    (conv : ∀ x ∈ K, Tendsto (fun z => Cone.ofSlice (m z.1 z.2))
      (atTop ×ˢ 𝓝 x) (𝓝 (Cone.ofSlice (g x))))
    (short : ∀ n, Setup (m n) a b ∧ Function.Periodic (m n) σ ∧
      ∃ T, ∀ x y, (ofSlice (m n)).Causal K x y → y 0 - x 0 ≤ T)
    (k : ℤ) : ¬ (G).Chron K x (x + k • σ) := by
  intro h
  obtain ⟨n, hn⟩ := (s.stable conv h).exists
  obtain ⟨sn, per, bound⟩ := short n
  apply no_loop per bound k (sn.causal hn h.left_mem h.right_mem)
  exact (lt_add_iff_pos_right _).mp ((h.mono s.sub).temporal_lt reg.toGoodOn temp)

end Loop

/-!
### Attraction from uniqueness of trapping and absence of loops

This is a recurrence argument in the period cylinder. A causal trajectory
which recurrently strays from the pin has a limiting through-trajectory away
from the pin. Any chronological shortcut on this limit develops into a loop,
using two sufficiently separated visits of the original trajectory. So this
is actually a prompt through-trajectory. We phrase the argument with endpoints
only (to avoid limit curve parametrizations).
-/

local notation "Ch" => Lor.Chron (ofSlice g) (Ω g)

/-- Center of arbitrarily long prompt segments. -/
def Center (g : Met) (a b : ℝ) (x : V 4) : Prop :=
  ∀ d : ℝ, 0 < d → ∃ u v : V 4, u 0 = x 0 - d ∧ v 0 = x 0 + d ∧
    (ofSlice g).Causal (shell a b) u x ∧ (ofSlice g).Causal (shell a b) x v ∧
    ¬ (ofSlice g).Chron (Ω g) u v

section
variable [PathTheory] [Graph.BarrierAPI] [PushAPI]

omit s [PathTheory] [Graph.BarrierAPI] in
public lemma push : (ofSlice g).PushUp (Ω g) :=
  (reg.of_le (by decide)).pushUp

lemma center_of_return [LimitAPI]
    (per : Function.Periodic g σ)
    (noLoop : ∀ x k, ¬ (G).Chron K x (x + (k : ℤ) • σ))
    {p : ℝ → V 4} (hp : ∀ t u, t ≤ u → J (p t) (p u))
    (ht : ∀ t, p t 0 = t)
    {l : Ultrafilter ℝ} {k : ℝ → ℤ} (htop : (l : Filter ℝ) ≤ atTop)
    (lim : Tendsto (fun t => p t + k t • σ) l (𝓝 x)) :
    Center g a b x := by
  let q t h := p (t + h) + k t • σ
  have inc (t : ℝ) {h h' : ℝ} (le : h ≤ h') : J (q t h) (q t h') :=
    move per _ (hp _ _ (add_le_add le_rfl le))
  have zero : Tendsto (fun t => q t 0) l (𝓝 x) := by simpa only [q, add_zero] using lim
  have limT (h) : Tendsto (fun t => q t h 0) l (𝓝 (x 0 + h)) := by
    refine ((((continuous_apply 0).tendsto x).comp lim).add_const h).congr ?_
    intro t
    change (p t 0 + _) + _ = p (t + h) 0 + _
    rw [ht, ht, add_right_comm]
  have mem t h : q t h ∈ K := (inc t le_rfl).left_mem
  intro d hd
  obtain ⟨u, hu, lu⟩ := limit_shell (.of_forall (fun t => mem t _)) (limT (-d))
  obtain ⟨v, hv, lv⟩ := limit_shell (.of_forall (fun t => mem t _)) (limT d)
  refine ⟨u, v, by rwa [sub_eq_add_neg], hv,
    s.closed_J.mem_of_tendsto (lu.prodMk_nhds zero) (.of_forall (fun t => inc t (by simpa using hd.le))),
    s.closed_J.mem_of_tendsto (zero.prodMk_nhds lv) (.of_forall (fun t => inc t hd.le)), ?_⟩
  intro ch
  obtain ⟨A, hA, B, hB, h⟩ := mem_nhds_prod_iff.mp (ch.eventually reg.toGoodOn open_Ω)
  -- Visit the second box first and the first box later.
  obtain ⟨t, hvt⟩ := (lv.eventually (eventually_mem_set.mpr hB)).exists
  obtain ⟨t', hvt', ht'⟩ := ((lu.eventually (eventually_mem_set.mpr hA)).and
    ((eventually_ge_atTop (t + d + d)).filter_mono htop)).exists
  have ch' : Ch (q t' (-d)) (q t d) :=
    h (a := (q t' (-d), q t d)) ⟨hvt', hvt⟩
  have returnTrip : J (q t d) (q t' (-d) + (k t - k t') • σ) := by
    have ord : t + d ≤ t' + -d := by rw [← sub_eq_add_neg]; exact le_sub_iff_add_le.mpr ht'
    dsimp only [q]
    rw [add_assoc, ← add_smul, add_sub_cancel]
    exact move per _ (hp _ _ ord)
  exact noLoop _ _ (s.chron (push.left ch' (returnTrip.mono s.sub))
    (mem t' _) returnTrip.right_mem)

lemma attract [LimitAPI] (hP : 0 < P) (per : Function.Periodic g σ)
    (noLoop : ∀ x k, ¬ (G).Chron K x (x + (k : ℤ) • σ))
    {f : V 4 → ℝ} (hc : Continuous f) (pf : Function.Periodic f σ)
    (hf : ∀ x, Center g a b x → f x = 0)
    {p : ℝ → V 4} (hp : ∀ t u, t ≤ u → J (p t) (p u))
    (ht : ∀ t, p t 0 = t) :
    Tendsto (f ∘ p) atTop (𝓝 0) := by
  choose k hk using (fun t : ℝ => (existsUnique_add_zsmul_mem_Ico hP (p t 0) 0).exists)
  rw [tendsto_iff_ultrafilter]
  intro l hl
  have mem (t) : p t + k t • σ ∈ {x ∈ K | x 0 ∈ Icc 0 (0 + P)} :=
    ⟨moveK _ ((hp _ _ le_rfl).left_mem), Ico_subset_Icc_self (hk t)⟩
  obtain ⟨x, _, lim⟩ := limit_exists (l := l) (compact_shell isCompact_Icc) (.of_forall mem)
  rw [← hf x (s.center_of_return per noLoop hp ht hl lim)]
  exact ((hc.tendsto x).comp lim).congr (fun t => pf.zsmul _ _)

end

/-! ### From prompt pairs to rays -/

section Triple

omit s in
/-- As in `Causal.trans`, retaining the middle point. -/
lemma join (h : J x y) (k : J y z) :
    ∃ p : ℝ → V 4, (G).CausalOn p (Icc 0 2) ∧ MapsTo p (Icc 0 2) K ∧
      p 0 = x ∧ p 1 = y ∧ p 2 = z := by
  obtain ⟨p, hp, mp, rfl, e⟩ := h
  obtain ⟨q, hq, mq, e', rfl⟩ := k
  let φ (t : ℝ) := t - 1
  have hl : Icc 0 2 ∩ Iic 1 ⊆ Icc (0:ℝ) 1 := fun _ ht => ⟨ht.1.1, ht.2⟩
  have hr : MapsTo φ (Icc 0 2 ∩ Ici 1) (Icc 0 1) :=
    fun _ ht => ⟨sub_nonneg.mpr ht.2, sub_le_iff_le_add.mpr (by rw [one_add_one_eq_two]; exact ht.1.2)⟩
  have eq : p 1 = (q ∘ φ) 1 := by simpa [φ] using e.trans e'.symm
  have hqr := hq.reparam hr (continuousOn_id.sub continuousOn_const)
    (fun _ _ _ _ l => sub_le_sub l le_rfl)
  refine ⟨_, (hp.mono hl).splice hqr eq, mapsTo_splice (mp.mono_left hl) (mq.comp hr),
    splice_left zero_le_one, (splice_left le_rfl).trans e, ?_⟩
  rw [splice_right eq (show (1:ℝ) ≤ 2 by norm_num)]
  simp [φ, ← one_add_one_eq_two]

omit s in
lemma rebase {s u t : ℝ} {e : Phase} (h : Through g K s e t) (hu : u ∈ uIcc s t) :
    ∃ ξ, rad ξ = 1 ∧ ∀ v ∈ uIcc s t,
      Through g K u ((ray g s e u).1, ξ) v ∧
      (ray g u ((ray g s e u).1, ξ) v).1 = (ray g s e v).1 := by
  have a := h.sub hu
  exact ⟨_, a.lives.rad_pRay, fun v hv => ⟨a.p_iff.mpr (h.sub hv),
    by have eq := congrArg Prod.fst (a.lives.p_comp (h.sub hv).lives); exact eq⟩⟩

variable [NormalAPI] [GeoAPI] [CurvatureAPI] [PushAPI]

lemma triple (h : J x y) (k : J y z) (hne : x ≠ z) (hn : ¬ Ch x z) :
    ∃ ξ, rad ξ = 1 ∧
      (∀ v ∈ Icc (x 0) (z 0), Through g K (y 0) (sp y, ξ) v) ∧
      (ray g (y 0) (sp y, ξ) (x 0)).1 = sp x ∧
      (ray g (y 0) (sp y, ξ) (z 0)).1 = sp z := by
  obtain ⟨p, cp, mp, rfl, rfl, rfl⟩ := join h k
  have h02 : (0:ℝ) ≤ 2 := by norm_num
  obtain ⟨ξ, th, loc⟩ := through_of_prompt open_Ω (fun _ => id) h02 cp (mp.mono_right s.sub) hn hne
  have hmid : p 1 0 ∈ Icc (p 0 0) (p 2 0) := ⟨s.time_le h, s.time_le k⟩
  have eq := uIcc_of_le (hmid.1.trans hmid.2)
  obtain ⟨ξ', hξ', reb⟩ := rebase (th.mono mp.image_subset) (eq.symm ▸ hmid)
  rw [eq, loc 1 (by norm_num)] at reb
  have h0 := left_mem_Icc.mpr (hmid.1.trans hmid.2)
  have h2 := right_mem_Icc.mpr (hmid.1.trans hmid.2)
  exact ⟨ξ', hξ', fun v hv => (reb v hv).1,
    (reb _ h0).2.trans (loc 0 (left_mem_Icc.mpr h02)),
    (reb _ h2).2.trans (loc 2 (right_mem_Icc.mpr h02))⟩

end Triple

public lemma through_limit {ι : Type} {l : Filter ι} [l.NeBot] {x : ι → V 4} {p : ι → V 3}
    {y : V 4} {q : V 3} (hq : rad q = 1)
    (hx : Tendsto x l (𝓝 y)) (hp : Tendsto p l (𝓝 q)) {t : ℝ}
    (h : ∀ᶠ d in l, Through g K (x d 0) (sp (x d), p d) t) :
    Through g K (y 0) (sp y, q) t := by
  obtain ⟨c,ch⟩ := exists_lt (min t (y 0))
  obtain ⟨d,dh⟩ := exists_gt (max t (y 0))
  let L := {x ∈ K | x 0 ∈ Icc c d}
  have ht : t ∈ Icc c d := ⟨(lt_min_iff.mp ch).1.le, (max_lt_iff.mp dh).1.le⟩
  have he := ((continuous_apply 0).tendsto y).comp hx
  have r : Through g L (y 0) (sp y,q) t := by
    refine (lite_self open_Ω (fun _ h => h)).through_compact
      (compact_shell isCompact_Icc) (fun _ h => s.sub h.1)
      he (((continuous_sp.tendsto y).comp hx).prodMk_nhds hp) tendsto_const_nhds
      (rad_pos_iff.mp (by simpa only [hq] using zero_lt_one)) (Eventually.frequently ?_)
    filter_upwards [h, he.eventually (Icc_mem_nhds (lt_min_iff.mp ch).2
      (max_lt_iff.mp dh).2)] with _ h hc
    exact ⟨h.lives, fun u hu => ⟨h.mem u hu, ordConnected_Icc.uIcc_subset hc ht hu⟩⟩
  exact r.mono (fun _ h => h.1)

/-!
### Passing to trapped rays

Take limits of center directions in longer and longer prompt triples.
By compactness in bounded time (including momentum normalization),
the resulting ray exists and remains trapped through any given finite interval.
-/

section Trapped
variable [NormalAPI] [GeoAPI] [CurvatureAPI] [PushAPI]

lemma trapped {l : Ultrafilter ℝ} {u v w : ℝ → V 4} {I : Set ℝ}
    (triples : ∀ᶠ d in (l : Filter ℝ),
      J (u d) (v d) ∧ J (v d) (w d) ∧ u d ≠ w d ∧ ¬ Ch (u d) (w d))
    (span : ∀ t ∈ I, ∀ᶠ d in (l : Filter ℝ), t ∈ Icc (u d 0) (w d 0))
    (lim : Tendsto v l (𝓝 x)) :
    ∃ p, rad p = 1 ∧ ∀ t ∈ I, Through g K (x 0) (sp x, p) t := by
  obtain ⟨p, hp⟩ := select (triples.mono fun _ h => s.triple h.1 h.2.1 h.2.2.1 h.2.2.2)
  obtain ⟨q, hq, lim'⟩ := limit_exists (isCompact_rad_eq 1)
    (f := p) (hp.mono fun _ h => h.1)
  refine ⟨q, hq, fun t ht => s.through_limit hq lim lim' ?_⟩
  filter_upwards [hp, span t ht] with d h hd
  exact h.2.1 t hd

lemma of_center (hc : Center g a b x) :
    ∃ p, rad p = 1 ∧ ∀ t, Through g K (x 0) (sp x, p) t := by
  let D (d : ℝ) := max 1 d
  have pos d : 0 < D d := zero_lt_one.trans_le (le_max_left ..)
  choose u w hu hw j k nc using fun d => hc (D d) (pos d)
  suffices ∃ p, rad p = 1 ∧ ∀ t ∈ univ, Through g K (x 0) (sp x, p) t by simpa
  refine s.trapped (l := Ultrafilter.of atTop) (u := u) (w := w) ?_ ?_ tendsto_const_nhds
  · refine .of_forall fun d => ⟨j d, k d, ?_, nc d⟩
    apply ne_of_apply_ne (fun x => x 0)
    rw [hu, hw]
    exact (sub_lt_self _ (pos d)).trans (lt_add_of_pos_right _ (pos d)) |>.ne
  · intro t _
    refine (Eventually.filter_mono (Ultrafilter.of_le _) ?_)
    filter_upwards [eventually_ge_atTop (x 0 - t), eventually_ge_atTop (t - x 0)] with d h h'
    rw [hu, hw]
    constructor <;> linarith only [h, h', show d ≤ D d from le_max_right ..]

variable [PathTheory] [Graph.BarrierAPI] [LimitAPI]

lemma past (h : ∀ D, ∃ y, J y x ∧ D ≤ x 0 - y 0) :
    ∃ p, rad p = 1 ∧ ∀ t ∈ Iic (x 0), Through g K (x 0) (sp x, p) t := by
  choose y hy hD using h
  choose u hu j nc using fun d => s.move_start (hy d)
  refine s.trapped (l := Ultrafilter.of atTop) (u := u) (w := fun _ => x) ?_ ?_ tendsto_const_nhds
  · filter_upwards [(eventually_gt_atTop 0).filter_mono (Ultrafilter.of_le _)] with d hd
    refine ⟨j d, Causal.refl (j d).right_mem, ?_, nc d⟩
    apply ne_of_apply_ne (fun x => x 0)
    rw [hu]
    exact (sub_pos.mp (hd.trans_le (hD d))).ne
  · intro t ht
    filter_upwards [(eventually_ge_atTop (x 0 - t)).filter_mono (Ultrafilter.of_le _)] with d hd
    rw [hu]
    exact ⟨by linarith only [hD d, hd], ht⟩

lemma future (h : ∀ D, ∃ y, J x y ∧ D ≤ y 0 - x 0)
    (hpos : ∀ y, J x y → 0 < rad (sp y)) :
    ∃ p, rad p = 1 ∧ ∀ t ∈ Ici (x 0), Through g K (x 0) (sp x, p) t := by
  choose y hy hD using h
  choose w hw j nc using fun d => s.move_end (hy d) hpos
  refine s.trapped (l := Ultrafilter.of atTop) (u := fun _ => x) (w := w) ?_ ?_ tendsto_const_nhds
  · filter_upwards [(eventually_gt_atTop 0).filter_mono (Ultrafilter.of_le _)] with d hd
    refine ⟨Causal.refl (j d).left_mem, j d, ?_, nc d⟩
    apply ne_of_apply_ne (fun x => x 0)
    rw [hw]
    exact (sub_pos.mp (hd.trans_le (hD d))).ne
  · intro t ht
    filter_upwards [(eventually_ge_atTop (t - x 0)).filter_mono (Ultrafilter.of_le _)] with d hd
    rw [hw]
    exact ⟨ht, by linarith only [hD d, hd]⟩

lemma bounded (hP : 0 < P) (per : Function.Periodic g σ)
    (clear : ∀ t e, ¬ ∀ u, Through g K t e u) :
    ∃ T, ∀ x y, J x y → y 0 - x 0 ≤ T := by
  by_contra! bad
  have long (d : ℝ) : ∃ u v w : V 4, u 0 < -max 0 d ∧ v 0 = 0 ∧ max 0 d < w 0 ∧
      J u v ∧ J v w ∧ ¬ Ch u w := by
    obtain ⟨x, y, h, ht⟩ := bad (2 * max 0 d + P)
    obtain ⟨k, ⟨lo, hi⟩, -⟩ := existsUnique_add_zsmul_mem_Ico hP (x 0) (-max 0 d - P)
    obtain ⟨u, hu, h', nc⟩ := s.move_start (move per k h)
    have hneg : u 0 < -max 0 d := by
      rw [hu]
      exact hi.trans_eq (sub_add_cancel ..)
    have hpos : max 0 d < (y + k • σ) 0 := by
      change _ < y 0 + k • P
      linarith only [lo, ht]
    have h0 := le_max_left 0 d
    obtain ⟨v, hv, j, k⟩ := split h'
      ⟨hneg.le.trans (neg_nonpos.mpr h0), h0.trans hpos.le⟩
    exact ⟨u, v, _, hneg, hv, hpos, j, k, nc⟩
  choose u v w hu hv hw j k nc using long
  let l := Ultrafilter.of (atTop (α := ℝ))
  obtain ⟨x, _, lim⟩ := limit_shell (l := l) (.of_forall (fun d => (k d).left_mem))
    (tendsto_const_nhds.congr (fun d => (hv d).symm))
  suffices ∃ p, rad p = 1 ∧ ∀ t ∈ univ, Through g K (x 0) (sp x, p) t by
    obtain ⟨p, _, h⟩ := this
    exact clear _ _ (fun t => h t trivial)
  refine s.trapped (u := u) (w := w) ?_ ?_ lim
  · refine .of_forall fun d => ⟨j d, k d, ne_of_apply_ne (fun x => x 0) ?_, nc d⟩
    exact ((hu d).trans_le (neg_le_self (le_max_left ..)) |>.trans (hw d)).ne
  · intro t _
    refine Eventually.filter_mono (Ultrafilter.of_le _) ?_
    filter_upwards [eventually_ge_atTop (-t), eventually_ge_atTop t] with d hlo hhi
    exact ⟨(hu d).le.trans (neg_le.mp (hlo.trans (le_max_right ..))),
      hhi.trans ((le_max_right ..).trans (hw d).le)⟩

end Trapped

lemma through_self (hx : x ∈ K) (p : V 3) (hp : rad p = 1) :
    Through g K (x 0) (sp x, p) (x 0) := by
  apply through_refl
  · exact ⟨by rw [tx_sp]; exact s.regular _ hx,
      rad_pos_iff.mp (by rw [hp]; exact one_pos)⟩
  · rwa [tx_sp]

end Setup

public theorem makeReachAPI [Graph.BarrierAPI] [PathTheory] [PushAPI] [LimitAPI]
    [NormalAPI] [GeoAPI] [CurvatureAPI] :
    ReachAPI where
  past := fun {_ _ _} s {_} => s.past
  future := fun {_ _ _} s {_} => s.future
  compactPast := fun {_ _ _} s {_} => s.compact_past
  compactFuture := fun {_ _ _} s {_} => s.compact_future
  flight := fun {_ _ _} s {_} => s.bounded
  prompt := by
    intro g a b s x y h nc
    by_cases eq : x = y
    · subst y
      exact ⟨_, rad_angle 0, s.through_self h.left_mem _ (rad_angle 0), by rw [ray_self]⟩
    obtain ⟨p, hp, live, hv, _⟩ := s.triple h (Causal.refl h.right_mem) eq
      (fun ch => nc (s.chron ch h.left_mem h.right_mem))
    exact ⟨p, hp, live _ (left_mem_Icc.mpr (s.time_le h)), hv⟩
  attract := by
    intro g a b s P hP per pin hc pp pinning p hp ht mem
    obtain ⟨m, conv, hm⟩ := pinning.clear
    let f (x : V 4) := dist x (pin (x 0))
    suffices Tendsto (f ∘ p) atTop (𝓝 0) by simpa [f, Function.comp_def, ht]
    refine s.attract hP per ?_ (continuous_id.dist (hc.comp (continuous_apply 0))) ?_ ?_
      (fun _ _ h => hp.causal_of_le (fun t _ => mem t) h (subset_univ _)) ht
    · intro x k
      refine s.no_chron_loop conv (fun n => ?_) k
      obtain ⟨s', per', clear⟩ := hm n
      exact ⟨s', per', s'.bounded hP per' clear⟩
    · intro x
      change dist _ (pin (x 0 + P)) = dist x (pin (x 0))
      rw [pp, id_eq, dist_add_right]
    · intro x cen
      obtain ⟨p, _, h⟩ := s.of_center cen
      exact dist_eq_zero.mpr ((tx_sp x).symm.trans (pinning.unique _ _ h))

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.makeReachAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry
