module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalBasic
import Mathlib.Analysis.Normed.Module.HahnBanach -- internal
import Mathlib.Analysis.Calculus.Deriv.MeanValue -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoAtlasTangent -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoSTRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST.GeoCausalPolygonal

-- internal

/-!
# Calculus of paths

From temporal tests and interval induction (`Basic`) to
the usual causal calculus.

* `tempo_dual`, `TempoAt.eventually` and `TempoAt.controls`:
  temporal tests are numerous (realize any time covector),
  open in spacetime, locally quantitatively strict. Use compactness
  on directions in the future cone.
* `Causal.future`, `Causal.of_tangent`: path tangents and the future cone.
* `Causal.monotone`, `LeIn.eval`, `LeIn.dist_le`: evaluate along
  causal paths by derivative inequalities, **no** regularity of
  the path required beyond the definition by temporal tests.
* `LeIn.strict`: strict increase between distinct points.
  Indeed, if the reading is constant, so is the path locally
  by the distance inequality for chart coordinates.
* Also: timelike arcs and chronology, reversal, coordinate versions
  (including characterization by broken lines).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST

set_option autoImplicit false

public section
noncomputable section

open Set Filter Topology

variable {S : ST} {D E : Set S} {x y : ℝ → S} {v : ℝ → X 4} {p q r : S}
variable {I I' : Set ℝ} {a b : ℝ} {f g : S → ℝ}

/-! ## Temporal tests -/

lemma tempoAt_iff (hs : S.Regular 1) (hp : p ∈ S.pts) :
    S.TempoAt f p ↔ S.FuncAt 1 f p ∧ S.IsTime p (S.grad f p) := /-impl-/ by
  rw [show S.IsTime _ _ ↔ _ from (hs.oriented p hp).isTime_iff]
  simp only [Atlas.grad_dot]
  exact ⟨fun h => ⟨h.reg, h.pos⟩, fun h => ⟨h.1, h.2⟩⟩

lemma TempoAt.nonneg (hf : S.TempoAt f p) (w) (hw : S.Future p w) : 0 ≤ S.deriv f p w := /-impl-/ by
  by_cases h : w = 0
  · rw [h, Atlas.deriv_zero]
  · exact (hf.pos w hw h).le

-- begin internal

section
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {F : S → V}

private lemma dpost (hs : S.Regular 1) (hp : p ∈ S.pts) (h : S.FuncAt 1 F p)
    (L : V →L[ℝ] W) (v) : S.deriv (L ∘ F) p v = L (S.deriv F p v) := by
  rw [h.deriv_post hs.good hp L.contDiff.contDiffAt, L.fderiv]

private lemma scale_reg (h : S.FuncAt 1 f p) (a : ℝ) : S.FuncAt 1 (a • f) p :=
  h.post (a • ContinuousLinearMap.id ℝ ℝ).contDiff

private lemma dscale (hs : S.Regular 1) (hp : p ∈ S.pts) (h : S.FuncAt 1 f p)
    (a : ℝ) (v) : S.deriv (a • f) p v = a * S.deriv f p v :=
  dpost hs hp h (a • ContinuousLinearMap.id ℝ ℝ) _

private lemma dadd (hs : S.Regular 1) (hp : p ∈ S.pts)
    (hf : S.FuncAt 1 f p) (hg : S.FuncAt 1 g p) (v) :
    S.deriv (f + g) p v = S.deriv f p v + S.deriv g p v := by
  let L := ContinuousLinearMap.fst ℝ ℝ ℝ
  let R := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h := hf.prodMk hg
  refine (dpost hs hp h (L + R) v).trans ?_
  exact congrArg₂ _ (dpost hs hp h L v).symm (dpost hs hp h R v).symm

private lemma realize (hs : S.Regular 1) (hp : p ∈ S.pts)
    (σ) (ht : S.IsTime p σ) :
    ∃ f, S.TempoAt f p ∧ ∀ v, S.deriv f p v = σ ⬝ᵥ v := by
  obtain ⟨c, hc, pc, _, one⟩ := hs.good.one.exists_chart_jac le_rfl hp
    (A := Mat.one 4) (by rw [Mat.det_one]; exact one_ne_zero)
  let L : X 4 →L[ℝ] ℝ := (dotProductBilin ℝ ℝ σ).toContinuousLinearMap
  have h := hc.funcAt_coord pc
  have e v : S.deriv (L ∘ c.coord) p v = σ ⬝ᵥ v := by
    rw [dpost hs hp h, hc.deriv_coord hs.good pc, one, Mat.one_mv]
    rfl
  refine ⟨_, ⟨h.post L.contDiff, ?_⟩, e⟩
  intro v hv ne
  rw [e]
  exact (hs.oriented p hp).isTime_iff.mp ht v hv ne

end

-- end internal

lemma Regular.exists_tempo (hs : S.Regular 1) (hp : p ∈ S.pts) : ∃ f, S.TempoAt f p := /-impl-/ by
  obtain ⟨f, hf, _⟩ := realize hs hp _ (hs.oriented p hp).isTime
  exact ⟨f, hf⟩

lemma tempo_dual (hs : S.Regular 1) (hp : p ∈ S.pts) (w : X 4) :
    S.Future p w ↔ ∀ f, S.TempoAt f p → 0 ≤ S.deriv f p w := /-impl-/ by
  refine ⟨fun hw f hf => hf.nonneg _ hw, fun h => (hs.oriented p hp).future_dual.mpr ?_⟩
  intro σ ht
  obtain ⟨f, hf, e⟩ := realize hs hp σ ht
  rw [← e]
  exact h _ hf

lemma TempoAt.congr (hf : S.TempoAt f p) (hs : S.Regular 1) (hp : p ∈ S.pts)
    (he : f =ᶠ[𝓝[S.pts] p] g) :
    S.TempoAt g p := /-impl-/ by
  refine ⟨hf.reg.congr hs.good he.symm, ?_⟩
  rw [← Atlas.deriv_congr hs.good hp he]
  exact hf.pos

lemma TempoAt.rev (hf : S.TempoAt f p) (hs : S.Regular 1) (hp : p ∈ S.pts) :
    S.rev.TempoAt (-f) p := /-impl-/ by
  let L := -ContinuousLinearMap.id ℝ ℝ
  refine ⟨hf.reg.post L.contDiff, fun v hv ne => ?_⟩
  change 0 < S.deriv (L ∘ f) p v
  rw [dpost hs hp hf.reg]
  have h := hf.pos _ (future_rev.mp hv) (neg_ne_zero.mpr ne)
  rw [← neg_one_smul ℝ v, Atlas.deriv_smul, neg_one_smul] at h
  exact h

lemma unit_limit_norm {α : Type} (l : Ultrafilter α) (v : α → X 4)
    (hv : ∀ᶠ i in l, v i ≠ 0) :
    let k := fun i => ‖v i‖⁻¹
    (∀ᶠ i in l, 0 < k i) ∧
      ∃ w ≠ 0, Tendsto (fun i => k i • v i) (l : Filter α) (𝓝 w) := /-impl-/ by
  let k := fun i => ‖v i‖⁻¹
  have kp : ∀ᶠ i in l, 0 < k i := hv.mono fun _ h => inv_pos.mpr (norm_pos_iff.mpr h)
  let f i := k i • v i
  have e : ∀ᶠ i in l, f i ∈ Metric.sphere 0 1 := by
    filter_upwards [kp, hv] with i h hi
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg h.le]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hi)
  obtain ⟨w, hw, t⟩ := isCompact_iff_ultrafilter_le_nhds.mp (isCompact_sphere _ _)
    (l.map f) (le_principal_iff.mpr e)
  exact ⟨kp, w, by rintro rfl; simp at hw, t⟩

lemma unit_limit {α : Type} (l : Ultrafilter α) (v : α → X 4)
    (hv : ∀ᶠ i in l, v i ≠ 0) :
    ∃ k : α → ℝ, (∀ᶠ i in l, 0 < k i) ∧
      ∃ w ≠ 0, Tendsto (fun i => k i • v i) (l : Filter α) (𝓝 w) := /-impl-/
  ⟨_, unit_limit_norm l v hv⟩

lemma ultra_of_frequently {α : Type} {l : Filter α} {P : α → Prop} (h : ∃ᶠ i in l, P i) :
    ∃ u : Ultrafilter α, ↑u ≤ l ∧ ∀ᶠ i in u, P i := /-impl-/ by
  have : (l ⊓ 𝓟 {i | P i}).NeBot := frequently_iff_neBot.mp h
  obtain ⟨h₁, h₂⟩ := le_inf_iff.mp (Ultrafilter.of_le (l ⊓ 𝓟 {i | P i}))
  exact ⟨_, h₁, le_principal_iff.mp h₂⟩

lemma ultra_witness {α β : Type} [Nonempty β] {l : Filter α} {P : α → β → Prop}
    (h : ∃ᶠ i in l, ∃ b, P i b) :
    ∃ u : Ultrafilter α, ↑u ≤ l ∧ ∃ y : α → β, ∀ᶠ i in u, P i (y i) := /-impl-/ by
  obtain ⟨u, le, ev⟩ := ultra_of_frequently h
  choose! y hy using show ∀ i, (∃ b, P i b) → ∃ b, P i b from fun _ hi => hi
  exact ⟨_, le, y, ev.mono hy⟩

-- begin internal

private lemma dtends {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : S → V}
    (hs : S.Regular 1) (hp : p ∈ S.pts) (h : S.FuncAt 1 F p) (w) :
    Tendsto (fun z : S.TanPt => S.deriv F z.base z.vec)
      (𝓝[S.tan.pts] (⟨p, w⟩ : S.TanPt)) (𝓝 (S.deriv F p w)) :=
  (Atlas.FuncAt.deriv_tan (k := 0) (z := ⟨p, w⟩) h hs.good).continuousWithinAt
    (hs.good.tan le_rfl) (Atlas.mem_tan.mpr hp)

/-- Normalize in a chart so alleged violations of temporal dominance
would limit to a nonzero causal vector. -/
private lemma tempo_small (hs : S.Regular 1) (hp : p ∈ S.pts) (hf : S.TempoAt f p)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : S → V} (hF : S.FuncAt 1 F p) :
    ∀ᶠ i in 𝓝[S.pts] p ×ˢ 𝓝 (0 : ℝ), ∀ v, S.Future i.1 v → v ≠ 0 →
      i.2 * ‖S.deriv F i.1 v‖ < S.deriv f i.1 v := by
  obtain ⟨c, hc, pc, _, one⟩ := hs.good.exists_chart_jac (by decide) hp
    (A := Mat.one 4) (by rw [Mat.det_one]; exact one_ne_zero)
  by_contra! bad
  obtain ⟨l, le, v, bad⟩ := ultra_witness bad
  have t := tendsto_fst.mono_left le
  obtain ⟨k, kp, w, wn, r⟩ := unit_limit l (fun i => (c.jac i.1).mv (v i)) (by
    filter_upwards [bad, t (hc.dom_mem pc)] with i bi hi
    exact fun e => bi.2.1 (Mat.mv_injective (hc.det _ hi) (e.trans (Mat.mv_zero _).symm)))
  let z (i : (↑S) × ℝ) : S.TanPt := ⟨i.1, k i • v i⟩
  have tz : Tendsto z ↑l (𝓝[S.tan.pts] (⟨p, w⟩ : S.TanPt)) := by
    rw [tendsto_nhdsWithin_iff, Atlas.tendsto_tan_iff hs.good hc pc]
    refine ⟨⟨t, ?_⟩, (t.eventually eventually_mem_nhdsWithin).mono fun _ h => Atlas.mem_tan.mpr h⟩
    simpa only [z, one, Mat.one_mv, Mat.mv_smul] using r
  have fw : S.Future p w := by
    refine hs.future_tan (v := ⟨p, w⟩) (Atlas.mem_tan.mpr hp) ?_
    intro h
    obtain ⟨i, bi, ki, hi⟩ := (bad.and (kp.and (tz.eventually h))).exists
    exact hi (bi.1.smul ki.le)
  have pos := hf.pos w fw wn
  apply pos.not_ge
  rw [← zero_mul ‖S.deriv F p w‖]
  apply le_of_tendsto_of_tendsto ((dtends hs hp hf.reg w).comp tz)
    ((tendsto_snd.mono_left le).mul (((dtends hs hp hF w).comp tz).norm))
  filter_upwards [bad, kp] with i bi ki
  simp only [Function.comp_apply, z, Atlas.deriv_smul, norm_smul, Real.norm_of_nonneg ki.le,
    smul_eq_mul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left bi.2.2 ki.le

-- end internal

lemma TempoAt.eventually (hf : S.TempoAt f p) (hs : S.Regular 1) (hp : p ∈ S.pts) :
    ∀ᶠ q in 𝓝[S.pts] p, S.TempoAt f q := /-impl-/ by
  have h := (tendsto_id.prodMk tendsto_const_nhds).eventually (tempo_small hs hp hf hf.reg)
  filter_upwards [h, hf.reg.eventually hs.good.one hp] with q hq r
  exact ⟨r, fun v hv ne => by simpa using hq v hv ne⟩

/-- A temporal function controls any observable locally. -/
lemma TempoAt.controls (hf : S.TempoAt f p) (hs : S.Regular 1) (hp : p ∈ S.pts)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : S → V}
    (hF : S.FuncAt 1 F p) :
    ∃ C > (0 : ℝ), ∀ᶠ q in 𝓝[S.pts] p,
      ∀ v, S.Future q v → ‖S.deriv F q v‖ ≤ C * S.deriv f q v := /-impl-/ by
  obtain ⟨U, hU, W, hW, i⟩ := mem_prod_iff.mp (tempo_small hs hp hf hF)
  obtain ⟨c, cw, hc⟩ := (eventually_mem_set.mpr (nhdsWithin_le_nhds hW) |>.and
    (eventually_mem_nhdsWithin (s := Ioi 0))).exists
  change 0 < c at hc
  refine ⟨c⁻¹, inv_pos.mpr hc, ?_⟩
  filter_upwards [hU] with q hq v hv
  by_cases n : v = 0
  · simp [n, Atlas.deriv_zero]
  exact (le_inv_mul_iff₀ hc).mpr (@i (q, c) ⟨hq, cw⟩ v hv n).le

lemma TempoAt.perturb (hf : S.TempoAt f p) (hs : S.Regular 1) (hp : p ∈ S.pts)
    (hg : S.FuncAt 1 g p) :
    ∀ᶠ c in 𝓝 (0 : ℝ), S.TempoAt (f + c • g) p := /-impl-/ by
  have t := (tendsto_const_nhdsWithin hp).prodMk
    (show Tendsto abs (𝓝 (0 : ℝ)) (𝓝 0) by simpa using tendsto_id.abs (a := (0 : ℝ)))
  filter_upwards [t.eventually (tempo_small hs hp hf hg)] with c h
  have r := scale_reg hg c
  refine ⟨hf.reg.add r, fun v hv n => ?_⟩
  rw [dadd hs hp hf.reg r, dscale hs hp hg]
  have a := h v hv n
  change |c| * ‖S.deriv g p v‖ < S.deriv f p v at a
  rw [Real.norm_eq_abs, ← abs_mul] at a
  exact neg_lt_iff_pos_add'.mp (abs_lt.mp a).1

/-! ## Causal curves -/

/-- Any tangent vector is future causal. -/
lemma Causal.future (hx : S.Causal x I) (hs : S.Regular 1)
    (ha : a ∈ I) (hne : AccPt a (𝓟 I))
    {w : X 4} (hw : S.TangentAt x w I a) :
    S.Future (x a) w := /-impl-/ by
  rw [tempo_dual hs (hx.maps ha)]
  intro f hf
  obtain ⟨u, hu, hm⟩ := hx.test a ha f hf
  have := accPt_principal_iff_nhdsWithin.mp hne
  refine ge_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.mp
    (hf.reg.comp_tangent hw hs.good ha)) ?_
  filter_upwards [nhdsWithin_mono _ sdiff_subset hu] with _ hb
  exact hm.slope_nonneg (mem_of_mem_nhdsWithin ha hu) hb

-- begin internal

private lemma tempo_interval (hs : S.Regular 1)
    (hm : MapsTo x I S.pts) (hc : ContinuousOn x I)
    {t} (ht : t ∈ I) (hf : S.TempoAt f (x t)) :
    ∃ u, IsOpen u ∧ Convex ℝ u ∧ u ∩ I ∈ 𝓝[I] t ∧ ∀ a ∈ u ∩ I, S.TempoAt f (x a) := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhdsWithin_iff.mp <|
    ((hc t ht).tendsto_nhdsWithin hm).eventually (hf.eventually hs (hm ht))
  exact ⟨_, Metric.isOpen_ball, convex_ball ..,
    inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr)) self_mem_nhdsWithin,
    fun _ ha => h ha⟩

-- end internal

/-- A differentiable curve with future causal tangents is causal. -/
lemma Causal.of_tangent (hs : S.Regular 1) (hi : I.OrdConnected)
    (hx : S.Tangent x v I) (hv : ∀ t ∈ I, S.Future (x t) (v t)) :
    S.Causal x I := /-impl-/ by
  refine ⟨hx.maps, hx.cont, fun t ht f hf => ?_⟩
  obtain ⟨u, _, cu, near, tempo⟩ := tempo_interval hs hx.maps hx.cont ht hf
  refine ⟨_, near, ?_⟩
  have d a (ha : a ∈ u ∩ I) := (tempo a ha).reg.comp_tangent (hx a ha.2) hs.good ha.2
  exact monotoneOn_of_hasDerivWithinAt_nonneg (cu.inter hi.convex)
    (fun a ha => ((d a ha).mono inter_subset_right).continuousWithinAt)
    (fun a ha => (d a (interior_subset ha)).mono (interior_subset.trans inter_subset_right))
    (fun a ha => (tempo a (interior_subset ha)).nonneg _ (hv _ (interior_subset ha).2))

/-- Fill in missing endpoints. -/
lemma Causal.of_dense (hx : S.Causal x I) (hs : S.Regular 1) (hi : I.OrdConnected)
    (sub : I ⊆ I') (dense : I' ⊆ closure I)
    (hm : MapsTo x I' S.pts) (hc : ContinuousOn x I') :
    S.Causal x I' := /-impl-/ by
  refine ⟨hm, hc, fun t ht f hf => ?_⟩
  obtain ⟨u, hu, cu, U, tempo⟩ := tempo_interval hs hm hc ht hf
  refine ⟨_, U, ?_⟩
  have m : MonotoneOn (f ∘ x) (u ∩ I) := (hx.mono inter_subset_right).monotone_tempo
    (cu.ordConnected.inter hi)
    (fun a ha => tempo a ⟨ha.1, sub ha.2⟩)
  have cont a (ha : a ∈ u ∩ I') : ContinuousWithinAt (f ∘ x) I a :=
    (((tempo _ ha).reg.continuousWithinAt hs.good (hm ha.2)).comp (hc _ ha.2) hm).mono sub
  intro a ha b hb le
  rcases le.eq_or_lt with (rfl | lt)
  · exact le_rfl
  have na := mem_closure_iff_nhdsWithin_neBot.mp (dense ha.2)
  have nb := mem_closure_iff_nhdsWithin_neBot.mp (dense hb.2)
  have near z (hz : z ∈ u) : u ∩ I ∈ 𝓝[I] z :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hz)) self_mem_nhdsWithin
  apply le_of_tendsto_of_tendsto ((cont a ha).tendsto.comp tendsto_fst)
    ((cont b hb).tendsto.comp tendsto_snd)
  filter_upwards [tendsto_fst (near a ha.1), tendsto_snd (near b hb.1),
    (tendsto_fst.mono_right nhdsWithin_le_nhds).eventually_lt
      (tendsto_snd.mono_right nhdsWithin_le_nhds) lt] with _ i j k
  exact m i j k.le

/-- Pass to weak tests, by perturbation by a temporal function
on each short piece. -/
lemma Causal.monotone (hx : S.Causal x I) (hs : S.Regular 1) (hi : I.OrdConnected)
    (hf : ∀ t ∈ I, S.FuncAt 1 f (x t))
    (pos : ∀ t ∈ I, ∀ v, S.Future (x t) v → 0 ≤ S.deriv f (x t) v) :
    MonotoneOn (f ∘ x) I := /-impl-/ by
  intro a ha b hb le
  refine propagate_rel (fun s t => f (x s) ≤ f (x t)) le
    (fun _ _ _ _ _ => le_trans) ?_
  have sub := hi.out ha hb
  intro t ht
  have h := sub ht
  obtain ⟨g, hg⟩ := hs.exists_tempo (hx.maps h)
  obtain ⟨u, _, cu, near, tempo⟩ := tempo_interval hs hx.maps hx.cont h hg
  have mono (ε : ℝ) (he : 0 < ε) : MonotoneOn ((f + ε • g) ∘ x) (u ∩ I) := by
    refine (hx.mono inter_subset_right).monotone_tempo (cu.ordConnected.inter hi) ?_
    intro s i
    have G := tempo _ i
    have R := scale_reg G.reg ε
    refine ⟨(hf s i.2).add R, fun v hv ne => ?_⟩
    rw [dadd hs (hx.maps i.2) (hf s i.2) R, dscale hs (hx.maps i.2) G.reg]
    exact add_pos_of_nonneg_of_pos (pos s i.2 _ hv) (mul_pos he (G.pos v hv ne))
  have lim p : Tendsto (fun ε : ℝ => f p + ε * g p) (𝓝[>] 0) (𝓝 (f p)) := by
    simpa using (tendsto_const_nhds (x := f p)).add
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (a := (0 : ℝ)) (tendsto_id.mul_const (g p)))
  have m {i j} (hi : i ∈ u ∩ I) (hj : j ∈ u ∩ I) (ij : i ≤ j) : f (x i) ≤ f (x j) :=
    le_of_tendsto_of_tendsto (lim _) (lim _) (eventually_mem_nhdsWithin.mono
      fun _ e => mono _ e hi hj ij)
  have hu := nhdsWithin_mono _ sub near
  have tu := mem_of_mem_nhdsWithin ht hu
  filter_upwards [hu] with s i
  exact ⟨m i tu, m tu i⟩

lemma LeIn.eval (h : S.LeIn D p q) (hs : S.Regular 1)
    (hf : ∀ x ∈ D, S.FuncAt 1 f x)
    (pos : ∀ x ∈ D, ∀ v, S.Future x v → 0 ≤ S.deriv f x v) :
    f p ≤ f q := /-impl-/ by
  obtain ⟨x, hx, m, rfl, rfl⟩ := h
  exact hx.monotone hs ordConnected_Icc (fun _ ht => hf _ (m ht))
    (fun _ ht => pos _ (m ht)) (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_le_one

/-- If the gain in `f` dominates the variation in `F` infinitesimally,
it dominates between endpoints. -/
lemma LeIn.dist_le (h : S.LeIn D p q) (hs : S.Regular 1)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : S → V}
    (hF : ∀ x ∈ D, S.FuncAt 1 F x) (hf : ∀ x ∈ D, S.FuncAt 1 f x)
    (bound : ∀ x ∈ D, ∀ v, S.Future x v → ‖S.deriv F x v‖ ≤ S.deriv f x v) :
    dist (F p) (F q) ≤ f q - f p := /-impl-/ by
  obtain ⟨L, b, e⟩ := exists_dual_vector'' ℝ (F p - F q)
  rw [RCLike.ofReal_real_eq_id, id_eq, map_sub] at e
  rw [dist_eq_norm, ← e, sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le]
  have k : S.LeIn (D ∩ S.pts) p q := h.shrink fun _ _ b => ⟨b.left_mem, b.left⟩
  rw [add_comm _ (f p)]
  have R x (hx : x ∈ D) : S.FuncAt 1 (L ∘ F) x := (hF x hx).post L.contDiff
  refine k.eval hs (f := f + L ∘ F) (fun x hx => (hf x hx.1).add (R x hx.1)) ?_
  intro x hx v hv
  rw [dadd hs hx.2 (hf x hx.1) (R x hx.1), dpost hs hx.2 (hF x hx.1)]
  refine neg_le_iff_add_nonneg.mp ?_
  have n := (L.le_opNorm (S.deriv F x v)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) b).trans (bound x hx.1 v hv))
  exact (neg_le_abs _).trans n

lemma LeIn.strict (h : S.LeIn D p q) (hs : S.Regular 1)
    (hf : ∀ x ∈ D, S.TempoAt f x) (hne : p ≠ q) :
    f p < f q := /-impl-/ by
  refine (h.tempo hf).lt_of_ne (fun e => hne ?_)
  obtain ⟨x, hx, m, rfl, rfl⟩ := h
  let I := Icc (0 : ℝ) 1
  have mono := hx.monotone_tempo ordConnected_Icc (fun _ ht => hf _ (m ht))
  have val t (ht : t ∈ I) : f (x t) = f (x 0) :=
    le_antisymm ((mono ht (right_mem_Icc.mpr zero_le_one) ht.2).trans e.ge)
      (mono (left_mem_Icc.mpr zero_le_one) ht ht.1)
  refine propagate_rel (fun a b => x a = x b) zero_le_one (fun _ _ _ _ _ => Eq.trans) ?_
  intro t ht
  have p := hx.maps ht
  obtain ⟨c, hc, pc⟩ := hs.good.one.exists_chart p
  obtain ⟨C, _, bd⟩ := (hf _ (m ht)).controls hs p (hc.funcAt_coord pc)
  obtain ⟨r, hr, w⟩ := Metric.mem_nhdsWithin_iff.mp
    (((hx.cont _ ht).tendsto_nhdsWithin hx.maps).eventually
      (bd.and (eventually_mem_set.mpr (hc.dom_mem pc))))
  let u := Metric.ball t r ∩ I
  have step {a b} (ha : a ∈ u) (hb : b ∈ u) (ab : a ≤ b) : x a = x b := by
    have o : u.OrdConnected := (convex_ball ..).ordConnected.inter ordConnected_Icc
    have le := hx.leIn ab (ordConnected_Icc.out ha.2 hb.2) (D := x '' u)
      (fun _ i => mem_image_of_mem _ (o.out ha hb i))
    have d : dist (c.coord (x a)) (c.coord (x b)) ≤ (C • f) (x b) - (C • f) (x a) := by
      apply le.dist_le hs
      · rintro _ ⟨s, i, rfl⟩
        exact hc.funcAt_coord (w i).2
      · rintro _ ⟨s, i, rfl⟩
        exact scale_reg (hf _ (m i.2)).reg _
      · rintro _ ⟨s, i, rfl⟩ v hv
        rw [dscale hs (hx.maps i.2) (hf _ (m i.2)).reg]
        exact (w i).1 v hv
    rw [Pi.smul_apply, Pi.smul_apply, val b hb.2, val a ha.2, sub_self] at d
    exact hc.left.injOn (w ha).2 (w hb).2 (dist_le_zero.mp d)
  have i : u ∈ 𝓝[I] t := inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr))
    self_mem_nhdsWithin
  have j := mem_of_mem_nhdsWithin ht i
  filter_upwards [i] with a h
  exact ⟨step h j, step j h⟩

/-! ## Chronological relation -/

-- begin internal

private lemma vcont (hx : S.Arc x v I) {g g' : ℝ → ℝ} (hm : MapsTo g I' I)
    (hg : ContinuousOn g I') (hc : ContinuousOn g' I') (c) (i : c ∈ S.charts) :
    ContinuousOn (fun t => (c.jac (x (g t))).mv (g' t • v (g t))) (I' ∩ (x ∘ g) ⁻¹' c.dom) := by
  simp only [Mat.mv_smul]
  exact (hc.mono inter_subset_left).smul ((hx.cont c i).comp
    (hg.mono inter_subset_left) (fun _ h => ⟨hm h.1, h.2⟩))

-- end internal

lemma Arc.comp (hx : S.Arc x v I) {g g' : ℝ → ℝ} (hm : MapsTo g I' I)
    (hg : ∀ t ∈ I', HasDerivWithinAt g (g' t) I' t) (hc : ContinuousOn g' I')
    (hp : ∀ t ∈ I', 0 < g' t) :
    S.Arc (x ∘ g) (fun t => g' t • v (g t)) I' := /-impl-/ by
  refine ⟨fun t ht => (hx.tangent _ (hm ht)).comp (hg t ht)
    (eventually_mem_nhdsWithin.mono fun _ h => hm h),
    vcont hx hm (fun t ht => (hg t ht).continuousWithinAt) hc,
    fun t ht => (hx.time _ (hm ht)).smul (hp t ht)⟩

lemma Arc.causal (hx : S.Arc x v I) (hs : S.Regular 1) (hi : I.OrdConnected) :
    S.Causal x I := /-impl-/
  .of_tangent hs hi hx.tangent (fun _ h => (hx.time _ h).future)

lemma Arc.arcIn (hx : S.Arc x v I) (hab : a < b) (hi : Icc a b ⊆ I)
    (hm : MapsTo x (Icc a b) D) :
    S.ArcIn D (x a) (x b) := /-impl-/
  ⟨_, _, hx.comp ((lineMap_maps hab.le).mono_right hi)
    (fun _ _ => AffineMap.hasDerivAt_lineMap.hasDerivWithinAt) continuousOn_const
    (fun _ _ => sub_pos.mpr hab), hm.comp (lineMap_maps hab.le), by simp, by simp⟩

lemma Arc.ltIn (hx : S.Arc x v I) (hab : a < b) (hi : Icc a b ⊆ I)
    (hm : MapsTo x (Icc a b) D) :
    S.LtIn D (x a) (x b) := /-impl-/
  .single (hx.arcIn hab hi hm)

lemma Arc.lt (hx : S.Arc x v I) (hab : a < b) (hi : Icc a b ⊆ I) : S.Lt (x a) (x b) := /-impl-/
  hx.ltIn hab hi (hx.maps.mono_left hi)

lemma LtIn.leIn (h : S.LtIn D p q) (hs : S.Regular 1) : S.LeIn D p q := /-impl-/ by
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    obtain ⟨x, v, hx, m, rfl, rfl⟩ := h
    exact ⟨x, hx.causal hs ordConnected_Icc, m, rfl, rfl⟩
  | trans _ _ a b => exact a.trans b

lemma LtIn.le (h : S.LtIn D p q) (hs : S.Regular 1) : S.Le p q := /-impl-/
  (h.leIn hs).le

lemma LtIn.shrink (h : S.LtIn D p q) (hs : S.Regular 1)
    (hi : ∀ ⦃r⦄, S.LeIn D p r → S.LeIn D r q → r ∈ E) :
    S.LtIn E p q := /-impl-/ by
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    obtain ⟨x, v, hx, m, rfl, rfl⟩ := h
    refine .single ⟨x, v, hx, ?_, rfl, rfl⟩
    intro t ht
    have c := hx.causal hs ordConnected_Icc
    have l : Icc 0 t ⊆ Icc 0 1 := Icc_subset_Icc_right ht.2
    have r : Icc t 1 ⊆ Icc 0 1 := Icc_subset_Icc_left ht.1
    exact hi (c.leIn ht.1 l (m.mono_left l)) (c.leIn ht.2 r (m.mono_left r))
  | trans h k a b =>
    exact (a fun _ u v => hi u (v.trans (LtIn.leIn k hs))).trans
      (b fun _ u v => hi ((LtIn.leIn h hs).trans u) v)

lemma LtIn.eval_lt (h : S.LtIn D p q) (hs : S.Regular 1)
    (hf : ∀ x ∈ D, S.FuncAt 1 f x)
    (pos : ∀ x ∈ D, ∀ v, S.Timelike x v → 0 < S.deriv f x v) :
    f p < f q := /-impl-/ by
  induction h using Relation.TransGen.trans_induction_on with
  | single h =>
    obtain ⟨x, v, hx, m, rfl, rfl⟩ := h
    have d t (ht : t ∈ Icc (0 : ℝ) 1) :=
      (hf _ (m ht)).comp_tangent (hx.tangent _ ht) hs.good ht
    exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc ..)
      (fun t ht => (d t ht).continuousWithinAt)
      (fun t ht => (d t (interior_subset ht)).mono interior_subset)
      (fun t ht => pos _ (m (interior_subset ht)) _ (hx.time _ (interior_subset ht)))
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  | trans _ _ a b => exact a.trans b

lemma LtIn.split_left (h : S.LtIn D p q) (hs : S.Regular 1) :
    ∃ᶠ r in 𝓝[S.pts] p, p ≠ r ∧ S.LtIn D p r ∧ S.LtIn D r q := /-impl-/ by
  obtain ⟨_, ⟨x, v, hx, m, rfl, rfl⟩, k⟩ := h.first_arc
  obtain ⟨f, hf⟩ := hs.exists_tempo h.left
  have hz := left_mem_Icc.mpr (show (0 : ℝ) ≤ 1 from zero_le_one)
  have w := hx.tangent _ hz
  have d := hf.reg.comp_tangent w hs.good hz
  have ht := hx.time _ hz
  have pos := hf.pos _ ht.future ht.ne
  have s := (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp (d.mono Ioo_subset_Icc_self)
  have : NeBot (𝓝[Ioo (0 : ℝ) 1] 0) := by rw [nhdsWithin_Ioo_eq_nhdsGT zero_lt_one]; infer_instance
  apply (w.tendsto.mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)).frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin, s.eventually (lt_mem_nhds pos)] with t i p
  have l : Icc 0 t ⊆ Icc 0 1 := Icc_subset_Icc_right i.2.le
  have r : Icc t 1 ⊆ Icc 0 1 := Icc_subset_Icc_left i.1.le
  refine ⟨fun e => ?_, hx.ltIn i.1 l (m.mono_left l), ?_⟩
  · simp [slope_def_module, e] at p
  have y := hx.ltIn i.2 r (m.mono_left r)
  exact k.elim (fun e => e ▸ y) y.trans

lemma Acausal.not_lt (h : S.Acausal D) (hs : S.Regular 1) (hp : p ∈ D) (hq : q ∈ D) :
    ¬ S.Lt p q := /-impl-/ by
  intro lt
  obtain ⟨r, n, a, b⟩ := (lt.split_left hs).exists
  exact n (h hp hq (a.le hs) (b.le hs))

lemma Strong.asymm (h : S.Strong) (hs : S.Regular 1) (hpq : S.Lt p q) : ¬ S.Le q p := /-impl-/ by
  intro hqp
  obtain ⟨r, n, a, b⟩ := (hpq.split_left hs).exists
  exact n (h.antisymm (a.le hs) ((b.le hs).trans hqp))

/-! ## Reversal -/

lemma TempoAt.unrev (hf : S.rev.TempoAt f p) (hs : S.Regular 1) (hp : p ∈ S.pts) :
    S.TempoAt (-f) p := /-impl-/ by
  have h := hf.rev hs.rev hp
  let P (τ : S → X 4) := ({S with τ} : ST).TempoAt (-f) p
  exact (congrArg P (neg_neg S.τ)).mp h

lemma Causal.comp_rev (hx : S.Causal x I) (hs : S.Regular 1)
    {g : ℝ → ℝ} (hg : ContinuousOn g I')
    (hm : MapsTo g I' I) (hmono : AntitoneOn g I') :
    S.rev.Causal (x ∘ g) I' := /-impl-/ by
  refine ⟨hx.maps.comp hm, hx.cont.comp hg hm, ?_⟩
  intro t ht f hf
  obtain ⟨u, hu, w⟩ := hx.test _ (hm ht) _ (hf.unrev hs (hx.maps (hm ht)))
  refine ⟨_, inter_mem self_mem_nhdsWithin ((hg _ ht).tendsto_nhdsWithin hm hu), ?_⟩
  intro a ha b hb ab
  exact neg_le_neg_iff.mp (w hb.2 ha.2 (hmono ha.1 hb.1 ab))

-- begin internal

private lemma flip_mem : MapsTo (fun t => 1 - t) (Icc (0 : ℝ) 1) (Icc 0 1) :=
  fun _ i => ⟨sub_nonneg.mpr i.2, sub_le_self _ i.1⟩

-- end internal

lemma LeIn.rev (h : S.LeIn D p q) (hs : S.Regular 1) : S.rev.LeIn D q p := /-impl-/ by
  obtain ⟨x, hx, m, rfl, rfl⟩ := h
  exact ⟨_, hx.comp_rev hs (continuous_const.sub continuous_id).continuousOn flip_mem
    (fun _ _ _ _ i => sub_le_sub_left i _), m.comp flip_mem, by simp, by simp⟩

lemma LeIn.unrev (h : S.rev.LeIn D p q) (hs : S.Regular 1) : S.LeIn D q p := /-impl-/
  (congrArg (fun τ => ({S with τ} : ST).LeIn D q p) (neg_neg S.τ)).mp (h.rev hs.rev)

lemma rev_leIn (hs : S.Regular 1) : S.rev.LeIn D p q ↔ S.LeIn D q p := /-impl-/
  ⟨(·.unrev hs), (·.rev hs)⟩

lemma rev_le (hs : S.Regular 1) : S.rev.Le p q ↔ S.Le q p := /-impl-/
  rev_leIn hs

lemma ArcIn.rev (h : S.ArcIn D p q) : S.rev.ArcIn D q p := /-impl-/ by
  obtain ⟨x, v, hx, m, rfl, rfl⟩ := h
  let g := fun t : ℝ => 1 - t
  refine ⟨x ∘ g, fun t => (-1 : ℝ) • v (g t), ⟨?_, ?_, ?_⟩, m.comp flip_mem,
    by simp [g], by simp [g]⟩
  · intro t ht
    exact (hx.tangent _ (flip_mem ht)).comp
      ((hasDerivAt_id' t).const_sub 1).hasDerivWithinAt
      (eventually_mem_nhdsWithin.mono fun _ i => flip_mem i)
  · exact vcont hx flip_mem (continuous_const.sub continuous_id).continuousOn continuousOn_const
  · intro t ht
    rw [timelike_rev, neg_one_smul, neg_neg]
    exact hx.time _ (flip_mem ht)

lemma LtIn.rev (h : S.LtIn D p q) : S.rev.LtIn D q p := /-impl-/ by
  induction h with
  | single h => exact h.rev.ltIn
  | tail _ h ih => exact h.rev.ltIn.trans ih

lemma LtIn.unrev (h : S.rev.LtIn D p q) : S.LtIn D q p := /-impl-/
  (congrArg (fun τ => ({S with τ} : ST).LtIn D q p) (neg_neg S.τ)).mp h.rev

lemma rev_ltIn : S.rev.LtIn D p q ↔ S.LtIn D q p := /-impl-/
  ⟨(·.unrev), (·.rev)⟩

lemma rev_lt : S.rev.Lt p q ↔ S.Lt q p := /-impl-/
  rev_ltIn

lemma LtIn.split_right (h : S.LtIn D p q) (hs : S.Regular 1) :
    ∃ᶠ r in 𝓝[S.pts] q, r ≠ q ∧ S.LtIn D p r ∧ S.LtIn D r q := /-impl-/
  (h.rev.split_left hs.rev).mono fun _ i => ⟨i.1.symm, i.2.2.unrev, i.2.1.unrev⟩

lemma Strong.rev (h : S.Strong) (hs : S.Regular 1) : S.rev.Strong := /-impl-/ by
  intro p hp u hu
  obtain ⟨v, hv, w⟩ := h p hp u hu
  exact ⟨v, hv, fun _ _ _ a c f g => w c a (g.unrev hs) (f.unrev hs)⟩

lemma Acausal.rev (h : S.Acausal D) (hs : S.Regular 1) : S.rev.Acausal D := /-impl-/ by
  intro p q r i k f g
  have g' := g.unrev hs
  have f' := f.unrev hs
  exact (h.eq k i (g'.trans f')).symm.trans (h k i g' f')

lemma Cauchy.rev (h : S.Cauchy D) (hs : S.Regular 1) : S.rev.Cauchy D := /-impl-/ by
  refine ⟨h.sub, h.acausal.rev hs, ?_⟩
  intro x hx hb ht
  let y t := x (-t)
  have c : S.Causal y univ :=
    (congrArg (fun τ => ({S with τ} : ST).Causal y univ) (neg_neg S.τ)).mp
      (hx.comp_rev hs.rev continuous_neg.continuousOn (mapsTo_univ _ _)
        (fun _ _ _ _ i => neg_le_neg i))
  have flip {l r} (e : Tendsto Neg.neg l r) (bad : ¬ S.rev.Ends x l) :
      ¬ S.Ends y r := by
    rintro ⟨p, i, t⟩
    exact bad ⟨p, i, by simpa [y, Function.comp_def] using t.comp e⟩
  obtain ⟨t, i⟩ := h.hit y c (flip tendsto_neg_atTop_atBot ht) (flip tendsto_neg_atBot_atTop hb)
  exact ⟨-t, i⟩

lemma mem_J_rev (hs : S.Regular 1) :
    p ∈ S.rev.J D ↔ ∃ q ∈ D, S.Le p q := /-impl-/
  exists_congr fun _ => and_congr_right fun _ => rev_le hs

lemma mem_Chron_rev : p ∈ S.rev.Chron D ↔ ∃ q ∈ D, S.Lt p q := /-impl-/
  exists_congr fun _ => and_congr_right fun _ => rev_lt

lemma J_rev_rev (S : ST) (D : Set S) : S.rev.rev.J D = S.J D := /-impl-/
  congrArg (β := Set S) (fun τ => ({S with τ} : ST).J D) (neg_neg S.τ)

lemma Chron_rev_rev (S : ST) (D : Set S) : S.rev.rev.Chron D = S.Chron D := /-impl-/
  congrArg (β := Set S) (fun τ => ({S with τ} : ST).Chron D) (neg_neg S.τ)

/-! ## Coordinate spacetime -/

section coord

variable {s : Set (X 4)} {G : X 4 → Mat 4} {τ : X 4 → X 4}
  {p : X 4} {f : X 4 → ℝ} {x : ℝ → X 4}

-- begin internal

section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : X 4 → V}

private lemma coord_reg (hp : p ∈ s) (hf : CAt 1 F p) :
    (coord s G τ).FuncAt 1 F p :=
  (Atlas.funcAt_euclid hp).mpr (.of_cAt hf (by simp))

private lemma dcoord (hs : (coord s G τ).Regular 1) (hp : p ∈ s) (hf : CAt 1 F p) (v) :
    (coord s G τ).deriv F p v = fderiv ℝ F p v := by
  rw [← eDeriv_of_cAt hs.thick hp hf]
  exact Atlas.deriv_euclid hp v
end

-- end internal

lemma tempoAt_coord (hs : (coord s G τ).Regular 1) (hp : p ∈ s) (hf : CAt 1 f p) :
    (coord s G τ).TempoAt f p ↔
      ∀ v, StableAttractors.Future (G p) (τ p) v → v ≠ 0 → 0 < fderiv ℝ f p v := /-impl-/ by
  constructor
  · intro h v hv ne
    rw [← dcoord hs hp hf]
    exact h.pos v hv ne
  · exact fun h => ⟨coord_reg hp hf, fun v hv ne => by rw [dcoord hs hp hf]; exact h v hv ne⟩

lemma tempoAt_time (hs : (coord s G).Regular 1) (hp : p ∈ s) :
    (coord s G).TempoAt (fun x => x 0) p := /-impl-/ by
  let L : X 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  refine (tempoAt_coord hs hp L.contDiff.contDiffAt).mpr (fun v hv ne => ?_)
  rw [L.fderiv]
  change 0 < v 0
  rw [← dtCov_dot (n := 3) v]
  exact (hs.oriented p hp).dot_pos hv ne

lemma arc_coord (hm : MapsTo x I s) (hv : ∀ t ∈ I, HasDerivWithinAt x (v t) I t)
    (hc : ContinuousOn v I)
    (ht : ∀ t ∈ I, StableAttractors.Timelike (G (x t)) (τ (x t)) (v t)) :
    (coord s G τ).Arc x v I := /-impl-/ by
  refine ⟨Atlas.tangent_euclid.mpr ⟨hm, hv⟩, ?_, ht⟩
  intro c i
  change c = Chart.euclid s at i
  subst c
  simp only [Chart.euclid_jac, Mat.one_mv]
  exact hc.mono inter_subset_left

lemma arc_coord_iff :
    (coord s G τ).Arc x v I ↔
      MapsTo x I s ∧
      (∀ t ∈ I, HasDerivWithinAt x (v t) I t) ∧
      ContinuousOn v I ∧
      ∀ t ∈ I, StableAttractors.Timelike (G (x t)) (τ (x t)) (v t) := /-impl-/ by
  refine ⟨fun h => ?_, fun ⟨a, b, c, d⟩ => arc_coord a b c d⟩
  obtain ⟨a, b⟩ := Atlas.tangent_euclid.mp h.tangent
  refine ⟨a, b, ?_, h.time⟩
  have k := h.cont (Chart.euclid s) (by rfl)
  simp only [Chart.euclid_jac, Mat.one_mv] at k
  exact k.mono (fun _ i => ⟨i, a i⟩)

lemma causal_coord (hs : (coord s G τ).Regular 1) (hi : I.OrdConnected)
    (hm : MapsTo x I s) (hv : ∀ t ∈ I, HasDerivWithinAt x (v t) I t)
    (ht : ∀ t ∈ I, StableAttractors.Future (G (x t)) (τ (x t)) (v t)) :
    (coord s G τ).Causal x I := /-impl-/
  .of_tangent hs hi (Atlas.tangent_euclid.mpr ⟨hm, hv⟩) ht

lemma Causal.monotone_coord (hx : (coord s G τ).Causal x I)
    (hs : (coord s G τ).Regular 1) (hi : I.OrdConnected)
    (hf : ∀ t ∈ I, CAt 1 f (x t))
    (pos : ∀ t ∈ I, ∀ v, StableAttractors.Future (G (x t)) (τ (x t)) v → 0 ≤ fderiv ℝ f (x t) v) :
    MonotoneOn (f ∘ x) I := /-impl-/ by
  refine hx.monotone hs hi (fun _ i => coord_reg (hx.maps i) (hf _ i))
    (fun _ i v hv => ?_)
  rw [dcoord hs (hx.maps i) (hf _ i)]
  exact pos _ i v hv

lemma LeIn.dist_le_coord {D : Set (X 4)} {q : X 4} (h : (coord s G τ).LeIn D p q)
    (hs : (coord s G τ).Regular 1)
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : X 4 → V}
    (hF : ∀ x ∈ D, CAt 1 F x) (hf : ∀ x ∈ D, CAt 1 f x)
    (bound : ∀ x ∈ D, ∀ v, StableAttractors.Future (G x) (τ x) v →
      ‖fderiv ℝ F x v‖ ≤ fderiv ℝ f x v) :
    dist (F p) (F q) ≤ f q - f p := /-impl-/ by
  have k : (coord s G τ).LeIn (D ∩ s) p q :=
    h.shrink fun _ _ b => ⟨b.left_mem, b.left⟩
  refine k.dist_le hs (fun _ i => coord_reg i.2 (hF _ i.1))
    (fun _ i => coord_reg i.2 (hf _ i.1)) (fun _ i v hv => ?_)
  rw [dcoord hs i.2 (hF _ i.1), dcoord hs i.2 (hf _ i.1)]
  exact bound _ i.1 v hv

/-- Polygonal characterization in convex coordinate domains. -/
lemma coord_lt_iff (hs : (coord s G τ).Regular 1) (hc : Convex ℝ s)
    {q : X 4} :
    (coord s G τ).Lt p q ↔ Relation.TransGen (fun x y =>
      x ∈ s ∧ y ∈ s ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        StableAttractors.Timelike (G (x + t • (y - x))) (τ (x + t • (y - x))) (y - x)) p q := /-impl-/ by
  constructor
  · refine Relation.TransGen.closed ?_ _ _
    rintro _ _ ⟨x, v, hx, m, rfl, rfl⟩
    exact polygonal hs hc zero_lt_one m (arc_coord_iff.mp hx).2.1 hx.time
  · refine Relation.TransGen.closed ?_ _ _
    rintro a b ⟨ha, hb, t⟩
    let x := fun i : ℝ => a + i • (b-a)
    have m : MapsTo x (Icc 0 1) s := fun _ h => hc.add_smul_sub_mem ha hb h
    refine .single ⟨x, fun _ => b-a, arc_coord m ?_ continuousOn_const t, m,
      by simp [x], by simp [x]⟩
    intro i _
    simpa only [one_smul] using
      (((hasDerivAt_id' i).smul_const (b-a)).const_add a).hasDerivWithinAt

end coord

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ST
