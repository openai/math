module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Shadow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTends
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow

/-!
# Halos

Composition wrappers for `NearAt`. `InHalo k l x`: `l` standard at level
`k`, `x` is in the halo of the filter `l` at this level.
`NearStd k a x`: `a` standard, `x` close to `a`.

Use these to apply ordinary stability results even at an elevated level.
For example `InHalo.prod`, `NearStd.prod`, `NearStd.halo`, `InHalo.lim`,
`NearStd.map` run a chain of continuous transforms near a standard reference,
and `InHalo.ev` gives eventual facts. `NearStd.iff_dist` connects to
`dist x a ≺[Budget.level k] 1`.

Includes an adapter for smooth convergence (`TendsCAt`) near standard data,
giving in particular `JetAt` with level budget.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra

set_option autoImplicit false

@[expose] public section

open scoped FilterAll
open Budget Filter Topology

variable {α β : Type*}

/-- `x` in the halo of standard filter `l`. -/
def InHalo (k : ℕ) (l : Hy (Filter α)) (x : Hy α) : Prop :=
  Std k l ∧ NearAt k l x

/-- `x` near the standard point `a`. -/
def NearStd (k : ℕ) [TopologicalSpace α] (a x : Hy α) : Prop :=
  Std k a ∧ NearAt k (𝓝 a) x

variable {k : ℕ} {x y : Hy α} {l : Hy (Filter α)}

lemma NearStd.std [TopologicalSpace α] (h : NearStd k x y) : Std k x := h.1

lemma NearStd.near [TopologicalSpace α] (h : NearStd k x y) :
    NearAt k (𝓝 x) y := h.2

namespace InHalo

variable (h : InHalo k l x)
include h

lemma std : Std k l := h.1

lemma near : NearAt k l x := h.2

lemma ev {p : Hy (α → Prop)} (hp : Std k p)
    (he : Ev (∀ᶠ a in l, p a)) : Ev (p x) :=
  h.near.ev hp he

lemma congr (he : Ev (x = y)) : InHalo k l y :=
  ⟨h.std, fun s hs hmem => filter_all _ => show y ∈ s from ¡he ▸ ¡(h.near s hs hmem)⟩

lemma mono {l' : Hy (Filter α)} (hl' : Std k l') (hle : Ev (l ≤ l')) :
    InHalo k l' x :=
  ⟨hl', fun s hs hmem => h.near s hs (filter_all _ => (¡hle) ¡hmem)⟩

lemma prod {r : Hy (Filter β)} {y : Hy β} (hy : InHalo k r y) :
    InHalo k (l ×ˢ r) (x, y) := by
  refine ⟨by ustd [h.std, hy.std], ?_⟩
  intro s hs hmem
  simp only [mem_prod_iff] at hmem
  rw [Std.ev_exists (k := k)] at hmem
  swap
  · ustd [h.std, hy.std, hs]
  obtain ⟨u, hu, hmem⟩ := hmem
  have hx := h.near u hu hmem.left
  have hex := hmem.right
  rw [Std.ev_exists (k := k)] at hex
  swap
  · ustd [hy.std, hs, hu]
  obtain ⟨v, hv, hmem'⟩ := hex
  have hy' := hy.near v hv hmem'.left
  exact filter_all _ => (¡(hmem'.right)) ⟨¡hx, ¡hy'⟩

lemma map {f : Hy (α → β)} (hf : Std k f) :
    InHalo k (Filter.map f l) (f x) :=
  ⟨by ustd [hf, h.std], h.near.map hf (.of_forall fun [_i : UIdx] => tendsto_map)⟩

lemma lim [TopologicalSpace β] {f : Hy (α → β)} {b : Hy β}
    (hf : Std k f) (hb : Std k b) (hlim : Ev (Tendsto f l (𝓝 b))) :
    NearStd k b (f x) :=
  ⟨hb, h.near.map hf hlim⟩

end InHalo

lemma inHalo_distAt (k : ℕ) (x : Hy α) :
    InHalo k (distAt k x) x :=
  ⟨std_distAt.map (fun u : Ultrafilter α => (u : Filter α)),
    fun _ hs => (mem_distAt hs).mp⟩

namespace NearStd
open scoped Grow
section
variable [TopologicalSpace α] [TopologicalSpace β] {a : Hy α}

lemma halo (h : NearStd k a x) : InHalo k (𝓝 a) x :=
  ⟨h.std.map nhds, h.near⟩

lemma ev (h : NearStd k a x) {p : Hy (α → Prop)} (hp : Std k p)
    (he : Ev (∀ᶠ y in 𝓝 a, p y)) : Ev (p x) :=
  h.near.ev hp he

lemma refl (ha : Std k a) : NearStd k a a :=
  ⟨ha, fun _ _ h => h.mono mem_of_mem_nhds⟩

lemma const (a : α) : NearStd k a a := refl (.const _)

lemma congr (h : NearStd k a x) (he : Ev (x = y)) : NearStd k a y :=
  ⟨h.std, (h.halo.congr he).near⟩

lemma prod {b y : Hy β} (h : NearStd k a x) (hy : NearStd k b y) :
    NearStd k (a, b) (x, y) :=
  ⟨h.std.map₂ hy.std Prod.mk, by simpa only [nhds_prod_eq] using (h.halo.prod hy.halo).near⟩

lemma map {f : Hy (α → β)} (h : NearStd k a x)
    (hf : Std k f) (hc : Ev (ContinuousAt f a)) :
    NearStd k (f a) (f x) :=
  h.halo.lim hf (hf.app h.std) hc

lemma map_const (h : NearStd k a x) {f : α → β} (hf : Continuous f) :
    NearStd k (f a) (f x) :=
  h.map (.const f) (.of_forall fun [_i : UIdx] => hf.continuousAt)

lemma fst {a x : Hy (α × β)} (h : NearStd k a x) :
    NearStd k a.1 x.1 :=
  h.map_const continuous_fst

lemma snd {a x : Hy (α × β)} (h : NearStd k a x) :
    NearStd k a.2 x.2 :=
  h.map_const continuous_snd

lemma of_compact {s : Hy (Set α)} (hs : Std k s) (hc : Ev (IsCompact s))
    (hx : Ev (x ∈ s)) : ∃ a : Hy α, Ev (a ∈ s) ∧ NearStd k a x :=
  let ⟨a, ha, hamem, h⟩ := nearAt_of_isCompact hs hc hx
  ⟨a, hamem, ha, h⟩

end

section
variable [PseudoMetricSpace α] {a : Hy α}

lemma iff_dist (ha : Std k a) :
    NearStd k a x ↔ dist x a ≺[level k] 1 := by
  rw [← nearAt_nhds_iff ha]
  exact ⟨(·.near), fun h => ⟨ha, h⟩⟩

lemma close (h : NearStd k a x) : dist x a ≺[level k] 1 :=
  (iff_dist h.std).mp h

lemma of_close (h : NearStd k a x) (hxy : dist y x ≺[level k] 1) :
    NearStd k a y := by
  rw [iff_dist h.std]
  have e : Ev (0 ≤ dist y a ∧ dist y a ≤ dist y x + dist x a) :=
    .of_forall ⟨dist_nonneg, dist_triangle _ _ _⟩
  ugrow [hxy, h.close, e]

end

lemma bound {a x : Hy ℝ} (h : NearStd k a x) : x ≲[level k] 1 := by
  ugrow [(nearAt_real_iff h.std).mp h.near, h.std.level_bound]

lemma order_one {a x : Hy ℝ} (h : NearStd k a x) (hne : Ev (a ≠ 0)) : x ≐[level k] 1 := by
  have hi := (h.map (.const (·⁻¹)) (hne.mono (fun ha => continuousAt_inv₀ ha))).bound
  have hx : Ev (x ≠ 0) :=
    h.ev (.const (· ≠ 0)) (hne.mono (fun ha => isOpen_ne.mem_nhds ha))
  ugrow [hi, h.bound, hx]

lemma bound_norm [SeminormedAddCommGroup α] {a : Hy α} (h : NearStd k a x) :
    ‖x‖ ≲[level k] 1 :=
  (h.map_const continuous_norm).bound

lemma of_bounded [NormedAddCommGroup α] [ProperSpace α] (h : ‖x‖ ≲[level k] 1) :
    ∃ a : Hy α, NearStd k a x := by
  obtain ⟨R, hR, hx⟩ := (bound_one _).mp h
  have hx : Ev (x ∈ Metric.closedBall 0 R) := by
    simpa only [Metric.mem_closedBall, dist_zero_right, abs_norm] using hx
  obtain ⟨a, _, ha⟩ := of_compact (hR.map (Metric.closedBall 0))
    (.of_forall fun [_i : UIdx] => isCompact_closedBall ..) hx
  exact ⟨a, ha⟩

lemma of_between {a b x y z : Hy ℝ}
    (hx : NearStd k a x) (hy : NearStd k b y) (hz : Ev (z ∈ Set.uIcc x y)) :
    ∃ c : Hy ℝ, Ev (c ∈ Set.uIcc a b) ∧ NearStd k c z := by
  simp only [← segment_eq_uIcc, segment_eq_image', Set.mem_image] at hz ⊢
  obtain ⟨t, ht⟩ := ev_exists.mp hz
  obtain ⟨t₀, hm, hn⟩ := of_compact (k := k) (.const _) (.of_forall fun [_i : UIdx] => isCompact_Icc) ht.left
  exact ⟨_, hm.mono fun h => ⟨_, h, rfl⟩, ((hx.prod (hy.prod hn)).map_const
    (continuous_fst.add (continuous_snd.snd.smul (continuous_snd.fst.sub continuous_fst)))).congr ht.right⟩

end NearStd

section Jets
open SmoothBranching.Extensions
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Comparison of two jets (order standard at `k`, in typical use): value
near reference value, both functions regular, derivatives near reference
derivatives, level-bounded jets for the varying function. -/
structure NearStdJet (k : ℕ) (n : Hy ℕ) (g : Hy (E → F)) (x : Hy E)
    (f : Hy (E → F)) (y : Hy E) : Prop where
  value : NearStd k (g x) (f y)
  regular : Ev (ContDiffAt ℝ n g x)
  close : ∀ j : Hy ℕ, Ev (j ≤ n) →
    dist (iteratedFDeriv ℝ j f y) (iteratedFDeriv ℝ j g x) ≺[level k] 1
  jet : JetAt (level k) n 1 f y

lemma InHalo.nearJet {n : Hy ℕ} {f : Hy (α → E → F)} {g : Hy (E → F)}
    {a : Hy α} {x y : Hy E} (ha : InHalo k l a)
    (hn : Std k n) (hf : Std k f) (hg : Std k g) (hy : NearStd k x y)
    (ht : Ev (TendsCAt n l f g x)) :
    NearStdJet k n g x (f a) y := by
  have h := ha.prod hy.halo
  refine ⟨h.lim (hf.map Function.uncurry) (hg.app hy.std)
    (ht.mono TendsCAt.tendsto), ht.mono TendsCAt.contDiffAt, ?_, ?_⟩
  · intro j hj
    have hx := h.lim (f := fun p =>
        dist (iteratedFDeriv ℝ j (f p.1) p.2) (iteratedFDeriv ℝ j g x))
      (by ustd [hf, hg, hy.std, hn.of_le hj]) (.const 0)
      (filter_all _ => tendsto_iff_dist_tendsto_zero.mp ((¡ht).tendsto_jet j (Nat.cast_le.mpr ¡hj)))
    simpa only [sub_zero] using (nearAt_real_iff hx.std).mp hx.near
  · apply JetAt.of_iter
    · exact h.ev (p := fun p => ContDiffAt ℝ n (f p.1) p.2)
        (by ustd [hn, hf]) (ht.mono fun ht => ht.eventually_contDiffAt le_rfl (by simp))
    · intro j hj
      exact (h.lim (f := fun p => ‖iteratedFDeriv ℝ j (f p.1) p.2‖)
        (b := ‖iteratedFDeriv ℝ j g x‖) (by ustd [hf, hn.of_le hj]) (by ustd [hg, hy.std, hn.of_le hj])
        (filter_all _ => ((¡ht).tendsto_jet j (Nat.cast_le.mpr ¡hj)).norm)).bound

lemma NearStd.nearJet {n : Hy ℕ} {f : Hy (E → F)} {x y : Hy E}
    (hy : NearStd k x y) (hn : Std k n) (hf : Std k f)
    (hc : Ev (ContDiffAt ℝ n f x)) :
    NearStdJet k n f x f y :=
  hy.halo.nearJet hn (hf.map (fun f (_ : E) => f)) hf hy (hc.mono ContDiffAt.tendsCAt)

end Jets

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra
