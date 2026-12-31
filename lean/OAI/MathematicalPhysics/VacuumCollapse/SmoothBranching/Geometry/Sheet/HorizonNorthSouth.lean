module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GeometryHorizonWindow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# North-south on a sheet

Elementary global rate consequences for periodic sheets from pole hypotheses.
Also basins and transfer in families. In particular no bound on periods is required:
uniform decay at the model sinks is obtained using the comparison family itself,
as an internal block decay certificate.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet

set_option autoImplicit false
noncomputable section

open scoped RealArith

open Bichar Ultra Filter Set
open scoped Topology FastInstances

/-! ## Single sheet -/

section Single

variable {g : Met} {h : Sheet} {P σ : ℝ} {q src sink : ℝ → V 3}

lemma NS.neg (hn : h.NS g σ src sink) : h.NS g (-σ) sink src where
  sourcePole := neg_neg σ |>.symm ▸ hn.sinkPole
  sinkPole := hn.sourcePole
  ne s := (hn.ne s).symm
  backward := by rw [neg_neg]; exact hn.forward
  forward := hn.backward

lemma Orbit.ext (ho : h.Orbit g q) {q' : ℝ → V 3} (ho' : h.Orbit g q')
    {s : ℝ} (he : q s = q' s) : q = q' := by
  funext t
  rw [← ho.step s t, he, ho'.step]

lemma Attractor.decayAt_a (ha : h.Attractor g (-σ) q) :
    DecayAt σ (h.a g) q := by
  intro ε he
  obtain ⟨T, hT⟩ := ha.decays ε he
  refine ⟨T, fun s t ht => ?_⟩
  rw [a, ha.orbit.step]
  exact hT t s (by rarith [ht])

lemma near_of_dist_le {E : Type*} [PseudoMetricSpace E]
    {x₀ : E} {x y : Hy E} {δ : Hy ℝ}
    (hx : Near (𝓝 x₀) x) (hd : Near (𝓝 0) δ)
    (hy : Ev (dist x y ≤ δ)) : Near (𝓝 x₀) y :=
  hx.tendsto.congr_dist
    (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hy hd.tendsto)

variable {f : Score}

lemma Steady.uniform (hf : Steady P f) (hP : 0 < P) (D : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s x y, rad x = 1 → rad y = 1 → dist x y ≤ δ →
      f s x (s+D) - f s y (s+D) < ε := by
  apply (eventually_mem_nhdsWithin (s := Ioi (0:ℝ)) (a := 0)).and ?_ |>.exists
  refine eventually_iff_near.mpr fun δ hd =>
    ev_forall.mpr fun s => ev_forall.mpr fun x => ev_forall.mpr fun y =>
      ev_imp.mpr fun hx => ev_imp.mpr fun hy => ev_imp.mpr fun hxy => ?_
  obtain ⟨s₀, n, hs⟩ := recenter hP s
  have ht : Near (𝓝 (s₀+D)) (s + D + n•P) := by
    exact near_change (hs.tendsto.add_const D) (Ev.of_forall fun {_} => add_right_comm ..)
  obtain ⟨x₀, hx₀, hx'⟩ := near_angle hx
  have hy' := near_of_dist_le hx' (hd.tendsto.mono_right nhdsWithin_le_nhds) hxy
  exact ((hf.near hx₀ hs hx' hx ht).tendsto.sub
    (hf.near hx₀ hs hy' hy ht).tendsto).eventually
      (eventually_lt_nhds (by simpa only [sub_self] using he))

section
variable [RayAPI]

lemma Attractor.separate (hs : h.Attractor g (-σ) src) (hk : h.Attractor g σ sink)
    (hv : h.Valid g) (hp : h.Periodic g P) (hσ : |σ| = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s, δ < dist (src s) (sink s) := by
  obtain ⟨A, hA⟩ := hs.decayAt_a (1/2) (by positivity)
  obtain ⟨B, hB⟩ := hk.decays (1/2) (by positivity)
  let D := σ * max A B
  obtain ⟨δ, hd, hu⟩ := (hv.raw.steady_b hp).uniform hp.pos D
    (by positivity : (0:ℝ) < 1/2)
  refine ⟨δ, hd, fun s => lt_of_not_ge fun hc => ?_⟩
  have hl : σ * (s+D-s) = max A B := span_mv hσ s _
  have ha := hA s (s+D) (hl.ge.trans' (le_max_left ..))
  have hb := hB s (s+D) (hl.ge.trans' (le_max_right ..))
  have hb' : h.b g s (src s) (s+D) ≤ 1 := by
    rarith [hb, hu s _ _ (hs.orbit.rad s) (hk.orbit.rad s) hc]
  exact (show ¬ (1:ℝ) ≤ 1 * (1/2) by norm_num)
    ((hv.raw.one_le_ba s (hs.orbit.rad s) _).trans
      (mul_le_mul hb' ha (a_nonneg ..) zero_le_one))

omit [RayAPI] in
lemma exists_zsmul_span (hP : 0 < P) (hσ : |σ| = 1) (s t T : ℝ) :
    ∃ n : ℤ, T ≤ σ * (t + n•P - s) := by
  obtain ⟨n, hn⟩ := exists_int_gt ((T - σ * (t-s)) / P)
  rw [div_lt_iff₀ hP] at hn
  rcases (abs_eq zero_le_one).mp hσ with rfl|rfl
  · exact ⟨n, by rw [zsmul_eq_mul]; rarith [hn]⟩
  · exact ⟨-n, by rw [neg_smul, zsmul_eq_mul]; rarith [hn]⟩

namespace NS

variable (hn : h.NS g σ src sink) (hv : h.Valid g) (hp : h.Periodic g P) (hσ : |σ| = 1)
include hn hv hp hσ

lemma separate : ∃ δ : ℝ, 0 < δ ∧ ∀ s, δ < dist (src s) (sink s) :=
  hn.sourcePole.separate hn.sinkPole hv hp hσ

lemma sink_unique (hq : h.Attractor g σ q) : q = sink := by
  apply hq.orbit.ext hn.sinkPole.orbit (s := 0)
  by_contra hc
  obtain ⟨δ, hd, hu⟩ := hn.sourcePole.separate hq hv hp hσ
  obtain ⟨T, hT⟩ := hn.backward (hq.orbit.rad 0) hc _ hd
  have he := hT _ (span_mv (σ := -σ) (by rwa [abs_neg]) 0 T).ge
  rw [hq.orbit.step, dist_comm] at he
  exact (hu _).not_ge he

lemma unique {src' sink' : ℝ → V 3} (hn' : h.NS g σ src' sink') :
    src' = src ∧ sink' = sink :=
  ⟨hn.neg.sink_unique hv hp (by rwa [abs_neg]) hn'.sourcePole,
    hn.sink_unique hv hp hσ hn'.sinkPole⟩

lemma periodic : Function.Periodic src P ∧ Function.Periodic sink P := by
  have hnp := hn.shift hv.raw P
  rw [hp.metric, hp.sheet] at hnp
  obtain ⟨hs, hk⟩ := hn.unique hv hp hσ hnp
  exact ⟨fun s => congrFun hs s, fun s => congrFun hk s⟩

lemma eq_or (hq : h.Orbit g q) (hqp : Function.Periodic q P) :
    q = src ∨ q = sink := by
  by_cases he : q 0 = src 0
  · exact Or.inl (hq.ext hn.sourcePole.orbit he)
  right
  apply hq.ext hn.sinkPole.orbit (s := 0)
  apply dist_le_zero.mp
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨T, hT⟩ := hn.forward (hq.rad 0) he ε hε
  obtain ⟨n, ht⟩ := exists_zsmul_span hp.pos hσ 0 0 T
  have hu := hT _ ht
  rw [hq.step, hqp.zsmul, (hn.periodic hv hp hσ).2.zsmul] at hu
  rwa [zero_add]

end NS
end

/-! ## Rates from poles -/

/-- A quantity that can always be halved must take arbitrarily small values. -/
lemma exists_of_half {α : Type*} {p : α → Prop} {r : α → ℝ} (hne : ∃ a, p a)
    (hh : ∀ a, p a → ∃ b, p b ∧ r b ≤ r a / 2) {ε : ℝ} (he : 0 < ε) :
    ∃ a, p a ∧ r a < ε := by
  by_contra! h
  let S := r '' {x | p x}
  have hS : S.Nonempty := Nonempty.image r hne
  have hl : ∀ x ∈ S, ε ≤ x := by rintro _ ⟨x, hx, rfl⟩; exact h x hx
  obtain ⟨_, ⟨x, hx, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hS (lt_add_of_pos_right _ he)
  obtain ⟨y, hy, hxy⟩ := hh x hx
  have hy' : sInf S ≤ r y := csInf_le ⟨_, hl⟩ ⟨y, hy, rfl⟩
  rarith [hr, hy', hxy, h y hy]

lemma NS.decay (hn : h.NS g σ src sink) (hP : 0 < P) (hσ : |σ| = 1)
    (hf : h.Factor g f) (hs : Steady P f)
    (h₁ : DecayAt σ f src) (h₂ : DecayAt σ f sink) : Decay σ f := by
  apply decay_of_pointwise hσ hP hf hs
  intro s x hx
  have h4 : (0:ℝ) < 1 / 4 := by positivity
  by_cases he : x = src s
  · subst x
    obtain ⟨T, hT⟩ := h₁ _ h4
    obtain ⟨h1, ht⟩ := max_le_iff.mp (span_mv hσ s (max 1 T)).ge
    exact ⟨_, h1, (hT _ _ ht).trans_lt (by norm_num)⟩
  obtain ⟨T, hT⟩ := h₂ _ h4
  let D := σ * max 0 T
  obtain ⟨δ, hd, hu⟩ := hs.uniform hP D h4
  obtain ⟨L, hL⟩ := hn.forward hx he _ hd
  let p := fun t => max 1 L ≤ σ * (t-s)
  have hne : ∃ t, p t := ⟨_, (span_mv hσ s _).ge⟩
  suffices ∃ t, p t ∧ f s x t < 1/2 from
    this.imp fun _ ⟨ht, hf⟩ => ⟨(max_le_iff.mp ht).1, hf⟩
  apply exists_of_half hne _ (by positivity)
  intro u hul
  have hspan : max 0 T ≤ σ * (u+D-u) := (span_mv hσ u _).ge
  obtain ⟨hl, hut⟩ := max_le_iff.mp hspan
  refine ⟨u+D, by unfold p at *; rarith [hul, hl], (hf.submul s x _ hx u).trans ?_⟩
  rw [div_eq_mul_one_div]
  apply mul_le_mul_of_nonneg_left _ (hf.nonneg _ _ _ hx)
  rarith [hT _ _ hut, hu u _ _ (rad_step ..) (hn.sinkPole.orbit.rad u)
    (hL u (max_le_iff.mp hul).2)]

lemma dist_sphere {x y : V 3} (hx : rad x = 1) (hy : rad y = 1) : dist x y ≤ 2 := by
  rarith [dist_le_norm_add_norm x y, norm_le_rad x, norm_le_rad y, hx, hy]

lemma DecayAt.pow (hf : DecayAt σ f q) (hn : ∀ s t, 0 ≤ f s (q s) t)
    {i : ℕ} (hi : 0 < i) : DecayAt σ (f ^ i) q := by
  intro ε he
  obtain ⟨T, hT⟩ := hf _ (lt_min zero_lt_one he)
  refine ⟨T, fun s t ht => ?_⟩
  obtain ⟨h1, h2⟩ := le_min_iff.mp (hT s t ht)
  exact (pow_le_of_le_one (hn s t) h1 hi.ne').trans h2

lemma DecayAt.dominate {f' : Score} (hf : DecayAt σ f q)
    {L : ℝ} (hle : ∀ s t, L ≤ σ * (t-s) → f' s (q s) t ≤ f s (q s) t) :
    DecayAt σ f' q := by
  intro ε he
  obtain ⟨T, hT⟩ := hf _ he
  refine ⟨max L T, fun s t ht => ?_⟩
  obtain ⟨hl, ht⟩ := max_le_iff.mp ht
  exact (hle _ _ hl).trans (hT _ _ ht)

variable [RayAPI] {i j : ℕ}

lemma Attractor.grows_a (ha : h.Attractor g σ q) (hv : h.Raw g)
    {C : ℝ} (hC : 0 < C) :
    ∃ T : ℝ, ∀ s t, T ≤ σ * (t-s) → C ≤ h.a g s (q s) t := by
  obtain ⟨T, hT⟩ := ha.decays _ (inv_pos.mpr hC)
  refine ⟨T, fun s t ht => ?_⟩
  have hl := (hv.one_le_ba s (ha.orbit.rad s) t).trans
    (mul_le_mul_of_nonneg_right (hT s t ht) (a_nonneg ..))
  simpa only [mul_one] using (le_inv_mul_iff₀ hC).mp hl

lemma Attractor.lower (ha : h.Attractor g σ q) (hv : h.Raw g) (hi : i ≤ j)
    (hd : DecayAt σ (h.m g * h.a g ^ j) q) :
    DecayAt σ (h.m g * h.a g ^ i) q := by
  obtain ⟨T, hT⟩ := ha.grows_a hv zero_lt_one
  exact hd.dominate fun s t ht =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hT s t ht) hi) (hv.m_pos ..).le

namespace NS

variable (hn : h.NS g σ src sink) (hv : h.Valid g) (hp : h.Periodic g P) (hσ : |σ| = 1)
include hn hv hp hσ

lemma decay_ma
    (hs : DecayAt σ (h.m g * h.a g ^ i) src) (hi : i ≤ j)
    (hk : DecayAt σ (h.m g * h.a g ^ j) sink) :
    Decay σ (h.m g * h.a g ^ i) :=
  hn.decay hp.pos hσ (hv.raw.factor_m.mul (hv.raw.factor_a.pow i))
    ((hv.raw.steady_m hp).mul ((hv.raw.steady_a hp).pow i))
    hs (hn.sinkPole.lower hv.raw hi hk)

lemma strict (hs : DecayAt σ (h.m g) src) (hk : DecayAt σ (h.m g * h.a g ^ j) sink) :
    h.Strict g σ j := by
  intro i hi
  refine hn.decay_ma hv hp hσ ?_ hi hk
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rwa [pow_zero, mul_one]
  exact hs.mul (hn.sourcePole.decayAt_a.pow (fun _ _ => a_nonneg ..) hi)
    fun _ _ => pow_nonneg (a_nonneg ..) i

lemma decay_weight (hf : h.Factor g f) (hs : Steady P f)
    (hd : Decay σ (f * h.a g)) :
    Decay σ (f * h.wRatio g src) := by
  have ho := hn.sourcePole.orbit
  have hk := hn.sinkPole.orbit
  suffices Decay σ (f * (h.a g ⊔ h.wRatio g src)) from
    this.mono fun s _ _ hx => mul_le_mul_of_nonneg_left (le_max_right ..) (hf.nonneg s _ _ hx)
  apply hn.decay hp.pos hσ (hf.mul (hv.raw.factor_a.sup (hv.raw.factor_wRatio ho)))
    (hs.mul (hv.raw.steady_weight hp ho (hn.periodic hv hp hσ).1))
  · refine (hd.at_orbit ho).dominate (L := 0) fun s t _ => ?_
    have hr : h.wRatio g src s (src s) t = 0 := by rw [wRatio, dist_self, zero_div]
    simp only [Pi.mul_apply, Pi.sup_apply, hr, sup_of_le_left (a_nonneg ..), le_refl]
  obtain ⟨δ, hδ, hu⟩ := hn.separate hv hp hσ
  obtain ⟨T, hT⟩ := hn.sinkPole.grows_a hv.raw (by positivity : (0:ℝ) < 2/δ)
  refine (hd.at_orbit hk).dominate (L := T) fun s t ht => ?_
  have hr : h.wRatio g src s (sink s) t ≤ h.a g s (sink s) t := by
    apply le_trans _ (hT s t ht)
    rw [wRatio, hk.step, dist_comm (sink t)]
    exact div_le_div₀ (by norm_num) (dist_sphere (hk.rad s) (ho.rad s)) hδ (hu t).le
  simp only [Pi.mul_apply, Pi.sup_apply, sup_of_le_left hr, le_refl]

lemma pinRates (hj : 2 ≤ j)
    (hs : BoundedAt σ (h.m g) src) (hk : DecayAt σ (h.m g * h.a g ^ j) sink) :
    h.PinRates g σ j src := by
  have hd (i : ℕ) (hi : 0 < i) (hij : i ≤ j) : Decay σ (h.m g * h.a g ^ i) := by
    refine hn.decay_ma hv hp hσ ?_ hij hk
    exact hs.mul (hn.sourcePole.decayAt_a.pow (fun _ _ => a_nonneg ..) hi)
      fun _ _ => pow_nonneg (a_nonneg ..) i
  refine ⟨hn.sourcePole.orbit, hd, ?_, ?_⟩
  · apply hn.decay_weight hv hp hσ hv.raw.factor_m (hv.raw.steady_m hp)
    simpa only [pow_one] using hd 1 (by decide) (by omega)
  · apply hn.decay_weight hv hp hσ (hv.raw.factor_m.mul hv.raw.factor_a)
      ((hv.raw.steady_m hp).mul (hv.raw.steady_a hp))
    simpa only [sq, ← mul_assoc] using hd 2 (by decide) hj

end NS
end Single

lemma near_span {σ A B : ℝ} (hσ : |σ| = 1) {d : Hy ℝ}
    (hd : Ev (σ * d ∈ Icc A B)) :
    ∃ d₀ : ℝ, σ * d₀ ∈ Icc A B ∧ Near (𝓝 d₀) d := by
  have hs (x : ℝ) : σ * (σ * x) = x := by
    simpa only [zero_add, sub_zero] using span_mv hσ 0 x
  obtain ⟨u, hu, hn⟩ := near_of_isCompact isCompact_Icc hd
  refine ⟨σ*u, by rwa [hs], ?_⟩
  simpa only [hs] using! hn.tendsto.const_mul σ

/-- Chain medium blocks to all long blocks. -/
lemma span_long {σ T : ℝ} (hσ : |σ| = 1) (hT : 0 < T) {p : ℝ → ℝ → Prop}
    (hb : ∀ s t, σ * (t-s) ∈ Icc T (2*T) → p s t)
    (ht : ∀ s u t, p s u → p u t → p s t) :
    ∀ s t, T ≤ σ * (t-s) → p s t := by
  refine fun s t hl =>
    span_induction hT (fun s t => T ≤ σ * (t-s) → p s t) ?_ s t (hT.le.trans hl) hl
  intro s t _ ih hl
  by_cases hs : σ * (t-s) ≤ 2*T
  · exact hb s t ⟨hl, hs⟩
  let u := s + σ * T
  have hu : σ * (u-s) = T := span_mv hσ ..
  have hut : T ≤ σ * (t-u) := by rarith [hu, not_le.mp hs]
  exact ht s u t (hb _ _ ⟨hu.ge, by rarith [hu, hT]⟩)
    (ih u t (hT.le.trans hut) (by rarith [hu]) hut)

/-! ## Gates near attracting poles -/

namespace Gates

abbrev Path := ℝ → V 3

def Ball (q : Path) (r s : ℝ) : Set (V 3) :=
  {x | rad x = 1 ∧ dist x (angle (q s)) ≤ r}

section Fixed

variable {g : Met} {h : Sheet} {σ r T : ℝ} {q : Path}

structure Hit (g : Met) (h : Sheet) (q : Path) (r c s t : ℝ) : Prop where
  send : MapsTo (fun x => h.step g s x t) (Ball q r s) (Ball q r t)
  bound {x} : x ∈ Ball q r s → h.b g s x t ≤ c
  contract {x y} : x ∈ Ball q r s → y ∈ Ball q r s →
    dist (h.step g s x t) (h.step g s y t) ≤ c * dist x y

structure Gate (g : Met) (h : Sheet) (q : Path) (σ r T : ℝ) : Prop where
  raw : h.Raw g
  sign : |σ| = 1
  r_pos : 0 < r
  pos : 0 < T
  hit {s t} : σ * (t-s) ∈ Icc T (2*T) → Hit g h q r (1/2) s t

variable [RayAPI]

lemma Hit.trans {a b c s u t : ℝ}
    (ha : Hit g h q r a s u) (hb : Hit g h q r b u t)
    (hv : h.Raw g) (hc : a*b ≤ c) :
    Hit g h q r c s t := by
  constructor
  · intro x hx
    simpa only [hv.step_comp] using hb.send (ha.send hx)
  · intro x hx
    apply (hv.factor_b.submul s _ _ hx.1 u).trans
    exact (mul_le_mul (ha.bound hx) (hb.bound (ha.send hx))
      (b_nonneg ..) ((b_nonneg ..).trans (ha.bound hx))).trans hc
  · intro x y hx hy
    have h₁ := hb.contract (ha.send hx) (ha.send hy)
    rw [hv.step_comp, hv.step_comp] at h₁
    apply h₁.trans
    apply (mul_le_mul_of_nonneg_left (ha.contract hx hy)
      ((b_nonneg ..).trans (hb.bound (ha.send hx)))).trans
    rw [← mul_assoc, mul_comm b]
    exact mul_le_mul_of_nonneg_right hc dist_nonneg

variable {p : Path}

/-- An orbit through the balls. -/
structure Inside (g : Met) (h : Sheet) (q : Path) (r : ℝ) (p : Path) : Prop where
  orbit : h.Orbit g p
  mem (s) : p s ∈ Ball q r s

namespace Gate

variable (hg : Gate g h q σ r T)
include hg

omit [RayAPI] in
lemma center (s : ℝ) : angle (q s) ∈ Ball q r s :=
  ⟨rad_angle _, by rw [dist_self]; exact hg.r_pos.le⟩

lemma long : ∀ s t, T ≤ σ * (t-s) → Hit g h q r (1/2) s t :=
  span_long hg.sign hg.pos (fun _ _ => hg.hit)
    fun _ _ _ h₁ h₂ => h₁.trans h₂ hg.raw (by norm_num)

lemma shrinks {ε : ℝ} (he : 0 < ε) :
    ∃ c : ℝ, (∃ L, ∀ s t, L ≤ σ * (t-s) → Hit g h q r c s t) ∧ c < ε := by
  refine exists_of_half (r := id) ⟨_, T, hg.long⟩ ?_ he
  rintro c ⟨L, hL⟩
  refine ⟨c/2, ⟨T+L, fun s t ht => ?_⟩, le_rfl⟩
  let u := s + σ * T
  have hl : σ * (u-s) = T := span_mv hg.sign ..
  exact (hg.long s u hl.ge).trans (hL u t (by rarith [ht, hl])) hg.raw (by rarith)

lemma attracts (hp : Inside g h q r p) : h.Attractor g σ p where
  orbit := hp.orbit
  decays := by
    intro ε he
    obtain ⟨c, ⟨L, hL⟩, hc⟩ := hg.shrinks he
    exact ⟨L, fun s t ht => ((hL s t ht).bound (hp.mem s)).trans hc.le⟩

lemma diameter {ε : ℝ} (he : 0 < ε) :
    ∃ L, ∀ s t, L ≤ σ * (t-s) → ∀ x ∈ Ball q r s, ∀ y ∈ Ball q r s,
      dist (h.step g s x t) (h.step g s y t) ≤ ε := by
  obtain ⟨c, ⟨L, hL⟩, hc⟩ := hg.shrinks (half_pos he)
  refine ⟨L, fun s t ht x hx y hy => ((hL s t ht).contract hx hy).trans ?_⟩
  exact (mul_le_mul hc.le (dist_sphere hx.1 hy.1)
    dist_nonneg (half_pos he).le).trans (by rarith)

lemma unique {p' : Path} (hp : Inside g h q r p) (hp' : Inside g h q r p') : p = p' := by
  funext t
  apply dist_le_zero.mp
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨L, hL⟩ := hg.diameter he
  let s := t + σ * (-L)
  have hl : σ * (s-t) = -L := span_mv hg.sign ..
  have h := hL s t (by rarith [hl]) _ (hp.mem s) _ (hp'.mem s)
  rwa [hp.orbit.step, hp'.orbit.step, ← zero_add ε] at h

/-- Pull back from the distant past. No periodicity needed. -/
lemma orbit : ∃ p, Inside g h q r p := by
  let s : Hy ℝ := 0 + σ * (-(UIdx.index : ℝ))
  have hfar (t : ℝ) : Ev (T ≤ σ * (t-s)) := by
    obtain ⟨n, hn⟩ := exists_nat_gt (T - σ*t)
    refine (ev_index n).mono fun hn' => ?_
    have hl : σ * (s-0) = -(UIdx.index : ℝ) := span_mv hg.sign ..
    rarith [hl, hn.trans_le (Nat.cast_le.mpr hn')]
  let x : Hy (V 3) := h.step g s (angle (q s)) 0
  obtain ⟨x₀, hx₀, hx⟩ := near_angle (x := x) (Ev.of_forall fun {_} => rad_step ..)
  refine ⟨_, hg.raw.orbit_step 0 x₀, fun t => ⟨rad_step .., ?_⟩⟩
  have hnear : Near (𝓝 (h.step g 0 x₀ t)) (h.step g 0 x t) :=
    (hg.raw.diff_step 0 hx₀ t).continuousAt.tendsto.comp hx.tendsto
  apply le_of_tendsto (hnear.tendsto.dist tendsto_const_nhds)
  refine (hfar t).mono fun ht => ?_
  dsimp only [x]
  rw [hg.raw.step_comp]
  exact ((hg.long s t ht).send (hg.center s)).2

lemma exit (hp : Inside g h q r p)
    {s : ℝ} {x : V 3} (hx : rad x = 1) (hne : x ≠ p s) :
    ∃ t, h.step g s x t ∉ Ball q r t := by
  by_contra! ha
  have he := congrFun (hg.unique ⟨hg.raw.orbit_step s x, ha⟩ hp) s
  rw [hg.raw.step_self, angle_eq hx] at he
  exact hne he

lemma basin (hp : Inside g h q r p)
    {s u : ℝ} {x : V 3} (hx : h.step g s x u ∈ Ball q r u) :
    h.Basin g σ p s x := by
  intro ε he
  obtain ⟨L, hL⟩ := hg.diameter he
  refine ⟨L + σ * (u-s), fun t ht => ?_⟩
  simpa only [hg.raw.step_comp, hp.orbit.step] using
    hL u t (by rarith [ht]) _ hx _ (hp.mem u)

lemma basins (hp : Inside g h q r p) {p' q' : Path} {σ' r' T' : ℝ}
    (hg' : Gate g h q' σ' r' T') (hp' : Inside g h q' r' p')
    (hh : ∀ s x, rad x = 1 → x ∉ Ball q' r' s → ∃ u, h.step g s x u ∈ Ball q r u) :
    ∀ ⦃s x⦄, rad x = 1 → x ≠ p' s → h.Basin g σ p s x := by
  intro s x hx hne
  obtain ⟨t, ht⟩ := hg'.exit hp' hx hne
  obtain ⟨u, hu⟩ := hh t _ (rad_step ..) ht
  rw [hg.raw.step_comp] at hu
  exact hg.basin hp hu

end Gate
end Fixed

/-! ## Uniform gates for the family -/

structure Center (g : Hy Met) (h : Hy Sheet) (q : Hy Path) (σ : ℝ)
    (τ : Hy ℝ) (G : Met) (H : Sheet) (Q : Path) : Prop extends StepTracks g h τ G H where
  attracts : H.Attractor G σ Q
  follows : Follows q τ Q

variable {g : Hy Met} {h : Hy Sheet} {q : Hy Path} {σ : ℝ}
  {τ : Hy ℝ} {G : Met} {H : Sheet} {Q : Path}

lemma angle_near {x₀ : V 3} {x : Hy (V 3)} (hx₀ : rad x₀ = 1) (hx : Near (𝓝 x₀) x) :
    Near (𝓝 x₀) (angle x) := by
  have hn := rad_pos_iff.mp (hx₀.symm ▸ zero_lt_one)
  have ha := (contDiffAt_angle (k := 1) hn).continuousAt.tendsto.comp hx.tendsto
  rwa [angle_eq hx₀] at ha

lemma Center.start (hc : Center g h q σ τ G H Q) :
    Near (𝓝 (Q 0)) (angle (q τ)) :=
  angle_near (hc.attracts.orbit.rad 0) hc.follows.center

structure Family (g : Hy Met) (h : Hy Sheet) (q : Hy Path) (σ : ℝ) : Prop where
  sign : |σ| = 1
  center (τ : Hy ℝ) : ∃ G H Q, Center g h q σ τ G H Q

def small (g : Hy Met) (h : Hy Sheet) (q : Hy Path) (σ T : ℝ) : Prop :=
  ∀ {τ : Hy ℝ} {G H Q}, Center g h q σ τ G H Q →
    ∀ s t, T ≤ σ * (t-s) → H.b G s (Q s) t < 1/2

namespace Family
variable (hf : Family g h q σ)
include hf

lemma raw : Ev (h.Raw g) :=
  let ⟨_, _, _, hc⟩ := hf.center 0
  hc.raw

/-- Across centers there is one common time achieving contraction.
The internal proxy evaluates b at the locator (not necessarily an orbit). -/
lemma uniform [RayAPI] : ∃ T, 0 < T ∧ small g h q σ T := by
  let f : Hy (DC.Fn Unit) := fun s _ t => h.b g s (angle (q s)) t
  have h4 : (0:ℝ) < 1/4 := by positivity
  have h42 : (1:ℝ)/4 < 1/2 := by norm_num
  have hh : DC.Check (fun _ _ => True) f σ := by
    refine DC.check_of_limit fun s _ _ => ?_
    obtain ⟨G, H, Q, hc⟩ := hf.center s
    refine ⟨H.b G 0 (Q 0), ?_, ?_⟩
    · obtain ⟨T, ht⟩ := hc.attracts.decays _ h4
      obtain ⟨h1,h2⟩ := max_le_iff.mp (span_mv hf.sign 0 (max 1 T)).ge
      exact ⟨_, by rwa [sub_zero] at h1, (ht _ _ h2).trans_lt h42⟩
    · exact hc.toStepTracks.matches_b.start (hc.attracts.orbit.rad 0) hc.start
        (Ev.of_forall fun {_} => rad_angle _)
  obtain ⟨_, _, hl, hm, hcert⟩ := hh.cert
  obtain ⟨T, hT, hu⟩ := DC.tail_uniform (X := Unit) hf.sign hl hm.le h4
  refine ⟨T, hT, fun {τ G H Q} hc s t ht => ?_⟩
  let F : DC.Fn Unit := fun s _ t => H.b G s (Q s) t
  have hor := hc.attracts.orbit
  have hchains : DC.Chains (fun _ _ => True) F := by
    refine ⟨fun _ _ _ _ => b_nonneg .., fun a _ b _ u =>
      ⟨(), trivial, hc.raw₀.factor_b.at_submul hor a b u⟩⟩
  refine (hu ?_ hchains s () t trivial ht).trans_lt h42
  refine DC.cert_of_proxy hf.sign hcert τ (fun a _ b _ u hn => ?_)
  have hn' := hc.follows a a tendsto_const_nhds
  exact hc.toStepTracks.matches_b (hor.rad a) tendsto_const_nhds
    (angle_near (hor.rad a) hn') (Ev.of_forall fun {_} => rad_angle _) hn

variable {T : ℝ}

lemma contracts (hs : small g h q σ T) :
    ∃ R : ℝ, 0 < R ∧
      Ev (∀ s t, σ * (t-s) ∈ Icc T (2*T) →
        ∀ x ∈ Ball q R s, ∀ y ∈ Ball q R s,
          h.b g s x t ≤ 1/2 ∧
          dist (h.step g s x t) (h.step g s y t) ≤ 1/2 * dist x y) := by
  apply underspill (eventually_mem_nhdsWithin (s := Ioi 0) (a := (0:ℝ)))
  intro r hr
  refine ev_forall.mpr fun s => ev_forall.mpr fun t => ev_imp.mpr fun ht =>
    ev_forall.mpr fun x => ev_imp.mpr fun hx =>
     ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
  obtain ⟨G, H, Q, hc⟩ := hf.center s
  obtain ⟨d, hd, hn⟩ := near_span hf.sign ht
  have hr' := hr.tendsto.mono_right nhdsWithin_le_nhds
  have near {z : Hy (V 3)} (hz : Ev (z ∈ Ball q r s)) : Near (𝓝 (Q 0)) z :=
    near_of_dist_le hc.start hr' (hz.mono fun hz => by rw [dist_comm]; exact hz.2)
  have hq := hc.attracts.orbit.rad 0
  have hb := hs hc 0 d (by simpa only [sub_zero] using hd.1)
  have he := (hc.toStepTracks.matches_b.start hq (near hx)
    (hx.mono fun hx => hx.1) d _ hn).ev (ge_mem_nhds hb)
  have he' := hc.toStepTracks.ev_secant hq (s := 0) tendsto_const_nhds
    (near hx) (near hy) hn hb
  simpa only [zero_add, sub_add_cancel] using he.and he'

lemma error (T : ℝ) {ε : ℝ} (he : 0 < ε) :
    Ev (∀ s t, σ * (t-s) ∈ Icc T (2*T) →
      dist (h.step g s (angle (q s)) t) (angle (q t)) ≤ ε) := by
  refine ev_forall.mpr fun s => ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
  obtain ⟨G, H, Q, hc⟩ := hf.center s
  obtain ⟨d, _, hn⟩ := near_span hf.sign ht
  have ho := hc.attracts.orbit
  have h₁ := hc.toStepTracks.near_step (ho.rad 0) (s := 0)
    tendsto_const_nhds hc.start hn
  have h₂ := angle_near (ho.rad d) (hc.follows _ _ hn)
  simp only [zero_add, sub_add_cancel, ho.step] at h₁ h₂
  exact (h₁.tendsto.dist h₂.tendsto).eventually
    (eventually_le_nhds (by rwa [dist_self]))

lemma gates [RayAPI] :
    ∃ T R : ℝ, 0 < R ∧ ∀ r : ℝ, 0 < r → r ≤ R → Ev (Gate g h q σ r T) := by
  obtain ⟨T, hT, hs⟩ := hf.uniform
  obtain ⟨R, hR, hh⟩ := hf.contracts hs
  refine ⟨T, R, hR, fun r hr hr' => ?_⟩
  filter_upwards [hf.raw, hh, hf.error T (half_pos hr)] with i hv hh he
  refine ⟨hv, hf.sign, hr, hT, fun {s t} ht => ?_⟩
  specialize hh s t ht
  have hi : Ball q r s ⊆ Ball q R s := fun _ hx => ⟨hx.1, hx.2.trans hr'⟩
  refine ⟨?_, fun hx => (hh _ (hi hx) _ (hi hx)).1,
    fun hx hy => (hh _ (hi hx) _ (hi hy)).2⟩
  intro x hx
  have hc : angle (q s) ∈ Ball q R s :=
    ⟨rad_angle _, by rw [dist_self]; exact hR.le⟩
  refine ⟨rad_step .., (dist_triangle _ (h.step g s (angle (q s)) t) _).trans ?_⟩
  rarith [(hh _ (hi hx) _ hc).2, he s t ht, hx.2]

lemma close {x : Hy (V 3)} {R : ℝ} (hR : 0 < R)
    (hx : ∀ r : ℝ, 0 < r → r ≤ R → Ev (x ∈ Ball q r τ)) :
    Near (𝓝 (0:ℝ)) (dist x (q τ)) := by
  obtain ⟨G, H, Q, hc⟩ := hf.center τ
  have hx' : Near (𝓝 (Q 0)) x := by
    apply hc.start.tendsto.congr_dist
    apply Metric.tendsto_nhds.mpr
    intro ε he
    refine (hx _ (lt_min hR (half_pos he)) (min_le_left ..)).mono fun hx => ?_
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm]
    exact ((le_min_iff.mp hx.2).2).trans_lt (half_lt_self he)
  simpa only [dist_self] using! hx'.tendsto.dist hc.follows.center.tendsto

lemma pole [RayAPI] :
    ∃ (p : Hy Path) (R T : ℝ), AngularClose p q ∧ 0 < R ∧
      Ev (Gate g h q σ R T) ∧ Ev (Inside g h q R p) := by
  obtain ⟨T, R, hR, hh⟩ := hf.gates
  have hg := hh R hR le_rfl
  have : Ev (∃ p, Inside g h q R p) := hg.mono fun hg => hg.orbit
  obtain ⟨p, hp⟩ := ev_exists.mp this
  refine ⟨p, R, T, fun s => hf.close hR (fun r hr hr' => ?_), hR, hg, hp⟩
  filter_upwards [hg, hh r hr hr', hp] with i hg gi pi
  obtain ⟨y, hy⟩ := gi.orbit
  have he := hg.unique pi ⟨hy.orbit, fun t => ⟨(hy.mem t).1, (hy.mem t).2.trans hr'⟩⟩
  rw [he]
  exact hy.mem s

end Family
end Gates

/-! ## North-south families -/

open Gates

lemma AngularClose.follows {τ : Hy ℝ} {q q' : Hy Path} {Q : Path}
    (ha : AngularClose q' q) (hf : Follows q τ Q) : Follows q' τ Q := by
  intro s₀ s hs
  apply (hf _ _ hs).tendsto.congr_dist
  exact (ha (s+τ)).tendsto.congr (fun _ => dist_comm ..)

/-- North-south comparison with approximate pole locators.
Only step comparisons needed; see also `TracksWindow.stepTracks`. -/
structure NSFamily (g : Hy Met) (h : Hy Sheet) (σ : ℝ) (src sink : Hy Path) : Prop where
  sign : |σ| = 1
  center (τ : Hy ℝ) : ∃ G H S K, StepTracks g h τ G H ∧ H.NS G σ S K ∧
    Follows src τ S ∧ Follows sink τ K

namespace NSFamily

variable {g : Hy Met} {h : Hy Sheet} {σ : ℝ} {src sink : Hy Path}
  (hf : NSFamily g h σ src sink)
include hf

lemma neg : NSFamily g h (-σ) sink src where
  sign := by rw [abs_neg, hf.sign]
  center τ :=
    let ⟨G, H, S, K, ht, hn, hs, hk⟩ := hf.center τ
    ⟨G, H, K, S, ht, hn.neg, hk, hs⟩

lemma sinkFamily : Family g h sink σ where
  sign := hf.sign
  center τ :=
    let ⟨_, _, _, _, ht, hn, _, hk⟩ := hf.center τ
    ⟨_, _, _, ht, hn.sinkPole, hk⟩

lemma enters {r : ℝ} (hr : 0 < r) (s : Hy ℝ) (x : Hy (V 3)) (hx : Ev (rad x = 1))
    (hne : ¬ Near (𝓝 (0:ℝ)) (dist x (src s))) :
    ∃ d : ℝ, Ev (h.step g s x (d+s) ∈ Ball sink r (d+s)) := by
  obtain ⟨G, H, S, K, ht, hn, hs, hk⟩ := hf.center s
  obtain ⟨x₀, hx₀, hx'⟩ := near_angle hx
  have hne' : x₀ ≠ S 0 := by
    rintro rfl
    exact hne (by simpa only [dist_self] using! hx'.tendsto.dist hs.center.tendsto)
  obtain ⟨T, hT⟩ := hn.forward hx₀ hne' _ (half_pos hr)
  let d := 0 + σ*T
  have hl := (hT d (span_mv hf.sign ..).ge).trans_lt (half_lt_self hr)
  have h₁ := ht.near_step hx₀ (s := 0) (t := d)
    tendsto_const_nhds hx' tendsto_const_nhds
  simp only [zero_add] at h₁
  have h₂ := angle_near (hn.sinkPole.orbit.rad d) (hk _ d tendsto_const_nhds)
  refine ⟨d, ?_⟩
  filter_upwards [(h₁.tendsto.dist h₂.tendsto).eventually (eventually_le_nhds hl)]
    with i hi using ⟨rad_step .., hi⟩

lemma hits {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    Ev (∀ s x, rad x = 1 → x ∉ Ball src R s → ∃ u, h.step g s x u ∈ Ball sink r u) := by
  refine ev_forall.mpr fun s => ev_forall.mpr fun x =>
    ev_imp.mpr fun hx => ev_imp.mpr fun hb => ?_
  have hne : ¬ Near (𝓝 (0:ℝ)) (dist x (src s)) := by
    intro hc
    obtain ⟨_, _, S, hS⟩ := hf.neg.sinkFamily.center s
    have hx' : Near (𝓝 (S 0)) x := hS.follows.center.tendsto.congr_dist
      (hc.tendsto.congr fun _ => dist_comm ..)
    have hl : dist (S 0) (S 0) < R := by rwa [dist_self]
    have he : Ev (dist x (angle (src s)) ≤ R) :=
      (hx'.tendsto.dist hS.start.tendsto).eventually (eventually_le_nhds hl)
    obtain ⟨i, hb, hx, he⟩ := (hb.and (hx.and he)).exists_point
    exact hb ⟨hx, he⟩
  obtain ⟨_, he⟩ := hf.enters hr s x hx hne
  exact he.mono fun he => ⟨_, he⟩

lemma ne {q p : Hy Path} (hq : AngularClose q src) (hp : AngularClose p sink) :
    Ev (∀ s, q s ≠ p s) := by
  refine ev_forall.mpr fun s => ?_
  obtain ⟨_, _, _, _, _, hn, hs, hk⟩ := hf.center s
  filter_upwards [((hq.follows hs).center.tendsto.dist (hp.follows hk).center.tendsto).eventually
    (eventually_gt_nhds (dist_pos.mpr (hn.ne 0)))] with _ h using dist_pos.mp h

variable [RayAPI]

/-- A macroscopic sector off the source goes into the halo of the sink
in any unlimited positive time. -/
lemma unlimited {s t : Hy ℝ} {x : Hy (V 3)}
    (ht : Near atTop (σ * (t-s))) (hx : Ev (rad x = 1))
    (hne : ¬ Near (𝓝 (0:ℝ)) (dist x (src s))) :
    Near (𝓝 (0:ℝ)) (dist (h.step g s x t) (sink t)) := by
  obtain ⟨T, R, hR, hh⟩ := hf.sinkFamily.gates
  refine hf.sinkFamily.close hR (fun r hr hr' => ?_)
  obtain ⟨d, he⟩ := hf.enters hr s x hx hne
  filter_upwards [hh r hr hr', he, near_atTop.mp ht (T+σ*d)] with i hg he hl
  simpa only [hg.raw.step_comp] using (hg.long (d+s) t (by rarith [hl])).send he

lemma transfer :
    ∃ q p : Hy Gates.Path, AngularClose q src ∧ AngularClose p sink ∧ Ev (h.NS g σ q p) := by
  obtain ⟨q, _, _, hq, hs, hgq, hiq⟩ := hf.neg.sinkFamily.pole
  obtain ⟨p, _, _, hp, hk, hgp, hip⟩ := hf.sinkFamily.pole
  refine ⟨q, p, hq, hp, ?_⟩
  filter_upwards [hgq, hiq, hgp, hip, hf.ne hq hp, hf.hits hs hk, hf.neg.hits hk hs]
    with _ gq iq gp ip hn hf hb
  exact ⟨gq.attracts iq, gp.attracts ip, hn, gq.basins iq gp ip hb, gp.basins ip gq iq hf⟩

end NSFamily

theorem makeDynamics [RayAPI] : DynamicsAPI := by
  constructor
  intro σ g _ h P src sink hσ hv hp _ _ hm
  have hf : NSFamily g h σ src sink := by
    refine ⟨hσ, fun τ => ?_⟩
    obtain ⟨_, _, _, _, _, hw, ht, hn, hs, hk⟩ := hm τ
    exact ⟨_, _, _, _, TracksWindow.stepTracks
      ⟨hw, hv.mono (fun hv => hv.raw), ht⟩, hn, hs, hk⟩
  obtain ⟨q, p, hq, hk, hn⟩ := hf.transfer
  have he : Ev (Function.Periodic q P ∧ Function.Periodic p P) := by
    filter_upwards [hn, hv, hp] with _ hn hv hp using hn.periodic hv hp hσ
  exact ⟨q, p, hq, hk, he.left, he.right, hn⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Sheet.makeDynamics

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet
