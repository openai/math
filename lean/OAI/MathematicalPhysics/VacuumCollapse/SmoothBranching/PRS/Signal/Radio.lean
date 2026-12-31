module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Sweep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Arc

/-!
# Composing kernels

Pass from the slab estimates and limiting geometry back to the physical
kernel. In particular obtain a canonical central value without needing a
canonical continuation of a self kernel to negative delays.

Work with `Equipped` radio data (providing
superposition at the required aperture). Obtain kernels (`Receipt`)
from slab readings under a covariance bridge:
* `heard`: pull back slab kernel along a parameter map `cut`, allowing an
  overall factor `c`; only need the bridge on the active side.
* `amplified`, `sibling`: for the tap alone we can bridge on the
  angle subspace.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Bichar EAlg Stab.Port Ultra Filter Set MeasureTheory
open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

open Stab.Port.Control

/-- Ingredients of a kernel. `W` is indexed by sender label. -/
structure Radio where
  g : Met
  P : Forecast
  a : Node
  b : Node
  χ : ℝ → ℝ
  F : Fan
  W : Desk → Fan.Tester
  D : Set (V 4)

abbrev Leads := Desk × Desk

namespace Radio
open scoped Ultra.Grow

section

variable (r : Radio)

def probes (z : Leads) (v : ℝ) : Prop := r.F.Probe (r.W z.2) (desk.symm z.1) v

def controlled (z : Leads) (v : ℝ) : Prop := r.F.Bounded (r.W z.2) (desk.symm z.1) v

def value (z : Leads) : ℝ := Classical.epsilon (r.probes z)

def advance (p : Pair) (t : ℝ) : Leads := ((t, p.1), (0, p.2))

/-- At equal center times (self case), take a one-sided limit of the
read-off, to define a canonical angular value. -/
def tap : ℝ :=
  if r.b.time < r.a.time then 0
  else if r.a.time < r.b.time then DD r.value
  else quad (fun p ↦ limUnder (𝓝[>] 0) (r.value ∘ advance p))

def band (p : ℝ) : Set (V 3) := Metric.ball 0 p

def active (reflex : Bool) (z : Leads) : Prop := reflex = true → z.2.1 < z.1.1

def Kernel (j : ℕ) (reflex : Bool) (p C : ℝ) : Prop :=
  ∃ K, Sends r.g r.P r.a r.b reflex r.χ p K ∧ DD K = r.tap ∧ ∀ x, jnorm j K x ≤ C

structure SetUp (p : ℝ) : Prop where
  pos : 0 < p
  physical : r.F.Physical r.g r.b r.χ p
  window : r.F.InWindow r.D (band p)
  answers : Fan.Answers r.g r.P r.a p r.W r.D
  linear : ∀ m ∈ Metric.ball 0 p, Fan.Linear (r.W m)

variable {r} {p : ℝ}

namespace SetUp
variable (h : r.SetUp p)
include h

lemma good : r.F.Good (band p) := h.physical.good

lemma smaller {p' : ℝ} (hp : 0 < p') (he : p' ≤ p) : r.SetUp p' := by
  have hb : band p' ⊆ band p := Metric.ball_subset_ball he
  have hd : Metric.ball (0 : Desk) p' ⊆ Metric.ball 0 p := Metric.ball_subset_ball he
  have g : r.F.Good (band p') :=
    ⟨h.good.ramp_lt, fun l hl ↦ h.good.before_stop l (hb hl),
      fun l hl ↦ h.good.cd_stop l (hb hl),
      fun y hy ↦ h.good.cd_x y (hb hy), fun y hy ↦ h.good.cd_amp y (hb hy),
      fun y hy ↦ h.good.det y (hb hy)⟩
  exact ⟨hp, { h.physical with good := g, collar := fun l k hl ↦ h.physical.collar l k (hd hl) },
    fun y hy ↦ h.window y (hb hy), fun hs hz ↦ h.answers hs (hz.trans hd),
    fun m hm ↦ h.linear m (hd hm)⟩

lemma band_mem : ∀ᶠ z in 𝓝 (0 : Leads), desk.symm z.1 ∈ band p := by
  exact (desk.symm.continuous.comp continuous_fst).continuousAt.eventually
    (by simpa using! Metric.ball_mem_nhds (0 : V 3) h.pos)

variable [Fan.API]

lemma eq : ∀ᶠ z in 𝓝 (0 : Leads), ∀ v, r.probes z v → r.value z = v := by
  filter_upwards [h.band_mem] with z hz v hv
  have he : r.probes z (r.value z) :=
    Classical.epsilon_spec (show ∃ w, r.probes z w from ⟨v, hv⟩)
  exact Fan.API.probe_unique h.good Metric.isOpen_ball hz he hv

omit h [Fan.API] in
lemma angle : Tendsto angular (𝓝 0) (𝓝 (0 : Leads)) :=
  (tendsto_const_nhds.prodMk_nhds continuousAt_fst).prodMk_nhds
    (tendsto_const_nhds.prodMk_nhds continuousAt_snd)

lemma strict (hlt : r.a.time < r.b.time) {k : Pair → ℝ}
    (hk : ∀ᶠ p in 𝓝 0, r.probes (angular p) (k p)) :
    r.tap = quad k := by
  rw [tap, ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt, DD_eq]
  apply quad_congr
  filter_upwards [hk, angle.eventually h.eq] with p hp he using he _ hp

lemma extension (heq : r.a.time = r.b.time) {K : Leads → ℝ}
    (hK : Continuous K)
    (hk : ∀ᶠ z in 𝓝 (0 : Leads), active true z → r.probes z (K z)) :
    r.tap = DD K := by
  rw [tap, heq, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), DD_eq]
  apply quad_congr
  filter_upwards [angle.eventually (hk.and h.eq).eventually_nhds] with p hp
  have hd : Tendsto (advance p) (𝓝[>] 0) (𝓝 (angular p)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    exact (tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds tendsto_const_nhds
  apply Tendsto.limUnder_eq
  refine (hK.continuousAt.tendsto.comp hd).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hd.eventually hp] with t ht he
  exact (he.2 _ (he.1 (fun _ ↦ ht))).symm

end SetUp

lemma controlled_mono {z C D} (h : r.controlled z C) (he : C ≤ D) :
    r.controlled z D := fun δ hδ ↦
  let ⟨v, hv, hc⟩ := h δ hδ
  ⟨v, hv, hc.trans he⟩

open Classical in
lemma SetUp.launch [Fan.API] (h : r.SetUp p) {j : ℕ} {reflex : Bool}
    (horder : if reflex then r.a.time = r.b.time else r.a.time < r.b.time)
    {K : Leads → ℝ} (hK : ContDiff ℝ ∞ K) (hs : tsupport K ⊆ Metric.closedBall 0 1)
    {C C₀ : ℝ} (hc : ∀ z, jnorm j K z ≤ C)
    (hp : ∀ z ∈ Metric.ball (0 : Leads) p, r.controlled z C₀ ∧
      r.probes z (if active reflex z then K z else 0)) :
    r.Kernel j reflex p C := by
  have hk : ∀ᶠ z in 𝓝 (0 : Leads), active reflex z → r.probes z (K z) := by
    filter_upwards [Metric.ball_mem_nhds _ h.pos] with z hz ha
    simpa only [ite_eq_left ha] using (hp z hz).2
  have he : r.tap = DD K := by
    cases reflex <;> simp only [Bool.false_eq_true, ↓reduceIte] at horder
    · rw [DD_eq]
      refine h.strict horder ?_
      filter_upwards [SetUp.angle.eventually hk] with p he using he (by simp [active])
    · exact h.extension horder hK.continuous hk
  refine ⟨K, Fan.API.sends (C := C₀) hK hs h.physical h.window h.answers h.linear
    (fun l hl m hm ↦ ?_), he.symm, hc⟩
  have hz : (l, m) ∈ Metric.ball (0 : Leads) p := (show max (dist l 0) (dist m 0) < p from max_lt hl hm)
  refine ⟨(hp _ hz).1, ?_⟩
  have := (hp _ hz).2
  simp only [probes, desk_symm, active] at this
  cases reflex <;> simpa [ite_not, ← not_le] using this

lemma SetUp.late [Fan.API] (h : r.SetUp p) (j : ℕ)
    (hlt : r.b.time < r.a.time)
    (hp : ∀ z ∈ Metric.ball (0 : Leads) p, r.controlled z 0 ∧ r.probes z 0) :
    r.Kernel j false p 1 := by
  refine ⟨0, Fan.API.sends (C := 0) contDiff_const (by simp) h.physical h.window
    h.answers h.linear (fun l hl m hm ↦ ?_), ?_, fun _ ↦ by simp [jnorm_zero_fun]⟩
  · have hz : (l, m) ∈ Metric.ball (0 : Leads) p := (show max (dist l 0) (dist m 0) < p from max_lt hl hm)
    simp only [Pi.zero_apply, ite_self]
    exact hp _ hz
  · rw [tap, ite_eq_left hlt, DD_eq]
    change quad (fun _ ↦ 0) = 0
    rw [quad_eq contDiffAt_const]; simp

end

def Equipped (r : Hy Radio) : Prop :=
  ∃ p : ℝ, 0 < p ∧ Ev (r.SetUp p)

def Silent (r : Radio) (z : Leads) : Prop :=
  r.controlled z 0 ∧ r.probes z 0

def SignalAt (r : Radio) (z : Leads) (v c : ℝ) : Prop :=
  r.controlled z c ∧ r.probes z v

def Receipt (r : Hy Radio) (j : ℕ) (reflex : Bool) (c : Hy ℝ) : Prop :=
  r.tap ≲ c ∧ ∃ p C : ℝ, 0 < p ∧ 0 < C ∧ Ev (r.Kernel j reflex p (c*C))

private lemma quad_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : E → ℝ} (L : Pair →L[ℝ] E) (h : ContDiffAt ℝ ∞ K 0) :
    |quad (K ∘ L)| ≤ jnorm 4 K 0 * ∏ i, ‖L (beams i)‖ := by
  have hc : ContDiffAt ℝ 4 K (L 0) := by rw [map_zero]; exact h.of_le (by decide)
  rw [quad_eq (hc.comp _ L.contDiff.contDiffAt)]
  erw [iteratedFDeriv_comp_clm L hc, map_zero, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact ((iteratedFDeriv ℝ 4 K 0).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (iteratedFDeriv_le_jnorm le_rfl) (by positivity))

private def ang : Pair →L[ℝ] Leads :=
  let L : V 2 →L[ℝ] Desk := .inr ℝ _ _
  (L.comp (.fst ℝ _ _)).prod (L.comp (.snd ℝ _ _))

variable {r : Hy Radio} {j k : ℕ} {reflex : Bool} {c : Hy ℝ}

lemma receipt (hj : j ≤ k) (hk : 4 ≤ k) {p C : ℝ} (hp : 0 < p) (hC : 0 < C)
    (h : Ev (r.Kernel k reflex p (c*C))) :
    Receipt r j reflex c := by
  refine ⟨?_, p, C, hp, hC, ?_⟩
  · let B := ∏ i, ‖ang (beams i)‖
    have hb : 0 ≤ B := by unfold B; positivity
    calc
      _ ≲ c*C*B := by
        refine Bound.of_abs_le (h.mono ?_)
        rintro _ ⟨K, hK, he, hj⟩
        rw [← he, DD_eq]
        refine (quad_le ang hK.smooth.contDiffAt).trans ?_
        exact (mul_le_mul_of_nonneg_right ((jnorm_mono hk).trans (hj 0)) hb).trans (le_abs_self _)
      _ ≲ c := by ugrow []
  · refine h.mono ?_
    rintro _ ⟨K, hK, he, hb⟩
    exact ⟨K, hK, he, fun z ↦ (jnorm_mono hj).trans (hb z)⟩

lemma Equipped.patch (h : Equipped r) {φ : Hy (Leads → Prop)}
    (hf : Cloud 0 φ) :
    ∃ p : ℝ, 0 < p ∧ Ev (r.SetUp p) ∧ Ev (∀ z ∈ Metric.ball 0 p, φ z) := by
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨U, hu, he⟩ := hf.patch
  obtain ⟨q, hq, hs⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨min p q, lt_min hp hq,
    h.mono (fun hi ↦ hi.smaller (lt_min hp hq) (min_le_left ..)), ?_⟩
  exact he.mono fun hi z hz ↦ hi z (hs (Metric.ball_subset_ball (min_le_right ..) hz))

namespace Equipped

variable [Fan.API] (h : Equipped r)
include h

lemma late (j : ℕ) (hlt : Ev (r.b.time < r.a.time)) (hs : Cloud 0 (fun z ↦ r.Silent z)) :
    Receipt r j false 1 := by
  obtain ⟨p, hp, he, hc⟩ := h.patch hs
  apply receipt (le_max_left j 4) (le_max_right ..) hp zero_lt_one
  filter_upwards [he, hlt, hc] with i hi hl ht
  rw [one_mul]; exact hi.late _ hl ht

lemma receive (hj : j ≤ k) (hk : 4 ≤ k)
    (horder : Ev (if reflex then r.a.time = r.b.time else r.a.time < r.b.time))
    (hc : Ev (0 ≤ c))
    {K : Hy (Leads → ℝ)} {C : Hy ℝ}
    (hr : Rich k K 0)
    (hb : Ev (0 ≤ C))
    (hon : Cloud 0 (fun z ↦ active reflex z → r.SignalAt z (c * K z) C))
    (hoff : Cloud 0 (fun z ↦ ¬active reflex z → r.Silent z)) :
    Receipt r j reflex c := by
  classical
  obtain ⟨f, hf, he⟩ := hr.coat (Metric.closedBall_mem_nhds _ zero_lt_one)
  obtain ⟨D, hD, hd⟩ := uniformizeBound (fun _ ↦ True) (fun y ↦ jnorm k f y)
    (fun _ ↦ 1) (fun x _ ↦ (hf.fresh x).bound)
  obtain ⟨p, hp, hp', hm⟩ := h.patch ((hon.and hoff).and he)
  refine receipt hj hk hp hD ?_
  filter_upwards [hp', hm, horder, hc, hb, hf.cd, hf.supp, hd] with i hi ha ho hn hb hf hs hd
  apply hi.launch (K := c • f) (C₀ := C) ho (contDiff_const.smul hf)
    ((tsupport_smul_subset_right (fun _ ↦ c) _).trans hs)
  · intro z
    rw [jnorm_const_smul c ((hf.of_le (cast_inf k)).contDiffAt), Real.norm_eq_abs, abs_of_nonneg hn]
    refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ?_) hn
    simpa using hd z trivial
  · intro z hz
    obtain ⟨⟨hy, hn⟩, he⟩ := ha z hz
    split
    · rw [Pi.smul_apply, he]; exact hy ‹_›
    · exact ⟨controlled_mono (hn ‹_›).1 hb, (hn ‹_›).2⟩

end Equipped

/-- Physical reading at `z` compares with the indicated reading label on a slab,
with amplitude factor `c`. -/
structure Bridge (r : Radio) (z : Leads) (c : ℝ)
    (f : Fan) (w : Fan.Tester) (l : V 3) : Prop where
  probes {v} : f.Probe w l v → r.probes z (c*v)
  bound {v} : f.Bounded w l v → r.controlled z (c*v)

lemma bridge [Fan.API] {r : Radio} {z : Leads} {c : ℝ} {f : Fan} {w : Fan.Tester}
    {σ a x D' L L' l}
    (h : r.F.Match (r.W z.2) f w σ a x r.D D' L L' c) (hc : 0 ≤ c)
    (hl : l ∈ L') (he : Fan.relabel σ a l = desk.symm z.1) :
    r.Bridge z c f w l := by
  constructor
  · intro v hv; rw [probes, ← he]; exact Fan.API.match_probe h hl hv
  · intro v hv; rw [controlled, ← he]; exact Fan.API.match_bounded h hl hc hv

def bridges (r : Hy Radio) (s : Stage) (c : Hy ℝ) (z : Hy Leads) (u : Hy (Dial × V 3)) : Prop :=
  Ev (r.Bridge z c (s.f u.1) (s.W u.1) u.2)

namespace Equipped

variable [Fan.API] (h : Equipped r) {s : Stage}
include h

lemma heard (hj : j ≤ k) (hk : 4 ≤ k)
    (horder : Ev (if reflex then r.a.time = r.b.time else r.a.time < r.b.time))
    (hc : Ev (0 ≤ c)) (hs : s.Heard k)
    (cut : Leads → Dial × V 3) (hd : ContDiff ℝ ∞ cut) (hz : cut 0 = 0)
    (hon : ∀ z : Hy Leads, Near (𝓝 0) z → Ev (active reflex z) → bridges r s c z (cut z))
    (hoff : Cloud 0 (fun z ↦ ¬active reflex z → r.Silent z)) :
    Receipt r j reflex c := by
  obtain ⟨K, hK, C, hC, hp⟩ := hs
  have hu := Strong.fixed' (x := 0) (k := k) hd
  apply h.receive hj hk horder hc (C := c * C) (hu.pull (hz.symm ▸ hK))
    (hc.mono (fun hi ↦ mul_nonneg hi hC.le)) _ hoff
  intro z he
  apply ev_imp.mpr
  intro ha
  have hb := hon z he ha
  unfold bridges at hb
  filter_upwards [hb, hp (hu.nears he hz)] with i hi ht
  exact ⟨hi.bound ht.2, hi.probes ht.1⟩

lemma angular_value (hlt : Ev (r.a.time < r.b.time))
    (hm : ∀ p : Hy Pair, Near (𝓝 0) p → bridges r s 1 (angular p) (Stage.pure p))
    {K : Hy (Dial × V 3 → ℝ)}
    (hp : Ev (∀ᶠ z in 𝓝 0, (s.f z.1).Probe (s.W z.1) z.2 (K z))) :
    Ev (r.tap = quad (K ∘ Stage.pure)) := by
  have hb : Cloud 0 (fun p ↦ r.Bridge (angular p) 1
      (s.f (Stage.pure p).1) (s.W (Stage.pure p).1) (Stage.pure p).2) := hm
  obtain ⟨q, _, he⟩ := h
  filter_upwards [he, hlt, hb.germ (.const _), hp] with i hi hl hm hp
  apply hi.strict hl
  have hn : Tendsto Stage.pure (𝓝 0) (𝓝 0) := by
    simpa using Stage.pure.continuous.continuousAt (x := 0) |>.tendsto
  filter_upwards [hm, hn.eventually hp] with p hb hk
  simpa using hb.probes hk

lemma amplified (hlt : Ev (r.a.time < r.b.time)) {m : Stage.Mark} (ha : s.Amplified m)
    (hm : ∀ p : Hy Pair, Near (𝓝 0) p → bridges r s 1 (angular p) (Stage.pure p)) :
    Near (𝓝 (-m.c.spark)) (m.ε ^ 4 * r.tap) := by
  obtain ⟨K, hp, hn⟩ := ha
  exact hn.congr ((h.angular_value hlt hm hp).mono fun hi ↦ by rw [hi])

lemma sibling (hlt : Ev (r.a.time < r.b.time)) (hk : 4 ≤ k) (ha : s.Heard k)
    (hm : ∀ p : Hy Pair, Near (𝓝 0) p → bridges r s 1 (angular p) (Stage.pure p)) :
    r.tap ≲ 1 := by
  obtain ⟨K, hK, _, _, hp⟩ := ha
  have he := h.angular_value hlt hm ((hp.germ (.const _)).mono fun hi ↦
    hi.mono fun _ ht ↦ ht.1)
  let C := ∏ i, ‖Stage.pure (beams i)‖
  have hb := (hK (.const _)).of_le hk
  calc
    _ ≲ jnorm 4 K 0 * C := by
      apply Bound.of_abs_le
      filter_upwards [he, hb.cd] with i hi hd
      rw [hi]
      exact (quad_le _ hd).trans (le_abs_self _)
    _ ≲ 1 := by ugrow [hb.bound]

end Equipped

def direct (z : Leads) : Dial × V 3 :=
  ((desk.symm z.2, 0), desk.symm z.1)

lemma direct_angular (p : Pair) : direct (angular p) = Stage.pure p := rfl

def Direct (r : Hy Radio) (s : Stage) (c : Hy ℝ) : Prop :=
  ∀ z : Hy Leads, Near (𝓝 0) z → bridges r s c z (direct z)

lemma Direct.angular {s : Stage} (h : Direct r s c)
    (p : Hy Pair) (hp : Near (𝓝 0) p) : bridges r s c (angular p) (Stage.pure p) :=
  h _ (hp.map SetUp.angle)

lemma Equipped.cross [Fan.API] (h : Equipped r) {s : Stage}
    (hj : j ≤ k) (hk : 4 ≤ k) (hlt : Ev (r.a.time < r.b.time)) (hc : Ev (0 ≤ c))
    (hs : s.Heard k) (hd : Direct r s c) :
    Receipt r j false c :=
  h.heard hj hk hlt hc hs direct (by unfold direct; fun_prop) (by simp [direct])
    (fun z hz _ ↦ hd z hz)
    (fun _ _ ↦ .of_forall fun hf ↦ (hf (by simp [active])).elim)

end Radio

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal
