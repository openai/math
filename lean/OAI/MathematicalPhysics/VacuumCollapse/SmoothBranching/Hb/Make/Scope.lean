module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Deck
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact

/-!
# Scope of a bridge

Building the auxiliary system for the center and wing construction (Hb3.1).

* A `Scope` specifies a zoom in phase space, including an approximate
  bridge frame. Zoom in, getting the raw system in these units.
* Modify with a contact kick (a scalar barrier function and its contact
  correction). This is the cutoff mechanism in this implementation. It is
  explicit and has limiting systems at zero zoom-size.
* `Seed`: open tests, including disk tests from `Hb.Deck`, validity of
  ignoring the kick in the working region, and a multiplier bound.
* Implications of the tests, including Legendrian property and quadratic
  behavior on the central curve in the presence of the bridge.
* Success at a bridge. First get it for the limiting linear model, then
  small-size zooms, then perturb the scope. Thus we can take, for example,
  rational scopes.

See `Hb.Stencil` and `Hb.Flight` for the recurrence and foliation parts
of this construction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Make

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology ContDiff FastInstances FastInstances.Normed
open scoped Snappy

open SmoothBranching.Extensions

open LA Stencil

structure Scope where
  x : Phase
  e : BP ≃L[ℝ] Phase
  size : ℝ
  /-- Kick parameter. -/
  β : ℝ
  /-- Preconditioner. -/
  H : Block

namespace Scope

/-! ## The scalar barrier function -/

def χ (a : ℝ) : ℝ :=
  a * (a^2 - 6) * Real.smoothTransition (a^2 - 1)

lemma χ_smooth : ContDiff ℝ ∞ χ :=
  (contDiff_id.mul ((contDiff_id.pow 2).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const))

lemma χ_smooth' : ContDiff ℝ ∞ (deriv χ) :=
  (contDiff_infty_iff_deriv.mp χ_smooth).2

lemma χ_low {a : ℝ} (ha : |a| < 1) : χ a = 0 ∧ deriv χ a = 0 := by
  have hz : χ =ᶠ[𝓝 a] fun _ => 0 := by
    filter_upwards [(continuous_abs.tendsto a).eventually (gt_mem_nhds ha)] with b hb
    have h : b^2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hb.le 2
    rw [χ, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h), mul_zero]
  exact ⟨hz.self_of_nhds, by rw [hz.deriv_eq, deriv_const]⟩

private lemma inward {f : ℝ → ℝ} (hf : Continuous f) (ho : ∀ a, f (-a) = -(f a))
    {r : ℝ} (hr : f r < 0) :
    ∀ᶠ β in 𝓝[>] 0, ∀ a, ‖a‖ ≤ r → ‖a + β * f a‖ < r := by
  have h : ∀ᶠ β in 𝓝[>] 0, ∀ a : ℝ, ‖a‖ ≤ r → a ≤ r → a + β * f a < r := by
    refine (compact_disk _).eventually_all fun a ha => ?_
    have hb := tendsto_fst (f := 𝓝[>] (0:ℝ)) (g := 𝓝 a)
    have ht := tendsto_snd (f := 𝓝[>] (0:ℝ)) (g := 𝓝 a)
    have hs := (hf.tendsto a).comp ht
    rcases lt_or_eq_of_le ((le_abs_self a).trans ha) with hlt|rfl
    · have hu := ht.add ((hb.mono_right nhdsWithin_le_nhds).mul hs)
      filter_upwards [hu.eventually (gt_mem_nhds (by simpa using hlt))] with z hz _ using hz
    · filter_upwards [hb.eventually eventually_mem_nhdsWithin,
        hs.eventually (gt_mem_nhds hr)] with z hb hs hz
      exact (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hb hs)).trans_le hz
  filter_upwards [h] with β h a ha
  have hn : ‖-a‖ ≤ r := by simpa
  refine abs_lt.mpr ⟨?_, h _ ha ((le_abs_self _).trans ha)⟩
  have := h _ hn ((le_abs_self _).trans hn)
  rw [ho, mul_neg, ← neg_add] at this
  simpa using neg_lt_neg this

private lemma barriers :
    ∀ᶠ β in 𝓝[>] 0,
      (∀ a, ‖a‖ ≤ 2 → ‖a + β * χ a‖ < 2) ∧ (∀ a, ‖a‖ ≤ 3 → ‖a + β * -χ a‖ < 3) := by
  have hc := χ_smooth.continuous
  have ho a : χ (-a) = -χ a := by simp [χ]
  refine (inward hc ho ?_).and (inward hc.neg (by intro; dsimp; rw [ho]) ?_)
  · rw [χ, Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  · dsimp
    rw [χ, Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num

/-! ## Zoom and kick -/

variable (s : Scope)

def phys (u : BP) : Phase := s.x + s.size • s.e u

def zoom (x : Phase) : BP := s.e.symm (s.size⁻¹ • (x - s.x))

def input : Set Phase := s.phys '' {u | ‖u‖ ≤ 5}

lemma has_phys {u} : HasFDerivAt s.phys (s.size • s.e.toContinuousLinearMap) u :=
  (s.e.hasFDerivAt.const_smul s.size).const_add s.x

lemma cd_phys {n} : ContDiff ℝ n s.phys :=
  contDiff_const.add ((contDiff_const (c := s.size)).smul s.e.contDiff)

lemma cd_zoom {n} : ContDiff ℝ n s.zoom :=
  s.e.symm.contDiff.comp ((contDiff_const (c := s.size⁻¹)).smul (contDiff_id.sub contDiff_const))

lemma zoom_phys (hs : 0 < s.size) (u) : s.zoom (s.phys u) = u := by
  simp [zoom, phys, hs.ne']

lemma phys_zoom (hs : 0 < s.size) (x) : s.phys (s.zoom x) = x := by
  simp [phys, zoom, hs.ne']

lemma compact : IsCompact s.input :=
  (compact_disk _).image (s.cd_phys (n := 0)).continuous

/-- Contact form in zoomed units. -/
def α (u : BP) : BP →L[ℝ] ℝ := (cov (s.phys u)).comp s.e.toContinuousLinearMap

lemma α_apply (u v) : s.α u v = pair (s.phys u) (s.e v) := rfl

def centerForm : BP →L[ℝ] ℝ := (cov s.x).comp s.e.toContinuousLinearMap
def level : ℝ := s.centerForm longitudinal
def volt : BP →L[ℝ] ℝ := s.level⁻¹ • s.centerForm

lemma form_volt (hl : 0 < s.level) (v) :
    s.level * s.volt v = pair s.x (s.e v) :=
  mul_inv_cancel_left₀ hl.ne' _

/-- Contact correction for the kick. -/
def factor (u : BP) : ℝ := 1 + s.β * deriv χ (s.volt u)

def kick (u : BP) : BP :=
  s.e.symm (((s.e u).1.1 + s.level * s.β * χ (s.volt u), (s.e u).1.2),
    s.factor u • (s.e u).2)

lemma volt_kick (hl : 0 < s.level) (u) :
    s.volt (s.kick u) = s.volt u + s.β * χ (s.volt u) := by
  apply mul_left_cancel₀ hl.ne'
  rw [mul_add, s.form_volt hl, s.form_volt hl, kick, s.e.apply_symm_apply, pair, pair]
  dsimp only
  ring

lemma kick_low {u} (hu : |s.volt u| < 1) : s.kick u = u := by
  obtain ⟨he, he'⟩ := χ_low hu
  simp [kick, factor, he, he']

lemma kick_zero (hb : s.β = 0) (u) : s.kick u = u := by simp [kick, factor, hb]

/-- The contact correction works exactly, also at zero size. -/
lemma kick_law (hl : 0 < s.level) {u} (hd : DifferentiableAt ℝ s.kick u) (v) :
    s.α (s.kick u) (fderiv ℝ s.kick u v) = s.factor u * s.α u v := by
  have hj : (s.e (fderiv ℝ s.kick u v)).1 =
      ((s.e v).1.1 + s.level * s.β * (deriv χ (s.volt u) * s.volt v), (s.e v).1.2) := by
    have hc := (χ_smooth.differentiable (by decide) (s.volt u)).hasDerivAt
    have hc' := (hc.comp_hasFDerivAt u s.volt.hasFDerivAt).const_mul (s.level * s.β)
    have ht := (s.e.hasFDerivAt.comp u hd.hasFDerivAt).fst
    simp only [Function.comp_apply, kick, ContinuousLinearEquiv.apply_symm_apply] at ht
    exact DFunLike.congr_fun (ht.unique ((s.e.hasFDerivAt.fst.fst.add hc').prodMk
      s.e.hasFDerivAt.fst.snd)) v
  have he : (s.e (s.kick u)).2 = s.factor u • (s.e u).2 := by
    rw [kick, s.e.apply_symm_apply]
  have ha : s.level * s.β * (deriv χ (s.volt u) * s.volt v) =
      s.β * deriv χ (s.volt u) * pair s.x (s.e v) := by
    rw [← s.form_volt hl]; ring
  simp only [α_apply, phys, pair, Prod.snd_add, Prod.smul_snd, he, hj, ha,
    add_dotProduct, smul_dotProduct, factor, smul_eq_mul]
  ring

def sys (f : BP → Offset) : System where
  F u := (s.kick (f u).1, (f u).2)
  H := s.H

def raw (G : Datum) (u : BP) : Offset :=
  if ‖u‖ ≤ 5 then (s.zoom (ret G (s.phys u)), turn G (s.phys u)) else 0

def system (G : Datum) : System := s.sys (s.raw G)

lemma raw_eq {G} {u} (hu : ‖u‖ ≤ 5) :
    s.raw G u = (s.zoom (ret G (s.phys u)), turn G (s.phys u)) := ite_eq_left hu

lemma raw_local {G G'} (he : EqOn G G' s.input) :
    s.raw G = s.raw G' := by
  funext u
  unfold raw ret turn
  split
  · rw [he (show s.phys u ∈ s.input from ⟨u, ‹_›, rfl⟩)]
  · rfl

end Scope

/-! ## Variation -/

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Drift (l : Filter I) (s : I → Scope) (s₀ : Scope) : Prop where
  x : Tendsto (fun i => (s i).x) l (𝓝 s₀.x)
  e : Tendsto (fun i => (s i).e.toContinuousLinearMap) l (𝓝 s₀.e.toContinuousLinearMap)
  symm : Tendsto (fun i => (s i).e.symm.toContinuousLinearMap) l
    (𝓝 s₀.e.symm.toContinuousLinearMap)
  size : Tendsto (fun i => (s i).size) l (𝓝 s₀.size)
  β : Tendsto (fun i => (s i).β) l (𝓝 s₀.β)
  H : Tendsto (fun i => (s i).H) l (𝓝 s₀.H)

lemma app {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter I} {L : I → (E →L[ℝ] F)} {L₀} {x : I → E} {x₀}
    (h : Tendsto L l (𝓝 L₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i => L i (x i)) l (𝓝 (L₀ x₀)) :=
  ((continuous_fst.clm_apply continuous_snd).tendsto _).comp (h.prodMk_nhds hx)

/-- Variation at baseline order. -/
structure Wind (l : Filter I) (s : I → Scope) (s₀ : Scope)
    (f : I → BP → Offset) (f₀ : BP → Offset) : Prop where
  drift : Drift l s s₀
  level : 0 < s₀.level
  raw : ∀ u, ‖u‖ ≤ 4 → TendsCAt 24 l f f₀ u

section

variable {l : Filter I} {s : I → Scope} {s₀ : Scope}

namespace Drift

lemma still : Drift l (fun _ => s₀) s₀ := by constructor <;> exact tendsto_const_nhds

variable (t : Drift l s s₀)
include t

lemma phys {m} {u} : TendsCAt m l (fun i => (s i).phys) s₀.phys u :=
  (tendsCAt_const t.x).add ((tendsCAt_const t.size).smul
    ((tendsCAt_const t.e).clm_apply tendsCAt_id))

lemma zoom (hs : 0 < s₀.size) {m} {x} : TendsCAt m l (fun i => (s i).zoom) s₀.zoom x :=
  (tendsCAt_const t.symm).clm_apply ((tendsCAt_const (t.size.inv₀ hs.ne')).smul
    (tendsCAt_id.sub (tendsCAt_const t.x)))

lemma alpha {u} : TendsCAt 0 l (fun i => (s i).α) s₀.α u :=
  (t.phys.andThen cov_contDiff.contDiffAt.tendsCAt).clm_comp (tendsCAt_const t.e)

lemma form : Tendsto (fun i => (s i).centerForm) l (𝓝 s₀.centerForm) :=
  ((continuous_fst.clm_comp continuous_snd).tendsto _).comp
    ((((cov_contDiff (n := 0)).continuous.tendsto _).comp t.x).prodMk_nhds t.e)

lemma level : Tendsto (fun i => (s i).level) l (𝓝 s₀.level) :=
  app t.form tendsto_const_nhds

lemma volt (hl : 0 < s₀.level) :
    Tendsto (fun i => (s i).volt) l (𝓝 s₀.volt) :=
  (t.level.inv₀ hl.ne').smul t.form

lemma kick (hl : 0 < s₀.level) {m} (hm : m ≤ ∞) {u} :
    TendsCAt m l (fun i => (s i).kick) s₀.kick u := by
  have tu := tendsCAt_id (n := m) (l := l) (x := u)
  have tv := (tendsCAt_const (t.volt hl)).clm_apply tu
  have te := (tendsCAt_const t.e).clm_apply tu
  have tx := te.fst.fst.add ((tendsCAt_const (t.level.mul t.β)).mul
    (tv.andThen (Scope.χ_smooth.of_le hm).contDiffAt.tendsCAt))
  have tf := (tendsCAt_fixed (c := 1)).add ((tendsCAt_const t.β).mul
    (tv.andThen (Scope.χ_smooth'.of_le hm).contDiffAt.tendsCAt))
  exact (tendsCAt_const t.symm).clm_apply ((tx.prodMk te.fst.snd).prodMk (tf.smul te.snd))

variable {m : ℕ∞ω} {a : E}
    {G : I → E → Datum} {G₀ : E → Datum} {v : I → E → BP} {v₀ : E → BP}

lemma raw (hs : 0 < s₀.size) (hv : TendsCAt m l v v₀ a) (hu : ‖v₀ a‖ ≤ 4)
    (hg : TendsCAt m l (fun i z => G i z ((s i).phys (v i z)))
      (fun z => G₀ z (s₀.phys (v₀ z))) a) :
    TendsCAt m l (fun i z => (s i).raw (G i z) (v i z))
      (fun z => s₀.raw (G₀ z) (v₀ z)) a := by
  have h := gt_mem_nhds (hu.trans_lt (show (4 : ℝ) < 5 by norm_num))
  exact ((hg.fst.andThen (t.zoom hs)).prodMk hg.snd).congr
    ((hv.tendsto.norm.eventually h).mono fun _ hv => (Scope.raw_eq _ hv.le).symm)
    ((hv.contDiffAt.continuousAt.norm.eventually h).mono fun _ hv => (Scope.raw_eq _ hv.le).symm)

lemma wind {G : I → Datum} {G₀ : Datum} (hs : 0 < s₀.size) (hl : 0 < s₀.level)
    (hg : TendsCOn 24 l G G₀ s₀.input) :
    Wind l s s₀ (fun i => (s i).raw (G i)) (s₀.raw G₀) :=
  ⟨t, hl, fun u hu => t.raw (G := fun i _ => G i) (G₀ := fun _ => G₀)
    hs tendsCAt_id hu (t.phys.andThen (hg _ ⟨u, hu.trans (by norm_num), rfl⟩))⟩

lemma motion {m : ℕ} (hs : 0 < s₀.size) (hl : 0 < s₀.level)
    (hg : ∀ x ∈ s₀.input, TendsCAt m l (fun i z => G i z.1 z.2)
      (fun z => G₀ z.1 z.2) (a, x)) :
    Motion m l (fun i z => (s i).system (G i z)) (fun z => s₀.system (G₀ z)) a := by
  refine ⟨fun u hu => ?_, tendsCAt_const t.H⟩
  have tr := t.raw (G := fun i z => G i z.1) (G₀ := fun z => G₀ z.1)
    hs (tendsCAt_snd (p := (a, u))) hu
    (((tendsCAt_fst (p := (a, u))).prodMk (tendsCAt_snd.andThen t.phys)).andThen
      (hg _ ⟨u, hu.trans (by norm_num), rfl⟩))
  exact (tr.fst.andThen (t.kick hl (WithTop.coe_le_coe.mpr le_top))).prodMk tr.snd

end Drift

namespace Wind

variable {f : I → BP → Offset} {f₀ : BP → Offset}
    (t : Wind l s s₀ f f₀)
include t

lemma step {u} (hu : ‖u‖ ≤ 4) :
    TendsCAt 24 l (fun i => ((s i).sys (f i)).F) (s₀.sys f₀).F u :=
  ((t.raw _ hu).fst.andThen (t.drift.kick t.level (by decide))).prodMk (t.raw _ hu).snd

lemma motion :
    Motion 24 l (fun i _ => (s i).sys (f i)) (fun _ => s₀.sys f₀) (0:ℝ) :=
  ⟨fun _ hu => tendsCAt_snd.andThen (t.step hu), tendsCAt_const t.drift.H⟩

lemma image {d : Deck} (h : d.Pass (s₀.sys f₀)) {u} (hu : ‖u‖ ≤ d.R) :
    TendsCAt 22 l (fun i => d.X ((s i).sys (f i))) (d.X (s₀.sys f₀)) u :=
  (tendsCAt_fixed.prodMk (tendsCAt_id (x := u))).andThen
    (Deck.Pass.variation_X (D₀ := fun _ => s₀.sys f₀) (m := 0) h t.motion d.base hu)

lemma clear : ∀ᶠ i in l, Clear ((s i).sys (f i)) :=
  (tendsto_id.prodMk tendsto_const_nhds).eventually t.motion.clear

end Wind
end

lemma Scope.continuous_alpha (s : Scope) : Continuous s.α :=
  continuous_iff_continuousAt.mpr fun _ =>
    (Drift.still (l := pure ())).alpha.contDiffAt.continuousAt

lemma Scope.kick_diff {s : Scope} (hl : 0 < s.level) (u) : DifferentiableAt ℝ s.kick u :=
  ((Drift.still (l := pure ())).kick hl le_rfl).contDiffAt.differentiableAt (by decide)

/-! ## Open tests -/

namespace Rail
def safe (r : Rail) : ℝ := (r.r + 1)/2
lemma safe_mem (r : Rail) : r.r < r.safe ∧ r.safe < 1 := by
  unfold safe
  constructor <;> linarith only [r.rates.rate.2]
end Rail

namespace Scope

/-- Trial contact multiplier. -/
def trial (s : Scope) (D : System) (u : BP) : ℝ :=
  s.α (D.F u).1 (fderiv ℝ D.F u longitudinal).1 / s.α u longitudinal

structure Light (s : Scope) (r : Rail) (f : BP → Offset) : Prop where
  level : 0 < s.level
  trial {u} : ‖u‖ ≤ 4 → 0 < s.α u longitudinal ∧
    s.trial (s.sys f) u ∈ Ioo r.safe r.safe⁻¹

structure Seed (s : Scope) (d : Deck) (f : BP → Offset) : Prop where
  light : s.Light d.toRail f
  pass : d.Pass (s.sys f)
  local_test {u} : ‖u‖ ≤ d.S →
    |s.volt (f (d.X (s.sys f) u)).1| < 1 ∧
      0 < s.α (d.X (s.sys f) u) (fderiv ℝ (d.X (s.sys f)) u longitudinal)

section

variable {l : Filter I} {s : I → Scope} {s₀ : Scope}
    {f : I → BP → Offset} {f₀ : BP → Offset}

lemma Light.persists {r} (h : s₀.Light r f₀) (t : Wind l s s₀ f f₀) :
    ∀ᶠ i in l, (s i).Light r (f i) := by
  have ht : ∀ᶠ i in l, ∀ u, ‖u‖ ≤ 4 → 0 < (s i).α u longitudinal ∧
      (s i).trial ((s i).sys (f i)) u ∈ Ioo r.safe r.safe⁻¹ :=
    (compact_disk _).eventually_all fun u hu => by
      obtain ⟨ha, ht⟩ := h.trial hu
      have ta := app (t.drift.alpha (u := u)).tendsto (tendsto_const_nhds (x := longitudinal))
      have tb := ((t.step hu).fst.of_le (by decide)).andThen t.drift.alpha
      have tc := app ((t.step hu).tendsto_fderiv (by decide))
        (tendsto_const_nhds (x := longitudinal))
      exact (ta.eventually (lt_mem_nhds ha)).and
        (((app tb.tendsto tc.fst_nhds).div ta ha.ne').eventually (isOpen_Ioo.eventually_mem ht))
  exact ((t.drift.level.eventually (lt_mem_nhds h.level)).and ht).mono
    fun _ hi => ⟨hi.1, hi.2 _⟩

lemma Seed.persists {d} (h : s₀.Seed d f₀) (t : Wind l s s₀ f f₀) :
    ∀ᶠ i in l, (s i).Seed d (f i) := by
  have hp := (tendsto_id.prodMk tendsto_const_nhds).eventually
    (Deck.Pass.persists (D₀ := fun _ => s₀.sys f₀) h.pass t.motion)
  let x i := d.X ((s i).sys (f i))
  have ht : ∀ᶠ i in l, ∀ u, ‖u‖ ≤ d.S → |(s i).volt (f i (x i u)).1| < 1 ∧
      0 < (s i).α (x i u) (fderiv ℝ (x i) u longitudinal) :=
    (compact_disk _).eventually_all fun u hu => by
      obtain ⟨hv, ha⟩ := h.local_test hu
      have tx := t.image h.pass (hu.trans d.fits.le)
      have ta := (tx.of_le (by decide)).andThen t.drift.alpha
      have tc := app (tx.tendsto_fderiv (by decide)) (tendsto_const_nhds (x := longitudinal))
      have tr := t.raw _ ((h.pass.tests hu).small.le.trans d.R4)
      have tv := app ((t.drift.volt t.level).comp tendsto_fst)
        (tx.andThen (tr.of_le (by decide))).fst.tendsto
      exact (tv.abs.eventually (gt_mem_nhds hv)).and
        ((app ta.tendsto tc).eventually (lt_mem_nhds ha))
  filter_upwards [h.light.persists t, hp, ht] with i hl hp ht
  exact ⟨hl, hp, ht _⟩

end

/-! ## Contact law -/

variable {s : Scope} {d : Deck} {G : Datum}

private lemma zoom_law (hs : 0 < s.size) {u}
    (hc : ContactAt (ret G) (s.phys u)) :
    let F := s.zoom ∘ ret G ∘ s.phys
    DifferentiableAt ℝ F u ∧ ∃ m, ∀ v,
      s.α (F u) (fderiv ℝ F u v) = m * s.α u v := by
  intro F
  obtain ⟨hd, m, _, ha⟩ := hc
  have ht := hd.hasFDerivAt.comp u s.has_phys
  have hF := ((s.cd_zoom (n := 1)).differentiable (by decide) _).comp u ht.differentiableAt
  have he : s.phys ∘ F = ret G ∘ s.phys := funext fun _ => s.phys_zoom hs _
  have hj := s.has_phys.comp u hF.hasFDerivAt
  rw [he] at hj
  refine ⟨hF, m, fun v => ?_⟩
  have hv : s.e (fderiv ℝ F u v) = fderiv ℝ (ret G) (s.phys u) (s.e v) := by
    have hh := DFunLike.congr_fun (hj.unique ht) v
    apply smul_right_injective _ hs.ne'
    dsimp only
    rw [← map_smul (fderiv ℝ (ret G) (s.phys u))]
    exact hh
  rw [α_apply, hv, show s.phys (F u) = ret G (s.phys u) from s.phys_zoom hs _, ha, α_apply]

lemma Seed.law (h : s.Seed d (s.raw G)) (hs : 0 < s.size)
    (hc : ∀ x ∈ s.input, ContactAt (ret G) x) (u) (hu : ‖u‖ ≤ 4) :
    ∃ m ∈ Icc d.safe d.safe⁻¹, ∀ v,
      s.α ((s.system G).F u).1 (fderiv ℝ (s.system G).F u v).1 = m * s.α u v := by
  have h5 : ‖u‖ < 5 := hu.trans_lt (by norm_num)
  let F := s.zoom ∘ ret G ∘ s.phys
  obtain ⟨hd, m, ha⟩ := zoom_law hs (hc _ ⟨u, h5.le, rfl⟩)
  have he : (fun z => ((s.system G).F z).1) =ᶠ[𝓝 u] s.kick ∘ F := by
    filter_upwards [(continuous_norm.tendsto u).eventually (gt_mem_nhds h5)] with z hz
    change s.kick (s.raw G z).1 = _
    rw [s.raw_eq hz.le]; rfl
  have hj (v) : s.α ((s.system G).F u).1 (fderiv ℝ (s.system G).F u v).1 =
      s.factor (F u) * m * s.α u v := by
    have hk := kick_diff h.light.level (F u)
    have ht := ((h.pass.clear u hu).differentiableAt (by decide)).hasFDerivAt.fst
    have hv : (fderiv ℝ (s.system G).F u v).1 =
        fderiv ℝ s.kick (F u) (fderiv ℝ F u v) :=
      DFunLike.congr_fun
        (ht.unique ((hk.hasFDerivAt.comp u hd.hasFDerivAt).congr_of_eventuallyEq he)) v
    have he' : ((s.system G).F u).1 = s.kick (F u) := he.self_of_nhds
    rw [hv, he', s.kick_law h.light.level hk, ha, mul_assoc]
  refine ⟨_, ?_, hj⟩
  obtain ⟨hp, ht⟩ := h.light.trial hu
  have he' : s.trial (s.system G) u = s.factor (F u) * m :=
    (div_eq_iff hp.ne').mpr (hj longitudinal)
  rw [← he']
  exact ⟨ht.1.le, ht.2.le⟩

end Scope

/-! ## Coordinates of a stage -/

namespace Deck

def core (d : Deck) (D : System) (a : ℝ) : ℝ := (d.step D (axis a)).1.1

lemma Pass.core {d : Deck} {D} (h : d.Pass D) {a} (ha : |a| ≤ d.S) :
    d.core D a = D.next d.r a := by rw [Deck.core, h.axis_step ha]; rfl

lemma Pass.cd_core {d : Deck} {D} (h : d.Pass D) {a} (ha : |a| ≤ d.S) :
    ContDiffAt ℝ 22 (d.core D) a :=
  ((h.cd_step (u := axis a) (by rwa [norm_axis])).comp a axisL.contDiff.contDiffAt).fst.fst

end Deck

/-- A stage of construction (pre-normalization along the axis). -/
structure Stage where
  d : Deck
  s : Scope
  pos : 0 < s.size

namespace Stage

variable (p : Stage)

def coords (D : System) : Phase → BP := p.d.back D ∘ p.s.zoom
def ray (D : System) : BP → Phase := p.s.phys ∘ p.d.X D
def z : Phase →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ..).comp
    ((ContinuousLinearMap.fst ..).comp p.s.e.symm.toContinuousLinearMap)

def domain : Set Phase := {x | ‖p.s.zoom x‖ < p.d.R/4}

lemma open_domain : IsOpen p.domain :=
  isOpen_lt (p.s.cd_zoom (n := 0)).continuous.norm continuous_const

lemma subset : p.domain ⊆ p.s.input := by
  intro x hx
  change ‖p.s.zoom x‖ < _ at hx
  exact ⟨_, (hx.le.trans p.d.R4).trans (by norm_num), p.s.phys_zoom p.pos x⟩

def D (G : Datum) : System := p.s.system G

def accepts (G : Datum) : Prop := p.s.Seed p.d (p.s.raw G)

lemma local_stage {G G'} (he : EqOn G G' p.s.input) :
    p.D G = p.D G' ∧ (p.accepts G ↔ p.accepts G') := by
  unfold D Scope.system accepts
  rw [p.s.raw_local he]
  exact ⟨rfl, Iff.rfl⟩

namespace accepts

variable {p} {G : Datum} (h : p.accepts G)
include h

lemma seed : p.s.Seed p.d (p.s.raw G) := h
lemma pass : p.d.Pass (p.D G) := h.seed.pass

lemma left {x} (hx : x ∈ p.domain) : p.ray (p.D G) (p.coords (p.D G) x) = x := by
  change ‖p.s.zoom x‖ < _ at hx
  unfold ray coords Deck.back
  rw [Function.comp_apply, Function.comp_apply, (h.pass.disk.read hx.le).2, p.s.phys_zoom p.pos]

variable {u : BP}

lemma right (hu : ‖u‖ ≤ p.d.S) :
    p.ray (p.D G) u ∈ p.domain ∧ p.coords (p.D G) (p.ray (p.D G) u) = u := by
  simp only [domain, coords, ray, Function.comp_apply, mem_ofPred, p.s.zoom_phys p.pos]
  exact ⟨(h.pass.tests hu).small, h.pass.disk.left (hu.trans p.d.fits.le)⟩

lemma ret_step (hu : ‖u‖ ≤ p.d.S) :
    ret G (p.ray (p.D G) u) = p.ray (p.D G) (p.d.step (p.D G) u) ∧
      turn G (p.ray (p.D G) u) = ((p.D G).F (p.d.X (p.D G) u)).2 := by
  let y := p.d.X (p.D G) u
  have hy : ‖y‖ ≤ 5 := ((h.pass.tests hu).small.le.trans p.d.R4).trans (by norm_num)
  constructor
  · rw [ray, Function.comp_apply, Function.comp_apply, ← h.pass.ret_step hu]
    change ret G (p.s.phys y) = p.s.phys (p.s.kick (p.s.raw G y).1)
    rw [p.s.kick_low (u := (p.s.raw G y).1) (h.seed.local_test hu).1, p.s.raw_eq hy]
    exact (p.s.phys_zoom p.pos _).symm
  · change _ = (p.s.raw G y).2
    rw [p.s.raw_eq hy]; rfl

lemma z_ray {a} (ha : |a| ≤ p.d.S) :
    p.z (p.ray (p.D G) (axis a)) = p.z p.s.x + p.s.size * a := by
  have he u : p.z (p.s.e u) = u.1.1 := congrArg (fun y => y.1.1) (p.s.e.symm_apply_apply u)
  rw [ray, Function.comp_apply, Scope.phys, map_add, map_smul, he,
    h.pass.affine (ha.trans p.d.S1.le), smul_eq_mul]

lemma cd_ray (hu : ‖u‖ ≤ p.d.S) : ContDiffAt ℝ 22 (p.ray (p.D G)) u :=
  p.s.cd_phys.contDiffAt.comp _ (h.pass.cd_X (hu.trans p.d.fits.le))

lemma pair_ray (hu : ‖u‖ ≤ p.d.S) (v) :
    pair (p.ray (p.D G) u) (fderiv ℝ (p.ray (p.D G)) u v) =
      p.s.size * p.s.α (p.d.X (p.D G) u) (fderiv ℝ (p.d.X (p.D G)) u v) := by
  have hd := (h.pass.cd_X (hu.trans p.d.fits.le)).differentiableAt (by decide)
  rw [ray, (p.s.has_phys.comp u hd.hasFDerivAt).fderiv, ← cov_apply]
  exact map_smul _ p.s.size (p.s.e _)

lemma coor (hu : ‖u‖ ≤ p.d.S) :
    0 < pair (p.ray (p.D G) u) (fderiv ℝ (p.ray (p.D G)) u longitudinal) := by
  rw [h.pair_ray hu]; exact mul_pos p.pos (h.seed.local_test hu).2

lemma legend (hc : ∀ x ∈ p.s.input, ContactAt (ret G) x)
    {s a v} (hw : ‖wing s a v‖ ≤ p.d.S) (w) :
    pair (p.ray (p.D G) (wing s a v)) (fderiv ℝ (p.ray (p.D G)) (wing s a v) (wing s 0 w)) = 0 := by
  rw [h.pair_ray hw]
  let X := p.d.X (p.D G)
  have ht := (h.pass.cd_X (hw.trans p.d.fits.le)).differentiableAt (by decide)
  have hj : fderiv ℝ (fun y => X (wing s a y)) v w =
      fderiv ℝ (p.d.X (p.D G)) (wing s a v) (wing s 0 w) := by
    have he := s.embed.hasFDerivAt.comp v ((hasFDerivAt_const a v).prodMk (hasFDerivAt_id v))
    exact DFunLike.congr_fun (ht.hasFDerivAt.comp v he).fderiv w
  rw [norm_wing] at hw
  obtain ⟨ha, hv⟩ := max_lt_iff.mp (hw.trans_lt p.d.S1)
  rw [← hj]
  exact mul_eq_zero_of_right _ (h.pass.ready.legend ((by decide : 1 ≤ 22).trans p.d.base)
    (fun x hx => (h.pass.clear x hx).of_le (by decide)) p.s.continuous_alpha p.d.safe_mem.1
    (h.seed.law p.pos hc) s ha hv w)

lemma persists {l : Filter I} {F : I → Datum} (t : TendsCOn 24 l F G p.s.input) :
    ∀ᶠ i in l, p.accepts (F i) :=
  h.seed.persists (Drift.still.wind p.pos h.seed.light.level t)

end accepts

lemma motion {l : Filter I} {F : I → E → Datum} {F₀ : E → Datum} {e}
    {m : ℕ} (h : p.accepts (F₀ e))
    (t : ∀ x ∈ p.s.input, TendsCAt m l (fun i z => F i z.1 z.2)
      (fun z => F₀ z.1 z.2) (e, x)) :
    Motion m l (fun i z => p.D (F i z)) (fun z => p.D (F₀ z)) e :=
  Drift.still.motion p.pos h.seed.light.level t

end Stage

/-! ## When this captures a bridge -/

def Scope.located (s : Scope) (d : Deck) (x : Phase) : Prop :=
  ‖s.zoom x‖ < d.S ∧ |s.volt (s.zoom x)| < 1

structure Stage.Tip (p : Stage) (D : System) (x : Phase) (t : ℝ) : Prop where
  small : |t| < p.d.S
  center : p.ray D (axis t) = x
  fixed : p.d.core D t = t
  slope : deriv (p.d.core D) t = 1
  bends : deriv (deriv (p.d.core D)) t < 0

lemma Stage.accepts.tip {p : Stage} {G x w} (h : p.accepts G)
    (hb : Bridge w (ret G) x) (hx : p.s.located p.d x) :
    ∃ t, p.Tip (p.D G) x t := by
  let u := p.s.zoom x
  let D := p.D G
  have hu : ‖u‖ ≤ 1 := (hx.1.trans p.d.S1).le
  have he : (D.F u).1 = u := by
    change p.s.kick (p.s.raw G u).1 = _
    rw [p.s.raw_eq (hu.trans (by norm_num)), p.s.phys_zoom p.pos, hb.fixed.1]
    exact p.s.kick_low hx.2
  let t := u.1.1
  have ht : |t| < p.d.S :=
    ((norm_fst_le u.1).trans (norm_fst_le u)).trans_lt hx.1
  have hz : ‖axis t‖ ≤ p.d.S := by rw [norm_axis]; exact ht.le
  obtain ⟨hc, hn⟩ := h.pass.fixed hu he
  let P := p.ray D ∘ axis
  have hx' : P t = x := (congrArg p.s.phys hc).trans (p.s.phys_zoom p.pos x)
  have hf : p.d.core D t = t := (h.pass.core ht.le).trans hn
  rw [← hx'] at hb
  obtain ⟨_, _, _, hb'⟩ := hb.basis
  have hP : ContDiffAt ℝ 2 P t :=
    ((h.cd_ray hz).of_le (by decide)).comp t axisL.contDiff.contDiffAt
  have commute : P ∘ (p.d.core (p.D G)) =ᶠ[𝓝 t] ret G ∘ P := by
    filter_upwards [(continuous_abs.tendsto _).eventually (gt_mem_nhds ht)] with a ha
    change _ = ret G (p.ray (p.D G) (axis a))
    rw [(h.ret_step (u := axis a) (by rw [norm_axis]; exact ha.le)).1,
      h.pass.axis_step ha.le, Function.comp_apply, h.pass.core ha.le]
    rfl
  have hv : 0 < pair (P t) (deriv P t) := by
    have hd := (h.cd_ray hz).differentiableAt (by decide)
    have hj : fderiv ℝ P t = _ := (hd.hasFDerivAt.comp t axisL.hasFDerivAt).fderiv
    rw [← fderiv_apply_one_eq_deriv, hj]
    exact h.coor hz
  obtain ⟨hs, hn⟩ := hb'.curve hb.fixed hb.cd ((h.pass.cd_core ht.le).of_le (by decide))
    hP commute hf hv
  exact ⟨t, ht, hx', hf, hs, hn⟩

/-! ## Success: limiting model -/

/-- Data of a bridge for the zoom construction. -/
structure Scene where
  r : Rail
  gap : r.r < r.c.ρ
  G : Datum
  x : Phase
  cd : ContDiffAt ℝ 25 G x
  fixed : UnitFixed (ret G) x
  e : BP ≃L[ℝ] Phase
  basis : IsBasis (ret G) x e (r.A, r.B)
  tests : (r.A, r.B) ∈ interior r.tests

namespace Scene

variable (c : Scene)

def scope (β t : ℝ) : Scope := ⟨c.x, c.e, t, β, c.r.H⟩
def L := lin c.r.A c.r.B
def raw (u : BP) : Offset := (c.L u, turn c.G c.x)
def sys (β : ℝ) : System := (c.scope β 0).sys c.raw

lemma level (β t) : 0 < (c.scope β t).level := c.basis.positive

lemma phys (β u) : (c.scope β 0).phys u = c.x := by simp [Scope.phys, scope]
lemma alpha (β u v) : (c.scope β 0).α u v = pair c.x (c.e v) := by
  rw [Scope.α_apply, c.phys]; rfl

lemma volt (β v) : (c.scope β 0).volt v = v.1.1 :=
  mul_left_cancel₀ (c.level β 0).ne' (by
    rw [Scope.form_volt _ (c.level β 0), mul_comm]
    exact c.basis.pairing c.fixed v)

lemma volt_raw (β u) : (c.scope β 0).volt (c.raw u).1 = u.1.1 := c.volt β _

lemma sys_zero : (c.sys 0).F = c.raw := by
  funext u
  exact Prod.ext ((c.scope 0 0).kick_zero rfl _) rfl

lemma light : (c.scope 0 0).Light c.r c.raw := by
  refine ⟨c.level .., fun {u} _ => ?_⟩
  have he (v) : (fderiv ℝ c.raw u v).1 = c.L v :=
    congrArg Prod.fst (DFunLike.congr_fun
      (c.L.hasFDerivAt.prodMk (hasFDerivAt_const (turn c.G c.x) u)).fderiv v)
  have ht : (c.scope 0 0).trial (c.sys 0) u = 1 := by
    rw [Scope.trial, c.sys_zero, he, c.alpha, c.alpha, c.basis.pairing c.fixed]
    change 1 * _ / _ = _
    rw [one_mul, div_self c.basis.positive.ne']
  rw [c.alpha]
  change _ ∧ (c.scope 0 0).trial (c.sys 0) u ∈ _
  rw [ht]
  obtain ⟨hs, hs'⟩ := c.r.safe_mem
  exact ⟨c.basis.positive, hs', (one_lt_inv₀ (c.r.rates.rate.1.trans hs)).mpr hs'⟩

lemma longitudinal_step (β u) :
    ((c.sys β).F u).1.1.1 = u.1.1 + β * Scope.χ u.1.1 := by
  change ((c.scope β 0).kick (c.raw u).1).1.1 = _
  rw [← c.volt β, Scope.volt_kick _ (c.level ..), c.volt_raw]
  rfl

lemma drift {l : Filter I} {β t : I → ℝ} {β₀ t₀}
    (hb : Tendsto β l (𝓝 β₀)) (ht : Tendsto t l (𝓝 t₀)) :
    Drift l (fun i => c.scope (β i) (t i)) (c.scope β₀ t₀) :=
  ⟨tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, ht, hb, tendsto_const_nhds⟩

lemma start : ∃ β, Clear (c.sys β) ∧ Ready (c.sys β) c.r.r c.r.c ∧
    (c.scope β 0).Light c.r c.raw := by
  have t : Wind (𝓝[>] 0) (fun β => c.scope β 0) (c.scope 0 0) (fun _ => c.raw) c.raw :=
    ⟨c.drift nhdsWithin_le_nhds tendsto_const_nhds, c.level .., fun _ _ =>
      (c.L.contDiff.prodMk contDiff_const).contDiffAt.tendsCAt⟩
  have hm : Margins ((c.sys 0).parts c.r.r) c.r.c.ρ c.r.c.L := by
    rw [show c.sys 0 = model c.r.A c.r.B c.r.H (turn c.G c.x) from
      congrArg (fun f => System.mk f c.r.H) c.sys_zero]
    exact c.r.rates.margins c.gap c.r.c.large _
  have hm' := (tendsto_id.prodMk tendsto_const_nhds).eventually
    ((t.motion.plot (m := 23) c.r.r).margins (by decide) hm)
  obtain ⟨β, hc, hl, hm, hf, hr⟩ := (t.clear.and ((c.light.persists t).and
    (hm'.and Scope.barriers))).exists
  refine ⟨β, hc, ⟨c.r.rates.rate, Function.LeftInverse.injective c.r.rates.inv',
    hm, fun u hu => ?_, fun u hu => ?_⟩, hl⟩
  · change ‖((c.sys β).F u).1.1.1‖ < 2
    rw [c.longitudinal_step]
    exact hf _ (mem_box.mp hu).1.1
  · change ‖2 * u.1.1 - ((c.sys β).F u).1.1.1‖ < 3
    rw [c.longitudinal_step, two_mul, add_sub_add_left_eq_sub, sub_eq_add_neg, ← mul_neg]
    exact hr _ (mem_box.mp hu).1.1

lemma ideal : ∃ β, ∃ d : Deck, d.toRail = c.r ∧ (c.scope β 0).Seed d c.raw := by
  obtain ⟨β, hc, hr, hl⟩ := c.start
  have he : (c.sys β).F =ᶠ[𝓝 0] c.raw := by
    filter_upwards [(continuous_norm.tendsto (0 : BP)).eventually
      (gt_mem_nhds (by simp : ‖(0 : BP)‖ < 1))] with u hu
    refine Prod.ext ((c.scope β 0).kick_low (u := (c.raw u).1) ?_) rfl
    rw [c.volt_raw]
    exact ((norm_fst_le u.1).trans (norm_fst_le u)).trans_lt hu
  obtain ⟨d, hd, hp, hx⟩ := Deck.of_model c.r c.basis.hyper c.tests hc hr he
  refine ⟨β, d, hd, by rwa [hd], hp, fun {u} hu => ?_⟩
  have he' : d.X ((c.scope β 0).sys c.raw) =ᶠ[𝓝 u] id := hx u (hu.trans d.fits.le)
  rw [he'.self_of_nhds, id_eq, c.volt_raw, he'.fderiv_eq, fderiv_id, c.alpha]
  exact ⟨((norm_fst_le u.1).trans (norm_fst_le u)).trans_lt (hu.trans_lt d.S1),
    c.basis.positive⟩

/-! ## Small positive size -/

lemma small_drift (β : ℝ) : Drift (𝓝[>] 0) (c.scope β) (c.scope β 0) :=
  c.drift tendsto_const_nhds nhdsWithin_le_nhds

/-- Linearization via divided difference along the segment. -/
lemma small (β : ℝ) :
    Wind (𝓝[>] 0) (c.scope β) (c.scope β 0) (fun t => (c.scope β t).raw c.G) c.raw := by
  refine ⟨c.small_drift β, c.level .., fun u hu => ?_⟩
  let l := 𝓝[>] (0 : ℝ)
  let p t := (c.scope β t).phys
  have tp : TendsCAt 24 l p (fun _ => c.x) u := by
    rw [← show (c.scope β 0).phys = fun _ => c.x from funext (c.phys β)]
    exact (c.small_drift β).phys
  have td : TendsCAt 24 l (fun t v => t⁻¹ • (p t v - c.x)) c.e u := by
    refine c.e.contDiff.contDiffAt.tendsCAt.congr ?_ (.of_forall fun _ => rfl)
    filter_upwards [tendsto_fst.eventually eventually_mem_nhdsWithin] with z hz
    replace hz : 0 < z.1 := hz
    simp [p, Scope.phys, scope, hz.ne']
  have th : TendsCAt 25 l (fun _ => ret c.G) (ret c.G) c.x := c.cd.fst.tendsCAt
  have tq := tendsCAt_fixed.smul_sub_post (c := fun t => t⁻¹) tp td th le_rfl (by decide)
  have tr := (tq.andThen c.e.symm.contDiff.contDiffAt.tendsCAt).prodMk
    (tp.andThen (c.cd.of_le (by decide)).tendsCAt).snd
  refine tr.congr ?_ (.of_forall fun v => ?_)
  · have hu' := hu.trans_lt (show (4:ℝ) < 5 by norm_num)
    filter_upwards [tendsto_snd.norm.eventually (gt_mem_nhds hu')] with z hz
    rw [Scope.raw_eq _ hz.le, c.fixed.1]
    rfl
  · dsimp only
    rw [c.basis.step_lin, c.e.symm_apply_apply]
    rfl

end Scene

structure Placed (G : Datum) (x : Phase) (V : Set Phase) (d : Deck) (s : Scope) :
    Prop where
  pos : 0 < s.size
  input : s.input ⊆ V
  seed : s.Seed d (s.raw G)
  loc : s.located d x

lemma Drift.input {V : Set Phase} {l : Filter I} {s : I → Scope} {s₀ : Scope}
    (t : Drift l s s₀) (hv : IsOpen V) (h : s₀.input ⊆ V) :
    ∀ᶠ i in l, (s i).input ⊆ V := by
  have he : ∀ᶠ i in l, ∀ u, ‖u‖ ≤ 5 → (s i).phys u ∈ V :=
    (compact_disk _).eventually_all fun u hu =>
      (t.phys (m := 0)).tendsto.eventually (hv.eventually_mem (h ⟨u, hu, rfl⟩))
  filter_upwards [he] with i hi
  rintro _ ⟨u, hu, rfl⟩
  exact hi u hu

lemma Scene.placed (c : Scene) {V} (hv : IsOpen V) (hx : c.x ∈ V) :
    ∃ d : Deck, d.toRail = c.r ∧ ∃ s, Placed c.G c.x V d s := by
  obtain ⟨β, d, hd, hs⟩ := c.ideal
  have hi : (c.scope β 0).input ⊆ V := by
    rintro _ ⟨u, _, rfl⟩
    rwa [c.phys]
  obtain ⟨t, hs, hi, ht⟩ := ((hs.persists (c.small β)).and
    (((c.small_drift β).input hv hi).and eventually_mem_nhdsWithin)).exists
  refine ⟨d, hd, c.scope β t, ht, hi, hs, ?_⟩
  have hz : (c.scope β t).zoom c.x = 0 := by simp [Scope.zoom, scope]
  simpa [Scope.located, hz] using d.pos

/-! ## Final perturbation and result -/

lemma Placed.persists {G x V d} {l : Filter I} {s : I → Scope} {s₀ : Scope}
    (h : Placed G x V d s₀) (hv : IsOpen V) (hg : ∀ y ∈ V, ContDiffAt ℝ 24 G y)
    (t : Drift l s s₀) :
    ∀ᶠ i in l, Placed G x V d (s i) := by
  have hl := h.seed.light.level
  have hw := t.wind h.pos hl (fun y hy => (hg y (h.input hy)).tendsCAt)
  have tx := (t.zoom h.pos (m := 0) (x := x)).tendsto_apply tendsto_const_nhds
  filter_upwards [t.size.eventually (lt_mem_nhds h.pos),
    t.input hv h.input, h.seed.persists hw,
    tx.norm.eventually (gt_mem_nhds h.loc.1),
    (app (t.volt hl) tx).abs.eventually (gt_mem_nhds h.loc.2)] with i hp hi hs hx hv
  exact ⟨hp, hi, hs, hx, hv⟩

/-- Density condition. -/
def Rich (stamp : Scope → Prop) : Prop :=
  ∀ s₀ : Scope, ∃ s : ℕ → Scope, Drift atTop s s₀ ∧ ∀ᶠ i in atTop, stamp (s i)

lemma rich_all : Rich (fun _ => True) :=
  fun s₀ => ⟨fun _ => s₀, Drift.still, .of_forall fun _ => trivial⟩

lemma Stage.build (n : ℕ) {stamp} (hr : Rich stamp)
    {G : Datum} {x w U} (hu : U ∈ 𝓝 x) (hg : ContDiffAt ℝ 25 G x)
    (hb : Bridge w (ret G) x) :
    ∃ p : Stage, p.d.c.k = n+22 ∧ p.d.tests = w ∧ stamp p.s ∧ p.s.input ⊆ U ∧
      p.accepts G ∧ ∃ t, p.Tip (p.D G) x t := by
  obtain ⟨b, ht, e, he⟩ := hb.basis
  obtain ⟨H, r, h⟩ := he.hyper.rates
  obtain ⟨ρ, hr', hρ⟩ := exists_between h.rate.2
  obtain ⟨k, hk, hk'⟩ := control_exists (n+22) (ρ := ρ) ⟨h.rate.1.trans hr', hρ⟩
  let R : Rail := ⟨w, k, b.1, b.2, H, r, h, ⟨r, rfl⟩, by omega⟩
  have hR : R.r < R.c.ρ := show (r:ℝ) < k.ρ from hk'.symm ▸ hr'
  let c : Scene := ⟨R, hR, G, x, hg, hb.fixed, e, he, ht⟩
  have hy : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 24 G y :=
    (hg.of_le (by decide)).eventually (by decide)
  obtain ⟨V, hV, hv, hx⟩ := mem_nhds_iff.mp (inter_mem hu hy)
  obtain ⟨d, hd, s₀, h₀⟩ := c.placed hv hx
  obtain ⟨s, t, hs⟩ := hr s₀
  obtain ⟨i, hi, hs⟩ := ((h₀.persists hv (fun _ hy => (hV hy).2) t).and hs).exists
  let p : Stage := ⟨d, s i, hi.pos⟩
  have hp : p.accepts G := hi.seed
  exact ⟨p, (congrArg (fun r => r.c.k) hd).trans hk, congrArg Rail.tests hd, hs,
    fun _ hy => (hV (hi.input hy)).1, hp, hp.tip hb hi.loc⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Hb.Make
