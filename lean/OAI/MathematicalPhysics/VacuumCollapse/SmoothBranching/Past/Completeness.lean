module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGlobalGeo
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManHessian
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.QuietCenter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.WP.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.Collar.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.CausalSkyFarFrameAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Geometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past.LR.Chart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceMap
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CausalSeed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricNatural
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Past half-space solution gives a past-complete development

Here we carry out the development and
geodesics part, reducing it to pointwise conditions (in particular,
the Hessian upper bounds). For the interior we check these conditions
using LR decay from the WP output. For the exterior we check them using
Far and Collar outputs, and also verify conditions on the exterior metric
needed as a WP input.

Time increases toward the past here. For the proof, work with this
reversed orientation, then reverse back when applying maximality.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section
open SmoothBranching.Extensions
open scoped Ultra.Grow

section
namespace Half

open _root_.Set _root_.Filter Topology
open scoped _root_.ContDiff _root_.Matrix

/-! ## Pointwise criteria -/

@[expose] public section

/-- Escape function on a piece of the asymptotic region. -/
structure Pace (g : V 4 → Mat 4 4) (Z B : V 4 → ℝ) (p : V 4) : Prop where
  cd : ContDiffAt ℝ 2 Z p
  diff : DifferentiableAt ℝ B p
  hess (v : V 4) (hv : (Cone.ofSlice (g p)).causal v) :
      bil (Coord.hessian g Z p) v v ≤ fderiv ℝ B p v * fderiv ℝ Z p v

structure Increasing (g : V 4 → Mat 4 4) (Z : V 4 → ℝ) (p : V 4) : Prop where
  cd : ContDiffAt ℝ 1 Z p
  mono (v : V 4) (hv : (Cone.ofSlice (g p)).causal v) : 0 ≤ fderiv ℝ Z p v

/-- Interior control for completeness. -/
structure Inner (T : ℝ) (g : V 4 → Mat 4 4) (α : V 4 → ℝ) : Prop where
  proper (c : ℝ) : ∀ᶠ p : V 4 in cocompact _, T ≤ p 0 → 0 ≤ α p → c < p 0
  estimate : ∃ (B : V 4 → ℝ) (t C : ℝ),
    ∀ p : V 4, T ≤ p 0 → 0 ≤ α p → t ≤ p 0 →
      B p ≤ C ∧ Pace g (fun x => Real.log (x 0)) B p

/-- Exterior control for completeness and the Cauchy property. -/
structure Outer (T : ℝ) (g : V 4 → Mat 4 4) (α Z w : V 4 → ℝ) : Prop where
  proper (c : ℝ) : ∀ᶠ p : V 4 in cocompact _, T ≤ p 0 → α p ≤ 0 → c ≤ Z p
  increasing {p : V 4} : T ≤ p 0 → α p ≤ 0 → Increasing g Z p ∧ Increasing g w p
  sign {p : V 4} : T ≤ p 0 → α p ≤ 0 → (w p < 0 ↔ α p < 0)
  estimate (w₀ : ℝ) : ∃ (B : V 4 → ℝ) (z C : ℝ),
    ∀ p : V 4, T ≤ p 0 → α p ≤ 0 → w₀ ≤ w p → z ≤ Z p →
      B p ≤ C ∧ Pace g Z B p

end

section

/-! ## Escape rate ODE -/

lemma trend {J : Set ℝ} (hj : J.OrdConnected) {f : ℝ → ℝ}
    (h : ∀ t ∈ J, ∃ a, HasDerivAt f a t ∧ a ≤ 0) : AntitoneOn f J := by
  have hd : DifferentiableOn ℝ f J := by
    intro t ht
    obtain ⟨_, ha, _⟩ := h t ht
    exact ha.differentiableAt.differentiableWithinAt
  apply antitoneOn_of_deriv_nonpos hj.convex hd.continuousOn (hd.mono interior_subset)
  intro t ht
  obtain ⟨_, ha, ha'⟩ := h t (interior_subset ht)
  exact ha.deriv.le.trans ha'

/-- Escape to infinity with controlled slope forces an infinite interval. -/
lemma global {I : Set ℝ} (hi : I.OrdConnected) (h0 : 0 ∈ I)
    {z z' b : ℝ → ℝ} {C : ℝ} (hz : Tendsto z (upperEnd I) atTop)
    (he : ∀ᶠ t in upperEnd I, HasDerivAt z (z' t) t ∧ b t ≤ C ∧
      ∃ z'' b', HasDerivAt z' z'' t ∧ HasDerivAt b b' t ∧ z'' ≤ b' * z' t) :
    Ici 0 ⊆ I := by
  obtain ⟨s, hs, h⟩ := (eventually_upperEnd ⟨_, h0⟩).mp he
  let w t := Real.exp (-b t) * z' t
  have hj := hi.inter (ordConnected_Ici (a := s))
  have hw : AntitoneOn w (I ∩ Ici s) := by
    apply trend hj
    rintro t ⟨ht, hst⟩
    obtain ⟨_, _, hd, hb, hle⟩ := (h t ht hst).2.2
    refine ⟨_, hb.neg.exp.mul hd, ?_⟩
    rw [mul_assoc, neg_mul, ← mul_add]
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
    rw [add_comm, ← sub_eq_add_neg]
    exact sub_nonpos.mpr hle
  let K := Real.exp C * |w s|
  have hz' t (ht : t ∈ I) (hst : s ≤ t) : z' t ≤ K := by
    have ht' := hw ⟨hs, self_mem_Ici⟩ ⟨ht, hst⟩ hst
    calc
      _ = Real.exp (b t) * w t := by dsimp [w]; rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (b t) * |w s| :=
        mul_le_mul_of_nonneg_left (ht'.trans (le_abs_self _)) (Real.exp_pos _).le
      _ ≤ _ :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (h t ht hst).2.1) (abs_nonneg _)
  have htrend : AntitoneOn (fun t => z t - K * t) (I ∩ Ici s) := by
    apply trend hj
    rintro t ⟨ht, hst⟩
    refine ⟨_, (h t ht hst).1.sub ((hasDerivAt_id' t).const_mul K), ?_⟩
    rw [mul_one]
    exact sub_nonpos.mpr (hz' t ht hst)
  intro a ha
  have := upperEnd_neBot ⟨_, h0⟩
  obtain ⟨t, ht, hst, ht'⟩ := ((upperEnd_mem I).and ((upperEnd_ge hs).and
    (hz.eventually (eventually_gt_atTop (z s - K * s + K * a))))).exists
  refine hi.out h0 ht ⟨ha, le_of_not_gt fun hl => ?_⟩
  have hi' := htrend ⟨hs, self_mem_Ici⟩ ⟨ht, hst⟩ hst
  exact ht'.not_ge ((sub_le_iff_le_add.mp hi').trans (by gcongr))

variable {T : ℝ} {g : V 4 → Mat 4 4} {α Z B w : V 4 → ℝ}

open scoped FastInstances in
lemma global_geo {I : Set ℝ} (hi : I.OrdConnected) (h0 : 0 ∈ I) {C : ℝ} {p v : ℝ → V 4}
    (hgeo : ∀ t ∈ I, HasDerivAt p (v t) t ∧
      HasDerivAt v (-Coord.christApply g (p t) (v t) (v t)) t ∧
      (Cone.ofSlice (g (p t))).causal (v t))
    (hz : Tendsto (Z ∘ p) (upperEnd I) atTop)
    (he : ∀ᶠ t in upperEnd I, B (p t) ≤ C ∧ Pace g Z B (p t)) : Ici 0 ⊆ I := by
  refine global hi h0 (z' := fun t => fderiv ℝ Z (p t) (v t)) (b := B ∘ p) (C := C) hz ?_
  filter_upwards [upperEnd_mem I, he] with t ht ⟨hc, pace⟩
  obtain ⟨hp, hv, hvt⟩ := hgeo t ht
  refine ⟨(pace.cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt t hp, hc,
    _, _, ?_, pace.diff.hasFDerivAt.comp_hasDerivAt t hp, pace.hess _ hvt⟩
  have hd := pace.cd.fderiv_right (m := 1) le_rfl
  have h := ((hd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t hp).clm_apply hv
  rw [Function.comp_apply, map_neg] at h
  rw [Coord.bil_hessian pace.cd, sub_eq_add_neg]
  exact h

/-! ## Cauchy property -/

open Lor

def region (T : ℝ) : Set (V 4) := {p | T ≤ p 0}

lemma closed_region : IsClosed (region T) := isClosed_le continuous_const (continuous_apply _)

lemma Increasing.weak {x : V 4} (h : Increasing g Z x) : (ofSlice g).WTimeAt Z x := by
  refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr h.cd, fun v hv => ?_⟩
  rw [jac_mulVec]
  exact h.mono v hv

section
variable [PathTheory]

/-- Backward propagation of strict exterior membership. -/
lemma exterior_of_causal (ho : Outer T g α Z w) (ha : Continuous α) {x y : V 4}
    (hc : (ofSlice g).Causal (region T) x y) (hy : α y < 0) :
    α x < 0 ∧ Z x ≤ Z y ∧ w x ≤ w y := by
  let R := {p | α p < 0}
  have op : IsOpen R := isOpen_lt ha continuous_const
  rcases hc.reverse.exit_or op hy with h | ⟨z, hz, h, -⟩
  · refine ⟨h.right_mem.2, h.of_reverse.test_le fun p hp => ?_, h.of_reverse.test_le fun p hp => ?_⟩
    · exact (ho.increasing hp.1 (le_of_lt hp.2)).1.weak
    · exact (ho.increasing hp.1 (le_of_lt hp.2)).2.weak
  · have hcl : closure R ⊆ {p | α p ≤ 0} :=
      closure_minimal (fun p hp => show α p ≤ 0 from le_of_lt hp) (isClosed_le ha continuous_const)
    have hw : w z ≤ w y := h.of_reverse.test_le fun p hp =>
      (ho.increasing hp.1 (hcl hp.2)).2.weak
    have hz' := (ho.sign h.right_mem.1 (hcl hz.1)).mp
      (hw.trans_lt ((ho.sign hc.right_mem hy.le).mpr hy))
    exact (hz.2 (by rw [op.interior_eq]; exact hz')).elim

end

lemma escapes {p : ℝ → V 4} {l : Filter ℝ}
    (h : ∀ᶠ t in l, p t ∈ region T)
    (he : ∀ K, IsCompact K → K ⊆ region T → ∀ᶠ t in l, p t ∉ K) :
    Tendsto p l (cocompact _) := by
  apply hasBasis_cocompact.tendsto_right_iff.mpr
  intro K hK
  exact (h.and (he _ (hK.inter_right closed_region) inter_subset_right)).mono
    fun _ ht hp => ht.2 ⟨hp, ht.1⟩

section
variable [PathTheory] [LimitAPI]

/-- Would escape compact sets, hence enter the strict exterior,
where the exterior escape function rules out further backward escape. -/
lemma not_ray (hi : Inner T g α) (ho : Outer T g α Z w) (ha : Continuous α)
    (hg : (ofSlice g).GoodOn (region T))
    (ht : (ofSlice g).TemporalOn (fun x : V 4 => x 0) (region T))
    {p : ℝ → V 4} : ¬ (ofSlice g).reverse.Ray (region T) p := by
  intro hp
  have he := escapes ((eventually_ge_atTop 0).mono fun _ h => hp.mapsTo h)
    (fun _ => hp.escapes (ht.stronglyCausal hg).reverse)
  obtain ⟨s, hs, hs'⟩ := ((eventually_ge_atTop 0).and
    (he.eventually (hi.proper (p 0 0)))).exists
  have hext : α (p s) < 0 := lt_of_not_ge fun hh =>
    (hs' (hp.mapsTo hs) hh).not_ge ((hp.causal le_rfl hs).of_reverse.temporal_le ht)
  obtain ⟨c, hc⟩ := exists_gt (Z (p s))
  obtain ⟨u, hu, hu'⟩ := ((eventually_ge_atTop s).and (he.eventually (ho.proper c))).exists
  have hu'' := exterior_of_causal ho ha (hp.causal hs hu).of_reverse hext
  exact hc.not_ge ((hu' (hp.mapsTo (hs.trans hu)) hu''.1.le).trans hu''.2.1)

lemma cauchy_region (hi : Inner T g α) (ho : Outer T g α Z w) (ha : Continuous α)
    {V₀ : Set (V 4)} (hV : region T ⊆ V₀) (op : IsOpen V₀)
    (hg : (ofSlice g).GoodOn V₀) (ht : (ofSlice g).TemporalOn (fun x : V 4 => x 0) V₀) :
    ∃ U, IsOpen U ∧ region T ⊆ U ∧ U ⊆ V₀ ∧ (ofSlice g).Cauchy U {x : V 4 | x 0 = T} := by
  have hτ : (ofSlice g).TemporalOn (fun x : V 4 => x 0 - T) V₀ := by
    intro x hx
    have h := ht x hx
    have hc := ((cdAt_iff_contDiffAt (flat 4) line).mp h.cdAt).sub
      (contDiffAt_const (c := T))
    refine ⟨(cdAt_iff_contDiffAt (flat 4) line).mpr hc, fun v hv hn => ?_⟩
    have h' := h.pos _ hv hn
    rw [jac_mulVec, fderiv_sub_const]
    rw [jac_mulVec] at h'
    exact h'
  obtain ⟨S, hS, hSV, ca⟩ := cauchy_neighborhood hg op hτ
  have he : {x : V 4 | x ∈ V₀ ∧ x 0 - T = 0} = {x | x 0 = T} := Set.ext fun x =>
    ⟨fun h => sub_eq_zero.mp h.2, fun h => ⟨hV (Eq.ge h), sub_eq_zero.mpr h⟩⟩
  have ca' : (ofSlice g).Cauchy S {x : V 4 | x 0 = T} := he ▸ ca
  let U := S ∪ {x : V 4 | T < x 0}
  have hUV : U ⊆ V₀ := union_subset hSV fun x hx => hV (show T < x 0 from hx).le
  have hU : region T ⊆ U := by
    intro x hx
    rcases (show T ≤ x 0 from hx).eq_or_lt with h | h
    · exact Or.inl (ca'.subset h.symm)
    · exact Or.inr h
  refine ⟨U, hS.union (isOpen_lt continuous_const (continuous_apply _)), hU, hUV,
    ca'.subset.trans subset_union_left, ?_, ?_⟩
  · rintro (a : V 4) (ha : a 0 = T) (b : V 4) (hb : b 0 = T) x hax hxb
    by_contra hne
    exact ((hax.mono hUV).temporal_lt hg ht hne).not_ge
      (((hxb.mono hUV).temporal_le ht).trans (hb.trans ha.symm).le)
  · intro p hp
    obtain ⟨t, ht'⟩ : ∃ t, p t ∈ S := by
      by_contra! hn
      have hpr := hp.mono hU fun t => (show T < _ from (hp.mem t).resolve_left (hn t)).le
      exact not_ray hi ho ha (hg.mono hV) (ht.mono hV) hpr.reverse.ray
    obtain ⟨_, hl, _⟩ := hp.restrict_line subset_union_left
      (fun _ hx => mem_nhdsWithin_of_mem_nhds (hS.mem_nhds hx)) ht'
    obtain ⟨_, hs⟩ := ca'.meets hl
    exact ⟨_, hs⟩

end

/-! ## Completeness -/

lemma global_half [PathTheory] (hi : Inner T g α) (ho : Outer T g α Z w) (ha : Continuous α)
    {I : Set ℝ} (hI : I.OrdConnected) (h0 : 0 ∈ I) {p v : ℝ → V 4}
    (hgeo : ∀ t ∈ I, HasDerivAt p (v t) t ∧
      HasDerivAt v (-Coord.christApply g (p t) (v t) (v t)) t ∧
      (Cone.ofSlice (g (p t))).causal (v t))
    (hp : ∀ s ∈ I, ∀ t ∈ I, 0 ≤ s → s ≤ t → (ofSlice g).Causal (region T) (p s) (p t))
    (he : Tendsto p (upperEnd I) (cocompact _)) :
    Ici 0 ⊆ I := by
  by_cases hj : ∃ s ∈ I, 0 ≤ s ∧ 0 ≤ α (p s)
  · -- Interior tail; t → ∞
    obtain ⟨s, hs, hs0, hs'⟩ := hj
    have ht : ∀ᶠ t in upperEnd I, T ≤ p t 0 ∧ 0 ≤ α (p t) := by
      filter_upwards [upperEnd_mem I, upperEnd_ge hs] with t ht hst
      have h := hp s hs t ht hs0 hst
      exact ⟨h.right_mem, le_of_not_gt fun hn => (exterior_of_causal ho ha h hn).1.not_ge hs'⟩
    have ht' : Tendsto (fun t => p t 0) (upperEnd I) atTop := tendsto_atTop.mpr fun c =>
      ((he.eventually (hi.proper c)).and ht).mono fun _ h => (h.1 h.2.1 h.2.2).le
    obtain ⟨B, r, C, H⟩ := hi.estimate
    refine global_geo hI h0 hgeo (C := C) (B := B) (Z := fun p => Real.log (p 0))
      (Real.tendsto_log_atTop.comp ht') ?_
    filter_upwards [ht, ht'.eventually (eventually_ge_atTop r)] with t ht hr
    exact H _ ht.1 ht.2 hr
  · -- Exterior tail, w bounded below
    push Not at hj
    have ht : ∀ᶠ t in upperEnd I, T ≤ p t 0 ∧ α (p t) ≤ 0 ∧ w (p 0) ≤ w (p t) := by
      filter_upwards [upperEnd_mem I, upperEnd_ge h0] with t ht h0t
      have h := hp 0 h0 t ht le_rfl h0t
      have hs := hj t ht h0t
      exact ⟨h.right_mem, hs.le, (exterior_of_causal ho ha h hs).2.2⟩
    have hz : Tendsto (Z ∘ p) (upperEnd I) atTop := tendsto_atTop.mpr fun c =>
      ((he.eventually (ho.proper c)).and ht).mono fun _ h => h.1 h.2.1 h.2.2.1
    obtain ⟨B, z, C, H⟩ := ho.estimate (w (p 0))
    refine global_geo hI h0 hgeo (C := C) (B := B) hz ?_
    filter_upwards [ht, hz.eventually (eventually_ge_atTop z)] with t ht hz
    exact H _ ht.1 ht.2.1 ht.2.2 hz

variable [PathTheory] [LimitAPI] [GeoAPI]

lemma complete_half (hi : Inner T g α) (ho : Outer T g α Z w) (ha : Continuous α)
    {U : Set (V 4)} (hu : region T ⊆ U) (hg : (ofSlice g).Regular 2 U)
    (ht : (ofSlice g).TemporalOn (fun x : V 4 => x 0) U)
    {q : Tangent (flat 4)} (hq : q.base ∈ region T) (hc : (ofSlice g).IsCausal q) :
    Ici 0 ⊆ (ofSlice g).life U q := by
  let f := ofSlice g
  by_cases hv : q.vec = 0
  · have e : q = ⟨q.base, 0⟩ := Tangent.ext rfl hv
    rw [e]
    exact fun _ _ => f.lives_zero_vec (hu hq) _
  have hm {t} (hs : f.Lives U q t) (h : 0 ≤ t) : f.pos U q t ∈ region T :=
    (show T ≤ _ from hq).trans ((hs.causal hg hc h).temporal_le ht)
  have sc := ht.stronglyCausal hg.toGoodOn
  have h0 : 0 ∈ f.life U q := hg.lives_zero (hu hq)
  refine global_half hi ho ha (p := f.pos U q) (v := fun t => (f.flow U q t).vec)
    (f.life_ordConnected U q) h0 ?_ ?_ ?_
  · intro t hs
    obtain ⟨a, b⟩ := f.geoOn_flat_iff.mp (hg.geoOn_flow q) t hs
    have hn := (hg.isOpen_life q).mem_nhds hs
    exact ⟨a.hasDerivAt hn, b.hasDerivAt hn, Lives.isCausal hs hg hc⟩
  · intro s hs t ht' h hst
    exact (hg.causal_pos hc hs ht' hst).restrict fun _ h₁ _ =>
      (show T ≤ _ from hm hs h).trans (h₁.temporal_le ht)
  · refine escapes (T := T) ?_ fun K hK hKr =>
      sc.eventually_pos_notMem hg (hu hq) hc hv hK (hKr.trans hu)
    filter_upwards [upperEnd_mem _, upperEnd_ge h0] with _ ht h using hm ht h

/-- Transfer past completeness to MG by testing geodesics launched
from the marking. -/
lemma complete_mg {M N : Mfd 4} {G : Lor M} {H : Lor N}
    {U : Set M} {D : Set N} {σ : V 3 → M} {τ : V 3 → N}
    (h : H.MG D τ) (hg : G.DevAt 40 U σ) (hd : G.data σ = H.data τ)
    (hc : ∀ p : Tangent M, p.base ∈ range σ → G.IsCausal p → Iic 0 ⊆ G.life U p) :
    H.PastComplete D := by
  obtain ⟨f, hf, he⟩ := h.terminal40 hg hd
  have rg : G.Regular 2 U := hg.toRegular.of_le (by decide)
  have rh : H.Regular 2 D := h.toRegular.of_le (by decide)
  apply h.cauchy.pastComplete_self rh
  rintro q ⟨x, hx⟩ hq t ht
  let J := jac M N f (σ x)
  let p : Tangent M := ⟨σ x, J⁻¹ *ᵥ q.vec⟩
  have hf' := hf.toLocalIso.of_le (show (1 : ℕ∞ω) ≤ 40 from by decide)
  have hmap : tangentMap M N f p = q := by
    refine Tangent.ext ((congrFun he x).trans hx) ?_
    change J *ᵥ (J⁻¹ *ᵥ q.vec) = q.vec
    have hJ : J.det ≠ 0 := hf'.det _ (hg.mem x)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hJ.isUnit, Matrix.one_mulVec]
  have hq' : H.IsCausal (tangentMap M N f p) := hmap.symm ▸ hq
  have hp : G.IsCausal p := (hf'.causal_iff (v := p.vec) (hg.mem x)).mp hq'
  rw [← hmap]
  exact hf'.lives rg rh (hc p (mem_range_self x) hp ht)

open scoped Matrix.Norms.Elementwise

omit [GeoAPI] in
lemma exists_space (hi : Inner T g α) (ho : Outer T g α Z w) (ha : Continuous α)
    (hv : ∀ p : V 4, T ≤ p 0 → ∀ᶠ q in 𝓝 p,
      ContDiffAt ℝ 40 g q ∧ Sliced (g q) ∧ Coord.ricci g q = 0) :
    ∃ U, region T ⊆ U ∧ (ofSlice g).RicciFlat 40 U ∧
      (ofSlice g).TemporalOn (fun p : V 4 => p 0) U ∧
      (ofSlice g).Cauchy U {x : V 4 | x 0 = T} := by
  let V₀ := interior {q | ContDiffAt ℝ 40 g q ∧ Sliced (g q) ∧ Coord.ricci g q = 0}
  have sub : region T ⊆ V₀ := fun p hp => mem_interior_iff_mem_nhds.mpr (hv p hp)
  have hs : ∀ p ∈ V₀, Sliced (g p) := fun _ hp => (interior_subset hp).2.1
  have hg : (ofSlice g).RicciFlat 40 V₀ := by
    refine ⟨regular_ofSlice hs isOpen_interior (fun _ hp =>
      (interior_subset hp).1.contDiffWithinAt), fun _ hp => ?_⟩
    rw [Mfd.ricci_flat]
    exact (interior_subset hp).2.2
  have ht := temporalOn_ofSlice hs
  obtain ⟨U, op, hu, huv, hc⟩ := cauchy_region hi ho ha sub isOpen_interior hg.toGoodOn ht
  exact ⟨U, hu, hg.mono op huv, ht.mono huv, hc⟩

lemma complete_space (hi : Inner T g α) (ho : Outer T g α Z w) (ha : Continuous α)
    {U : Set (V 4)} (hu : region T ⊆ U) (hg : (ofSlice g).RicciFlat 40 U)
    (ht : (ofSlice g).TemporalOn (fun p : V 4 => p 0) U)
    (hc : (ofSlice g).Cauchy U {x : V 4 | x 0 = T})
    {σ : V 3 → V 4} (hσ : ContDiff ℝ 40 σ) (he : IsEmbedding σ)
    (hr : range σ = {x | x 0 = T})
    {N : Mfd 4} {H : Lor N} {D : Set N} {τ : V 3 → N} (h : H.MG D τ)
    (hd : (ofSlice g).reverse.data σ = H.data τ) : H.PastComplete D := by
  have dev : (ofSlice g).reverse.DevAt 40 U σ := by
    have hc' : (ofSlice g).Cauchy U (range σ) := hr.symm ▸ hc
    have con := hc'.isConnected hg.toGoodOn hg.isOpen (isConnected_range he.continuous)
    refine ⟨⟨⟨hg.toRegular.reverse, hg.ricci⟩, con⟩,
      cdOn_flat_iff.mpr hσ.contDiffOn, he, ?_, hc'.reverse⟩
    rw [hd]
    exact h.spacelike
  refine complete_mg h dev hd ?_
  intro q hq hca t ht'
  rw [hr] at hq
  have hb : q.base ∈ region T := Eq.ge hq
  have hc' : (ofSlice g).IsCausal (-q) := ((ofSlice g).reverse_causal _ _).mp hca
  have rg : (ofSlice g).Regular 2 U := hg.toRegular.of_le (by decide)
  have l := rg.lives_neg.mp (complete_half hi ho ha hu rg ht (q := -q) hb hc'
    (show 0 ≤ -t from neg_nonneg.mpr ht'))
  rw [neg_neg] at l
  exact l

end

/-! ## Interior geodesic estimate -/

open LR Ultra _root_.Filter Topology
open scoped _root_.Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

section

lemma time_diff {p : V 4} : DifferentiableAt ℝ t p := differentiableAt_apply ..

lemma time_deriv (p v : V 4) : fderiv ℝ t p v = v 0 := by
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  change fderiv ℝ L _ _ = L v
  rw [L.fderiv]

lemma pace_log {g : V 4 → Mat 4 4} {B : V 4 → ℝ} {p : V 4}
    (hp : 0 < t p) (hs : Sliced (g p)) (hd : DifferentiableAt ℝ B p)
    (h : ∀ v : V 4, v 0 = 1 → bil (g p) v v ≤ 0 →
      -Coord.christApply g p v v 0 ≤ (t p)⁻¹ + fderiv ℝ B p v) :
    Pace g (Real.log ∘ t) B p := by
  have ht : ContDiffAt ℝ 2 t p := (contDiff_apply ..).contDiffAt
  have hl : ContDiffAt ℝ 2 Real.log (t p) := Real.contDiffAt_log.mpr hp.ne'
  have step (v : V 4) (hv : v 0 = 1) (hb : bil (g p) v v ≤ 0) :
      bil (Coord.hessian g (Real.log ∘ t) p) v v ≤
        fderiv ℝ B p v * fderiv ℝ (Real.log ∘ t) p v := by
    have he : bil (Coord.hessian g t p) v v = _ := Coord.bil_hessian_proj 0 v v
    rw [Coord.bil_hessian_comp hl ht, Real.deriv_log, Real.deriv_log', deriv_inv,
      he, Function.comp_def, (time_diff.hasFDerivAt.log hp.ne').fderiv, smul_apply,
      smul_eq_mul, time_deriv, hv, ← inv_pow]
    linarith only [mul_le_mul_of_nonneg_left (h v hv hb) (inv_pos.mpr hp).le]
  refine ⟨hl.comp p ht, hd, fun v hv => ?_⟩
  by_cases hv' : v = 0
  · rw [hv', bil_zero_left, map_zero, zero_mul]
  · have h0 := hs.causal_pos hv hv'
    have hv'' : ((v 0)⁻¹ • v) 0 = 1 := inv_mul_cancel₀ h0.ne'
    specialize step _ hv'' (by
      rw [bil_smul_smul]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hs.causal_iff.mp hv).1)
    rw [bil_smul_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_mul_mul_comm,
      ← sq] at step
    exact le_of_mul_le_mul_left step (pow_pos (inv_pos.mpr h0) _)

def B (p : V 4) : ℝ := t p ^ (-0.88 : ℝ) * Q p ^ (0.8 : ℝ)

lemma B_rate {p v : V 4} (ht : 0 < t p) (hq : 0 < Q p)
    (hd : DifferentiableAt ℝ Q p) (hv : v 0 = 1) :
    DifferentiableAt ℝ B p ∧ fderiv ℝ B p v =
      0.8 * t p ^ (-0.88 : ℝ) * Q p ^ (-0.2 : ℝ) * fderiv ℝ Q p v -
      0.88 * t p ^ (-1.88 : ℝ) * Q p ^ (0.8 : ℝ) := by
  have h := (time_diff.hasFDerivAt.rpow_const (p := -0.88) (.inl ht.ne')).mul
    (hd.hasFDerivAt.rpow_const (p := 0.8) (.inl hq.ne'))
  refine ⟨h.differentiableAt, ?_⟩
  change HasFDerivAt B _ p at h
  rw [h.fderiv, add_apply, smul_apply, smul_apply, smul_apply,
    smul_apply, time_deriv, hv]
  simp only [smul_eq_mul]
  rw [show (-0.88 : ℝ) - 1 = -1.88 by norm_num, show (0.8 : ℝ) - 1 = -0.2 by norm_num]
  ring

/-- Numerical absorption with δ the Euclidean separation of spatial
velocities from n and e the metric deviation paired against v twice. -/
lemma absorb {s q c δ e r b : Hy ℝ} (hs : 1 ≺ s) (hq : Ev (1 ≤ q ∧ q ≤ s)) (hδ : Ev (0 ≤ δ))
    (hc : c ≲ s ^ (-1.1 : ℝ) + δ * (s ^ (-0.95 : ℝ) * q ^ (-0.2 : ℝ)))
    (he : e ≲ s ^ (-0.14 : ℝ)) (hr : Ev (δ ^ 2 + e ≤ r))
    (hb : Ev (b = 0.8 * s ^ (-0.88 : ℝ) * q ^ (-0.2 : ℝ) * r -
      0.88 * s ^ (-1.88 : ℝ) * q ^ (0.8 : ℝ))) :
    Ev (-c ≤ s⁻¹ + b) := by
  let k : Hy ℝ := 0.8 * s ^ (-0.88 : ℝ) * q ^ (-0.2 : ℝ)
  have hc' : c ≺ s⁻¹ + k * δ ^ 2 := by
    unfold k
    ugrow [hs, hq, hδ, hc]
  have hk : Ev (0 < k) := by unfold k; ugrow [hq]
  have he' : k * e ≺ s⁻¹ := by unfold k; ugrow [hs, hq, he]
  let cost : Hy ℝ := 0.88 * s ^ (-1.88 : ℝ) * q ^ (0.8 : ℝ)
  have hcost : cost ≺ s⁻¹ := by unfold cost; ugrow [hs, hq]
  have hsum : Ev (-c - k * e + cost ≤ s⁻¹ + k * δ ^ 2) := by ugrow [hc', he', hcost, hq, hk]
  change Ev (b = k * r - cost) at hb
  filter_upwards [hsum, hb, hr, hk] with i h1 h2 h3 h4
  rw [h2]
  have h5 := mul_le_mul_of_nonneg_left h3 h4.le
  rw [mul_add] at h5
  linarith only [h1, h5]

lemma coord_bound (v : Hy (V 4)) (i : Fin 4) : v i ≲ ‖v‖ :=
  Bound.of_abs_le (.of_forall ((norm_le_pi_norm v i).trans (le_abs_self _)))

lemma bil_bound (m : Hy (Mat 4 4)) (v w : Hy (V 4)) :
    bil m v w ≲ ‖v‖ * (‖m‖ * ‖w‖) := by
  change (∑ i, v i * ∑ j, m i j * w j) ≲ _
  apply Bound.sum
  intro i _
  apply (coord_bound _ _).mul
  apply Bound.sum
  intro j _
  apply Bound.mul _ (coord_bound _ _)
  exact Bound.of_abs_le (.of_forall ((Matrix.norm_entry_le_entrywise_sup_norm m (i := i) (j := j)).trans
    (le_abs_self _)))

variable {p v : Hy (V 4)} {g : Hy (V 4 → Mat 4 4)}

lemma bil_fderiv_bound (g : Hy (V 4 → Mat 4 4)) (p x y z : Hy (V 4)) {d : Hy ℝ}
    (h : ∀ i, bil (pd i g p) y z ≲ d) :
    bil (fderiv ℝ g p x) y z ≲ ‖x‖ * d := by
  simp only [fderiv_apply_eq_sum_pd, sum_bil, smul_bil]
  apply Bound.sum
  intro i _
  exact (coord_bound _ _).mul (h i)

lemma bil_fderiv_rate (x y z : Hy (V 4)) {d : Hy ℝ}
    (h : ∀ i, ‖pd i g p‖ ≲ d) :
    bil (fderiv ℝ g p x) y z ≲ ‖x‖ * (‖y‖ * (d * ‖z‖)) :=
  bil_fderiv_bound g p x y z fun _ =>
    (bil_bound _ _ _).trans (.mul .rfl ((h _).mul .rfl))

def e (m : Mat 4 4) : V 4 := m⁻¹ *ᵥ Pi.single 0 1
def c (g : V 4 → Mat 4 4) (p v : V 4) := Coord.christApply g p v v 0

open Coord in
lemma c_formula [CurvatureAPI] {g : V 4 → Mat 4 4} {p : V 4}
    (h : IsMetricAt 1 g p) (v ℓ : V 4) :
    let x := e (g p)
    let d := fderiv ℝ g p
    c g p v = bil (d ℓ) x v + bil (d (v - ℓ)) x v -
      2⁻¹ * (bil (d x) ℓ ℓ + bil (d x) ℓ (v - ℓ) + bil (d x) (v - ℓ) v) := by
  have eq := h.bil_christApply (e (g p)) v v
  rw [e, bil_raise_left h.isSymm h.isUnit_det.ne_zero, single_one_dotProduct] at eq
  dsimp only [c, e]
  rw [eq, map_sub, sub_bil, bil_sub_left, bil_sub_right]
  ring

lemma christ_bound [CurvatureAPI] {d δ r : Hy ℝ} {ℓ : Hy (V 4)}
    (hg : Ev (Coord.IsMetricAt 1 g p)) (he : ‖e (g p)‖ ≲ 1)
    (hv : ‖v‖ ≲ 1) (hl : ‖ℓ‖ ≲ 1) (hδ : ‖v - ℓ‖ ≲ δ)
    (hd : ∀ i, ‖pd i g p‖ ≲ d)
    (hr : ∀ i, bil (pd i g p) ℓ ℓ ≲ r)
    (hs : ‖fderiv ℝ g p ℓ‖ ≲ r) {b : Hy ℝ} (h₁ : r ≲ b) (h₂ : δ * d ≲ b) :
    c g p v ≲ b := by
  let x : Hy (V 4) := e (g p)
  let w : Hy (V 4) := v - ℓ
  have eq : Ev (c g p v = bil (fderiv ℝ g p ℓ) x v + bil (fderiv ℝ g p w) x v -
      2⁻¹ * (bil (fderiv ℝ g p x) ℓ ℓ + bil (fderiv ℝ g p x) ℓ w +
      bil (fderiv ℝ g p x) w v)) :=
    hg.mono fun h => c_formula h v ℓ
  refine (Bound.of_ev_eq eq).trans (.sub (.add ?_ ?_) (.const_mul _ (.add (.add ?_ ?_) ?_)))
  · exact (bil_bound _ _ _).trans (by ugrow [he, hs, hv, h₁])
  · exact (bil_fderiv_rate _ _ _ hd).trans (by ugrow [he, hv, hδ, h₂])
  · exact (bil_fderiv_bound _ _ _ _ _ hr).trans (by ugrow [he, h₁])
  · exact (bil_fderiv_rate _ _ _ hd).trans (by ugrow [he, hl, hδ, h₂])
  · exact (bil_fderiv_rate _ _ _ hd).trans (by ugrow [he, hv, hδ, h₂])

lemma rough_bounds (h : ‖dev g p‖ ≺ 1) (hv : Ev (v 0 = 1))
    (hb : Ev (bil (g p) v v ≤ 0)) : (‖e (g p)‖ ≲ 1) ∧ (‖v‖ ≲ 1) := by
  have ht : Near (𝓝 (eta 4)) (g p) := by
    rw [near_nhds_iff]
    simp only [dist_eq_norm]
    exact h
  have hs := sliced_eta 4
  constructor
  · have he : Near (𝓝 (e (eta 4))) (e (g p)) :=
      (ht.tendsto.matrix_inv hs.det_ne).matrix_mulVec tendsto_const_nhds
    obtain ⟨C, hC⟩ := exists_gt ‖e (eta 4)‖
    refine bound_one_iff.mpr ⟨C, ?_⟩
    simp only [abs_norm]
    exact he.tendsto.norm.eventually (ge_mem_nhds hC)
  · obtain ⟨C, _, hc⟩ := hs.eventually_speed_abs
    refine bound_one_iff.mpr ⟨C, ?_⟩
    filter_upwards [ht.ev hc, hb, hv] with _ h₁ h₂ h₃
    rw [abs_norm]
    simpa only [h₃, abs_one, mul_one] using h₁ _ h₂

lemma sep (p v : V 4) (hv : v 0 = 1) :
    ‖v - L p‖ ≤ rad (sp v - n p) := by
  have eq : v - L p = tx (0 : ℝ) (sp v - n p) := by
    calc
      _ = tx (v 0) (sp v) - tx 1 (n p) := by rw [tx_sp]; rfl
      _ = _ := by rw [← tx_sub, hv, sub_self]
  rw [eq, norm_tx, norm_zero]
  exact max_le (rad_nonneg _) (norm_le_rad _)

lemma late [CurvatureAPI] (hg : Ev (Coord.IsMetricAt 1 g p ∧ Sliced (g p)))
    (ht : 1 ≺ t p) (hq : Ev (1 ≤ Q p ∧ Q p ≤ t p))
    (hl : ‖L p‖ ≲ 1) (dq : Ev (DifferentiableAt ℝ Q p ∧
      ∀ v : V 4, v 0 = 1 → fderiv ℝ Q p v = rad (sp v - n p) ^ 2 - bil (eta 4) v v))
    (h : ‖dev g p‖ ≲ t p ^ (-0.14 : ℝ))
    (hd : ∀ i, ‖pd i g p‖ ≲ P p)
    (hr : ∀ i, bil (pd i g p) (L p) (L p) ≲ t p ^ (-1.1 : ℝ))
    (hs : ‖fderiv ℝ g p (L p)‖ ≲ t p ^ (-1.1 : ℝ)) :
    Ev (B p ≤ 1 ∧ Pace g (Real.log ∘ t) B p) := by
  suffices he : Ev (∀ v : V 4, v 0 = 1 → bil (g p) v v ≤ 0 →
      -c g p v ≤ (t p)⁻¹ + fderiv ℝ B p v) by
    rw [ev_and]
    constructor
    · unfold B
      ugrow [ht, hq]
    · filter_upwards [hg, hq, dq, he] with _ hg' hq' hd' he'
      have Qpos := zero_lt_one.trans_le hq'.1
      have tpos := Qpos.trans_le hq'.2
      exact pace_log tpos hg'.2
        (B_rate tpos Qpos hd'.1 (v := L p) rfl).1 he'
  rw [ev_forall]
  intro v
  rw [ev_imp]
  intro hv
  rw [ev_imp]
  intro hb
  let δ : Hy ℝ := rad (sp v - n p)
  have hδ : Ev (0 ≤ δ) := .of_forall (rad_nonneg _)
  obtain ⟨he, hv'⟩ := rough_bounds (by ugrow [h, hq, ht]) hv hb
  refine absorb (δ := δ) (e := bil (dev g p) v v) (r := fderiv ℝ Q p v)
    ht hq hδ ?_ ?_ ?_ ?_
  · have sep' : ‖v - L p‖ ≲ δ :=
      Bound.of_le (.of_forall (norm_nonneg _)) (hv.mono fun hv => sep _ _ hv)
    refine christ_bound (ev_and.mp hg).1 he hv' hl sep' hd hr hs ?_ ?_
    · ugrow [hq, hδ]
    · unfold P
      ugrow [hq, hδ]
  · exact (bil_bound _ _ _).trans (by ugrow [h, hv'])
  · filter_upwards [dq, hv, hb] with _ hd' hv hb
    rw [dev, sub_bil, hd'.2 _ hv]
    dsimp only [δ]
    linarith only [hb]
  · filter_upwards [hq, dq, hv] with _ hq' hd' hv
    have Qpos := zero_lt_one.trans_le hq'.1
    exact (B_rate (Qpos.trans_le hq'.2) Qpos hd'.1 hv).2

end

lemma q_rate {p : V 4} (hp : Inside p) (v : V 4) (hv : v 0 = 1) :
    fderiv ℝ Q p v = rad (sp v - n p) ^ 2 - bil (eta 4) v v := by
  rw [rad_sq, bil_eta, hv, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_comm (n p) (sp v), fderiv_apply_eq_sum_pd, Fin.sum_univ_succ]
  simp only [hp.pd_Q, pd_t, hv, ite_true, η, tx_zero, tx_succ, θ, smul_eq_mul,
    ite_eq_right (Fin.succ_ne_zero _).symm, mul_zero, sub_zero]
  have e : ∑ x : Fin 3, v x.succ * (-2 * n p x) = -2 * (sp v ⬝ᵥ n p) := by
    rw [dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [e]
  ring

lemma rate_L {p : V 4} (hp : Inside p) (g : WP.MetricFn) :
    ‖fderiv ℝ g p (L p)‖ = (t p)⁻¹ * ‖Z 0 (dev g) p‖ := by
  have e : L p = (t p)⁻¹ • p := t_sp_ext (by
    exact (inv_mul_cancel₀ hp.t_pos.ne').symm) (by rw [L, sp_tx]; rfl)
  rw [Z, field_zero, e, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.t_pos.le)]
  unfold dev
  rw [fderiv_sub_const]

public lemma large {s : Hy ℝ} (h : Near atTop s) : 1 ≺ s := by
  intro hn
  obtain ⟨C, hc⟩ := bound_one_iff.mp hn
  obtain ⟨_, hle, hgt⟩ := (hc.and (h.ev (eventually_gt_atTop C))).exists
  exact hgt.not_ge ((le_abs_self _).trans hle)

variable {T : ℝ} {d : Hy Data} {e₀ g : Hy WP.MetricFn}

lemma rate [CurvatureAPI] (out : WP.Output T d e₀ g)
    {p : Hy (V 4)} (ht : Near atTop (t p)) (ha : Ev (0 ≤ WP.α p)) :
    Ev (B p ≤ 1 ∧ Pace g (Real.log ∘ t) B p) := by
  have hp : Good p := ha.mono fun h => by unfold WP.α at h; unfold Inside; linarith only [h]
  have hd := out.decay ht (ha.mono fun h => h.trans' (by norm_num))
  have hq : Ev (1 ≤ Q p ∧ Q p ≤ t p) := by
    filter_upwards [hp.ev, ha] with _ hp' ha'
    unfold WP.α at ha'
    exact ⟨le_trans (by linarith only [ha']) hp'.sub_le_Q, hp'.Q_le⟩
  have hl := large ht
  have hu : U p ≲ t p ^ (-0.14 : ℝ) := by unfold U; ugrow [hq]
  refine late ?_ hl hq ((hp.j_L (k := 0)).val hp) ?_ ((hd.field.val hp).trans hu)
    (fun i => (hd.der.apply i).val hp)
    (fun i => (hd.long i).trans (by ugrow [hq])) ?_
  · filter_upwards [out.globalSol, near_atTop.mp ht T] with _ h h'
    have w := h.vacuum _ h'
    have s := w.sliced.self_of_nhds
    exact ⟨⟨w.cd.of_le (by decide), w.sliced.mono fun _ h => h.isSymm, s.det_ne⟩, s⟩
  · exact hp.ev.mono fun h => ⟨h.cd_Q.differentiableAt one_ne_zero, q_rate h⟩
  · exact (Bound.of_ev_eq (hp.ev.mono fun h => rate_L h g)).trans
      ((Bound.rfl.mul ((hd.field.Z (k := 54) hp 0).val hp)).trans (by ugrow [hu, hq]))

lemma proper (c : ℝ) :
    ∀ᶠ p : V 4 in cocompact _, 0 ≤ WP.α p → c < p 0 := by
  filter_upwards [tendsto_norm_cocompact_atTop.eventually (eventually_gt_atTop c)] with p hp ha
  refine hp.trans_le ?_
  have hs : rad (sp p) ≤ p 0 := by unfold WP.α t at ha; linarith only [ha]
  conv_lhs => rw [← tx_sp p, norm_tx]
  exact max_le (Real.norm_of_nonneg ((rad_nonneg _).trans hs)).le ((norm_le_rad _).trans hs)

lemma inner [CurvatureAPI] (out : WP.Output T d e₀ g) : Ev (Inner T g WP.α) := by
  suffices h : Ev (∀ p, 0 ≤ WP.α p → UIdx.index ≤ t p →
      B p ≤ 1 ∧ Pace g (Real.log ∘ t) B p) from
    h.mono fun h' => ⟨fun c => (proper c).mono fun _ hp _ => hp, B, UIdx.index, 1, fun p _ => h' p⟩
  refine ev_forall.mpr fun p => ev_imp.mpr fun ha => ev_imp.mpr fun ht =>
    rate out (near_atTop.mpr fun c => ?_) ha
  obtain ⟨n, hn⟩ := exists_nat_ge c
  exact ((ev_index n).and ht).mono fun h => hn.trans ((Nat.cast_le.mpr h.1).trans h.2)

/-! ## Relabeling and reversal -/

open Lor

variable [SecondAPI] [SurfaceAPI]
variable {σ f : V 3 → V 3}

lemma mark {g : WP.MetricFn} {U : Set (V 4)}
    (hu : region T ⊆ U) (hg : (ofSlice g).Regular 1 U)
    (hs : ∀ x, Sliced (g (tx T x))) {d : Data}
    (hd : Coord.sliceData g T = d.flipK.pullback σ)
    (hf : ContDiff ℝ 2 f) (hσ : ContDiff ℝ 1 σ) (hl : σ ∘ f = id) :
    (ofSlice g).reverse.data (tx T ∘ f) = d := by
  funext x
  have ht : CdAt (flat 3) (flat 4) 2 (tx T) (f x) :=
    cdAt_flat_iff.mpr (contDiffAt_const.tx contDiffAt_id)
  have h := cdAt_flat_iff.mpr (hf.contDiffAt (x := x))
  have l : (1 : ℕ∞ω) ≤ 2 := by decide
  have hn : (jac (flat 3) (flat 3) f x).det ≠ 0 := by
    have e := congrArg Matrix.det (jac_comp (M := flat 3) x (cdAt_flat_iff.mpr hσ.contDiffAt) (h.of_le l))
    rw [hl, jac_id, Matrix.det_one, Matrix.det_mul] at e
    exact right_ne_zero_of_mul (e ▸ one_ne_zero)
  have em : (ofSlice g).data (tx T) (f x) = Coord.sliceData g T (f x) :=
    (Coord.sliceData_eq_induced (hs _)).symm
  have hp : ((ofSlice g).first (flat 3) (tx T) (f x)).PosDef := by
    change ((ofSlice g).data (tx T) (f x)).1.PosDef
    rw [em]
    exact (hs _).sliceMetric_posDef
  have hx := hu (show tx T (f x) ∈ region T from le_refl T)
  have em₁ := congrArg Prod.fst em
  have e : (ofSlice g).reverse.data (tx T) (f x) = (Coord.sliceData g T).flipK (f x) :=
    Prod.ext em₁ ((reverse_dataK (hg.good _ hx) hp).trans (congrArg (fun p => -p.2) em))
  rw [hd, Data.flipK_pullback, Data.flipK_flipK] at e
  calc
    _ = ((ofSlice g).reverse.data (tx T)).pullback f x := by
      rw [data, first_precomp _ (ht.of_le l) (h.of_le l),
        dataK_precomp hg.reverse ht h hx hp hn, jac_flat]
      rfl
    _ = (d.pullback σ).pullback f x := Data.pullback_congr e
    _ = _ := by
      rw [← Data.pullback_comp d (hσ.differentiable one_ne_zero _)
        (hf.differentiable (by decide) _), hl, Data.pullback_id]

omit [SecondAPI] [SurfaceAPI] in
public lemma continuous_α : Continuous WP.α :=
  ((continuous_apply 0).sub (continuous_rad.comp continuous_sp)).sub continuous_const

/-- Global interior evolution plus exterior control imply past completeness. -/
public lemma complete [CurvatureAPI] [PathTheory] [LimitAPI] [GeoAPI]
    (hf : ContDiff ℝ 40 f) (hσ : ContDiff ℝ 1 σ)
    (hl : Function.LeftInverse σ f) (hr : Function.LeftInverse f σ)
    (out : WP.Output T (d.flipK.pullback σ) e₀ g)
    (ho : Ev (∃ Z w, Outer T g WP.α Z w)) :
    Ev (Complete d) := by
  have hem : IsEmbedding (tx T ∘ f) :=
    (Function.LeftInverse.isEmbedding (sp_tx T) continuous_sp
      (continuous_const.tx continuous_id)).comp (hl.isEmbedding hσ.continuous hf.continuous)
  have hc : ContDiff ℝ 40 (tx T ∘ f) := contDiff_const.tx hf
  have ran : range (tx T ∘ f) = {p | p 0 = T} := by
    apply Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact tx_zero _ _
    · rintro p (hp : p 0 = T)
      refine ⟨σ (sp p), ?_⟩
      rw [Function.comp_apply, hr _, ← hp, tx_sp]
  filter_upwards [inner out, ho, out.globalSol] with _ hi ⟨Z, w, ho'⟩ sol
  obtain ⟨U, hu, hg, ht, ca⟩ := exists_space hi ho' continuous_α fun p hp => by
    have v := sol.vacuum p hp
    exact (v.cd.of_le (by decide)).eventually (by decide) |>.and (v.sliced.and v.ricci)
  intro N H D τ h hd
  exact complete_space hi ho' continuous_α hu hg ht ca hc hem ran h
    ((mark hu (hg.toRegular.of_le (by decide))
      (fun x => (sol.vacuum (tx T x) (le_refl T)).sliced.self_of_nhds) sol.data
      (hf.of_le (by decide)) hσ (funext hl)).trans hd.symm)

end Half
end

/-! ## Exterior geodesic estimate (in the far chart) -/

namespace Exterior

open _root_.Set _root_.Filter Topology Ultra Far _root_.Matrix
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

open scoped _root_.ContDiff

/-! ### Pointwise identities -/

def Z (x : V 4) : ℝ := -Real.log (y x)

/-- A double-null metric germ at an interior point. -/
structure Raw (k : ℕ∞ω) (g : V 4 → Mat 4 4) (x : V 4) : Prop where
  pos : 0 < y x
  reg : ContDiffAt ℝ k g x
  form : ∀ᶠ x' in 𝓝 x, DN (g x') x'

namespace Raw

variable {g : V 4 → Mat 4 4} {x : V 4} {k : ℕ∞ω}

lemma dn (h : Raw k g x) : DN (g x) x := h.form.self_of_nhds

lemma metric (h : Raw k g x) : Coord.IsMetricAt k g x :=
  ⟨h.reg, h.form.mono fun _ h => h.isSymm, h.dn.det_ne⟩

lemma physical (h : Raw k g x) : Coord.IsMetricAt k (phys g) x := by
  refine ⟨(((contDiffAt_y h.dn.sp_ne).inv h.pos.ne').pow 2).smul h.reg,
    h.form.mono fun _ h => h.isSymm.smul _, ?_⟩
  rw [phys, det_smul]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (inv_ne_zero h.pos.ne'))) h.dn.det_ne

lemma Z_diff (h : Raw k g x) : ContDiffAt ℝ 2 Z x :=
  ((contDiffAt_y h.dn.sp_ne).log h.pos.ne').neg

lemma dZ (h : Raw k g x) (v : V 4) :
    fderiv ℝ Z x v = -(dy x ⬝ᵥ v) * (y x)⁻¹ := by
  have hf := ((differentiableAt_y h.dn.sp_ne).hasFDerivAt.log h.pos.ne').neg
  change HasFDerivAt Z _ x at hf
  rw [hf.fderiv]
  simp [fderiv_y, mul_comm]

open Coord

abbrev normal (g : V 4 → Mat 4 4) (x : V 4) : V 4 := (g x)⁻¹ *ᵥ dy x

lemma pairing (h : Raw k g x) (v : V 4) :
    bil (g x) (normal g x) v = fderiv ℝ y x v := by
  rw [fderiv_y]
  exact h.dn.bil_raise_left _ _

lemma kill [CurvatureAPI] (h : Raw 1 g x) (v : V 4) :
    bil (hessian g y x) v (normal g x) = 0 := by
  let n := normal g
  have e : (fun p => bil (g p) (n p) (n p)) =ᶠ[𝓝 x] (fun _ => 0) :=
    h.form.mono fun _ hp => (hp.bil_raise (dy _) (dy _)).trans hp.null_y
  have e' : (fun p => fderiv ℝ y p (n p)) =ᶠ[𝓝 x] (fun _ => 0) :=
    h.form.mono fun _ hp => (fderiv_y ..).trans hp.null_y
  have d := h.reg.differentiableAt one_ne_zero
  have sy : ContDiffAt ℝ 2 y x := contDiffAt_y h.dn.sp_ne
  have dn : DifferentiableAt ℝ n x :=
    ((h.reg.matrix_inv h.dn.det_ne).matrix_mulVec (contDiffAt_dy h.dn.sp_ne)).differentiableAt
      one_ne_zero
  have h₁ := fderiv_bil d dn dn v
  rw [e.fderiv_eq, fderiv_fun_const, h.metric.bil_fderiv] at h₁
  have df := (sy.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h₂ := DFunLike.congr_fun (e'.fderiv_eq (𝕜 := ℝ)) v
  rw [fderiv_fun_const, fderiv_clm_apply df dn] at h₂
  change 0 = _ at h₁
  rw [h.dn.bil_comm (christApply _ _ _ _), h.dn.bil_comm (fderiv ℝ n x v)] at h₁
  simp only [n, h.pairing] at h₁
  change fderiv ℝ y x (fderiv ℝ n x v) + fderiv ℝ (fderiv ℝ y) x v (n x) = 0 at h₂
  rw [bil_hessian sy]
  linear_combination h₁ / 2 + h₂

lemma swap [CurvatureAPI] (h : Raw 1 g x) (v w : V 4) :
    bil (hessian g y x) v w = bil (hessian g y x) w v := by
  have sy : ContDiffAt ℝ 2 y x := contDiffAt_y h.dn.sp_ne
  rw [bil_hessian sy, bil_hessian sy, sy.isSymmSndFDerivAt (by simp) v w,
    h.metric.christApply_symm]

lemma conformal [ConformalAPI] (h : Raw 1 g x) (v : V 4) :
    y x * bil (hessian (phys g) Z x) v v =
      -bil (hessian g y x) v v - (dy x ⬝ᵥ v)^2 / y x := by
  have eq : ∀ᶠ p in 𝓝 x, g p = y p ^ 2 • phys g p := by
    filter_upwards [(differentiableAt_y h.dn.sp_ne).continuousAt.eventually
      (compl_singleton_mem_nhds h.pos.ne')] with p (hp : y p ≠ 0)
    rw [phys, smul_smul, ← mul_pow, mul_inv_cancel₀ hp, one_pow, one_smul]
  have hc := congrArg (fderiv ℝ y x) (h.metric.conformal_christApply h.physical
    (contDiffAt_y h.dn.sp_ne) h.pos.ne' eq v v)
  have hn : fderiv ℝ y x (gradUp g y x) = 0 := (fderiv_y ..).trans h.dn.null_y
  simp only [map_sub, map_smul, map_add, smul_eq_mul, hn, mul_zero, sub_zero] at hc
  have sy : ContDiffAt ℝ 2 y x := contDiffAt_y h.dn.sp_ne
  have sl : ContDiffAt ℝ 2 (-Real.log) (y x) := (Real.contDiffAt_log.mpr h.pos.ne').neg
  rw [show Z = (-Real.log) ∘ y from rfl, bil_hessian_comp sl sy, bil_hessian sy, bil_hessian sy,
    show deriv (-Real.log) = -deriv Real.log from deriv.neg', Real.deriv_log', Pi.neg_apply,
    deriv.neg, deriv_inv, ← fderiv_y]
  have hp := h.pos
  field_simp
  linear_combination -hc

end Raw

/-! Drop the generator component, projecting to the hyperplane
`(dt - dy)·u = 0`. -/

def R (g : V 4 → Mat 4 4) (x : V 4) := dt x ⬝ᵥ Raw.normal g x
def a (x v : V 4) := -(dy x ⬝ᵥ v)
def b (x v : V 4) := dt x ⬝ᵥ v
def project (g : V 4 → Mat 4 4) (x v : V 4) :=
  v - ((a x v + b x v) / R g x) • Raw.normal g x

namespace Raw

open Coord

variable {g : V 4 → Mat 4 4} {x v : V 4} {k : ℕ∞ω}

lemma dny (h : Raw k g x) : dy x ⬝ᵥ normal g x = 0 := h.dn.null_y

lemma nr (h : Raw k g x) : normal g x 0 = -(x 0 * R g x) := by
  have := h.dny
  rw [dy_dot h.dn.sp_ne, mul_eq_zero_iff_left (Real.exp_ne_zero _),
    add_eq_zero_iff_eq_neg] at this
  exact this

lemma perp (h : Raw k g x) (v : V 4) :
    (dt x - dy x) ⬝ᵥ project g x v = 0 := by
  have hR : 0 < R g x := h.dn.pos
  rw [project, dotProduct_sub, dotProduct_smul, sub_dotProduct, sub_dotProduct,
    h.dny, sub_zero, ← R, smul_eq_mul, div_mul_cancel₀ _ hR.ne']
  simp only [a, b]
  abel

lemma project_height (h : Raw k g x) (v : V 4) :
    project g x v 0 = a x v * (x 0 - (Real.exp (t x))⁻¹) := by
  have hR : 0 < R g x := h.dn.pos
  rw [project, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h.nr, b, a, dy_dot h.dn.sp_ne]
  field_simp
  ring

lemma lengths (h : Raw k g x) (hc : (cone (g x) x).causal v) :
    0 ≤ a x v ∧ 0 ≤ b x v ∧
      bil (g x) (project g x v) (project g x v) ≤
        2 * ((a x v + b x v) / R g x) * a x v := by
  have hn := h.dn.mono_neg_dy v hc
  rw [neg_dotProduct] at hn
  refine ⟨hn, h.dn.mono_dt v hc, ?_⟩
  rw [project, bil_sub_left, bil_sub_right, bil_sub_right, bil_smul_smul, bil_smul_left,
      bil_smul_right, h.dn.bil_comm v (normal g x), h.pairing, h.pairing,
      fderiv_y, fderiv_y, h.dny, a]
  linarith only [(h.dn.causal_iff.mp hc).1]

lemma projected_hessian [CurvatureAPI] (h : Raw 1 g x) (v : V 4) :
    bil (hessian g y x) v v =
      let u := project g x v
      let n := normal g x
      fderiv ℝ (fderiv ℝ y) x u u -
        (bil (fderiv ℝ g x u) n u - 2⁻¹ * bil (fderiv ℝ g x n) u u) := by
  have h₁ (w : V 4) :
      bil (hessian g y x) w v = bil (hessian g y x) w (project g x v) := by
    rw [project, bil_sub_right, bil_smul_right, h.kill, mul_zero, sub_zero]
  dsimp only
  rw [h₁, h.swap, h₁, bil_hessian (contDiffAt_y h.dn.sp_ne), ← h.pairing,
    h.metric.bil_christApply]
  ring

end Raw

/-! ### Estimate near a point of the face -/

lemma coercive {m : Hy (Mat 4 4)} {m₀ : Mat 4 4}
    {p u : Hy (V 4)} {p₀ : V 4}
    (hm : Near (𝓝 m₀) m) (hp : Near (𝓝 p₀) p)
    (ht : ∀ w ≠ 0, p₀ ⬝ᵥ w = 0 → 0 < bil m₀ w w)
    (ho : Ev (p ⬝ᵥ u = 0)) :
    ∃ c : ℝ, 0 < c ∧ Ev (c * ‖u‖^2 ≤ bil m u u) := by
  by_cases hz : Ev (u = 0)
  · exact ⟨1, one_pos, hz.mono fun h => by simp [h, bil_zero_left]⟩
  have hn : Ev (‖u‖ ≠ 0) := (ev_not.mpr hz).mono fun h => norm_ne_zero_iff.mpr h
  let w : Hy (V 4) := ‖u‖⁻¹ • u
  have hw : Ev (w ∈ Metric.sphere 0 1) :=
    hn.mono fun h => by
      rw [Metric.mem_sphere, dist_zero_right]
      simp only [w, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]
  obtain ⟨v,hv,hv'⟩ := near_of_isCompact (isCompact_sphere _ _) hw
  have e : p₀ ⬝ᵥ v = 0 :=
    tendsto_nhds_unique_of_eventuallyEq (hp.tendsto.dotProduct hv'.tendsto) tendsto_const_nhds
      (ho.mono fun h => by simp [w, h])
  have ne : v ≠ 0 := by rintro rfl; simp at hv
  obtain ⟨c,hc,hc'⟩ := exists_between (ht v ne e)
  have he : Ev (c ≤ bil m w w) :=
    (hm.tendsto.bil hv'.tendsto hv'.tendsto).eventually (le_mem_nhds hc')
  refine ⟨c, hc, ?_⟩
  filter_upwards [hn, he] with i hn he
  rw [mul_comm, ← le_inv_mul_iff₀ (sq_pos_of_ne_zero hn), ← inv_pow, ← bil_smul_smul]
  exact he

open Half (coord_bound bil_bound large)

lemma mixed {g : Hy (V 4 → Mat 4 4)} {x u v w : Hy (V 4)} {s : Hy ℝ}
    (hd : ∀ i : Fin 3, ‖pd i.succ g x‖ ≲ 1)
    (h : ‖u‖ * ‖v‖ * ‖w‖ ≺₀ s)
    (hn : u 0 * ‖pd 0 g x‖ * ‖v‖ * ‖w‖ ≺₀ s) :
    bil (fderiv ℝ g x u) v w ≺₀ s := by
  simp only [fderiv_apply_eq_sum_pd, sum_bil, smul_bil]
  apply Little.sum
  intro i _
  refine (Bound.mul .rfl (bil_bound _ _ _)).trans_little ?_
  cases i using Fin.cases with
  | zero => ugrow [hn]
  | succ i => ugrow [h, hd i, coord_bound u i.succ]

lemma growth {g : Hy (V 4 → Mat 4 4)} {x u n : Hy (V 4)}
    {a b s C : Hy ℝ} (hsign : Ev (0 ≤ a ∧ 0 ≤ b ∧ 0 < s ∧ 0 < C))
    (hs : s ≺ 1) (hc : 1 ≺ C)
    (hu : ‖u‖^2 ≲ (a+b) * a) (hu0 : u 0 ≲ a)
    (hn : ‖n‖ ≲ 1) (hn0 : n 0 ≲ s)
    (hy : ‖fderiv ℝ (fderiv ℝ y) x‖ ≲ 1)
    (hd : ∀ i : Fin 3, ‖pd i.succ g x‖ ≲ 1)
    (hd0 : √s * ‖pd 0 g x‖ ≲ 1) :
    fderiv ℝ (fderiv ℝ y) x u u -
        (bil (fderiv ℝ g x u) n u - 2⁻¹ * bil (fderiv ℝ g x n) u u) ≺₀
      C*b*a + a^2/s := by
  have hu' : ‖u‖^2 ≺₀ C*b*a + a^2/s := by ugrow [hsign, hu, hs, hc]
  have ha : a^2/s ≲ C*b*a + a^2/s := by ugrow [hsign]
  refine Little.sub ?_ (.sub (mixed hd ?_ ?_) (Bound.trans_little (Bound.const_mul _ .rfl) (mixed hd ?_ ?_)))
  · have he : fderiv ℝ (fderiv ℝ y) x u u ≲ ‖fderiv ℝ (fderiv ℝ y) x‖ * ‖u‖ * ‖u‖ :=
      Bound.of_abs_le (.of_forall ((ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ y) x) u u).trans
        (le_abs_self _)))
    ugrow [he, hy, hu']
  · ugrow [hu', hn]
  · ugrow [hu', ha, hd0, hu0, hn, hsign]
  · ugrow [hu', hn]
  · ugrow [hu', hn0, hs, hd0, hsign]

lemma size {s : Hy ℝ} {z : ℝ} (h : Near (𝓝 z) s) : s ≲ 1 := by
  obtain ⟨C,hC⟩ := exists_gt |z|
  exact bound_one_iff.mpr ⟨C, h.tendsto.abs.eventually (ge_mem_nhds hC)⟩

open Coord

lemma at_face [CurvatureAPI] {x v : Hy (V 4)} {g : V 4 → Mat 4 4} {C : Hy ℝ}
    {z : V 4} {m : Mat 4 4} (hz : z 0 = 0) (hm : DN m z)
    (hx : Near (𝓝 z) x) (hg : Near (𝓝 m) (g x))
    (h : Ev (Raw 1 g x)) (hv : Ev ((cone (g x) x).causal v))
    (hc : 1 ≺ C) (hc' : Ev (0 < C))
    (hd : ∀ i : Fin 3, ‖pd i.succ g x‖ ≲ 1)
    (hd0 : √(y x) * ‖pd 0 g x‖ ≲ 1) :
    bil (hessian g y x) v v ≺₀ C*b x v*a x v + a x v^2/y x := by
  have ht := ((contDiffAt_t (k:=1) hm.sp_ne).continuousAt.tendsto.comp hx.tendsto).rexp
  have ht' : (Real.exp (t x))⁻¹ ≲ 1 := size (ht.inv₀ (Real.exp_ne_zero _))
  have sy := contDiffAt_y (k:=2) hm.sp_ne
  have y0 : y z = 0 := by rw [y, hz, mul_zero]
  have hs : y x ≺ 1 := near_zero_iff.mp (y0 ▸ hx.map sy.continuousAt.tendsto)
  have ht0 : x 0 ≲ y x := by
    unfold y
    ugrow [ht', show Ev (0 < Real.exp (t x)) from .of_forall (Real.exp_pos _)]
  have T := hx.map (contDiffAt_dt (k:=1) hm.sp_ne).continuousAt.tendsto
  have Y := hx.map (contDiffAt_dy (k:=1) hm.sp_ne).continuousAt.tendsto
  have N : Near (𝓝 (m⁻¹ *ᵥ dy z)) (Raw.normal g x) :=
    (hg.tendsto.matrix_inv hm.det_ne).matrix_mulVec Y.tendsto
  have r : Near (𝓝 (dt z ⬝ᵥ m⁻¹ *ᵥ dy z)) (R g x) := T.tendsto.dotProduct N.tendsto
  have hr : R g x ≲ 1 := size r
  have hr' : (R g x)⁻¹ ≲ 1 := size (r.tendsto.inv₀ hm.pos.ne')
  have temp : ∀ w ≠ 0, (dt z - dy z) ⬝ᵥ w = 0 → 0 < bil m w w := by
    intro w hw e
    by_contra! hb
    exact (hm.temporal _ ((hm.causal_iff).mpr ⟨hb,e.ge⟩) hw).ne' e
  let u : Hy (V 4) := project g x v
  have hp : Ev ((dt x - dy x) ⬝ᵥ u = 0) := h.mono fun h => h.perp v
  obtain ⟨d,dp,hd'⟩ := coercive hg (T.tendsto.sub Y.tendsto) temp hp
  have pos : Ev (0 ≤ a x v ∧ 0 ≤ b x v ∧ 0 < y x ∧ 0 < C) := by
    filter_upwards [h, hv, hc'] with i h hv hc
    exact ⟨(h.lengths hv).1, (h.lengths hv).2.1, h.pos, hc⟩
  have hd'' : Ev (d * ‖u‖^2 ≤ 2 * ((a x v + b x v) / R g x) * a x v) := by
    filter_upwards [h,hv,hd'] with i h hv hd
    exact hd.trans (h.lengths hv).2.2
  refine Bound.trans_little (.of_ev_eq ?_) (growth (g:=g) (x:=x) (u:=u) pos hs hc
    ?_ ?_ (size N.tendsto.norm) ?_ ?_ hd hd0)
  · exact h.mono fun h => h.projected_hessian v
  · ugrow [dp, pos, hd'', hr']
  · have e : Ev (u 0 = a x v * (x 0 - (Real.exp (t x))⁻¹)) :=
      h.mono fun h => h.project_height v
    ugrow [e, ht', ht0, hs]
  · have e : Ev (Raw.normal g x 0 = -(x 0 * R g x)) := h.mono fun h => h.nr
    ugrow [e, ht0, hr]
  · have dy2 := ((sy.fderiv_right (m:=1) le_rfl).fderiv_right (m:=0) (by simp)).continuousAt
    exact size (dy2.tendsto.comp hx.tendsto).norm

lemma near_face {x : Hy (V 4)} {lo hi T : ℝ}
    (hx : Ev (sp x ≠ 0 ∧ 0 < y x))
    (ht : Ev (t x ∈ Icc lo hi)) (hiT : hi < T) (hz : Near atTop (Z x)) :
    ∃ z ∈ face T, Near (𝓝 z) x := by
  have hb : Ev (rad (sp x) ≤ Real.exp (-lo)) :=
    (hx.and ht).mono fun h => by
      rw [← exp_neg_t h.1.1]
      exact Real.exp_le_exp.mpr (neg_le_neg h.2.1)
  obtain ⟨w,-,hw⟩ := near_of_isCompact (isCompact_rad_le _) hb
  have hr : Near (𝓝 (rad w)) (Real.exp (-t x)) :=
    (hw.map continuous_rad.continuousAt.tendsto).tendsto.congr'
      (hx.mono fun h => (exp_neg_t h.1).symm)
  have hp : 0 < rad w := lt_of_lt_of_le (Real.exp_pos (-hi)) <|
    ge_of_tendsto hr.tendsto (ht.mono fun h => Real.exp_le_exp.mpr (neg_le_neg h.2))
  have hs : Near (𝓝 0) (x 0) := by
    have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hz.tendsto).mul hr.tendsto
    rw [zero_mul] at h
    exact h.congr' (hx.mono fun h => by
      dsimp only [Function.comp_apply, Z]
      rw [neg_neg, Real.exp_log h.2, y, Real.exp_neg]
      field_simp)
  have hn : Near (𝓝 (tx 0 w)) x :=
    ((continuous_fst.tx continuous_snd).continuousAt.tendsto.comp
      (hs.tendsto.prodMk_nhds hw.tendsto)).congr' (.of_forall fun _ => tx_sp _)
  have ne : sp (tx 0 w) ≠ 0 := by rw [sp_tx]; exact rad_pos_iff.mp hp
  have ht' := isClosed_Icc.mem_of_tendsto
    (hn.map (contDiffAt_t (k:=1) ne).continuousAt.tendsto).tendsto ht
  exact ⟨_, ⟨ne, rfl, ht'.2.trans_lt hiT⟩, hn⟩

@[expose] public def Edge (T : ℝ) (g : V 4 → Mat 4 4) :=
  ∀ z ∈ face T, ∃ C : ℝ, ∀ᶠ x : V 4 in 𝓝 z, 0 < x 0 →
    √(y x) * ‖pd 0 g x‖ ≤ C ∧ (∀ i : Fin 3, ‖pd i.succ g x‖ ≤ C)

section

variable [FrameAPI]

lemma face_est {G T C : ℝ} {g : V 4 → Mat 4 4}
    (hg : SkyEst 3 g G T C) (he : Edge T g)
    {x : Hy (V 4)} (hp : Ev (0 < y x)) {z : V 4}
    (hz : z ∈ face T) (hx : Near (𝓝 z) x) :
    (∃ m, DN m z ∧ Near (𝓝 m) (g x)) ∧
      (∀ i : Fin 3, ‖pd i.succ g x‖ ≲ 1) ∧ √(y x) * ‖pd 0 g x‖ ≲ 1 := by
  have hy : Ev (0 < x 0) := hp.mono fun h => pos_of_mul_pos_right h (Real.exp_pos _).le
  have ht := face_subset_through hg.G_pos hz
  have hc : ContinuousAt (hExt g) z :=
    Cone.continuous_g.continuousAt.comp
      (hg.good.continuousOn.continuousAt ((isOpen_through ..).mem_nhds ht))
  obtain ⟨B,hB⟩ := he z hz
  have hh := (hy.and (hx.ev hB)).mono fun h => h.2 h.1
  refine ⟨⟨_, hg.dn_ext _ ht, (hx.map hc.tendsto).tendsto.congr'
      (hy.mono fun h => hExt_pos h)⟩,
    fun i => bound_one_iff.mpr ⟨B, hh.mono fun h => by rw [abs_norm]; exact h.2 i⟩,
    bound_one_iff.mpr ⟨B, hh.mono fun h => ?_⟩⟩
  rw [abs_of_nonneg (by positivity)]
  exact h.1

lemma rate [CurvatureAPI] [ConformalAPI]
    {G T C : ℝ} {g : V 4 → Mat 4 4}
    (hg : SkyEst 3 g G T C) (he : Edge T g)
    (lo hi : ℝ) (hiT : hi < T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : V 4, Raw 1 g x → t x ∈ Icc lo hi → K ≤ Z x →
      ∀ v : V 4, (cone (g x) x).causal v →
        bil (hessian (phys g) Z x) v v ≤
          (K * fderiv ℝ t x v) * fderiv ℝ Z x v := by
  refine Eventually.exists (f := atTop) ((eventually_ge_atTop 0).and ?_)
  apply eventually_iff_near.mpr
  intro K hK
  rw [ev_forall]
  intro x
  rw [ev_imp]
  intro h
  rw [ev_imp]
  intro ht
  rw [ev_imp]
  intro hz
  rw [ev_forall]
  intro v
  rw [ev_imp]
  intro hv
  obtain ⟨z,hz',hx⟩ := near_face (h.mono fun h => ⟨h.dn.sp_ne,h.pos⟩) ht hiT
    (tendsto_atTop_mono' _ hz hK.tendsto)
  obtain ⟨⟨m,hm,hg'⟩,hd,hd0⟩ := face_est hg he (h.mono fun h => h.pos) hz' hx
  have hpos := hK.ev (eventually_gt_atTop 0)
  have hh := at_face hz'.2.1 hm hx hg' h hv (large hK) hpos hd hd0
  filter_upwards [h,hv,hpos,hh one_pos] with i h hv hk hle
  obtain ⟨ha,hb,-⟩ := h.lengths hv
  have hp := h.pos
  rw [one_mul, abs_of_nonneg (show 0 ≤ K*b x v*a x v + a x v ^ 2 / y x by positivity)] at hle
  rw [← mul_le_mul_iff_right₀ hp, h.conformal, fderiv_t, h.dZ, ← a, ← b]
  have e : dy x ⬝ᵥ v = -a x v := (neg_neg _).symm
  rw [e, even_two.neg_pow]
  rw [mul_left_comm (y x), mul_left_comm (y x), mul_inv_cancel₀ hp.ne', mul_one]
  exact sub_le_iff_le_add.mpr ((neg_le_abs _).trans hle)

end

/-! ## Applying the estimates and checking the exterior hypotheses -/

public abbrev ext (g : WP.MetricFn) (pm : V 4 → V 4) : WP.MetricFn := pullback pm (phys g)

variable {m T : ℝ} {q v : V 4} {g : WP.MetricFn} {pm : V 4 → V 4}

structure Spot (m T : ℝ) (g : WP.MetricFn) (pm : V 4 → V 4) (q : V 4)
    : Prop extends Collar.Ok m T g pm q where
  vac : StripVac 185 g (pm q)

namespace Spot

lemma raw (h : Spot m T g pm q) {k : ℕ∞ω} (hk : k ≤ 185) : Raw k g (pm q) :=
  ⟨mul_pos (Real.exp_pos _) h.height.1, h.vac.cd.of_le hk, h.vac.dn⟩

lemma one (h : Spot m T g pm q) : Raw 1 g (pm q) := h.raw (by decide)

lemma geometry (h : Spot m T g pm q) :
    Sliced (ext g pm q) ∧
      ∀ v, ((Cone.ofSlice (ext g pm q)).causal v ↔
        (cone (g (pm q)) (pm q)).causal (jacmat pm q *ᵥ v)) ∧
        ((Cone.ofSlice (ext g pm q)).time v ↔
        (cone (g (pm q)) (pm q)).time (jacmat pm q *ᵥ v)) := by
  let c := (cone (g (pm q)) (pm q)).pull (jacmat pm q)
  have hc : c.Good := h.one.dn.good.pull h.det
  have e : ext g pm q = (y (pm q))⁻¹ ^ 2 • c.g := smul_pull ..
  have hy := pow_pos (inv_pos.mpr h.one.pos) 2
  rw [e, sliced_smul_iff hy, Cone.ofSlice_smul hy, hc.slice_eq h.temporal]
  exact ⟨hc.sliced h.temporal, fun _ =>
    ⟨(c.scale_causal hy).trans (Cone.pull_causal _ h.det), Iff.rfl⟩⟩

lemma vacuum [CurvatureAPI] (h : Spot m T g pm q) : WP.VacuumAt 100 (ext g pm) q := by
  have hr := (h.raw (k := 100) (by decide)).physical
  have hp := hr.pullback (h.cd.of_le (by decide)) h.det
  refine ⟨hp.contDiffAt, ?_, ?_⟩
  · filter_upwards [hp.eventually_isSymm,
      hp.contDiffAt.continuousAt.eventually h.geometry.1.eventually_symm] with _ hs h using h hs
  · have hc := h.cd.continuousAt
    filter_upwards [hc.eventually (hr.eventually (by decide)), hc.eventually h.vac.vacuum,
      h.cd.eventually (by decide), hp.eventually (by decide)] with p hr' hv' cd hp'
    have hn := (pull_det_ne_iff.mp hp'.det_ne).2
    rw [ext, (hr'.of_le (by decide)).ricci_pullback (cd.of_le (by decide)) hn,
      pullback, hv', zero_pull]

lemma chain (h : Spot m T g pm q) {f : V 4 → ℝ}
    (hf : ContDiffAt ℝ 1 f (pm q)) (v : V 4) :
    fderiv ℝ (f ∘ pm) q v = fderiv ℝ f (pm q) (jacmat pm q *ᵥ v) := by
  rw [fderiv_comp _ (hf.differentiableAt one_ne_zero)
    (h.cd.differentiableAt (by decide)), jacmat_mulVec]
  rfl

variable {G : WP.MetricFn}

lemma label_cd (h : Spot m T g pm q) : ContDiffAt ℝ 1 (t ∘ pm) q :=
  (contDiffAt_t h.sp_ne).comp q (h.cd.of_le (by decide))

lemma inc (h : Spot m T g pm q) (he : G q = ext g pm q) (L : ℝ) :
    Half.Increasing G (Z ∘ pm) q ∧ Half.Increasing G (fun p => (t ∘ pm) p - L) q := by
  have hz := h.one.Z_diff.of_le (show (1 : ℕ∞ω) ≤ 2 from by decide)
  refine ⟨⟨hz.comp q (h.cd.of_le (by decide)), fun v hv => ?_⟩,
    h.label_cd.sub contDiffAt_const, fun v hv => ?_⟩
  · rw [he] at hv
    have ha := h.one.dn.mono_neg_dy _ ((h.geometry.2 v).1.mp hv)
    rw [neg_dotProduct] at ha
    rw [h.chain hz, h.one.dZ]
    exact mul_nonneg ha (inv_pos.mpr h.one.pos).le
  · rw [he] at hv
    rw [fderiv_sub_const, h.chain (contDiffAt_t h.sp_ne), fderiv_t]
    exact h.one.dn.mono_dt _ ((h.geometry.2 v).1.mp hv)

lemma pace [CurvatureAPI] (h : Spot m T g pm q) (he : G =ᶠ[𝓝 q] ext g pm) {K : ℝ}
    (hr : ∀ v : V 4, (cone (g (pm q)) (pm q)).causal v →
      bil (hessian (phys g) Z (pm q)) v v ≤
      (K * fderiv ℝ t (pm q) v) * fderiv ℝ Z (pm q) v) :
    Half.Pace G (Z ∘ pm) (fun p => K * (t ∘ pm) p) q := by
  have hz := h.one.Z_diff
  have hc : ContDiffAt ℝ 2 pm q := h.cd.of_le (by decide)
  have ht := h.label_cd.differentiableAt one_ne_zero
  refine ⟨hz.comp q hc, ht.const_mul _, fun v hv => ?_⟩
  rw [he.eq_of_nhds] at hv
  rw [hessian_congr he .rfl, ext, h.one.physical.hessian_pullback hc h.det hz, bil_pull,
    h.chain (hz.of_le (by decide)), fderiv_const_mul ht, _root_.smul_apply, smul_eq_mul,
    h.chain (contDiffAt_t h.sp_ne)]
  exact hr _ ((h.geometry.2 v).1.mp hv)

end Spot

open Collar (A last)

@[expose] public section

structure Room (m T : ℝ) : Prop where
  mass : 0 ≤ m
  time : 20 ≤ T
  gap : A T + 4 < Wedge.cut m

/-- Data on far bottom. Both sides oriented to the past. -/
def Bottom (m T : ℝ) (g : WP.MetricFn) (d : Data) : Prop :=
  ∀ x : V 3, x ≠ 0 → t (tx 1 x) < last m T →
    Sliced (phys g (tx 1 x)) ∧
    (sliceData (phys g) 1).flipK x = d.pullback (Wedge.mark m) x

structure Ready (m T ε C : ℝ) (g : WP.MetricFn) (pm : V 4 → V 4) : Prop extends Room m T where
  far : ∃ g₀, FarOutput 180 false (Wedge.h m) g₀ g 1 (last m T) ε C
  ok : ∀ q, Collar.Exterior T q → Collar.Ok m T g pm q

end

lemma Room.cut (h : Room m T) (ha : WP.α q ≤ 1) : Wedge.ret T q < Wedge.cut m := by
  apply lt_trans _ h.gap
  unfold WP.α LR.t at ha
  unfold Wedge.ret A
  linarith only [ha]

public lemma Room.wedge (h : Room m T) (hq : Collar.Exterior T q) : Wedge.Outer m T q :=
  ⟨h.mass, hq.1, h.cut hq.2⟩

namespace Ready

variable {ε C : ℝ}

lemma spot (h : Ready m T ε C g pm) (hq : Collar.Exterior T q) : Spot m T g pm q := by
  obtain ⟨_, hf⟩ := h.far
  have s := h.ok q hq
  exact ⟨s, hf.vac _ s.sp_ne s.height s.label⟩

public lemma outer [Wedge.Chart] [FrameAPI] [CurvatureAPI] [ConformalAPI]
    (h : Ready m T ε C g pm) (he : Edge (last m T) g)
    {d : Data} {G : WP.MetricFn} (sol : WP.Global T d (ext g pm) G) :
    ∃ Z w, Half.Outer T G WP.α Z w := by
  let L := Wedge.tA m (A T)
  have out {p : V 4} (ht : T ≤ p 0) (ha : WP.α p ≤ 0) : Collar.Exterior T p :=
    ⟨ht, ha.trans zero_le_one⟩
  refine ⟨Z ∘ pm, fun p => t (pm p) - L, ?_, ?_, ?_, ?_⟩
  · intro c
    have hp := eventually_inf_principal.mp ((Wedge.Chart.tendsto_y_inv m T).eventually
      (ge_mem_nhds (Real.exp_pos (-c))))
    filter_upwards [hp] with p hp ht ha
    have s := h.spot (out ht ha)
    exact le_neg.mpr ((Real.log_le_iff_le_exp s.one.pos).mpr
      (s.y.le.trans (hp (h.wedge (out ht ha)))))
  · intro p ht ha
    exact (h.spot (out ht ha)).inc (sol.agree p ht ha).eq_of_nhds L
  · intro p ht ha
    have s := h.spot (out ht ha)
    rw [sub_neg]
    exact lt_iff_le_and_ne.trans ((and_congr s.outer (not_congr s.seam)).trans
      lt_iff_le_and_ne.symm)
  · intro w₀
    have lt : A T < A T + 4 := lt_add_of_pos_right _ (by norm_num)
    have hL : L < last m T := Wedge.Chart.tA_strictMonoOn h.mass (lt.trans h.gap) h.gap lt
    obtain ⟨_, hf⟩ := h.far
    obtain ⟨K, hK, hr⟩ := rate (hf.sky.mono (by decide) one_pos le_rfl le_rfl le_rfl)
      he (w₀ + L) L hL
    refine ⟨fun p => K * t (pm p), K, K * L, fun p ht ha hw hz => ?_⟩
    have s := h.spot (out ht ha)
    have hl : t (pm p) ≤ L := s.outer.mpr ha
    exact ⟨mul_le_mul_of_nonneg_left hl hK, s.pace (sol.agree p ht ha)
      (hr _ s.one ⟨(le_sub_iff_add_le.mp hw), hl⟩ hz)⟩

lemma lane (q v : V 4) : HasDerivAt (fun s : ℝ => q + s • v) v 0 := by
  simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add q

lemma near_lane (q v : V 4) : Tendsto (fun s : ℝ => q + s • v) (𝓝[>] 0) (𝓝 q) := by
  simpa [ContinuousWithinAt] using (lane q v).continuousAt.continuousWithinAt (s := Ioi 0)

lemma slope {f : V 4 → ℝ} (hf : DifferentiableAt ℝ f q) (v : V 4) :
    Tendsto (fun s : ℝ => s⁻¹ * (f (q + s • v) - f q)) (𝓝[>] 0) (𝓝 (fderiv ℝ f q v)) := by
  have h := HasFDerivAt.comp_hasDerivAt_of_eq 0 hf.hasFDerivAt (lane q v) (by simp)
  simpa using h.tendsto_slope_zero_right

lemma lane_time (hq : T ≤ q 0) (hv : 0 ≤ v 0) {s : ℝ} (hs : 0 < s) : T ≤ (q + s • v) 0 :=
  hq.trans (le_add_of_nonneg_right (mul_nonneg hs.le hv))

lemma seam (h : Ready m T ε C g pm) (ht : T ≤ q 0) (ha : WP.α q = 0) :
    (Cone.ofSlice (ext g pm q)).mono (grad WP.α q) := by
  have s := h.spot ⟨ht, ha.le.trans zero_le_one⟩
  refine s.geometry.1.good.mono_iff_forall_time.mpr fun v hv => ?_
  have hw : 0 < fderiv ℝ (t ∘ pm) q v := by
    rw [s.chain (contDiffAt_t s.sp_ne), fderiv_t]
    have n := s.one.dn
    refine n.good.mono_dot_pos n.mono_dt ?_ ((s.geometry.2 v).2.mp hv)
    intro e
    have hn := n.pos
    unfold bil at hn
    rw [e, zero_dotProduct] at hn
    exact lt_irrefl _ hn
  rw [dotProduct_comm]
  have spne : sp q ≠ 0 := by
    apply rad_pos_iff.mp
    unfold WP.α LR.t at ha
    linarith only [h.time, ht, ha]
  have hd : DifferentiableAt ℝ WP.α q :=
    ((differentiableAt_apply ..).sub ((differentiableAt_rad spne).comp q
      differentiable_sp.differentiableAt)).sub_const _
  suffices 0 ≤ fderiv ℝ WP.α q v by rw [fderiv_apply_eq_sum_pd] at this; exact this
  apply ge_of_tendsto (slope hd v)
  filter_upwards [self_mem_nhdsWithin,
    (slope (s.label_cd.differentiableAt one_ne_zero) v).eventually (lt_mem_nhds hw),
    ((Half.continuous_α.continuousAt.tendsto.comp (near_lane q v)).eventually
      (ge_mem_nhds (ha.trans_lt one_pos)))] with r (hr : 0 < r) hw' ha'
  have sp := h.ok _ ⟨lane_time ht ((Cone.ofSlice_time ..).mp hv).2.le hr, ha'⟩
  rw [ha, sub_zero]
  refine mul_nonneg (inv_nonneg.mpr hr.le) (le_of_not_gt fun hn => ?_)
  have hp := (sp.outer.mpr hn.le).trans_eq (s.seam.mpr ha).symm
  exact hw'.not_ge (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr.le) (sub_nonpos.mpr hp))

public lemma exterior [Wedge.Chart] [CurvatureAPI] [SecondAPI]
    (h : Ready m T ε C g pm) {d : Data} {σ : V 3 → V 3}
    (hb : Bottom m T g d)
    (hl : ∀ x : V 3, WP.α (tx T x) ≤ 1 → σ =ᶠ[𝓝 x] Wedge.label m) :
    WP.Ext T (d.pullback σ) (ext g pm) := by
  refine ⟨fun _ ht ha => (h.spot ⟨ht, ha⟩).vacuum, ?_, fun _ => h.seam⟩
  intro x ha
  let q := tx T x
  have s : Spot m T g pm q := h.spot ⟨le_refl T, ha⟩
  have near : ∀ᶠ p : V 4 in 𝓝 q, pm p = Wedge.inv m T p ∧
      (T ≤ p 0 → Wedge.Outer m T p) := by
    have hc : Continuous (Wedge.ret T) :=
      ((continuous_apply 0).sub (continuous_rad.comp continuous_sp)).sub continuous_const
    exact (s.bottom rfl).and
      ((hc.continuousAt.eventually (gt_mem_nhds (h.cut ha))).mono
        fun _ hp ht => ⟨h.mass, ht, hp⟩)
  let ψ : V 3 → V 3 := fun x => sp (Wedge.inv m T (tx T x))
  have eqs : ∀ᶠ z in 𝓝 x, pm (tx T z) = tx 1 (ψ z) ∧ Wedge.mark m (ψ z) = σ z := by
    filter_upwards [(continuous_const.tx continuous_id).continuousAt.eventually near,
      hl x ha] with z ⟨hz, hw⟩ hm
    obtain ⟨ht, hl'⟩ := (hw (le_refl T)).invFacts.bottom rfl
    dsimp only [id_eq] at hz hw ht hl'
    rw [sp_tx] at hl'
    refine ⟨?_, hl'.trans hm.symm⟩
    rw [hz, ← ht]
    exact (tx_sp _).symm
  have he : pm ∘ tx T =ᶠ[𝓝 x] tx 1 ∘ ψ := eqs.mono fun _ => And.left
  have e : pm q = tx 1 (ψ x) := he.eq_of_nhds
  have hψ : Wedge.End m (ψ x) := (near.self_of_nhds.2 (le_refl T)).invFacts.zone.1
  have hd := s.cd.differentiableAt (by decide)
  have neg : jacmat pm q 0 0 < 0 := by
    have ne := s.det
    rw [(sliceJac hd he).det] at ne
    refine lt_of_le_of_ne ?_ (left_ne_zero_of_mul ne)
    change pd 0 pm q 0 ≤ 0
    rw [← pd_apply hd]
    apply le_of_tendsto (slope ((differentiableAt_apply ..).comp q hd) (Pi.single 0 1))
    filter_upwards [self_mem_nhdsWithin, (near_lane _ (Pi.single 0 1)).eventually near] with r (hr : 0 < r)
      ⟨hr', hw⟩
    apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr.le)
    rw [sub_nonpos, Function.comp_apply, Function.comp_apply, hr', e, tx_zero]
    exact (hw (lane_time (q := q) (le_refl T) (by simp) hr)).invFacts.high
  obtain ⟨hs, heq⟩ := hb (ψ x) hψ.ne_zero (by rw [← e]; exact s.label)
  have hg := s.one.physical
  rw [e] at hg
  rw [ext, sliceData_pullback_neg hg hs (s.cd.of_le (by decide)) he s.det neg,
    Data.pullback_congr heq, ← Data.pullback_comp _
      (hψ.markFacts.smooth.cd.differentiableAt (by decide)) (differentiableAt_of_slice hd he)]
  exact Data.pullback_congr_right d (eqs.mono fun _ => And.right)

end Ready
end Exterior

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Past
