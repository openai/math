module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.EgDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.SymbolBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.SignRay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution.ManODEEvolution
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Forced Hamiltonian transport with skew commutator

For V.D1.3. Along one ray segment with flow bounds (no assumption on neighbors),
we prove the symbol estimates for the Duhamel solution. Pull all data
back to the fixed unit interval where the amplitude is a fundamental
matrix. Its parameter jets are bounded by variation of constants
(unitary base) by induction.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Transport

set_option autoImplicit false

noncomputable section

open Micro.Extensions
open scoped Extensions.Matrix Ultra.Grow

open Ultra Micro Set Filter Function MeasureTheory
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed Micro.FastC
sb_fix_matrix

variable {n : ℕ} {E X I : Type} [Fintype I] [DecidableEq I]
local notation "M" => Matrix I I ℂ
local notation "Z" => PS n

section Qual

variable {h : ℝ → PS n → ℝ} {K b : ℝ → MSym n I I} {a : MSym n I I}
variable {s t r : ℝ} {z : PS n} (H : Hamilton univ 3 h)

theorem ham (hh : HPath univ 4 1 h) : Hamilton univ 3 h :=
  ⟨isOpen_univ, isPreconnected_univ, by decide, hh⟩

include H

theorem oneCd (hz : z.2 ≠ 0) :
    ContDiffAt ℝ 1 (fun w : (ℝ × Z) × ℝ => ray h w.1.1 w.1.2 w.2) ((t,z), r) :=
  ((H.cd_ray (mem_univ t) hz (mem_univ r)).of_le H.one').comp ((t,z),r)
    (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))

/-- Vanishing near intermediate state persists. Handles final frequency zero
via compactness of Directions and homogeneity. -/
theorem miss {P : ℝ × Z → Prop}
    (h₀ : ∀ x, ∀ᶠ u in 𝓝 (r, x, 0), P u)
    (hm : z.2 ≠ 0 → ∀ᶠ u in 𝓝 (r, ray h t z r), P u) :
    ∀ᶠ w : (ℝ × Z) × ℝ in 𝓝 ((t,z),r), w.1.2.2 ≠ 0 →
      P (w.2, ray h w.1.1 w.1.2 w.2) := by
  by_cases hz : z.2 ≠ 0
  · exact (((continuousAt_snd.prodMk (oneCd H hz).continuousAt).eventually (hm hz))).mono
      fun _ hu _ => hu
  rw [not_ne_iff] at hz
  let q (w : (ℝ × Z) × ℝ) (v : V n) := ray h w.1.1 (w.1.2.1, v) w.2
  suffices ∀ᶠ w in 𝓝 ((t,z),r), ∀ v ∈ Metric.sphere 0 1,
      P (w.2, dilPhase ‖w.1.2.2‖ (q w v)) by
    filter_upwards [this] with w hw
    intro hw₀
    have hw' := norm_pos_iff.mpr hw₀
    let v := ‖w.1.2.2‖⁻¹ • w.1.2.2
    have hv : ‖v‖ = 1 := by simp [v, norm_smul, hw'.ne']
    have hv₀ : (w.1.2.1,v).2 ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
    specialize hw v (by simpa [Metric.mem_sphere])
    dsimp only [q] at hw
    rw [← H.ray_dil trivial hv₀ trivial hw'] at hw
    simpa only [dilPhase, v, smul_inv_smul₀ hw'.ne'] using hw
  refine (isCompact_sphere ..).eventually_forall_of_forall_eventually fun v hv => ?_
  have hv₀ : (z.1,v).2 ≠ 0 := by
    rintro (rfl : v = 0)
    simp at hv
  have hq : ContinuousAt (uncurry q) (((t,z),r),v) :=
    (oneCd (t := t) (r := r) H hv₀).continuousAt.comp
      (f := fun x : ((ℝ × Z) × ℝ) × V n => ((x.1.1.1, x.1.1.2.1, x.2), x.1.2)) (x := (((t,z),r),v))
      ((continuousAt_fst.fst.fst.prodMk
        (continuousAt_fst.fst.snd.fst.prodMk continuousAt_snd)).prodMk continuousAt_fst.snd)
  refine (continuousAt_fst.snd.prodMk (hq.fst.prodMk
    (continuousAt_fst.fst.snd.snd.norm.smul hq.snd))).eventually ?_
  change ∀ᶠ u in 𝓝 (r, (uncurry q (((t,z),r),v)).1, ‖z.2‖ • (uncurry q (((t,z),r),v)).2), P u
  simpa only [hz, norm_zero, zero_smul] using h₀ (uncurry q (((t,z),r),v)).1

theorem miss_fixed [Zero E] {a : Z → E} (ha₀ : ∀ x, (x, 0) ∉ tsupport a)
    (hm : z.2 ≠ 0 → ray h t z s ∉ tsupport a) :
    ∀ᶠ w in 𝓝 (t,z), w.2.2 ≠ 0 → a (ray h w.1 w.2 s) = 0 :=
  (continuousAt_id.prodMk continuousAt_const).eventually (miss H (P := fun u => a u.2 = 0)
    (fun x => continuousAt_snd.eventually (notMem_tsupport_iff_eventuallyEq.mp (ha₀ x)))
    (fun hz => continuousAt_snd.eventually (notMem_tsupport_iff_eventuallyEq.mp (hm hz))))

theorem adv_supp [Zero E] {a : Z → E} (ha₀ : ∀ x, (x, 0) ∉ tsupport a)
    (hz : (t, z) ∈ tsupport (uncurry (advect h s a))) :
    z.2 ≠ 0 ∧ ray h t z s ∈ tsupport a := by
  contrapose hz
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_
  filter_upwards [miss_fixed H ha₀ (fun h h' => hz ⟨h, h'⟩)] with w hw
  simp only [uncurry, advect, Pi.zero_apply, ite_eq_left_iff]
  exact hw

theorem res_supp (ha₀ : ∀ x, (x, 0) ∉ tsupport a)
    (hb₀ : ∀ r ∈ uIcc s t, ∀ x, (r, x, 0) ∉ tsupport (uncurry b))
    (hz : (t, z) ∈ tsupport (uncurry (respond h K s a b))) :
    z.2 ≠ 0 ∧ (ray h t z s ∈ tsupport a ∨
      ∃ r ∈ uIcc s t, (r, ray h t z r) ∈ tsupport (uncurry b)) := by
  contrapose hz
  have ha := miss_fixed H ha₀ (fun h h' => hz ⟨h, .inl h'⟩)
  have hb : ∀ᶠ w in 𝓝 (t,z), ∀ r ∈ uIcc s w.1,
      w.2.2 ≠ 0 → b r (ray h w.1 w.2 r) = 0 := by
    refine Evolution.eventually_uIcc tendsto_const_nhds continuousAt_fst fun r hr => ?_
    rw [← nhds_prod_eq]
    exact miss H (P := fun u => uncurry b u = 0)
      (fun x => notMem_tsupport_iff_eventuallyEq.mp (hb₀ r hr x))
      (fun h => notMem_tsupport_iff_eventuallyEq.mp (fun h' => hz ⟨h, .inr ⟨r, hr, h'⟩⟩))
  refine notMem_tsupport_iff_eventuallyEq.mpr ?_
  filter_upwards [ha, hb] with w ha hb
  simp only [uncurry, respond, Pi.zero_apply, ite_eq_left_iff]
  intro hw
  simp only [raySim, ha hw, mul_zero, zero_mul, zero_add]
  exact (intervalIntegral.integral_congr (g := fun _ => 0) fun r hr => by
    simp only [hb r hr hw, mul_zero, zero_mul]).trans (intervalIntegral.integral_zero ..)

omit H [DecidableEq I] in
theorem deck {a : Z → E} (ha : XPer a) (m : Λ n) (w : Z) :
    a (deckPhase m w) = a w :=
  ha _ _ m

theorem adv_deck [Zero E] {a : Z → E} (ha : XPer a) (s t : ℝ) :
    XPer (advect h s a t) := by
  intro ξ x m
  dsimp only [advect]
  split
  · rfl
  · change a (ray h t (deckPhase m (x,ξ)) s) = _
    rw [H.ray_deck trivial (by assumption) trivial, deck ha]

/-- Use only the base trajectory to evaluate `raySim`. -/
def carry (k : ℝ → M) (s t : ℝ) (c : M) : M :=
  ampAlong k s t * c * ampAlong k t s

theorem form (hz : z.2 ≠ 0) :
    let γ := ray h t z
    let k := fun r => K r (γ r)
    respond h K s a b t z =
      carry k s t (a (γ s)) + ∫ r in s..t, carry k r t (b r (γ r)) := by
  simp only [respond, ite_eq_right hz, raySim, rayAmp, H.ray_ray trivial hz trivial trivial, carry]

theorem res_deck (hK : ∀ r, XPer (K r)) (ha : XPer a) (hb : ∀ r, XPer (b r)) (s t : ℝ) :
    XPer (respond h K s a b t) := by
  intro ξ x m
  by_cases hz : (x,ξ).2 = 0
  · change ξ = 0 at hz
    simp [hz, respond]
  change respond _ _ _ _ _ _ (deckPhase m (x,ξ)) = _
  simp only [form H (show (deckPhase m (x,ξ)).2 ≠ 0 from hz), form H hz,
    H.ray_deck trivial hz trivial, deck (hK _), deck ha, deck (hb _)]

theorem advection [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Z → E}
    (hz : z.2 ≠ 0) (ha : ContDiffAt ℝ 1 a (ray h t z s)) :
    hTime (advect h s a) t z + hamApply (h t) (advect h s a t) z = 0 := by
  have hc : ContDiffAt ℝ 1 (uncurry (advect h s a)) (t,z) := by
    refine ((ha.comp ((t,z),s) (oneCd H hz)).comp (t,z)
      (contDiffAt_id.prodMk (contDiffAt_const (c := s)))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.snd.eventually_ne hz] with w hw
    exact ite_eq_right hw
  refine (H.ray_advect_self trivial hz (hc.differentiableAt one_ne_zero)).unique ?_
  simp only [advect, ite_eq_right (H.ray_ne trivial hz trivial), H.ray_ray trivial hz trivial trivial]
  exact hasDerivAt_const ..

end Qual

/-! ### Rescale to unit time -/

variable [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "T" => Icc (0 : ℝ) 1

theorem left : 0 ∈ T := left_mem_Icc.mpr zero_le_one
theorem right : 1 ∈ T := right_mem_Icc.mpr zero_le_one
theorem conn : IsPreconnected T := isPreconnected_Icc

def seg (s t r : ℝ) := s + (t-s)*r

theorem maps {s t : ℝ} : MapsTo (seg s t) T (uIcc s t) := by
  intro r hr
  rw [seg, mul_comm]
  exact (convex_uIcc ..).add_smul_sub_mem left_mem_uIcc right_mem_uIcc hr

theorem unitize (f : ℝ → E) (s t : ℝ) :
    (∫ r in s..t, f r) = ∫ r in T, (t-s) • f (seg s t r) := by
  rw [integral_smul, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  simpa only [seg, mul_zero, add_zero, mul_one, add_sub_cancel] using
    (intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1) f (t-s) s).symm

def evol (k : ℝ → M) (s : ℝ) (x : M) (f : ℝ → M) (t : ℝ) : M :=
  carry k s t x + ∫ r in s..t, carry k r t (f r)

def unit (k : ℝ → M) (x : M) (f : ℝ → M) : M :=
  carry k 0 1 x + ∫ r in T, carry k r 1 (f r)

theorem scaled {k : ℝ → M} (x : M) (f : ℝ → M) {s t : ℝ}
    (hk : ContinuousOn k (uIcc s t)) :
    evol k s x f t =
      unit (fun r => (t-s) • k (seg s t r)) x (fun r => (t-s) • f (seg s t r)) := by
  let k' r := (t-s) • k (seg s t r)
  have hd (r) : HasDerivWithinAt (seg s t) (t-s) T r := by
    simpa only [mul_one] using! (((hasDerivAt_id' r).const_mul (t-s)).const_add s).hasDerivWithinAt
  have hc : ContinuousOn k' T :=
    (continuousOn_const (c := t-s)).smul (hk.comp (fun r _ => (hd r).continuousWithinAt) maps)
  have amp {r u} (hr : r ∈ T) (hu : u ∈ T) :
      ampAlong k' r u = ampAlong k (seg s t r) (seg s t u) := by
    refine ampAlong_eq conn hc (g := ampAlong k (seg s t r) ∘ seg s t)
      (fun v hv => ?_) hr (ampAlong_self ..) hu
    rw [show k' v = (t-s) • k (seg s t v) from rfl, smul_mul_assoc]
    exact (ampAlong_hasDerivWithinAt isPreconnected_uIcc hk (maps hr) (maps hv)).scomp _ (hd _) maps
  have ep : seg s t 1 = t := by simp [seg]
  have beg : seg s t 0 = s := by simp [seg]
  rw [evol, unitize, unit]
  refine congrArg₂ (· + ·) ?_ (setIntegral_congr_fun measurableSet_Icc (fun r hr => ?_))
  · rw [carry, carry, amp left right, amp right left, ep, beg]
  · rw [carry, carry, amp hr right, amp right hr, ep, mul_smul_comm, smul_mul_assoc]

section CD
variable [CompleteSpace X] {k : X → ℝ → Matrix I I ℂ}
variable {x : X} {j : ℕ∞ω} {U : Set ℝ}

theorem cdAmp {s t : X → ℝ}
    (hj : 1 ≤ j) (hj' : j ≠ ω) (hU : IsPreconnected U)
    (hk : ∀ r ∈ U, ContDiffAt ℝ j (uncurry k) (x,r))
    (cs : ContDiffAt ℝ j s x) (ct : ContDiffAt ℝ j t x)
    (hs : s x ∈ U) (ht : t x ∈ U) :
    ContDiffAt ℝ j (fun y => ampAlong (k y) (s y) (t y)) x :=
  contDiffAt_ampAlong hj hj' cs ct fun r hr => hk r (hU.ordConnected.uIcc_subset hs ht hr)

theorem cdCarry {s t : X → ℝ} {a : X → M}
    (hj : 1 ≤ j) (hj' : j ≠ ω) (hU : IsPreconnected U)
    (hk : ∀ r ∈ U, ContDiffAt ℝ j (uncurry k) (x,r))
    (cs : ContDiffAt ℝ j s x) (ct : ContDiffAt ℝ j t x)
    (hs : s x ∈ U) (ht : t x ∈ U)
    (ha : ContDiffAt ℝ j a x) :
    ContDiffAt ℝ j (fun y => carry (k y) (s y) (t y) (a y)) x :=
  ((cdAmp hj hj' hU hk cs ct hs ht).cmat_mul ha).cmat_mul (cdAmp hj hj' hU hk ct cs ht hs)

attribute [irreducible] carry

theorem cdInside {f : X → ℝ → M} (hj : 1 ≤ j) (hj' : j ≠ ω)
    (hk : ∀ r ∈ T, ContDiffAt ℝ j (uncurry k) (x,r))
    {r : ℝ} (hr : r ∈ T) (hf : ContDiffAt ℝ j (uncurry f) (x,r)) :
    ContDiffAt ℝ j (fun w : X × ℝ => carry (k w.1) w.2 1 (f w.1 w.2)) (x,r) :=
  cdCarry (s := Prod.snd) (a := fun w : X × ℝ => f w.1 w.2) (x := (x,r))
    (t := fun _ => 1) (k := fun w : X × ℝ => k w.1) hj hj' conn (fun v hv =>
      (hk v hv).comp (g := uncurry k) (f := fun w : (X × ℝ) × ℝ => (w.1.1,w.2)) ((x,r),v)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd))
    contDiffAt_snd contDiffAt_const hr right hf

theorem cdUnit {f : X → ℝ → M} {a : X → M}
    (hk : ∀ r ∈ T, ContDiffAt ℝ 1 (uncurry k) (x,r))
    (ha : ContDiffAt ℝ 1 a x)
    (hf : ∀ r ∈ T, ContDiffAt ℝ 1 (uncurry f) (x,r)) :
    ContDiffAt ℝ 1 (fun y => unit (k y) (a y) (f y)) x :=
  (cdCarry le_rfl (by simp) conn hk (contDiffAt_const (c := 0)) (contDiffAt_const (c := 1)) left right ha).add
    (contDiffAt_setIntegral_compact isCompact_Icc
      (fun r hr => cdInside le_rfl (by simp) hk hr (hf r hr)) (by simp))

end CD

section
variable {h : ℝ → PS n → ℝ} {K b : ℝ → MSym n I I} {a : MSym n I I}
variable {s t r : ℝ} {z : PS n}

def push (s : ℝ) (h : ℝ → Z → ℝ) (K : ℝ → MSym n I I)
    (w : ℝ × Z) (u : ℝ) : M :=
  let r := seg s w.1 u
  (w.1-s) • K r (ray h w.1 w.2 r)

def along (h : ℝ → Z → ℝ) (K : ℝ → MSym n I I)
    (w : ℝ × Z) (u : ℝ) : M :=
  K u (ray h w.1 w.2 u)

omit [DecidableEq I] in
theorem smooth (H : Hamilton univ 3 h) (hz : z.2 ≠ 0)
    (hK : ContDiffAt ℝ 1 (uncurry K) (r, ray h t z r)) :
    ContDiffAt ℝ 1 (uncurry (along h K)) ((t,z),r) :=
  hK.comp (g := uncurry K) ((t,z),r) (contDiffAt_snd.prodMk (oneCd H hz))

theorem expansion (H : Hamilton univ 3 h) (hz : z.2 ≠ 0)
    (hK : ∀ r ∈ uIcc s t, ContDiffAt ℝ 1 (uncurry K) (r, ray h t z r)) :
    uncurry (respond h K s a b) =ᶠ[𝓝 (t,z)] fun w =>
      unit (push s h K w) (a (ray h w.1 w.2 s)) (push s h b w) := by
  have hc : ∀ᶠ w in 𝓝 (t,z), ∀ r ∈ uIcc s w.1, ContinuousAt (along h K w) r := by
    refine Evolution.eventually_uIcc tendsto_const_nhds continuousAt_fst fun r hr => ?_
    rw [← nhds_prod_eq]
    filter_upwards [(smooth H hz (hK r hr)).eventually (by simp)] with y hy
    exact (hy.comp y.2 ((contDiffAt_const (c := y.1)).prodMk contDiffAt_id)).continuousAt
  filter_upwards [hc, continuousAt_snd.snd.eventually_ne hz] with w hc hw
  exact (form H hw).trans (scaled _ (along h b w) (fun r hr => (hc r hr).continuousWithinAt))

omit [DecidableEq I] in
theorem pushCd (H : Hamilton univ 3 h) (hz : z.2 ≠ 0)
    (hK : ∀ r ∈ uIcc s t, ContDiffAt ℝ 1 (uncurry K) (r, ray h t z r))
    (u : ℝ) (hu : u ∈ T) :
    ContDiffAt ℝ 1 (uncurry (push s h K)) ((t,z),u) := by
  have hc : ContDiffAt ℝ 1 (fun w : (ℝ × Z) × ℝ => (w.1, seg s w.1.1 w.2)) ((t,z),u) :=
    contDiffAt_fst.prodMk (contDiffAt_const.add
      ((contDiffAt_fst.fst.sub contDiffAt_const).mul contDiffAt_snd))
  exact (contDiffAt_fst.fst.sub (contDiffAt_const (c := s))).smul
    ((smooth H hz (hK _ (maps hu))).comp (g := uncurry (along h K)) ((t,z),u) hc)

end

/-! ### Equation -/

/-- Identify derivative by differentiating a conjugated Duhamel identity.
Multiplying through on the right avoids differentiating in initial time. -/
theorem evol_deriv {k f : ℝ → M} {s t : ℝ} {x d : M}
    (hk : ∀ r ∈ uIcc s t, ContDiffAt ℝ 1 k r)
    (hf : ∀ r ∈ uIcc s t, ContDiffAt ℝ 1 f r)
    (hd : HasDerivAt (evol k s x f) d t) :
    d = k t * evol k s x f t - evol k s x f t * k t + f t := by
  let good := {r | ContDiffAt ℝ 1 k r ∧ ContDiffAt ℝ 1 f r}
  let U := connectedComponentIn (interior good) t
  have ho : IsOpen U := isOpen_interior.connectedComponentIn
  have hc : IsPreconnected U := isPreconnected_connectedComponentIn
  have hg : U ⊆ good := (connectedComponentIn_subset ..).trans interior_subset
  have hU : uIcc s t ⊆ U :=
    isPreconnected_uIcc.subset_connectedComponentIn right_mem_uIcc
      (fun r hr => mem_interior_iff_mem_nhds.mpr
        (((hk r hr).eventually (by simp)).and ((hf r hr).eventually (by simp))))
  have hs := hU left_mem_uIcc
  have ht := hU right_mem_uIcc
  have ck : ContinuousOn k U := fun _ h => (hg h).1.continuousAt.continuousWithinAt
  let g v r := carry k r v (f r)
  have cg {v} (hv : v ∈ U) : ContinuousOn (g v) U := fun r hr =>
    (cdCarry (k := fun _ => k) le_rfl (by simp) hc
      (fun u hu => (hg hu).1.comp (r,u) contDiffAt_snd)
      contDiffAt_id (contDiffAt_const (c := v)) hr hv (hg hr).2).continuousAt.continuousWithinAt
  let y v := carry k s t x + ∫ r in s..v, g t r
  have dy : HasDerivAt y (f t) t :=
    (show g t t = f t from by simp [g, carry, ampAlong_self]) ▸
      (intervalIntegral.integral_hasDerivAt_right ((cg ht).mono hU).intervalIntegrable
        ((cg ht).stronglyMeasurableAtFilter ho _ ht) ((cg ht).continuousAt (ho.mem_nhds ht))).const_add _
  have dp := (ampAlong_hasDerivWithinAt hc ck ht ht).hasDerivAt (ho.mem_nhds ht)
  have he : (fun v => evol k s x f v * ampAlong k t v) =ᶠ[𝓝 t]
      fun v => ampAlong k t v * y v := by
    filter_upwards [ho.mem_nhds ht] with v hv
    have comm {r} (hr : r ∈ U) (m : M) :
        carry k r v m * ampAlong k t v = ampAlong k t v * carry k r t m := by
      rw [carry, carry, mul_assoc, ampAlong_cocycle hc ck ht hv hr,
        ← ampAlong_cocycle hc ck hr ht hv]
      simp only [mul_assoc]
    have sub := hc.ordConnected.uIcc_subset hs hv
    dsimp only [y]
    rw [evol, add_mul, mul_add, comm hs]
    congr 1
    let R : M →L[ℝ] M := cmatMulL.flip (ampAlong k t v)
    let L : M →L[ℝ] M := cmatMulL (ampAlong k t v)
    change R (∫ r in s..v, g v r) = L (∫ r in s..v, g t r)
    rw [← R.intervalIntegral_comp_comm ((cg hv).mono sub).intervalIntegrable,
      ← L.intervalIntegral_comp_comm ((cg ht).mono sub).intervalIntegrable]
    exact intervalIntegral.integral_congr fun r hr => comm (sub hr) (f r)
  have deq := (hd.cmat_mul dp).unique ((dp.cmat_mul dy).congr_of_eventuallyEq he)
  rw [ampAlong_self, mul_one, mul_one, one_mul, show y t = evol k s x f t from rfl] at deq
  rw [sub_add_eq_add_sub, eq_sub_iff_add_eq]
  exact deq

theorem equation {h : ℝ → Z → ℝ} {K b : ℝ → MSym n I I} {a : MSym n I I}
    {s t : ℝ} {z : Z} (H : Hamilton univ 3 h) (hz : z.2 ≠ 0)
    (hK : ∀ r ∈ uIcc s t, ContDiffAt ℝ 1 (uncurry K) (r, ray h t z r))
    (ha : ContDiffAt ℝ 1 a (ray h t z s))
    (hb : ∀ r ∈ uIcc s t, ContDiffAt ℝ 1 (uncurry b) (r, ray h t z r)) :
    hTime (respond h K s a b) t z + hamApply (h t) (respond h K s a b t) z =
      K t z * respond h K s a b t z - respond h K s a b t z * K t z + b t z := by
  have cd : ContDiffAt ℝ 1 (uncurry (respond h K s a b)) (t,z) :=
    (cdUnit (pushCd H hz hK)
      ((ha.comp ((t,z),s) (oneCd H hz)).comp (t,z)
        (contDiffAt_id.prodMk (contDiffAt_const (c := s))))
      (pushCd H hz hb)).congr_of_eventuallyEq (expansion H hz hK)
  let k := along h K (t,z)
  let f := along h b (t,z)
  let x := a (ray h t z s)
  have e : (fun v => respond h K s a b v (ray h t z v)) = evol k s x f := by
    ext v : 1
    simp only [form H (H.ray_ne trivial hz trivial), H.ray_ray trivial hz trivial trivial]
    rfl
  have hd := H.ray_advect_self trivial hz (cd.differentiableAt one_ne_zero)
  rw [e] at hd
  have hk : k t = K t z := by simp [k, along]
  have hf : f t = b t z := by simp [f, along]
  have ey : evol k s x f t = respond h K s a b t z := (form H hz).symm
  rw [← hk, ← hf, ← ey]
  apply evol_deriv _ _ hd
  · exact fun r hr => (smooth H hz (hK r hr)).comp r
      ((contDiffAt_const (c := (t,z))).prodMk contDiffAt_id)
  · exact fun r hr => (smooth H hz (hb r hr)).comp r
      ((contDiffAt_const (c := (t,z))).prodMk contDiffAt_id)

/-! ### Variation of constants about a skew generator -/

theorem voc {k l : ℝ → M} (hk : ContinuousOn k T) (hsk : ∀ r ∈ T, (k r)ᴴ = -k r)
    (hl : ContinuousOn l T) {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    (∫ r in s..t, (ampAlong k s r)ᴴ * ((l r - k r) * ampAlong l s r)) =
      (ampAlong k s t)ᴴ * ampAlong l s t - 1 := by
  let A := ampAlong k s
  let B := ampAlong l s
  let f r := (A r)ᴴ * B r
  let g r := (A r)ᴴ * ((l r - k r) * B r)
  have hd (r) (hr : r ∈ T) : HasDerivWithinAt f (g r) T r := by
    have h := (ampAlong_hasDerivWithinAt conn hk hs hr).cmat_star.cmat_mul
      (ampAlong_hasDerivWithinAt conn hl hs hr)
    rw [Matrix.conjTranspose_mul, hsk r hr, mul_assoc, ← mul_add, ← add_mul,
      neg_add_eq_sub] at h
    exact h
  have ca : ContinuousOn A T :=
    fun _ h => (ampAlong_hasDerivWithinAt conn hk hs h).continuousWithinAt
  have cb : ContinuousOn B T :=
    fun _ h => (ampAlong_hasDerivWithinAt conn hl hs h).continuousWithinAt
  have cg : ContinuousOn g T := ca.star.mul ((hl.sub hk).mul cb)
  have sub := conn.ordConnected.uIcc_subset hs ht
  have fs : f s = 1 := by simp [f, A, B, ampAlong_self]
  rw [← fs]
  exact intervalIntegral.integral_eq_sub_of_hasDeriv_right (f := f) (f' := g)
    (fun r hr => (hd r (sub hr)).continuousWithinAt.mono sub)
    (fun r hr => ((hd r (sub (Ioo_subset_Icc_self hr))).hasDerivAt
      (mem_of_superset (Icc_mem_nhds hr.1 hr.2) sub)).hasDerivWithinAt)
    (cg.mono sub).intervalIntegrable

theorem amp_unitary {k : ℝ → M} (hk : ContinuousOn k T) (hsk : ∀ r ∈ T, (k r)ᴴ = -k r)
    {s t : ℝ} (hs : s ∈ T) (ht : t ∈ T) :
    (ampAlong k s t)ᴴ * ampAlong k s t = 1 :=
  sub_eq_zero.mp (by rw [← voc hk hsk hk hs ht]; simp)

theorem unitary_bound (m : M) (hm : mᴴ * m = 1) : ‖m‖ ≤ 1 := by
  refine (Matrix.norm_le_iff zero_le_one).mpr fun i j => ?_
  have h := congrArg (fun a => (a j j).re) hm
  have h' : ∑ k, ‖m k j‖ ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq] using h
  exact le_of_sq_le_sq (by
    rw [one_pow, ← h']
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖m k j‖) (Finset.mem_univ i)) zero_le_one

/-! ### Parameter jet bound for the fundamental matrix -/

variable {b : Budget} {A : Hy ℝ} {x : Hy X}

omit [DecidableEq I] in
/-- High derivative on second input prevented by vanishing of first input. -/
theorem gain {f g : Hy (X → M)} {j : ℕ}
    (hf : JetAt b j.succ 1 f x) (hv : Ev (f x = 0))
    (hg : JetAt b j 1 g x) (hc : Ev (ContDiffAt ℝ j.succ g x)) :
    JetAt b j.succ 1 (fun y => f y * g y) x := by
  let L : M →L[ℝ] M →L[ℝ] M := cmatMulL
  refine .of_bound (B := ‖L‖ * (2 ^ j.succ * jnorm j.succ f x * jnorm j g x))
    (by ugrow [hf.bound, hg.bound]) ?_
  filter_upwards [hf.cd, hv, hc] with _ hf hv hc
  refine ⟨hf.cmat_mul hc, jnorm_le_iff.mpr fun n hn => ?_⟩
  have h : (n : ℕ∞ω) ≤ (j.succ : ℕ) := by exact_mod_cast hn
  refine (norm_iteratedFDeriv_bilinear_le L (hf.of_le h) (hc.of_le h)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hp := jnorm_nonneg j.succ f x
  have hq := jnorm_nonneg j g x
  calc
    _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * jnorm j.succ f x * jnorm j g x := by
      refine Finset.sum_le_sum fun i hi => ?_
      by_cases he : i = 0
      · rw [he, norm_iteratedFDeriv_zero, hv, norm_zero, mul_zero, zero_mul]
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hp) hq
      rw [Finset.mem_range] at hi
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (iteratedFDeriv_le_jnorm (by omega)) (Nat.cast_nonneg _))
        (iteratedFDeriv_le_jnorm (by omega)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hp)
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose,
        Nat.cast_pow, Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hn) hp) hq

theorem small {r : Hy ℝ} (hr : Ev (r ∈ T)) : r ≲[b] 1 :=
  .of_le (hr.mono fun h => h.1) (hr.mono fun h => h.2)

theorem boxIntegral {f : Hy (X → ℝ → E)} {j : ℕ}
    (hc : ∀ r : Hy ℝ, Ev (r ∈ T) → Ev (ContDiffAt ℝ j (uncurry f) (x,r)))
    (hf : ∀ r : Hy ℝ, Ev (r ∈ T) → JetAt b j A (fun y => f y r) x) :
    JetAt b j A (fun y => ∫ r in T, f y r) x :=
  (JetAt.setIntegral_compact' (.of_forall fun [_] => isCompact_Icc) hc hf).mono (by ugrow [])

theorem littleIntegral {f : Hy (X → ℝ → E)} {j : ℕ}
    (hc : ∀ r : Hy ℝ, Ev (r ∈ T) → Ev (ContDiffAt ℝ j (uncurry f) (x,r)))
    (hf : ∀ r : Hy ℝ, Ev (r ∈ T) → JetAt b j 1 (fun y => f y r) x)
    {s t : Hy ℝ} (hs : Ev (s ∈ T)) (ht : Ev (t ∈ T)) :
    JetAt b j 1 (fun y => ∫ r in s..t, f y r) x := by
  have hm (r : Hy ℝ) (hr : Ev (r ∈ T)) : Ev (seg s t r ∈ T) := by
    filter_upwards [hs, ht, hr] with _ hs ht hr
    exact conn.ordConnected.uIcc_subset hs ht (maps hr)
  simp only [unitize]
  refine boxIntegral (fun r hr => ?_) (fun r hr =>
    ((hf _ (hm r hr)).const_smul ((small ht).sub (small hs))).mono (by ugrow []))
  filter_upwards [hc _ (hm r hr)] with _ hc
  exact (contDiffAt_const (c := t-s)).smul (hc.comp (x,r) (g := uncurry f)
    (contDiffAt_fst.prodMk (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_snd))))

variable [CompleteSpace X]

/-- Compare the fundamental matrix near and at a base parameter, where
we have unitarity along the interval. The perturbation multiplied by
the matrix in variation of constants vanishes to zeroth order; thus
only previous derivatives needed in induction. We can estimate under
the integral using available qualitative smooth dependence. -/
theorem variationJet {k : Hy (X → ℝ → M)}
    (hk : ∀ r : Hy ℝ, Ev (r ∈ T) → AllJetAt b 1 (uncurry k) (x,r))
    (hsk : Ev (∀ r ∈ T, (k x r)ᴴ = -k x r))
    {s t : Hy ℝ} (hs : Ev (s ∈ T)) (ht : Ev (t ∈ T)) :
    AllJetAt b 1 (fun y => ampAlong (k y) s t) x := by
  let a : Hy (X → ℝ → M) := fun y => ampAlong (k y) s
  have hc (j : ℕ) : Ev (∀ r ∈ T, ContDiffAt ℝ j (uncurry k) (x,r)) :=
    ev_forall.mpr fun r => ev_imp.mpr fun hr => (hk r hr j).cd
  have near : Ev (∀ᶠ y in 𝓝 x, ContinuousOn (k y) T) := by
    filter_upwards [hc 0] with _ hc
    refine isCompact_Icc.eventually_forall_of_forall_eventually (P := fun y r =>
      ContinuousWithinAt (k y) T r) (fun r hr => ?_) |>.mono fun _ h _ => h _
    filter_upwards [(hc r hr).eventually (by simp)] with w hw
    exact (hw.comp w.2 ((contDiffAt_const (c := w.1)).prodMk contDiffAt_id)).continuousAt.continuousWithinAt
  have uni (r : Hy ℝ) (hr : Ev (r ∈ T)) : Ev ((a x r)ᴴ * a x r = 1) := by
    filter_upwards [near, hsk, hs, hr] with _ hn hk hs hr
    exact amp_unitary hn.self_of_nhds hk hs hr
  have bd (r : Hy ℝ) (hr : Ev (r ∈ T)) : ‖a x r‖ ≲[b] 1 :=
    .of_le (.of_forall (fun [_] => norm_nonneg _)) ((uni r hr).mono fun h => unitary_bound _ h)
  have cd (j : ℕ) (r : Hy ℝ) (hr : Ev (r ∈ T)) :
      Ev (ContDiffAt ℝ j.succ (uncurry a) (x,r)) := by
    filter_upwards [hc j.succ, hs, hr] with _ hc hs hr
    exact cdAmp (k := fun w : X × ℝ => k w.1) (by exact_mod_cast Nat.succ_pos j) (by simp)
      conn (fun v hv => (hc v hv).comp (g := uncurry k) ((x,r),v)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)) (contDiffAt_const (c := s)) contDiffAt_snd hs hr
  have cs (j : ℕ) (r : Hy ℝ) (hr : Ev (r ∈ T)) :
      Ev (ContDiffAt ℝ j.succ (fun y => a y r) x) :=
    (cd j r hr).mono fun h => h.comp x (contDiffAt_id.prodMk (contDiffAt_const (c := r)))
  intro j
  change JetAt b j 1 (fun y => a y t) x
  induction j generalizing t with
  | zero =>
    exact .of_order_zero ((cs 0 t ht).mono fun h => h.of_le (by simp)) (bd t ht)
  | succ j ih =>
    let f : Hy (X → ℝ → M) := fun y r => (a x r)ᴴ * ((k y r - k x r) * a y r)
    have fi : JetAt b j.succ 1 (fun y => ∫ r in s..t, f y r) x := by
      refine littleIntegral (fun r hr => ?_) (fun r hr => ?_) hs ht
      · filter_upwards [cd j r hr, (hk r hr j.succ).cd] with _ ha hk
        have hg : ContDiffAt ℝ j.succ (fun w : X × ℝ => (x,w.2)) (x,r) :=
          contDiffAt_const.prodMk contDiffAt_snd
        have h := (ha.comp (x,r) hg).cmat_star.cmat_mul
          ((hk.sub (hk.comp (x,r) hg)).cmat_mul ha)
        exact h
      · have g := gain ((hk r hr j.succ).partial_left.sub (.const (hk r hr).val))
          (.of_forall fun [_] => sub_self _) (ih hr) (cs j r hr)
        exact (JetAt.bilinear cmatMulL ((JetAt.const (bd r hr)).map cmatStarL) g
          (.const _)).mono (B := 1) (by ugrow [])
    have hprod : JetAt b j.succ 1
        (fun y => a x t * ((∫ r in s..t, f y r) + 1)) x :=
      (JetAt.bilinear cmatMulL (.const (bd t ht))
        (fi.add (.const (Budget.Bound.const ‖(1 : M)‖))) (.const _)).mono (by ugrow [])
    refine hprod.congr ?_
    filter_upwards [uni t ht, near, hsk, hs, ht] with _ hu hn hk hs ht
    filter_upwards [hn] with y hy
    dsimp only [f, a] at hu ⊢
    rw [voc hn.self_of_nhds hk hy hs ht, sub_add_cancel, ← mul_assoc, mul_eq_one_comm.mp hu, one_mul]

theorem responseJet {k f : Hy (X → ℝ → M)} {a : Hy (X → M)}
    (hk : ∀ r : Hy ℝ, Ev (r ∈ T) → AllJetAt b 1 (uncurry k) (x,r))
    (hsk : Ev (∀ r ∈ T, (k x r)ᴴ = -k x r))
    (ha : AllJetAt b A a x)
    (hf : ∀ r : Hy ℝ, Ev (r ∈ T) → AllJetAt b A (uncurry f) (x,r)) :
    AllJetAt b A (fun y => unit (k y) (a y) (f y)) x := by
  have h₁ : Ev (1 ∈ T) := .of_forall fun [_] => right
  have carryJet {c : Hy (X → M)} (hc : AllJetAt b A c x)
      {r : Hy ℝ} (hr : Ev (r ∈ T)) :
      AllJetAt b A (fun y => carry (k y) r 1 (c y)) x := by
    unfold carry
    exact (AllJetAt.bilinear cmatMulL
      (AllJetAt.bilinear cmatMulL (variationJet hk hsk hr h₁) hc)
      (variationJet hk hsk h₁ hr)).mono (B := A) (by ugrow [])
  intro j
  refine (carryJet ha (.of_forall (fun [_] => left)) j).add
    (boxIntegral (fun r hr => ?_) (fun r hr => carryJet (fun i => (hf r hr i).partial_left) hr j))
  have cd : Ev (∀ r ∈ T, ContDiffAt ℝ j.succ (uncurry k) (x,r)) :=
    ev_forall.mpr fun r => ev_imp.mpr fun hr => (hk r hr j.succ).cd
  filter_upwards [hr, cd, (hf r hr j.succ).cd] with _ hr cd fcd
  exact (cdInside (by exact_mod_cast Nat.succ_pos j) (by simp) cd hr fcd).of_le (by simp)

/-! ### Composition with the controlled flow -/

local notation "W" => ℝ × PS n

def frame (D p t : ℝ) (z : Z) (w : W) := (t,z) + dil D p 1 w

theorem frame_tendsto (D p t : ℝ) (z : Z) :
    Tendsto (frame D p t z) (𝓝 0) (𝓝 (t,z)) := by
  simpa using! (tendsto_const_nhds (x := (t,z))).add ((dil D p 1).continuous.tendsto 0)

variable {D p s t : Hy ℝ} {h : Hy (ℝ → PS n → ℝ)} {z : Hy (PS n)}

theorem leg {a : Hy (ℝ → Z → E)} (hp : Ev (p ≠ 0))
    (hf : FlowJet b D p h t z s)
    (ha : TGoodAt b D p 1 A a s (ray h t z s).1 (ray h t z s).2) :
    AllJetAt b A (fun w : W × ℝ =>
      let y := frame D p t z w.1
      let v := s + D⁻¹ * w.2
      a v (ray h y.1 y.2 v)) 0 := by
  let g : Hy (W × ℝ → Z) := fun w =>
    let y := frame D p t z w.1
    dilPhase p⁻¹ (ray h y.1 y.2 (s + D⁻¹ * w.2) - (z.1,0))
  have hi : AllJetAt b 1 (fun w : W × ℝ => w) 0 := .id (.const _)
  have hg : AllJetAt b 1 g 0 := by
    unfold FlowJet at hf
    simpa only [g, frame, dil_apply, inv_one, one_smul] using!
      ((hi.fst.fst.prodMk hi.snd).prodMk hi.fst.snd).comp_left hf
  have hk := hi.snd.prodMk (hg.sub (.const hg.val))
  refine (hk.comp_left (ha.jet.congr_point (.of_forall (by intro; simp; rfl)))).congr ?_
  filter_upwards [hp] with _ hp
  refine Eventually.of_forall (fun w => ?_)
  simp [g, frame, dilPhase, smul_sub, smul_inv_smul₀ hp]

theorem legBase {a : Hy (Z → E)} (hp : Ev (p ≠ 0))
    (hf : FlowJet b D p h t z s)
    (ha : GoodAt b p 1 A a (ray h t z s).1 (ray h t z s).2) :
    AllJetAt b A (fun w =>
      let y := frame D p t z w
      a (ray h y.1 y.2 s)) 0 := by
  have hi : AllJetAt b 1 (fun w : W => (w, (0 : ℝ))) 0 :=
    .prodMk (.id (.const _)) .zero
  simpa only [mul_zero, add_zero] using hi.comp_left (leg hp hf ha.extend)

omit [DecidableEq I] in
theorem pushJet {K : Hy (ℝ → MSym n I I)}
    (hp : Ev (p ≠ 0)) (hD : Ev (D ≠ 0)) (hd : D * (t - s) ≲[b] 1)
    (hf : ∀ r : Hy ℝ, Ev (r ∈ uIcc s t) → FlowJet b D p h t z r)
    (hK : ∀ r : Hy ℝ, Ev (r ∈ uIcc s t) →
      TGoodAt b D p 1 (D * A) K r (ray h t z r).1 (ray h t z r).2)
    (u : Hy ℝ) (hu : Ev (u ∈ T)) :
    AllJetAt b A (uncurry fun w => push s h K (frame D p t z w)) (0,u) := by
  let f : Hy (W × ℝ → W × ℝ) := fun w => (w.1, D * (t-s) * (w.2-u) + w.1.1 * w.2)
  have ub := small (b := b) hu
  have hi : AllJetAt b 1 (fun w : W × ℝ => w) (0,u) :=
    .id (by simpa [Prod.norm_def] using ub.abs)
  have hq : AllJetAt b 1 f (0,u) :=
    hi.fst.prodMk ((((AllJetAt.const hd.abs).mul (hi.snd.sub (.const ub.abs))).add
      (hi.fst.fst.mul hi.snd)).mono (by ugrow []))
  have hl : AllJetAt b D⁻¹ (fun w : W × ℝ => D⁻¹ * w.1.1 + (t-s)) (0,u) :=
    ((((AllJetAt.const (Budget.Bound.refl D⁻¹).abs).mul hi.fst.fst).mono (by ugrow [])).add
      (.const (by ugrow [hd, hD])))
  have hr : Ev (seg s t u ∈ uIcc s t) := hu.mono fun h => maps h
  have L := leg hp (hf _ hr) (hK _ hr)
  have H := hq.comp_left (L.congr_point (.of_forall (by intro; simp [f]; rfl)))
  refine ((hl.smul H).mono (B := A) (by ugrow [hD])).congr ?_
  filter_upwards [hD] with _ hD
  refine Eventually.of_forall (fun w => ?_)
  have time : (frame D p t z w.1).1 - s = D⁻¹ * w.1.1 + (t-s) := by
    change t + D⁻¹ * w.1.1 - s = _
    abel
  have arg : seg s (frame D p t z w.1).1 w.2 = seg s t u + D⁻¹ * (f w).2 := by
    simp only [seg, f, time]
    field_simp
    ring
  simp only [uncurry, push, arg, time, f]

public theorem make : TransportAPI where
  advect_per hh := adv_deck (ham hh)
  advect_support hh _ := adv_supp (ham hh)
  advect_eq hh := advection (ham hh)
  advect_good {n} {E} _ _ {b D p A h a s t z} hp hz hf ha := by
    change AllJetAt _ _ (fun w => uncurry (advect h s a) (frame D p t z w)) 0
    refine (legBase hp hf ha).congr (hz.mono fun hz => ?_)
    filter_upwards [(frame_tendsto D p t z).eventually
      (continuousAt_snd.snd.eventually_ne hz)] with w hw
    exact ite_eq_right hw
  respond_initial h K s a b ha := by
    funext z
    by_cases hz : z.2 = 0
    · rw [respond, ite_eq_left hz]
      exact (show a (z.1,z.2) = 0 by rw [hz, ha]).symm
    · simp [respond, hz, raySim]
  respond_per hh := res_deck (ham hh)
  respond_support hh _ _ := res_supp (ham hh)
  respond_eq hh := equation (ham hh)
  respond_good {n I} _ _ {b D p A h K a c s t z} hD hp hd hh hz hf hK hsk ha hc := by
    change AllJetAt _ _ (fun w => uncurry (respond h K s a c) (frame D p t z w)) 0
    have sk : Ev (∀ u ∈ T, let m := push s h K (frame D p t z 0) u; mᴴ = -m) := by
      refine ev_forall.mpr fun u => ev_imp.mpr fun hu => ?_
      have hr : Ev (seg s t u ∈ uIcc s t) := hu.mono fun h => maps h
      filter_upwards [hsk _ hr] with _ sk
      simp [push, frame, sk]
    refine (responseJet
      (pushJet hp hD hd hf (fun r hr => (hK r hr).mono (by ugrow []))) sk
      (legBase hp (hf _ (.of_forall (fun [_] => left_mem_uIcc))) ha)
      (pushJet hp hD hd hf hc)).congr ?_
    have cd : Ev (∀ r ∈ uIcc s t, ContDiffAt ℝ 1 (uncurry K) (r, ray h t z r)) :=
      ev_forall.mpr fun r => ev_imp.mpr fun hr => (hK r hr).cd hD hp ev_one_ne 1
    filter_upwards [hh 4, hz, cd] with _ hh hz cd
    exact (expansion (ham hh) hz cd).comp_tendsto (frame_tendsto D p t z)

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Stat.Transport.make
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Transport
