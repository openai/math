module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.RayPrice.Pricing
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathTCook

/-!
# Schur estimates for time kernels in path norms

See ADS Xray, the one- and two-ray estimates. We reduce billing of path
costs to pointwise estimates on a kernel of two times. One time varies
along a ray; in this time variable we ask for an approximate primitive,
along with decay off time coincidence. Integrate by parts against
a path atom. We can tolerate errors in this process like derivatives of
sharp sign factors, so long as they have bounded total mass.

We give criteria both for a single ray test (with the other time having
an L² profile) and a pair. In the paired case the slower atom is
differentiated, so we need to check primitive estimates in either
variable.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.RayPrice

set_option autoImplicit false
noncomputable section

open scoped Extensions.Matrix DecArith RealArith Ultra.Auction Ultra.Grow

set_option genSizeOf false
set_option genInjectivity false

open Micro Ultra RM Years Action Matrix Set Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open Null.Diag Front
open scoped Real RailPrices Years.TimePrice Prices

/-! ## Localizing path atoms -/

def watch (e : Event) := _root_.Metric.closedBall e.center.1 (1 / 20)

lemma watch_compact (e : Event) : IsCompact (watch e) := isCompact_closedBall ..

lemma in_watch {e : Event} (he : e.tile.R ≤ 1) : (patch e).time ⊆ watch e := by
  intro t ht
  change |t - e.center.1| ≤ 0.001 * e.tile.R at ht
  change |t - e.center.1| ≤ _
  darith [he, ht]

abbrev Test (e : Event) (u : ℝ → ℂ) : Prop :=
  Tpath u ∧ Function.support u ⊆ watch e

structure Signal (e : Event) (u : ℝ → ℂ) : Prop where
  size : e.tile.R ≤ 1
  c1 : ContDiff ℝ 1 u
  supp : Function.support u ⊆ (patch e).time

lemma Signal.test {e : Event} {u} (h : Signal e u) : Test e u :=
  have s := h.supp.trans (in_watch h.size)
  ⟨⟨h.c1, .of_support_subset_isCompact (watch_compact _) s⟩, s⟩

namespace Trim

def bump (t : ℝ) :=
  Real.smoothTransition (2 - 40 * t) * Real.smoothTransition (2 + 40 * t)

def w (c t : ℝ) := bump (t - c)

lemma supp (c : ℝ) : Function.support (w c) ⊆ _root_.Metric.closedBall c (1 / 20) := by
  intro t ht
  obtain ⟨hp, hm⟩ := mul_ne_zero_iff.mp ht
  have nz (x : ℝ) (hx : Real.smoothTransition x ≠ 0) : 0 < x :=
    lt_of_not_ge fun h => hx (Real.smoothTransition.zero_of_nonpos h)
  change |t - c| ≤ _
  exact abs_le.mpr ⟨by rarith [nz _ hm], by rarith [nz _ hp]⟩

lemma path (c : ℝ) : Tpath (w c) where
  diff := by
    have st := Real.smoothTransition.contDiff (n := 1)
    have t := (contDiff_const (c := (40 : ℝ))).mul
      (contDiff_id.sub (contDiff_const (c := c))) (𝕜 := ℝ) (n := 1)
    exact (st.comp (contDiff_const.sub t)).mul (st.comp (contDiff_const.add t))
  supp := .of_support_subset_isCompact (isCompact_closedBall ..) (supp c)

lemma same (c : ℝ) : Tatom 1 (w c) = Tatom 1 (w 0) := by
  have eval (c : ℝ) :
      lpNorm (w c) 2 volume = √(∫ t, ‖bump t‖ ^ 2) ∧
      lpNorm (deriv (w c)) 2 volume = √(∫ t, ‖deriv bump t‖ ^ 2) := by
    rw [Tcook.lp_two (path c).memLp.aestronglyMeasurable, Tcook.lp_two (path c).memLp_deriv.aestronglyMeasurable]
    unfold w
    simp only [deriv_comp_sub_const]
    rw [integral_sub_right_eq_self (fun t => ‖bump t‖ ^ 2),
      integral_sub_right_eq_self (fun t => ‖deriv bump t‖ ^ 2)]
    exact ⟨rfl, rfl⟩
  rw [Tatom, Tatom, Tgraph, Tgraph, (eval _).1, (eval _).2, (eval 0).1, (eval 0).2]

def trim (e : Event) (u : ℝ → ℂ) := w e.center.1 • u

lemma test (e : Event) {u : ℝ → ℂ} (hu : Tpath u) : Test e (trim e u) :=
  ⟨(path _).smul hu, fun _ ht => supp _ (left_ne_zero_of_smul ht)⟩

lemma cost (e : Event) {u : ℝ → ℂ} (hu : Tpath u) :
    Tatom e.tile.R (trim e u) ≤ √2 * Tatom e.tile.R u * Tatom 1 (w 0) := by
  rw [← same e.center.1]
  exact Tatom_bilinear _ hu (path _) _ (ContinuousLinearMap.lsmul ℝ ℝ).flip fun x y =>
    (norm_smul y x).trans_le (mul_comm ..).le

lemma identical {u : ℝ → ℂ} {e : Event} (hu : Signal e u) : trim e u = u := by
  funext t
  change w _ t • u t = _
  by_cases h : u t = 0
  · rw [h, smul_zero]
  have hb := hu.supp (show t ∈ Function.support u from h)
  change |t - e.center.1| ≤ 0.001 * e.tile.R at hb
  rw [w, bump, Real.smoothTransition.one_of_one_le,
    Real.smoothTransition.one_of_one_le, one_mul, one_smul]
    <;> darith [hu.size, abs_le.mp hb]

end Trim

open Trim in
lemma localize {b : Budget} {e : Hy Event} (F : Hy ((ℝ → ℂ) → ℂ)) {A : Hy ℝ}
    (add : Ev (∀ u v, Tpath u → Tpath v → F (u + v) = F u + F v))
    (atom : ∀ u : Hy (ℝ → ℂ), Ev (Test e u) → ‖F u‖ ≲[b] A * Tatom e.tile.R u)
    {u : Hy (ℝ → ℂ)} (hu : Ev (Signal e u)) :
    ‖F u‖ ≲[b] A * T e.tile.R u := by
  apply Budget.Bound.trans (.of_ev_eq (hu.mono fun h =>
    congrArg (fun v => ‖F v‖) (identical h).symm))
  refine T_elim_budget _ (fun v => ‖F (trim e v)‖) (.of_forall (norm_nonneg _))
    ?_ ?_ (hu.mono fun h => h.test.1)
  · filter_upwards [add] with i ha v z hv hz
    have : trim e (v + z) = trim e v + trim e z := smul_add ..
    rw [this, ha _ _ (test e hv).1 (test e hz).1]
    exact norm_add_le ..
  · intro v hv
    apply (atom _ (hv.mono fun h => test e h)).trans
    ugrow [hv.mono fun h => And.intro (Tatom_nonneg e.tile.R (trim e v)) (cost e h)]

/-! ## Time kernels -/

def IShort [Period] (S : Set ℝ) : Prop :=
  MeasurableSet S ∧ ∃ c, ∀ s ∈ S, |s - c| ≤ Period.len / 2

lemma short_compact [Period] {S} (hs : IShort S) :
    ∃ K, IsCompact K ∧ S ⊆ K := by
  obtain ⟨_, c, h⟩ := hs
  exact ⟨_, isCompact_closedBall c (Period.len / 2), fun _ => h _⟩

lemma watch_len [Period] {e : Event} {t} (h : t ∈ watch e) :
    |t - e.center.1| ≤ Period.len / 2 := by
  apply le_trans (show |t - e.center.1| ≤ 1 / 20 from h)
  unfold Period.len
  rarith [Period.valid, Real.two_le_pi, Real.pi_pos * Period.valid]

lemma watch_short [Period] (e : Event) : IShort (watch e) :=
  ⟨(watch_compact _).measurableSet, _, fun _ => watch_len⟩

namespace BillPrices

attribute [scoped price_def] kernel spike

@[scoped price_rule burst]
lemma burst_bounds (e : Event) : 0 ≤ burst e ∧ burst e ≤ 1 := by
  unfold burst
  split <;> simp

end BillPrices

open scoped BillPrices

section

variable [Request] [Design] [Scene]

def Charge (e : Hy Event) (a : Hy ℝ) (q : Hy (ℝ → ℝ)) :=
  Pass faint volume (fun t v => Ev (t ∈ watch e) → v * q t ≲[faint] a)

lemma charge_spike (e : Hy Event) {r : Hy ℝ} (hr : Frequency r) (τ : Hy ℝ) :
    Charge e 1 (spike r τ) := by
  have h : Frequency r⁻¹ := ⟨by ugrow [hr.pos], by ugrow [hr.scale]⟩
  refine (h.row e.center.1 τ).mono fun t v _ h ht => ?_
  price [hr.pos, h (ht.mono fun ht => watch_len ht),
    show Ev (0 ≤ arc τ t ∧ arc τ t ≤ dist τ t) from
      .of_forall ⟨arc_nonneg .., arc_le ..⟩]

namespace Charge

variable {e : Hy Event} {a b : Hy ℝ} {q r : Hy (ℝ → ℝ)}

lemma weaken (h : Charge e a q) (le : a ≲[faint] b) : Charge e b q :=
  Pass.mono h fun _ _ _ hv ht => (hv ht).trans le

lemma add (h : Charge e a q) (g : Charge e a r) : Charge e a (fun t => |q t| + |r t|) :=
  (Pass.and h g).mono fun _ _ _ hv ht => by ugrow [hv.1 ht, hv.2 ht]

lemma mul (h : Charge e 1 q) (x : Hy ℝ) : Charge e x (fun t => x * q t) :=
  Pass.mono h fun _ _ _ hv ht => by ugrow [hv ht]

end Charge

/-- Estimate with primitive along the ray in variable t. Costs depend on:
kernel decay `D` in time, envelope `b` in s, and an error multiplier.
We split this multiplier into fixed part `x` and a function charged
with total cost `a` (on the window). -/
def Edge (e : Hy Event) (S : Hy (Set ℝ)) (b : Hy (ℝ → ℝ))
    (x a : Hy ℝ) (F : Hy (ℝ → ℝ → ℂ)) : Prop :=
  ∃ q, Charge e a q ∧ ∀ s : Hy ℝ, Ev (s ∈ S) →
    ∃ g : Hy (ℝ → ℂ), ∀ t : Hy ℝ, Ev (t ∈ watch e) →
      let D := (kernel e.k s t : Hy ℝ)
      Prim faint t (F s t) g (D * b s * e.k) (D * b s) (D * b s * (|x| + |q t|))

namespace Edge

variable {e : Hy Event} {S : Hy (Set ℝ)} {b : Hy (ℝ → ℝ)} {x a : Hy ℝ}
  {F G : Hy (ℝ → ℝ → ℂ)} (h : Edge e S b x a F)
include h

lemma size {s : Hy ℝ} (hs : Ev (s ∈ S)) {t : Hy ℝ} (ht : Ev (t ∈ watch e)) :
    ‖F s t‖ ≲[faint] kernel e.k s t * b s * e.k := by
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, h⟩ := h s hs
  exact (h t ht).size

lemma congr (eq : Ev (F = G)) : Edge e S b x a G := by
  obtain ⟨q, c, h⟩ := h
  refine ⟨q, c, fun s hs => ?_⟩
  obtain ⟨g, hg⟩ := h s hs
  exact ⟨g, fun t ht => (hg t ht).congr
    (eq.mono fun he => congrFun (congrFun he s) t) (.of_forall (.refl ..))⟩

lemma sub (h' : Edge e S b x a G) : Edge e S b x a (fun s t => F s t - G s t) := by
  obtain ⟨q, c, h⟩ := h
  obtain ⟨r, d, h'⟩ := h'
  refine ⟨_, c.add d, fun s hs => ?_⟩
  obtain ⟨g, hg⟩ := h s hs
  obtain ⟨f, hf⟩ := h' s hs
  refine ⟨fun t => g t + -f t, fun t ht => ?_⟩
  simp only [sub_eq_add_neg]
  exact ((hg t ht).mono .rfl .rfl (by ugrow [])).add
    ((hf t ht).neg.mono .rfl .rfl (by ugrow []))

lemma mul (h₁ : Ev (∀ s, b s = 1)) (v : Hy (ℝ → ℂ)) :
    Edge e S (fun s => ‖v s‖) x a (fun s t => v s * F s t) := by
  obtain ⟨q, c, h⟩ := h
  refine ⟨q, c, fun s hs => ?_⟩
  obtain ⟨g, hg⟩ := h s hs
  refine ⟨fun t => v s * g t, fun t ht => ?_⟩
  apply ((hg t ht).pair (ContinuousLinearMap.mul ℝ ℂ).flip (v s)).mono <;>
    ugrow [h₁.mono fun a => a s]

end Edge
end

/-! ## Integration -/

def L (u : ℝ → ℂ) := lpNorm u 2 volume

def bill (S : Set ℝ) (F : ℝ → ℝ → ℂ) (u : ℝ → ℂ) :=
  ∫ s in S, ∫ t, u t * F s t

namespace BillPrices

@[scoped price_rule L]
lemma L_nonneg (u) : 0 ≤ L u := lpNorm_nonneg

@[scoped price_rule Front.Tatom]
lemma atom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (R : ℝ) (u : ℝ → E) :
    0 ≤ Tatom R u := Tatom_nonneg ..

end BillPrices

lemma off_watch {e : Event} {u : ℝ → ℂ} (h : Test e u) {t} (ht : t ∉ watch e) :
    u =ᶠ[𝓝 t] 0 := by
  filter_upwards [(watch_compact _).isClosed.isOpen_compl.mem_nhds ht] with s hs
  exact not_ne_iff.mp fun hn => hs (h.2 hn)

section
variable [Request] [Design] [Scene] {S : Hy (Set ℝ)} {b : Hy (ℝ → ℝ)} {B : Hy ℝ}

/-- Outer envelope is ℓ²-charged to B. -/
structure Quick (S : Hy (Set ℝ)) (b : Hy (ℝ → ℝ)) (B : Hy ℝ) : Prop where
  short : Ev (IShort S)
  two : Pass faint (volume.restrict S) (fun s z => √z * b s ≲[faint] B)

lemma Quick.pass (h : Quick S b B) :
    Pass faint (volume.restrict S) (fun s z => Ev (s ∈ S) ∧ √z * b s ≲[faint] B) :=
  (Pass.ae (p := fun s => s ∈ S) (h.short.mono fun a => ae_restrict_mem a.1)).and h.two

lemma Frequency.short {k : Hy ℝ} (hk : Frequency k) (hs : Ev (IShort S)) :
    Columns faint (volume.restrict S) volume (kernel k) := by
  obtain ⟨c, hc⟩ := ev_exists.mp (hs.mono fun a => a.2)
  exact hk.columns c ((hs.mono fun a => a.1).and hc)

lemma lpass {u : Hy (ℝ → ℂ)} (hu : Ev (MemLp u 2 volume)) :
    Pass faint volume (fun t v => √v * ‖u t‖ ≲[faint] L u) :=
  Pass.two hu

namespace Edge
variable {e : Hy Event} {x a : Hy ℝ} {F : Hy (ℝ → ℝ → ℂ)} {u : Hy (ℝ → ℂ)}
  (h : Edge e S b x a F) (hk : Frequency e.k) (hq : Quick S b B) (hu : Ev (Test e u))
include h hk hq hu

lemma crude :
    ‖bill S F u‖ ≲[faint] L u * B * e.k := by
  have D := hk.short hq.short
  apply D.double hq.pass (lpass (hu.mono fun a => a.1.memLp))
    (V := fun s t v => Ev (|t - e.center.1| ≤ Period.len / 2) → v * kernel e.k s t ≲[faint] 1)
    (hk.row e.center.1)
  rintro s z p ⟨hs, hz⟩
  refine ⟨fun _ => 0, .of_forall ⟨differentiable_const _, HasCompactSupport.zero⟩,
    fun t v p' row _ hw => ?_⟩
  simp only [deriv_const, sub_zero, norm_mul]
  by_cases ht : Ev (t ∈ watch e)
  · ugrow [p, p', D.pos s t, hz, h.size hs ht, hw, row (ht.mono fun ht => watch_len ht)]
  · vgrow [(hu.and (ev_not.mpr ht)).mono fun a => show u t = 0 from
      (off_watch a.1 a.2).self_of_nhds]

lemma ibp {H : Hy ℝ} (pay : (B * √e.k ≲[faint] H) ∨
    ∀ s : Hy ℝ, Ev (s ∈ S) → b s ≲[faint] H) :
    ‖bill S F u‖ ≲[faint]
      |B| * (|x| * L u + L (deriv u)) + |H| * |a| * Tatom e.tile.R u := by
  obtain ⟨q, cq, h⟩ := h
  have D := hk.short hq.short
  apply D.double hq.pass
    (Pass.and cq ((lpass (hu.mono fun a => a.1.memLp)).and
      (lpass (hu.mono fun a => a.1.memLp_deriv))))
    (V := fun s t v => Ev (|t - e.center.1| ≤ Period.len / 2) → v * kernel e.k s t ≲[faint] 1)
    (hk.row e.center.1)
  rintro s z p ⟨hs, hz⟩
  obtain ⟨g, hg⟩ := h s hs
  let G : Hy (ℝ → ℂ) := fun t => u t * g t
  have hd : Ev (Differentiable ℝ G ∧ HasCompactSupport G) := by
    have diff : Ev (∀ t ∈ watch e, DifferentiableAt ℝ g t) :=
      ev_forall.mpr (fun t => ev_imp.mpr (fun ht => (hg t ht).diff))
    filter_upwards [hu, diff] with i hu diff
    refine ⟨fun t => ?_, hu.1.supp.mul_right⟩
    by_cases ht : t ∈ watch e
    · exact (hu.1.differentiable t).mul (diff t ht)
    · refine (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq ?_
      filter_upwards [off_watch hu ht] with t ht
      exact mul_eq_zero_of_left ht _
  refine ⟨G, hd, ?_⟩
  rintro t v p' row ⟨hvq, -⟩ ⟨hwq, hwu, hwd⟩
  by_cases ht : Ev (t ∈ watch e)
  swap
  · have he : Ev (‖u t * F s t - deriv G t‖ = 0) := by
      filter_upwards [hu, ev_not.mpr ht] with i hu ht
      have h := off_watch hu ht
      have ez : G =ᶠ[𝓝 t] (fun _ => 0) := by
        filter_upwards [h] with t ht
        exact mul_eq_zero_of_left ht _
      rw [ez.deriv_eq, deriv_const, sub_zero, mul_eq_zero_of_left h.self_of_nhds, norm_zero]
    ugrow [he]
  have bd : z * v * kernel e.k s t * b s * q t ≲[faint] H * a := by
    rcases pay with k|pay
    · have hd : kernel e.k s t ≲ e.k := by
        price [hk.pos, show Ev (0 ≤ arc s t) from .of_forall (arc_nonneg ..)]
      ugrow [k, hd, hk.pos, hz, p, hwq ht, hvq ht]
    · ugrow [pay s hs, hwq ht]
  have res :
      ‖u t * F s t - deriv G t‖ ≲[faint] _ :=
    ((hg t ht).bilinear (ContinuousLinearMap.mul ℝ ℂ).flip
      (hu.mono fun h => h.1.differentiable t)).residual
  price [res, p, p', D.pos s t, bd, hwu, hwd, row (ht.mono fun ht => watch_len ht), hz,
    hu.mono fun h => eval_le_Tatom e.tile.R h.1 t]

end Edge
end

lemma bill_swap [Period] {S F} (hs : IShort S) (hc : Continuous (Function.uncurry F))
    {u} (hu : Tpath u) :
    bill S F u = ∫ t, u t * ∫ s in S, F s t := by
  obtain ⟨K, hK, hsub⟩ := short_compact hs
  have hi : Integrable (Function.uncurry (fun s t => u t * F s t))
      ((volume.restrict S).prod (volume.restrict (tsupport u))) := by
    rw [Measure.prod_restrict]
    exact (((hu.continuous.comp continuous_snd).mul hc).continuousOn.integrableOn_compact
      (hK.prod hu.supp)).mono_set (prod_mono hsub (Subset.refl _))
  have swap := integral_integral_swap hi
  have key (M : ℝ → ℂ) :
      (∫ t in tsupport u, u t * M t) = ∫ t, u t * M t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun _ h =>
      mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport h) _
  simpa only [bill, integral_const_mul, key] using swap

lemma bill_cont [Period] {S : Set ℝ} (hs : IShort S) {F : ℝ → ℝ → ℂ}
    (hc : Continuous (Function.uncurry F)) :
    Continuous (fun t => ∫ s in S, F s t) := by
  obtain ⟨K, hK, hsub⟩ := short_compact hs
  have : Continuous (fun t => ∫ s in K, F s t ∂(volume.restrict S)) :=
    continuous_parametric_integral_of_continuous (f := fun t s => F s t)
      (hc.comp continuous_swap) hK
  simpa only [Measure.restrict_restrict hK.measurableSet, inter_eq_self_of_subset_right hsub]
    using this

lemma add_test {f : ℝ → ℂ} (hc : Continuous f) {u v} (hu : Tpath u) (hv : Tpath v) :
    (∫ t, (u + v) t * f t) = (∫ t, u t * f t) + ∫ t, v t * f t := by
  simp only [Pi.add_apply, add_mul]
  exact integral_add
    ((hu.continuous.mul hc).integrable_of_hasCompactSupport hu.supp.mul_right)
    ((hv.continuous.mul hc).integrable_of_hasCompactSupport hv.supp.mul_right)

def fullFee (e : Event) (u : ℝ → ℂ) : ℝ :=
  L u / √e.tile.R + √e.tile.R * L (deriv u)

lemma atom_rates (R : Hy ℝ) (u : Hy (ℝ → ℂ)) (hr : Ev (0 < R ∧ R ≤ 1)) :
    L u ≲ √R * Tatom R u ∧ L u * L (deriv u) ≲ Tatom R u ^ 2 := by
  change L u ≲ √R * √(L u * (max 1 R⁻¹ * L u + L (deriv u))) ∧
    L u * L (deriv u) ≲ √(L u * (max 1 R⁻¹ * L u + L (deriv u))) ^ 2
  price [hr]

/-- Era scale of cancellation errors in the single-ray problem. -/
def penalty (e : Event) := e.k / (e.k * e.tile.R) ^ (2 / 3 : ℝ)

/-- Smooth improvement factor. -/
def bonus (e : Event) := (e.k * e.tile.R) ^ (-1 / 6 : ℝ)

section
variable [Request] [Design] [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span]

lemma Stand.atom_fee {e : Hy Event} (he : Stand e) (u : Hy (ℝ → ℂ)) :
    Tatom e.tile.R u ≲ fullFee e u := by
  change √(L u * (max 1 e.tile.R⁻¹ * L u + L (deriv u))) ≲ _
  unfold fullFee
  price [he.rule]

lemma Stand.test_fee {e : Hy Event} (he : Stand e) {u : Hy (ℝ → ℂ)} (hu : Ev (Signal e u)) :
    T e.tile.R u ≲ fullFee e u := by
  ugrow [he.atom_fee u, hu.mono fun h => And.intro
    (T_nonneg e.tile.R u) (T_le_atom e.tile.R h.test.1)]

end

/-- Choice of price for a single ray:
path norm, or (when away from the wall) discounted full fee. -/
def Ticket [Request] [Design] [Scene] (e : Hy Event) (u : Hy (ℝ → ℂ)) (A : Hy ℝ) : Prop :=
  (T e.tile.R u ≲[faint] A) ∨ (Ev (Away e) ∧ bonus e * fullFee e u ≲[faint] A)

section

variable [Request] [Design] [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span]
  {e : Hy Event} {u : Hy (ℝ → ℂ)} {A : Hy ℝ}

lemma Stand.discount (he : Stand e) (hu : Ev (Signal e u)) (ha : Ticket e u A) :
    bonus e * T e.tile.R u ≲[faint] A := by
  unfold Ticket bonus at *
  price [ha.imp_right And.right, he.test_fee hu, he.rule]

lemma Stand.radius_ok (he : Stand e) : Ev (0 < e.tile.R ∧ e.tile.R ≤ 1) :=
  he.rule.mono fun h => ⟨h.2.1, h.2.2.1⟩

theorem Edge.single {S : Hy (Set ℝ)} {b : Hy (ℝ → ℝ)}
    {F : Hy (ℝ → ℝ → ℂ)} {B : Hy ℝ}
    (h : Edge e S b (penalty e) (burst e) F)
    (he : Stand e) (hq : Quick S b B) (hc : Ev (Continuous (Function.uncurry F)))
    (hu : Ev (Signal e u)) (ha : Ticket e u A) :
    ‖∫ t, u t * ∫ s in S, F s t‖ ≲[faint] B * √e.k * A := by
  have swap {v : Hy (ℝ → ℂ)} (hv : Ev (Test e v)) :
      Ev (bill S F v = ∫ t, v t * ∫ s in S, F s t) := by
    filter_upwards [hq.short, hc, hv] with i hs hc hv using bill_swap hs hc hv.1
  rcases ha with t | ⟨aw, z⟩
  · refine (localize (fun v => ∫ t, v t * ∫ s in S, F s t)
      (A := B * √e.k) ?_ ?_ hu).trans (by ugrow [t])
    · exact (hq.short.and hc).mono fun a _ _ => add_test (bill_cont a.1 a.2)
    · intro v hv
      have h₁ := h.ibp he.frequency hq hv (.inl .rfl)
      unfold penalty at h₁
      apply Budget.Bound.trans (.of_ev_eq ((swap hv).mono fun he => congrArg norm he.symm))
      price [h₁, h.crude he.frequency hq hv, he.rule, atom_rates _ v he.radius_ok]
  · have tu := hu.mono fun h => h.test
    apply Budget.Bound.trans (.of_ev_eq ((swap tu).mono fun he => congrArg norm he.symm))
    have h₁ := h.ibp he.frequency hq tu (.inl .rfl)
    unfold penalty at h₁
    unfold bonus fullFee at z
    price [h₁, z, he.rule, show Ev (burst e = 0) from aw.mono fun a => ite_eq_left a]

end

/-! ## Pairing -/

/-- Test in both ray variables. -/
def duet (F : ℝ → ℝ → ℂ) (u v : ℝ → ℂ) :=
  ∫ t, u t * ∫ s, v s * F t s

lemma duet_swap {F} (hc : Continuous (Function.uncurry F)) {u v} (hu : Tpath u) (hv : Tpath v) :
    duet F u v = duet (fun s t => F t s) v u := by
  have hi : Integrable (Function.uncurry (fun t s => u t * (v s * F t s)))
      (volume.prod volume) := by
    apply ((hu.continuous.comp continuous_fst).mul
      ((hv.continuous.comp continuous_snd).mul hc)).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (hu.supp.prod hv.supp)
    intro z hz
    obtain ⟨a, b⟩ := mul_ne_zero_iff.mp hz
    exact ⟨subset_tsupport _ a, subset_tsupport _ (mul_ne_zero_iff.mp b).1⟩
  unfold duet
  simp only [← integral_const_mul]
  rw [integral_integral_swap hi]
  simp only [mul_left_comm]

lemma duet_cont {F : ℝ → ℝ → ℂ} (hc : Continuous (Function.uncurry F))
    {v : ℝ → ℂ} (hv : Tpath v) :
    Continuous (fun t => ∫ s, v s * F t s) := by
  have key (t) : (∫ s in tsupport v, v s * F t s) = ∫ s, v s * F t s :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun _ h =>
      mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport h) _
  simp_rw [← key]
  exact continuous_parametric_integral_of_continuous
    (f := fun t s => v s * F t s) ((hv.continuous.comp continuous_snd).mul hc) hv.supp

lemma duet_bill {F} (hc : Continuous (Function.uncurry F)) {u v} (hu : Tpath u)
    {f : Event} (hv : Test f v) :
    duet F u v = bill (watch f) (fun s t => v s * F t s) u := by
  rw [duet_swap hc hu hv.1]
  have hs : (∫ s in watch f, v s * ∫ t, u t * F t s) = duet (fun s t => F t s) v u :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun _ h =>
      mul_eq_zero_of_left (off_watch hv h).self_of_nhds _
  rw [← hs, bill]
  simp only [← integral_const_mul, mul_left_comm]

section
variable [Request] [Design] [Scene]

/-- Edge estimate in the first variable. -/
abbrev Half (e f : Hy Event) (F : Hy (ℝ → ℝ → ℂ)) :=
  Edge e (watch f) (fun _ => 1) e.tile.R⁻¹ 1 (fun s t => F t s)

structure Both (e f : Hy Event) (F : Hy (ℝ → ℝ → ℂ)) : Prop where
  fst : Half e f F
  snd : Half f e (fun s t => F t s)

namespace Both

variable {e f : Hy Event} {F : Hy (ℝ → ℝ → ℂ)}
  (hc : Ev (Continuous (Function.uncurry F))) {u v : Hy (ℝ → ℂ)}

include hc

lemma first (hk : Frequency e.k) (h : Half e f F)
    (hu : Ev (Test e u)) (hv : Ev (Test f v)) :
    ‖duet F u v‖ ≲[faint] |L v| * (|e.tile.R⁻¹| * L u + L (deriv u)) +
      |Tatom f.tile.R v| * |(1 : ℝ)| * Tatom e.tile.R u := by
  have pass := lpass (hv.mono fun a => a.1.memLp)
  have b := (h.mul (.of_forall (fun _ => rfl)) v).ibp hk
    ⟨.of_forall (watch_short _), pass.restrict _⟩ hu (H := Tatom f.tile.R v)
    (.inr fun s _ => by ugrow [hv.mono fun a => eval_le_Tatom f.tile.R a.1 s])
  apply Budget.Bound.trans (.of_ev_eq _) b
  filter_upwards [hc, hu, hv] with i hc hu hv using congrArg norm (duet_bill hc hu.1 hv)

variable [Stage] [Kit] [RawKit] [TieSym] [Span]

lemma atom (he : Stand e) (hf : Stand f) (h : Both e f F)
    (hu : Ev (Test e u)) (hv : Ev (Test f v)) :
    ‖duet F u v‖ ≲[faint] Tatom e.tile.R u * Tatom f.tile.R v := by
  have swap := (hc.and (hu.and hv)).mono fun a => duet_swap a.1 a.2.1.1 a.2.2.1
  have a := first hc he.frequency h.fst hu hv
  have c : Ev (Continuous (Function.uncurry (fun s t => F t s))) :=
    hc.mono fun c => c.comp continuous_swap
  have b := first c hf.frequency h.snd hv hu
  price [a, b, he.radius_ok, hf.radius_ok, swap.mono (fun e => congrArg norm e),
    atom_rates _ u he.radius_ok, atom_rates _ v hf.radius_ok]

theorem pair (he : Stand e) (hf : Stand f) (h : Both e f F)
    (hu : Ev (Signal e u)) (hv : Ev (Signal f v)) :
    ‖duet F u v‖ ≲[faint] T e.tile.R u * T f.tile.R v := by
  have c : Ev (Continuous (Function.uncurry (fun s t => F t s))) :=
    hc.mono fun c => c.comp continuous_swap
  refine (localize (fun u => duet F u v)
    (A := T f.tile.R v) ?_ ?_ hu).trans (by ugrow [])
  · exact (hc.and hv).mono fun a _ _ => add_test (duet_cont a.1 a.2.test.1)
  intro u hu
  have eq := (hc.and (hu.and hv)).mono fun a => duet_swap a.1 a.2.1.1 a.2.2.test.1
  suffices b : ‖duet (fun s t => F t s) v u‖ ≲[faint] Tatom e.tile.R u * T f.tile.R v by
    vgrow [eq, b]
  exact localize (fun v => duet (fun s t => F t s) v u)
    ((c.and hu).mono fun a _ _ => add_test (duet_cont a.1 a.2.1))
    (fun v hv => (atom c hf he ⟨h.snd, h.fst⟩ hv hu).trans (by ugrow [])) hv

end Both
end

/-! ## Spatial kernels for the ray test

Write the comparable part of the test as a spacetime integral against
a field. Here we build the relevant kernel (`fog`) and charge its
primitive in terms of the time Schur bounds above.

We also need the same primitive in a two-ray test.
-/

lemma on_watch {e : Event} {t} (ht : t ∈ watch e) : window e.center.1 ∈ 𝓝 t :=
  _root_.Metric.closedBall_mem_nhds_of_mem
    (lt_of_le_of_lt ht (by norm_num : (1 : ℝ) / 20 < 1 / 10))

lemma on_watch' {e : Hy Event} {t : Hy ℝ} (ht : Ev (t ∈ watch e)) :
    Ev (t ∈ window e.center.1) :=
  ht.mono fun h => mem_of_mem_nhds (on_watch h)

open Glaze
open WGeo (Ray.FlowTheory Ray.GaugeTheory)

abbrev Fiber := Ix.State → ℂ

section

variable [Request] [Design] [Moment] [Horizon] [StagePt] [KitPt] [RawKit] [TieSym]

def fog (e : Event) (p : Rail) (t : ℝ) (x : ESU) : Fiber :=
  p.ribbon e t • toFn (spray e (p.y t) (p.a t)) x

def gum (e : Event) (p : Rail) (g : ESU → Tip → Fiber) (t : ℝ) (x : ESU) :=
  p.ribbon e t • g x ((p.turn e).tip t)

lemma fog_combo (e : Event) (p : Rail) (t x) :
    fog e p t x = p.ribbon e t • comboK opK e.tile e.k x ((p.turn e).tip t) := by
  rw [fog, spray_combo, Rail.tip, Rail.turn_y, Rail.turn_a]

end

section
variable [Request] [Design] [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span]

/-- A ray with kernel ready to use. -/
structure Route (e : Hy Event) (p : Hy Rail) : Prop extends Stand e, Riding p where
  fog_cont : Ev (Continuous (Function.uncurry (fog e p)))

namespace Route
variable {e : Hy Event} {p : Hy Rail} (h : Route e p)
include h

lemma ribbon (t : Hy ℝ) : p.ribbon e t ≲ 1 := h.sign _

lemma source_tip {t : Hy ℝ} (ha : Ev (active e (p.y t))) :
    Ev (source e.tile ((p.turn e).tip t)) := by
  simp only [Rail.tip, Rail.turn_y]
  exact h.source ha _

variable [Ray.FlowTheory]

lemma cont : Ev (Continuous p.y ∧ Continuous p.a) := by
  filter_upwards [h.follows, h.geom.good] with i hp hg using ⟨hp.cont_y hg, hp.cont_a hg⟩

variable [GeoMetric]

lemma dark {t : Hy ℝ} (ha : ¬Ev (active e (p.y t))) :
    Ev (p.ribbon e =ᶠ[𝓝 t] (fun _ => 0)) := by
  obtain ⟨_, _, hs⟩ := h.site
  filter_upwards [hs, h.cont, ev_not.mpr ha] with i hs hp ha using ribbon_zero_near hs hp.1 ha

lemma toll [Ray.GaugeTheory] :
    ∃ q, Charge e (burst e) q ∧
      ∀ t : Hy ℝ, Ev (t ∈ window e.center.1) →
        Ev (DifferentiableAt ℝ (p.ribbon e) t) ∧
        (q t ≲[coarse] 1) ∧
        |deriv (p.ribbon e) t| ≲ e.tile.R⁻¹ + |q t| := by
  obtain ⟨_, _, hs⟩ := h.site
  obtain ⟨τ, hτ⟩ := h.ribbon_cost hs
  refine ⟨_, (charge_spike e ⟨h.hwall.1.left, h.hwall.2⟩ τ).mul _, fun t ht => ⟨(hτ t).1, ?_⟩⟩
  price [h.hwall, h.rule, (hτ t).2 ht]

end Route

end

section
variable [Request] [Design]

def mist [Moment] [StagePt] [KitPt] (j : ℕ) (e : Event) (p : Rail) (t : ℝ) (x : ESU) :=
  hood j e.tile e.k x ((p.turn e).tip t)

def reachD [Moment] [StagePt] [KitPt] (e : Event) (p : Rail) (t : ℝ) (x : ESU) :=
  distK e.k x ((p.turn e).tip t)

def rayLoss [Moment] [StagePt] [KitPt] (e : Event) (p : Rail) (q : ℝ → ℝ) (t : ℝ) (x : ESU) :=
  e.k * reachD e p t x / e.tile.R + |q t|

namespace BillPrices
attribute [scoped price_def] rayLoss reachD
end BillPrices

variable [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span]

structure Mist (j : ℕ) (e : Hy Event) (p : Hy Rail)
    (g : Hy (ℝ → ESU → Fiber)) (q : Hy (ℝ → ℝ)) : Prop where
  charge : Charge e (burst e) q
  cont (t : Hy ℝ) : Ev (Continuous (g t))
  dark {t : Hy ℝ} (ha : ¬Ev (active e (p.y t))) :
    Ev (g =ᶠ[𝓝 t] 0 ∧ fog e p t = 0)
  bound {t : Hy ℝ} (ht : Ev (t ∈ window e.center.1)) : q t ≲[coarse] 1
  prim {t : Hy ℝ} (ht : Ev (t ∈ window e.center.1)) (x : Hy ESU) :
    let M := (mist j e p t x : Hy ℝ)
    Prim faint t (fog e p t x) (fun t => g t x)
      M (M / e.k) (M / e.k * rayLoss e p q t x)

variable {e : Hy Event} {p : Hy Rail}

lemma Route.forecast [Ray.FlowTheory] [Ray.GaugeTheory] [GeoMetric] [GlazeAPI] [Sparse]
    (h : Route e p) (j : ℕ) :
    ∃ g q, Mist j e p g q := by
  obtain ⟨q, hq, hd⟩ := h.toll
  obtain ⟨C, g, _, hc, hs⟩ := h.single j
  let G : Hy (ℝ → ESU → Fiber) := gum e p g
  have dark {t : Hy ℝ} (ha : ¬Ev (active e (p.y t))) :
      Ev (G =ᶠ[𝓝 t] 0 ∧ fog e p t = 0) := by
    filter_upwards [h.dark ha] with i hd
    refine ⟨?_, funext fun x => by rw [fog, hd.self_of_nhds, zero_smul]; rfl⟩
    filter_upwards [hd] with s hz
    unfold G
    funext x
    rw [gum, hz, zero_smul]
    rfl
  let r : Hy Rail := p.turn e
  have hr : Riding r := h.toRiding.turn _
  refine ⟨G, q, hq, ?_, dark, fun ht => (hd _ ht).2.1, ?_⟩
  · intro t
    by_cases ha : Ev (active e (p.y t))
    swap
    · exact (dark ha).mono fun a => a.1.self_of_nhds.symm ▸ continuous_const
    filter_upwards [hs, h.source_tip ha] with i hs ha
    have : Continuous (fun x => g x (r.tip t)) := by
      rw [continuous_iff_continuousAt]
      intro x
      obtain ⟨f, hf, e⟩ := hs.nice x (tip_on ..) ha
      simp only [e]
      apply hf.continuousAt.comp (f := fun x => embed x (r.tip t))
      exact ((continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).prodMk
        continuous_const).continuousAt
    exact (continuous_const (y := p.ribbon e t)).smul this
  · intro t ht x M
    by_cases ha : Ev (active e (p.y t))
    swap
    · apply Prim.of_zero ((dark ha).mono fun a => congrFun a.2 x)
      exact (dark ha).mono fun a => a.1.mono fun _ eq => congrFun eq x
    have ht' := hs.and (h.source_tip ha)
    have b := ht'.mono fun a => (a.1.bound x (w := r.tip t) (tip_on ..) a.2).2.2
    have d := (ht'.and hr.advances).mono fun a => a.1.1.along x (a.2 t) (tip_on ..) a.1.2
    have prim : Prim faint t (comboK opK e.tile e.k x (r.tip t))
        (fun t => g x (r.tip t)) M (M / e.k) (M * reachD e p t x / e.tile.R) := by
      unfold M RayPrice.mist reachD
      refine ⟨d.left, ?_, ?_, ?_⟩
      · vgrow [b.left, hc]
      · vgrow [b.right, hc]
      · vgrow [d.right, hc, hr.rate_size t]
    simp only [fog_combo]
    apply (prim.smul (hd t ht).1).mono
    · ugrow [h.ribbon t]
    · ugrow [h.ribbon t]
    · price [h.ribbon t, (hd t ht).2.2, h.rule]

def dotCLM : Fiber →L[ℝ] Fiber →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap <|
    LinearMap.toContinuousLinearMap.toLinearMap.comp (dotProductBilin ℝ ℝ)

namespace Stand

variable (h : Stand e)
include h

omit [RawKit] [TieSym] [Span] h in
lemma mist_bound (e : Hy Event) (j : ℕ) (p : Hy Rail) (t : Hy ℝ) (x : Hy ESU) :
    reachD e p t x ^ 3 * radar e x ((p.turn e).tip t) ^ j * mist j e p t x ≲ 1 := by
  unfold reachD mist
  ugrow [hood_one e x ((p.turn e).tip t) j]

lemma mist_low (j : ℕ) (p : Hy Rail) (t : Hy ℝ) (x : Hy ESU) :
    reachD e p t x ^ 3 * mist j e p t x ≲ 1 := by
  have : 1 ≲ radar e x ((p.turn e).tip t) ^ j := by
    have h : 1 ≲ radar e x ((p.turn e).tip t) := by ugrow [h.radar_size x ((p.turn e).tip t)]
    simpa using h.pow j
  ugrow [this, mist_bound e j p t x]

lemma mist_iso (j : ℕ) (p : Hy Rail) (t : Hy ℝ) (x : Hy ESU) :
    reachD e p t x ^ 3 * (pitch e * reachD e p t x) ^ j * mist j e p t x ≲ 1 := by
  have hp : pitch e * reachD e p t x ≲ radar e x ((p.turn e).tip t) := by
    unfold pitch radar
    price [h.rule]
  ugrow [hp.pow j, mist_bound e j p t x]

end Stand

namespace Mist
variable {j : ℕ} {q : Hy (ℝ → ℝ)} {g : Hy (ℝ → ESU → Fiber)} (h : Mist j e p g q)
  {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
  [Nonempty Y] {μ : Hy (Measure Y)}
include h

lemma tester_integ (he : Route e p) (fm : Ev (IsFiniteMeasure μ))
    {X : Hy (Y → ESU)} {V : Hy (Y → Fiber)} {B : Hy ℝ}
    (hc : Ev (Continuous X ∧ Continuous V))
    (bd : ∀ y : Hy Y, ‖V y‖ ≲[coarse] B) :
    Ev (Integ μ (window e.center.1)
      (fun t y => fog e p t (X y) ⬝ᵥ V y) (fun t y => g t (X y) ⬝ᵥ V y)) := by
  apply integ_of_cap fm coarse B
  · intro t _
    filter_upwards [he.fog_cont, h.cont t, hc] with i hf hg hc
    exact ⟨((hf.comp (continuous_const.prodMk hc.1)).dotProduct hc.2).aestronglyMeasurable,
      ((hg.comp hc.1).dotProduct hc.2).aestronglyMeasurable⟩
  intro t ht y
  let x : Hy ESU := X y
  have z := ((h.prim ht x).widen widen).pair dotCLM (V y)
  have hd : reachD e p t x ≐[coarse] 1 := by
    price [he.poly, he.one, cdist_cost x ((p.turn e).tip t).y]
  have z' := z.mono (A' := B) (B' := B) (C' := B)
  have hw :
      let M := (mist j e p t x : Hy ℝ)
      (M * ‖V y‖ ≲[coarse] B) ∧
      (M / e.k * ‖V y‖ ≲[coarse] B) ∧
      M / e.k * rayLoss e p q t x * ‖V y‖ ≲[coarse] B := by
    unfold rayLoss
    dsimp only
    ugrow [bd y, he.poly, hd, h.bound ht, he.mist_low j p t x]
  have P := z' hw.1 hw.2.1 hw.2.2
  exact ⟨P.diff, P.size, P.prim, P.residual⟩

lemma edge (he : Route e p) (fm : Ev (IsFiniteMeasure μ))
    {X : Hy (ℝ → Y → ESU)} {V : Hy (ℝ → Y → Fiber)}
    {S : Hy (Set ℝ)} {b : Hy (ℝ → ℝ)} {z a : Hy ℝ}
    (ha : burst e ≲[faint] a)
    (hc : ∀ s : Hy ℝ, Ev (s ∈ S) → Ev (Continuous (X s) ∧ Continuous (V s)))
    (bd : ∀ s : Hy ℝ, Ev (s ∈ S) → ∃ B : Hy ℝ, ∀ y : Hy Y, ‖V s y‖ ≲[coarse] B)
    (cost : ∀ s t : Hy ℝ, Ev (s ∈ S) → Ev (t ∈ watch e) → Ev (active e (p.y t)) →
      Pass faint μ fun y v =>
        let A := (v * mist j e p t (X s y) * ‖V s y‖ : Hy ℝ)
        (A ≲[faint] kernel e.k s t * b s * e.k) ∧
        A * reachD e p t (X s y) ≲[faint] kernel e.k s t * b s * z * e.tile.R) :
    Edge e S b z a (fun s t => ∫ y, fog e p t (X s y) ⬝ᵥ V s y ∂μ) := by
  refine ⟨q, h.charge.weaken ha, fun s hs =>
    ⟨fun t => ∫ y, g t (X s y) ⬝ᵥ V s y ∂μ, fun t ht => ?_⟩⟩
  by_cases ht' : Ev (active e (p.y t))
  swap
  · apply Prim.of_zero
    · filter_upwards [h.dark ht'] with i he
      simp [he.2]
    · filter_upwards [h.dark ht'] with i he
      filter_upwards [he.1] with u hu
      simp [hu]
  obtain ⟨_, hb⟩ := bd s hs
  apply pass_prim (cost s t hs ht ht')
    (h.tester_integ he fm (hc s hs) hb) (ht.mono fun ht => on_watch ht)
  intro y v pos hy
  apply ((h.prim (on_watch' ht) (X s y)).pair dotCLM (V s y)).mono
  · ugrow [hy.1, pos]
  · ugrow [hy.1, pos, he.one]
  · unfold rayLoss
    ugrow [hy.1, hy.2, pos, he.rule]

end Mist
end

/-! ## One ray against a field with slice-sup bounds -/

lemma tip_unit [StagePt] [KitPt] (p : Rail) (t : ℝ) : rad (space (p.tip t).π) = 1 := by
  change rad (space (vecT _ _)) = 1
  rw [space_vecT]
  exact p.unit t

section
variable [Request] [Design] [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span]

lemma Stand.time_fee {e : Hy Event} (he : Stand e) (p : Hy Rail) (s t : Hy ℝ) (y : Hy S3) :
    1 ≲ kernel e.k s t * reachD e p t (s, y) := by
  let w : Hy Tip := (p.turn e).tip t
  price [he.one, show Ev (0 ≤ arc s t ∧ arc s t ≤ cdist (s, y) w.y) from
    .of_forall ⟨arc_nonneg .., le_max_left ..⟩]

namespace Route
variable [LocalGeoAPI] {e : Hy Event} {p : Hy Rail} (h : Route e p)
include h

lemma tube (s t : Hy ℝ) (ha : Ev (active e (p.y t))) :
    Pass faint area3 (fun y v =>
      v * mist 4 e p t (s, y) * (1 + pitch e * reachD e p t (s, y)) ≲[faint]
        kernel e.k s t / e.k) := by
  let w : Hy Tip := (p.turn e).tip t
  refine ((h.frequency.tube _ s w (h.source_tip ha) (.of_forall (tip_unit ..))).and
    (h.frequency.spatial s w.y)).mono ?_
  intro y v _ hv
  let x : Hy ESU := (s, y)
  have bd : reachD e p t x ^ 3 *
      (1 + pitch e * reachD e p t x + e.k * thin e.tile x w) ^ 4 * mist 4 e p t x ≲ 1 :=
    Stand.mist_bound ..
  have hp : Ev (0 < pitch e) := by unfold pitch; price [h.one, h.slit]
  by_cases hz : cdist x w.y ≺ 1
  · price [h.one, h.time_fee p s t y, bd, hv.1 hz, hp]
  · price [h.rule, h.pitch_fee, h.time_fee p s t y, bd, hv.2, hp, hz]

end Route
end

def shiftSet [Period] : Set ℝ := Ioc 0 Period.len

lemma shift_short [Period] : IShort shiftSet :=
  ⟨measurableSet_Ioc, Period.len / 2, fun _ h =>
    abs_le.mpr ⟨by rarith [h.1], by rarith [h.2]⟩⟩

lemma peel [BaseAPI] [Period] (f : ESU → ℂ) (hc : Continuous f) :
    (∫ x, f x ∂cylVol) = ∫ s in shiftSet, ∫ y, f (s, y) ∂area3 :=
  integral_prod f (memLp_one_iff_integrable.mp (memLp_cylVol hc))

section
variable [Request] [Design] [Moment] [Horizon] [StagePt] [KitPt] [RawKit] [TieSym]

def flash (e : Event) (p : Rail) (t : ℝ) (v : RawField) :=
  p.ribbon e t • cbra (spray e (p.y t) (p.a t)) (e.turnRaw v)

lemma flash_eq [BaseAPI] [CutAPI] {e : Event} (hk : 1 ≤ e.k) (ho : Optics e .actual)
    (p : Rail) (t : ℝ) {v : RawField} (hv : Lit (e.turnRaw v)) :
    flash e p t v = ∫ x, fog e p t x ⬝ᵥ toFn (e.turnRaw v) x ∂cylVol := by
  rw [flash, state_pair (.to_fn ((spray_finite hk ho ..).fits _)) hv.rep]
  simp only [fog, smul_dotProduct, integral_smul]

end

section
variable [Request] [Design] [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span]
variable [Ray.FlowTheory] [Ray.GaugeTheory] [BaseAPI] [TimeAPI] [LocalGeoAPI]
  [GlazeAPI] [MirrorOK] [ReflectionAPI] [CutAPI] [Sparse]

lemma Route.single {e : Hy Event} {p : Hy Rail} (h : Route e p)
    {u : Hy (ℝ → ℂ)} (hu : Ev (Signal e u)) {A : Hy ℝ} (ha : Ticket e u A)
    {v : Hy RawField} (hv : Ev (Lit v)) :
    ‖∫ t, u t * flash e p t v‖ ≲[faint] A * edgeNorm v / e.k ^ (1.5 : ℝ) := by
  let b : Hy (ℝ → ℝ) := fun s => brink v s / e.k ^ 2
  have quick : Quick shiftSet b (edgeNorm v / e.k ^ 2) := by
    refine ⟨.of_forall shift_short, (Pass.two (hv.mono fun a => a.brink_lp)).mono ?_⟩
    intro s z _ hb
    unfold b edgeNorm
    ugrow [hb]
  obtain ⟨tc, tb⟩ := turn_lit e hv
  let V : Hy (ℝ → S3 → Fiber) := fun s y => toFn (e.turnRaw v) (s, y)
  have bd (s : Hy ℝ) (y : Hy S3) : ‖V s y‖ ≲ brink v s := by
    refine (tb _).trans ?_
    have : Ev (‖toFn v (e.turn (s, y))‖ ≤ brink v s) := by
      filter_upwards [hv] with i hv
      exact (hv.le_brink _ _).trans (congrArg (brink v) (turn_clock e (s, y))).le
    vgrow [this]
  let F : Hy (ℝ → ℝ → ℂ) := fun s t => ∫ y, fog e p t (s, y) ⬝ᵥ V s y ∂area3
  have eq : Ev ((∫ t, u t * flash e p t v) = ∫ t, u t * ∫ s in shiftSet, F s t) := by
    filter_upwards [tc, h.fog_cont, h.one, h.eye] with i tc hf hk ho
    have key (t) : flash e p t v = ∫ s in shiftSet, F s t :=
      (flash_eq hk ho p t tc).trans
        (peel _ ((hf.comp (continuous_const.prodMk continuous_id)).dotProduct tc.cont))
    simp_rw [key]
  have hc : Ev (Continuous (Function.uncurry F)) := by
    filter_upwards [tc, h.fog_cont] with i tc hf
    let r (z : (ℝ × ℝ) × S3) : ESU := (z.1.1, z.2)
    have cr : Continuous r := continuous_fst.fst.prodMk continuous_snd
    have HH := (hf.comp (continuous_fst.snd.prodMk cr)).dotProduct (tc.cont.comp cr)
    change Continuous (fun z : ℝ × ℝ => ∫ y, fog e p z.2 (z.1, y) ⬝ᵥ V z.1 y ∂area3)
    rw [← Measure.restrict_univ (μ := area3)]
    exact continuous_parametric_integral_of_continuous
      (f := fun (z : ℝ × ℝ) y => fog e p z.2 (z.1, y) ⬝ᵥ V z.1 y) HH isCompact_univ
  have edge : Edge e shiftSet b (penalty e) (burst e) F := by
    obtain ⟨g, q, hg⟩ := h.forecast 4
    refine hg.edge h (.of_forall inferInstance) .rfl (fun s _ => tc.mono fun c =>
      ⟨continuous_const.prodMk continuous_id,
        c.cont.comp (continuous_const.prodMk continuous_id)⟩)
      (fun s _ => ⟨brink v s, fun y => by ugrow [bd s y]⟩) ?_
    intro s t _ _ ha
    apply (h.tube s t ha).mono
    intro y z _ hb
    dsimp only [b, penalty]
    have hp : Ev (0 < pitch e) := by unfold pitch; price [h.slit, h.one]
    price [hb, bd s y, h.rule, h.pitch_fee, hp]
  vgrow [edge.single h.toStand quick hc hu ha, eq, h.one]

end

/-! ## Rapid tails -/

section
variable [Request] [Design] [Scene]

lemma rapid {z x A : Hy ℝ} (hx : 1 ≺[faint] x) (ha : A ≲[coarse] 1)
    (h : ∀ n : ℕ, x ^ n * z ≲[faint] A) : z ≺[coarse] 1 := by
  intro hz
  have hX : Huge 0 |x| := by
    intro y hy
    obtain ⟨c, e⟩ := std_zero_iff.mp hy
    ugrow [e, hx]
  have hp := (huge.poly_le_iff_lt hX).mpr (by ugrow [hx])
  obtain ⟨d, hd, e⟩ := hX.bound_poly_iff.mp ((ha.trans hz).mono hp)
  obtain ⟨c, eq⟩ := std_zero_iff.mp hd
  obtain ⟨n, hn⟩ := exists_nat_gt c
  have hw : Ev (|A| ≤ |x ^ n| * |z|) := by
    filter_upwards [e, eq, hX 1 (.const _)] with i e eq px
    refine e.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    rw [eq, abs_pow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le px.le hn.le
  have p : x * x ^ n * z ≲[faint] A := by simpa only [pow_succ'] using h (n + 1)
  have nn : Ev (x ^ n ≠ 0) :=
    (hX 0 (.const _)).mono fun a => pow_ne_zero _ (abs_pos.mp a)
  exact hx (by ugrow [hw, p, hz, nn])

end

section

variable [Request] [Design] [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span] {e : Hy Event}

/-- Resonance at the kernel's spatial decay scale. -/
def CloseBy (e : Hy Event) (y x : Hy ESU) :=
  pitch e * cdist y x ≲[faint] 1

omit [Stage] [Kit] [RawKit] [TieSym] [Span] in
lemma cyl_tiny [Sparse] {f : Hy (ESU → ℂ)} (h : ∀ x : Hy ESU, ‖f x‖ ≺[coarse] 1) :
    ‖∫ x, f x ∂cylVol‖ ≺[coarse] 1 := by
  intro bad
  apply gap
  have less : ‖∫ x, f x ∂cylVol‖ ≲[faint] m * ‖∫ x, f x ∂cylVol‖ :=
    cyl_integral fun x => by ugrow [h x, coarse_m, widen, bad]
  ugrow [less, bad]

lemma Stand.response_tail [GeoMetric] [BaseAPI] [MirrorOK] [ReflectionAPI] [GlazeAPI] [Sparse]
    (he : Stand e) (y x : Hy ESU) (a : Hy S2) :
    ‖toFn (e.response .actual y a) x‖ ≲[coarse] 1 ∧
      (¬CloseBy e y x → ‖toFn (e.response .actual y a) x‖ ≺[coarse] 1) := by
  have all (j : ℕ) :
      (pitch e * sep e x y) ^ j * ‖toFn (e.response .actual y a) x‖ ≲[faint] e.k ^ 3 := by
    ugrow [he.response_iso j y a x, he.sep_fee x y]
  refine ⟨by ugrow [all 0, he.poly, widen], fun h =>
    rapid ?_ (by ugrow [he.poly]) all⟩
  unfold sep
  unfold CloseBy at h
  price [he.one, h, show Ev (cdist y x = _) from .of_forall (cdist_comm y x)]

lemma Stand.reachD_eq [GeoMetric] (he : Stand e) (p : Hy Rail) (t : Hy ℝ) (x : Hy ESU) :
    Ev (reachD e p t x = sep e (p.y t) (e.turn x)) := by
  filter_upwards [he.turn (p.y t) (e.turn x)] with i h
  change _ + cdist x ((p.turn e).y t) = _
  rw [Rail.turn_y, sep, ← h, cdist_comm, show e.turn (e.turn x) = x by
    unfold Event.turn; split
    · exact ESU.mirror_mirror _
    · rfl]

namespace Route

variable [Ray.FlowTheory] [Ray.GaugeTheory] [GeoMetric] [GlazeAPI] [Sparse]
  {p : Hy Rail} (he : Route e p)
include he

lemma fog_tail {t : Hy ℝ} (ht : Ev (t ∈ watch e)) (x : Hy ESU) :
    ‖fog e p t x‖ ≲[coarse] 1 ∧
      (¬CloseBy e (p.y t) (e.turn x) → ‖fog e p t x‖ ≺[coarse] 1) := by
  have floor : 1 ≲ e.k * reachD e p t x := by price [he.one]
  have all (j : ℕ) :
      (pitch e * reachD e p t x) ^ j * ‖fog e p t x‖ ≲[faint] e.k ^ 3 := by
    obtain ⟨_, _, g⟩ := he.forecast j
    ugrow [(g.prim (on_watch' ht) x).size, he.mist_iso j p t x, floor]
  refine ⟨by ugrow [all 0, he.poly, widen], fun h =>
    rapid ?_ (by ugrow [he.poly]) all⟩
  have eq := he.reachD_eq p t x
  unfold sep at eq
  unfold CloseBy at h
  price [he.one, h, eq]

lemma flash_tiny [CutAPI] [BaseAPI] [MirrorOK] [ReflectionAPI]
    {t : Hy ℝ} (ht : Ev (t ∈ watch e)) {v : Hy RawField} (hv : Ev (Lit v))
    (loc : Ev (active e (p.y t)) → ∀ x : Hy ESU, ‖toFn v x‖ ≲[coarse] 1 ∧
      (CloseBy e (p.y t) x → ‖toFn v x‖ ≺[coarse] 1)) :
    ‖flash e p t v‖ ≺[coarse] 1 := by
  by_cases ha : Ev (active e (p.y t))
  swap
  · vgrow [show Ev (flash e p t v = 0) from (he.dark ha).mono fun h => by
      rw [flash, h.self_of_nhds, zero_smul]]
  obtain ⟨hc, hb⟩ := turn_lit e hv
  have eq := ((he.one.and he.eye).and hc).mono fun z => flash_eq z.1.1 z.1.2 p t z.2
  have small :
      ‖∫ x, fog e p t x ⬝ᵥ toFn (e.turnRaw v) x ∂cylVol‖ ≺[coarse] 1 := by
    apply cyl_tiny
    intro x
    have d := dot_cost (fog e p t x) (toFn (e.turnRaw v) x)
    by_cases h : CloseBy e (p.y t) (e.turn x)
    · ugrow [d, hb x, (loc ha _).2 h, (he.fog_tail ht x).1]
    · ugrow [d, hb x, (loc ha (e.turn x)).1, (he.fog_tail ht x).2 h]
  vgrow [small, eq]

end Route
end

/-! ## Matched pairs

A pair of rays at nearby frequencies and shell sizes. Treat the two orientations,
since we want to differentiate whichever path atom has lower frequency.
-/

section
variable [Request] [Design] [Moment] [Horizon] [StagePt] [KitPt] [RawKit] [TieSym]

def sound (e : Event) (p : Rail) (t : ℝ) :=
  e.response .actual (p.y t) (p.a t)

def chime (e : Event) (p : Rail) (f : Event) (q : Rail) (o : Option ℝ) (t s : ℝ) :=
  e.current .actual (p.y t) (p.a t)
    (o.elim (sound f q s) (fun l => cut l (sound f q s)))

def hum (e : Event) (p : Rail) (f : Event) (q : Rail) (t s : ℝ) :=
  flash e p t (sound f q s)

def ringK (e : Event) (p : Rail) (f : Event) (q : Rail) (t s : ℝ) :=
  cbra (sound e p t) (opK (sound f q s))

end

section
variable [Request] [Design] [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span]

structure Concert (e : Hy Event) (p : Hy Rail) (f : Hy Event) (q : Hy Rail) : Prop where
  left : Route e p
  right : Route f q
  matched : Ev (Matched e f)
  radius : e.tile.R ≐ f.tile.R

/-- Negligible unless both sources active and near each other. -/
def Hush (e : Hy Event) (p : Hy Rail) (f : Hy Event) (q : Hy Rail) (F : Hy (ℝ → ℝ → ℂ)) :=
  ∀ t s : Hy ℝ, Ev (t ∈ watch e) → Ev (s ∈ watch f) →
    (1 ≲[coarse] ‖F t s‖) →
    Ev (active e (p.y t) ∧ active f (q.y s)) ∧ CloseBy e (p.y t) (q.y s)

variable {e f : Hy Event} {p q : Hy Rail}

lemma Stand.sound_lit [BaseAPI] (h : Stand e) (p : Hy Rail) (t : Hy ℝ) :
    Ev (Lit (sound e p t)) := by
  filter_upwards [h.eye] with i o
  have hf : FinSupp (sound e p t) := o.response_finite ..
  exact ⟨hf.fits _, (cm_toFn_fin hf).continuous⟩

lemma Stand.sound_dark (h : Stand e) {t : Hy ℝ}
    (hn : ¬Ev (RayPrice.active e (p.y t))) :
    Ev (sound e p t = 0) := by
  have hs : Ev (e.signed (p.y t) = 0) := by
    by_contra ha
    exact hn (h.active (ev_not.mpr ha))
  exact hs.mono fun hs => by rw [sound, Event.response_eq, hs, zero_smul]

namespace Concert
variable (h : Concert e p f q)
include h

lemma swap : Concert f q e p :=
  ⟨h.right, h.left, h.matched.mono fun h => ⟨h.2, h.1⟩, h.radius.symm⟩

lemma freq : e.k ≐ f.k := by
  have h₁ := h.matched
  unfold Matched at h₁
  ugrow [h.left.one, h.right.one, h₁]

lemma rules :
    Ev (1 ≤ e.k ∧ 0 < e.tile.R ∧ 1 ≤ f.k ∧ 0 < f.tile.R) ∧
    e.k ≐ f.k ∧ e.tile.R ≐ f.tile.R ∧ pitch e ≐ pitch f := by
  ugrow [h.freq, h.radius, h.left.rule, h.right.rule, h.left.pitch_fee, h.right.pitch_fee]

lemma close [GeoMetric] {x y : Hy ESU} (hc : CloseBy f y x) : CloseBy e x y := by
  unfold CloseBy at *
  ugrow [h.rules, hc, show Ev (cdist x y = _) from .of_forall (cdist_comm x y)]

lemma share [LocalGeoAPI] (t s : Hy ℝ) :
    Pass faint cylVol (fun x v =>
      let d₁ := (reachD e p t x : Hy ℝ)
      let d₂ := (sep f (e.turn x) (q.y s) : Hy ℝ)
      (v ≲[faint] d₁ ^ 4) ∧ (v ≲[faint] d₂ ^ 4) ∧
      1 ≲ kernel e.k s t * (d₁ + d₂)) := by
  let w : Hy Tip := (p.turn e).tip t
  let z : Hy ESU := q.y s
  refine ((h.left.frequency.cyl w.y grid_cost).and
    (h.right.frequency.cyl (e.turn z) grid_cost)).mono ?_
  intro x v _ hv
  have eq : Ev (cdist (e.turn x) z = cdist x (e.turn z)) := by
    filter_upwards [h.left.turn x (e.turn z)] with i h
    rw [← h, show e.turn (e.turn z) = z by
      unfold Event.turn; split
      · exact ESU.mirror_mirror _
      · rfl]
  refine ⟨hv.1, ?_, ?_⟩
  · dsimp only [sep]
    price [hv.2, eq, h.right.one]
  · have time : Ev (arc s t ≤ cdist (p.y t) (e.turn x) + cdist (e.turn x) z) :=
      .of_forall (by
        intro
        rw [arc_comm]
        exact le_trans (b := cdist (p.y t) z) (le_max_left ..) (cdist_triangle ..))
    dsimp only [sep]
    have eq := h.left.reachD_eq p t x
    unfold sep at eq
    price [eq, h.rules, time, show Ev (0 ≤ arc s t) from .of_forall (arc_nonneg ..)]

variable [Ray.FlowTheory] [Ray.GaugeTheory] [GlazeAPI] [Sparse] [BaseAPI]
  [MirrorOK] [ReflectionAPI] [CutAPI]

lemma hush_hum [GeoMetric] : Hush e p f q (hum e p f q) := by
  intro t s ht _ hn
  by_contra hno
  suffices tiny : ‖hum e p f q t s‖ ≺[coarse] 1 from tiny hn
  refine h.left.flash_tiny ht (h.right.sound_lit q s) ?_
  intro ha x
  refine ⟨(h.right.response_tail (q.y s) x (q.a s)).1, fun hx => ?_⟩
  by_cases hb : Ev (active f (q.y s))
  swap
  · have : Ev (toFn (sound f q s) x = 0) :=
      (h.right.sound_dark hb).mono fun z => by rw [z, map_zero]; rfl
    vgrow [this]
  apply (h.right.response_tail (q.y s) x (q.a s)).2
  intro hc
  apply hno
  refine ⟨ha.and hb, ?_⟩
  have hc := h.close hc
  unfold CloseBy at hx hc ⊢
  price [hx, hc, show Ev (cdist (p.y t) (q.y s) ≤ _) from
    .of_forall (cdist_triangle (p.y t) x (q.y s))]

lemma half_hum [LocalGeoAPI] : Half e f (hum e p f q) := by
  have hv (s : Hy ℝ) := turn_lit e (h.right.sound_lit q s)
  let V : Hy (ℝ → ESU → Fiber) := fun s => toFn (e.turnRaw (sound f q s))
  have eq : Ev ((fun s t => ∫ x, fog e p t x ⬝ᵥ V s x ∂cylVol) =
      fun s t => hum e p f q t s) := by
    have hc : Ev (∀ s, Lit (e.turnRaw (sound f q s))) := ev_forall.mpr fun s => (hv s).1
    filter_upwards [h.left.one, h.left.eye, hc] with i hk ho hc
    exact funext fun s => funext fun t => (flash_eq hk ho p t (hc s)).symm
  have bound (s : Hy ℝ) (x : Hy ESU) :
      sep f (e.turn x) (q.y s) ^ 3 * ‖V s x‖ ≲[faint] 1 := by
    have tb := (hv s).2 x
    unfold V
    unfold sound at tb ⊢
    ugrow [tb, h.right.response_iso 0 (q.y s) (q.a s) (e.turn x)]
  apply Edge.congr _ eq
  obtain ⟨_, _, hg⟩ := h.left.forecast 0
  refine hg.edge (X := fun _ x => x) h.left (.of_forall inferInstance) (by price [])
    (fun s _ => (hv s).1.mono fun c => ⟨continuous_id, c.cont⟩) ?_ ?_
  · intro s _
    exact ⟨1, fun x => by ugrow [bound s x, h.right.sep_fee (e.turn x) (q.y s),
      h.right.poly, widen]⟩
  intro s t _ _ _
  apply (h.share t s).mono
  intro x v _ hv
  have lo : 1 ≲ e.k * reachD e p t x := by price [h.left.one]
  dsimp only at hv ⊢
  ugrow [hv, lo, bound s x, h.left.mist_low 0 p t x, h.left.rule]

end Concert
end

section
variable [Request] [Design] [Moment] [Horizon]

def dress (e : Event) (p : Rail) (f : Event) (q : Rail) (F : ℝ → ℝ → ℂ) (t s : ℝ) :=
  p.ribbon e t • ((parity e * parity f) * q.ribbon f s) • F t s

lemma dress_swap (e : Event) (p : Rail) (f : Event) (q : Rail) (F : ℝ → ℝ → ℂ) (t s : ℝ) :
    dress f q e p (fun s t => F t s) s t = dress e p f q F t s := by
  rw [dress, dress, smul_smul, smul_smul]
  simp only [mul_comm, mul_assoc, mul_left_comm]

variable [StagePt] [KitPt] [RawKit] [TieSym]

def bare (p : Rail) (f : Event) (q : Rail) (o : Option ℝ) (t s : ℝ) :=
  pairedK o f.tile f.k ((p.turn f).tip t) ((q.turn f).tip s)

end

namespace Concert
section
variable [Request] [Design] [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span]
variable {e f : Hy Event} {p q : Hy Rail}

def Hook (t : Hy ℝ) (x : Hy ℂ) (g : Hy (ℝ → ℂ)) (r : Hy Event) (u v : Hy Tip) :=
  let d := (sep r u.y v.y : Hy ℝ)
  Prim faint t x g (1 / d ^ 2) d⁻¹ ((dist u.n v.n + d / r.tile.R) / d ^ 2)

omit [Stage] [Kit] [RawKit] [TieSym] [Span] in
lemma Hook.swap [GeoMetric] {t : Hy ℝ} {x : Hy ℂ} {g : Hy (ℝ → ℂ)}
    {r : Hy Event} {u v : Hy Tip} (h : Hook t x g r u v) : Hook t x g r v u := by
  simpa only [Hook, sep, dist_comm, cdist_comm] using h

variable [GeoMetric] [Ray.FlowTheory] [Ray.GaugeTheory]

lemma half_dress (he : Route e p) (hf : Route f q) {r : Hy Event} (hr : Stand r)
    (hk : e.k ≐ r.k) (hrd : e.tile.R ≐ r.tile.R)
    {F : Hy (ℝ → ℝ → ℂ)} (g : Hy (ℝ → ℝ → ℂ))
    (h : ∀ t s : Hy ℝ, Ev (active e (p.y t)) → Ev (active f (q.y s)) →
      Hook t (F t s) (fun t => g t s) r ((p.turn r).tip t) ((q.turn r).tip s)) :
    Half e f (dress e p f q F) := by
  have hp := he.toRiding.turn r
  have hq := hf.toRiding.turn r
  obtain ⟨τ, P⟩ := pivot hp hq e.center.1 f.center.1
  obtain ⟨b, hb, hd⟩ := he.toll
  have hb := hb.weaken (b := 1) (by price [])
  have sp := charge_spike e (r := r.k⁻¹)
    ⟨by ugrow [hr.one], by ugrow [hr.poly]⟩ τ
  refine ⟨_, hb.add sp, fun s hs =>
    ⟨(fun t => dress e p f q g t s), fun t ht => ?_⟩⟩
  dsimp only
  by_cases ha : Ev (active e (p.y t))
  swap
  · refine Prim.of_zero ((he.dark ha).mono fun h => by
      rw [dress, h.self_of_nhds, zero_smul]) ?_
    exact (he.dark ha).mono fun h => h.mono fun t ht => by
      change dress e p f q g t s = 0
      rw [dress, ht, zero_smul]
  by_cases hz : Ev (active f (q.y s))
  swap
  · have z := (hf.dark hz).mono fun h => h.self_of_nhds
    refine Prim.of_zero (z.mono fun h => by
      rw [dress, h, mul_zero, zero_smul, smul_zero]) ?_
    exact z.mono fun h => .of_forall fun t => by
      change dress e p f q g t s = 0
      rw [dress, h, mul_zero, zero_smul, smul_zero]
  have wt := on_watch' ht
  let v : Hy ℝ := parity e * parity f * q.ribbon f s
  have vb : v ≲ 1 := by
    unfold v
    ugrow [hf.ribbon s, show Ev (|parity e| = 1 ∧ |parity f| = 1) from
      .of_forall ⟨parity_abs _, parity_abs _⟩]
  let u : Hy Tip := (p.turn r).tip t
  let w : Hy Tip := (q.turn r).tip s
  let d : Hy ℝ := sep r u.y w.y
  have tm : Ev (0 ≤ arc s t ∧ arc s t ≤ cdist u.y w.y) := .of_forall (by
    intro
    exact ⟨arc_nonneg .., by rw [arc_comm]; exact le_max_left ..⟩)
  have dfee : 1 ≲ d * kernel e.k s t ∧ 1 ≲ d * e.k := by
    unfold d sep
    price [he.one, hr.one, hk, tm]
  have dip : dist τ t * dist u.n w.n ≲ cdist u.y w.y :=
    P.angle_dir hp wt (on_watch' hs)
  have bu : ‖u.n‖ ≲ 1 := he.geom.beam.dir_bound _ _
  have bw : ‖w.n‖ ≲ 1 := hf.geom.beam.dir_bound _ _
  have angle : dist u.n w.n ≲ d * spike r.k⁻¹ τ t := by
    unfold d sep
    price [hr.one, dip, bu, bw, show Ev (dist u.n w.n ≤ _) from
      .of_forall (dist_le_norm_add_norm u.n w.n)]
  have pack := h t s ha hz
  unfold Hook at pack
  apply ((pack.pair (ContinuousLinearMap.lsmul ℝ ℝ).flip v).smul (hd t wt).1).mono
  · ugrow [vb, dfee, he.ribbon t]
  · ugrow [vb, dfee, he.ribbon t]
  · ugrow [vb, dfee, he.ribbon t, (hd t wt).2.2, angle, hrd]

variable [GlazeAPI] [Sparse] {o : Hy (Option ℝ)} (h : Concert e p f q)
include h

lemma hooks (ho : Ev (testable f.k o)) :
    ∃ g : Hy (ℝ → ℝ → ℂ), ∀ t s : Hy ℝ, Ev (active f (q.y s)) →
      let u : Hy Tip := (p.turn f).tip t
      let v : Hy Tip := (q.turn f).tip s
      Hook t (bare p f q o t s) (fun t => -g t s) f u v ∧
      Hook s (bare p f q o t s) (fun s => g t s) f u v := by
  have hp := h.left.toRiding.turn f
  have hq := h.right.toRiding.turn f
  obtain ⟨C, g, _, hc, hr⟩ := h.right.paired 0 ho
  let G : Hy (ℝ → ℝ → ℂ) := fun t s => g ((p.turn f).tip t).y ((q.turn f).tip s)
  refine ⟨G, ?_⟩
  intro t s a u v
  have ha : Ev (On RayBG.actual.solder u ∧ On RayBG.actual.solder v) :=
    .of_forall ⟨tip_on .., tip_on ..⟩
  have b := hr.and (ha.and (h.right.source_tip a))
  have bound := b.mono fun z => z.1.bound z.2.1.1 z.2.1.2 z.2.2
  have fst := (b.and hp.advances).mono fun z =>
    z.1.1.first (z.2 t) z.1.2.1.1 z.1.2.1.2 z.1.2.2
  have snd := (b.and hq.advances).mono fun z =>
    z.1.1.second (z.2 s) z.1.2.1.1 z.1.2.1.2 z.1.2.2
  let d : Hy ℝ := sep f u.y v.y
  have fee : 1 ≲ f.k * d := h.right.sep_fee _ _
  have hd : d ^ 3 * hood 0 f.tile f.k u.y v ≲ 1 := by
    change distK f.k u.y v ^ 3 * hood 0 f.tile f.k u.y v ≲ 1
    ugrow [Stand.hood_one f u.y v 0]
  have sh :
      shadow 0 f.tile f.k u v / f.k ≲
        (dist u.n v.n + d / f.tile.R) / d ^ 2 := by
    simp only [dist_eq_norm, shadow]
    change hood 0 f.tile f.k u.y v * (‖u.n - v.n‖ + d / f.tile.R) / f.k ≲ _
    ugrow [fee, hd]
  unfold bare G
  have c : ‖pairedK o f.tile f.k u v‖ ≲[faint] 1 / d ^ 2 := by
    vgrow [bound.left, hc, hd, fee]
  have d' : ‖g u.y v‖ ≲[faint] d⁻¹ := by vgrow [bound.right, hc, hd, fee]
  refine ⟨⟨fst.left.mono (fun x => x.neg), c, by simpa only [norm_neg], ?_⟩,
    ⟨snd.left, c, d', ?_⟩⟩
  · simp only [deriv.fun_neg, sub_neg_eq_add]
    vgrow [fst.right, sh, hc]
  · vgrow [snd.right, sh, hc, hq.rate_size s]

variable [ReflectionAPI] [CovarianceAPI] [RayCurrentAPI] [StageCost] [MirrorOK] [CutAPI]

omit [GeoMetric] [Ray.FlowTheory] [Ray.GaugeTheory] [GlazeAPI] [Sparse] in
lemma chime_eq (ho : Ev (testable f.k o)) :
    Ev (chime e p f q o = dress e p f q (bare p f q o)) := by
  obtain ⟨_, _, hs⟩ := h.left.site
  filter_upwards [ho, hs, h.right.eye, faced_actual] with i ho hs eye face
  funext t s
  rw [chime, sound, current_paired face hs eye o (fun l hl => (ho l hl).1),
    dress, bare]
  simp only [Rail.tip, Rail.turn_y, Rail.turn_a, smul_smul]
  simp only [Rail.ribbon, Function.comp_apply, mul_left_comm]

lemma both_chime (ho : Ev (testable f.k o)) :
    Both e f (chime e p f q o) := by
  obtain ⟨g, hg⟩ := h.hooks ho
  constructor
  · refine Edge.congr (half_dress h.left h.right h.right.toStand h.freq h.radius
      (fun t s => -g t s) (fun t s _ hs => (hg t s hs).1)) ?_
    filter_upwards [h.chime_eq ho] with i hi
    rw [hi]
  · refine Edge.congr (half_dress (F := fun s t => bare p f q o t s) h.right h.left
      h.right.toStand .rfl .rfl (fun s t => g t s) (fun s t hs _ => (hg t s hs).2.swap)) ?_
    filter_upwards [h.chime_eq ho] with i hi
    funext t s
    simpa only [hi] using dress_swap e p f q _ t s

omit [Ray.FlowTheory] [Ray.GaugeTheory] [GeoMetric] in
lemma hush_chime (ho : Ev (testable f.k o)) :
    Hush e p f q (chime e p f q o) := by
  intro t s _ _ hn
  have lo : 1 ≲[coarse] ‖dress e p f q (bare p f q o) t s‖ := by
    vgrow [hn, (h.chime_eq ho).mono fun he => congrFun (congrFun he t) s]
  simp only [dress, norm_smul, norm_mul, Real.norm_eq_abs, parity_abs] at lo
  have ha := h.left.active (y := p.y t) (show Ev (p.ribbon e t ≠ 0) by ugrow [lo])
  have hb := h.right.active (y := q.y s) (show Ev (q.ribbon f s ≠ 0) by ugrow [lo])
  refine ⟨ha.and hb, ?_⟩
  let u : Hy Tip := (p.turn f).tip t
  let v : Hy Tip := (q.turn f).tip s
  have on : Ev (On RayBG.actual.solder u ∧ On RayBG.actual.solder v) :=
    .of_forall ⟨tip_on .., tip_on ..⟩
  let D : Hy ℝ := radar f u.y v
  have high (j : ℕ) : D ^ j * ‖bare p f q o t s‖ ≲[faint] f.k ^ 2 := by
    obtain ⟨_, _, _, hc, hr⟩ := h.right.paired j ho
    have hz := (hr.and (on.and (h.right.source_tip hb))).mono fun h =>
      (h.1.bound h.2.1.1 h.2.1.2 h.2.2).1
    have fee : 1 ≲ f.k * distK f.k u.y v := by price [h.right.one]
    unfold bare
    vgrow [hz, Stand.hood_one f u.y v j, fee, hc]
  have small : D ≲[faint] 1 := by
    by_contra hno
    exact rapid (x := D) hno (by ugrow [h.right.poly]) high
      (by ugrow [lo, h.left.ribbon t, h.right.ribbon s])
  have le : pitch f * cdist u.y v.y ≲ D := by
    unfold D pitch radar
    price [h.right.rule]
  have eq : Ev (cdist u.y v.y = cdist (p.y t) (q.y s)) := by
    change Ev (cdist ((p.turn f).y t) ((q.turn f).y s) = _)
    simp only [Rail.turn_y]
    exact h.right.turn _ _
  unfold CloseBy
  ugrow [eq, le, small, h.rules]

end

section
variable [Request] [Design] [Scene] [Stage] [Kit] [RawKit] [TieSym] [Span]
  {e f : Hy Event} {p q : Hy Rail}
  (h : Concert e p f q)
include h

lemma test : Ev (testable f.k (some e.k)) := by
  filter_upwards [h.matched, h.left.one] with i m k
  intro l hl
  rw [← Option.some.inj hl]
  exact ⟨k, by rarith [m.2], by rarith [m.1]⟩

variable [BaseAPI] [KitBasic]

lemma ring_swap :
    Ev ((fun s t => ringK e p f q t s) = ringK f q e p) := by
  filter_upwards [symK, h.left.eye, h.right.eye] with i k a b
  funext s t
  exact k.swap (a.response_finite ..) (b.response_finite ..)

variable [CutAPI] [MirrorOK]

lemma split_ring :
    Ev (ringK e p f q = fun t s => hum e p f q t s - chime e p f q (some e.k) t s) := by
  filter_upwards [h.matched, h.left.one, h.right.one, h.left.eye, h.right.eye, symK]
    with i m ke kf a b k
  funext t s
  let v := sound f q s
  have hv : Window f.k v := by
    obtain ⟨u, eq⟩ := b.response_range (q.y s) (q.a s)
    exact (show _ = v from eq) ▸ cut_window kf u
  change _ = p.ribbon e t • _ - e.current .actual (p.y t) (p.a t) (cut e.k v)
  rw [Rail.ribbon, Function.comp_apply, ← spray_test k ke a, vent_covers ke kf m hv,
    add_sub_cancel_left]
  rfl

variable [LocalGeoAPI] [GlazeAPI] [Sparse] [Ray.FlowTheory] [Ray.GaugeTheory]
  [ReflectionAPI] [CovarianceAPI] [RayCurrentAPI] [StageCost]

lemma first_ring : Half e f (ringK e p f q) := by
  refine (Edge.sub h.half_hum (h.both_chime h.test).fst).congr ?_
  filter_upwards [h.split_ring] with i he
  rw [he]

lemma both_ring : Both e f (ringK e p f q) :=
  ⟨h.first_ring, Edge.congr h.swap.first_ring (h.ring_swap.mono fun he =>
    funext fun t => funext fun s => congrFun (congrFun he.symm s) t)⟩

lemma hush_ring : Hush e p f q (ringK e p f q) := by
  intro t s ht hs hn
  by_cases hb : 1 ≲[coarse] ‖hum e p f q t s‖
  · exact h.hush_hum t s ht hs hb
  · apply h.hush_chime h.test t s ht hs
    vgrow [hb, hn, h.split_ring.mono fun he => congrFun (congrFun he t) s]

end

end Concert

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Null.RayPrice
