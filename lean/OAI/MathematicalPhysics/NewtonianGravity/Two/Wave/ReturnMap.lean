module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Defs
public import OAI.MathematicalPhysics.NewtonianGravity.FastCoord
import OAI.MathematicalPhysics.NewtonianGravity.Compactness
import OAI.MathematicalPhysics.NewtonianGravity.AnalyticBound
import OAI.MathematicalPhysics.NewtonianGravity.NC.Elementary
import OAI.MathematicalPhysics.NewtonianGravity.NC.NCAlgIterate
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Wave

open Set Filter NC
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed FastBox FastBoxCLM FastCoord

/-! ## Late neighborhoods -/

section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}

/-- A neighborhood × a tail (in tail-first order). -/
abbrev late (x : X) := (atTop : Filter ℕ) ×ˢ 𝓝 x

lemma late_top (x : X) : Tendsto Prod.fst (late x) atTop := tendsto_fst

lemma late_nhds (x : X) : Tendsto Prod.snd (late x) (𝓝 x) := tendsto_snd

lemma late_fixed (x : X) : Tendsto (fun n => (n, x)) atTop (late x) :=
  tendsto_id.prodMk tendsto_const_nhds

lemma late_succ (x : X) : Tendsto (fun p => (p.1 + 1, p.2)) (late x) (late x) :=
  ((tendsto_add_atTop_nat 1).comp (late_top x)).prodMk tendsto_snd

lemma late_map {g : ℕ × X → Y} (h : Tendsto g (late x) (𝓝 y)) :
    Tendsto (fun p => (p.1, g p)) (late x) (late y) :=
  tendsto_fst.prodMk h

variable {P : ℕ × X → Prop}

lemma eventually_late :
    (∀ᶠ p in late x, P p) ↔ ∃ n, ∀ᶠ y in 𝓝 x, ∀ m ≥ n, P (m, y) := by
  constructor
  · intro h
    obtain ⟨a, ha, b, hb, h⟩ := eventually_prod_iff.mp h
    obtain ⟨n, hn⟩ := eventually_atTop.mp ha
    exact ⟨n, hb.mono fun _ hy _ hm => h (hn _ hm) hy⟩
  · rintro ⟨n, hn⟩
    exact eventually_prod_iff.mpr ⟨_, eventually_ge_atTop n, _, hn, fun {_} hm {_} hy => hy _ hm⟩

lemma late_tail (h : ∀ᶠ p in late x, P p) :
    ∀ᶠ p in late x, ∀ n ≥ p.1, P (n, p.2) :=
  let ⟨n, hn⟩ := eventually_late.mp h
  eventually_late.mpr ⟨n, hn.mono fun _ hy _ ha _ hb => hy _ (ha.trans hb)⟩

lemma late_around (h : ∀ᶠ p in late x, P p) :
    ∀ᶠ p in late x, ∀ᶠ z in 𝓝 p.2, P (p.1, z) := by
  obtain ⟨n, hn⟩ := eventually_late.mp h
  refine eventually_late.mpr ⟨n, (eventually_eventually_nhds.mpr hn).mono fun _ hy m hm => ?_⟩
  exact hy.mono fun _ hz => hz m hm

lemma constant_of_tail {u : ℕ → Y} [T2Space Y] {n : ℕ}
    (hu : Tendsto u atTop (𝓝 y)) (hc : ∀ m ≥ n, u (m + 1) = u m) : u n = y := by
  have he : ∀ m ≥ n, u m = u n :=
    fun m hm => Nat.le_induction rfl (fun k hk ih => (hc k hk).trans ih) m hm
  exact tendsto_nhds_unique tendsto_const_nhds (hu.congr' (eventually_atTop.mpr ⟨n, he⟩))

lemma late_constant [T2Space Y] {u : ℕ → X → Y} {v : X → Y}
    (hu : ∀ᶠ z in 𝓝 x, Tendsto (fun n => u n z) atTop (𝓝 (v z)))
    (hc : ∀ᶠ p in late x, u (p.1 + 1) p.2 = u p.1 p.2) :
    ∀ᶠ p in late x, u p.1 p.2 = v p.2 :=
  (((late_nhds x).eventually hu).and (late_tail hc)).mono
    fun _ h => constant_of_tail h.1 h.2

end

/-! ## The two small parameters -/

/-- The pair of small parameters, specialized by `small`. -/
abbrev Small := ℝ × ℝ

def small (n : ℕ) : Small := ((n : ℝ)⁻¹, Real.log n / n)

lemma tendsto_small : Tendsto small atTop (𝓝 0) :=
  tendsto_natCast_atTop_atTop.inv_tendsto_atTop.prodMk_nhds
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop)

lemma late_small {X : Type*} [TopologicalSpace X] (x : X) :
    Tendsto (fun p => (small p.1, p.2)) (late x) (𝓝 (0, x)) :=
  (tendsto_small.comp (late_top x)).prodMk_nhds tendsto_snd

lemma tendsto_clm {X : Type*} {E F : Type} [FastBox E] [FastBox F]
    {f : X → E →L[ℝ] F} {g : X → E} {l : Filter X}
    {a : E →L[ℝ] F} {b : E}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun x => f x (g x)) l (𝓝 (a b)) :=
  without_expected_type
    ((continuous_fst.clm_apply continuous_snd).tendsto (a, b)).comp (hf.prodMk_nhds hg)

namespace ReturnMap

/-! ## The return-map lemma: interface -/

section

variable {E : Type} [FastBox E]
variable (f : Small × E → E)

/-- Cycle map. -/
def step (n : ℕ) (x : E) : E :=
  x + ((n : ℝ)⁻¹) ^ 2 • f (small n, x)

variable [Coord E]

structure LawsAt (A B : ℕ → E → E) (n : ℕ) (x : E) : Prop where
  nc_A : NCAt (A n) x
  nc_B : NCAt (B n) x
  AB : A n (B n x) = x
  BA : B n (A n x) = x
  conjugate : step f n (B n x) = B (n + 1) x

/-- Neighborhood claims around a given basepoint. -/
structure Local (A B : ℕ → E → E) (x₀ : E) : Prop where
  limit_A : Tendsto (fun p => A p.1 p.2) (late x₀) (𝓝 x₀)
  limit_B : Tendsto (fun p => B p.1 p.2) (late x₀) (𝓝 x₀)
  derivative_B : Tendsto (fun p => fderiv ℝ (B p.1) p.2) (late x₀)
    (𝓝 (ContinuousLinearMap.id ℝ E))
  laws : ∀ᶠ p in late x₀, LawsAt f A B p.1 p.2

/-- `A n x` is the limiting state given data x on cycle n;
`B n x` is the state on cycle n given limiting data x. -/
structure Solution where
  A : ℕ → E → E
  B : ℕ → E → E
  valid : ∀ x₀, NCAt f (0, x₀) → Local f A B x₀

end

/-! ### First integrals -/

section

variable {E : Type} [FastBox E] [Coord E]
variable {f : Small × E → E} {x : E} (S : Solution f)

lemma eventually_base (hf : NCAt f (0, x)) :
    ∀ᶠ z in 𝓝 x, NCAt f (0, z) :=
  (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually hf.eventually

lemma Solution.near (hf : NCAt f (0, x)) :
    ∀ᶠ z in 𝓝 x, Local f S.A S.B z :=
  (eventually_base hf).mono fun _ hz => S.valid _ hz

lemma Solution.invariant {Y : Type*} [TopologicalSpace Y] [T2Space Y] {g : E → Y}
    (hf : NCAt f (0, x)) (hg : ∀ᶠ z in 𝓝 x, ContinuousAt g z)
    (h : ∀ᶠ p in late x, g (step f p.1 p.2) = g p.2) :
    ∀ᶠ p in late x, g (S.B p.1 p.2) = g p.2 := by
  refine late_constant (u := fun n z => g (S.B n z)) ?_ ?_
  · exact ((S.near hf).and hg).mono fun _ hz =>
      without_expected_type hz.2.tendsto.comp (hz.1.limit_B.comp (late_fixed _))
  · have H := S.valid _ hf
    refine (H.laws.and ((late_map H.limit_B).eventually h)).mono fun p hp => ?_
    exact (congrArg g hp.1.conjugate.symm).trans hp.2

/-! ### Symmetries -/

lemma Solution.forward (hf : NCAt f (0, x)) :
    ∀ᶠ p in late x, S.A (p.1 + 1) (step f p.1 p.2) = S.A p.1 p.2 := by
  have H := S.valid _ hf
  have T := late_map H.limit_A
  filter_upwards [H.laws, T.eventually H.laws,
    T.eventually ((late_succ x).eventually H.laws)] with p hp ha hs
  have hc := ha.conjugate
  rw [hp.BA] at hc
  rw [hc]
  exact hs.AB

/-- A convergent tail, in families. -/
lemma Solution.of_step {X : Type*} [TopologicalSpace X] {z : X} {g : X → E}
    {u : ℕ → X → E}
    (hf : NCAt f (0, g z)) (hg : ContinuousAt g z)
    (hl : ∀ᶠ y in 𝓝 z,
      Tendsto (fun p => u p.1 p.2) (late y) (𝓝 (g y)))
    (hc : ∀ᶠ p in late z, step f p.1 (u p.1 p.2) = u (p.1 + 1) p.2) :
    ∀ᶠ p in late z, S.B p.1 (g p.2) = u p.1 p.2 := by
  have ht := late_map hl.self_of_nhds
  have ha : ∀ᶠ p in late z, S.A p.1 (u p.1 p.2) = g p.2 := by
    refine late_constant (u := fun n y => S.A n (u n y)) ?_ ?_
    · filter_upwards [hl, hg.eventually (S.near hf)] with y hly hy
      exact without_expected_type hy.limit_A.comp ((late_map hly).comp (late_fixed y))
    · exact (hc.and (ht.eventually (S.forward hf))).mono fun _ hp =>
        (congrArg _ hp.1.symm).trans hp.2
  exact (ha.and (ht.eventually (S.valid _ hf).laws)).mono fun _ hp =>
    (congrArg _ hp.1.symm).trans hp.2.BA

/-- A continuous family of (local) step symmetries commutes with the map
from limiting data. We'll use this for rotations and clock translations. -/
lemma Solution.equivariant_family {D : Type*} [TopologicalSpace D] {d : D}
    {g : D × E → E} (hf : NCAt f (0, x)) (hf' : NCAt f (0, g (d, x)))
    (hg : ∀ᶠ z in 𝓝 (d, x), ContinuousAt g z)
    (h : ∀ᶠ p in late (d, x),
      step f p.1 (g p.2) = g (p.2.1, step f p.1 p.2.2)) :
    ∀ᶠ p in late (d, x), S.B p.1 (g p.2) = g (p.2.1, S.B p.1 p.2.2) := by
  have T (z : D × E) : Tendsto (fun p => (p.1, p.2.2)) (late z) (late z.2) :=
    late_map (late_nhds z).snd_nhds
  refine S.of_step (u := fun n z => g (z.1, S.B n z.2)) hf' hg.self_of_nhds ?_ ?_
  · have T2 : Tendsto Prod.snd (𝓝 (d, x)) (𝓝 x) := continuous_snd.tendsto _
    filter_upwards [hg, T2.eventually (S.near hf)] with z hz hz'
    exact without_expected_type
      hz.tendsto.comp ((late_nhds z).fst_nhds.prodMk_nhds (hz'.limit_B.comp (T z)))
  · have H := S.valid _ hf
    have T' := late_map ((late_nhds (d, x)).fst_nhds.prodMk_nhds (H.limit_B.comp (T _)))
    filter_upwards [(T (d, x)).eventually H.laws, T'.eventually h] with p hp hp'
    exact hp'.trans (congrArg (fun v => g (p.2.1, v)) hp.conjugate)

/-! ### Derivative recurrence -/

lemma step_derivative (hf : NCAt f (0, x)) :
    ∀ᶠ p in late x, DifferentiableAt ℝ (step f p.1) p.2 ∧
      ∀ v, fderiv ℝ (step f p.1) p.2 v =
        v + ((p.1 : ℝ)⁻¹) ^ 2 • fderiv ℝ f (small p.1, p.2) (0, v) := by
  refine ((late_small x).eventually hf.eventually).mono fun p hp => ?_
  have hi := hasFDerivAt_id (𝕜 := ℝ) p.2
  have hd := hp.analyticAt.differentiableAt.hasFDerivAt.comp p.2
    ((hasFDerivAt_const (small p.1) p.2).prodMk hi)
  have he : HasFDerivAt (step f p.1) _ p.2 :=
    hi.add (hd.const_smul (((p.1 : ℝ)⁻¹) ^ 2))
  refine ⟨he.differentiableAt, fun v => ?_⟩
  rw [he.fderiv]
  rfl

lemma Solution.derivative_succ (hf : NCAt f (0, x)) :
    ∀ᶠ p in late x, fderiv ℝ (S.B (p.1 + 1)) p.2 =
      (fderiv ℝ (step f p.1) (S.B p.1 p.2)).comp (fderiv ℝ (S.B p.1) p.2) := by
  have H := S.valid _ hf
  filter_upwards [H.laws, late_around H.laws, (late_map H.limit_B).eventually
    (step_derivative hf)] with p hp hp' hd
  have he : step f p.1 ∘ S.B p.1 =ᶠ[𝓝 p.2] S.B (p.1 + 1) :=
    hp'.mono fun _ hz => hz.conjugate
  exact he.symm.fderiv_eq.trans (fderiv_comp _ hd.1 hp.nc_B.analyticAt.differentiableAt)

end

/-! ### Form preservation

Preservation on fibers propagates from the steps to B. -/

section

open Symp

variable {P E : Type} [FastBox P] [FastBox E]
/-- Restriction to a fiber at fixed parameter. -/
def fiber (g : P × E → P × E) (p : P) (z : E) : E := (g (p, z)).2

/-- Vertical differential. -/
def vertical (g : P × E → P × E) (x : P × E) : E →L[ℝ] E :=
  fderiv ℝ (fiber g x.1) x.2

lemma fiber_diff {g : P × E → P × E} {x : P × E} (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fiber g x.1) x.2 ∧
      ∀ v, vertical g x v = (fderiv ℝ g x (0, v)).2 := by
  have hi := (hasFDerivAt_const x.1 x.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) x.2)
  have hd : HasFDerivAt (fiber g x.1) _ x.2 :=
    (hg.hasFDerivAt.comp x.2 hi).snd
  refine ⟨hd.differentiableAt, fun v => ?_⟩
  rw [vertical, hd.fderiv]; rfl

private lemma vertical_comp {g h k : P × E → P × E} {x : P × E}
    (dg : DifferentiableAt ℝ g x) (dh : DifferentiableAt ℝ h (g x))
    (hp : ∀ᶠ z in 𝓝 x, (g z).1 = z.1)
    (hc : ∀ᶠ z in 𝓝 x, h (g z) = k z) :
    vertical k x = (vertical h (g x)).comp (vertical g x) := by
  have he : fiber h (g x).1 ∘ fiber g x.1 =ᶠ[𝓝 x.2] fiber k x.1 := by
    have ht : Tendsto (fun y => (x.1, y)) (𝓝 x.2) (𝓝 x) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    refine (ht.eventually (hp.and hc)).mono fun y hy => ?_
    have he : ((g x).1, (g (x.1, y)).2) = g (x.1, y) :=
      Prod.ext (hp.self_of_nhds.trans hy.1.symm) rfl
    change (h ((g x).1, (g (x.1, y)).2)).2 = _
    exact congrArg Prod.snd ((congrArg h he).trans hy.2)
  exact he.symm.fderiv_eq.trans (fderiv_comp _ (fiber_diff dh).1 (fiber_diff dg).1)

variable [Coord P] [Coord E]
variable {f : Small × (P × E) → P × E} {x : P × E} (S : Solution f)

lemma Solution.vertical_limit (hf : NCAt f (0, x)) (v : E) :
    Tendsto (fun p => vertical (S.B p.1) p.2 v) (late x) (𝓝 v) := by
  have H := S.valid _ hf
  exact (H.derivative_B.eval_const (0, v)).snd_nhds.congr' (H.laws.mono fun p hp =>
    ((fiber_diff hp.nc_B.analyticAt.differentiableAt).2 v).symm)

lemma Solution.preserves {Ω : Bil E} (hf : NCAt f (0, x))
    (hp : ∀ᶠ p in late x, (step f p.1 p.2).1 = p.2.1)
    (hs : ∀ᶠ p in late x, Preserves Ω Ω (vertical (step f p.1) p.2)) :
    ∀ᶠ p in late x, Preserves Ω Ω (vertical (S.B p.1) p.2) := by
  let g (n : ℕ) (z : P × E) (u v : E) :=
    Ω (vertical (S.B n) z u) (vertical (S.B n) z v)
  have H := S.valid _ hf
  have hp' := S.invariant (g := Prod.fst) hf (.of_forall fun _ => continuous_fst.continuousAt) hp
  have he : ∀ᶠ p in late x, ∀ u v, g (p.1 + 1) p.2 u v = g p.1 p.2 u v := by
    filter_upwards [H.laws, late_around hp', late_around H.laws,
      (late_map H.limit_B).eventually ((step_derivative hf).and hs)] with p hd hp hc h
    intro u v
    unfold g
    rw [vertical_comp hd.nc_B.analyticAt.differentiableAt h.1.1 hp
      (hc.mono fun _ hz => hz.conjugate)]
    exact h.2 _ _
  filter_upwards [late_tail he, (late_nhds x).eventually (eventually_base hf)] with p he hz
  intro u v
  have hu := (S.vertical_limit hz u).comp (late_fixed p.2)
  have hv := (S.vertical_limit hz v).comp (late_fixed p.2)
  have hl : Tendsto (fun n => g n p.2 u v) atTop (𝓝 (Ω u v)) :=
    tendsto_clm ((Ω.continuous.tendsto _).comp hu) hv
  exact constant_of_tail hl (fun n hn => he n hn u v)

end

/-! ### Little-o estimate in one direction -/

section

variable {E : Type} [FastBox E]

/-- Telescoping with a barrier vanishing at infinity. -/
lemma tail_compare {n : ℕ} {u : ℕ → E} {b : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ m ≥ n, ‖u (m + 1) - u m‖ ≤ b m - b (m + 1)) :
    ‖u n‖ ≤ b n := by
  have hl : Tendsto (fun m => ‖u m‖ - b m) atTop (𝓝 0) := by
    simpa only [norm_zero, sub_zero] using hu.norm.sub hb
  apply sub_nonpos.mp
  refine ge_of_tendsto hl (eventually_atTop.mpr ⟨n, fun m hm => ?_⟩)
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    apply ih.trans
    rw [sub_le_sub_iff, add_comm _ (b m), ← sub_le_sub_iff]
    exact (norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).le.trans (h m hm))

private lemma barrier {v : E} {t c : ℝ} (ht : 0 < t) (h : (1 + t⁻¹) * ‖v‖ ≤ c) :
    ‖(t⁻¹) ^ 2 • v‖ ≤ c / t - c / (t + 1) := by
  rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  est [ht, h]

lemma late_rate {X : Type*} [TopologicalSpace X] {x : X} {u : ℕ → X → E}
    {v : ℕ × X → E}
    (hu : ∀ᶠ z in 𝓝 x, Tendsto (fun n => u n z) atTop (𝓝 0))
    (hv : Tendsto v (late x) (𝓝 0))
    (he : ∀ᶠ p in late x, u (p.1 + 1) p.2 - u p.1 p.2 = ((p.1 : ℝ)⁻¹) ^ 2 • v p) :
    Tendsto (fun p => (p.1 : ℝ) • u p.1 p.2) (late x) (𝓝 0) := by
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (late_top x)
  have h0 : Tendsto (fun p => (1 + (p.1 : ℝ)⁻¹) * ‖v p‖) (late x) (𝓝 0) := by
    simpa only [norm_zero, mul_zero, Pi.inv_apply, Function.comp_apply] using
      (ht.inv_tendsto_atTop.const_add 1).mul hv.norm
  rw [Metric.tendsto_nhds]
  intro ε hε
  let b (n : ℕ) := (ε / 2) / (n : ℝ)
  have hb : Tendsto b atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hp := ht.eventually (eventually_gt_atTop 0)
  have h : ∀ᶠ p in late x, ‖u (p.1 + 1) p.2 - u p.1 p.2‖ ≤ b p.1 - b (p.1 + 1) := by
    filter_upwards [he, hp, h0.eventually (gt_mem_nhds (half_pos hε))] with p he hp hv
    unfold b
    rw [he, Nat.cast_add, Nat.cast_one]
    exact barrier hp hv.le
  filter_upwards [late_tail h, (late_nhds x).eventually hu, hp] with p h hu hp
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hi := tail_compare hu hb h
  exact ((le_div_iff₀' hp).mp hi).trans_lt (half_lt_self hε)

variable [Coord E] {f : Small × E → E} {x : E} (S : Solution f)

/-- Little-o tail bound in a direction invisible to the leading displacement. -/
lemma Solution.fast (hf : NCAt f (0, x)) (w : E)
    (hw : fderiv ℝ f (0, x) (0, w) = 0) :
    Tendsto (fun p => (p.1 : ℝ) • (fderiv ℝ (S.B p.1) p.2 w - w)) (late x) (𝓝 0) := by
  have H := S.valid _ hf
  let v (p : ℕ × E) :=
    fderiv ℝ f (small p.1, S.B p.1 p.2) (0, fderiv ℝ (S.B p.1) p.2 w)
  have T := late_map H.limit_B
  refine late_rate (u := fun n z => fderiv ℝ (S.B n) z w - w) (v := v) ?_ ?_ ?_
  · refine (S.near hf).mono fun z hz => ?_
    rw [← sub_self w]
    exact ((hz.derivative_B.eval_const w).comp (late_fixed z)).sub_const w
  · rw [← hw]
    exact tendsto_clm
      (without_expected_type
        hf.analyticAt.fderiv.continuousAt.tendsto.comp ((late_small x).comp T))
      (tendsto_const_nhds.prodMk_nhds (H.derivative_B.eval_const w))
  · filter_upwards [S.derivative_succ hf, T.eventually (step_derivative hf)] with p hc hd
    rw [sub_sub_sub_cancel_right, hc, ContinuousLinearMap.comp_apply, hd.2,
      add_sub_cancel_left]

end

end ReturnMap
end OAI.MathematicalPhysics.NewtonianGravity.Two.Wave

end
end

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Wave.ReturnMap

open Set Filter Metric NC
open scoped Topology FastNormed FastBox FastBoxCLM FastCoord

variable {E : Type} [FastBox E]

variable (f : Small × E → E)

/-! ### Finite and infinite motion -/

def march (n : ℕ) : ℕ → E → E
  | 0 => id
  | k + 1 => step f (n + k) ∘ march n k

lemma march_add (n k j : ℕ) (y : E) :
    march f n (k + j) y = march f (n + k) j (march f n k y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (congrArg (step f (n + (k + j))) ih).trans
      (congrArg (fun m => step f m _) (Nat.add_assoc ..).symm)

def limit (n : ℕ) (y : E) := limUnder atTop (fun k => march f n k y)

def correction (n : ℕ) (y : E) := y - limit f n y

def delta (n : ℕ) (y : E) := rootNear (fun z => z - correction f n (y + z)) 0

def back (n : ℕ) (y : E) := y + delta f n y

/-- Tail barrier. -/
def tail (C : ℝ) (n : ℕ) := C / n

lemma tail_zero (C : ℝ) : Tendsto (tail C) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- Local bounds used for construction. These give analytic convergence
and inverse, though not by themselves parallel evaluation. -/
structure Patch (x : E) (N : ℕ) (r C : ℝ) : Prop where
  pos : 0 < r
  rate : 0 < C
  start : 0 < N
  small (n : ℕ) (hn : N ≤ n) : tail C n ≤ r / 16
  bounds (n : ℕ) (hn : N ≤ n) :
    ABound (64 * r) (fun y => step f n y - y) x (tail C n - tail C (n + 1))

variable {f} {x : E} {N : ℕ} {r C : ℝ} {n : ℕ}

namespace Patch

variable (P : Patch f x N r C)
include P

lemma nn (n : ℕ) : 0 ≤ tail C n :=
  div_nonneg P.rate.le (Nat.cast_nonneg _)

lemma finite (hn : N ≤ n) (k : ℕ) :
    ABound (48 * r) (fun y => march f n k y - y) x (tail C n - tail C (n + k)) := by
  induction k with
  | zero =>
    simp only [march, id_eq, Nat.add_zero, sub_self]
    exact .zero
  | succ k ih =>
    have h := ih.add (ABound.sub_center (x := x))
    simp only [sub_add_sub_cancel] at h
    have hk := (P.bounds (n + k) (by omega)).comp_lt (f := march f n k)
      h (by est [P.small n hn, P.nn (n + k), P.pos])
    have ha := hk.add ih
    simp only [sub_add_sub_cancel] at ha
    rw [add_comm (_ - _), sub_add_sub_cancel] at ha
    exact ha

variable {y : E}

lemma walk (hn : N ≤ n) (k : ℕ) (hy : y ∈ ball x (48 * r)) :
    dist (march f n k y) y ≤ tail C n := by
  rw [dist_eq_norm]
  exact ((P.finite hn k).bound _ hy).trans (sub_le_self _ (P.nn _))

lemma walk_diff (hn : N ≤ n) (hy : y ∈ ball x (32 * r)) (i j : ℕ) (hij : i ≤ j) :
    dist (march f n i y) (march f n j y) ≤ tail C (n + i) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [march_add, dist_comm]
  apply P.walk (by omega)
  refine (dist_triangle _ y _).trans_lt ?_
  have h := P.walk hn i (ball_subset_ball (by est [P.pos]) hy)
  rw [mem_ball] at hy
  est [hy, h, P.small n hn, P.pos]

lemma tendsto (hn : N ≤ n) (hy : y ∈ ball x (32 * r)) :
    Tendsto (fun k => march f n k y) atTop (𝓝 (limit f n y)) := by
  have hc := cauchySeq_of_le_tendsto_0' _ (P.walk_diff hn hy) ((tail_zero C).comp
    (tendsto_atTop_mono (fun k => Nat.le_add_left k n) tendsto_id))
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hc
  rwa [limit, hz.limUnder_eq]

lemma accuracy (hn : N ≤ n) (hy : y ∈ ball x (32 * r)) (k) :
    dist (limit f n y) (march f n k y) ≤ tail C (n + k) := by
  rw [dist_comm]
  exact le_of_tendsto (tendsto_const_nhds.dist (P.tendsto hn hy))
    (eventually_atTop.mpr ⟨k, P.walk_diff hn hy k⟩)

lemma bound (hn : N ≤ n) :
    ABound (32 * r) (correction f n) x (tail C n) := by
  have h (k) : ABound (32 * r) (fun y => y - march f n k y) x (tail C n) := by
    have hk := ((P.finite hn k).mono (sub_le_self _ (P.nn _))).neg
    simp only [neg_sub] at hk
    exact hk.shrink (by est [P.pos])
  exact (ABound.of_pointwise (l := atTop) (.of_forall h)
    (fun y hy => tendsto_const_nhds.sub (P.tendsto hn hy))).1

/-! ### Inverse -/

lemma inverse (hn : N ≤ n) :
    ABound (8 * r) (delta f n) x (tail C n) ∧
    ∀ y ∈ ball x (8 * r), delta f n y = correction f n (y + delta f n y) ∧
      ∀ z, ‖z‖ < 8 * r → z = correction f n (y + z) → z = delta f n y := by
  have hd := ABound.sub_center (r := 8 * r) (x := (x, (0 : E)))
  have h := hd.fst.add hd.snd
  simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, sub_add_eq_add_sub] at h
  have hb := (P.bound hn).comp_lt (f := fun p : E × E => p.1 + p.2) h (by est [P.pos])
  exact hb.fixed (by est [P.pos]) (by est [P.pos, P.small n hn])

lemma late_mem :
    ∀ᶠ p in late x, N ≤ p.1 ∧ p.2 ∈ ball x r :=
  ((late_top x).eventually (eventually_ge_atTop _)).and
    ((late_nhds x).eventually (ball_mem_nhds _ P.pos))

lemma converge_limit : Tendsto (fun p => limit f p.1 p.2) (late x) (𝓝 x) := by
  refine (late_nhds x).congr_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ((tail_zero C).comp (late_top x)))
  refine P.late_mem.mono fun p hp => ?_
  rw [dist_eq_norm]
  exact (P.bound hp.1).bound _ (ball_subset_ball (by est [P.pos]) hp.2)

lemma converge_back : Tendsto (fun p => back f p.1 p.2) (late x) (𝓝 x) := by
  have h : Tendsto (fun p => delta f p.1 p.2) (late x) (𝓝 0) :=
    squeeze_zero_norm' (P.late_mem.mono fun p hp =>
      (P.inverse hp.1).1.bound _ (ball_subset_ball (by est [P.pos]) hp.2))
      ((tail_zero C).comp (late_top x))
  have hh := (late_nhds x).add h
  rwa [add_zero] at hh

lemma converge_derivative :
    Tendsto (fun p => fderiv ℝ (back f p.1) p.2) (late x)
      (𝓝 (ContinuousLinearMap.id ℝ E)) := by
  have ht := ((tail_zero C).comp (late_top x)).div_const r
  rw [zero_div] at ht
  refine tendsto_const_nhds.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht)
  refine P.late_mem.mono fun p hp => ?_
  have hy := mem_ball.mp hp.2
  have h := (P.inverse hp.1).1.move (show dist p.2 x + r ≤ 8 * r by est [hy, P.pos])
  unfold back
  rw [fderiv_fun_add (show DifferentiableAt ℝ (fun y => y) p.2 from differentiableAt_id)
    (h.analyticAt P.pos).differentiableAt, fderiv_fun_id, dist_comm, dist_self_add_left]
  exact h.norm_fderiv_le P.pos

lemma right :
    ∀ᶠ p in late x, limit f p.1 (back f p.1 p.2) = p.2 := by
  filter_upwards [P.late_mem] with p hp
  have he := ((P.inverse hp.1).2 _ (ball_subset_ball (by est [P.pos]) hp.2)).1
  unfold correction at he
  unfold back
  exact add_right_cancel (sub_eq_iff_eq_add'.mp he.symm).symm

lemma left :
    ∀ᶠ p in late x, back f p.1 (limit f p.1 p.2) = p.2 := by
  filter_upwards [P.late_mem, P.converge_limit.eventually (ball_mem_nhds _ P.pos)]
    with p hp hl
  let z := limit f p.1 p.2
  have he : z + (p.2 - z) = p.2 := add_sub_cancel ..
  have hn : ‖p.2 - z‖ < 8 * r := by
    rw [← dist_eq_norm]
    refine (dist_triangle_right _ _ x).trans_lt ?_
    est [mem_ball.mp hp.2, show dist z x < r from hl, P.pos]
  rw [back, ← ((P.inverse hp.1).2 _ (ball_subset_ball (by est [P.pos]) hl)).2 _ hn]
  · exact he
  · change _ = correction _ _ (z + _)
    rw [he]
    rfl

lemma shift :
    Tendsto (fun p => (p.1 + 1, step f p.1 p.2)) (late x) (late x) := by
  refine ((late_top x).comp (late_succ x)).prodMk ((late_nhds x).congr_dist
    (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ((tail_zero C).comp (late_top x))))
  refine P.late_mem.mono fun p hp => ?_
  rw [dist_comm]
  exact P.walk hp.1 1 (ball_subset_ball (by est [P.pos]) hp.2)

lemma step_limit :
    ∀ᶠ p in late x, limit f (p.1 + 1) (step f p.1 p.2) = limit f p.1 p.2 := by
  filter_upwards [P.late_mem, P.shift.eventually P.late_mem] with p h g
  have h1 := P.tendsto h.1 (ball_subset_ball (by est [P.pos]) h.2)
  have h2 := P.tendsto g.1 (ball_subset_ball (by est [P.pos]) g.2)
  have hi : Tendsto (fun k : ℕ => 1 + k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_left k 1) tendsto_id
  exact tendsto_nhds_unique h2 ((h1.comp hi).congr (fun k => march_add f ..))

lemma conjugate :
    ∀ᶠ p in late x, step f p.1 (back f p.1 p.2) = back f (p.1 + 1) p.2 := by
  have ht := late_map P.converge_back
  filter_upwards [P.right, ht.eventually P.step_limit, (P.shift.comp ht).eventually P.left]
    with p he h g
  exact g.symm.trans (congrArg _ (h.trans he))

end Patch

/-! ### Index-scaled step

To iterate m cycles starting at m, use a variable u=n/m in [1,2].
The displacement coefficient is scaled too (take m⁻² out). -/

def ratio (m k : ℕ) := ((m + k : ℕ) : ℝ) / m

def scale (σ : Small) (u : ℝ) : Small :=
  (σ.1 / u, (σ.2 + σ.1 * Real.log u) / u)

variable (f)

def coeff (p : Small × ℝ × E) :=
  (p.2.1⁻¹) ^ 2 • f (scale p.1 p.2.1, p.2.2)

def advance (m : ℕ) (x : ℝ × E) :=
  x + ((m : ℝ)⁻¹, ((m : ℝ)⁻¹) ^ 2 • coeff f (small m, x))

section

variable {m : ℕ} (hm : 0 < m)
include hm

lemma ratio_mem {k} (hk : k ≤ m) : ratio m k ∈ Icc 1 2 := by
  rw [ratio, Nat.cast_add]
  constructor <;> est [show 0 < (m : ℝ) by exact_mod_cast hm,
    show (k : ℝ) ≤ m by exact_mod_cast hk]

lemma ratio_zero : ratio m 0 = 1 :=
  div_self (Nat.cast_ne_zero.mpr hm.ne')

lemma scale_ratio (k) : scale (small m) (ratio m k) = small (m + k) := by
  have h1 : 0 < (m : ℝ) := by exact_mod_cast hm
  have h2 : 0 < ((m + k : ℕ) : ℝ) := by positivity
  simp only [scale, small, ratio, Real.log_div h2.ne' h1.ne']
  congr 1 <;> field_simp
  ring

lemma advance_eq (k) (y : E) :
    advance f m (ratio m k, y) = (ratio m (k + 1), step f (m + k) y) := by
  refine Prod.ext ?_ ?_
  · change ratio m k + _ = ratio m (k + 1)
    rw [ratio, ratio, ← add_assoc, Nat.cast_add _ 1, Nat.cast_one, add_div, one_div]
  · change y + _ • coeff f _ = _
    simp only [coeff, scale_ratio hm, step, smul_smul]
    rw [← mul_pow, ← mul_inv, ratio, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]

lemma advance_iterate (k) (y : E) :
    (advance f m)^[k] (1, y) = (ratio m k, march f m k y) := by
  induction k with
  | zero => rw [ratio_zero hm]; rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, advance_eq f hm]; rfl

end

lemma step_coeff (m : ℕ) (y : E) :
    step f m y - y = ((m : ℝ)⁻¹) ^ 2 • coeff f (small m, 1, y) := by
  simp only [step, add_sub_cancel_left, coeff, scale, small, inv_one, one_pow, one_smul,
    div_one, Real.log_one, mul_zero, add_zero]

variable [Coord E] {f}

lemma coeff_nc (hf : NCAt f (0, x)) {u : ℝ} (hu : u ∈ Icc 1 2) :
    NCAt (coeff f) (0, u, x) := by
  have hi := NCAt.id (x := ((0 : Small), u, x))
  have h := hi.snd.fst
  have hn := (zero_lt_one.trans_le hu.1).ne'
  have hs := (hi.fst.fst.div h hn).pair
    ((hi.fst.snd.add (hi.fst.fst.mul (h.log hn))).div h hn)
  have hz : scale 0 u = 0 := by simp [scale]
  have ha := NCAt.comp (f := fun p : Small × ℝ × E => (scale p.1 p.2.1, p.2.2))
    (g := f) (x := (0, u, x)) (by dsimp only; rwa [hz]) (hs.pair hi.snd.snd)
  exact ((h.inv hn).pow 2).smul ha

/-- Stronger bounds, including for the maps with varying scaled cycle
argument. We get these by compactness over the scaled index interval. -/
structure Box (f : Small × E → E) (x : E) (N : ℕ) (r C : ℝ)
    (s : Set (Small × ℝ × E)) : Prop where
  pos : 0 < r
  rate : 0 < C
  start : 0 < N
  small_tail {n : ℕ} (hn : N ≤ n) : tail C n ≤ r / 16
  bound {m : ℕ} (hm : N ≤ m) {u : ℝ} (hu : u ∈ Icc 1 2) :
    ABound (64 * r) (coeff f) (small m, u, x) (C / 2)
  mem {m : ℕ} (hm : N ≤ m) {u : ℝ} (hu : u ∈ Icc 1 2) :
    ball (small m, u, x) (64 * r) ⊆ s
  nc : NCOn (coeff f) s

lemma box (hf : NCAt f (0, x)) :
    ∃ N r C s, Box f x N r C s := by
  let p (u : ℝ) := ((0 : Small), u, x)
  have hk : IsCompact (p '' Icc 1 2) :=
    isCompact_Icc.image (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  have h : ∀ q ∈ p '' Icc 1 2, NCAt (coeff f) q :=
    forall_mem_image.mpr fun _ => coeff_nc hf
  obtain ⟨s, hs, hc⟩ := NCAt.nc_compact hk h
  obtain ⟨d, hd, hds⟩ := (hasBasis_nhdsSet_thickening hk).mem_iff.mp hs
  obtain ⟨R, hR, M, hM, hb⟩ := exists_aBound_compact (fun q hq => (h q hq).analyticAt) hk
  let r := min d R / 65
  have hr : 0 < r := by unfold r; positivity
  have hr' : r + 64 * r ≤ min d R := by unfold r; est
  have ht := (tail_zero (2 * M)).eventually (ge_mem_nhds (show 0 < r / 16 by positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((eventually_gt_atTop 0).and (ht.and (tendsto_small.eventually (ball_mem_nhds _ hr))))
  have hv {m} (hm : N ≤ m) (u) : dist (small m, u, x) (p u) + 64 * r ≤ min d R := by
    apply le_trans _ hr'
    change max (dist (small m) 0) (dist (u, x) (u, x)) + _ ≤ _
    rw [dist_self, max_eq_left dist_nonneg]
    exact add_le_add_left (mem_ball.mp (hN m hm).2.2).le _
  refine ⟨N, r, 2 * M, s, hr, mul_pos zero_lt_two hM, (hN N le_rfl).1,
    fun hn => (hN _ hn).2.1, ?_, ?_, hc⟩
  · intro m hm u hu
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    exact (hb (p u) (mem_image_of_mem _ hu)).move ((hv hm u).trans (min_le_right _ _))
  · intro m hm u hu y hy
    apply hds
    exact mem_thickening_iff.mpr ⟨_, mem_image_of_mem p hu,
      ball_subset_ball' ((add_comm ..).trans_le ((hv hm u).trans (min_le_left _ _))) hy⟩

lemma bound_slice {A F G : Type}
    [FastBox A]
    [FastBox F]
    [FastBox G]
    {a : A} {y : F} {g : A × F → G}
    (hg : ABound r g (a, y) C) (hr : 0 < r) :
    ABound r (fun z => g (a, z)) y C := by
  have h := ((ABound.zero (F := A)).mono hr.le).prodMk (ABound.sub_center (r := r) (x := y))
  rw [max_self] at h
  exact hg.comp (f := fun z => (a, z)) (h.congr fun _ _ => Prod.ext (sub_self _) rfl) hr

namespace Box

variable {s : Set (Small × ℝ × E)} (B : Box f x N r C s)
include B

lemma one_le (hn : N ≤ n) : 1 ≤ (n : ℝ) := by
  exact_mod_cast show 1 ≤ n from B.start.trans_le hn

lemma slice (hn : N ≤ n) {u} (hu : u ∈ Icc 1 2) :
    ABound (64 * r) (fun y => ((n : ℝ)⁻¹) ^ 2 • coeff f (small n, y)) (u, x)
      (((n : ℝ)⁻¹) ^ 2 * (C / 2)) := by
  have hr := mul_pos (show (0 : ℝ) < 64 by est) B.pos
  have ha := bound_slice (B.bound hn hu) hr
  exact ((ABound.const (((n : ℝ)⁻¹) ^ 2)).mono
    (Real.norm_of_nonneg (sq_nonneg _)).le).smul ha

lemma patch : Patch f x N r C := by
  refine ⟨B.pos, B.rate, B.start, fun _ => B.small_tail, fun n hn => ?_⟩
  have hu : (1 : ℝ) ∈ Icc 1 2 := left_mem_Icc.mpr (by est)
  have h := bound_slice (B.slice hn hu) (by est [B.pos])
  simp_rw [step_coeff]
  refine h.mono ?_
  rw [tail, tail, Nat.cast_add, Nat.cast_one]
  est [B.rate, B.one_le hn]

lemma bound_advance (hn : N ≤ n) {u} (hu : u ∈ Icc 1 2) :
    ABound (64 * r) (fun y => advance f n y - y) (u, x) ((1 + C) / n) := by
  simp only [advance, add_sub_cancel_left]
  refine ((ABound.const _).prodMk (B.slice hn hu)).mono ?_
  rw [Real.norm_of_nonneg (by positivity)]
  exact max_le (by est [B.rate, B.one_le hn]) (by est [B.rate, B.one_le hn])

lemma tube (hn : N ≤ n) {y : E} (hy : y ∈ ball x (16 * r)) {i} (hi : i < n) :
    let z := (advance f n)^[i] (1, y)
    ABound r (fun u => advance f n u - u) z ((1 + C) / n) ∧
    ∀ u ∈ ball z r, (small n, u) ∈ s := by
  dsimp only
  rw [advance_iterate f (B.start.trans_le hn)]
  have h := B.patch.walk hn i (ball_subset_ball (by est [B.pos]) hy)
  have hu := ratio_mem (B.start.trans_le hn) hi.le
  have hd : dist (ratio n i, march f n i y) (ratio n i, x) + r ≤ 64 * r := by
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    est [dist_triangle (march f n i y) y x, h, mem_ball.mp hy, B.small_tail hn, B.pos]
  refine ⟨(B.bound_advance hn hu).move hd, fun u hu' => B.mem hn hu ?_⟩
  rw [mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
  exact ball_subset_ball' ((add_comm ..).trans_le hd) hu'


/-! ### Parallel evaluation -/

variable {α : Type} {D : Ctx α} {y : α → E}

lemma advance_runs {m : α → ℕ} {z : α → ℝ × E} (hm : Runs .nc D m)
    (hz : RunsR .nc D z)
    (hs : ∀ᶠ a in D.l, N ≤ m a ∧ (small (m a), z a) ∈ s) :
    RunsR .nc D (fun a => advance f (m a) (z a)) := by
  have hn := RunsR.real_natCast hm
  have hg : Guarded D (fun a => |(m a : ℝ)|) :=
    (Guarded.const zero_lt_one).mono
      (hs.mono fun _ ha => (B.one_le ha.1).trans (le_abs_self _))
  have hi := hn.inv hg
  have h : RunsR .nc D (fun a => small (m a)) :=
    hi.pair ((hn.log hg).div hn hg)
  have hc := B.nc.runsR (h.pair hz) (hs.mono fun _ ha => ha.2)
  exact hz.add (hi.pair ((hi.pow 2).smul hc))

/-- One dyadic block as a long small-step iterate. -/
lemma dyadic {m : α → ℕ} (hm : Runs .nc D m) (hy : RunsR .nc D y)
    (hs : ∀ᶠ a in D.l, N ≤ m a ∧ y a ∈ ball x (16 * r)) :
    RunsR .nc D (fun a => march f (m a) (m a) (y a)) := by
  suffices h : RunsR .nc D (fun a => (advance f (m a))^[m a] (1, y a)) by
    exact h.snd.congr (hs.mono fun _ ha =>
      congrArg Prod.snd (advance_iterate f (B.start.trans_le ha.1) ..))
  refine RunsR.iterate_analytic_path B.pos hm (.pair .one hy) ?_ (fun a => (1 + C) / m a) (1 + C) ?_
  · intro β D' p e z hz hz'
    refine B.advance_runs (hm.lift e) hz ?_
    filter_upwards [e.tendsto.eventually hs, hz'] with b hb hb'
    obtain ⟨i, hi, hz''⟩ := hb'
    exact ⟨hb.1, (B.tube hb.1 hb.2 hi).2 _ hz''⟩
  · filter_upwards [hs] with a ha
    exact ⟨fun _ hi => (B.tube ha.1 ha.2 hi).1, by est [B.one_le ha.1]⟩

/-- Simultaneous recurrence, up to block count `j`. -/
lemma blocks (hn : N ≤ n) (hy : RunsR .nc D y)
    (hs : ∀ᶠ a in D.l, y a ∈ ball x (8 * r))
    {j : α → ℕ} (hj : Runs .nc D j) (hp : D.Poly j) :
    RunsR .nc D (fun a => march f n (n * 2 ^ j a - n) (y a)) := by
  let m (i : ℕ) := n * 2 ^ i
  have hm (i) : n ≤ m i := Nat.le_mul_of_pos_right n (by positivity)
  have h0 : m 0 = n := mul_one _
  have hsucc (i) : m (i + 1) = m i + m i := by
    rw [← mul_two]
    exact (mul_assoc ..).symm
  let z a i := march f n (m i - n) (y a)
  have hz (a) : z a 0 = y a := by unfold z; rw [h0, Nat.sub_self]; rfl
  refine RunsR.recurrence_analytic (z := z) (g := fun _ i => march f (m i) (m i))
    B.pos hj hp (hy.congr (.of_forall fun _ => (hz _).symm)) ?_
    (fun _ i => tail C (m i) - tail C (m (i + 1))) ?_
  · intro β D' p e i hi hi' v hv hv'
    refine B.dyadic ?_ hv ?_
    · exact (Runs.const n).mul ((Runs.const 2).pow hi
        ((e.poly hp).mono (hi'.mono fun _ h => h.le)))
    · filter_upwards [hv', e.tendsto.eventually hs] with b hb hb'
      rw [hz] at hb
      exact ⟨hn.trans (hm _),
        ball_subset_ball' (by est [mem_ball.mp hb', B.pos]) hb⟩
  · filter_upwards [hs] with a ha
    refine ⟨fun i _ => ?_, fun i _ => ?_, ?_⟩
    · have hi := hm i
      have he : m (i + 1) - n = (m i - n) + m i := by rw [hsucc]; omega
      unfold z
      rw [he, march_add, Nat.add_sub_of_le hi]
    · rw [hsucc, hz]
      exact (B.patch.finite (hn.trans (hm i)) (m i)).move
        (by est [mem_ball.mp ha, B.pos])
    · rw [Finset.sum_range_sub' (fun i => tail C (m i))]
      rw [h0]
      est [B.small_tail hn, B.patch.nn (m (j a)), B.pos]

lemma nc_limit (hn : N ≤ n) : NCOn (limit f n) (ball x (8 * r)) := by
  intro α D y hy hs
  apply RunsR.of_approx
  intro b
  obtain ⟨k, hk⟩ := (Moderate.const (C := D) (tail C n)).guard b
  refine ⟨_, B.blocks hn hy hs (.base k) (.base k), ?_⟩
  filter_upwards [hs, hk] with a ha ha'
  refine (B.patch.accuracy hn (ball_subset_ball (by est [B.pos]) ha) _).trans ?_
  rw [Nat.add_sub_of_le (Nat.le_mul_of_pos_right n (by positivity)), tail,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← div_div, div_eq_mul_inv]
  exact ha'

lemma nc_delta (hn : N ≤ n) : NCOn (delta f n) (ball x r) := by
  intro α D y hy hs
  refine RunsV.fixed_analytic_zero (f := fun a z => correction f n (y a + z))
    (.const _) (.const B.pos) (.const _) ?_ ?_
  · intro β D' p e z hz hz'
    have hyz := (hy.lift e).add hz
    refine hyz.sub ((B.nc_limit hn).runsR hyz ?_)
    filter_upwards [hz', e.tendsto.eventually hs] with b hb hb'
    refine (dist_triangle _ (y (p b)) _).trans_lt ?_
    rw [dist_self_add_left]
    est [mem_ball_zero_iff.mp hb, mem_ball.mp hb', B.pos]
  · filter_upwards [hs] with a ha
    have hi := B.patch.inverse hn
    have hy' : y a ∈ ball x (8 * r) := ball_subset_ball (by est [B.pos]) ha
    refine ⟨ABound.translate ?_, (hi.1.bound _ hy').trans_lt
      (by est [B.small_tail hn, B.pos]), (hi.2 _ hy').1⟩
    rw [add_zero]
    exact ((B.patch.bound hn).move (by est [mem_ball.mp ha, B.pos])).mono
      (by est [B.small_tail hn, B.pos])

lemma valid : Local f (limit f) (back f) x := by
  have P := B.patch
  refine ⟨P.converge_limit, P.converge_back, P.converge_derivative, ?_⟩
  filter_upwards [P.late_mem, P.right, P.left, P.conjugate] with ⟨n, y⟩ ⟨hn, hy⟩ hr hl hc
  have h := mem_ball.mp hy
  refine ⟨?_, NCAt.id.add (g := delta f n) ?_, hr, hl, hc⟩
  · refine ⟨?_, _, isOpen_ball.mem_nhds (ball_subset_ball (by est [B.pos]) hy), B.nc_limit hn⟩
    have ha : AnalyticAt ℝ (correction f n) y :=
      ((P.bound hn).move (by est [h, B.pos])).analyticAt B.pos
    exact (analyticAt_id.sub ha).congr (.of_forall fun _ => sub_sub_cancel ..)
  · exact ⟨((P.inverse hn).1.move (by est [h, B.pos])).analyticAt B.pos,
      _, isOpen_ball.mem_nhds hy, B.nc_delta hn⟩

end Box

/-- Summable return-map lemma. -/
public theorem exists_solution (f : Small × E → E) :
    Nonempty (Solution f) := by
  refine ⟨limit f, back f, fun _ hf => ?_⟩
  obtain ⟨_, _, _, _, B⟩ := box hf
  exact B.valid

end OAI.MathematicalPhysics.NewtonianGravity.Two.Wave.ReturnMap
