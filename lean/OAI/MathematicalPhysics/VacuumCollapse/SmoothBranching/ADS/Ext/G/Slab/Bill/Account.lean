module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill.Models
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Integration and application to the static models

To simplify bookkeeping around integral identities, we choose a *linear*,
not necessarily continuous, extension of integration to arbitrary functions.
By the M. Riesz theorem we can make it positive on the order ideal generated
by the integrable functions. In particular when estimates come with integrable
envelopes we needn't justify measurability separately at each stage.

This is a trick to facilitate the proof / formalization, not a substantive
change to the manuscript argument. We'll use the notation `book U` for this
"integration" on U (indicator function), and `book univ` on the whole space.

This file also has ultrapower versions, and integration-by-parts tools
for compactly supported expressions.


We then work out exact static energies:

* `Hyper.bound` hyperbolic coercivity on tracefree spatial inputs.
* `Split`: the exact static quadratic form for Euclidean space in both the
  ordinary and the inverted coordinates. We're preparing a comparison
  (the difference will give a form for Schwarzschild). `Split.Side.test`
  captures gauge-invariance and the effect of adding pure-trace terms.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix Calculator TensorRing.Gen
open Filter Topology
open Cal (SmoothNear)
open scoped ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

open MeasureTheory

section Account
variable {A : Type} [MeasureSpace A]

def Solvent (f : A → ℝ) : Prop := ∃ g : A → ℝ, Integrable g ∧ ∀ᵐ x, |f x| ≤ g x

theorem solvent_of {f : A → ℝ} (h : Integrable f) : Solvent f :=
  ⟨_, h.abs, .of_forall fun _ => le_rfl⟩

variable (A) in
def ledger : Submodule ℝ (A → ℝ) where
  carrier := {f | Solvent f}
  zero_mem' := solvent_of (integrable_zero ..)
  add_mem' := by
    rintro f g ⟨p,hp,h⟩ ⟨q,hq,k⟩
    exact ⟨_, hp.add hq, (h.and k).mono fun x a =>
      (abs_add_le (f x) (g x)).trans (add_le_add a.1 a.2)⟩
  smul_mem' := by
    rintro c f ⟨p,hp,h⟩
    refine ⟨_, hp.const_mul |c|, h.mono fun x a => ?_⟩
    simpa only [Pi.smul_apply,smul_eq_mul,abs_mul] using
      mul_le_mul_of_nonneg_left a (abs_nonneg c)

private def partialIntegral : (ledger A) →ₗ.[ℝ] ℝ where
  domain := {
    carrier := {f | Integrable (f : A → ℝ) volume}
    zero_mem' := integrable_zero ..
    add_mem' := fun {a b} => Integrable.add (f := a.val) (g := b.val)
    smul_mem' := fun c a => Integrable.smul c (f := a.val)
  }
  toFun := {
    toFun := fun f => ∫ x, f.val.val x
    map_add' := fun f g => integral_add f.property g.property
    map_smul' := fun c f => integral_smul c f.val.val
  }

private def cone : PointedCone ℝ (ledger A) where
  carrier := {f | ∀ᵐ x, 0 ≤ f.val x}
  zero_mem' := show ∀ᵐ _ : A, (0:ℝ) ≤ 0 from .of_forall fun _ => le_rfl
  add_mem' := fun {a b} h k =>
    ((show ∀ᵐ x, 0 ≤ a.val x from h).and (show ∀ᵐ x, 0 ≤ b.val x from k)).mono
      fun _ p => add_nonneg p.1 p.2
  smul_mem' := fun c a h =>
    (show ∀ᵐ x, 0 ≤ a.val x from h).mono fun _ p => mul_nonneg c.2 p

variable (A) in
structure Account where
  sum : (A → ℝ) →ₗ[ℝ] ℝ
  agrees {f : A → ℝ} (h : Integrable f) : sum f = ∫ x, f x
  pos {f : A → ℝ} (h : Solvent f) (hp : ∀ᵐ x, 0 ≤ f x) : 0 ≤ sum f

theorem account_exists : Nonempty (Account A) := by
  obtain ⟨T,hT,Tpos⟩ := riesz_extension cone (partialIntegral (A := A))
    (fun f h => integral_nonneg_of_ae h)
    (fun f => by
      obtain ⟨g,hg,h⟩ := f.2
      exact ⟨⟨⟨g,solvent_of hg⟩,hg⟩,
        show ∀ᵐ x, 0 ≤ g x + f.val x from h.mono fun x hx =>
          neg_le_iff_add_nonneg.mp ((neg_le_abs _).trans hx)⟩)
  obtain ⟨σ,hσ⟩ := T.exists_extend
  subst T
  refine ⟨⟨σ,?_,?_⟩⟩
  · intro f h
    exact hT ⟨⟨f,solvent_of h⟩,h⟩
  · intro f h hp
    exact Tpos ⟨f,h⟩ hp

variable (A) in
opaque account : Account A := account_exists.some

def book (U : Set A) (f : A → ℝ) : ℝ := (account A).sum (U.indicator f)

variable {U : Set A} {f g : A → ℝ}

theorem book0 (U : Set A) : book U (fun _ => 0) = 0 := by
  rw [book,Set.indicator_zero]
  exact map_zero _

theorem book_add : book U f + book U g = book U (fun x => f x + g x) := by
  simp only [book,← map_add,Set.indicator_add]; rfl

theorem book_sub : book U f - book U g = book U (fun x => f x - g x) := by
  simp only [book,← map_sub,Set.indicator_sub]; rfl

theorem book_neg : -book U f = book U (fun x => -f x) := by
  simp only [book,← map_neg,Set.indicator_neg]; rfl

theorem book_mul {c : ℝ} : c * book U f = book U (fun x => c * f x) := by
  simp only [book,← smul_eq_mul,← map_smul,Set.indicator_smul]; rfl

scoped macro "book_in" : tactic => `(tactic| simp only [book_add,book_sub,book_neg,book_mul])

theorem book_eq (h : ∀ x ∈ U, f x = g x) : book U f = book U g :=
  congrArg (account A).sum <| Set.indicator_congr h

theorem book_zero (h : ∀ x ∈ U, f x = 0) : book U f = 0 :=
  (book_eq h).trans (book0 U)

theorem book_cut : book U f = book Set.univ (U.indicator f) := by
  unfold book; rw [Set.indicator_univ]

theorem book_full (h : Integrable f) : book Set.univ f = ∫ x, f x := by
  rw [book,Set.indicator_univ,(account A).agrees h]

theorem book_set (Uok : MeasurableSet U) (h : IntegrableOn f U) :
    book U f = ∫ x in U, f x := by
  rw [book_cut,book_full ((integrable_indicator_iff Uok).mpr h),integral_indicator Uok]

theorem book_sum {ι} (s : Finset ι) (f : ι → A → ℝ) :
    ∑ i ∈ s, book U (f i) = book U (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,book0]
  | insert i s h ih => simp only [Finset.sum_insert h,ih,book_add]

theorem book_mono (hf : Solvent f) (hg : Solvent g) (hle : ∀ᵐ x, f x ≤ g x) :
    book Set.univ f ≤ book Set.univ g := by
  rw [← sub_nonneg,book_sub,book,Set.indicator_univ]
  exact (account A).pos ((ledger A).sub_mem hg hf) (hle.mono fun _ => sub_nonneg.mpr)

theorem book_abs (hg : Integrable g) (h : ∀ᵐ x, |f x| ≤ g x) :
    |book Set.univ f| ≤ ∫ x, g x := by
  have hf : Solvent f := ⟨_,hg,h⟩
  rw [← book_full hg,abs_le,book_neg]
  exact ⟨book_mono (solvent_of hg.neg) hf (h.mono fun _ e => (abs_le.mp e).1),
    book_mono hf (solvent_of hg) (h.mono fun _ e => (abs_le.mp e).2)⟩

end Account
open Ultra

section Pool
open scoped Ultra.Grow
variable {A : Type} [MeasureSpace A] [Nonempty A]
  {P : Hy A → Hy ℝ → Prop}
  {f : Hy (A → ℝ)} {U : Hy (Set A)} {s : Hy ℝ}

omit [Nonempty A] in
private theorem book_hat {w : Hy (A → ℝ)} {Z : Hy (Set A)} {c : Hy ℝ}
    (hw : Ev (Integrable fun x => w x^2)) (hZ : Ev (∀ᵐ x, x ∈ Z))
    (hc : Ev (0 < c)) (h : Ev (∀ x, x ∈ U ∩ Z → |f x| ≤ c * |s * w x^2|)) :
    book U f ≲ (c * |s|) * ∫ x, w x^2 := by
  apply Bound.of_abs_le
  filter_upwards [hw,hZ,hc,h] with i hw hZ hc h
  apply le_trans _ (le_abs_self _)
  rw [book_cut,← integral_const_mul]
  apply book_abs (hw.const_mul _)
  filter_upwards [hZ] with x hx
  by_cases hx' : x ∈ U
  · rw [Set.indicator_of_mem hx']
    simpa only [abs_mul,sq_abs,abs_pow,mul_assoc] using h x ⟨hx',hx⟩
  · rw [Set.indicator_of_notMem hx',abs_zero]
    positivity

theorem book_bound {b : Budget} (p : Pool P)
    (h : ∀ (x : Hy A) (t : Hy ℝ), P x t → Ev (x ∈ U) → f x ≲[b] s*t^2) :
    book U f ≲[b] s := by
  obtain ⟨w,Z,hZ,hw,W,hP⟩ := p
  obtain ⟨c,hc,hc',hb⟩ := b.uniform (fun x => x ∈ U ∩ Z) f (fun x => s*w x^2)
    (fun x hx => h x _ (hP x _ (hx.mono fun e => ⟨e.2,le_rfl⟩)) (hx.mono fun e => e.1))
  ugrow [book_hat hw hZ hc' hb,hc,W]

theorem book_big (p : Pool P)
    (h : ∀ (x : Hy A) (t : Hy ℝ), P x t → Ev (x ∈ U) → f x ≲ s*t^2) :
    book U f ≲ s :=
  Budget.bound_base.mp <| book_bound p fun x t ht hx => Budget.bound_base.mpr (h x t ht hx)

theorem book_tiny (p : Pool P)
    (h : ∀ (x : Hy A) (t : Hy ℝ), P x t → Ev (x ∈ U) → f x ≺₀ t^2) :
    book U f ≺ 1 := by
  obtain ⟨w,Z,hZ,hw,W,hP⟩ := p
  obtain ⟨c,hc,hc',hb⟩ := Budget.base.uniform_little
    (fun x => x ∈ U ∩ Z) f (fun x => 1*w x^2)
    (fun x hx => Budget.little_base.mpr (by
      simp only [one_mul]
      exact h x _ (hP x _ (hx.mono fun e => ⟨e.2,le_rfl⟩)) (hx.mono fun e => e.1)))
  ugrow [book_hat hw hZ hc' hb,hc,W]

end Pool

/-! ## Compact support inside an open domain -/

section Safe

variable {A E F : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Safe (U : Set A) (f : A → E) : Prop where
  op : IsOpen U
  smooth : ∀ x ∈ U, SmoothNear f x
  support : ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∈ U, x ∉ K → f x = 0

namespace Safe

variable {U : Set A} {f : A → E}

theorem through (h : Safe U f) {g : A → F}
    (s : ∀ x ∈ U, SmoothNear f x → SmoothNear g x)
    (z : ∀ x ∈ U, f =ᶠ[𝓝 x] 0 → g x = 0) :
    Safe U g := by
  obtain ⟨K,c,k,hf⟩ := h.support
  refine ⟨h.op, fun x hx => s _ hx (h.smooth x hx), K,c,k,fun x hx hk => z _ hx ?_⟩
  filter_upwards [h.op.mem_nhds hx,c.isClosed.isOpen_compl.mem_nhds hk] with y a b using hf y a b

theorem inside (h : Safe U f) {x} (hx : x ∈ U) : U.indicator f =ᶠ[𝓝 x] f := by
  filter_upwards [h.op.mem_nhds hx] with y hy using Set.indicator_of_mem hy _

theorem support_ind (h : Safe U f) :
    HasCompactSupport (U.indicator f) ∧ tsupport (U.indicator f) ⊆ U := by
  obtain ⟨K,c,k,hf⟩ := h.support
  have hs : Function.support (U.indicator f) ⊆ K := by
    rw [Set.support_indicator]
    rintro x ⟨xu,xv⟩
    by_contra a
    exact xv (hf x xu a)
  exact ⟨.of_support_subset_isCompact c hs,(closure_minimal hs c.isClosed).trans k⟩

theorem outside (h : Safe U f) {x} (hx : x ∉ U) : U.indicator f =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun e => hx (h.support_ind.2 e))

theorem cd (h : Safe U f) : ContDiff ℝ ∞ (U.indicator f) := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x ∈ U
  · exact ((h.smooth _ hx).congr (h.inside hx).symm).contDiffAt
  · exact contDiffAt_const.congr_of_eventuallyEq (h.outside hx)

theorem test {U : Set X3} {f : X3 → E} (h : Safe U f) : Test U (U.indicator f) :=
  ⟨h.cd,h.support_ind.1,h.support_ind.2⟩

theorem of_test {U : Set X3} {f : X3 → E} (hU : IsOpen U) (h : Test U f) : Safe U f :=
  ⟨hU,fun _ _ => .of_contDiff h.smooth,
    _,h.cpt,h.sub,fun _ _ => image_eq_zero_of_notMem_tsupport⟩

variable [FiniteDimensional ℝ A] [MeasureSpace A] [BorelSpace A]
  [Measure.IsAddHaarMeasure (volume : Measure A)]

omit [FiniteDimensional ℝ A] in
theorem ig (h : Safe U f) : Integrable (U.indicator f) :=
  h.cd.continuous.integrable_of_hasCompactSupport h.support_ind.1

theorem step_book {f : A → ℝ} (h : Safe U f) (v : A) :
    book U (fun x => step f x v) = 0 := by
  have hc := h.cd
  have id : U.indicator (fun x => step f x v) = fun x => fderiv ℝ (U.indicator f) x v := by
    funext x
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx,(h.inside hx).fderiv_eq]
    · rw [Set.indicator_of_notMem hx,(h.outside hx).fderiv_eq]; simp
  have hi : Integrable (fun x => fderiv ℝ (U.indicator f) x v) :=
    ((hc.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (h.support_ind.1.fderiv_apply ..)
  rw [book_cut,id,book_full hi]
  simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ => 1) (g := U.indicator f) (v := v)
    (by simp) (by simpa using hi) (by simpa using h.ig)
    (fun _ _ => differentiableAt_const _) (fun x _ => hc.differentiable (by simp) x)

theorem div_book {U : Set X3} {F : X3 → X3} (h : Safe U F) : book U (div3 F) = 0 := by
  unfold div3
  rw [← book_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  let L : X3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have k : Safe U (fun x => L (F x)) := h.through
    (fun _ _ s => ((s.track 0).clm L).smooth)
    (fun _ _ e => by rw [e.self_of_nhds]; exact map_zero L)
  exact (book_eq fun x hx => (((h.smooth x hx).track (ax i)).clm L).step_eq.symm).trans
    (k.step_book (ax i))

end Safe
end Safe

theorem book_narrow {A} [MeasureSpace A] {f : A → ℝ} {U V : Set A} (sub : V ⊆ U)
    (h : ∀ x ∈ U, x ∉ V → f x = 0) : book U f = book V f := by
  unfold book
  congr 1
  funext x
  by_cases hx : x ∈ V
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (sub hx)]
  · rw [Set.indicator_of_notMem hx]
    by_cases hu : x ∈ U
    · rw [Set.indicator_of_mem hu,h x hu hx]
    · rw [Set.indicator_of_notMem hu]

theorem tick_deriv {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X4 → E} {t x} (h : SmoothNear f (tx t x)) :
    HasDerivAt (fun s => f (tx s x)) (tick f (tx t x)) t := by
  have e : axis 0 = tx 1 0 := by
    funext k; cases k using Fin.cases <;> simp [axis]
  have k := (track_tx (.id (x := t) (v := 1)) Track.const).thenApply (h.track _)
  rw [tick,e,← k.slope]
  exact k.smooth.differentiableAt.hasFDerivAt.hasDerivAt

theorem tick_book {U K : Set X3} {f : X4 → ℝ} {t : ℝ}
    (k : IsCompact K) (sub : K ⊆ U)
    (h : ∀ᶠ s in 𝓝 t, ∀ x ∈ U, SmoothNear f (tx s x) ∧ (x ∉ K → f (tx s x) = 0)) :
    HasDerivAt (fun s => book U (fun x => f (tx s x)))
      (book U (fun x => tick f (tx t x))) t := by
  obtain ⟨J,n,a,c⟩ := local_compact_nhds h
  have tj : t ∈ J := mem_of_mem_nhds n
  have ig (s) (hs : s ∈ J) : IntegrableOn (fun x => f (tx s x)) K :=
    ContinuousOn.integrableOn_compact k fun x hx =>
      ((a hs x (sub hx)).1.comp (show SmoothNear (tx s) x by bill_track)).continuousAt.continuousWithinAt
  have cf : ContinuousOn (fun p => tick f (tx p.1 p.2)) (J ×ˢ K) := by
    rintro ⟨s,x⟩ ⟨hs,hx⟩
    have hf := (a hs x (sub hx)).1
    have z : SmoothNear (tick f) (tx s x) := by unfold tick; bill_track
    have l : SmoothNear (fun p => tx p.1 p.2) (s,x) := by bill_track
    exact (z.comp (g := fun p : ℝ × X3 => tx p.1 p.2) (x := (s,x)) l).continuousAt.continuousWithinAt
  obtain ⟨C,b⟩ := (c.prod k).exists_bound_of_continuousOn cf
  have ig' : IntegrableOn (fun x => tick f (tx t x)) K :=
    ContinuousOn.integrableOn_compact k
      (cf.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨tj,hx⟩))
  have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun s x => tick f (tx s x)) n
    (mem_of_superset n fun s hs => (ig s hs).aestronglyMeasurable) (ig t tj)
    ig'.aestronglyMeasurable
    ((ae_restrict_mem k.measurableSet).mono fun x hx s hs => b (s,x) ⟨hs,hx⟩)
    (integrableOn_const k.measure_lt_top.ne)
    ((ae_restrict_mem k.measurableSet).mono fun x hx s hs => tick_deriv (a hs x (sub hx)).1)).2
  have ht (x) (hx : x ∈ U) (nh : x ∉ K) : tick f (tx t x) = 0 :=
    (tick_deriv (a tj x hx).1).unique <| (hasDerivAt_const t 0).congr_of_eventuallyEq
      (h.mono fun s hs => (hs x hx).2 nh)
  rw [book_narrow sub ht,book_set k.measurableSet ig']
  exact d.congr_of_eventuallyEq <| mem_of_superset n fun s hs =>
    (book_narrow sub (fun x hx => (a hs x hx).2)).trans (book_set k.measurableSet (ig s hs))

theorem Safe.book_pos {U : Set X3} {f : X3 → ℝ} (h : Safe U f) (p : ∀ x ∈ U, 0 ≤ f x) :
    0 ≤ book U f := by
  rw [book_set h.op.measurableSet ((integrable_indicator_iff h.op.measurableSet).mp h.ig)]
  exact integral_nonneg_of_ae <| (ae_restrict_mem h.op.measurableSet).mono p

/-! ## Application to static energies -/

open Iso

variable {U : Set X3} {x : X3}

theorem j_vanish {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X3 → E} (h : f =ᶠ[𝓝 x] 0) : j1 f x = 0 :=
  (j_congr h).trans (j_const ..)

theorem Q_book {Λ} {w n : X3 → ℝ} {f : X3 → M3} (s : ∀ x ∈ U, Still Λ w n x)
    (h : Safe U f) (sym : ∀ x ∈ U, (f x).IsSymm) :
    book U (fun x => Iso.Q Λ (j1 w x) (j1 n x) (j1 f x)) =
    book U (fun x => energyQ Λ (j1 w x) (j1 n x) (j1 f x)) := by
  have p : Safe U (flux w n f) :=
    h.through (fun x hx => smooth_flux (s x hx).smoothW (s x hx).smoothN) fun x _ e => by
      rw [flux,j_vanish e,e.self_of_nhds]
      simp [flow,flowMat,vpp,funext_iff]
  rw [← add_zero (book _ _),← p.div_book,book_add]
  exact book_eq fun x hx => (energyQ_eq (s x hx)
    ⟨h.smooth _ hx,mem_of_superset (h.op.mem_nhds hx) sym⟩).symm

structure Thin (f : X3 → M3) (x : X3) : Prop extends SymField f x where
  tr : ∀ᶠ y in 𝓝 x, (f y).trace = 0

namespace Thin
variable {f : X3 → M3} (h : Thin f x)
include h

theorem zero : (f x).trace = 0 := h.tr.self_of_nhds

theorem sum : ∑ i, f x i i = 0 := h.zero

theorem sumD (k) : ∑ i, D f x k i i = 0 := by
  have s := h.smooth
  have z : step (fun y => (f y).trace) x (ax k) = 0 :=
    (step_congr (g := fun _ => 0) h.tr).trans Track.const.slope
  -- use `bill_diff`
  suffices step (fun y => (f y).trace) x (ax k) = (D f x k).trace from this.symm.trans z
  bill_diff
  rfl

theorem flip (i j) : f x i j = f x j i := (sym_now h.toSymField).apply j i

theorem flipD (k i j) : D f x k i j = D f x k j i := (symD h.toSymField k).apply j i

theorem fix : tf (f x) = f x := by
  ext i j
  simp only [tf,Matrix.of_apply,h.zero,h.flip j i]
  tensor_ring

end Thin

/-! ## Hyperbolic energy coercivity

Like the AdS manuscript we exhibit positivity on trace-free inputs, allowing an
error for failure to be divergence-free. We use a direct integration-by-parts
estimate (the argument here uses ordinary coordinate derivatives and curls).

The main result here is `Hyper.bound` (and `credit` for the trace). Control of
general inputs, using these, the constraint, and a Hardy inequality, comes later.
-/

namespace Hyper

def vv (v : X3) := v ⬝ᵥ v

def ff (f : M3) := mdot f f

def grad2 (j : Jt M3) := ∑ i, ff (j.2 i)

/-- Raw gradient and momentum square (unweighted). -/
def basic (u : FieldPair) (x : X3) :=
  grad2 (j1 (fun y => (u y).1) x) + ff (u x).2

theorem vv_nn (v : X3) : 0 ≤ vv v :=
  by unfold vv dotProduct; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem ff_nn (f : M3) : 0 ≤ ff f :=
  by unfold ff mdot; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem schwartz (v : X3) (f : M3) :
    0 ≤ vv v * ff f - vv (f.mulVec v) := by
  have : 0 ≤ (∑ i, ∑ j, ∑ k, (v j * f i k - v k * f i j)^2)/2 := by positivity
  refine this.trans (ge_of_eq ?_)
  bill_entries [vv,ff,dotProduct,mdot,Matrix.mulVec]
  tensor_ring!

variable {m : ℝ} {f : X3 → M3}

/-- The squared curl controls the squared divergence by contraction. -/
private theorem curl (g : Thin f x) :
    0 ≤ grad2 (j1 f x) - cross (j1 f x) - vv (divJet (j1 f x))/2 := by
  let d := divJet (j1 f x)
  have : 0 ≤ (∑ i, ∑ j, ∑ k,
      (D f x i j k - D f x j i k - (ax i k * d j - ax j k * d i)/2)^2)/2 := by positivity
  refine this.trans (ge_of_eq ?_)
  bill_entries [grad2,d,j1,divJet,vv,dotProduct,cross,ff,mdot,ax_entry]
  tensor_ring! [g.flipD,g.sumD]

private theorem sharp (g : Thin f x) :
    0 ≤ grad2 (j1 f x) - 3/5 * vv (divJet (j1 f x)) := by
  let d := divJet (j1 f x)
  have : 0 ≤ ∑ i, ∑ j, ∑ k, (D f x i j k -
      (3*ax i j * d k + 3*ax i k * d j - 2*ax j k * d i)/10)^2 := by positivity
  refine this.trans (ge_of_eq ?_)
  bill_entries [grad2,d,j1,divJet,vv,dotProduct,ff,mdot,ax_entry]
  tensor_ring! [g.flipD,g.sumD]

/-- The gauge quantity, twice the vector part. -/
def drift (a : X3) (j : Jt M3) := divJet j + (4 : ℝ) • j.1.mulVec a

/-- Remainder, after adding a divergence, including gauge error. -/
def margin (Z W : ℝ) (b : X3) (j : Jt M3) (p : M3) :=
  49/100 * (grad2 j - cross j - vv (divJet j)/2) +
    (7/200 + 7/10 * Z) * vv (divJet j) +
    (1-Z)/2 * (grad2 j - 3/5 * vv (divJet j)) +
    (8-2*Z) * (vv b * ff j.1 - vv (j.1.mulVec b)) +
    (2*Z) * vv (j.1.mulVec b) +
    3 * (2-Z) * W * ff j.1 +
    vv (drift b j) +
    (2*(2-Z)-1/100) * ff p + Z * p.trace^2

def keep (m) (u : FieldPair) (x : X3) :=
  margin (z m x) (m^2/4 * w m x^2) (a m x) (j1 (fun y => (u y).1) x) (u x).2

variable {u : FieldPair}
abbrev metricPart (u : FieldPair) (x : X3) := (u x).1

theorem keep_nn (h : At m x) (g : Thin (metricPart u) x) : 0 ≤ keep m u x := by
  have p := h.pos
  have r := z_le_one m x
  have p₁ : 0 ≤ 1-z m x := sub_nonneg.mpr r
  have p₂ : 0 ≤ 2-z m x := (At.gap ..).le
  unfold keep margin
  iterate 8 apply add_nonneg
  · exact mul_nonneg (by norm_num) (curl g)
  · exact mul_nonneg (by positivity) (vv_nn _)
  · exact mul_nonneg (by positivity) (sharp g)
  · exact mul_nonneg (by linarith only [r]) (schwartz ..)
  · exact mul_nonneg (by positivity) (vv_nn _)
  · exact mul_nonneg (by positivity) (ff_nn _)
  · exact vv_nn _
  · exact mul_nonneg (by linarith only [r]) (ff_nn _)
  · positivity

abbrev gaugeOne (m : ℝ) := checkP m (fun _ => 1)

theorem gauge_one (h : At m x) (g : Thin (metricPart u) x) :
    gaugeOne m u x =
    (-(u x).2.trace/2, (2:ℝ)⁻¹ • drift (a m x) (j1 (metricPart u) x)) := by
  have e : (fun y => tf (u y).1) =ᶠ[𝓝 x] metricPart u := by
    filter_upwards [g.sym,g.tr] with y p t
    ext i j
    change tf (metricPart u y) i j = _
    simp only [tf,Matrix.of_apply,t,p.apply i j]
    tensor_ring
  simp only [gaugeOne,checkP,one_pow,inv_one,one_smul,neg_mul,one_mul]
  congr 2
  funext i
  have d (l) : D (fun y => tf (u y).1) x l = D (metricPart u) x l := step_congr e
  bill_entries [divW,d,e.self_of_nhds,drift,divJet,j1,Matrix.mulVec,dotProduct,h.lead_eq]
  tensor_ring! [g.flipD,g.flip]

def flowWeight (m) (f : X3 → M3) (x : X3) :=
  ((2-z m x)*ff (f x)) • a m x

def pen (m) (u : FieldPair) (x : X3) :=
  smearDot (gaugeOne m u x) (gaugeOne m u x)

def kinet (m) (u : FieldPair) (x : X3) :=
  2 * w m x * n m x * z m x ^ 2 * (mdot (u x).2 (u x).2 - (u x).2.trace^2/2)

def curv (m) (u : FieldPair) (x : X3) :=
  energyQ (-3*m^2) (j1 (w m) x) (j1 (n m) x) (j1 ((model m).v u) x)

theorem dv (h : At m x) (g : SmoothNear (metricPart u) x) (i) :
    D ((model m).v u) x i =
    (-2*z m x*a m x i) • metricPart u x + z m x • D (metricPart u) x i := by
  change D (fun y => z m y • metricPart u y) x i = _
  rw [partial_step]; bill_diff; rw [partial_D,h.dz]; rfl

theorem keep_eq (h : At m x) (g : Thin (metricPart u) x) :
    keep m u x = curv m u x + kinet m u x +
      div3 (flowWeight m (metricPart u)) x -
      49/100 * div3 (fun y => flow (j1 (metricPart u) y)) x +
      8 * pen m u x - (1/100) * basic u x := by
  have v : (model m).v u x = z m x • metricPart u x := rfl
  have t : ((model m).v u x).trace = 0 := by rw [v,Matrix.trace_smul,g.zero,smul_zero]
  have s := g.smooth
  have b := h.sa
  rw [flow_div s,div_step,pen,gauge_one h g]
  unfold flowWeight ff mdot
  bill_diff
  unfold curv energyQ
  simp only [show (j1 ((model m).v u) x).1.trace = 0 from t, sq, mul_zero,zero_div]
  -- component expansion
  bill_entries [partial_D,keep,basic,kinet,margin,grad2,cross,drift,vv,ff,mdot,
    divTerm,Iso.A,Iso.B,Iso.T,gradTrace,divJet,Matrix.mulVec,dotProduct,smearDot,
    j1,v,dv h s,h.dz,h.dw,h.dn,h.da,ax_entry,ite_true]
  unfold n
  tensor_ring! [h.cancel,g.flip,g.flipD,g.sum,g.sumD]

private theorem smooth_keep (h : At m x) (s : SmoothNear u x) :
    SmoothNear (keep m u) x := by
  have b := h.sa
  have c := h.sw
  unfold keep margin grad2 ff vv mdot cross drift divJet Matrix.mulVec dotProduct
  bill_track

private theorem v_null (e : u =ᶠ[𝓝 x] 0) :
    metricPart u =ᶠ[𝓝 x] 0 :=
  e.mono fun _ he => congrArg Prod.fst he

private theorem null_keep (e : u =ᶠ[𝓝 x] 0) : keep m u x = 0 := by
  unfold keep
  rw [j_vanish (v_null e),e.self_of_nhds]
  simp [margin,grad2,ff,vv,mdot,cross,drift,show divJet 0 = 0 by funext; simp [divJet]]

/-- Coercivity on tracefree phase data with gauge penalty. -/
theorem bound (s : Safe (ball m) u) (g : ∀ x ∈ ball m, Thin (metricPart u) x) (t : ℝ) :
    (1/100) * book (ball m) (basic u) ≤
    book (ball m) ((hyp m).charge t u) + 8 * book (ball m) (pen m u) := by
  have hk : Safe (ball m) (keep m u) :=
    s.through (fun _ => smooth_keep) fun _ _ => null_keep
  have hp := hk.book_pos fun x hx => keep_nn hx (g x hx)
  have sf : Safe (ball m) (metricPart u) :=
    s.through (fun x hx _ => (g x hx).smooth) fun _ _ e => (v_null e).self_of_nhds
  have hf : Safe (ball m) (fun y => flow (j1 (metricPart u) y)) :=
    sf.through (fun _ _ h => by bill_track) fun _ _ e => by
      rw [j_vanish e]; funext; simp [flow]
  have hw : Safe (ball m) (flowWeight m (metricPart u)) :=
    sf.through (fun x hx h => by
      have p := At.sa hx
      unfold flowWeight ff mdot; bill_track) fun _ _ e => by
        simp [flowWeight,e.self_of_nhds,ff,mdot]
  have hv : Safe (ball m) ((model m).v u) := by
    change Safe _ (fun x => z m x • metricPart u x)
    exact sf.through (fun _ _ h => by bill_track) fun _ _ e => by simp [e.self_of_nhds]
  have C : book (ball m) ((hyp m).charge t u) =
      book (ball m) (curv m u) + book (ball m) (kinet m u) := by
    unfold curv
    rw [← Q_book (U := ball m) (fun _ => At.still) hv
      (fun x hx => (sym_now (g x hx).toSymField).smul _),book_add]
    exact book_eq fun x hx => (exact_hyp hx t).charge (s.smooth x hx) (g x hx).sym
  have M : book (ball m) (keep m u) =
      book (ball m) ((hyp m).charge t u) +
      book (ball m) (div3 (flowWeight m (metricPart u))) -
      (49/100) * book (ball m) (div3 (fun y => flow (j1 (metricPart u) y))) +
      8 * book (ball m) (pen m u) - (1/100) * book (ball m) (basic u) := by
    rw [C]
    book_in
    exact book_eq fun x hx => keep_eq hx (g x hx)
  rw [M, hw.div_book,hf.div_book,mul_zero,add_zero,sub_zero] at hp
  exact sub_nonneg.mp hp

def driftFlux (m) (u : FieldPair) (ξ : Smearing) (x : X3) :=
  (2 * (ξ x).1) • (metricPart u x).mulVec (a m x)

variable {ξ : Smearing}

theorem credit_eq (h : At m x) (g : Thin (metricPart u) x)
    (s : SmoothNear u x) (r : SmoothNear ξ x) (z : ∀ x, (ξ x).2 = 0) (t) :
    (hyp m).credit t u ξ x =
    2 * ((gaugeOne m u x).2 ⬝ᵥ (fun i => (D ξ x i).1)) +
    div3 (driftFlux m u ξ) x := by
  refine ((exact_hyp h t).credit s g.sym r).trans ?_
  have Y : (model m).Y ξ = fun _ => 0 := by funext; simp [Model.Y,z]
  have S (b) : stretch b (0,0) = 0 := by
    ext; simp [stretch,lie,castNet]
  rw [Y,j_const,S,gauge_one h g,div_step]
  have sf := g.smooth
  have b := h.sa
  unfold driftFlux Matrix.mulVec dotProduct
  bill_diff
  have v : (model m).v u x = Slab.z m x • metricPart u x := rfl
  have n : (model m).nu ξ x = w m x * (ξ x).1 := rfl
  bill_entries [partial_D,Iso.J,T,Iso.B,divJet,gradTrace,dotProduct,mdot,j1,v,dv h sf,n,
    dnu h r,drift,Matrix.mulVec,h.da,ax_entry]
  simp only [show (model m).w = w m from rfl,h.dw]
  tensor_ring! [g.sum,g.sumD,g.flip,g.flipD,h.cancel]

theorem credit (s : Safe (ball m) u) (g : ∀ x ∈ ball m, Thin (metricPart u) x)
    (r : ∀ x ∈ ball m, SmoothNear ξ x) (z : ∀ x, (ξ x).2 = 0) (t) :
    book (ball m) ((hyp m).credit t u ξ) =
    book (ball m) (fun x => 2 * ((gaugeOne m u x).2 ⬝ᵥ (fun i => (D ξ x i).1))) := by
  have k : Safe (ball m) (driftFlux m u ξ) :=
    s.through (fun x hx _ => by
      have p := (g x hx).smooth
      have q := r x hx
      have b := At.sa hx
      unfold driftFlux Matrix.mulVec dotProduct; bill_track)
      fun _ _ e => by simp [driftFlux,metricPart,e.self_of_nhds]
  rw [← sub_zero (book _ ((hyp m).credit t u ξ)),← k.div_book,book_sub]
  exact book_eq fun x hx => sub_eq_iff_eq_add.mpr
    (credit_eq hx (g x hx) (s.smooth x hx) (r x hx) z t)

end Hyper

/-! ## Euler fluxes on slices -/

section

def Frozen {E} (f : X4 → E) := ∀ ⦃y z⦄, sp y = sp z → f y = f z

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X4 → E}
  {b u v : X4 → State}

theorem Frozen.jet (h : Frozen f) : Frozen (jet f) := by
  intro y z e
  have eq : (fun x => f (y+x)) = fun x => f (z+x) :=
    funext fun x => h (show sp y + sp x = sp z + sp x from by rw [e])
  have d := congrArg (fun f => fderiv ℝ f 0) eq
  simp only [fderiv_comp_add_left,add_zero] at d
  simp only [Bill.jet,h e,d]

theorem Frozen.tick (h : Frozen f) {t} (s : SmoothNear f (tx t x)) :
    tick f (tx t x) = 0 :=
  (tick_deriv s).unique <| (hasDerivAt_const t (f (tx t x))).congr_of_eventuallyEq
    (.of_forall fun _ => h (by simp))

theorem Frozen.tangent (h : Frozen b) (k : Frozen u) : Frozen (tangent b u) := by
  intro y z e; unfold Bill.tangent; rw [h.jet e,k.jet e]

def current (Λ : ℝ) (b : X4 → State) (s : X4 → Net) (v : X4 → State)
    (t : ℝ) (x : X3) (i : I3) : ℝ :=
  form Λ (canonB b (tx t x)) (s (tx t x)) (delta i (v (tx t x)))

theorem current_zero {Λ t} {s} (e : s (tx t x) = 0 ∨ v (tx t x) = 0) :
    current Λ b s v t x = 0 := by
  funext i; unfold current
  rcases e with e|e
  · simp [e]
  · have : delta i 0 = 0 := by simp [delta,kick,setup]; exact ⟨rfl,rfl⟩
    rw [e,this,map_zero]; rfl

variable {t : ℝ} {s : X4 → Net} (Λ : ℝ)

def burst (b : X4 → State) (s : X4 → Net) (v : X4 → State) (y : X4) : X3 :=
  fun i => form Λ (canonB b y) (s y) (delta i (v y))

theorem smooth_burst {y} (h : RegularB b y) (a : SmoothNear s y) (p : SmoothNear v y) :
    SmoothNear (burst Λ b s v) y := by
  unfold burst
  have k := smooth_form Λ (w := canonB b y) h.jet.ne
  have l := smooth_canonB h
  bill_track

theorem smooth_current (h : RegularB b (tx t x)) (a : SmoothNear s (tx t x))
    (p : SmoothNear v (tx t x)) :
    SmoothNear (current Λ b s v t) x :=
  (smooth_burst Λ h a p).comp (by bill_track)

theorem current_div (h : RegularB b (tx t x)) (a : SmoothNear s (tx t x))
    (p : SmoothNear v (tx t x)) :
    div3 (current Λ b s v t) x =
    ∑ i, fderiv ℝ (fun y => form Λ (canonB b y) (s y) (delta i (v y)))
      (tx t x) (axis i.succ) := by
  rw [div_step]
  apply Finset.sum_congr rfl
  intro i _
  change step (fun z => burst Λ b s v (tx t z)) x (ax i) i =
    step (fun y => burst Λ b s v y i) _ _
  have k := smooth_burst Λ h a p
  bill_diff
  rw [show tx 0 (ax i) = axis i.succ by
    funext k; cases k using Fin.cases <;> simp [axis,ax,Pi.single_apply]]

end

/-! ## Splitting the Schwarzschild energy: the two flat computations -/

namespace Split

structure Side (U : Set X3) (f : X3 → ℝ) : Prop where
  op : IsOpen U
  still : ∀ x ∈ U, Still 0 f f x
  pos : ∀ x ∈ U, 0 < f x

structure Input (U : Set X3) (v : X3 → M3) : Prop extends Safe U v where
  sym : ∀ x ∈ U, (v x).IsSymm

def stretchY (f : X3 → ℝ) (Y : X3 → X3) (x : X3) : M3 :=
  Matrix.of (fun i j => D Y x i j + D Y x j i) +
    (4 * ((Y x ⬝ᵥ D f x) / f x)) • (1 : M3)

def value (f : X3 → ℝ) (v : X3 → M3) (x : X3) :=
  Iso.Q 0 (j1 f x) (j1 f x) (j1 v x)

variable {f : X3 → ℝ} {v r : X3 → M3} {Y : X3 → X3}

theorem Input.here (hv : Input U v) (hx : x ∈ U) : SymField v x :=
  ⟨hv.smooth _ hx,mem_of_superset (hv.op.mem_nhds hx) hv.sym⟩

theorem Input.add (hv : Input U v) (hr : Input U r) :
    Input U (fun x => v x + r x) := by
  obtain ⟨K,k,k',a⟩ := hv.support
  obtain ⟨L,l,l',b⟩ := hr.support
  exact ⟨⟨hv.op,
      fun x h => (((hv.smooth x h).track 0).add ((hr.smooth x h).track 0)).smooth,
      _,k.union l,Set.union_subset k' l',fun x h e => by
        rw [a x h (mt Or.inl e),b x h (mt Or.inr e),add_zero]⟩,
    fun x h => (hv.sym x h).add (hr.sym x h)⟩

theorem stretch_zero (f) (e : Y =ᶠ[𝓝 x] 0) : stretchY f Y x = 0 := by
  have d : D Y x = 0 := congrArg Prod.snd (j_vanish e)
  ext; simp [stretchY,d,e.self_of_nhds]

def slot (f) (v) := costume f v (fun _ => 0) (fun _ => 0)
def vector (Y : X3 → X3) (y : X4) := tx 0 (Y (sp y))

namespace Side

variable (h : Side U f)
include h

theorem sy (s : Safe U Y) : Input U (stretchY f Y) :=
  ⟨s.through (fun x hx sy => by
    have sf := (h.still x hx).smoothW
    unfold stretchY dotProduct; bill_track; exact (h.pos x hx).ne')
    (fun _ _ => stretch_zero f),
    fun x _ => Matrix.IsSymm.add
      (Matrix.IsSymm.ext fun i j => add_comm _ _) (Matrix.isSymm_one.smul _)⟩

variable {y : X4}

theorem wears (hy : sp y ∈ U) : Wears f f (suit f f) y :=
  ⟨(h.still _ hy).smoothW,(h.still _ hy).smoothW,h.pos _ hy,h.pos _ hy,.rfl⟩

theorem probe (hy : sp y ∈ U) (hv : Input U v) : Probe (slot f v) y := by
  have sw := (h.still _ hy).smoothW
  have sv := hv.smooth _ hy
  exact ⟨by unfold slot costume; bill_track; exact (h.pos _ hy).ne',
    ((sp_cont y).eventually (hv.here hy).sym).mono fun _ s => s.smul _⟩

theorem gauge_here (hy : sp y ∈ U) (s : Safe U Y) :
    changeG (suit f f) (slot f (stretchY f Y)) y =
    drag (jet (vector Y) y) (prolong metric (jet (suit f f) y)) := by
  have sw := (h.still _ hy).smoothW
  have sy := s.smooth _ hy
  have p := (h.pos _ hy).ne'
  simp only [changeG,drag,EE.lieCov,jet,prolong,metric_d,← step.eq_def]
  unfold vector slot suit costume
  bill_diff
  · ext i j
    cases i using Fin.cases <;> cases j using Fin.cases <;>
      bill_entries [sum4,metric,stretchY,dotProduct,sp_axis0,sp_axis,
        partial_D,Nat.cast_ofNat,Nat.reduceSub,map_zero] <;>
      tensor_ring! [mul_inv_cancel₀ p]
  all_goals exact p

theorem gauge (hy : sp y ∈ U) (s : Safe U Y) :
    Gauge (suit f f) (vector Y) (slot f (stretchY f Y)) y := by
  have p := s.smooth _ hy
  exact ⟨h.probe hy (h.sy s),by unfold vector; bill_track,
    mem_of_superset ((sp_cont y) (h.op.mem_nhds hy)) fun _ z => h.gauge_here z s⟩

theorem setup_slot (hy : sp y ∈ U) (hv : Input U v) (p) :
    setup (jet (slot f v) y) p =
    castNet (j1 f (sp y)) (j1 v (sp y)) p 0 0 := by
  rw [slot,costume_setup (h.still _ hy).smoothW (h.pos _ hy)
    (hv.smooth _ hy) (by bill_track) (by bill_track),j_const,j_const]
  rfl

omit h in
private theorem cast_add (a) (v r : Jt M3) (p q) :
    castNet a v p 0 0 + castNet a r q 0 0 = castNet a (v+r) (p+q) 0 0 := by
  simp [castNet,scale,smul_add]
  exact ⟨funext fun _ => add_add_add_comm ..,rfl⟩

omit h in
private theorem polar {a : Scalar} (pos : 0 < a.1)
    {v r : Jt M3} (hv : Iso.Sym v) (hr : Iso.Sym (v+r)) (p : M3) :
    Q 0 a a (v+r) - Q 0 a a v =
    form 0 (start a a) (castNet a r p 0 0) (castNet a ((v+r)+v) 0 0 0) := by
  let b := (1/2 : ℝ) • p
  have sub : castNet a (v+r) b 0 0 - castNet a v (-b) 0 0 = castNet a r p 0 0 := by
    rw [sub_eq_iff_eq_add,add_comm,cast_add]
    rw [show p+ -b = b by ext; bill_entries [b]; tensor_ring]
  have add := cast_add a (v+r) v b (-b)
  rw [add_neg_cancel] at add
  rw [← sub,← add,map_sub,sub_apply,map_add,map_add,
    energy 0 pos hr,energy 0 pos hv,
    form_symm 0 (det_cast pos a)]
  simp only [Matrix.trace_neg,neg_sq,
    show mdot (-b) (-b) = mdot b b by simp [mdot]]
  tensor_ring!

omit h in
theorem j_add (hv : SmoothNear v x) (hr : SmoothNear r x) :
    j1 (fun x => v x + r x) x = j1 v x + j1 r x :=
  Prod.ext rfl (funext fun _ => ((hv.track _).add (hr.track _)).slope)

theorem polar_field (hy : sp y ∈ U) (hv : Input U v) (hr : Input U r) :
    value f (fun x => v x + r x) (sp y) - value f v (sp y) =
    form 0 (canonB (suit f f) y) (tangent (suit f f) (slot f r) y)
      (setup (jet (slot f (fun x => v x + r x + v x)) y) 0) := by
  have u := hv.add hr
  have V := (u.here hy).symJet
  have j := j_add (hv.smooth _ hy) (hr.smooth _ hy)
  rw [j] at V
  have k := h.wears hy
  rw [tangent_eq k.regular,k.canon_eq,h.setup_slot hy hr,h.setup_slot hy (u.add hv),
      value,value,j_add (u.smooth _ hy) (hv.smooth _ hy),j]
  exact polar (h.pos _ hy) (hv.here hy).symJet V _

theorem add_gauge [EE.Theory] (hv : Input U v) (s : Safe U Y) :
    book U (value f (fun x => v x + stretchY f Y x)) = book U (value f v) := by
  let b := suit f f
  let u := slot f (stretchY f Y)
  let z := fun x => v x + stretchY f Y x + v x
  have vz : Input U z := (hv.add (h.sy s)).add hv
  have c : Safe U (current 0 b (tangent b u) (slot f z) 0) := vz.toSafe.through
    (fun x hx _ => by
      have e : sp (tx 0 x) ∈ U := by simpa
      have k := (h.wears e).regular
      exact smooth_current 0 k (smooth_tangent k (h.gauge e s).smooth) (h.probe e vz).smooth)
    (fun _ _ e => current_zero (.inr (by simp [slot,costume,e.self_of_nhds])))
  rw [← sub_eq_zero,book_sub]
  refine Eq.trans (book_eq ?_) c.div_book
  intro x hx
  have hy : sp (tx 0 x) ∈ U := by simpa
  have eq := h.polar_field hy hv (h.sy s)
  rw [sp_tx] at eq
  have g := h.gauge hy s
  have k := (h.wears hy).regular
  have p := h.probe hy vz
  have t := smooth_tangent k g.smooth
  have ft : Frozen (tangent (suit f f) u) :=
    Frozen.tangent (fun _ _ e => by rw [suit,costume,costume,e])
      (fun _ _ e => by unfold u slot costume; rw [e])
  have vac : ein 0 (fun y => metric (suit f f y)) =ᶠ[𝓝 (tx 0 x)] 0 :=
    mem_of_superset ((sp_cont _) (h.op.mem_nhds hy)) fun _ e =>
      vacuum (h.still _ e) (h.wears e)
  have v0 := jet_congr vac
  have i := second_euler 0 k g.toProbe p 0
  rw [lin_gauge 0 g k,v0,vac.self_of_nhds,ft.tick t] at i
  simp [advect,EE.lieDen,jet,EE.pair,omega,mom,seat] at i
  exact eq.trans (i.trans (current_div 0 k t p.smooth).symm)

end Side

/-! ### Effect of adding a pure trace -/

def bump (v : X3 → M3) (s : X3 → ℝ) (x : X3) :=
  v x + s x • (1:M3)

def gradSq (f : X3 → ℝ) (x : X3) := D f x ⬝ᵥ D f x

def linkJ (f : X3 → ℝ) (v : X3 → M3) (ν : X3 → ℝ) (x : X3) :=
  Iso.J 0 (j1 f x) (j1 ν x) (j1 v x)

def red (f : X3 → ℝ) (v : X3 → M3) (x : X3) :=
  energyQ 0 (j1 f x) (j1 f x) (j1 v x)

def tip (f s : X3 → ℝ) (v : X3 → M3) (x : X3) : X3 :=
  let b := grad f f x
  s x • ((2*(v x).trace + s x) • b - (3 : ℝ) • (v x).mulVec b)

variable {s : X3 → ℝ}

theorem Input.bump (hv : Input U v) (hs : Safe U s) : Input U (bump v s) :=
  hv.add ⟨hs.through (fun _ _ h => by bill_track)
    (fun _ _ e => by rw [e.self_of_nhds]; exact zero_smul ..),
    fun _ _ => Matrix.isSymm_one.smul _⟩

theorem D_bump (hv : SmoothNear v x) (hs : SmoothNear s x) (i) :
    D (bump v s) x i = D v x i + D s x i • (1:M3) := by
  rw [partial_step]; unfold bump; bill_diff; rw [smul_zero,add_zero]; rfl

theorem bump_eq (h : Still 0 f f x) (hv : SymField v x) (hs : SmoothNear s x) :
    red f (bump v s) x =
    red f v x + linkJ f v (fun x => f x * s x) x - gradSq (fun x => f x * s x) x +
    div3 (tip f s v) x := by
  have sw := h.smoothW
  have dz (i) : D (fun x => f x * s x) x i =
      D f x i * s x + f x * D s x i := ((sw.track _).mul (hs.track _)).slope
  have sv := hv.smooth
  have b := smooth_grad sw sw
  rw [div_step]
  unfold tip Matrix.mulVec dotProduct
  bill_diff
  bill_entries [partial_D,h.gradD]
  bill_entries [red,energyQ,gradSq,linkJ,Iso.J,d,T,C,grad,Iso.A,Iso.B,divTerm,
    divJet,gradTrace,j1,dotProduct,Matrix.mulVec,mdot,D_bump sv hs,dz,
    show bump v s x = v x + s x • (1:M3) from rfl,ite_true]
  tensor_ring! [(sym_now hv).apply,fun i => (symD hv i).apply]

theorem Side.red_book (h : Side U f) (hv : Input U v) :
    book U (value f v) = book U (red f v) := Q_book h.still hv.toSafe hv.sym

theorem Side.bump_book (h : Side U f) (hv : Input U v) (hs : Safe U s)
    {ν : X3 → ℝ} (e : ∀ x ∈ U, ν x = f x * s x) :
    book U (value f (bump v s)) =
    book U (value f v) + book U (linkJ f v ν) - book U (gradSq ν) := by
  have a : Safe U (tip f s v) :=
    hs.through (fun x hx k => by
      have sv := hv.smooth x hx
      have b := smooth_grad (h.still x hx).smoothW (h.still x hx).smoothW
      unfold tip Matrix.mulVec dotProduct; bill_track) fun _ _ z => by simp [tip,z.self_of_nhds]
  rw [h.red_book (hv.bump hs),h.red_book hv,
    ← add_zero (_ - _),← a.div_book]
  book_in
  refine book_eq fun x hx => ?_
  rw [bump_eq (h.still x hx) (hv.here hx) (hs.smooth x hx)]
  have j := j_congr (mem_of_superset (h.op.mem_nhds hx) e :
    ν =ᶠ[𝓝 x] fun y => f y * s y)
  unfold linkJ gradSq
  rw [j,show D ν x = _ from congrArg Prod.snd j]
  rfl

/-! ### Completing the square -/

def square (f : X3 → ℝ) (T : X3 → M3) (s : X3 → ℝ) (x : X3) :=
  let a := (f x)⁻¹ • D f x
  let A := D T x
  let d : X3 := fun j => ∑ i, A i i j
  let b := (T x).mulVec a
  let p := D s x - (2:ℝ)⁻¹ • d - (3:ℝ) • b
  f x ^ 2 * ((∑ k, mdot (A k) (A k)) / 2 +
    (b ⬝ᵥ b) - 3 * (d ⬝ᵥ d) / 4 - (d ⬝ᵥ b) - (p ⬝ᵥ p))

def turn (f s : X3 → ℝ) (T : X3 → M3) (x : X3) :=
  let b := grad f f x
  s x • ((s x/2) • b - (2 : ℝ) • (T x).mulVec b)

theorem square_eq (h : Still 0 f f x) (hf : f x ≠ 0)
    (g : Thin v x) (hs : SmoothNear s x) :
    red f (bump v s) x = square f v s x + div3 (turn f s v) x := by
  have sv := g.smooth
  have b := smooth_grad h.smoothW h.smoothW
  rw [div_step]; unfold turn Matrix.mulVec dotProduct; bill_diff
  bill_entries [partial_D,h.gradD]
  bill_entries [square,red,energyQ,d,T,C,grad,Iso.A,Iso.B,divTerm,
    divJet,gradTrace,j1,dotProduct,Matrix.mulVec,mdot,D_bump sv hs,
    show bump v s x = v x + s x • (1:M3) from rfl,ite_true]
  tensor_ring! [g.sum,g.sumD,g.flip,g.flipD,mul_inv_cancel₀ hf]

def shear (v : X3 → M3) (x : X3) := tf (v x)
def size (v : X3 → M3) (x : X3) := (v x).trace/3

def plate (f : X3 → ℝ) (v : X3 → M3) :=
  square f (shear v) (size v)

theorem smooth_size (h : SmoothNear v x) : SmoothNear (size v) x := by
  unfold size; bill_track

theorem size_zero (h : v x = 0) : size v x = 0 := by simp [size,h]

theorem shear_zero (h : v x = 0) : shear v x = 0 := by ext; simp [shear,tf,h]

theorem shear_thin (h : SmoothNear v x) : Thin (shear v) x := by
  refine ⟨⟨by unfold shear; bill_track,
    Eventually.of_forall fun _ => Matrix.IsSymm.ext fun i j => ?_⟩,
    Eventually.of_forall fun _ => ?_⟩
  · bill_entries [shear,tf,eq_comm]
    tensor_ring!
  · bill_entries [shear,tf,ite_true]
    tensor_ring!

theorem plate_zero (f) (e : v =ᶠ[𝓝 x] 0) : plate f v x = 0 := by
  have s := j_vanish (f := size v) (e.mono fun _ => size_zero)
  have p := j_vanish (f := shear v) (e.mono fun _ => shear_zero)
  simp [j1] at s p
  simp [plate,square,p.1,p.2,s.2,mdot,dotProduct]

theorem safe_plate (h : Side U f) (hv : Input U v) : Safe U (plate f v) :=
  hv.toSafe.through (fun x hx k => by
    have sw := (h.still x hx).smoothW
    have sv := (shear_thin k).smooth
    have ss := smooth_size k
    unfold plate square mdot Matrix.mulVec dotProduct
    bill_track <;> exact (h.pos x hx).ne') fun _ _ => plate_zero f

theorem plate_here (h : Still 0 f f x) (hf : f x ≠ 0) (hv : SymField v x) :
    red f v x = plate f v x + div3 (turn f (size v) (shear v)) x := by
  have e : bump (shear v) (size v) =ᶠ[𝓝 x] v := hv.sym.mono fun _ k => by
    ext
    bill_entries [bump,shear,tf,size]
    tensor_ring! [k.apply]
  unfold red; rw [← j_congr e]
  exact square_eq h hf (shear_thin hv.smooth) (smooth_size hv.smooth)

theorem Side.square_book (h : Side U f) (hv : Input U v)
    (zero : ∀ x ∉ U, v =ᶠ[𝓝 x] 0) :
    book U (value f v) = ∫ x, plate f v x := by
  have ht : Safe U (turn f (size v) (shear v)) :=
    hv.toSafe.through (fun x hx k => by
      have sv := (shear_thin k).smooth
      have ss := smooth_size k
      have b := smooth_grad (h.still x hx).smoothW (h.still x hx).smoothW
      unfold turn Matrix.mulVec dotProduct; bill_track)
      (fun _ _ e => by simp [turn,size_zero e.self_of_nhds])
  rw [h.red_book hv]
  have b : book U (red f v) = book U (plate f v) := by
    rw [← add_zero (book U (plate f v)), ← ht.div_book,book_add]
    exact book_eq fun x hx => plate_here (h.still _ hx) (h.pos _ hx).ne' (hv.here hx)
  rw [b,book_cut,book_full (safe_plate h hv).ig]
  exact integral_congr_ae (.of_forall fun x => by
    by_cases p : x ∈ U
    · rw [Set.indicator_of_mem p]
    · rw [Set.indicator_of_notMem p,plate_zero _ (zero x p)])

theorem Side.test [EE.Theory] (h : Side U f)
    (hv : Input U v) (hs : Safe U s)
    (zv : ∀ x ∉ U, v =ᶠ[𝓝 x] 0) (zs : ∀ x ∉ U, s =ᶠ[𝓝 x] 0)
    (ty : Test U Y)
    {ν : X3 → ℝ} (e : ∀ x ∈ U, ν x = f x * s x) :
    (∫ x, plate f (fun y => bump v s y + stretchY f Y y) x) =
    book U (value f v) + book U (linkJ f v ν) - book U (gradSq ν) := by
  have r := hv.bump hs
  have sy := Safe.of_test h.op ty
  rw [← h.square_book (r.add (h.sy sy)) _,h.add_gauge r sy,h.bump_book hv hs e]
  intro x hx
  have y := notMem_tsupport_iff_eventuallyEq.mp (fun a => hx (ty.sub a))
  filter_upwards [zv x hx,zs x hx,y.eventuallyEq_nhds] with z a b c
  rw [bump,a,b,stretch_zero _ c]
  simp

end Split

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Slab.Bill
