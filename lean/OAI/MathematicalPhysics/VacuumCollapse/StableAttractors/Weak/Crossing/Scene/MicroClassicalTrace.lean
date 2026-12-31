module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalTransWave
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalCones
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.MicroClassicalPull
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Test
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Param
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Valid
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Fiber
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Germ
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcHigher
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords
import Mathlib.MeasureTheory.Integral.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereArea
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Axes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Taking traces and readings at a crossing

Internal file for `Crossing`. We work throughout with compactly supported
representatives after inserting the integration weight of the Scene. This
makes even the pushed-forward representatives compactly supported.
We are able to pair with smooth tests (without support condition).

Write `s, t, p` for the coordinates of the Scene (source-line parameter,
integration variable, transverse offset), `v` for the receiver parameter.

* Insert the weight before making any restrictions.
* First integrate in t; the new front requires `p = 0` and σ (dual to s)
  zero.
* Restrict to `s = 0`. This defines our kernel on offset space, smooth
  away from the origin.
* We want to probe the kernel (or its derivatives in v) on a
  plane wave (real cosine). Compute this by Fourier inversion in s.
  The strip distribution pushed onto s (after modulation in p)
  has empty front, hence *automatically* represents a smooth
  function and admits naïve pointwise limit even at s zero.
  Hence Fourier inversion applies in the limit and gives exactly
  the desired pairing of the kernel. This is `Good.inverse_sample`.

See `Survey` for the high-frequency asymptotics.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Crossing.Scene

set_option autoImplicit false

@[expose] public section
noncomputable section

open Filter Topology MeasureTheory
open scoped Classical ContDiff
open scoped Accelerate FastAdditive

section Compact

set_option linter.unusedSectionVars false -- uniform finite dimensional setting for spaces

variable {I J E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasureSpace F]
  [Axes E I] [Fintype I] [Axes F J] [Fintype J]

/-- Weak with compact support (including on representatives). -/
structure WC (u : 𝒲 (E → ℝ)) : Prop where
  valid : Valid Set.univ u
  supp : ∃ K, IsCompact K ∧ ∀ [Tick], Function.support u ⊆ K

/-- The same with parameter `v ∈ U`, uniform support, and wavefront constraint `R`. -/
structure Pack (U : Set Plane) (u : 𝒲 (Plane × E → ℝ)) (R : Plane → E → E → Prop) :
    Prop where
  op : IsOpen U
  pw : PWOn (fun _ : Unit => u) U Set.univ
  supp : ∃ K, IsCompact K ∧ ∀ v ∈ U, ∀ [Tick], Function.support (fun x => u (v, x)) ⊆ K
  front : ∀ v ∈ U, ∀ x ξ, PWF (fun _ : Unit => u) v x ξ → R v x ξ

variable [FDReal E] [BorelSpace E] [IsAxesVolume E] [FDReal F] [BorelSpace F] [IsAxesVolume F]
  {K : Set E} {φ ψ : E → ℝ}

lemma match_test (hc : IsCompact K) (hφ : ContDiff ℝ ∞ φ) :
    ∃ ψ, Test Set.univ ψ ∧ ∀ x ∈ K, φ =ᶠ[𝓝 x] ψ := by
  obtain ⟨χ, hχ, e⟩ := exists_test_one (D := Set.univ) hc (by simp)
  exact ⟨_, hχ.mul_left (g := φ) fun _ _ => hφ.contDiffAt, fun x hx =>
    (e x hx).mono fun y hy => by simp [hy]⟩

lemma probe_supp {f : E → ℝ} (hf : Function.support f ⊆ K)
    (e : ∀ x ∈ K, φ x = ψ x) : probe f φ = probe f ψ := by
  unfold probe
  congr 1
  funext x
  by_cases h : f x = 0
  · simp [h]
  · rw [e x (hf h)]

lemma pair_supp {f : 𝒲 (E → ℝ)} (hf : ∀ [Tick], Function.support f ⊆ K)
    (e : ∀ x ∈ K, φ x = ψ x) : pair f φ = pair f ψ :=
  congrArg wlim (by funext; exact probe_supp hf e)

lemma pd_supp {f : E → ℝ} (hc : IsCompact K) (hf : Function.support f ⊆ K) (i : I) :
    Function.support (pd i f) ⊆ K := by
  intro x h
  by_contra hx
  apply h
  have : f =ᶠ[𝓝 x] fun _ => 0 :=
    (hc.isClosed.isOpen_compl.eventually_mem hx).mono fun y hy =>
      not_ne_iff.mp fun h => hy (hf h)
  rw [pd_congr i this, pd_const]

namespace WC

variable {u : 𝒲 (E → ℝ)} (hu : WC u)
include I hu

lemma integrable [Tick] (hφ : ContDiff ℝ ∞ φ) : Integrable (fun x => φ x * u x) := by
  obtain ⟨K, hc, s⟩ := hu.supp
  have c : ContDiff ℝ ∞ u := contDiff_iff_contDiffAt.mpr fun x => hu.valid.smooth x trivial
  have := IsAxesVolume.haar E
  exact (hφ.mul c).continuous.integrable_of_hasCompactSupport
    ((HasCompactSupport.of_support_subset_isCompact hc s).mul_left)

lemma add (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    pair u (fun x => φ x + ψ x) = pair u φ + pair u ψ := by
  obtain ⟨K, hc, s⟩ := hu.supp
  obtain ⟨φ', a, e⟩ := match_test hc hφ
  obtain ⟨ψ', b, f⟩ := match_test hc hψ
  rw [pair_supp @s (fun x hx => (e x hx).self_of_nhds),
    pair_supp @s (fun x hx => (f x hx).self_of_nhds),
    ← hu.valid.pair_linear.add a b]
  exact pair_supp @s fun x hx =>
    congrArg₂ (· + ·) (e x hx).self_of_nhds (f x hx).self_of_nhds

lemma mul (hφ : ContDiff ℝ ∞ φ) (r : ℝ) : pair u (fun x => r * φ x) = r * pair u φ := by
  obtain ⟨K, hc, s⟩ := hu.supp
  obtain ⟨φ', a, e⟩ := match_test hc hφ
  rw [pair_supp @s (fun x hx => (e x hx).self_of_nhds)]
  refine (pair_supp @s ?_).trans (hu.valid.pair_linear.smul a r)
  exact fun x hx => congrArg (r * ·) (e x hx).self_of_nhds

lemma sub (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    pair u (fun x => φ x - ψ x) = pair u φ - pair u ψ := by
  apply eq_sub_of_add_eq
  rw [← hu.add (hφ.sub hψ) hψ]
  simp

lemma ibp (i : I) (hφ : ContDiff ℝ ∞ φ) :
    pair (pd i u) φ = - pair u (pd i φ) := by
  obtain ⟨K, hc, s⟩ := hu.supp
  obtain ⟨φ', a, e⟩ := match_test hc hφ
  rw [pair_supp @s (fun x hx => pd_congr i (e x hx)), ← hu.valid.pair_pd i a]
  exact pair_supp (by intro; exact pd_supp hc s i)
    (K := K) fun x hx => (e x hx).self_of_nhds

end WC

lemma cut_supp {u : Plane × E → ℝ} {v : Plane}
    (s : ∀ᶠ v in 𝓝 v, Function.support (fun x => u (v, x)) ⊆ K)
    (l : List (Fin 2)) : Function.support (cut u l v) ⊆ K := by
  induction l generalizing v with
  | nil => exact s.self_of_nhds
  | cons i l ih =>
    intro x hx
    by_contra h
    apply hx
    have : (fun v => cut u l v x) =ᶠ[𝓝 v] fun _ => 0 :=
      s.eventually_nhds.mono fun w hw => not_ne_iff.mp fun g => h (ih hw g)
    exact (pd_congr _ this).trans (pd_const _ _)

variable {U : Set Plane} {u : 𝒲 (Plane × E → ℝ)} {R : Plane → E → E → Prop}
  {v : Plane}

namespace Pack

variable (hu : Pack U u R)
include hu

lemma cutWC (hv : v ∈ U) (l : List (Fin 2)) : WC (cut u l v) := by
  obtain ⟨K, hc, s⟩ := hu.supp
  exact ⟨hu.pw.cut () hv l, K, hc, fun [_] =>
    cut_supp ((hu.op.eventually_mem hv).mono fun v hv => s v hv) _⟩

lemma slice (hv : v ∈ U) : WC (fun x => u (v, x)) := hu.cutWC hv []

lemma smooth (hv : v ∈ U) (hφ : ContDiff ℝ ∞ φ) :
    CAt ⊤ (fun v => pair (fun x => u (v, x)) φ) v := by
  obtain ⟨K, hc, s⟩ := hu.supp
  obtain ⟨φ', a, e⟩ := match_test hc hφ
  apply ((hu.pw.pair_action hu.op isOpen_univ).uniform a).smooth () v hv |>.congr_of_eventuallyEq
  filter_upwards [hu.op.eventually_mem hv] with v hv
  exact pair_supp (@s v hv) fun x hx => (e x hx).self_of_nhds

lemma pds_pair (hv : v ∈ U) (hφ : ContDiff ℝ ∞ φ) (l : List (Fin 2)) :
    pds l (fun v => pair (fun x => u (v, x)) φ) v = pair (cut u l v) φ := by
  obtain ⟨K, hc, s⟩ := hu.supp
  obtain ⟨φ', a, e⟩ := match_test hc hφ
  refine (pds_congr _ ?_).trans ((hu.pw.pds_pair hu.op isOpen_univ () hv a l).trans ?_)
  · filter_upwards [hu.op.eventually_mem hv] with v hv
    exact pair_supp (@s v hv) fun x hx => (e x hx).self_of_nhds
  · apply pair_supp (K := K) _ fun x hx => (e x hx).self_of_nhds.symm
    intro
    exact cut_supp ((hu.op.eventually_mem hv).mono fun v hv => s v hv) _

lemma pdRight (i : I) : Pack U (fun z => pd i (fun x => u (z.1, x)) z.2) R := by
  obtain ⟨K, hc, s⟩ := hu.supp
  exact ⟨hu.op, fun v hv x _ => (hu.pw v hv x trivial).pd_snd i,
    ⟨K, hc, fun v hv => fun [_] => pd_supp hc (s v hv) i⟩,
    fun v hv x ξ h => hu.front v hv x ξ (h.of_pd_snd (hu.pw v hv x trivial))⟩

lemma mul {a : E → ℝ} (ha : ContDiff ℝ ∞ a) : Pack U (fun z => a z.2 * u z) R := by
  obtain ⟨K, hc, s⟩ := hu.supp
  have A (z : Plane × E) : ∀ᶠ z in 𝓝 z, CAt ⊤ (fun z => a z.2) z :=
    Eventually.of_forall fun _ => (ha.comp contDiff_snd).contDiffAt
  refine ⟨hu.op, fun v hv x _ => (hu.pw v hv x trivial).smul (A _), ⟨K, hc, ?_⟩, ?_⟩
  · intro v hv _ x hx
    exact s v hv (right_ne_zero_of_mul hx)
  · intro v hv x ξ h
    exact hu.front v hv x ξ (Front.of_smul h (hu.pw v hv x trivial) (A _))

lemma mono {U' : Set Plane} (o : IsOpen U') (sub : U' ⊆ U) : Pack U' u R := by
  obtain ⟨K, hc, s⟩ := hu.supp
  exact ⟨o, fun v hv => hu.pw v (sub hv), ⟨K, hc, fun v hv => @s v (sub hv)⟩,
    fun v hv => hu.front v (sub hv)⟩

lemma pull {R' : Plane → F → F → Prop} (f : Plane × F → E)
    (hf : COn ⊤ f (U ×ˢ Set.univ))
    (hc : ∀ K, IsCompact K → ∃ L, IsCompact L ∧ ∀ v ∈ U, ∀ x, f (v, x) ∈ K → x ∈ L)
    (hr : ∀ v ∈ U, ∀ x ξ, ξ ≠ 0 → R v (f (v, x)) ξ →
      ∀ η, Axes.tr (fderiv ℝ (fun y => f (v, y)) x) ξ = η → η ≠ 0 ∧ R' v x η) :
    Pack U (fun z => u (z.1, f z)) R' := by
  have H (v) (hv : v ∈ U) (x) : ∀ᶠ z in 𝓝 (v, x), CAt ⊤ f z := by
    filter_upwards [(hu.op.prod isOpen_univ).eventually_mem ⟨hv, trivial⟩] with z hz
    exact hf z hz
  have G (v : Plane) : ∀ᶠ z in 𝓝 v, CAt ⊤ id z :=
    Eventually.of_forall fun _ => contDiffAt_id
  have N (v) (hv : v ∈ U) (x ξ) (h : PWF (fun _ : Unit => u) v (f (v, x)) ξ) :=
    hr v hv x ξ h.1 (hu.front v hv _ _ h) _ rfl
  refine ⟨hu.op, ?_, ?_, ?_⟩
  · intro v hv x _
    exact PWAt.pull (hu.pw v hv _ trivial) (G v) (H v hv x)
      (fun ξ h => (N v hv x ξ h).1)
  · obtain ⟨K, c, s⟩ := hu.supp
    obtain ⟨L, d, t⟩ := hc K c
    refine ⟨L, d, ?_⟩
    intro v hv _ x hx
    exact t v hv x (s v hv hx)
  · intro v hv x η h
    obtain ⟨ξ, hξ, rfl⟩ := Front.of_pull h (hu.pw v hv _ trivial) (G v)
      (H v hv x) (fun ξ h => (N v hv x ξ h).1)
    exact (N v hv x ξ hξ).2

end Pack

lemma Pack.push {f : 𝒲 (Plane × E × F → ℝ)} {Q} (hf : Pack U f Q)
    (hr : ∀ v ∈ U, ∀ x y ξ, ξ ≠ 0 → Q v (x, y) (ξ, 0) → R v x ξ) :
    Pack U (fun z => ∫ y, f (z.1, z.2, y)) R := by
  obtain ⟨K, c, s⟩ := hf.supp
  have t (v) (hv : v ∈ U) (x) : ∀ᶠ z in 𝓝 (v, x),
      ∀ (_ : Unit) [Tick], ∀ y, f (z.1, z.2, y) ≠ 0 → y ∈ Prod.snd '' K := by
    filter_upwards [continuousAt_fst.eventually (hf.op.eventually_mem hv)] with z hz
    intro _ _ y hy
    exact ⟨(z.2, y), s _ hz hy, rfl⟩
  refine ⟨hf.op, ?_, ?_, ?_⟩
  · intro v hv x _
    exact pwAt_integral (fun _ _ => hf.pw v hv _ trivial) (c.image continuous_snd) (t v hv x)
  · refine ⟨_, c.image continuous_fst, ?_⟩
    intro v hv _ x hx
    by_contra h
    have e : ∀ y, f (v, x, y) = 0 := fun y =>
      not_ne_iff.mp fun hy => h ⟨(x, y), s v hv hy, rfl⟩
    apply hx
    simp [e]
  · intro v hv x ξ h
    obtain ⟨y, _, g⟩ := Front.of_integral h (fun _ _ => hf.pw v hv _ trivial)
      (c.image continuous_snd) (t v hv x)
    exact hr v hv _ _ _ h.1 (hf.front v hv _ _ g)

include I J in
lemma WC.fiber {f : 𝒲 (E × F → ℝ)} (hf : WC f) (hφ : ContDiff ℝ ∞ φ) :
    pair (fun x => ∫ y, f (x, y)) φ = pair f (fun z => φ z.1) := by
  apply congrArg wlim
  funext
  have := (Axes.volume_mp F).sigmaFinite
  have := (Axes.volume_mp E).sigmaFinite
  refine Eq.trans ?_ (integral_prod (μ := volume) (ν := volume)
    _ (hf.integrable (hφ.comp contDiff_fst))).symm
  simp [probe, integral_const_mul]

variable {f : 𝒲 (E → ℝ)} {g : E → ℝ}

include I in
lemma zero_off (hc : IsClosed K) (s : ∀ [Tick], Function.support f ⊆ K)
    {x} (h : WEq f g x) (hx : x ∉ K) : g x = 0 := by
  have H : WEq f (fun _ => 0) x := h.left.eq (by
    filter_upwards [hc.isOpen_compl.eventually_mem hx] with y hy
    intro
    by_contra e
    exact hy (s e))
  exact (h.symm.trans H).fixed

include I in
lemma WC.fixed (hf : WC f) (h : WEqOn f g Set.univ) :
    Test Set.univ g ∧ ∀ φ, ContDiff ℝ ∞ φ → pair f φ = probe g φ := by
  obtain ⟨K, c, s⟩ := hf.supp
  have t : Function.support g ⊆ K := fun x hx =>
    by_contra fun e => hx (zero_off c.isClosed @s (h x trivial) e)
  constructor
  · let : Tick := ⟨0⟩
    exact ⟨contDiff_iff_contDiffAt.mpr fun x => (h x trivial).right.smooth,
      .of_support_subset_isCompact c t, Set.subset_univ _⟩
  · intro φ hφ
    obtain ⟨φ', a, e⟩ := match_test c hφ
    have E' : ∀ x ∈ K, φ x = φ' x := fun x hx => (e x hx).self_of_nhds
    rw [probe_supp t E', pair_supp @s E', h.pair_eq a, pair_fixed]

lemma Pack.read (hu : Pack U u R) (hv : v ∈ U) {x} (hn : ∀ ξ, ¬ R v x ξ) :
    PWEq (fun _ : Unit => u) (fun _ => wread u) v x :=
  (hu.pw v hv x trivial).eq_wread fun ξ h => hn ξ (hu.front v hv x ξ h)

end Compact

abbrev Strip := ℝ × Plane

open ContinuousLinearEquiv in
def coord : (Strip × ℝ) ≃L[ℝ] Pt :=
  (prodAssoc ℝ ℝ Plane ℝ).trans
    (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      ((prodComm ℝ Plane ℝ).trans (X.consEquiv 2).toContinuousLinearEquiv)).trans
        (X.consEquiv 3).toContinuousLinearEquiv)

lemma coord_apply (z) : coord z = place z.1.1 z.2 z.1.2 := rfl

lemma coord_mp : MeasurePreserving coord :=
  (volume_cons 3).comp (((MeasurePreserving.id _).prod
    ((volume_cons 2).comp Measure.measurePreserving_swap)).comp volume_preserving_prodAssoc)

lemma coord_dot (x y) : Axes.dot (coord x) (coord y) = Axes.dot x y := by
  simp only [Axes.dot_prod, Axes.dot_real, Axes.dot_pi, coord_apply, place, X.dot_cons]
  ring

variable {ι : Type} [Fintype ι] (S : Scene ι)

def density : 𝒲 (Plane × Pt → ℝ) := fun z => S.w z ⬝ᵥ S.h z

def strip : 𝒲 (Plane × Strip → ℝ) := fun z => ∫ t, S.density (z.1, coord (z.2, t))

/-- Trace of the strip at `s = 0`, taken directly on representatives. -/
def kernel : 𝒲 (Plane × Plane → ℝ) := fun z => S.strip (z.1, 0, z.2)

variable {S}

lemma uniform_const {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I]
    (c : ℝ) (z : E) : UniformAt (fun _ : Unit => fun _ => c) z := by
  refine ⟨_, univ_mem, fun _ _ _ => contDiffAt_const, ?_⟩
  intro K hc _ w
  refine ⟨‖c‖, fun _ x _ => ?_⟩
  by_cases h : w = []
  · simp [h, pds_nil]
  · rw [pds_const_of_ne_nil w h, norm_zero]
    exact norm_nonneg _

def DensityFront (_ : Plane) (x ξ : Pt) := ξ 1 = 0 → x = ray (x 0) ∧ ξ 0 = 0

lemma Good.densityPack (h : S.Good) : Pack S.V S.density DensityFront := by
  obtain ⟨K, c, sub, s⟩ := h.h.supp
  have k : ∀ v ∈ S.V, ∀ [Tick], Function.support (fun x => S.density (v, x)) ⊆ K := by
    intro v hv _ x hx
    apply s v hv
    intro he
    apply hx
    simp [density, he]
  suffices ∀ v ∈ S.V, ∀ x, PWAt (fun _ : Unit => S.density) v x ∧
      ∀ ξ, PWF (fun _ : Unit => S.density) v x ξ → DensityFront v x ξ from
    ⟨h.Vopen, fun v hv x _ => (this v hv x).1, ⟨K, c, k⟩, fun v hv x => (this v hv x).2⟩
  intro v hv x
  by_cases hx : x ∈ K
  · let B := fun z => (Axes.dotL (Col ι)).flip (S.h z)
    have b : ∀ᶠ z in 𝓝 (v, x), CAt ⊤ B z := by
      filter_upwards [(h.Vopen.prod isOpen_univ).eventually_mem ⟨hv, trivial⟩] with z hz
      exact (Axes.dotL (Col ι)).flip.contDiff.comp_contDiffAt z (h.h.smooth z hz)
    have p := h.field v hv x (sub hx)
    have E : @density _ _ S = (fun [i : Tick] z => B z (S.w z)) := by
      funext _ z
      simp [B, Axes.dotL_apply, Axes.dot_pi, density]
    rw [E]
    exact ⟨p.op b, fun ξ hf he => h.front v hv x (sub hx) ξ he (hf.of_op p b)⟩
  · have e : ∀ᶠ z in 𝓝 (v, x), ∀ (_ : Unit) [Tick], 0 = S.density z := by
      filter_upwards [(h.Vopen.prod c.isClosed.isOpen_compl).eventually_mem ⟨hv, hx⟩] with z hz
      intro _ _
      exact (not_ne_iff.mp fun g => hz.2 (k z.1 hz.1 g)).symm
    refine ⟨PWAt.zero.congr e, fun ξ hf => False.elim ?_⟩
    exact (uniform_const 0 (v, x)).not_front ((front_congr PWAt.zero e).mpr hf)

lemma Good.coordPack (h : S.Good) :
    Pack S.V (fun z => S.density (z.1, coord z.2))
      (fun v x ξ => DensityFront v (coord x) (coord ξ)) := by
  apply h.densityPack.pull (fun z => coord z.2)
  · exact fun _ _ => (coord.contDiff.comp contDiff_snd).contDiffAt
  · exact fun K hc => ⟨_, hc.image coord.symm.continuous,
      fun v hv x hx => ⟨_, hx, coord.symm_apply_apply _⟩⟩
  · intro v hv x ξ hξ hf η he
    rw [coord.fderiv] at he
    have E : coord η = ξ := by
      apply Axes.dot_ext
      intro y
      obtain ⟨z, rfl⟩ := coord.surjective y
      rw [coord_dot, ← he, Axes.tr_dot]
      rfl
    subst ξ
    exact ⟨fun e => hξ (by rw [e, map_zero]), hf⟩

lemma Good.stripPack (h : S.Good) :
    Pack S.V S.strip (fun _ x ξ => x.2 = 0 ∧ ξ.1 = 0) := by
  apply h.coordPack.push
  intro v hv x t ξ hξ hf
  obtain ⟨e, b⟩ := hf rfl
  have : (x, t) = ((x.1, 0), 0) := coord.injective e
  exact ⟨congrArg (fun z => z.1.2) this, b⟩

lemma Good.kernelPack (h : S.Good) :
    Pack S.V S.kernel (fun _ x _ => x = 0) := by
  let i := ContinuousLinearMap.inr ℝ ℝ Plane
  apply h.stripPack.pull (fun z => i z.2)
  · exact fun _ _ => (i.contDiff.comp contDiff_snd).contDiffAt
  · exact fun K hc => ⟨_, hc.image continuous_snd, fun _ _ _ hx => ⟨_, hx, rfl⟩⟩
  · intro v hv x ξ hξ hf η he
    refine ⟨?_, hf.1⟩
    have : ξ.2 = η := by
      rw [i.fderiv] at he
      apply Axes.dot_ext
      intro y
      simp [← he, Axes.tr_dot, i, Axes.dot_prod]
    exact fun e => hξ (Prod.ext hf.2 (this.trans e))

open Real

structure Inverse (x : ℝ) (m : ℝ → ℝ) : Prop where
  ct : Continuous m
  int : Integrable m
  eq : x = (2 * π)⁻¹ * ∫ σ, m σ

lemma inverse {f : ℝ → ℝ} (hf : Test Set.univ f) :
    Inverse (f 0) (fun σ => probe f (fun s => cos (σ * s))) := by
  have h : ContDiff ℝ (Fintype.card Unit + 1 : ℕ) f :=
    hf.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have e : (fun σ => probe f (fun s => cos (σ * s))) = Axes.cft f 0 := by
    ext
    simp [Axes.cft, probe, Axes.dot_real]
  rw [e]
  have p := (Axes.inversion_cos h hf.compact).1 0
  exact ⟨p.1, p.2, by simpa using Axes.inversion_zero h hf.compact⟩

/-- After testing in the transverse plane against φ: recover the kernel by
Fourier inversion in s. Even with derivatives `l` in the parameter `v`. -/
lemma Good.inverse (h : S.Good) {φ : Plane → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (ψ : ℝ → Pt → ℝ) (e : ∀ σ x, ψ σ (coord x) = cos (σ * x.1.1) * φ x.1.2)
    (l : List (Fin 2)) :
    Inverse (pds l (fun v => pair (fun p => S.kernel (v, p)) φ) 0)
      (fun σ => pds l (fun v => pair (fun x => S.density (v, x)) (ψ σ)) 0) := by
  let f : 𝒲 (Plane × ℝ → ℝ) :=
    fun z => ∫ p, φ p * S.strip (z.1, z.2, p)
  have q := h.stripPack.mul (hφ.comp (contDiff_snd (E := ℝ)))
  have hf : Pack S.V f (fun _ _ _ => False) :=
    q.push fun _ _ _ _ _ hξ hf => hξ hf.2
  -- `wread` represents the pushed distribution (no wavefront),
  -- and we can differentiate that relation in the parameter.
  let g := cut (wread f) l 0
  have hg : WEqOn (cut f l 0) g Set.univ := fun s _ =>
    (hf.read h.V0 (fun _ => id)).cut () l
  obtain ⟨a, b⟩ := (hf.cutWC h.V0 l).fixed hg
  -- Key: g(0) already is the desired value (the same limit operation).
  change Inverse (g 0) _
  convert! Scene.inverse a using 1
  funext σ
  let c s := cos (σ * s)
  have hc : ContDiff ℝ ∞ c := (contDiff_const.mul contDiff_id).cos
  rw [← b c hc, ← hf.pds_pair h.V0 hc]
  apply pds_congr
  filter_upwards [h.Vopen.eventually_mem h.V0] with v hv
  symm
  -- Remaining: Fubini to collapse two pushforwards into one test.
  refine ((q.slice hv).fiber hc).trans ?_
  have a : ContDiff ℝ ∞ (fun z : Strip => c z.1 * φ z.2) :=
    (hc.comp contDiff_fst).mul (hφ.comp contDiff_snd)
  refine Eq.trans ?_ (((h.coordPack.slice hv).fiber a).trans ?_)
  · apply congrArg wlim
    funext
    simp [probe, strip, mul_assoc]
  · apply congrArg wlim
    funext
    unfold probe
    rw [← coord_mp.integral_comp coord.toHomeomorph.measurableEmbedding
      (fun x => ψ σ x • S.density (v, x))]
    simp [e, c]

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E I] [Fintype I]

def tone (ξ : E) (t : ℝ) (x : E) := cos (Axes.dot ξ x + t)

lemma smooth_tone (ξ : E) (t) : ContDiff ℝ ∞ (tone ξ t) := by
  unfold tone
  simp only [← Axes.dotL_apply]
  exact (((Axes.dotL E) ξ).contDiff.add contDiff_const).cos

def freq (ξ : Plane) (σ : ℝ) := coord ((σ, ξ), 0)

lemma freq_dot (ξ σ x) : Axes.dot (freq ξ σ) (coord x) = σ * x.1.1 + Axes.dot ξ x.1.2 := by
  simp [freq, coord_dot, Axes.dot_prod, Axes.dot_real]

variable (S)

/-- Kernel moment against transverse cos, as function of receiver angle. -/
def sample (ξ : Plane) (t : ℝ) (v : Plane) := pair (fun p => S.kernel (v, p)) (tone ξ t)

/-- Full moment against cos, also with longitudinal frequency σ. -/
def response (ξ : Plane) (t σ : ℝ) (v : Plane) :=
  pair (fun x => S.density (v, x)) (tone (freq ξ σ) t)

variable {S}

lemma Good.sample_smooth (h : S.Good) (ξ t) : CAt ⊤ (S.sample ξ t) 0 :=
  h.kernelPack.smooth h.V0 (smooth_tone ξ t)

lemma Good.inverse_sample (h : S.Good) (ξ t l) :
    Inverse (pds l (S.sample ξ t) 0) (fun σ =>
      2⁻¹ * (pds l (S.response ξ t σ) 0 + pds l (S.response ξ t (-σ)) 0)) := by
  let f σ := tone (freq ξ σ) t
  let ψ σ x := 2⁻¹ * (f σ x + f (-σ) x)
  have e : ∀ σ x, ψ σ (coord x) = cos (σ * x.1.1) * tone ξ t x.1.2 := by
    intro σ x
    simp only [ψ, f, tone, freq_dot, cos_add, sin_add, neg_mul, cos_neg, sin_neg]
    ring
  convert! h.inverse (smooth_tone ξ t) ψ e l using 1
  funext σ
  have a := smooth_tone (freq ξ σ) t
  have b := smooth_tone (freq ξ (-σ)) t
  have c : ContDiff ℝ ∞ (ψ σ) := contDiff_const.mul (a.add b)
  unfold response
  have p := h.densityPack
  rw [p.pds_pair h.V0 a, p.pds_pair h.V0 b, p.pds_pair h.V0 c]
  have q := p.cutWC h.V0 l
  rw [← q.add a b, ← q.mul (a.add b)]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Weak.Crossing.Scene
