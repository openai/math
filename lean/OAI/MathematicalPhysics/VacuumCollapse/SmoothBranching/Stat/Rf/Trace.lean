module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierSupport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeUltra
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Module

/-!
# Trace-test principle

A device in the Rf energy argument. Consider an additive test on E-valued functions of x
(e.g., symbols to which one or more quantization operations will be applied).
Want to estimate the test on `x ↦ f (z x) x`, for a smooth family f and bounded
parameter field z. We can reduce to estimating the test on

    x ↦ c(x) g(a,x)

for **constant** parameters a, where g is f or a parameter derivative
and c(x) is a (nicely controlled) `C²` function of z(x).

This is proved with no explicit integrals, via a partial Taylor path in one
variable at a time. The criterion on the test (`Probe`) is that it takes smooth
paths to differentiable paths with the expected derivative; additivity suffices
besides this (`Probe` actually includes additivity).
`family_bound` is the scalar reduction; `g_family_bound` does tests valued in a gauged space.
`g_family_change` is a version for estimating the effect of varying z, used to deduce
Lipschitz estimates for the symmetrizer. Towards application we include probes from
Fourier analysis on continuous functions and probes built entrywise on a finite box.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Trace

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped FilterAll Ultra.Grow

open Ultra Filter Set
open scoped ContDiff Topology

variable {X Y E F : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Path with continuous derivative; continuity joint in all variables. -/
structure Curve (f df : ℝ → X → E) : Prop where
  cont : Continuous (Function.uncurry f)
  dcont : Continuous (Function.uncurry df)
  hasDeriv (t : ℝ) (x : X) : HasDerivAt (fun s => f s x) (df t x) t

/-- An additive test respecting path differentiation. -/
structure Probe (p : (X → E) → F) : Prop where
  add (u v : X → E) : p (u + v) = p u + p v
  deriv {f df : ℝ → X → E} (h : Curve f df) (t : ℝ) :
    HasDerivAt (fun s => p (f s)) (p (df t)) t

namespace Curve
variable {f df : ℝ → X → E}

theorem precomp (h : Curve f df) {u : Y → X} (hu : Continuous u) :
    Curve (fun t y => f t (u y)) (fun t y => df t (u y)) :=
  let e := continuous_fst (X := ℝ) |>.prodMk (hu.comp continuous_snd)
  ⟨h.cont.comp e, h.dcont.comp e, fun t y => h.hasDeriv t (u y)⟩

theorem pointwise (h : Curve f df) (L : X → E →L[ℝ] F) (hL : Continuous L) :
    Curve (fun t x => L x (f t x)) (fun t x => L x (df t x)) :=
  ⟨(hL.comp continuous_snd).clm_apply h.cont,
   (hL.comp continuous_snd).clm_apply h.dcont,
   fun t x => (L x).hasFDerivAt.comp_hasDerivAt t (h.hasDeriv t x)⟩

theorem mul (h : Curve f df) {a : X → ℝ} (ha : Continuous a) :
    Curve (fun t x => a x • f t x) (fun t x => a x • df t x) :=
  ⟨(ha.comp continuous_snd).smul h.cont, (ha.comp continuous_snd).smul h.dcont,
    fun t x => (h.hasDeriv t x).const_smul (a x)⟩

end Curve

namespace Probe
variable {p q : (X → E) → F}

theorem plus (hp : Probe p) (hq : Probe q) : Probe (fun a => p a + q a) :=
  ⟨fun a b => by rw [hp.add, hq.add, add_add_add_comm],
    fun h t => (hp.deriv h t).add (hq.deriv h t)⟩

theorem sub (hp : Probe p) (hq : Probe q) : Probe (fun a => p a - q a) :=
  ⟨fun a b => by rw [hp.add, hq.add, add_sub_add_comm],
    fun h t => (hp.deriv h t).sub (hq.deriv h t)⟩

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem clm (hp : Probe p) (L : F →L[ℝ] G) : Probe (fun a => L (p a)) :=
  ⟨fun a b => by rw [hp.add, map_add],
    fun h t => L.hasFDerivAt.comp_hasDerivAt t (hp.deriv h t)⟩

theorem precomp (hp : Probe p) {u : X → Y} (hu : Continuous u) :
    Probe (fun f => p (fun x => f (u x))) :=
  ⟨fun a b => hp.add (fun x => a (u x)) (fun x => b (u x)), fun h => hp.deriv (h.precomp hu)⟩

theorem pointwise (hp : Probe p) (L : X → G →L[ℝ] E) (hL : Continuous L) :
    Probe (fun a => p (fun x => L x (a x))) := by
  refine ⟨?_, fun h => hp.deriv (h.pointwise L hL)⟩
  intro a b
  rw [← hp.add]
  exact congrArg p (funext fun _ => map_add _ _ _)

theorem sum {ι : Type} {P : ι → (X → E) → F} {s : Finset ι}
    (h : ∀ i ∈ s, Probe (P i)) : Probe (fun a => ∑ i ∈ s, P i a) := by
  refine ⟨fun a b => ?_, fun g t => ?_⟩
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => (h i hi).add a b
  · exact HasDerivAt.fun_sum fun i hi => (h i hi).deriv g t

end Probe

/-! ## Mean value transfer -/

theorem probe_mvt {b : Budget} {p : Hy ((X → E) → ℝ)} {f df : Hy (ℝ → X → E)}
    {r : Hy ℝ} {l u : ℝ} (hlu : l < u) (hp : Ev (Probe p)) (hf : Ev (Curve f df))
    (h : ∀ t : Hy ℝ, Ev (t ∈ Icc l u) → p (df t) ≲[b] r) :
    p (f u) - p (f l) ≲[b] r := by
  have aux : Ev (∃ t ∈ Icc l u, p (f u) - p (f l) = p (df t) * (u-l)) := by
    filter_upwards [hp, hf] with _i hp hf
    have der := hp.deriv hf
    obtain ⟨t, ht, e⟩ := exists_hasDerivAt_eq_slope (fun t => p (f t)) (fun t => p (df t)) hlu
      (fun x _ => (der x).continuousAt.continuousWithinAt) (fun x _ => der x)
    exact ⟨t, Ioo_subset_Icc_self ht, ((eq_div_iff (sub_ne_zero.mpr hlu.ne')).mp e).symm⟩
  obtain ⟨t, ht⟩ := ev_exists.mp aux
  obtain ⟨ht', e⟩ := ev_and.mp ht
  ugrow [h t ht', e]

/-! ## Partial Taylor path -/

private theorem glue {f : ℝ → E} {x u : ℝ} {d : E}
    (hl : x ≤ u → HasDerivWithinAt f d (Iic u) x)
    (hr : u ≤ x → HasDerivWithinAt f d (Ici u) x) : HasDerivAt f d x := by
  rcases lt_trichotomy x u with h | h | h
  · exact (hl h.le).hasDerivAt (Iic_mem_nhds h)
  · exact ((hl h.le).union (hr h.ge)).hasDerivAt (by rw [Iic_union_Ici]; exact univ_mem)
  · exact (hr h.le).hasDerivAt (Ici_mem_nhds h)

private theorem truncPow (x : ℝ) (n : ℕ) (hn : 2 ≤ n) :
    HasDerivAt (fun x => max x 0 ^ n) (n * max x 0 ^ (n-1)) x := by
  apply glue (u := 0)
  · intro h
    rw [max_eq_right h, zero_pow (by omega : n - 1 ≠ 0), mul_zero]
    exact (hasDerivWithinAt_const x _ (0 ^ n : ℝ)).congr
      (fun _ g => congrArg _ (max_eq_right g)) (congrArg _ (max_eq_right h))
  · intro h
    rw [max_eq_left h]
    exact (hasDerivAt_pow n x).hasDerivWithinAt.congr
      (fun _ g => congrArg _ (max_eq_left g)) (congrArg _ (max_eq_left h))

def trunc (x : ℝ) := max x 0 ^ 3 / 6

theorem contDiff_trunc : ContDiff ℝ 2 trunc := by
  have hf (x) := truncPow x 2 le_rfl
  have sq : ContDiff ℝ 1 (fun x : ℝ => max x 0 ^ 2) := by
    refine contDiff_one_iff_deriv.mpr ⟨fun x => (hf x).differentiableAt, ?_⟩
    rw [funext fun x => (hf x).deriv]
    exact continuous_const.mul ((continuous_id.max continuous_const).pow _)
  refine ContDiff.div_const ?_ 6
  have hg (x) := truncPow x 3 (by decide)
  refine (contDiff_succ_iff_deriv (n := 1)).mpr
    ⟨fun x => (hg x).differentiableAt, fun h => False.elim ((by decide : (1:ℕ∞ω) ≠ ω) h), ?_⟩
  · rw [funext fun x => (hg x).deriv]
    exact contDiff_const.mul sq

/-- Partial Taylor path: Taylor evaluate at u from `min t u`. -/
def path (f g h k : ℝ → X → E) (u : X → ℝ) (t : ℝ) (x : X) : E :=
  let s := min t (u x)
  let d := u x - s
  f s x + d • g s x + (d^2 / 2) • h s x + (d^3 / 6) • k s x

omit [TopologicalSpace X] in
theorem path_right (f g h k : ℝ → X → E) (u : X → ℝ)
    {t : ℝ} (x : X) (ht : u x ≤ t) : path f g h k u t x = f (u x) x := by
  simp [path, min_eq_right ht]

theorem path_curve {f g h k l : ℝ → X → E}
    (h₀ : Curve f g) (h₁ : Curve g h) (h₂ : Curve h k) (h₃ : Curve k l)
    {u : X → ℝ} (hu : Continuous u) :
    Curve (path f g h k u) (fun t x => trunc (u x - t) • l t x) where
  cont :=
    let hs : Continuous (fun p : ℝ × X => min p.1 (u p.2)) :=
      continuous_fst.min (hu.comp continuous_snd)
    let hd := (hu.comp continuous_snd).sub hs
    let ha := hs.prodMk continuous_snd
    (((h₀.cont.comp ha).add (hd.smul (h₀.dcont.comp ha))).add
      (((hd.pow _).div_const _).smul (h₁.dcont.comp ha))).add
      (((hd.pow _).div_const _).smul (h₂.dcont.comp ha))
  dcont :=
    (contDiff_trunc.continuous.comp ((hu.comp continuous_snd).sub continuous_fst)).smul
      h₃.dcont
  hasDeriv t x := by
    apply glue (u := u x)
    · intro ht
      let p (s : ℝ) := f s x + (u x - s) • g s x +
        ((u x - s)^2 / 2) • h s x + ((u x - s)^3 / 6) • k s x
      have eq (s) (hs : s ≤ u x) : path f g h k u s x = p s := by
        simp only [path, min_eq_left hs, p]
      suffices q : HasDerivAt p (trunc (u x - t) • l t x) t from
        q.hasDerivWithinAt.congr eq (eq t ht)
      rw [trunc, max_eq_left (sub_nonneg.mpr ht)]
      have du : HasDerivAt (fun s => u x - s) (-1) t := (hasDerivAt_id' t).const_sub _
      have dp := (((h₀.hasDeriv t x).add (du.smul (h₁.hasDeriv t x))).add
        (((du.pow 2).div_const 2).smul (h₂.hasDeriv t x))).add
        (((du.pow 3).div_const 6).smul (h₃.hasDeriv t x))
      convert! dp using 1
      norm_num only [Pi.pow_apply, Nat.reduceSub, Nat.cast_ofNat]
      module
    · intro ht
      rw [trunc, max_eq_right (sub_nonpos.mpr ht), zero_pow (by decide), zero_div, zero_smul]
      exact (hasDerivWithinAt_const t _ (f (u x) x)).congr
        (fun _ hs => path_right _ _ _ _ _ _ hs) (path_right _ _ _ _ _ _ ht)

theorem Probe.weight {p : (X → E) → F} (hp : Probe p)
    {c : X → ℝ} (hc : Continuous c) :
    Probe (fun v => p (fun x => c x • v x)) :=
  ⟨fun a b => by simp only [Pi.add_apply, smul_add]; exact hp.add (fun x => _ • a x) _,
    fun h => hp.deriv (h.mul hc)⟩

/-! ## Peeling one variable -/

variable {b : Budget} {r : Hy ℝ} {p : Hy ((X → E) → ℝ)}

theorem pbound_add (hp : Ev (Probe p)) {v w : Hy (X → E)}
    (hv : p v ≲[b] r) (hw : p w ≲[b] r) : p (v + w) ≲[b] r := by
  have h : Ev (p (v + w) = p v + p w) := hp.mono fun h => h.add ..
  ugrow [h, hv, hw]

theorem peel
    {f g h k l : Hy (ℝ → X → E)} {u : Hy (X → ℝ)} (hp : Ev (Probe p))
    (hu : Ev (Continuous u)) (hu' : Ev (∀ x, u x ∈ Icc (-1) 1))
    (h₀ : Ev (Curve f g)) (h₁ : Ev (Curve g h))
    (h₂ : Ev (Curve h k)) (h₃ : Ev (Curve k l))
    (pf : p (f (-1)) ≲[b] r)
    (pg : p (fun x => (u x - -1) • g (-1) x) ≲[b] r)
    (ph : p (fun x => ((u x - -1)^2 / 2) • h (-1) x) ≲[b] r)
    (pk : p (fun x => ((u x - -1)^3 / 6) • k (-1) x) ≲[b] r)
    (pl : ∀ t : Hy ℝ, Ev (t ∈ Icc (-1) 1) → p (fun x => trunc (u x - t) • l t x) ≲[b] r) :
    p (fun x => f (u x) x) ≲[b] r := by
  let F : Hy (ℝ → X → E) := path f g h k u
  have hF : Ev (Curve F (fun t x => trunc (u x - t) • l t x)) :=
    filter_all _i => path_curve ¡h₀ ¡h₁ ¡h₂ ¡h₃ ¡hu
  have d := probe_mvt (by norm_num : (-1:ℝ) < 1) hp hF pl
  have e : Ev (p (fun x => f (u x) x) = p (F 1)) :=
    hu'.mono fun g => congrArg _ (funext fun x => (path_right _ _ _ _ _ _ (g x).2).symm)
  have e' : Ev (p (F (-1)) = p (f (-1) +
      (fun x => (u x - -1) • g (-1) x) +
      (fun x => ((u x - -1)^2 / 2) • h (-1) x) +
      (fun x => ((u x - -1)^3 / 6) • k (-1) x))) :=
    hu'.mono fun hu => congrArg _ (funext fun x => by
      simp only [F, path, min_eq_left (hu x).1, Pi.add_apply])
  have left := pbound_add hp (pbound_add hp (pbound_add hp pf pg) ph) pk
  ugrow [e, e', d, left]

/-! ## Families -/

variable {ι : Type} [DecidableEq ι]

def ParamDer (i : ι) (f g : (ι → ℝ) → X → E) : Prop :=
  ∀ (z : ι → ℝ) (x : X) (s : ℝ),
    HasDerivAt (fun t => f (Function.update z i t) x) (g (Function.update z i s) x) s

/-- An external class of parameter families, closed under differentiation. -/
structure Families (ok : Hy ((ι → ℝ) → X → E) → Prop) : Prop where
  cont {f : Hy ((ι → ℝ) → X → E)} : ok f → Ev (Continuous (Function.uncurry f))
  part {f : Hy ((ι → ℝ) → X → E)} (i : ι) :
    ok f → ∃ g : Hy ((ι → ℝ) → X → E), ok g ∧ Ev (ParamDer i f g)

omit [DecidableEq ι] in
def InBox (a : ι → ℝ) : Prop := ∀ i, a i ∈ Icc (-1) 1

theorem InBox.update {a : ι → ℝ} (ha : InBox a) (i : ι) {t : ℝ} (ht : t ∈ Icc (-1) 1) :
    InBox (Function.update a i t) := by
  intro j
  by_cases e : j = i
  · subst j; rw [Function.update_self]; exact ht
  · rw [Function.update_of_ne e]; exact ha _

omit [DecidableEq ι] in
/-- Admissible scalar prefactors. They may be rough, but are assumed interface-stable
under multiplication by standard `C²` functions of single coordinates minus constants. -/
structure Prefactors (z : Hy (X → ι → ℝ)) (good : Hy (X → ℝ) → Prop) : Prop where
  cont {c : Hy (X → ℝ)} : good c → Ev (Continuous c)
  mul (i : ι) {u : ℝ → ℝ} {t : Hy ℝ} {c : Hy (X → ℝ)} :
    ContDiff ℝ 2 u → Ev (t ∈ Icc (-1) 1) → good c → good (fun x => c x * u (z x i - t))

/-- Trace just coordinates in S, with other parameters fixed to a. -/
def mix (S : Finset ι) (z a : ι → ℝ) : ι → ℝ := fun i => if i ∈ S then z i else a i

theorem mix_empty (z a : ι → ℝ) : mix ∅ z a = a := by funext i; simp [mix]
theorem mix_univ [Fintype ι] (z a : ι → ℝ) : mix Finset.univ z a = z := by funext i; simp [mix]

theorem mix_update {S : Finset ι} {i : ι} (hi : i ∉ S) (z a : ι → ℝ) (t : ℝ) :
    mix S z (Function.update a i t) = Function.update (mix S z a) i t := by
  funext j
  by_cases e : j = i
  · subst j; simp [mix, hi]
  · simp [mix, Function.update_of_ne e]

theorem mix_insert (S : Finset ι) (i : ι) (z a : ι → ℝ) :
    mix S z (Function.update a i (z i)) = mix (insert i S) z a := by
  funext j
  by_cases e : j = i
  · subst j; simp [mix]
  · simp [mix, e]

theorem continuous_mix (S : Finset ι) {z a : X → ι → ℝ}
    (hz : Continuous z) (ha : Continuous a) :
    Continuous (fun x => mix S (z x) (a x)) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ S
  · simp only [mix, ite_eq_left hi]
    exact (continuous_apply i).comp hz
  · simp only [mix, ite_eq_right hi]
    exact (continuous_apply i).comp ha

def row (S : Finset ι) (i : ι) (z : X → ι → ℝ) (a : ι → ℝ)
    (f : (ι → ℝ) → X → E) : ℝ → X → E :=
  fun t x => f (mix S (z x) (Function.update a i t)) x

theorem curve_row {S : Finset ι} {i : ι} (hi : i ∉ S)
    {z : X → ι → ℝ} (hz : Continuous z) (a : ι → ℝ)
    {f g : (ι → ℝ) → X → E}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hd : ParamDer i f g) :
    Curve (row S i z a f) (row S i z a g) := by
  have h : Continuous (fun tx : ℝ × X => (mix S (z tx.2) (Function.update a i tx.1), tx.2)) :=
    (continuous_mix _ (hz.comp continuous_snd)
      (continuous_const.update i continuous_fst)).prodMk continuous_snd
  refine ⟨hf.comp h, hg.comp h, fun t x => ?_⟩
  simp only [row, mix_update hi]
  exact hd _ x _

variable {ok : Hy ((ι → ℝ) → X → E) → Prop} {good : Hy (X → ℝ) → Prop}
  {z : Hy (X → ι → ℝ)}

def Tested (b : Budget) (p : Hy ((X → E) → ℝ)) (ok : Hy ((ι → ℝ) → X → E) → Prop)
    (good : Hy (X → ℝ) → Prop) (r : Hy ℝ) : Prop :=
  ∀ f : Hy ((ι → ℝ) → X → E), ok f → ∀ c : Hy (X → ℝ), good c →
    ∀ a : Hy (ι → ℝ), Ev (InBox a) → p (fun x => c x • f a x) ≲[b] r

theorem mix_bound (hfam : Families ok) (hp : Ev (Probe p))
    (hz : Ev (Continuous z)) (hz' : Ev (∀ x, InBox (z x)))
    (hgood : Prefactors z good) (test : Tested b p ok good r) (S : Finset ι) :
    ∀ f : Hy ((ι → ℝ) → X → E), ok f → ∀ c : Hy (X → ℝ), good c →
    ∀ a : Hy (ι → ℝ), Ev (InBox a) → p (fun x => c x • f (mix S (z x) a) x) ≲[b] r := by
  induction S using Finset.induction_on with
  | empty =>
    intro f hf c hc a ha
    simpa only [mix_empty] using test f hf c hc a ha
  | @insert i S hi ih =>
    intro f hf c hc a ha
    let q : Hy ((X → E) → ℝ) := fun v => p (fun x => c x • v x)
    have hq : Ev (Probe q) := filter_all _j => (¡hp).weight ¡(hgood.cont hc)
    have curve {f g : Hy ((ι → ℝ) → X → E)} (hf : ok f) (hg : ok g)
        (hd : Ev (ParamDer i f g)) :
        Ev (Curve (row S i z a f) (row S i z a g)) :=
      filter_all _j => curve_row hi ¡hz a ¡(hfam.cont hf) ¡(hfam.cont hg) ¡hd
    obtain ⟨g, hg, d₀⟩ := hfam.part i hf
    obtain ⟨h, hh, d₁⟩ := hfam.part i hg
    obtain ⟨k, hk, d₂⟩ := hfam.part i hh
    obtain ⟨l, hl, d₃⟩ := hfam.part i hk
    have ha' {t : Hy ℝ} (ht : Ev (t ∈ Icc (-1) 1)) : Ev (InBox (Function.update a i t)) :=
      filter_all _j => (¡ha).update i ¡ht
    have step {f : Hy ((ι → ℝ) → X → E)} (hf : ok f)
        {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
        {t : Hy ℝ} (ht : Ev (t ∈ Icc (-1) 1)) :
        q (fun x => u (z x i - t) • row S i z a f t x) ≲[b] r := by
      simp only [q, ← mul_smul]
      exact ih f hf _ (hgood.mul i hu ht hc) _ (ha' ht)
    have left : Ev ((-1:ℝ) ∈ Icc (-1) 1) := .of_forall (by intro; constructor <;> norm_num)
    have := peel (u := fun x => z x i) hq
      (hz.mono fun g => (continuous_apply i).comp g) (hz'.mono fun g x => g x i)
      (curve hf hg d₀) (curve hg hh d₁) (curve hh hk d₂) (curve hk hl d₃)
      (ih f hf c hc _ (ha' left))
      (step hg contDiff_id left)
      (step hh ((contDiff_id.pow 2).div_const 2) left)
      (step hk ((contDiff_id.pow 3).div_const 6) left)
      (fun _ => step hl contDiff_trunc)
    simpa only [q, row, mix_insert] using this

theorem family_bound [Fintype ι] (hfam : Families ok) (hp : Ev (Probe p))
    (hz : Ev (Continuous z)) (hz' : Ev (∀ x, InBox (z x)))
    (hgood : Prefactors z good) (test : Tested b p ok good r)
    {f : Hy ((ι → ℝ) → X → E)} (hf : ok f) {c : Hy (X → ℝ)} (hc : good c) :
    p (fun x => c x • f (z x) x) ≲[b] r := by
  have := mix_bound hfam hp hz hz' hgood test Finset.univ f hf c hc 0
    (.of_forall fun _ => ⟨(neg_nonpos.mpr zero_le_one), zero_le_one⟩)
  simpa only [mix_univ] using this

/-! ## Comparing traces

Vary one parameter coordinate at a time. Estimate the change in the probe
by means of a derivative with that increment as a prefactor.
-/

variable {w : Hy (X → ι → ℝ)}

omit [DecidableEq ι] in
def tween (z w : ι → ℝ) (t : ℝ) : ι → ℝ :=
  fun i => z i + t * (w i - z i)

omit [DecidableEq ι] in
theorem InBox.tween {z w : ι → ℝ} (hz : InBox z) (hw : InBox w)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : InBox (tween z w t) := by
  intro i
  rw [Trace.tween, show z i + t * (w i - z i) = (1-t) • z i + t • w i by
    simp only [smul_eq_mul]; ring]
  exact convex_Icc _ _ (hz i) (hw i) (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

def step (S : Finset ι) (i : ι) (z w : ι → ℝ) (t : ℝ) : ι → ℝ :=
  Function.update (mix S w z) i (tween z w t i)

theorem InBox.step {z w : ι → ℝ} (hz : InBox z) (hw : InBox w)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (S : Finset ι) (i : ι) :
    InBox (step S i z w t) := by
  exact InBox.update (fun j => by rw [mix]; split; exact hw _; exact hz _) i
    (hz.tween hw ht i)

theorem step_zero {S : Finset ι} {i : ι} (hi : i ∉ S) (z w : ι → ℝ) :
    step S i z w 0 = mix S w z := by
  funext j
  by_cases e : j = i
  · subst j; simp [step, tween, mix, hi]
  · simp [step, e]

theorem step_one (S : Finset ι) (i : ι) (z w : ι → ℝ) :
    step S i z w 1 = mix (insert i S) w z := by
  funext j
  by_cases e : j = i
  · subst j; simp [step, tween, mix]
  · simp [step, e, mix]

theorem continuous_step {z w : X → ι → ℝ} (hz : Continuous z) (hw : Continuous w)
    {t : X → ℝ} (ht : Continuous t) (S : Finset ι) (i : ι) :
    Continuous (fun x => step S i (z x) (w x) (t x)) :=
  let zi := (continuous_apply i).comp hz
  let wi := (continuous_apply i).comp hw
  (continuous_mix S hw hz).update i (zi.add (ht.mul (wi.sub zi)))

theorem step_curve {z w : X → ι → ℝ} (hz : Continuous z) (hw : Continuous w)
    {f g : (ι → ℝ) → X → E}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    {i : ι} (hd : ParamDer i f g) (S : Finset ι) :
    Curve (fun t x => f (step S i (z x) (w x) t) x)
      (fun t x => (w x i - z x i) • g (step S i (z x) (w x) t) x) := by
  have hs := (continuous_step (hz.comp continuous_snd) (hw.comp continuous_snd)
    continuous_fst S i).prodMk continuous_snd
  have hc := (((continuous_apply i).comp hw).sub ((continuous_apply i).comp hz))
  refine ⟨hf.comp hs, (hc.comp continuous_snd).smul (hg.comp hs), fun t x => ?_⟩
  have ht : HasDerivAt (fun t => tween (z x) (w x) t i) (w x i - z x i) t := by
    simpa only [one_mul, tween] using
      ((hasDerivAt_id' t).mul_const (w x i - z x i)).const_add (z x i)
  exact (hd _ x _).scomp t ht

theorem prefactors_step
    (hgood : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 1) →
      Prefactors (fun x => tween (z x) (w x) t) good)
    (S : Finset ι) (i : ι) {t : Hy ℝ} (ht : Ev (t ∈ Icc 0 1)) :
    Prefactors (fun x => step S i (z x) (w x) t) good := by
  refine ⟨(hgood _ ht).cont, fun j _ _ _ hu ha hc => ?_⟩
  by_cases e : j = i
  · subst j; simp only [step, Function.update_self]
    exact (hgood _ ht).mul _ hu ha hc
  simp only [step, Function.update_of_ne e, mix]
  by_cases hj : j ∈ S
  · simpa [hj, tween] using (hgood 1 (.of_forall ⟨zero_le_one, le_rfl⟩)).mul j hu ha hc
  · simpa [hj, tween] using (hgood 0 (.of_forall ⟨le_rfl, zero_le_one⟩)).mul j hu ha hc

private theorem bd_triangle {x y z : Hy ℝ} (h : x - y ≲[b] r) (h' : y - z ≲[b] r) :
    x - z ≲[b] r := by
  have e : Ev (x-y+(y-z)=x-z) := .of_forall (sub_add_sub_cancel ..)
  ugrow [h, h', e]

theorem family_change [Fintype ι] (hfam : Families ok) (hp : Ev (Probe p))
    (hz : Ev (Continuous z)) (hz' : Ev (∀ x, InBox (z x)))
    (hw : Ev (Continuous w)) (hw' : Ev (∀ x, InBox (w x)))
    (hgood : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 1) →
      Prefactors (fun x => tween (z x) (w x) t) good)
    (test : Tested b p ok good r)
    {f : Hy ((ι → ℝ) → X → E)} (hf : ok f)
    (delta : ∀ i, good (fun x => w x i - z x i)) :
    p (fun x => f (w x) x) - p (fun x => f (z x) x) ≲[b] r := by
  suffices ∀ S : Finset ι,
      p (fun x => f (mix S (w x) (z x)) x) - p (fun x => f (z x) x) ≲[b] r by
    simpa only [mix_univ] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [mix_empty, sub_self]; ugrow []
  | @insert i S hi ih =>
    obtain ⟨g, hg, d⟩ := hfam.part i hf
    have curve : Ev (Curve (fun t x => f (step S i (z x) (w x) t) x)
        (fun t x => (w x i - z x i) • g (step S i (z x) (w x) t) x)) :=
      filter_all _j => step_curve ¡hz ¡hw ¡(hfam.cont hf) ¡(hfam.cont hg) ¡d S
    have diff := probe_mvt zero_lt_one hp curve fun t ht =>
      family_bound hfam hp
        (filter_all _j => continuous_step ¡hz ¡hw continuous_const S i)
        (filter_all _j => fun x => InBox.step ((¡hz') x) ((¡hw') x) ¡ht S i)
        (prefactors_step hgood S i ht) test hg (delta i)
    simp only [step_zero hi, step_one] at diff
    exact bd_triangle diff ih

/-! ## Gauge lifting -/

variable {V : Type} [AddCommGroup V] [Module ℝ V]

def Polar (g : Gauge V) (L : V →ₗ[ℝ] ℝ) : Prop :=
  ∀ x r, g x r → |L x| ≤ r

theorem of_polar {g : Gauge V} (hg : g.Valid) {x : V} {r : ℝ}
    (h : ∀ L, Polar g L → |L x| ≤ r) : g x r := by
  have hx : g.mem x := by
    by_contra hx
    have ne : hg.dom.mkQ x ≠ 0 := mt (Submodule.Quotient.mk_eq_zero _).mp hx
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℝ ne
    let L := (r+1) • (l ∘ₗ hg.dom.mkQ)
    have hp : Polar g L := by
      intro y s hy
      change |(r+1) * l (hg.dom.mkQ y)| ≤ s
      rw [show hg.dom.mkQ y = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ⟨_, hy⟩,
        map_zero, mul_zero, abs_zero]
      exact hg.nonneg hy
    have e : (r+1) * l (hg.dom.mkQ x) ≤ r := (le_abs_self _).trans (h L hp)
    rw [hl, mul_one] at e
    exact (lt_add_one r).not_ge e
  obtain ⟨l, hl, he⟩ := exists_dual_vector'' ℝ (E := hg.Space) (⟨x, hx⟩ : hg.Space)
  obtain ⟨L, e⟩ := LinearMap.exists_extend (p := hg.dom) l.toLinearMap
  have eq (y : hg.Space) : L y.val = l y := LinearMap.congr_fun e y
  have hp : Polar g L := by
    intro y s hy
    let y' : hg.Space := ⟨y, _, hy⟩
    change |L y'.val| ≤ s
    rw [eq, ← Real.norm_eq_abs]
    exact (l.le_of_opNorm_le hl y').trans (by rw [one_mul]; exact hg.norm_le hy)
  exact hg.ball_iff.mpr ⟨hx, calc
    _ = L x := ((eq ⟨x, hx⟩).trans he).symm
    _ ≤ _ := (le_abs_self _).trans (h L hp)⟩

theorem g_polar {g : Hy (Gauge V)} (hg : EvValid g) {x : Hy V} :
    x ≲g[b, g] r ↔ ∀ L : Hy (V →ₗ[ℝ] ℝ), Ev (Polar g L) → L x ≲[b] r := by
  constructor
  · rintro ⟨s, hs, hr⟩ L hL
    have e : Ev (|L x| ≤ s) := filter_all _i => (¡hL) _ _ ¡hs
    ugrow [e, hr]
  · intro h
    obtain ⟨C, hC, hCpos, hc⟩ := b.uniform (Polar g) (fun L => L x) (fun _ => r) h
    have bd : C * |r| ≲[b] r := by ugrow [hC, hCpos]
    exact ⟨C*|r|, filter_all _i => of_polar ¡hg ¡hc, bd⟩

/-- Taking curves to curves in a weak algebraic sense. For fixed-box operators
this can be verified on their matrix entries. -/
def WeakProbe (P : (X → E) → V) : Prop :=
  ∀ L : V →ₗ[ℝ] ℝ, Probe (fun a => L (P a))

variable {P : Hy ((X → E) → V)} {g : Hy (Gauge V)}

def GTested (b : Budget) (g : Hy (Gauge V)) (P : Hy ((X → E) → V))
    (ok : Hy ((ι → ℝ) → X → E) → Prop) (good : Hy (X → ℝ) → Prop) (r : Hy ℝ) : Prop :=
  ∀ f : Hy ((ι → ℝ) → X → E), ok f → ∀ c : Hy (X → ℝ), good c →
    ∀ a : Hy (ι → ℝ), Ev (InBox a) → P (fun x => c x • f a x) ≲g[b, g] r

omit [DecidableEq ι] [TopologicalSpace X] in
theorem GTested.test (hg : EvValid g) (test : GTested b g P ok good r)
    {L : Hy (V →ₗ[ℝ] ℝ)} (hL : Ev (Polar g L)) :
    Tested b (fun a => L (P a)) ok good r :=
  fun f hf c hc a ha => (g_polar hg).mp (test f hf c hc a ha) L hL

theorem g_family_bound [Fintype ι] (hfam : Families ok)
    (hg : EvValid g) (hP : Ev (WeakProbe P))
    (hz : Ev (Continuous z)) (hz' : Ev (∀ x, InBox (z x)))
    (hgood : Prefactors z good) (test : GTested b g P ok good r)
    {f : Hy ((ι → ℝ) → X → E)} (hf : ok f) {c : Hy (X → ℝ)} (hc : good c) :
    P (fun x => c x • f (z x) x) ≲g[b, g] r :=
  (g_polar hg).mpr fun L hL =>
    family_bound hfam (hP.mono fun h => h L) hz hz' hgood (test.test hg hL) hf hc

theorem g_family_change [Fintype ι] (hfam : Families ok)
    (hg : EvValid g) (hP : Ev (WeakProbe P))
    (hz : Ev (Continuous z)) (hz' : Ev (∀ x, InBox (z x)))
    (hw : Ev (Continuous w)) (hw' : Ev (∀ x, InBox (w x)))
    (hgood : ∀ t : Hy ℝ, Ev (t ∈ Icc 0 1) →
      Prefactors (fun x => tween (z x) (w x) t) good)
    (test : GTested b g P ok good r)
    {f : Hy ((ι → ℝ) → X → E)} (hf : ok f)
    (delta : ∀ i, good (fun x => w x i - z x i)) :
    P (fun x => f (w x) x) - P (fun x => f (z x) x) ≲g[b, g] r := by
  refine (g_polar hg).mpr fun L hL => ?_
  simp only [map_sub]
  exact family_change hfam (hP.mono fun h => h L) hz hz' hw hw' hgood
    (test.test hg hL) hf delta

/-! ## Building probes -/

namespace WeakProbe

variable {W : Type} [AddCommGroup W] [Module ℝ W]
variable {p q : (X → E) → V}

theorem congr (hp : WeakProbe p) (he : ∀ a, p a = q a) : WeakProbe q :=
  (funext he : p = q) ▸ hp

theorem plus (hp : WeakProbe p) (hq : WeakProbe q) : WeakProbe (fun a => p a + q a) := by
  intro L
  simp only [map_add]
  exact (hp L).plus (hq L)

theorem sub (hp : WeakProbe p) (hq : WeakProbe q) : WeakProbe (fun a => p a - q a) := by
  intro L
  simp only [map_sub]
  exact (hp L).sub (hq L)

theorem linear (hp : WeakProbe p) (A : V →ₗ[ℝ] W) :
    WeakProbe (fun a => A (p a)) := fun L => hp (L ∘ₗ A)

theorem linear_of (hp : WeakProbe p) (A : V → W) (ha : ∀ x y, A (x+y) = A x + A y)
    (hs : ∀ (c : ℝ) x, A (c • x) = c • A x) :
    WeakProbe (fun a => A (p a)) :=
  hp.linear { toFun := A, map_add' := ha, map_smul' := hs }

theorem precomp (hp : WeakProbe p) {u : X → Y} (hu : Continuous u) :
    WeakProbe (fun f => p (fun x => f (u x))) :=
  fun L => (hp L).precomp hu

theorem pointwise (hp : WeakProbe p) (A : X → F →L[ℝ] E) (hA : Continuous A) :
    WeakProbe (fun f => p (fun x => A x (f x))) :=
  fun L => (hp L).pointwise A hA

theorem sum {J : Type} {P : J → (X → E) → V} {s : Finset J}
    (h : ∀ i ∈ s, WeakProbe (P i)) :
    WeakProbe (fun a => ∑ i ∈ s, P i a) := by
  intro L
  simp only [map_sum]
  exact Probe.sum fun i hi => h i hi L

end WeakProbe

theorem Probe.weak [FiniteDimensional ℝ F] {p : (X → E) → F} (hp : Probe p) :
    WeakProbe p :=
  fun L => hp.clm ⟨L, L.continuous_of_finiteDimensional⟩

open Micro MeasureTheory

theorem probe_integral [MeasurableSpace X] [OpensMeasurableSpace X] [T2Space X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {K : Set X} (hK : IsCompact K) :
    Probe (fun f => hintegral (μ.restrict K) f) := by
  refine ⟨fun _ _ => map_add _ _ _, ?_⟩
  intro f df h t
  have hf (s) : Integrable (f s) (μ.restrict K) :=
    (h.cont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK
  have hd : Integrable (df t) (μ.restrict K) :=
    (h.dcont.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK
  let J := Icc (t - 1) (t + 1)
  have hJ : J ∈ 𝓝 t := Icc_mem_nhds (sub_lt_self _ one_pos) (lt_add_one t)
  have hJK : IsCompact (J ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨C, hC⟩ := hJK.exists_bound_of_continuousOn h.dcont.continuousOn
  have bound : ∀ᵐ x ∂(μ.restrict K), ∀ s ∈ J, ‖df s x‖ ≤ C :=
    (ae_restrict_mem hK.measurableSet).mono fun x hx s hs => hC (s, x) ⟨hs, hx⟩
  rw [funext fun s => hintegral_eq _ (hf s), hintegral_eq _ hd]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hJ
    (Eventually.of_forall fun s => (hf s).aestronglyMeasurable)
    (hf t) hd.aestronglyMeasurable bound
    (continuousOn_const.integrableOn_compact hK)
    (Eventually.of_forall fun x s _ => h.hasDeriv s x)).2

theorem probe_analyze {n : ℕ} (k : Λ n) : Probe (fun f => analyze f k) := by
  simp only [analyze_def]
  have ho : Continuous (osc (-k)) := by
    unfold osc cis dotProduct
    fun_prop
  have h : Probe (fun f : SmoothBranching.V n → ℂ => hintegral tvol f) :=
    probe_integral _ isCompact_Icc
  exact h.pointwise (fun x => ContinuousLinearMap.mul ℝ ℂ (osc (-k) x))
    ((ContinuousLinearMap.mul ℝ ℂ).continuous.comp ho)

variable {I J : Type}

theorem WeakProbe.of_box {S : Set I} {T : Set J} (hs : S.Finite) (ht : T.Finite)
    {P : (X → E) → Op I J} (box : ∀ a, Box S T (P a))
    (ent : ∀ j ∈ T, ∀ i ∈ S, Probe (fun a => mat (P a) j i)) : WeakProbe P := by
  let u (j : J) (i : I) : Op I J := (LinearMap.proj i).smulRight (unit j)
  let := hs.fintype
  have row (j : J) (hj : j ∈ T) :
      WeakProbe (fun a => ∑ i : S, mat (P a) j i • u j i) :=
    .sum fun i _ => (ent j hj i i.2).weak.linear_of (· • u j i) (fun _ _ => add_smul ..)
      (fun _ _ => smul_assoc ..)
  refine (WeakProbe.sum (s := ht.toFinset) (fun j hj => row j (ht.mem_toFinset.mp hj))).congr ?_
  intro a
  apply LinearMap.ext
  intro x
  simp only [u, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, smul_smul, ← Finset.sum_smul, ← (box a).inp.apply_eq_sum]
  rw [sum_unit, ht.coe_toFinset]
  exact ((box a).out.write x).proj

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Rf.Trace
