module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Feed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.CircleOp
public import Mathlib.Order.Filter.Germ.Basic

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX

/-!
# Crossing algebra

Over each spot (sheet and point of the window) work in the ring of smooth periodic
fiber germs: two-scale symbols. This local calculus has honest derivations (angle, time
and spacetime). Smoothness is to each standard order.

Our working ring consists of families of germs. An important subring is the families which
come from a global representative (a profile on the pair of sheets). They are needed for
export of solutions. At unlit spots we only allow germs independent of the fast angle.

Auxiliary data such as a laser phase might only have smoothness on lit spots. They can
be included by prescribing arbitrary angle-independent smooth germs off, though this need
not admit a single global representative. The whole working ring allows global
representatives just on the lit spots, as long as they are still independent of fast angle
on all unlit spots, even if there nonsmooth. Thus e.g. fast derivatives (vanish off)
and their products with **any** family still have global representatives.

Implementation note: `G` (germ ring), `A` (family ring) intended to be used abstractly.
We don't expose the low-level operations (including implementation of the two
`CommRing` dictionaries) from this module. Only use them through their API here. E.g.
don't try installing the `Germ` or `Subring` instances on these types.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section
noncomputable section

open scoped Extensions.Matrix

open Filter Topology Ultra
open scoped Matrix Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {z : Hy (V 5)} {p q : Hy (V 6 → Prop)}

theorem Over.and (hp : Over z p) (hq : Over z q) : Over z fun y => p y ∧ q y :=
  (Ev.and hp hq).mono fun ⟨a, b⟩ => a.and b |>.mono fun _ ⟨c, d⟩ θ => ⟨c θ, d θ⟩

theorem Over.mono (hp : Over z p) (h : ∀ [UIdx] (y : V 6), p y → q y) : Over z q :=
  Ev.mono hp fun a => a.mono fun _ b θ => h _ (b θ)

theorem Over.all (h : ∀ [UIdx] (y : V 6), p y) : Over z p :=
  Ev.of_forall (Eventually.of_forall fun _ _ => h _)

theorem Over.center (hp : Over z p) (θ : Hy ℝ) : Ev (p (tx θ z)) :=
  Ev.mono hp fun a => a.self_of_nhds θ

theorem fiber_near {z : V 5} {p : V 6 → Prop}
    (h : ∀ᶠ w in 𝓝 z, ∀ θ, p (tx θ w)) (θ : ℝ) : ∀ᶠ y in 𝓝 (tx θ z), p y := by
  have t : Tendsto sp (𝓝 (tx θ z)) (𝓝 z) := continuous_sp.continuousAt
  exact (t.eventually h).mono fun y h => tx_sp y ▸ h (y 0)

theorem Over.near (hp : Over z p) : Over z fun y => ∀ᶠ y' in 𝓝 y, p y' :=
  Ev.mono hp fun a => a.eventually_nhds.mono fun _ b => fiber_near b

namespace Engine
open SmoothBranching.Extensions

abbrev Fn := Hy (V 6 → ℂ)

def germFilter (z : Hy (V 5)) : Filter (UIdx × V 6) where
  sets := {s | Over z fun [i : UIdx] y => (i, y) ∈ s}
  univ_sets := by
    rw [Set.mem_ofPred]
    exact Over.all fun _ => trivial
  sets_of_superset := by
    intro s t
    rw [Set.mem_ofPred, Set.mem_ofPred]
    exact fun h k => Over.mono h (fun _ h => k h)
  inter_sets := by
    intro s t
    rw [Set.mem_ofPred, Set.mem_ofPred, Set.mem_ofPred]
    exact fun h k => Over.and h k

@[expose] def G (z : Hy (V 5)) := Germ (germFilter z) ℂ

@[instance_reducible] def G.ring : CommRing (G z) := (inferInstance : CommRing (Germ _ _))

instance : CommRing (G z) := G.ring

variable {f g : Fn} {a b : G z} {T : ℝ}

def germ (z : Hy (V 5)) (f : Fn) : G z :=
  Germ.ofFun fun iy => @f iy.1 iy.2

theorem germ_eq : germ z f = germ z g ↔ Over z fun y => f y = g y := Germ.coe_eq

@[elab_as_elim, cases_eliminator]
theorem G.casesOn {p : G z → Prop} (a : G z) (h : ∀ f : Fn, p (germ z f)) : p a :=
  Germ.inductionOn a (fun f => h (fun y => f (inferInstanceAs UIdx, y)))

def G.lift (op : Fn → Fn)
    (h : ∀ {f g : Fn}, germ z f = germ z g → germ z (@op f) = germ z (@op g)) : G z → G z :=
  fun a => Germ.liftOn a (fun f => germ z (@op (fun y => f (inferInstanceAs UIdx, y))))
    (fun _ _ e => h (germ_eq.mpr e))

namespace G

theorem zero_rw : (0 : G z) = germ z (fun _ => 0) := (rfl)
theorem one_rw : (1 : G z) = germ z (fun _ => 1) := (rfl)

theorem neg_germ : -germ z f = germ z (fun y => - f y) := (rfl)
theorem add_germ : germ z f + germ z g = germ z (fun y => f y + g y) := (rfl)
theorem mul_germ : germ z f * germ z g = germ z (fun y => f y * g y) := (rfl)
theorem sub_germ : germ z f - germ z g = germ z (fun y => f y - g y) := (rfl)

theorem sum_germ {ι : Type*} (s : Finset ι) (f : Hy (ι → V 6 → ℂ)) :
    ∑ i ∈ s, germ z (f i) = germ z (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, zero_rw]
  | insert _ _ h ih => simp only [Finset.sum_insert h, ih, add_germ]

def d (i : Fin 6) : G z → G z := lift (fun f => pd i f) fun h =>
  germ_eq.mpr ((germ_eq.mp h).near.mono fun _ e => (Filter.EventuallyEq.pd e i).self_of_nhds)

theorem d_germ (i) : d i (germ z f) = germ z (pd i f) := (rfl)

theorem d_const (i) (c : Hy ℂ) : d i (germ z (fun _ => c)) = 0 := by
  rw [d_germ, zero_rw]
  exact germ_eq.mpr (.all fun _ => pd_const ..)

@[simp] theorem d_zero (i) : d i (0 : G z) = 0 := d_const i 0

/-- Fiber-local predicate at germ. -/
@[expose] def Has (p : (ℝ → ℂ) → Prop) (a : G z) : Prop :=
  ∀ f : Fn, a = germ z f → Ev (∀ᶠ w in 𝓝 z, p (fun θ => f (tx θ w)))

theorem has_germ {p : (ℝ → ℂ) → Prop} :
    Has p (germ z f) ↔ Ev (∀ᶠ w in 𝓝 z, p (fun θ => f (tx θ w))) :=
  ⟨fun h => h _ rfl, fun h _ e => (h.and (germ_eq.mp e)).mono fun ⟨a, b⟩ =>
    (a.and b).mono fun _ ⟨c, d⟩ => (funext d) ▸ c⟩

@[expose] def Quiet : G z → Prop := Has fun r => ∀ θ, r θ = r 0

@[expose] def Per (T : ℝ) : G z → Prop := Has fun r => Function.Periodic r T

theorem quiet_germ : Quiet (germ z f) ↔ Over z fun y => f y = f (tx 0 (sp y)) :=
  has_germ

theorem per_germ : Per T (germ z f) ↔ OverPeriodic T z f := has_germ

theorem Quiet.dep (f : Hy (V 5 → ℂ)) : Quiet (germ z (fun y => f (sp y))) :=
  quiet_germ.mpr (.all fun _ => rfl)

theorem Quiet.per (h : Quiet a) : Per T a :=
  fun _ e => (h _ e).mono fun h => h.mono fun _ h θ => (h _).trans (h θ).symm

theorem Quiet.zero : Quiet (0 : G z) := .dep 0

theorem Quiet.one : Quiet (1 : G z) := .dep 1

-- Pointwise operations.

def map (op : ℂ → ℂ) : G z → G z := Germ.map op
def map₂ (op : ℂ → ℂ → ℂ) : G z → G z → G z := Germ.map₂ op

variable {u : ℂ → ℂ} {v : ℂ → ℂ → ℂ}

theorem map_germ : map u (germ z f) = germ z (fun y => u (f y)) := (rfl)

theorem map₂_germ : map₂ v (germ z f) (germ z g) = germ z (fun y => v (f y) (g y)) := (rfl)

theorem Quiet.map (h : Quiet a) (u : ℂ → ℂ) : Quiet (map u a) := by
  cases a
  exact quiet_germ.mpr ((quiet_germ.mp h).mono fun _ => congrArg u)

theorem Quiet.map₂ (ha : Quiet a) (hb : Quiet b) (v : ℂ → ℂ → ℂ) : Quiet (map₂ v a b) := by
  cases a; cases b
  exact quiet_germ.mpr (((quiet_germ.mp ha).and (quiet_germ.mp hb)).mono
    fun _ ⟨h, g⟩ => congrArg₂ v h g)

theorem Quiet.add (ha : Quiet a) (hb : Quiet b) : Quiet (a + b) := ha.map₂ hb _

theorem Quiet.mul (ha : Quiet a) (hb : Quiet b) : Quiet (a * b) := ha.map₂ hb _
theorem Quiet.neg (ha : Quiet a) : Quiet (-a) := ha.map _

theorem Per.map (h : Per T a) (u : ℂ → ℂ) : Per T (map u a) := by
  cases a; rw [map_germ]
  exact per_germ.mpr (Ev.mono (per_germ.mp h) fun h =>
    h.mono fun _ h θ => congrArg u (h θ))

theorem Per.map₂ (ha : Per T a) (hb : Per T b) (v : ℂ → ℂ → ℂ) : Per T (map₂ v a b) := by
  cases a; cases b; rw [map₂_germ]
  exact per_germ.mpr ((Ev.and (per_germ.mp ha) (per_germ.mp hb)).mono fun ⟨h, g⟩ =>
    (h.and g).mono fun _ ⟨h, g⟩ θ => congrArg₂ v (h θ) (g θ))

private theorem shift_germ {f : V 6 → ℂ} {w : V 5}
    (hf : ∀ᶠ w' in 𝓝 w, Function.Periodic (fun θ => f (tx θ w')) T) (θ : ℝ) :
    (fun y => f (y + tx T 0)) =ᶠ[𝓝 (tx θ w)] f := by
  refine fiber_near (hf.mono fun w' h θ' => ?_) θ
  simp only [← tx_add, add_zero]
  exact h θ'

private theorem pd_period {f : V 6 → ℂ} {w : V 5}
    (hf : ∀ᶠ w' in 𝓝 w, Function.Periodic (fun θ => f (tx θ w')) T) (i : Fin 6) :
    Function.Periodic (fun θ => pd i f (tx θ w)) T := by
  intro θ
  simpa only [pd, fderiv_comp_add_right, ← tx_add, add_zero] using
    ((shift_germ hf θ).pd i).self_of_nhds

theorem Per.d (h : Per T a) (i) : Per T (d i a) := by
  cases a; rw [d_germ]
  exact per_germ.mpr (Ev.mono (per_germ.mp h) fun h =>
    h.eventually_nhds.mono fun _ h => pd_period h i)

theorem Quiet.d (h : Quiet a) (i) : Quiet (d i a) := by
  cases a; rw [d_germ, Quiet, has_germ]
  refine (has_germ.mp h).mono fun h => h.eventually_nhds.mono fun w hw θ => ?_
  simpa only [zero_add] using
    pd_period (T := θ) (hw.mono fun _ h θ' => (h _).trans (h θ').symm) i 0

theorem Quiet.d_zero (h : Quiet a) : G.d 0 a = 0 := by
  cases a with
  | _ f =>
    rw [d_germ, zero_rw, germ_eq]
    refine (has_germ.mp h).mono fun h => h.mono fun w hw θ => ?_
    by_cases hf : DifferentiableAt ℝ f (tx θ w)
    · exact (hasDerivAt_tx_left hf).unique (by
        rw [funext hw]
        exact hasDerivAt_const ..)
    · change pd 0 f (tx θ w) = 0
      rw [pd, fderiv_zero_of_not_differentiableAt hf]
      rfl

structure Regular (T : ℝ) (a : G z) : Prop where
  per : Per T a
  cd_all (f : Fn) (_ : a = germ z f) (n : ℕ) : Over z fun y => ContDiffAt ℝ n f y

namespace Regular

theorem cd (h : Regular T (germ z f)) (n : ℕ) : Over z fun y => ContDiffAt ℝ n f y :=
  h.cd_all _ rfl n

theorem diff (h : Regular T (germ z f)) : Over z fun y => DifferentiableAt ℝ f y :=
  (h.cd 1).mono fun _ h => h.differentiableAt (by simp)

theorem intro (hp : Per T (germ z f)) (hc : ∀ n : ℕ, Over z fun y => ContDiffAt ℝ n f y) :
    Regular T (germ z f) :=
  ⟨hp, fun _ e n => ((hc n).and (germ_eq.mp e.symm).near).mono
    fun _ ⟨h, e⟩ => h.congr_of_eventuallyEq e⟩

theorem of_point (hp : Per T (germ z f)) (hT : 0 < T)
    (hc : ∀ n : ℕ, ∀ θ : Hy ℝ, Ev (ContDiffAt ℝ n f (tx θ z))) :
    Regular T (germ z f) := by
  refine intro hp fun n => ?_
  have hall : Ev (∀ θ, ContDiffAt ℝ n f (tx θ z)) := ev_forall.mpr (hc n)
  apply Ev.mono (Ev.and (per_germ.mp hp) hall)
  rintro i ⟨hp, h⟩
  have hu : ∀ᶠ w in 𝓝 z, ∀ θ ∈ Set.Icc 0 (0 + T), ContDiffAt ℝ n f (tx θ w) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun θ _ =>
      (continuousAt_snd.tx continuousAt_fst).eventually ((h θ).eventually (by simp))
  filter_upwards [hu, hp.eventually_nhds] with w h hp θ
  obtain ⟨k, hk⟩ := (existsUnique_add_zsmul_mem_Ico hT θ 0).exists
  have e := shift_germ (hp.mono fun _ h => h.zsmul k) θ
  have hm : ContDiffAt ℝ n f (tx θ w + tx (k • T) 0) := by
    rw [← tx_add, add_zero]
    exact h _ (Set.Ico_subset_Icc_self hk)
  exact (hm.comp (tx θ w) (f := fun y => y + tx (k • T) 0)
     (contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq e.symm

theorem const (c : Hy ℂ) : Regular T (germ z (fun _ => c)) :=
  intro (Quiet.dep (fun _ => c)).per (fun _ => .all fun _ => contDiffAt_const)

theorem zero : Regular T (0 : G z) := .const 0
theorem one : Regular T (1 : G z) := .const 1

theorem map (h : Regular T a) (hc : ∀ n : ℕ, ContDiff ℝ n u) : Regular T (map u a) := by
  cases a; rw [map_germ]
  exact intro (h.per.map _) fun n => (h.cd n).mono fun _ => (hc n).comp_contDiffAt _

theorem map₂ (ha : Regular T a) (hb : Regular T b)
    (hc : ∀ n : ℕ, ContDiff ℝ n (Function.uncurry v)) :
    Regular T (map₂ v a b) := by
  cases a; cases b; rw [map₂_germ]
  exact intro (ha.per.map₂ hb.per _) fun n => ((ha.cd n).and (hb.cd n)).mono
    fun _ ⟨h, g⟩ => (hc n).comp_contDiffAt _ (h.prodMk g)

theorem d (h : Regular T a) (i) : Regular T (d i a) := by
  cases a; rw [d_germ]
  exact intro (h.per.d _) fun n => (h.cd (n + 1)).mono fun _ h => h.pd _ (by simp)

theorem add (ha : Regular T a) (hb : Regular T b) : Regular T (a + b) :=
  ha.map₂ hb (fun _ => contDiff_fst.add contDiff_snd)

theorem mul (ha : Regular T a) (hb : Regular T b) : Regular T (a * b) :=
  ha.map₂ hb (fun _ => contDiff_fst.mul contDiff_snd)

theorem neg (ha : Regular T a) : Regular T (-a) :=
  ha.map (fun _ => contDiff_id.neg)

theorem sub (ha : Regular T a) (hb : Regular T b) : Regular T (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

end Regular

theorem d_add (ha : Regular T a) (hb : Regular T b) (i) :
    d i (a + b) = d i a + d i b := by
  cases a; cases b
  exact germ_eq.mpr ((ha.diff.and hb.diff).mono fun _ ⟨h, g⟩ => pd_add h g)

theorem d_mul (ha : Regular T a) (hb : Regular T b) (i) :
    d i (a * b) = d i a * b + a * d i b := by
  cases a; cases b
  exact germ_eq.mpr ((ha.diff.and hb.diff).mono fun _ ⟨h, g⟩ => pd_mul h g)

theorem d_comm (h : Regular T a) (i j) : d i (d j a) = d j (d i a) := by
  cases a
  exact germ_eq.mpr ((h.cd 2).mono fun _ h => pd_comm h i j)

/-- Conjugation for tracking real phases. -/
def bar : G z →+* G z where
  toFun := map (starRingEnd ℂ)
  map_zero' := germ_eq.mpr (.all fun _ => map_zero _)
  map_one' := germ_eq.mpr (.all fun _ => map_one _)
  map_add' x y := by cases x; cases y; exact germ_eq.mpr (.all fun _ => map_add _ _ _)
  map_mul' x y := by cases x; cases y; exact germ_eq.mpr (.all fun _ => map_mul _ _ _)

theorem bar_germ : bar (germ z f) = germ z (fun y => (starRingEnd ℂ) (f y)) := (rfl)

theorem bar_real (f : Hy (V 6 → ℝ)) :
    bar (germ z (fun y => (f y : ℂ))) = germ z (fun y => (f y : ℂ)) :=
  germ_eq.mpr (.all fun _ => Complex.conj_ofReal _)

theorem real_eq (h : bar (germ z f) = germ z f) :
    germ z f = germ z (fun y => ((f y).re : ℂ)) := by
  rw [bar_germ] at h
  exact germ_eq.mpr ((germ_eq.mp h).mono fun _ e => (Complex.conj_eq_iff_re.mp e).symm)

theorem bar_d (h : Regular T a) (i) : bar (d i a) = d i (bar a) := by
  cases a
  exact germ_eq.mpr (h.diff.mono fun _ h =>
    (pd_clm_comp Complex.conjCLE.toContinuousLinearMap h).symm)

end G

/-! ## Family ring -/

open WJ

structure Stage where
  ω : Scale
  W : Window
  normal : W.Normal
  T : ℝ
  pos : 0 < T
  active : Hy (V 5) → Prop
  low (z : Hy (V 5)) : W.Low z → ¬active z
  start (z : Hy (V 5)) : W.Here true z → Ev (z 0 = 0) → ¬active z

structure Spot (S : Stage) where
  i : Bool
  z : Hy (V 5)
  here : S.W.Here i z

variable {S : Stage}

namespace Spot

@[expose] def Lit (s : Spot S) : Prop := s.i = true ∧ S.active s.z

@[expose] def Start (s : Spot S) : Prop := Ev (s.z 0 = 0)

theorem Start.off {s : Spot S} (h : s.Start) : ¬s.Lit :=
  fun ⟨e, g⟩ => S.start _ (e ▸ s.here) h g

theorem Lit.band {s : Spot S} (h : s.Lit) : S.W.Band s.z := by
  have hh : S.W.Low s.z ∨ S.W.Band s.z :=
    show S.W.Here true s.z from h.1 ▸ s.here
  exact hh.resolve_left fun g => S.low _ g h.2

/-- Germ at a spot coming from a global profile. -/
@[expose] def read (s : Spot S) (f : Duo ℂ) : G s.z :=
  germ s.z (f s.i)

end Spot

structure Allowed (x : ∀ s : Spot S, G s.z) : Prop where
  reg (s) : G.Regular S.T (x s)
  off (s) : ¬s.Lit → (x s).Quiet
  repr : ∃ f : Duo ℂ,
    (∀ s : Spot S, s.Lit → x s = s.read f) ∧
    (∀ s : Spot S, ¬s.Lit → (s.read f).Quiet)

namespace Allowed

theorem const (c : Hy ℂ) : Allowed (S := S) (fun s => germ s.z (fun _ => c)) where
  reg _ := .const _
  off _ _ := .dep (fun _ => c)
  repr := ⟨fun _ _ => c, fun _ _ => rfl, fun _ _ => .dep (fun _ => c)⟩

variable {x y : ∀ s : Spot S, G s.z}

theorem map₂ {v : ℂ → ℂ → ℂ}
    (hx : Allowed x) (hy : Allowed y) (hc : ∀ n : ℕ, ContDiff ℝ n (Function.uncurry v)) :
    Allowed (fun s => G.map₂ v (x s) (y s)) where
  reg s := (hx.reg s).map₂ (hy.reg s) hc
  off s h := (hx.off s h).map₂ (hy.off s h) _
  repr := by
    obtain ⟨f, hf, of'⟩ := hx.repr
    obtain ⟨g, hg, og⟩ := hy.repr
    refine ⟨fun i y => v (f i y) (g i y), fun s h => ?_, fun s h =>
      (of' s h).map₂ (og s h) _⟩
    rw [hf s h, hg s h]
    rfl

theorem map' {op : ∀ s : Spot S, G s.z → G s.z} (F : Duo ℂ → Duo ℂ)
    (hx : Allowed x)
    (hr : ∀ s, G.Regular S.T (op s (x s)))
    (hq : ∀ s a, G.Quiet a → (op s a).Quiet)
    (he : ∀ s (f : Duo ℂ), op s (s.read f) = s.read (F f)) :
    Allowed (fun s => op s (x s)) where
  reg := hr
  off s h := hq s _ (hx.off s h)
  repr := by
    obtain ⟨f, hf, hqf⟩ := hx.repr
    refine ⟨F f, fun s h => ?_, fun s h => ?_⟩
    · rw [hf s h, he]
    · rw [← he]
      exact hq _ _ (hqf s h)

theorem map {u : ℂ → ℂ} (hx : Allowed x) (hc : ∀ n : ℕ, ContDiff ℝ n u) :
    Allowed (fun s => G.map u (x s)) :=
  map' (op := fun _ => G.map u) (fun f => fun i y => u (f i y)) hx
    (fun s => (hx.reg s).map hc) (fun _ _ h => h.map _) (fun _ _ => rfl)

end Allowed

def families (S : Stage) : Subring (∀ s : Spot S, G s.z) where
  carrier := Set.ofPred Allowed
  zero_mem' := Allowed.const 0
  one_mem' := Allowed.const 1
  add_mem' := fun hx hy => Allowed.map₂ (v := (· + ·)) hx hy
    (fun _ => contDiff_fst.add contDiff_snd)
  mul_mem' := fun hx hy => Allowed.map₂ (v := (· * ·)) hx hy
    (fun _ => contDiff_fst.mul contDiff_snd)
  neg_mem' := fun hx => Allowed.map (u := (-·)) hx (fun _ => contDiff_id.neg)

-- Keep family arithmetic opaque even in private-mode kernel replays.

private structure FamilyRing (S : Stage) where
  carrier : Type
  [ring : CommRing carrier]
  send : carrier ≃+* families S

private opaque model (S : Stage) : FamilyRing S := {
  carrier := families S
  send := RingEquiv.refl _
}

/-- Working differential ring. -/
def A (S : Stage) : Type := (model S).carrier

@[instance_reducible] def A.ring : CommRing (A S) := (model S).ring

instance : CommRing (A S) := A.ring

private def send : A S ≃+* families S := (model S).send

def Spot.loc (s : Spot S) : A S →+* G s.z where
  toFun x := (send x).1 s
  map_one' := by rw [map_one]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl
  map_zero' := by rw [map_zero]; rfl
  map_add' _ _ := by rw [map_add]; rfl

namespace A

variable {x y : A S}

private def mk {f} (h : Allowed (S := S) f) : A S := send.symm ⟨f, h⟩

private theorem loc_mk {f} (h : Allowed (S := S) f) (s : Spot S) : s.loc (mk h) = f s := by
  change (send (send.symm _)).1 s = _
  rw [send.apply_symm_apply]

theorem allowed (x : A S) : Allowed (fun s => s.loc x) := (send x).2

theorem reg (x : A S) (s : Spot S) : G.Regular S.T (s.loc x) := x.allowed.reg s

theorem off (x : A S) (s : Spot S) : ¬s.Lit → (s.loc x).Quiet := x.allowed.off s

@[ext] theorem ext (h : ∀ s : Spot S, s.loc x = s.loc y) : x = y :=
  send.injective (Subtype.ext (funext h))

def C (c : Hy ℂ) : A S :=
  mk (Allowed.const c)

@[simp] theorem loc_C (s : Spot S) (c : Hy ℂ) :
    s.loc (C c) = germ s.z (fun _ => c) := loc_mk ..

theorem C_congr {c d : Hy ℂ} (h : Ev (c = d)) : C (S := S) c = C d := by
  refine ext fun s => ?_
  rw [loc_C, loc_C]
  exact germ_eq.mpr (h.mono fun h => Eventually.of_forall fun _ _ => h)

theorem C_zero : C (S := S) 0 = 0 :=
  ext fun _ => by simp only [loc_C, map_zero]; rfl
theorem C_one : C (S := S) 1 = 1 :=
  ext fun _ => by simp only [loc_C, map_one]; rfl
theorem C_ofNat (n : ℕ) [n.AtLeastTwo] : C (S := S) ofNat(n) = ofNat(n) :=
  ext fun _ => by simp only [loc_C, map_ofNat]; rfl

variable {c e : Hy ℂ}

theorem C_add : C (S := S) (c + e) = C c + C e :=
  ext fun _ => by simp only [loc_C, map_add]; rfl
theorem C_neg : C (S := S) (-c) = -C c :=
  ext fun _ => by simp only [loc_C, map_neg]; rfl
theorem C_mul : C (S := S) (c * e) = C c * C e :=
  ext fun _ => by simp only [loc_C, map_mul]; rfl

def map (u : ℂ → ℂ) (hc : ∀ n : ℕ, ContDiff ℝ n u) (x : A S) : A S :=
  mk (x.allowed.map hc)

@[simp] theorem loc_map (s : Spot S) (u : ℂ → ℂ) (hc) :
    s.loc (map u hc x) = G.map u (s.loc x) := loc_mk ..

set_option backward.isDefEq.respectTransparency.types false in
def bar : A S →+* A S where
  toFun := map (starRingEnd ℂ) (fun _ => Complex.conjCLE.contDiff)
  map_zero' := ext fun s => by erw [loc_map, map_zero]; exact map_zero G.bar
  map_one' := ext fun s => by erw [loc_map, map_one]; exact map_one G.bar
  map_add' x y := ext fun s => by
    simp only [loc_map, map_add]
    exact map_add G.bar (s.loc x) (s.loc y)
  map_mul' x y := ext fun s => by
    simp only [loc_map, map_mul]
    exact map_mul G.bar (s.loc x) (s.loc y)

@[simp] theorem loc_bar (s : Spot S) : s.loc (bar x) = G.bar (s.loc x) :=
  loc_map s _ (fun _ => Complex.conjCLE.contDiff)

theorem bar_real (c : Hy ℝ) :
    bar (C (S := S) ↑c) = C ↑c :=
  ext fun s => by
    simp only [loc_bar, loc_C]
    exact G.bar_real (z := s.z) (fun _ => c)

/-! ### Derivations -/

def D (i : Fin 6) (x : A S) : A S :=
  mk (Allowed.map' (op := fun _ => G.d i) (fun f => fun j => pd i (f j))
    x.allowed (fun s => (x.reg s).d i) (fun _ _ h => h.d i) (fun _ _ => rfl))

variable (i j : Fin 6)

@[simp] theorem loc_D (s : Spot S) : s.loc (D i x) = G.d i (s.loc x) := loc_mk ..

theorem bar_D : bar (D i x) = D i (bar x) :=
  ext fun _ => by
    simp only [loc_bar, loc_D]
    exact G.bar_d (x.reg _) _

theorem D_comm : D i (D j x) = D j (D i x) :=
  ext fun _ => by
    simp only [loc_D]
    exact G.d_comm (x.reg _) _ _

theorem D_add : D i (x + y) = D i x + D i y :=
  ext fun _ => by
    simp only [loc_D, map_add]
    exact G.d_add (x.reg _) (y.reg _) _

theorem D_mul : D i (x * y) = D i x * y + x * D i y :=
  ext fun _ => by
    simp only [loc_D, map_mul, map_add]
    exact G.d_mul (x.reg _) (y.reg _) _

@[simp] theorem D_C : D i (C (S := S) c) = 0 :=
  ext fun s => by
    simp only [loc_D, loc_C, map_zero]
    exact G.d_const (z := s.z) i c

@[simp] theorem D_zero : D i (0 : A S) = 0 := by rw [← C_zero, D_C, C_zero]
@[simp] theorem D_one : D i (1 : A S) = 0 := by rw [← C_one, D_C]
@[simp] theorem D_ofNat (n : ℕ) [n.AtLeastTwo] : D i (ofNat(n) : A S) = 0 :=
  by rw [← C_ofNat, D_C]

def DAdd : A S →+ A S where
  toFun := D i
  map_add' _ _ := D_add _
  map_zero' := D_zero _

theorem D_neg : D i (-x) = -D i x := map_neg (DAdd i) x

theorem D_sub : D i (x - y) = D i x - D i y := map_sub (DAdd i) x y

variable {ι : Type*}

theorem D_sum (s : Finset ι) (f : ι → A S) :
    D i (∑ j ∈ s, f j) = ∑ j ∈ s, D i (f j) :=
  map_sum (DAdd i) _ _

/-! ### Global representatives -/

@[expose] def Rep (x : A S) (f : Duo ℂ) : Prop :=
  ∀ s : Spot S, s.loc x = s.read f

@[expose] def Exact (x : A S) : Prop := ∃ f, x.Rep f

theorem Rep.loc {f : Duo ℂ} (h : Rep x f) (s : Spot S) :
    s.loc x = germ s.z (f s.i) := h s

theorem exists_rep (f : Duo ℂ)
    (hr : ∀ s : Spot S, G.Regular S.T (s.read f))
    (ho : ∀ s : Spot S, ¬s.Lit → (s.read f).Quiet) :
    ∃ x : A S, x.Rep f :=
  ⟨mk ⟨hr, ho, f, fun _ _ => rfl, ho⟩, loc_mk _⟩

/-- Extending a profile on lit spots by zero. -/
theorem exists_ext (f : Duo ℂ)
    (hr : ∀ s : Spot S, s.Lit → G.Regular S.T (s.read f))
    (ho : ∀ s : Spot S, ¬s.Lit → (s.read f).Quiet) :
    ∃ x : A S, (∀ s : Spot S, s.Lit → s.loc x = s.read f) ∧
      (∀ s : Spot S, ¬s.Lit → s.loc x = 0) := by
  classical
  suffices h : Allowed (fun s : Spot S => if s.Lit then s.read f else 0) from
    ⟨mk h, fun _ l => (loc_mk h _).trans (ite_eq_left l), fun _ l => (loc_mk h _).trans (ite_eq_right l)⟩
  refine ⟨fun s => ?_, fun s h => ?_, f, fun _ h => ite_eq_left h, ho⟩
  · split
    · exact hr _ ‹_›
    · exact .zero
  · simpa only [ite_eq_right h] using G.Quiet.zero

namespace Exact

theorem const : Exact (C (S := S) c) := ⟨fun _ _ => c, fun _ => loc_C ..⟩

theorem zero : Exact (0 : A S) := by rw [← C_zero]; exact .const
theorem one : Exact (1 : A S) := by rw [← C_one]; exact .const

theorem add : x.Exact → y.Exact → (x + y).Exact := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩
  refine ⟨fun i y => f i y + g i y, fun s => ?_⟩
  rw [map_add, hf s, hg s]
  rfl

theorem neg : x.Exact → (-x).Exact := by
  rintro ⟨f, hf⟩
  refine ⟨fun i y => - f i y, fun s => ?_⟩
  rw [map_neg, hf s]
  rfl

theorem sub (hx : x.Exact) (hy : y.Exact) : (x - y).Exact := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem mul : x.Exact → y.Exact → (x * y).Exact := by
  rintro ⟨f, hf⟩ ⟨g, hg⟩
  refine ⟨fun i y => f i y * g i y, fun s => ?_⟩
  rw [map_mul, hf s, hg s]
  rfl

theorem D : x.Exact → Exact (D i x) := by
  rintro ⟨f, hf⟩
  refine ⟨fun j => pd i (f j), fun s => ?_⟩
  rw [loc_D, hf s]
  rfl

theorem real (hx : x.Exact) (h : bar x = x) :
    ∃ f : Duo ℝ, x.Rep (fun j y => f j y) := by
  obtain ⟨f, hf⟩ := hx
  refine ⟨fun j y => (f j y).re, fun s => ?_⟩
  have h' := congrArg s.loc h
  rw [loc_bar, hf.loc] at h'
  exact (hf.loc s).trans (G.real_eq h')

theorem sum {f : ι → A S} {s : Finset ι} (hf : ∀ i, Exact (f i)) :
    Exact (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero fun i _ => hf i

end Exact

/-- The ideal of global elements concentrated in lit spots. -/
structure Flash (x : A S) : Prop where
  exact : x.Exact
  off (s : Spot S) : ¬s.Lit → s.loc x = 0

namespace Flash

theorem zero : Flash (0 : A S) := ⟨.zero, fun _ _ => map_zero _⟩

theorem add (hx : x.Flash) (hy : y.Flash) : (x + y).Flash := by
  refine ⟨hx.exact.add hy.exact, fun s h => ?_⟩
  rw [map_add, hx.off s h, hy.off s h, add_zero]

theorem neg (hx : x.Flash) : (-x).Flash := by
  refine ⟨hx.exact.neg, fun s h => ?_⟩
  rw [map_neg, hx.off s h, neg_zero]

theorem sub (hx : x.Flash) (hy : y.Flash) : (x - y).Flash := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem sum {f : ι → A S} {s : Finset ι} (hf : ∀ i, Flash (f i)) :
    Flash (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero fun i _ => hf i

theorem D (hx : x.Flash) : Flash (D i x) := by
  refine ⟨hx.exact.D _, fun s h => ?_⟩
  rw [loc_D, hx.off s h, G.d_zero]

theorem mul_right (hx : x.Flash) : (x * y).Flash := by
  obtain ⟨f, hf⟩ := hx.exact
  obtain ⟨g, hg, _⟩ := y.allowed.repr
  refine ⟨⟨fun i y => f i y * g i y, fun s => ?_⟩, fun s h => ?_⟩
  · rw [map_mul]
    change _ = s.read f * s.read g
    rw [← hf]
    by_cases h : s.Lit
    · rw [hg s h]
    · rw [hx.off s h, zero_mul, zero_mul]
  · rw [map_mul, hx.off s h, zero_mul]

theorem mul_left (hy : y.Flash) : (x * y).Flash := by
  rw [mul_comm]; exact hy.mul_right

/-- Useful criterion: a local operation which kills angle-independent germs. -/
theorem op {L : ∀ s : Spot S, G s.z → G s.z}
    (hx : ∀ s : Spot S, s.loc x = L s (s.loc y))
    (F : Duo ℂ → Duo ℂ)
    (hF : ∀ s (f : Duo ℂ), L s (s.read f) = s.read (F f))
    (hq : ∀ s a, G.Quiet a → L s a = 0) : x.Flash := by
  obtain ⟨f, hf, hqf⟩ := y.allowed.repr
  have ho s h := (hx s).trans (hq s _ (y.off s h))
  refine ⟨⟨F f, fun s => ?_⟩, ho⟩
  rw [← hF]
  by_cases h : s.Lit
  · rw [hx, hf s h]
  · rw [ho s h, hq s _ (hqf s h)]

end Flash

theorem flash_D : Flash (D 0 x) :=
  Flash.op (L := fun _ => G.d 0) (loc_D 0) (fun f => fun i => pd 0 (f i))
    (fun _ _ => rfl) (fun _ _ => G.Quiet.d_zero)

/-! ### Support and launch -/

@[expose] def Tight (x : A S) : Prop :=
  ∀ s : Spot S, ¬S.W.core s.i s.z → s.loc x = 0

namespace Tight

theorem zero : Tight (0 : A S) := fun _ _ => map_zero _

theorem add (hx : x.Tight) (hy : y.Tight) : (x + y).Tight := by
  intro s h; rw [map_add, hx s h, hy s h, add_zero]

theorem neg (hx : x.Tight) : (-x).Tight := by
  intro s h; rw [map_neg, hx s h, neg_zero]

theorem sub (hx : x.Tight) (hy : y.Tight) : (x - y).Tight := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem sum {f : ι → A S} {s : Finset ι} (hf : ∀ i, Tight (f i)) :
    Tight (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero fun i _ => hf i

theorem D (hx : x.Tight) : Tight (D i x) := by
  intro s h; rw [loc_D, hx s h, G.d_zero]

theorem mul_right (hx : x.Tight) : (x * y).Tight := by
  intro s h; rw [map_mul, hx s h, zero_mul]

theorem mul_left (hy : y.Tight) : (x * y).Tight := by
  intro s h; rw [map_mul, hy s h, mul_zero]

end Tight

/-- Values on the initial slice. -/
@[expose] def Starts (x : A S) (c : Hy (V 4 → ℂ)) : Prop :=
  ∀ s : Spot S, s.Start → ∀ f : Fn, s.loc x = germ s.z f →
    Ev (∀ θ, f (tx θ s.z) = c (sp s.z))

abbrev Rested (x : A S) : Prop := Starts x (fun _ => 0)

theorem Starts.intro {c : Hy (V 4 → ℂ)}
    (h : ∀ s : Spot S, s.Start → ∃ f : Fn, s.loc x = germ s.z f ∧
      Ev (∀ θ, f (tx θ s.z) = c (sp s.z))) :
    x.Starts c := by
  intro s hs f hf
  obtain ⟨g, hg, h⟩ := h s hs
  exact (h.and (germ_eq.mp (hf.symm.trans hg))).mono
    fun ⟨h, e⟩ θ => (e.self_of_nhds θ).trans (h θ)

theorem Flash.rested (hx : x.Flash) : x.Rested :=
  Starts.intro fun _ hs => ⟨fun _ => 0, hx.off _ hs.off, Ev.of_forall (fun _ => rfl)⟩

theorem Rested.zero : Rested (0 : A S) := Flash.zero.rested

theorem Starts.add {c : Hy (V 4 → ℂ)} (hx : x.Starts c) (hy : y.Rested) :
    (x + y).Starts c := by
  refine Starts.intro fun s hs => ?_
  rw [map_add]
  cases ex : s.loc x with | _ f =>
  cases ey : s.loc y with | _ g =>
  refine ⟨_, G.add_germ, ?_⟩
  exact ((hx s hs _ ex).and (hy s hs _ ey)).mono fun ⟨a, b⟩ θ =>
    (congrArg₂ (· + ·) (a θ) (b θ)).trans (add_zero _)

end A

/-! ## Oscillatory splitting by periodic primitive -/

namespace Primitive

open scoped Real

def r (T : ℝ) : ℝ := T / (2 * π)

theorem ne (hT : 0 < T) : r T ≠ 0 := (div_pos hT Real.two_pi_pos).ne'

def P (T : ℝ) (f : ℝ → ℂ) (θ : ℝ) : ℂ :=
  r T • circlePrim (fun s => f (r T * s)) ((r T)⁻¹ * θ)

variable {u v : ℝ → ℂ}

theorem const (c : ℂ) (θ : ℝ) : P T (fun _ => c) θ = 0 := by
  rw [P, circlePrim_const, smul_zero]

theorem shift (hT : 0 < T) (θ α : ℝ) :
    P T u (θ + α) = P T (fun s => u (θ + s)) α := by
  unfold P circlePrim
  refine congrArg _ (circleMean_congr fun s => ?_)
  simp only [add_assoc, mul_add, mul_inv_cancel_left₀ (ne hT)]

theorem per (hT : 0 < T) (h : Function.Periodic u T) : Function.Periodic (P T u) T := by
  intro θ
  rw [add_comm, shift hT]
  have he : (fun s => u (T + s)) = u := funext fun s => (congrArg u (add_comm ..)).trans (h s)
  rw [he]

theorem sub (hu : Continuous u) (hv : Continuous v) (θ : ℝ) :
    P T (fun s => u s - v s) θ = P T u θ - P T v θ := by
  unfold P
  rw [← smul_sub]
  exact congrArg _ (circlePrim_sub (hu.comp (continuous_const.mul continuous_id))
    (hv.comp (continuous_const.mul continuous_id)) _)

theorem clm (L : ℂ →L[ℝ] ℂ) (hu : Continuous u) (θ : ℝ) :
    L (P T u θ) = P T (fun s => L (u s)) θ := by
  unfold P circlePrim
  rw [map_smul, ← circleMean_clm]
  · exact congrArg _ (circleMean_congr fun _ => map_smul ..)
  · exact (continuous_id.sub continuous_const).smul
      (hu.comp (continuous_const.mul (continuous_const.add continuous_id)))

theorem deriv (hT : 0 < T) (hp : Function.Periodic u T) (hu : Continuous u) (θ : ℝ) :
    HasDerivAt (P T u) (u θ - circleMean (fun s => u (r T * s))) θ := by
  have hp' : Function.Periodic (fun s => u (r T * s)) (2 * π) := by
    intro s
    simp only [mul_add, r, div_mul_cancel₀ _ Real.two_pi_pos.ne']
    exact hp _
  have hlin : HasDerivAt (fun θ => (r T)⁻¹ * θ) (r T)⁻¹ θ := by
    simpa only [mul_one] using (hasDerivAt_id' θ).const_mul (r T)⁻¹
  have hp'' := ((hasDerivAt_circlePrim hp'
    (hu.comp (continuous_const.mul continuous_id)) _).scomp θ hlin).const_smul (r T)
  simpa only [smul_inv_smul₀ (ne hT), mul_inv_cancel_left₀ (ne hT)] using! hp''

@[expose] def apply (T : ℝ) (f : V 6 → ℂ) (y : V 6) : ℂ :=
  P T (fun θ => f (tx θ (sp y))) (y 0)

private def up (T : ℝ) : (V 5 × ℝ) →L[ℝ] V 6 :=
  (txCLE 5).toContinuousLinearMap.comp
    (ContinuousLinearMap.prod (r T • ContinuousLinearMap.snd ℝ (V 5) ℝ)
      (ContinuousLinearMap.fst ℝ (V 5) ℝ))

private def dn (T : ℝ) : V 6 →L[ℝ] (V 5 × ℝ) :=
  (spCLM 5).prod ((r T)⁻¹ • (ContinuousLinearMap.proj 0 : V 6 →L[ℝ] ℝ))

theorem cd {n : ℕ} {z : V 5} {f : V 6 → ℂ}
    (h : ∀ θ, ContDiffAt ℝ n f (tx θ z)) (θ : ℝ) :
    ContDiffAt ℝ n (apply T f) (tx θ z) := by
  let g w s := f (up T (w, s))
  have h' (s) : ContDiffAt ℝ n (Function.uncurry g) (z, s) :=
    ContDiffAt.comp _ (f := up T) (h _) (up T).contDiff.contDiffAt
  have hp := contDiffAt_circlePrim ((r T)⁻¹ * θ) (by simp) h'
  exact (ContDiffAt.comp (tx θ z) (f := dn T) hp (dn T).contDiff.contDiffAt).const_smul (r T)

theorem jets {b : Budget} {R : Hy ℝ} (h : ∀ θ : Hy ℝ, AllJetAt b R f (tx θ z)) (θ : Hy ℝ) :
    AllJetAt b R (apply T f) (tx θ z) := by
  let g : Hy (V 5 → ℝ → ℂ) := fun w s => f (up T (w, s))
  have h' (s : Hy ℝ) : AllJetAt b R (Function.uncurry g) (z, s) :=
    all_pre (up T) (h (r T * s))
  have hp := allJetAt_circlePrim h' ((r T)⁻¹ * θ)
  exact (all_pre (x := tx θ z) (dn T) hp).map (r T • ContinuousLinearMap.id ℝ ℂ)

end Primitive

namespace G

def prim (T : ℝ) : G z → G z := lift (fun f => Primitive.apply T f) fun h =>
  germ_eq.mpr (Ev.mono (germ_eq.mp h) fun e => e.mono fun _ e θ =>
    congrArg (fun r => Primitive.P T r θ) (funext e))

theorem prim_germ : prim T (germ z f) = germ z (Primitive.apply T f) := (rfl)

theorem Quiet.prim_zero (h : Quiet a) : prim T a = 0 := by
  cases a with | _ f =>
  rw [prim_germ, zero_rw, germ_eq]
  refine (has_germ.mp h).mono fun h => h.mono fun w e θ => ?_
  change Primitive.P T (fun s => f (tx s w)) θ = 0
  rw [funext e]
  exact Primitive.const _ _

@[simp] theorem prim_zero : prim T (0 : G z) = 0 := Quiet.zero.prim_zero

theorem Regular.cont (h : Regular T (germ z f)) :
    Ev (∀ᶠ w in 𝓝 z, Continuous (fun θ => f (tx θ w))) :=
  Ev.mono h.diff fun h => h.mono fun _ h => continuous_iff_continuousAt.mpr
    fun θ => (hasDerivAt_tx_left (h θ)).continuousAt

theorem Regular.prim (h : Regular T a) (hT : 0 < T) :
    Regular T (prim T a) := by
  cases a
  rw [prim_germ]
  refine .intro (per_germ.mpr ?_) fun n => ?_
  · exact Ev.mono (per_germ.mp h.per) fun h => h.mono fun _ h => Primitive.per hT h
  · exact Ev.mono (h.cd n) fun h => h.mono fun _ h => Primitive.cd h

theorem prim_sub (ha : Regular T a) (hb : Regular T b) :
    prim T (a - b) = prim T a - prim T b := by
  cases a; cases b
  simp only [sub_germ, prim_germ, germ_eq, Over, Primitive.apply, sp_tx, tx_zero]
  exact (ha.cont.and hb.cont).mono fun ⟨h, g⟩ =>
    (h.and g).mono fun _ ⟨h, g⟩ => Primitive.sub (T := T) h g

theorem bar_prim (h : Regular T a) :
    bar (prim T a) = prim T (bar a) := by
  cases a; rw [prim_germ, bar_germ, bar_germ, prim_germ, germ_eq]
  exact h.cont.mono fun h => h.mono fun _ h =>
    Primitive.clm Complex.conjCLE.toContinuousLinearMap h

theorem quiet_d_prim (hT : 0 < T) (h : Regular T a) :
    Quiet (a - d 0 (prim T a)) := by
  cases a with | _ f =>
  rw [prim_germ, d_germ, sub_germ, Quiet, has_germ]
  have hp := h.prim hT
  rw [prim_germ] at hp
  filter_upwards [hp.diff, h.cont, per_germ.mp h.per] with i hd hc hp
  filter_upwards [hd, hc, hp] with w hd hc hp
  have he θ := (hasDerivAt_tx_left (hd θ)).unique (Primitive.deriv hT hp hc θ)
  intro θ
  simp only [he, sub_sub_cancel]

end G

namespace A

variable {x : A S}

def prim (x : A S) : A S :=
  mk (Allowed.map' (op := fun _ => G.prim S.T)
    (fun f => fun i => Primitive.apply S.T (f i)) x.allowed
    (fun s => (x.reg s).prim S.pos)
    (fun _ _ h => h.prim_zero.symm ▸ G.Quiet.zero)
    (fun _ _ => rfl))

@[simp] theorem loc_prim (s : Spot S) : s.loc (prim x) = G.prim S.T (s.loc x) := loc_mk ..

theorem flash_prim : Flash (prim x) :=
  Flash.op (L := fun _ => G.prim S.T) loc_prim
    (fun f => fun i => Primitive.apply S.T (f i))
    (fun _ _ => rfl) (fun _ _ => G.Quiet.prim_zero)

theorem bar_prim : bar (prim x) = prim (bar x) :=
  ext fun _ => by
    simp only [loc_bar, loc_prim]
    exact G.bar_prim (x.reg _)

theorem Tight.prim (h : Tight x) : Tight (prim x) := by
  intro s hs; rw [loc_prim, h s hs, G.prim_zero]

@[expose] def mean (x : A S) : A S := x - D 0 (prim x)

theorem quiet_mean (s : Spot S) : (s.loc (mean x)).Quiet :=
  by rw [mean, map_sub, loc_D, loc_prim]; exact G.quiet_d_prim S.pos (x.reg s)

theorem bar_mean : bar (mean x) = mean (bar x) := by
  rw [mean, mean, map_sub, bar_D, bar_prim]

theorem Tight.mean (h : Tight x) : Tight (mean x) := h.sub (h.prim.D _)

@[expose] def Mute (x : A S) : Prop := ∀ s : Spot S, (s.loc x).Quiet

theorem mute_mean : Mute (mean x) := quiet_mean

namespace Mute

variable {y : A S}

theorem const {c : Hy ℂ} : Mute (C (S := S) c) :=
  fun s => by rw [loc_C]; exact G.Quiet.dep (z := s.z) (fun _ => c)

theorem zero : Mute (0 : A S) := by rw [← C_zero]; exact .const
theorem one : Mute (1 : A S) := by rw [← C_one]; exact .const
theorem ofNat (n : ℕ) [n.AtLeastTwo] : Mute (ofNat(n) : A S) := by rw [← C_ofNat]; exact .const

theorem add (hx : Mute x) (hy : Mute y) : Mute (x + y) :=
  fun _ => by rw [map_add]; exact (hx _).add (hy _)
theorem mul (hx : Mute x) (hy : Mute y) : Mute (x * y) :=
  fun _ => by rw [map_mul]; exact (hx _).mul (hy _)
theorem neg (hx : Mute x) : Mute (-x) := fun _ => by rw [map_neg]; exact (hx _).neg

theorem sub (hx : Mute x) (hy : Mute y) : Mute (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem sum {ι : Type*} {f : ι → A S} {s : Finset ι} (hf : ∀ i, Mute (f i)) :
    Mute (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => add) zero fun i _ => hf i

theorem d_zero (hx : Mute x) : D 0 x = 0 :=
  ext fun _ => by
    simp only [loc_D, map_zero]
    exact (hx _).d_zero

theorem D (hx : Mute x) (i) : Mute (D i x) := fun _ => by rw [loc_D]; exact (hx _).d _

end Mute

/-! ### Presenting angle-independent elements -/

@[expose] def Shows (x : A S) (f : Pair ℂ) : Prop :=
  x.Rep fun j y => f j (sp y)

theorem Exact.shows (hx : x.Exact) (hm : Mute x) :
    ∃ f : Pair ℂ, Shows x f := by
  obtain ⟨f, hf⟩ := hx
  refine ⟨fun j w => f j (tx 0 w), fun s => ?_⟩
  have h := hm s
  rw [hf.loc] at h ⊢
  exact germ_eq.mpr (G.quiet_germ.mp h)

theorem Exact.shows_real (hx : x.Exact) (hm : Mute x) (hr : bar x = x) :
    ∃ f : Pair ℝ, Shows x (fun j w => f j w) := by
  obtain ⟨f, hf⟩ := hx.real hr
  refine ⟨fun j w => f j (tx 0 w), fun s => ?_⟩
  have h := hm s
  rw [hf.loc] at h ⊢
  exact germ_eq.mpr (G.quiet_germ.mp h)

namespace Shows

-- Different function letters to avoid collision with `Fn`.

variable {u v : Pair ℂ} {x' : A S}

theorem loc (h : Shows x u) (s : Spot S) :
    s.loc x = germ s.z (fun y => u s.i (sp y)) := h s

theorem exact (h : Shows x u) : x.Exact := ⟨_, h⟩

theorem mute (h : Shows x u) : x.Mute := by
  intro s; rw [h.loc]; exact .dep (u s.i)

theorem real {r : Pair ℝ} (h : Shows x (fun j w => r j w)) : bar x = x := by
  refine ext fun s => ?_
  rw [loc_bar, h.loc]
  exact G.bar_real (fun y => r s.i (sp y))

theorem const (c : Hy ℂ) : Shows (C (S := S) c) (fun _ _ => c) := fun _ => loc_C ..

theorem eq (hx : Shows x u) (hy : Shows x' v) (he : S.W.Agree u v) : x = x' := by
  refine ext fun s => ?_
  rw [hx.loc, hy.loc, germ_eq]
  exact (he _ _ s.here).mono fun h => h.mono fun _ e _ => e

theorem add (hx : Shows x u) (hy : Shows x' v) :
    Shows (x + x') (fun j w => u j w + v j w) := by
  intro s; rw [map_add, hx.loc, hy.loc]; rfl

theorem mul (hx : Shows x u) (hy : Shows x' v) :
    Shows (x * x') (fun j w => u j w * v j w) := by
  intro s; rw [map_mul, hx.loc, hy.loc]; rfl

theorem sum {ι : Type*} {x : ι → A S} {u : Hy (ι → Bool → V 5 → ℂ)}
    {s : Finset ι} (h : ∀ i, Shows (x i) (u i)) :
    Shows (∑ i ∈ s, x i) (fun j w => ∑ i ∈ s, u i j w) := by
  intro p
  rw [map_sum]
  exact (Finset.sum_congr rfl fun i _ => (h i).loc p).trans
    (G.sum_germ s (fun i y => u i p.i (sp y)))

theorem starts {c : Hy (V 4 → ℂ)} (hx : Shows x u)
    (h : S.W.Initial u c) : Starts x c :=
  Starts.intro fun s hs => ⟨_, hx.loc s, (h _ _ s.here hs).mono fun h _ => h⟩

theorem tight_iff (hx : Shows x u) : x.Tight ↔ S.W.Supported u := by
  constructor
  · intro h j z hz ho
    have e := h ⟨j, z, hz⟩ ho
    rw [hx.loc, G.zero_rw, germ_eq] at e
    exact Ev.mono e fun h => h.mono fun _ h => h 0
  · intro h s ho
    rw [hx.loc, G.zero_rw, germ_eq]
    exact (h _ _ s.here ho).mono fun h => h.mono fun _ h _ => h

theorem pd (hx : Shows x u) (i : Fin 5) :
    Shows (D i.succ x) (fun j w => pd i (u j) w) := by
  intro s
  have h := x.reg s
  rw [loc_D]
  rw [hx.loc] at h ⊢
  rw [G.d_germ, Spot.read, germ_eq]
  exact Ev.mono h.diff fun h => h.mono fun _ h θ => (pd_tx_right (h θ) i).symm

-- Real variant.

theorem pd_real {r : Pair ℝ} (hx : Shows x (fun j w => r j w)) (i : Fin 5) :
    Shows (D i.succ x) (fun j w => (SmoothBranching.pd i (r j) w : ℝ)) := by
  intro s
  have h := x.reg s
  rw [hx.loc] at h
  rw [(hx.pd i).loc, Spot.read, germ_eq]
  refine Ev.mono h.diff fun h => h.mono fun w h θ => ?_
  have hd : DifferentiableAt ℝ (r s.i) w :=
    Complex.reCLM.differentiableAt.comp _ ((h θ).comp _ ((differentiableAt_const _).tx
      differentiableAt_id))
  exact pd_clm_comp Complex.ofRealCLM hd

end Shows
end A

/-! ### Inverting an angle-independent speed

A version allowing replacement on unlit spots. -/

namespace G

@[expose] def Nonzero (a : G z) : Prop :=
  ∃ f : Fn, a = germ z f ∧ Ev (f (tx 0 z) ≠ 0)

theorem Nonzero.one : Nonzero (1 : G z) :=
  ⟨fun _ => 1, rfl, .of_forall one_ne_zero⟩

theorem Nonzero.inv (h : Nonzero a) (hq : a.Quiet) (hr : Regular T a) :
    Regular T (map (·⁻¹) a) ∧ a * map (·⁻¹) a = 1 := by
  obtain ⟨f, rfl, h⟩ := h
  have hn : Over z (fun y => f y ≠ 0) := by
    filter_upwards [hr.diff.center 0, has_germ.mp hq, h] with i hd hq hn
    have hc : ContinuousAt (fun w => f (tx 0 w)) z :=
      hd.continuousAt.comp (continuousAt_const.tx continuousAt_id)
    exact (hq.and (hc.eventually_ne hn)).mono fun _ ⟨e, n⟩ θ he =>
      n ((e θ).symm.trans he)
  rw [map_germ, mul_germ, one_rw, germ_eq]
  exact ⟨.intro (hr.per.map _) (fun n => ((hr.cd n).and hn).mono
    fun _ ⟨h, hn⟩ => h.inv hn), hn.mono fun _ => mul_inv_cancel₀⟩

theorem inv_eq (h : germ z f * b = 1) :
    b = germ z (fun y => (f y)⁻¹) := by
  cases b
  rw [mul_germ, one_rw, germ_eq] at h
  exact germ_eq.mpr (h.mono fun _ h => (inv_eq_of_mul_eq_one_right h).symm)

end G

namespace A

variable {x : A S}

theorem Mute.inv (h : x.Mute) (hn : ∀ s : Spot S, (s.loc x).Nonzero) :
    ∃ y, Mute y ∧ x * y = 1 := by
  refine ⟨mk (Allowed.map' (op := fun _ => G.map (·⁻¹)) (fun f => fun j y => (f j y)⁻¹)
      x.allowed (fun s => ((hn s).inv (h s) (x.reg _)).1)
      (fun _ _ h => h.map _) (fun _ _ => rfl)), fun s => by rw [loc_mk]; exact (h s).map _, ?_⟩
  exact ext fun s => by rw [map_mul, map_one, loc_mk]; exact ((hn s).inv (h s) (x.reg _)).2

theorem guard (h : x.Mute) (hr : bar x = x)
    (hn : ∀ s : Spot S, s.Lit → (s.loc x).Nonzero) :
    ∃ y v : A S, y.Mute ∧ v.Mute ∧ bar y = y ∧ bar v = v ∧ y * v = 1 ∧
      ∀ s : Spot S, s.Lit → s.loc y = s.loc x := by
  classical
  have ha : Allowed (fun s : Spot S => if s.Lit then s.loc x else 1) := by
    obtain ⟨f, hf, hq⟩ := x.allowed.repr
    refine ⟨fun s => ?_, fun s h => ?_, f,
      fun s h => (ite_eq_left h).trans (hf s h), hq⟩
    · split
      · exact x.reg s
      · exact .one
    · rw [ite_eq_right h]
      exact .one
  let y : A S := mk ha
  have yl (s : Spot S) (hs : s.Lit) : s.loc y = s.loc x := (loc_mk ha _).trans (ite_eq_left hs)
  have yo (s : Spot S) (hs : ¬s.Lit) : s.loc y = 1 := (loc_mk ha _).trans (ite_eq_right hs)
  have ym : y.Mute := by
    intro s
    by_cases hs : s.Lit
    · rw [yl s hs]; exact h s
    · exact y.off s hs
  have yr : bar y = y := by
    refine ext fun s => ?_
    rw [loc_bar]
    by_cases hs : s.Lit
    · rw [yl s hs, ← loc_bar, hr]
    · rw [yo s hs, map_one]
  have yn (s : Spot S) : (s.loc y).Nonzero := by
    by_cases hs : s.Lit
    · rw [yl s hs]; exact hn s hs
    · rw [yo s hs]; exact .one
  obtain ⟨v, vm, e⟩ := ym.inv yn
  refine ⟨y, v, ym, vm, yr, ?_, e, yl⟩
  have e' := congrArg bar e
  rw [map_mul, yr, map_one, mul_comm] at e'
  exact left_inv_eq_right_inv e' e

end A

end Engine

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross
