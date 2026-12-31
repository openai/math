module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Trial.MixedShot
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Trim.SquareTrimAPI
public import OAI.MathematicalPhysics.VacuumCollapse.IVTaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVSquareSafety
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Extensions.ContDiffAt
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Reading off defect variations

`Turn.commute` is how we pass from rectangular *residuals* to rectangular variations
of the *defects*. Interpolate each rectangular jet by a polynomial candidate
for the defect. The candidate is exact after adding fictitious forces; those
forces have zero rectangular jet, so this doesn't change the answer.
-/

set_option autoImplicit false
noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Filter
open scoped Topology ContDiff SmoothBranching.FastInstances

/-!
## Commuting a direction through a mixed derivative

We need this with one (real) parameter testing a return jet, and other parameters
testing sensitivity.
-/

namespace Stabilization

open Stabilization.Taylor

variable {α P F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {n : ℕ} {v : α → P} {f : P → F} {x : P} {s : Finset α}

open Fin

lemma iter_cycle (hf : ContDiffAt ℝ (n+1 : ℕ) f x) (w : Fin n → P) (e : P) :
    iteratedFDeriv ℝ (n+1) f x (cons e w) =
    iteratedFDeriv ℝ (n+1) f x (snoc w e) := by
  let u : Fin (n+1) → P := cons e w
  let rot : Fin (n+1) → Fin (n+1) := snoc succ 0
  have er : (snoc w e : Fin (n+1) → P) = fun i => u (rot i) := by
    funext i
    refine lastCases ?_ (fun j => ?_) i <;> simp [u, rot]
  rw [er, ← coeff_frame hf rot]
  refine (coeff_frame (v := u) hf id).symm.trans ?_
  congr 1
  rw [List.ofFn_succ, List.ofFn_succ' rot]
  simp [rot, List.concat_eq_append]
  exact List.perm_append_comm (l₁ := [0])

lemma mixD_cycle (hf : ContDiffAt ℝ (s.card+1 : ℕ) f x) (e : P) :
    fderiv ℝ (fun t => mixD v f t s) x e =
      mixD v (fun t => fderiv ℝ f t e) x s := by
  have h := hf.differentiableAt_iteratedFDeriv (m := s.card) (by exact_mod_cast Nat.lt_succ_self _)
  let w := fun i => v (indices s i)
  have H := h.iteratedFDeriv_succ_apply_left' (m := cons e w)
  rw [iter_cycle hf, iteratedFDeriv_succ_apply_right] at H
  simp only [snoc_last, init_snoc, tail_cons, cons_zero] at H
  refine H.symm.trans ?_
  exact (mixD_clm (ContinuousLinearMap.apply ℝ F e) (hf.fderiv_right (by simp))).symm

section Last
variable {h : P × ℝ → F} {a : ℝ}

lemma last_eq (hd : DifferentiableAt ℝ h (x, a)) :
    deriv (fun t => h (x, t)) a = fderiv ℝ h (x, a) (0, 1) :=
  (hd.hasFDerivAt.comp_hasDerivAt a
    ((hasDerivAt_const a x).prodMk (hasDerivAt_id' a))).deriv

lemma cd_last (hh : ContDiffAt ℝ (n+1 : ℕ) h (x, a)) :
    ContDiffAt ℝ n (fun z : P × ℝ => deriv (fun t => h (z.1, t)) z.2) (x, a) := by
  refine ((hh.fderiv_right (by simp)).clm_apply (contDiffAt_const (c := (0, 1)))).congr_of_eventuallyEq ?_
  filter_upwards [hh.eventually (by simp)] with z hz
  exact last_eq (hz.differentiableAt (by simp))

lemma mix_slice (hh : ContDiffAt ℝ s.card h (x, a)) :
    mixD v (fun y => h (y, a)) x s =
      mixD (fun i => (v i, 0)) h (x, a) s := by
  let L := ContinuousLinearMap.inl ℝ P ℝ
  let z := ((0 : P), a)
  have he y : z + L y = (y, a) := by simp [z, L]
  have hd : ContDiffAt ℝ s.card (fun t => h (z+t)) (L x) :=
    ContDiffAt.comp (g := h) _ (by rwa [he]) (contDiffAt_const.add contDiffAt_id)
  rw [show (fun y => h (y, a)) = (fun y => h (z + L y)) by simp_rw [he],
    mixD_pre L hd, mixD_translate, he]
  rfl

lemma mixD_deriv_last (hh : ContDiffAt ℝ (s.card+1 : ℕ) h (x, a)) :
    mixD v (fun y => deriv (fun t => h (y, t)) a) x s =
      deriv (fun t => mixD v (fun y => h (y, t)) x s) a := by
  let vv := fun i => (v i, (0 : ℝ))
  have lt : (s.card : ℕ∞ω) < (s.card+1 : ℕ) := by exact_mod_cast Nat.lt_succ_self _
  have ed : (fun t => mixD v (fun y => h (y, t)) x s) =ᶠ[𝓝 a]
      fun t => mixD vv h (x, t) s := by
    have ht : Tendsto (fun t => (x, t)) (𝓝 a) (𝓝 (x, a)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually (hh.eventually (by simp))] with t ht'
    exact mix_slice (ht'.of_le lt.le)
  have hd : DifferentiableAt ℝ (fun z => mixD vv h z s) (x, a) :=
    (hh.differentiableAt_iteratedFDeriv lt).continuousMultilinear_apply_const _
  rw [ed.deriv_eq, last_eq hd, mixD_cycle hh]
  refine (mix_slice (v := v) (cd_last hh)).trans (mixD_congr ?_)
  filter_upwards [hh.eventually (by simp)] with z hz
  exact last_eq (hz.differentiableAt (by simp))

lemma mixD_deriv2_last (hh : ContDiffAt ℝ (s.card+2 : ℕ) h (x, a)) :
    mixD v (fun y => deriv (deriv (fun t => h (y, t))) a) x s =
      deriv (deriv (fun t => mixD v (fun y => h (y, t)) x s)) a := by
  have e : (fun r => mixD v (fun y => deriv (fun t => h (y, t)) r) x s)
      =ᶠ[𝓝 a] deriv (fun t => mixD v (fun y => h (y, t)) x s) := by
    have ht : Tendsto (fun t => (x, t)) (𝓝 a) (𝓝 (x, a)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually (hh.eventually (by simp [-Nat.cast_add]))] with t ht'
    exact mixD_deriv_last (ht'.of_le (by exact_mod_cast Nat.le_succ _))
  rw [← e.deriv_eq]
  exact mixD_deriv_last (h := fun z => deriv (fun t => h (z.1, t)) z.2) (cd_last hh)

end Last

end Stabilization

/-!
## Regularity in a subspace

We need to feed a solver with inputs in a supported space when we
already know regularity into the ambient space.
-/

namespace SmoothBranching.Gauge
open SmoothBranching.Gauge.Extensions

variable {E P : Type} [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {n : ℕ} {p : Gauge E}

theorem CdAt.pullOn {f : P → E} {x : P} (hf : p.CdAt (n+1) f x)
    {s : E → Prop} (h : (p.pullOn s id).Strong)
    (hs : ∀ᶠ y in 𝓝 x, s (f y)) :
    (p.pullOn s id).CdAt n f x := by
  let := hf.strong.normed
  have u := hf.strong.valid
  have e : ofNorm.SmoothNear p (n+1) f x :=
    (u.smoothNear_tgt_iff (by rw [around_ofNorm]; exact hf.around.mono fun _ hy => u.val_up hy)).mpr
      hf.cd.smoothNear
  exact (e.pullOn h.valid (by rwa [around_ofNorm])).cdAt h (by omega)

end SmoothBranching.Gauge
/-!
## The tube gauge is Banach
-/

namespace SmoothBranching.Ha.Shop
open Stabilization.Branching.Ha Stabilization.Branching.Ha.Shop
open Set SmoothBranching.Ground Stabilization.Branching.Ground

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {c : Shop} {P : ℝ} {k : ℕ}

lemma tube_strong : (tube (E := E) c P k).Strong where
  valid := tube_valid
  sep := fun _ h => cyclic_strong.sep h.2
  complete := by
    intro f hf hc
    have hf' i := tube_mem.mp (hf i)
    obtain ⟨w, hw, h⟩ := (cyclic_strong (P := P) (k := k)).complete f
      (fun i => (hf' i).cyclic)
      (fun ε hε => (hc ε hε).imp fun _ hh i hi j hj => (hh i hi j hj).2)
    have safe (t) : c.Safe t (w t) := by
      intro z hz
      have ht : Tendsto (fun i => f i t z) atTop (𝓝 (w t z)) := by
        rw [← Gauge.around_ofNorm, Gauge.tendsto_around_iff]
        exact fun ε hε => (h ε hε).mono fun _ hi => Iso_eval hi.2 (mem_univ t) z
      exact tendsto_nhds_unique ht
        (tendsto_const_nhds.congr fun i => ((hf' i).safe t z hz).symm)
    obtain ⟨r, hw⟩ := hw
    exact ⟨w, ⟨r, safe, hw⟩, fun ε hε =>
      (h ε hε).mono fun i hi => ⟨fun t => ((hf' i).safe t).sub (safe t), hi⟩⟩

end SmoothBranching.Ha.Shop

/-!
## First two field coefficients

We will read off equations satisfied by these coefficients, pointwise
as well as in a periodic field space.
-/

namespace Stabilization

open SmoothBranching.Ground Stabilization.Branching.Ground

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linear coefficient of a field family. -/
def rate (f : ℝ → Ground E) : Ground E :=
  fun t x => deriv (f · t x) 0

/-- Quadratic coefficient. -/
def bend (f : ℝ → Ground E) : Ground E :=
  fun t x => (1/2:ℝ) • deriv (deriv (f · t x)) 0

lemma mixD_rate (f : ℝ → E) (i : Bool) :
    mixD (fun _ : Bool => 1) f 0 {i} = deriv f 0 := by
  rw [mixD_singleton]
  rfl

lemma mixD_accel (f : ℝ → E) :
    mixD (fun _ : Bool => 1) f 0 {false, true} = deriv (deriv f) 0 := by
  change iteratedDeriv 2 f 0 = _
  rw [iteratedDeriv_succ, iteratedDeriv_one]

lemma mix_rate (f : ℝ → Ground E) (i : Bool) :
    mixMap₂ (fun _ : Bool => 1) f 0 {i} = rate f := by
  funext t x
  exact mixD_rate ..

lemma mix_accel (f : ℝ → Ground E) :
    mixMap₂ (fun _ : Bool => 1) f 0 {false, true} = (2:ℝ) • bend f := by
  funext t x
  simp only [mixMap₂, mixD_accel, Pi.smul_apply, bend, smul_smul]
  norm_num

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {P : ℝ} {k n : ℕ} {f : X × ℝ → Ground E} {x : X} {a : ℝ}

lemma cyclic_last (hf : (Cyclic P k).CdAt (n+1) f (x, a)) :
    (Cyclic P k).CdAt n (fun z t y => deriv (fun s => f (z.1, s) t y) z.2) (x, a) := by
  let := hf.strong.normed
  refine hf.strong.of_lift (cd_last hf.cd) ?_
  filter_upwards [hf.eventually] with z hz
  have hs : (Cyclic P k).CdAt (n+1) (fun s => f (z.1, s)) z.2 :=
    hz.pre (contDiffAt_const.prodMk contDiffAt_id)
  have e := hs.cyclic_mixG (s := {false}) (v := fun _ => 1) (by simp)
  rw [hf.strong.mixG_eq, mixD_singleton] at e
  refine Eq.trans e ?_
  funext t y
  rw [mixMap₂, mixD_singleton]
  rfl

lemma cyclic_rate (hf : (Cyclic P k).CdAt (n+1) f (x, 0)) :
    (Cyclic P k).CdAt n (fun y => rate (fun a => f (y, a))) x :=
  (cyclic_last hf).pre (i := fun y => (y, 0)) (contDiffAt_id.prodMk contDiffAt_const)

lemma cyclic_bend (hf : (Cyclic P k).CdAt (n+2) f (x, 0)) :
    (Cyclic P k).CdAt n (fun y => bend (fun a => f (y, a))) x :=
  (cyclic_rate (cyclic_last hf)).smul (contDiffAt_const (c := (1/2:ℝ)))

variable {g : ℝ → Ground E}

lemma read_rate (hf : (Cyclic P k).CdAt 2 g 0)
    (L : Ground E →ₗ[ℝ] X) (hm : ((Cyclic P k).op Gauge.ofNorm).mem L) :
    L (rate g) = deriv (fun y => L (g y)) 0 := by
  have hs : ({false} : Finset Bool).card ≤ 2 := by decide
  have e := hf.mixD_map (v := fun _ => 1) L hm hs
  rw [mixD_rate, hf.cyclic_mixG hs, mix_rate] at e
  exact e.symm

lemma read_bend (hf : (Cyclic P k).CdAt 2 g 0)
    (L : Ground E →ₗ[ℝ] X) (hm : ((Cyclic P k).op Gauge.ofNorm).mem L) :
    L (bend g) = (1/2:ℝ) • deriv (deriv (fun y => L (g y))) 0 := by
  have hs : ({false, true} : Finset Bool).card ≤ 2 := by decide
  have e := hf.mixD_map (v := fun _ => 1) L hm hs
  rw [mixD_accel, hf.cyclic_mixG hs, mix_accel, map_smul] at e
  rw [e, smul_smul]
  norm_num

end

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma two_coeff {f : ℝ → X} {u v w : X}
    (e : ∀ᶠ x in 𝓝 0, f x = u + x • v + x^2 • w) :
    deriv f 0 = v ∧ (1/2:ℝ) • deriv (deriv f) 0 = w := by
  have e1 : deriv f =ᶠ[𝓝 0] fun x => v + (2*x) • w := by
    filter_upwards [eventually_eventually_nhds.mpr e] with x hx
    apply HasDerivAt.deriv
    have h := (((hasDerivAt_id' x).smul_const v).const_add u).add
      ((hasDerivAt_pow 2 x).smul_const w)
    simpa using h.congr_of_eventuallyEq hx
  have h := ((((hasDerivAt_id' (0:ℝ)).const_mul 2).smul_const w).const_add v).deriv
  rw [e1.eq_of_nhds, e1.deriv_eq, h, smul_smul]
  norm_num

lemma two_const {f : ℝ → X} {u : X}
    (e : ∀ᶠ x in 𝓝 0, f x = u) :
    deriv f 0 = 0 ∧ (1/2:ℝ) • deriv (deriv f) 0 = 0 :=
  two_coeff (u:=u) (by simpa using e)

lemma mixed_two
    {E F α : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : X × ℝ → E} {z : ℝ → F} {L : F →L[ℝ] E}
    {v : α → X} {s : Finset α} {r : E}
    (hh : ContDiffAt ℝ (s.card+2 : ℕ) h (0, 0)) (hz : ContDiffAt ℝ 2 z 0)
    (e : ∀ᶠ x in 𝓝 0, mixD v (fun a => h (a, x)) 0 s = L (z x) + r) :
    mixD v (fun a => deriv (fun x => h (a, x)) 0) 0 s = L (deriv z 0) ∧
    mixD v (fun a => (1/2:ℝ) • deriv (deriv (fun x => h (a, x))) 0) 0 s =
      L ((1/2:ℝ) • deriv (deriv z) 0) := by
  have e1 : deriv (fun x => mixD v (fun a => h (a, x)) 0 s) =ᶠ[𝓝 0]
      fun x => L (deriv z x) := by
    filter_upwards [eventually_eventually_nhds.mpr e, hz.eventually (by simp)] with x hx hd
    exact (((L.hasFDerivAt.comp_hasDerivAt x
      (hd.differentiableAt (by decide)).hasDerivAt).add_const r).congr_of_eventuallyEq hx).deriv
  constructor
  · rw [mixD_deriv_last (hh.of_le (by exact_mod_cast Nat.le_succ _))]
    exact e1.eq_of_nhds
  have cd := cd_last (cd_last hh)
  have hd : DifferentiableAt ℝ (deriv z) 0 :=
    ((hz.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)).clm_apply
      (differentiableAt_const _)
  have cd' : ContDiffAt ℝ s.card (fun a => deriv (deriv (fun x => h (a, x))) 0) 0 :=
    cd.comp (f := fun a => (a, 0)) _ (contDiffAt_id.prodMk contDiffAt_const)
  refine (mixD_clm ((1/2:ℝ) • ContinuousLinearMap.id ℝ E) cd').trans ?_
  rw [mixD_deriv2_last hh, map_smul, e1.deriv_eq]
  exact congrArg ((1/2:ℝ) • ·) (L.hasFDerivAt.comp_hasDerivAt _ hd.hasDerivAt).deriv

end Stabilization

/-!
## Axis and border utilities

Given supported increments of a field, we read the two coefficients
in that variable, including for its residual.
-/

open Set SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ha.Reactor Stabilization.Branching.Ha.Reactor SmoothBranching.EAlg Stabilization.Branching.EAlg
open scoped Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

lemma SmoothBranching.Gauge.Strong.op_of_finite {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup F] [Module ℝ F] {q : Gauge F}
    (h : q.Strong) (L : E →ₗ[ℝ] F) (hL : ∀ x, q.mem (L x)) :
    (ofNorm.op q).mem L := by
  let := h.normed
  let T : E →L[ℝ] h.valid.Space := LinearMap.toContinuousLinearMap {
    toFun := fun x => ⟨L x, hL x⟩
    map_add' := fun _ _ => Gauge.Valid.Space.ext (map_add ..)
    map_smul' := fun _ _ => Gauge.Valid.Space.ext (map_smul _ _ _)
  }
  exact ⟨‖T‖, norm_nonneg _, fun x _ hx =>
    h.valid.mono (T x).ball (T.le_opNorm_of_le hx)⟩

namespace Stabilization

local notation "U" => Ground (Ten ℝ)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {d k γ : ℕ} {P : ℝ} {c : Shop} {h : Cell} {t : Trim d}

lemma Trim.WireFacts.emit_op (ht : t.WireFacts c P k) :
    (Gauge.ofNorm.op (c.tube P k)).mem t.emit :=
  Shop.tube_strong.op_of_finite _ fun _ => Shop.tube_mem.mpr (ht.emit _)

lemma Trim.WireFacts.read_op [RegAPI] (ht : t.WireFacts c P k) (hk : 21 ≤ k) :
    ((Cyclic P k).op Gauge.ofNorm).mem (t.read P) := by
  obtain ⟨C, Cpos, w⟩ := Iso_wave (E := Ten ℝ) (k := k) (by omega)
  obtain ⟨D, hD⟩ := ht.regular.cost
  refine ⟨|D| * C, mul_nonneg (abs_nonneg _) Cpos.le, ?_⟩
  intro u b hu
  have hc : u.Class 1 univ := Iso_class (Iso_of_le hu.2 (by omega)) isOpen_univ
  have hw : Wave 20 univ u (C*b) :=
    Wave_of_le (w hu.2 .univ hu.1.1 hc) (le_sub_iff_add_le.mpr (by exact_mod_cast hk))
  rw [mul_assoc]
  exact (hD hw).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Wave_valid.nonneg hw))

namespace Trial

lemma tube_pair {f : X × ℝ → U}
    (hf : (Cyclic P k).CdAt 7 f (0, 0))
    (hs : ∀ᶠ p in 𝓝 (0, 0), ∀ t, c.Safe t (f p t - f (p.1, 0) t)) :
    (c.tube P k).CdAt 4 (fun a => rate (fun x => f (a, x))) 0 ∧
    (c.tube P k).CdAt 4 (fun a => bend (fun x => f (a, x))) 0 := by
  have h : ∀ᶠ a in 𝓝 0, ∀ t y, y ∈ c.inner t →
      rate (fun x => f (a, x)) t y = 0 ∧ bend (fun x => f (a, x)) t y = 0 := by
    rw [nhds_prod_eq] at hs
    filter_upwards [hs.curry]
    exact fun a ha t y hy => two_const (u := f (a, 0) t y)
      (ha.mono fun _ hp => sub_eq_zero.mp (hp t y hy))
  exact ⟨((cyclic_rate hf).of_le (by decide)).pullOn Shop.tube_strong
      (h.mono fun _ ha t y hy => (ha t y hy).1),
    (cyclic_bend hf).pullOn Shop.tube_strong (h.mono fun _ ha t y hy => (ha t y hy).2)⟩

variable [Taylor.API]

lemma cyclic_eval (hh : Firm γ P h (k+2)) {f : X → U}
    (hf : (Cyclic P (k+2)).CdAt 7 f 0) :
    (Cyclic P k).CdAt 7 (fun a => (clip γ).eval h.scene (f a)) 0 := by
  have hk : 500100 ≤ k + 2 := hh.level
  have per := hh.hub.period.scene
  have smooth := Taylor.API.smooth_cyclic γ (k := k)
    (hh.hub.shape.of_le (by exact_mod_cast Nat.le_succ (k+1))) per (by omega)
  exact hf.through cyclic_strong (smooth.wave 8 hf.mem) (by decide)

lemma field_eqn (hh : Firm γ P h k) {g : ℝ → U} (hg : (Cyclic P k).CdAt 2 g 0)
    (he : g 0 = h.u) (cd : (bend g).Class 2 univ) :
    let f := fun x => (clip γ).eval h.scene (g x)
    (clip γ).deval h.scene h.u (rate g) = rate f ∧
    (clip γ).deval h.scene h.u (bend g) = bend f + h.force2 γ (rate g) (rate g) := by
  intro f
  have hk : 500100 ≤ k := hh.level
  have mix := Taylor.API.mix_wave γ (hh.hub.shape.of_le
    (by exact_mod_cast (by omega : 2 ≤ k))) hh.hub.period.scene
  have hi := hg.cyclic_Iso (j := 3) (by omega)
  constructor
  · have e := mix.singleton (hi.of_le (by decide)) (fun _ => 1) false
    rw [mix_rate, mix_rate, he] at e
    exact e.symm
  have e := mix.pair hi (fun _ => 1) (by decide : false ≠ true)
  have smul := eqOn_univ _ _ |>.mp (((Taylor.API.wave γ).atBase hh.based).d_smul cd 2)
  rw [mix_accel, mix_accel, mix_rate, mix_rate, he, smul] at e
  have e' := congrArg ((1/2:ℝ) • ·) e
  rw [smul_add, smul_smul, smul_smul, show (1/2:ℝ) * 2 = 1 by norm_num, one_smul, one_smul] at e'
  unfold f
  rw [Cell.force2, e', add_assoc, ← add_smul]
  norm_num

variable [Trim.API]

omit [Taylor.API] in
lemma fake_defects (ht : t.Primed γ P h k) (v : V d) :
    t.fake γ P h ((0, v), (0, 0)) = (t.D1 γ P h v, t.D2 γ P h v v) := by
  have hk : 500100 ≤ k := ht.firm.level
  unfold Trim.fake
  rw [ht.uses.solve_eq (hw := ht.uses.one v) (lo := by omega)]
  simp only [zero_add]
  rw [← Trim.source, ht.uses.solve_eq (hw := ht.uses.two v v) (lo := by omega)]

lemma recover (ht : t.Primed γ P h k) {g : ℝ → U} {v : V d}
    (hg : (Cyclic P k).CdAt 2 g 0) (he : g 0 = h.u)
    (hr : h.shop.Tube P k (rate g)) (hb : h.shop.Tube P k (bend g))
    (er : t.read P (rate g) = v) (eb : t.read P (bend g) = 0)
    (z₁ z₂ : V d) :
    let f := fun x => (clip γ).eval h.scene (g x)
    t.fake γ P h ((rate f - t.emit z₁, v), (bend f - t.emit z₂, 0)) = (z₁, z₂) := by
  intro f
  have hk : 500100 ≤ k := ht.firm.level
  obtain ⟨eqr, eqb⟩ := field_eqn ht.firm hg he (hb.cd (by omega))
  have h1 : t.Holds γ P h k (rate f - t.emit z₁) v (rate g) z₁ :=
    ⟨hr, by rw [sub_add_cancel]; exact eqr, er⟩
  have h2 : t.Holds γ P h k ((bend f - t.emit z₂) + h.force2 γ (rate g) (rate g))
      0 (bend g) z₂ :=
    ⟨hb, by rw [add_right_comm, sub_add_cancel]; exact eqb, eb⟩
  simp only [Trim.fake, ht.uses.solve_eq (by omega) h1, ht.uses.solve_eq (by omega) h2]

public lemma y_square_smul (ht : t.Primed γ P h k) (a : ℝ) (v : V d) :
    t.Y₂ γ P h (a • v) (a • v) = a^2 • t.Y₂ γ P h v v := by
  have hk : 500100 ≤ k := ht.firm.level
  have cd (v) : (t.Y γ P h v).Class 2 univ :=
    (ht.uses.one v).tube.cd (by omega)
  have atBase := (Taylor.API.wave γ).atBase ht.firm.based
  have scd := cd (a • v)
  rw [map_smul] at scd
  have src : t.source γ P h (a • v) (a • v) = a^2 • t.source γ P h v v := by
    unfold Trim.source Cell.force2
    rw [map_smul, (eqOn_univ _ _).mp (atBase.d2_smul_right scd (cd v) a),
      (eqOn_univ _ _).mp (atBase.d2_swap scd (cd v)),
      (eqOn_univ _ _).mp (atBase.d2_smul_right (cd v) (cd v) a),
      smul_smul a, smul_comm, sq]
  unfold Trim.Y₂
  rw [src, ← smul_zero (a^2), ← Prod.smul_mk, map_smul, smul_zero]
  rfl

lemma axis_residual (ht : t.Primed γ P h k) {g : ℝ → U} {v : V d}
    (hg : (Cyclic P k).CdAt 2 g 0)
    (he : ∀ᶠ x in 𝓝 0, g x = h.u + x • t.Y γ P h v + x^2 • t.Y₂ γ P h v v) :
    let f := fun x => (clip γ).eval h.scene (g x)
    rate f = t.emit (t.D1 γ P h v) ∧ bend f = t.emit (t.D2 γ P h v v) := by
  have pair (s : ℝ) (y : V 3) :
      rate g s y = t.Y γ P h v s y ∧ bend g s y = t.Y₂ γ P h v v s y :=
    two_coeff (u := h.u s y) (he.mono fun _ e => congrFun (congrFun e s) y)
  have er : rate g = _ := funext fun s => funext fun y => (pair s y).1
  have eb : bend g = _ := funext fun s => funext fun y => (pair s y).2
  have hk : 500100 ≤ k := ht.firm.level
  obtain ⟨d1, d2⟩ := field_eqn ht.firm hg (by simpa using he.self_of_nhds)
    (by rw [eb]; exact (ht.uses.two v v).tube.cd (by omega))
  rw [er, (ht.uses.one v).eqn, zero_add] at d1
  rw [er, eb, (ht.uses.two v v).eqn, add_comm (t.source γ P h v v)] at d2
  exact ⟨d1.symm, (add_right_cancel d2).symm⟩

end Trial
end Stabilization

/-! ## Reading a rectangular test by recovery -/

namespace Stabilization.Trial

variable {m : ℕ}

lemma size {s : Finset (Fin 4)} : s.card ≤ 4 := by
  simpa using Finset.card_le_univ s

section
open SmoothBranching.Gauge
variable {E F X Y : Type} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Having the same rectangular jets. -/
structure Twin (j : Fin 4 → Fin m) (p : Gauge E) (f g : Space m → E) : Prop where
  left : p.CdAt 4 f 0
  right : p.CdAt 4 g 0
  jets (s) : p.mixG (dirs j) f 0 s = p.mixG (dirs j) g 0 s

namespace Twin

variable {p : Gauge E} {q : Gauge F} {j : Fin 4 → Fin m} {f g : Space m → E}

lemma refl (hf : p.CdAt 4 f 0) : Twin j p f f :=
  ⟨hf, hf, fun _ => rfl⟩

lemma const [CompleteSpace X] (x : X) : Twin j ofNorm (fun _ => x) (fun _ => x) :=
  refl (cdAt_ofNorm contDiffAt_const)

lemma pair {h k : Space m → F} (a : Twin j p f g) (b : Twin j q h k) :
    Twin j (p.prod q) (fun t => (f t, h t)) (fun t => (g t, k t)) :=
  ⟨a.left.prodMk b.left, a.right.prodMk b.right, fun _ => by
    rw [a.left.mixG_prodMk b.left size, a.right.mixG_prodMk b.right size, a.jets, b.jets]⟩

lemma through {Φ : E → F} {n : ℕ} (a : Twin j p f g)
    (hq : q.Strong) (hΦ : p.SmoothNear q n Φ (f 0)) (hn : 4 < n) :
    Twin j q (fun t => Φ (f t)) (fun t => Φ (g t)) := by
  have e := a.jets ∅
  rw [a.left.mixG_empty, a.right.mixG_empty] at e
  exact ⟨a.left.through hq hΦ hn, a.right.through hq (e ▸ hΦ) hn,
    fun _ => a.left.mixG_through_congr a.right hq hΦ hn size (fun _ _ => a.jets _)⟩

lemma extract {u v : Space m → X} (a : Twin j ofNorm u v) (L : X →L[ℝ] Y) :
    fourth j (fun t => L (u t)) = fourth j (fun t => L (v t)) := by
  unfold fourth
  rw [mixD_clm L (a.left.of_le size).contDiffAt, mixD_clm L (a.right.of_le size).contDiffAt,
    ← a.left.mixG_ofNorm size, ← a.right.mixG_ofNorm size, a.jets]

end Twin
end

local notation "U" => Ground (Ten ℝ)
variable {d k γ : ℕ} {P : ℝ} {c : Shop} {h : Cell} {t : Trim d}
  {G : Space m × ℝ → U} {v : V d} {z : Readout m d}

lemma synthesize {R : Space m → U} (j : Fin 4 → Fin m)
    (hw : t.WireFacts c P k) (hr : (c.tube P k).CdAt 4 R 0)
    {v₀ : V d} (h0 : R 0 = t.emit v₀)
    (w : Finset (Fin 4) → V d)
    (hs : ∀ s, s.Nonempty → mixMap₂ (dirs j) R 0 s = t.emit (w s)) :
    ∃ D : Space m → V d, fourth j D = w Finset.univ ∧
      Twin j (c.tube P k) (fun _ => 0) (fun a => R a - t.emit (D a)) := by
  let D := bundle j fun _ s => if s = ∅ then v₀ else w s
  have cd : Gauge.ofNorm.CdAt 4 D 0 := Gauge.cdAt_ofNorm (cd_bundle _).contDiffAt
  have e s : mixD (dirs j) D 0 s = _ := mixD_bundle j j (fun _ _ _ _ => rfl) s
  have ce := cd.map Shop.tube_strong _ hw.emit_op
  refine ⟨D, by rw [fourth, e, ite_eq_right (by decide)], hr.strong.cdAt_zero, hr.sub ce, fun s => ?_⟩
  rw [Gauge.mixG_zero, hr.mixG_sub ce size, cd.mixG_map Shop.tube_strong _ hw.emit_op size,
    cd.mixG_ofNorm size, e, eq_comm, sub_eq_zero]
  split
  · subst s
    rw [hr.mixG_empty, h0]
  · have op : ((c.tube (E := Ten ℝ) P k).op (Cyclic P k)).mem id :=
      ⟨1, zero_le_one, fun _ _ h => by simpa using h.2⟩
    rw [← hr.mixG_change cyclic_strong op size, (hr.change cyclic_strong op).cyclic_mixG size]
    exact hs s (Finset.nonempty_iff_ne_empty.mpr ‹_›)

lemma mixed_axis {F : Space m × ℝ → U} (cd : (Cyclic P k).CdAt 7 F 0)
    {j : Fin 4 → Fin m} {s : Finset (Fin 4)}
    {z : ℝ → V d} (hz : ContDiffAt ℝ 2 z 0)
    (e : ∃ r : U, ∀ᶠ x in 𝓝 0, mixMap₂ (dirs j) (fun a => F (a, x)) 0 s =
      t.emit (z x) + r) :
    mixMap₂ (dirs j) (fun a => rate (fun x => F (a, x))) 0 s = t.emit (deriv z 0) ∧
    mixMap₂ (dirs j) (fun a => bend (fun x => F (a, x))) 0 s =
      t.emit ((1/2:ℝ) • deriv (deriv z) 0) := by
  obtain ⟨r, e⟩ := e
  let L (u : ℝ) (y : V 3) : V d →L[ℝ] Ten ℝ :=
    LinearMap.toContinuousLinearMap <|
      (LinearMap.proj y).comp <| (LinearMap.proj u).comp t.emit
  have hh := cd.of_le ((Nat.add_le_add_right (size (s := s)) 2).trans (by decide))
  have pair (u y) := mixed_two (s := s) (v := dirs j) (L := L u y) (r := r u y)
    (hh.cyclic_contDiffAt u y) hz (e.mono fun _ hx => congrFun (congrFun hx u) y)
  exact ⟨funext fun u => funext fun y => (pair u y).1,
    funext fun u => funext fun y => (pair u y).2⟩

variable [Trim.API]

lemma transfer {j : Fin 4 → Fin m}
    (ht : t.Turn γ P h k)
    {q : Space m → _} (cd : (dialGauge P k).CdAt 4 q 0) (eq : q 0 = h.dial)
    {r b : Space m → U} {D E : Space m → V d}
    (hr : Twin j (h.shop.tube P k) (fun _ => 0) r)
    (hb : Twin j (h.shop.tube P k) (fun _ => 0) b)
    (hrec : ∀ᶠ a in 𝓝 0, t.Primed γ P (h.edit (q a)) (k-1) →
      t.fake γ P (h.edit (q a)) ((r a, v), (b a, 0)) = (D a, E a)) :
    fourth j (fun a => t.D1 γ P (h.edit (q a)) v) = fourth j D ∧
    fourth j (fun a => t.D2 γ P (h.edit (q a)) v v) = fourth j E := by
  have tend := Gauge.tendsto_around_iff.mpr cd.tendsto
  rw [eq] at tend
  have prime := tend.eventually ht.primed
  have l := prime.mono fun _ p => fake_defects p v
  have r := prime.mp hrec
  have twin := (Twin.refl cd).pair
    ((hr.pair (Twin.const v)).pair (hb.pair (Twin.const (0 : V d))))
  have smooth := ht.fake v
  rw [← eq] at smooth
  have out := twin.through Gauge.ofNorm_strong smooth (by decide)
  constructor
  · refine Eq.trans ?_ ((out.extract (.fst ..)).trans ?_)
    · exact mixD_congr (l.mono fun _ hl => congrArg Prod.fst hl.symm)
    · exact mixD_congr (r.mono fun _ hr => congrArg Prod.fst hr)
  · refine Eq.trans ?_ ((out.extract (.snd ..)).trans ?_)
    · exact mixD_congr (l.mono fun _ hl => congrArg Prod.snd hl.symm)
    · exact mixD_congr (r.mono fun _ hr => congrArg Prod.snd hr)

variable [Taylor.API] [Ground.RegAPI]

lemma recovery
    (cd : (Cyclic P k).CdAt 7 G 0)
    (hs : ∀ᶠ p in 𝓝 (0, 0), (∀ s, h.shop.Safe s ((G p - G (p.1, 0)) s)) ∧
      t.read P (G p - G (p.1, 0)) = p.2 • v)
    (D E : Space m → V d) :
    ∀ᶠ a in 𝓝 0,
      let h' := { h with u := G (a, 0) }
      let f := fun x => (clip γ).eval h.scene (G (a, x))
      t.Primed γ P h' k →
      t.fake γ P h' ((rate f - t.emit (D a), v), (bend f - t.emit (E a), 0)) = (D a, E a) := by
  obtain ⟨r, b⟩ := tube_pair (c := h.shop) cd (hs.mono fun _ h => h.1)
  have each : ∀ᶠ a in 𝓝 0, (Cyclic P k).CdAt 2 (fun x => G (a, x)) 0 := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually cd.eventually]
    exact fun _ ca => (ca.of_le (by decide)).pre (contDiffAt_const.prodMk contDiffAt_id)
  rw [nhds_prod_eq] at hs
  filter_upwards [each, r.around, b.around, hs.curry] with a ca ra ba sa
  intro h' f ht
  have hk : 500100 ≤ k := ht.firm.level
  have op := (ht.wired.wires (by omega) ht.firm.hub.one).read_op (by omega)
  have e : t.read P (rate (fun x => G (a, x))) = v ∧
      t.read P (bend (fun x => G (a, x))) = 0 := by
    rw [read_rate ca _ op, read_bend ca _ op]
    apply two_coeff (u := t.read P (G (a, 0)))
    filter_upwards [sa] with x hx
    rw [smul_zero, add_zero, add_comm, ← sub_eq_iff_eq_add, ← map_sub]
    exact hx.2
  exact recover ht ca rfl (Shop.tube_mem.mp ra) (Shop.tube_mem.mp ba) e.1 e.2 _ _

/-- Formula for the fourth variations of both defects, for the same input. -/
public theorem Turn.commute
    (turn : Turn γ P h (t.read P) t.emit v (t.Y γ P h v) (t.Y₂ γ P h v v) (k+2) G z)
    (ht : t.Primed γ P h (k+2)) (hs : Strong γ P h k) (lo : HubLevel (k-1))
    (j : Fin 4 → Fin m) :
    fourth j (fun a => t.D1 γ P { h with u := G (a, 0) } v) =
      deriv (z j Finset.univ) 0 ∧
    fourth j (fun a => t.D2 γ P { h with u := G (a, 0) } v v) =
      (1/2:ℝ) • deriv (deriv (z j Finset.univ)) 0 := by
  have hk : 500100 ≤ k := hs.level
  have primed := ht.uses.of_le hs.level (by omega)
  have wire := primed.wired.wires (by omega) ht.firm.hub.one

  -- Synthesize defects for which we have the equation in jets.
  obtain ⟨e₁, e₂⟩ := axis_residual ht
    (g := fun x => G (0, x))
    ((turn.cd.of_le (by decide)).pre (i := fun x => (0, x))
      (contDiffAt_const.prodMk contDiffAt_id))
    turn.base
  have cd := cyclic_eval ht.firm turn.cd
  obtain ⟨r, b⟩ := tube_pair cd (turn.supported.mono fun _ h => ht.firm.eval_safe h.1)
  have pair s hs := mixed_axis cd (turn.readout j s hs) (turn.residual j s hs)
  obtain ⟨D, d, t₁⟩ := synthesize j wire r e₁ (fun s => deriv (z j s) 0)
    (fun s hs => (pair s hs).1)
  obtain ⟨E, e, t₂⟩ := synthesize j wire b e₂ (fun s => (1/2:ℝ) • deriv (deriv (z j s)) 0)
    (fun s hs => (pair s hs).2)

  -- Recover them as defects with fictitious sources.
  have T := primed.uses.turn lo hs
  obtain ⟨_, _, mem⟩ := T.D1.mem
  have q : (dialGauge P k).CdAt 4 (fun a => (G (a, 0), h.dial.2)) 0 :=
    (((turn.cd.cyclic_weaken (by omega)).of_le (by decide)).pre (i := fun a => (a, 0))
      (contDiffAt_id.prodMk contDiffAt_const)).prodMk
      (cyclic_strong.cdAt_const ⟨_, mem⟩)
  rw [← d, ← e]
  exact transfer T q
    (Prod.ext (by simpa [axis, Cell.dial] using turn.base.self_of_nhds) rfl)
    t₁ t₂ (recovery (turn.cd.cyclic_weaken (by omega)) turn.supported D E)

end Stabilization.Trial

end

end OAI.MathematicalPhysics.VacuumCollapse
