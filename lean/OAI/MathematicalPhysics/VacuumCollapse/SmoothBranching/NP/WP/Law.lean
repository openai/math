module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.WP.Background
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.NewsConeWave
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESlicedPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.RRays

/-!
# Modified wave equation

We solve for a perturbation `u` of the connection coefficients in the
reference frame. Near the body, this is just the geometric reduced wave
equation in perturbation form. Elsewhere we switch off the nonlinearities
and the gauge force, and still farther out deform the equation to a flat
wave equation.

The details of switching matter in late-scale estimates. Here we use a
divided-difference trick, freezing the nonlinear amplitude `a` when
differencing. Schematically, allowing also a gauge forcing `k`:

    [ R(w + a u; h + a² k) - R(w; h) ] / a

This form has exactly the coordinate and scaling laws of `R`. Also, the
linearization at the origin in `u, ∇u` is unchanged, so triangularity at
flat models continues right through the transition.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.WP

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

@[expose] public section
noncomputable section
open SmoothBranching.Extensions NP.Extensions

open Cartan Ultra Reduction _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-! ## The profile -/

abbrev Hess := Fin 4 → Fin 4 → WVal
abbrev Env := Pack × Hess

def contract (g : Mat 4 4) (m : Hess) : WVal := ∑ i, ∑ j, g i j • m i j

def input (k : HJet) (u : WJet) : Env :=
  (((0, k), u), 0)

def frame (e : Env) : Mat 4 4 := e.1.1.1.1

def metricAt (e : Env) : WVal → Mat 4 4 := pert (frame e) e.1.2.1

def OK (e : Env) (u : WVal) : Prop := RegularPair (frame e) (e.1.2.1 + u)

def cov (ψ : ℝ) (e : Env) (a : ℝ) (u : WVal) : Mat 4 4 :=
  flatten (1 - ψ) (metricAt e (a • u))

def principal (ψ : ℝ) (e : Env) (a : ℝ) (u : WVal) : Mat 4 4 :=
  (cov ψ e a u)⁻¹

section
variable [Profile]

def symbol (e : Env) : WVal := contract (inverse (frame e) e.1.2.1) e.2 + low e.1

def source (ψ : ℝ) (e : Env) (a : ℝ) (k : HJet) (u : WJet) : WVal :=
  (-ψ) • deltaQ symbol e a (input (a • k) u)

end

lemma input_zero : input 0 0 = 0 := rfl
lemma input_smul (c : ℝ) (k : HJet) (u : WJet) :
    input (c • k) (c • u) = c • input k u := by
  simp only [input, Prod.smul_mk, smul_zero]

lemma input_add (k k' : HJet) (u u' : WJet) :
    input (k + k') (u + u') = input k u + input k' u' := by
  simp [input]

section
variable [Profile]

lemma source_zero (ψ e a) : source ψ e a 0 0 = 0 := by
  rw [source, smul_zero, input_zero, deltaQ]; split <;> simp

lemma source_inactive (ψ e k) (u v : WJet) (t : ℝ) :
    source ψ e 0 k (u + t • v) = source ψ e 0 k u + t • source ψ e 0 k v := by
  have h : input 0 (u + t • v) = input 0 u + t • input 0 v := by
    rw [← input_smul, ← input_add, smul_zero, add_zero]
  simp only [source, deltaQ_zero, zero_smul, h, map_add, map_smul, smul_add]
  rw [smul_comm (-ψ) t]

lemma source_radial (ψ e a) (u : WJet) (t : ℝ) :
    source ψ e a 0 (t • u) = t • source ψ e (a*t) 0 u := by
  by_cases ht : t = 0
  · rw [ht, zero_smul, source_zero, zero_smul]
  have h : input 0 (t • u) = t • input 0 u := by rw [← input_smul, smul_zero]
  simp only [source, smul_zero, h]
  rw [smul_comm t (-ψ)]
  congr 1
  by_cases ha : a = 0
  · rw [ha, zero_mul, deltaQ_zero, deltaQ_zero, map_smul]
  apply smul_right_injective WVal ha
  beta_reduce
  rw [smul_deltaQ, smul_smul, smul_smul, smul_deltaQ]

end

lemma ok_zero (e : Env) : OK e 0 ↔ RegularPair (frame e) e.1.2.1 :=
  by rw [OK, add_zero]

lemma ok_step {e : Env} {a : ℝ} {u : WJet} (h : OK e (a • u.1)) (k) :
    OK (e + a • input k u) 0 := by
  rw [ok_zero, show frame _ = frame e + a • 0 from rfl, smul_zero, add_zero]
  exact h

lemma principal_full (e : Env) (a : ℝ) (u : WVal) :
    principal 1 e a u = inverse (frame e) (e.1.2.1 + a • u) := by
  rw [principal, cov, sub_self, flatten_zero]; rfl

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {ψ a : E → ℝ} {e : E → Env} {k : E → HJet}

lemma cd_metricAt {u : E → WVal}
    (he : ContDiffAt ℝ ∞ e x) (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun x => metricAt (e x) (u x)) x :=
  cd_pert he.fst.fst.fst.fst he.fst.snd.fst hu

lemma cd_cov {u : E → WVal}
    (hp : ContDiffAt ℝ ∞ ψ x) (he : ContDiffAt ℝ ∞ e x) (ha : ContDiffAt ℝ ∞ a x)
    (hu : ContDiffAt ℝ ∞ u x) :
    ContDiffAt ℝ ∞ (fun x => cov (ψ x) (e x) (a x) (u x)) x :=
  flatten_smooth.contDiffAt.comp _ ((contDiffAt_const.sub hp).prodMk
    (cd_metricAt he (ha.smul hu)))

lemma cd_principal {u : E → WVal}
    (hp : ContDiffAt ℝ ∞ ψ x) (he : ContDiffAt ℝ ∞ e x) (ha : ContDiffAt ℝ ∞ a x)
    (hu : ContDiffAt ℝ ∞ u x)
    (hd : (cov (ψ x) (e x) (a x) (u x)).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => principal (ψ x) (e x) (a x) (u x)) x :=
  (cd_cov hp he ha hu).matrix_inv hd

lemma cd_contract {g : E → Mat 4 4} {m : E → Hess}
    (hg : ContDiffAt ℝ ∞ g x) (hm : ContDiffAt ℝ ∞ m x) :
    ContDiffAt ℝ ∞ (fun x => contract (g x) (m x)) x :=
  ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
    (hg.matrix_elem i j).smul (contDiffAt_pi.mp (contDiffAt_pi.mp hm i) j)

variable [Profile] [ProfileAPI]

lemma cd_symbol {e} (h : OK e 0) : ContDiffAt ℝ ∞ symbol e := by
  replace h := (ok_zero _).mp h
  exact (cd_contract (cd_inverse contDiffAt_fst.fst.fst.fst
    contDiffAt_fst.snd.fst h) contDiffAt_snd).add ((ProfileAPI.cd_low h).comp _ contDiffAt_fst)

lemma cd_source {u : E → WJet}
    (hp : ContDiffAt ℝ ∞ ψ x) (he : ContDiffAt ℝ ∞ e x) (ha : ContDiffAt ℝ ∞ a x)
    (hk : ContDiffAt ℝ ∞ k x) (hu : ContDiffAt ℝ ∞ u x)
    (h : OK (e x) 0) (h' : OK (e x) (a x • (u x).1)) :
    ContDiffAt ℝ ∞ (fun x => source (ψ x) (e x) (a x) (k x) (u x)) x := by
  have hv : ContDiffAt ℝ ∞ (fun x => input (a x • k x) (u x)) x :=
    ((contDiffAt_const.prodMk (ha.smul hk)).prodMk hu).prodMk contDiffAt_const
  exact hp.neg.smul (cd_deltaQ he ha hv (cd_symbol h) (cd_symbol (ok_step h' _)))

end

lemma ray {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x : E} (hf : DifferentiableAt ℝ f x) (v : E) :
    HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  apply HasFDerivAt.comp_hasDerivAt _ _ h
  simpa only [zero_smul, add_zero] using hf.hasFDerivAt

def flatEnv (b : Mat 4 4) (w : WVal) : Env := (constantPack b w, 0)

section
variable [Profile] [ProfileAPI]

lemma source_lin (ψ : ℝ) {e} (h : OK e 0) (a : ℝ) (v : WJet) :
    fderiv ℝ (source ψ e a 0) 0 v = (-ψ) • fderiv ℝ symbol e (input 0 v) := by
  have hl : ContDiffAt ℝ ∞ (source ψ e a 0) 0 :=
    cd_source contDiffAt_const contDiffAt_const contDiffAt_const contDiffAt_const
      contDiffAt_id h (by simpa using h)
  have hr : ContDiffAt ℝ ∞ (fun t : ℝ => source ψ e (a*t) 0 v) 0 :=
    cd_source contDiffAt_const contDiffAt_const (contDiffAt_const.mul contDiffAt_id)
      contDiffAt_const contDiffAt_const h (by simpa using h)
  have h1 := ray (di hl) v
  simp only [zero_add, source_radial] at h1
  have h2 := (hasDerivAt_id' (0:ℝ)).smul (di hr).hasDerivAt
  simpa only [mul_zero, zero_smul, zero_add, one_smul, source, deltaQ_zero] using h1.unique h2

lemma symbol_flat {b w} (hr : RegularPair b w) (v : WJet) :
    fderiv ℝ symbol (flatEnv b w) (input 0 v) = fderiv ℝ low (constantPack b w) (0, v) := by
  have he := (ok_zero (flatEnv b w)).mpr hr
  have hs (t : ℝ) :
      symbol (flatEnv b w + t • input 0 v) = low (constantPack b w + t • (0, v)) := by
    rw [symbol, show (flatEnv b w + t • input 0 v).2 = (0 : Hess) + t • 0 from rfl]
    simp only [smul_zero, add_zero, contract, Pi.zero_apply, Finset.sum_const_zero, zero_add]
    rfl
  have h := ray (di (cd_symbol he)) (input 0 v)
  simp only [hs] at h
  exact h.unique (ray (di (ProfileAPI.cd_low (p := constantPack b w) hr)) (0, v))

lemma source_triangular {b w} (hr : RegularPair b w)
    (hw : ∀ d : ℝ, 0 < d → scaleW d w = w)
    (ψ a : ℝ) (i : Slot) (v : WJet)
    (hv : ∀ k : Slot, grade i < grade k → v.1 k = 0 ∧ ∀ j, v.2 j k = 0) :
    fderiv ℝ (source ψ (flatEnv b w) a 0) 0 v i = 0 := by
  rw [source_lin _ ((ok_zero (flatEnv b w)).mpr hr), symbol_flat hr, Pi.smul_apply,
    ProfileAPI.triangular hr hw i v hv, smul_zero]

end

/-! ## The divided difference law -/

def env (b : BField) (w : WField) (h : HField) (x : V 4) : Env :=
  (pack b w h x, fun i j => pd i (pd j w) x)

def firstJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : V 4 → E) (x : V 4) := (u x, grad u x)

lemma cd_env {b w h x} (h0 : FieldsAt b w h x) :
    ContDiffAt ℝ ∞ (env b w h) x :=
  (cd_pack h0.cdB h0.cdW h0.cdH).prodMk (contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
    (h0.cdW.pd (m := ∞) j le_rfl).pd i le_rfl)

lemma cd_firstJet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : V 4 → E} {x} (hu : ContDiffAt ℝ ∞ u x) : ContDiffAt ℝ ∞ (firstJet u) x :=
  hu.prodMk (cd_grad hu)

structure Sys where
  b : BField
  w : WField
  h : HField
  k : HField
  u : WField

namespace Sys

variable (s : Sys)

def ambient := env s.b s.w s.h

def plusW (a : ℝ) : WField := fun x => s.w x + a • s.u x
def plusH (a : ℝ) : HField := fun x => s.h x + a • a • s.k x

def base : WField := residual s.b s.w s.h
def shifted (a : ℝ) : WField := residual s.b (s.plusW a) (s.plusH a)

def B (ψ a : ℝ) (x : V 4) : Mat 4 4 :=
  principal ψ (s.ambient x) a (s.u x)

def box (ψ a : ℝ) (x : V 4) : WVal :=
  wavePrincipal (s.B ψ a x) s.u x

def op [Profile] (ψ a : ℝ) (x : V 4) : WVal :=
  s.box ψ a x - source ψ (s.ambient x) a (firstJet s.k x) (firstJet s.u x)

structure Good (a : ℝ) (x : V 4) : Prop where
  base : FieldsAt s.b s.w s.h x
  ck : ContDiffAt ℝ ∞ s.k x
  cu : ContDiffAt ℝ ∞ s.u x
  reg : RegularPair (s.b x) (s.plusW a x)

namespace Good

variable {s} {a : ℝ} {x : V 4} (hs : s.Good a x)
include hs

lemma nearby : ∀ᶠ t in 𝓝 a, s.Good t x := by
  have hc : ContinuousAt (fun t => (s.b x, s.plusW t x)) a :=
    continuousAt_const.prodMk (continuousAt_const.add (continuousAt_id.smul continuousAt_const))
  filter_upwards [hc (isOpen_reg.mem_nhds hs.reg)] with t ht
  exact ⟨hs.base, hs.ck, hs.cu, ht⟩

lemma fields : FieldsAt s.b (s.plusW a) (s.plusH a) x :=
  ⟨hs.reg, hs.base.cdB, hs.base.cdW.add ((contDiffAt_const (c := a)).smul hs.cu),
    hs.base.cdH.add ((contDiffAt_const (c := a)).smul ((contDiffAt_const (c := a)).smul hs.ck))⟩

lemma pack_plus :
    pack s.b (s.plusW a) (s.plusH a) x =
      (s.ambient x + a • input (a • firstJet s.k x) (firstJet s.u x)).1 := by
  unfold pack plusW plusH
  have hu : DifferentiableAt ℝ (fun y => a • s.u y) x :=
    (differentiableAt_const a).smul (di hs.cu)
  have hk : DifferentiableAt ℝ (fun y => a • a • s.k y) x :=
    (differentiableAt_const a).smul ((differentiableAt_const a).smul (di hs.ck))
  rw [grad_add (di hs.base.cdW) hu, grad_add (di hs.base.cdH) hk]
  simp only [grad_const_smul]
  refine Prod.ext ?_ rfl
  refine Prod.ext ?_ rfl
  change _ = bJet s.b x + a • 0
  rw [smul_zero, add_zero]

variable [Profile] [ProfileAPI]

lemma base_eq : s.base x = symbol (s.ambient x) :=
  ProfileAPI.wave hs.base

lemma shifted_eq :
    s.shifted a x = a • s.box 1 a x +
      symbol (s.ambient x + a • input (a • firstJet s.k x) (firstJet s.u x)) := by
  have h2 : (2 : ℕ∞ω) ≤ ∞ := by decide
  have hu : ContDiffAt ℝ 2 (fun y => a • s.u y) x :=
    (contDiffAt_const (c := a)).smul (hs.cu.of_le h2)
  rw [shifted, ProfileAPI.wave hs.fields, symbol, ← hs.pack_plus]
  rw [box, show s.B 1 a x = inverse (s.b x) (s.plusW a x) from principal_full _ _ _]
  rw [frame, ← hs.pack_plus,
      show (s.ambient x + a • input (a • firstJet s.k x) (firstJet s.u x)).2 =
        (s.ambient x).2 from show (s.ambient x).2 + a • 0 = _ by rw [smul_zero, add_zero]]
  unfold plusW
  rw [wavePrincipal_add _ (hs.base.cdW.of_le h2) hu, wavePrincipal_const_smul,
    add_comm (wavePrincipal _ s.w _), add_assoc]
  rfl

lemma smul_op :
    a • s.op 1 a x = s.shifted a x - s.base x := by
  rw [op, source, neg_smul, one_smul, sub_neg_eq_add, smul_add, smul_deltaQ,
    hs.shifted_eq, hs.base_eq, add_sub_assoc]

lemma cont_op : ContinuousAt (fun t => s.op 1 t x) a := by
  have hd : (cov 1 (s.ambient x) a (s.u x)).det ≠ 0 := by
    rw [cov, sub_self, flatten_zero]
    exact hs.reg.2
  have hp : ContDiffAt ℝ ∞ (fun t => s.B 1 t x) a :=
    cd_principal contDiffAt_const contDiffAt_const contDiffAt_id contDiffAt_const hd
  have hw : ContDiffAt ℝ ∞ (fun t => s.box 1 t x) a :=
    cd_contract hp (contDiffAt_const (c := fun i j => pd i (pd j s.u) x))
  have hc : ContDiffAt ℝ ∞ (fun t => s.op 1 t x) a :=
    hw.sub (cd_source contDiffAt_const contDiffAt_const contDiffAt_id
      contDiffAt_const contDiffAt_const ((ok_zero _).mpr hs.base.reg) hs.reg)
  exact hc.continuousAt

lemma transport {t : Sys} {y} (ht : t.Good a y) (L : WVal →L[ℝ] WVal)
    (h0 : t.base y = L (s.base x))
    (h1 : ∀ b, s.Good b x → t.shifted b y = L (s.shifted b x)) :
    t.op 1 a y = L (s.op 1 a x) := by
  have h (b) (hb : b ≠ 0) (hs : s.Good b x) (ht : t.Good b y) :
      t.op 1 b y = L (s.op 1 b x) := by
    apply smul_right_injective WVal hb
    beta_reduce
    rw [← map_smul, hs.smul_op, ht.smul_op, h0, h1 b hs, map_sub]
  by_cases ha : a = 0
  · subst a
    refine tendsto_nhds_unique_of_eventuallyEq
      (ht.cont_op.continuousWithinAt (s := {0}ᶜ))
      (L.continuous.continuousAt.comp hs.cont_op).continuousWithinAt ?_
    filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds hs.nearby,
      eventually_nhdsWithin_of_eventually_nhds ht.nearby] with b hb hs ht
    exact h b hb hs ht
  · exact h a ha hs ht

end Good

lemma op_eq [Profile] (ψ a x) :
    s.op ψ a x = s.box ψ a x + ψ • (s.op 1 a x - s.box 1 a x) := by
  rw [op, op, source, source, neg_smul, neg_smul, one_smul,
      sub_neg_eq_add, sub_neg_eq_add, add_sub_cancel_left]

/-! ### Coordinates -/

def chart (F : V 4 → V 4) : Sys :=
  ⟨pullB s.b F, s.w ∘ F, s.h ∘ F, s.k ∘ F, s.u ∘ F⟩

lemma chart_id : s.chart id = s := by
  have e : pullB s.b id = s.b := by
    funext x
    rw [pullB, jacmat_id, mul_one]; rfl
  rw [chart, e]
  rfl

section
variable [ReducedAPI]
    {s} {F : V 4 → V 4} {a : ℝ} {x : V 4}
    (hs : s.Good a (F x)) (hf : ChartAt F x)
include hs hf

lemma Good.chart : (s.chart F).Good a x :=
  ⟨(ReducedAPI.pull hs.base hf.cd hf.det).1, hs.ck.comp _ hf.cd, hs.cu.comp _ hf.cd,
    (ReducedAPI.pull hs.fields hf.cd hf.det).1.reg⟩

lemma op_chart [Profile] [ProfileAPI] :
    (s.chart F).op 1 a x = s.op 1 a (F x) :=
  hs.transport (hs.chart hf) (ContinuousLinearMap.id ℝ _)
    (ReducedAPI.pull hs.base hf.cd hf.det).2.2
    (fun _ hs => (ReducedAPI.pull hs.fields hf.cd hf.det).2.2)

end

def scaled (d : ℝ) : Sys :=
  ⟨zoom d s.b, zoomW d s.w, zoomH d s.h, zoomH d s.k, zoomW d s.u⟩

lemma B_scaled (ψ d a x) : (s.scaled d).B ψ a x = s.B ψ a (d • x) := by
  simp only [B, principal, cov]
  change (flatten _ (pert _ (scaleW d _) (a • scaleW d _)))⁻¹ = _
  rw [← (lin_scaleW d).map_smul, pert_scale]
  rfl

lemma scaled_plusW (d a) : (s.scaled d).plusW a = zoomW d (s.plusW a) := by
  funext x
  simp only [plusW, scaled, zoomW, zoom, (lin_scaleW d).map_add, (lin_scaleW d).map_smul]

lemma scaled_plusH (d a) : (s.scaled d).plusH a = zoomH d (s.plusH a) := by
  funext x
  simp only [plusH, scaled, zoomH, zoom, (lin_scaleH d).map_add, (lin_scaleH d).map_smul]

lemma wave_zoom {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : V 4 → E} {x} {d : ℝ} (hu : ContDiffAt ℝ ∞ u (d • x)) (g) :
    wavePrincipal g (zoom d u) x = d ^ 2 • wavePrincipal g u (d • x) := by
  simp only [wavePrincipal, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : pd j (zoom d u) =ᶠ[𝓝 x] d • zoom d (pd j u) :=
    ((cd_dil d x).continuousAt.eventually (evdi hu)).mono fun _ h => pd_zoom h j
  rw [h.pd_eq, pd_const_smul, pd_zoom (di (hu.pd j le_rfl)), ← mul_smul d d, ← sq,
    smul_comm (d^2)]

lemma wave_zoomW {u : WField} {x} {d : ℝ} (hu : ContDiffAt ℝ ∞ u (d • x)) (g) :
    wavePrincipal g (zoomW d u) x = d ^ 2 • scaleW d (wavePrincipal g u (d • x)) := by
  rw [show zoomW d u = fun y => (lin_scaleW d).realCLM (zoom d u y) from rfl,
    wavePrincipal_clm _ _ ((cd_zoom hu).of_le (by decide)), wave_zoom hu, map_smul]
  rfl

section
variable [ReducedAPI] {s} {d : ℝ} {a : ℝ} {x : V 4}
    (hs : s.Good a (d • x)) (hd : 0 < d)
include hs hd

lemma Good.scaled : (s.scaled d).Good a x := by
  refine ⟨(ReducedAPI.scaling hd hs.base).1, cd_scaleH contDiffAt_const (cd_zoom hs.ck),
    cd_scaleW contDiffAt_const (cd_zoom hs.cu), ?_⟩
  rw [scaled_plusW]
  exact (ReducedAPI.scaling hd hs.fields).1.reg

lemma op_scaled [Profile] [ProfileAPI] (ψ) :
    (s.scaled d).op ψ a x = d ^ 2 • scaleW d (s.op ψ a (d • x)) := by
  let L := d ^ 2 • (lin_scaleW d).realCLM
  have h : (s.scaled d).op 1 a x = L (s.op 1 a (d • x)) := by
    refine hs.transport (hs.scaled hd) L (ReducedAPI.scaling hd hs.base).2.2 ?_
    intro b hs'
    rw [shifted, scaled_plusW, scaled_plusH]
    exact (ReducedAPI.scaling hd hs'.fields).2.2
  have he (p) : (s.scaled d).box p a x = L (s.box p a (d • x)) := by
    rw [box, B_scaled]
    exact wave_zoomW hs.cu _
  change _ = L _
  rw [op_eq, s.op_eq ψ, h, he, he, map_add, map_smul, map_sub]

end
end Sys

/-! ## Global law -/

structure Seed where
  w : WField
  v : WField
  h : HField

variable {r : Rig}

abbrev Seed.Spec (r : Rig) (σ : Seed) : Prop :=
  Prepared r σ.w σ.v σ.h

def Seed.k (r : Rig) (σ : Seed) : HField := σ.h - r.h0
def Seed.trace (r : Rig) (σ : Seed) : WField := σ.v - r.w0

def Seed.sys (r : Rig) (σ : Seed) (u : WField) : Sys :=
  ⟨r.b, r.w0, r.h0, σ.k r, u⟩

structure Small (r : Rig) (σ : Hy Seed) (ε : Hy ℝ) : Prop where
  pos : Ev (0 < ε)
  tiny : ε ≺ 1
  prep : PrepBounds r ε σ.v σ.h

abbrev env0 (r : Rig) : V 4 → Env := env r.b r.w0 r.h0

namespace Buffer
open Ultra.Extensions

variable (P : Buffer r)

def g (z : V 4) (u : WVal) : Mat 4 4 :=
  cov (P.ψ z) (env0 r z) (P.amp z u) u

def gY (y : V 4) (u : WVal) : Mat 4 4 :=
  pertY r y (P.amp (r.YZ y) u • u)

def rhs [Profile] (σ : Seed) (z : V 4) (u : WJet) : WVal :=
  source (P.ψ z) (env0 r z) (P.amp z u.1) (firstJet (σ.k r) z) u

def wave [Profile] (σ : Seed) : ConeWave WVal where
  B z u := (P.g z u)⁻¹
  G z u du := P.rhs σ z (u, du)
  c := P.c
  v := σ.w - r.w0

abbrev Short [Profile] (σ : Seed) := (P.wave σ).Short

lemma residual_eq [Profile] (σ u z) :
    (P.wave σ).residual u z = (σ.sys r u).op (P.ψ z) (P.amp z (u z)) z := rfl

variable {z : V 4}

lemma g_eq (z u) :
    P.g z u = flatten (1 - P.ψ z) (pertZ r z (P.amp z u • u)) := rfl

lemma g_off (hz : P.ψ z = 0) (u) : P.g z u = eta 4 := by
  rw [g_eq, hz, sub_zero, flatten_one]

lemma rhs_off [Profile] (hz : P.ψ z = 0) (σ u) : P.rhs σ z u = 0 := by
  rw [rhs, source, hz, neg_zero, zero_smul]

lemma sliced (hz : z ∈ slab) (u) : Sliced (P.g z u) := by
  by_cases h : z ∈ P.regionP
  · exact (P.sliced_active h (P.knob z) u).flatten _
  · rw [P.g_off (P.ψ_off _ hz h).self_of_nhds]
    exact sliced_eta _

lemma gY_pull {y} (hy : y ∈ P.sectorP) (u) :
    P.gY y u = pull (P.g (r.YZ y) u) (jacmat r.YZ y) := by
  have h := (P.ψ_on _ (.inr (mem_image_of_mem _ hy))).self_of_nhds
  rw [gY, pertY_pull, g_eq, h, sub_self, flatten_zero]

lemma cd_g [RefAPI] (hz : z ∈ slab) (u) :
    ContDiffAt ℝ ∞ (fun p : _ × _ => P.g p.1 p.2) (z, u) := by
  by_cases h : z ∈ P.regionP
  · exact cd_cov ((P.cdψ _ hz).comp _ contDiffAt_fst)
      ((cd_env (RefAPI.fields P.rig _ h.1.1).1).comp (z, u) contDiffAt_fst)
      (P.cd_amp hz) contDiffAt_snd
  · refine (contDiffAt_const (c := eta 4)).congr_of_eventuallyEq ?_
    exact (continuousAt_fst.eventually (P.ψ_off _ hz h)).mono fun _ he => P.g_off he _

lemma g_shadow {p : Hy (V 4)} (hz : z ∈ slab) (hp : Near (𝓝 z) p) (u : Hy WVal) :
    ∃ g, Sliced g ∧ Near (𝓝 g) (P.g p u) := by
  by_cases h : z ∈ P.regionP
  · obtain ⟨v, hv, hn⟩ := (isCompact_closedBall (0 : WVal) P.ρ).exists_near
      (.of_forall (mem_closedBall_zero_iff.mpr (P.gain_bound (P.knob p) u)))
    have hx := ((Near.const 1).sub (hp.map_nhds (P.cdψ _ hz).continuousAt)).prodMk
      ((hp.prodMk hn).map_nhds (cd_pertZ P.rig h.1.1).continuousAt)
    refine ⟨_, (h.1.2 v (mem_closedBall_zero_iff.mp hv)).flatten (1 - P.ψ z), ?_⟩
    apply (hx.map_nhds flatten_smooth.continuous.continuousAt).congr
    exact .of_forall (congrArg (flatten _) (pert_proj _ _ _))
  · exact ⟨_, sliced_eta _, (Near.const _).congr
      ((hp.ev (P.ψ_off _ hz h)).mono fun he => (P.g_off he _).symm)⟩

section

variable [RefAPI] {σ : Seed}

lemma ok_new (hz : z ∈ P.regionP) (u) : OK (env0 r z) (P.amp z u • u) :=
  ⟨(RefAPI.fields P.rig _ hz.1.1).1.reg.1, (P.sliced_active hz (P.knob z) u).det_ne⟩

include P in
lemma ck (hs : σ.Spec r) (hz : z ∈ r.S) : ContDiffAt ℝ ∞ (σ.k r) z :=
  (hs.gauge z hz).sub (RefAPI.fields P.rig z hz).1.cdH

lemma sys_good (hs : σ.Spec r) (hz : z ∈ P.regionP) {u} (hu : ContDiffAt ℝ ∞ u z) :
    (σ.sys r u).Good (P.amp z (u z)) z :=
  ⟨(RefAPI.fields P.rig _ hz.1.1).1, P.ck hs hz.1.1, hu, P.ok_new hz _⟩

variable [Profile] [ProfileAPI]

lemma cd_rhs (hs : σ.Spec r) (hz : z ∈ slab) (u) :
    ContDiffAt ℝ ∞ (fun p : _ × _ => P.rhs σ p.1 p.2) (z, u) := by
  by_cases h : z ∈ P.regionP
  · have hf := (RefAPI.fields P.rig _ h.1.1).1
    exact cd_source ((P.cdψ _ hz).comp _ contDiffAt_fst)
      ((cd_env hf).comp (z, u) contDiffAt_fst)
      ((P.cd_amp (p := (z, u.1)) hz).comp (z, u) (contDiffAt_fst.prodMk contDiffAt_snd.fst))
      ((cd_firstJet (P.ck hs h.1.1)).comp (z, u) contDiffAt_fst)
      contDiffAt_snd ((ok_zero _).mpr hf.reg) (P.ok_new h _)
  · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    exact (continuousAt_fst.eventually (P.ψ_off _ hz h)).mono fun _ he => P.rhs_off he _ _

end

/-- The state cutoff is inactive in a neighborhood. -/
def Low (u : WVal) : Prop :=
  ∀ᶠ v in 𝓝 (scaleW 0 u), P.θ v = 1

lemma low_of_near {u : Hy WVal} (hu : Near (𝓝 0) u) : Ev (P.Low u) := by
  have hn : Near (𝓝 (scaleW 0 0)) (scaleW 0 u) :=
    hu.map_nhds (lin_scaleW 0).realCLM.continuous.continuousAt
  rw [(lin_scaleW 0).map_zero] at hn
  exact hn.ev P.θ_on.eventually_nhds

lemma low_scale (u d) : P.Low (scaleW d u) ↔ P.Low u := by
  rw [Low, Low, ← scaleW_mul, zero_mul]

lemma full_amp (hz : z ∈ r.K) {u : WField}
    (hu : ContinuousAt u z) (hl : P.Low (u z)) :
    ∀ᶠ y in 𝓝 z, P.amp y (u y) = 1 := by
  have hc : ContinuousAt (fun x => scaleW 0 (u x)) z :=
    (lin_scaleW 0).realCLM.continuous.continuousAt.comp hu
  filter_upwards [hc.eventually hl, P.full_K hz] with y hy hy'
  rw [amp, gain, hy, hy'.2, mul_one]

variable [RefAPI] [Profile] [ProfileAPI] {σ : Seed}

lemma restore (hs : σ.Spec r) (hz : z ∈ r.K) {u : WField}
    (hu : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ u y) (hl : P.Low (u z)) :
    ∀ᶠ y in 𝓝 z,
      FieldsAt r.b (r.w0 + u) σ.h y ∧
      (P.wave σ).residual u y = residual r.b (r.w0 + u) σ.h y ∧
      (P.wave σ).B y (u y) = inverse (r.b y) (r.w0 y + u y) := by
  filter_upwards [hu,
    (open_region P.rig _ _).mem_nhds (P.target_region (.inl hz)),
    P.full_amp hz hu.self_of_nhds.continuousAt hl, P.full_K hz]
    with y hu hy ha hp
  have hg := P.sys_good hs hy hu
  rw [ha] at hg
  have ew : (σ.sys r u).plusW 1 = r.w0 + u := by
    funext x
    rw [Sys.plusW, one_smul]; rfl
  have eh : (σ.sys r u).plusH 1 = σ.h := by
    funext x
    rw [Sys.plusH, one_smul, one_smul]
    exact add_sub_cancel _ _
  have h0 : (σ.sys r u).base y = 0 := (RefAPI.fields P.rig _ hy.1.1).2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [← ew, ← eh]; exact hg.fields
  · have he := hg.smul_op
    rw [one_smul, h0, sub_zero, Sys.shifted, ew, eh] at he
    rw [residual_eq, ha, hp.1]
    exact he
  · change (P.g _ _)⁻¹ = _
    rw [g_eq, ha, hp.1, sub_self, flatten_zero, one_smul]; rfl

lemma wave_good (hs : σ.Spec r)
    (hl : ∀ z ∈ scri, P.Low ((P.wave σ).v z)) :
    (P.wave σ).Good := by
  have hc (z) (hz : z ∈ scri) : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ (P.wave σ).v y := by
    filter_upwards [hs.germ z hz, P.rig.isOpen.mem_nhds (P.rig.sub (P.rig.lower hz))]
      with y h hy
    exact h.cdW.sub (RefAPI.fields P.rig y hy).1.cdW
  have he (z) (hz : z ∈ scri) :
      (P.wave σ).residual (P.wave σ).v =ᶠ[𝓝 z] residual r.b σ.w σ.h ∧
      (P.wave σ).B z ((P.wave σ).v z) = inverse (r.b z) (σ.w z) := by
    have h := P.restore hs (P.rig.lower hz) (hc z hz) (hl z hz)
    have e : r.w0 + (P.wave σ).v = σ.w := add_sub_cancel _ _
    exact ⟨h.mono (fun _ h => h.2.1.trans (by rw [e])),
      h.self_of_nhds.2.2.trans (congrArg (inverse _) (congrFun e z))⟩
  constructor
  · intro z hz u
    exact (P.cd_g hz u).matrix_inv (P.sliced hz u).det_ne
  · intro z hz u du
    exact P.cd_rhs hs hz (u, du)
  · exact fun _ hz => P.cd_c hz
  · intro z hz u
    have h := P.sliced hz u
    change Sliced (P.g z u)⁻¹⁻¹
    rwa [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_ne)]
  · intro z hz hc
    constructor
    · intro u
      change (P.g _ _)⁻¹ = (P.g _ _)⁻¹
      rw [g_eq, g_eq, P.amp_off hc, P.amp_off hc, zero_smul, zero_smul]
    · intro u du v dv t
      change P.rhs _ _ _ = P.rhs _ _ _ + t • P.rhs _ _ _
      simp only [rhs, P.amp_off hc]
      exact source_inactive _ _ _ (u, du) (v, dv) t
  · exact hc
  · intro z hz l
    rw [(he z hz).1.pds_eq]
    exact hs.formal _ hz _
  · intro z hz
    rw [(he z hz).2]
    have h : eta 4 *ᵥ z = - nu z := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp [nu, sp, eta_mulVec_apply]
    rw [h, bil_neg_neg]
    exact hs.char _ hz

end Buffer

lemma tip_val {σ : Seed} (hs : σ.Spec r) :
    (σ.w - r.w0) 0 = 0 := by
  funext i
  exact hs.tip [] i (by simp; omega)

namespace Small

variable {q : ℝ} {d : Hy ℝ} {F : V 4 → V 4} {x : Hy (V 4)}
    {σ : Hy Seed} {ε : Hy ℝ} (hs : Small r σ ε)
include hs

lemma cost_tiny {d : Hy ℝ} (hd : d ≲ 1) : ε * d ≺ 1 := by
  simpa only [one_mul] using hs.tiny.mul_bound hd (.of_forall one_ne_zero)

lemma low_at (P : Buffer r) (hx : Probe r q d F x)
    (hspec : Ev (σ.Spec r))
    {z : Hy (V 4)} (hz : Ev (z ∈ scri)) (he : Ev (z = F (d • x))) :
    Ev (P.Low ((σ.w - r.w0) z)) := by
  have hf : Ev (F (d • x) ∈ scri) := (hz.and he).mono fun h => by rw [← h.2]; exact h.1
  have hn : Near (𝓝 0) (scaleW d (σ.trace r (F (d • x)))) := by
    rw [near_nhds_iff]; simp only [dist_zero_right]
    exact (Budget.bound_base.mp ((hx.prep hs.prep).2 hf).val).trans_strict
      (hs.cost_tiny hx.pow_bound)
  filter_upwards [P.low_of_near hn, hz, he, hspec] with _ h hz he hspec
  have hv : σ.w z = σ.v z := hspec.trace z hz [] (by simp)
  rw [← he, P.low_scale] at h
  rw [Pi.sub_apply, hv]
  exact h

lemma good [RefAPI] [Profile] [ProfileAPI] (P : Buffer r) (hspec : Ev (σ.Spec r)) :
    Ev ((P.wave σ).Good) := by
  have hl : Ev (∀ z ∈ scri, P.Low ((σ.w - r.w0) z)) := by
    refine ev_forall.mpr fun z => ev_imp.mpr fun hz => ?_
    by_cases h : Ev (z = 0)
    · filter_upwards [h, hspec] with _ h hspec
      rw [h, tip_val hspec, Buffer.Low, (lin_scaleW 0).map_zero]
      exact P.θ_on
    · rcases P.cover (hz.mono fun hz => P.rig.lower hz) (ev_not.mpr h)
        with ⟨_, _, hp, he, _⟩ | ⟨_, _, hp, he, _⟩
      · exact hs.low_at P hp.probe hspec hz he
      · exact hs.low_at P hp.probe hspec hz he
  exact (hspec.and hl).mono fun h => P.wave_good h.1 h.2

end Small

/-! ## The scaled profiles -/

abbrev SlotBase := ℝ × Env

def Healthy (P : Buffer r) (b : SlotBase) : Prop :=
  OK b.2 0 ∧ ∀ a u, Sliced (metricAt b.2 (P.gain a u • u))

def high (P : Buffer r) (a : ℝ) (b : SlotBase) (u : WVal) :=
  principal b.1 b.2 (P.gain a u) u

def force [Profile] (P : Buffer r) (a : ℝ) (b : SlotBase) (k : HJet) (u : WJet) :=
  source b.1 b.2 (P.gain a u.1) k u

def flatSlot (r : Rig) (q : ℝ) : SlotBase := (1, flatEnv (r.modelB q) (r.modelW q))

lemma high_flat [RefAPI] (P : Buffer r) (q a : ℝ) :
    high P a (flatSlot r q) 0 = eta 4 := by
  rw [high, flatSlot, principal_full, smul_zero, add_zero]
  exact (RefAPI.model P.rig q).2.1

lemma force_flat [Profile] [ProfileAPI] [RefAPI] (P : Buffer r) (q a : ℝ)
    (i : Slot) (v : WJet) (hv : ∀ k : Slot, grade i < grade k →
      v.1 k = 0 ∧ ∀ j, v.2 j k = 0) :
    fderiv ℝ (force P a (flatSlot r q) 0) 0 v i = 0 := by
  have h : force P a (flatSlot r q) 0 =ᶠ[𝓝 0] source 1 (flatSlot r q).2 (step a) 0 := by
    have hc := ((lin_scaleW 0).realCLM.continuous.continuousAt.comp continuousAt_fst
      (x := (0 : WJet))).tendsto
    rw [Function.comp_apply, Prod.fst_zero, map_zero] at hc
    filter_upwards [hc.eventually P.θ_on] with w hw
    change P.θ (scaleW 0 w.1) = 1 at hw
    rw [force, Buffer.gain, hw, mul_one]
    rfl
  rw [h.fderiv_eq]
  exact source_triangular (RefAPI.model P.rig q).1 (RefAPI.model P.rig q).2.2 _ _ i v hv

def Buffer.alpha (P : Buffer r) (d : ℝ) (F : V 4 → V 4) : V 4 → ℝ :=
  zoom d (P.knob ∘ F)

def Buffer.beta (P : Buffer r) (d : ℝ) (F : V 4 → V 4) (x : V 4) : SlotBase :=
  (P.ψ (F (d • x)), env (r.bAt d F) (r.wAt d F) (r.hAt d F) x)

def Seed.gamma (r : Rig) (σ : Seed) (d : ℝ) (F : V 4 → V 4) : V 4 → HJet :=
  firstJet (zoomH d ((σ.k r) ∘ F))

lemma Peg.second {δ : Hy ℝ} {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {f : Hy (V 4 → G)} {x : Hy (V 4)} {a : G}
    (hf : Peg δ f x a) :
    ∃ v, Peg δ (fun y i j => pd i (pd j f) y) x v ∧ (δ ≺ 1 → v = 0) := by
  obtain ⟨_, h, _⟩ := hf.next
  obtain ⟨v, hv, he⟩ := h.next
  refine ⟨_, hv.congr ?_, he⟩
  filter_upwards [(h.bound 1).cd] with _ hc
  filter_upwards [hc.eventually (by simp)] with y hy
  funext i j
  exact pd_apply (hy.differentiableAt (by simp)) j

section
variable {q : ℝ} {d : Hy ℝ} {F : V 4 → V 4} {x : Hy (V 4)}
    {P : Buffer r}

lemma Ready.beta [SampleAPI] [ReducedAPI] (hx : Ready P q d F x) :
    ∃ b, Healthy P b ∧ Peg (d ^ (0.8:ℝ)) (P.beta d F) x b ∧ (d ≺ 1 → b = flatSlot r q) := by
  obtain ⟨_, _, _, hok, hb, hw, hh, he⟩ := hx.probe.anchors P.rig
  obtain ⟨_, hb', eb'⟩ := hb.next
  obtain ⟨_, hb'', eb''⟩ := hb.second
  obtain ⟨_, hw', ew'⟩ := hw.next
  obtain ⟨_, hw'', ew''⟩ := hw.second
  obtain ⟨_, hh', eh'⟩ := hh.next
  obtain ⟨_, hp, ep⟩ := hx.ψ
  have h1 := (hb.prodMk (hb'.prodMk hb'')).prodMk (hh.prodMk hh')
  refine ⟨_, ⟨?_, ?_⟩, hp.prodMk ((h1.prodMk (hw.prodMk hw')).prodMk hw''), ?_⟩
  · exact (ok_zero _).mpr hok
  · intro a u
    obtain ⟨g, hg, hn⟩ := hx.slice a u
    have en := (hb.near.prodMk hw.near).map_nhds
      (cd_pert (k := ∞) contDiffAt_fst contDiffAt_snd
        (contDiffAt_const (c := P.gain a u • u))).continuousAt
    exact (congrArg Sliced (hn.unique en)).mp hg
  · intro hd
    have h := Probe.tiny_rate hd
    rw [ep hd, eb' h, eb'' h, ew' h, ew'' h, eh' h, (he hd).1, (he hd).2.1, (he hd).2.2]
    rfl

end

def chartMetric (P : Buffer r) (u : WField) (F : V 4 → V 4) (y : V 4) : Mat 4 4 :=
  pull (P.g (F y) (u (F y))) (jacmat F y)

lemma chartMetric_id (P : Buffer r) (u : WField) (y : V 4) :
    chartMetric P u id y = P.g y (u y) := by simp [chartMetric, jacmat_id, pull]

section
variable (P : Buffer r) (σ : Seed) (u : WField) {F : V 4 → V 4} {y : V 4}

lemma chartMetric_inv (hc : F = id ∨ P.ψ (F y) = 1) :
    (chartMetric P u F y)⁻¹ =
      ((σ.sys r u).chart F).B (P.ψ (F y)) (P.amp (F y) (u (F y))) y := by
  rcases hc with rfl | hc
  · rw [chartMetric_id, Sys.chart_id]; rfl
  · rw [chartMetric, Buffer.g_eq, hc, sub_self, flatten_zero, Sys.B, principal_full]
    exact congrArg Inv.inv (Reduction.metric_mul _ _ _).symm

lemma scaled_metric {d : ℝ} (hc : F = id ∨ P.ψ (F (d • y)) = 1) :
    (zoom d (chartMetric P u F) y)⁻¹ =
      high P (P.alpha d F y) (P.beta d F y) (zoomW d (u ∘ F) y) := by
  have ea : P.gain (P.alpha d F y) (zoomW d (u ∘ F) y) =
      P.amp (F (d • y)) (u (F (d • y))) := P.gain_scale ..
  rw [zoom, chartMetric_inv P ⟨0, 0, 0⟩ u hc, ← Sys.B_scaled, high, ea]; rfl

end

/-! ## Unperturbed solution -/

def baseSeed (r : Rig) : Seed := ⟨r.w0, r.w0, r.h0⟩

lemma k_base (r : Rig) : (baseSeed r).k r = 0 := sub_self _

lemma base_spec [RefAPI] (hr : r.Good) : (baseSeed r).Spec r := by
  unfold Seed.Spec baseSeed
  have g x (hx : x ∈ scri) :=
    (hr.isOpen.eventually_mem (hr.sub (hr.lower hx))).mono (RefAPI.fields hr)
  refine ⟨fun x hx => (RefAPI.fields hr _ hx).1.cdH, fun x hx => (g x hx).mono fun _ h => h.1,
    ?_, ?_, fun x hx => (g x hx).mono fun _ h => h.1.cdW, fun _ _ _ _ => rfl, ?_⟩
  · intro x hx
    change bil (metric (cx r.b r.w0 x))⁻¹ _ _ = _
    rw [(g x hx).self_of_nhds.2.1]
    exact hr.characteristic _ hx
  · intro x hx l
    have e : residual r.b r.w0 r.h0 =ᶠ[𝓝 x] 0 := (g x hx).mono fun _ h => h.2.2
    exact e.pds_eq.trans pds_zero
  · dsimp only
    rw [sub_self]
    exact fun l i _ => congrFun pds_zero i

variable [Profile] (P : Buffer r)

lemma base_good [ProfileAPI] [RefAPI] : (P.wave (baseSeed r)).Good := by
  apply P.wave_good (base_spec P.rig)
  intro z _
  change P.Low ((r.w0 - r.w0) z)
  rw [sub_self, Buffer.Low, Pi.zero_apply, (lin_scaleW _).map_zero]
  exact P.θ_on

omit [Profile] in
lemma firstJet_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : V 4) :
    firstJet (0 : V 4 → E) x = 0 :=
  Prod.ext rfl (funext fun _ => pd_zero)

lemma base_short (b) : P.Short (baseSeed r) b 0 := by
  have eq : (P.wave (baseSeed r)).residual 0 = 0 := by
    funext x
    change wavePrincipal _ _ _ - P.rhs _ _ (firstJet 0 x) = _
    rw [Buffer.rhs, k_base, firstJet_zero, firstJet_zero, source_zero, sub_zero]
    exact wavePrincipal_const _ 0 _
  refine ⟨fun _ _ _ => .of_forall fun _ => contDiffAt_const, fun _ _ _ _ => eq.symm ▸ pds_zero,
    fun z _ _ l => ?_⟩
  change _ = pds l (r.w0 - r.w0) z
  rw [sub_self]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.WP
