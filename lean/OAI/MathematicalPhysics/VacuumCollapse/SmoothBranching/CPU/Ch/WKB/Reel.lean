module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Canvas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.WKB.Transport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Generating phase and amplitude formulas

Deterministic identities used for the short-step fronts (Ch).

* Invert short forward rays, and identify `tone` (phase) via contact
  identities. We also relate its first metric variation to the
  action.
* Set up `tune`, the amplitude polynomial, and `dial`, its
  linearization including the effect of varying the phase.
  Homogeneity gives convenient rescaled expressions.
* Give explicit formulas implementing the master phase and amplitude.
* Specialize the WKB error formulas to individual ray contributions.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.WKB

set_option autoImplicit false

@[expose] public section

noncomputable section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Bichar EAlg
open scoped _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

open WJ WJ.LC _root_.Filter
open scoped _root_.ContDiff Topology

/-! ## Projection -/

def project (l : Coeff) (s t : ℝ) (k y : V 3) : V 3 :=
  (ray (met l) s (y,k) t).1

/-- Input position obtained by inverting the ray map. -/
def label (l : Coeff) (z : Args) : V 3 :=
  seed l z.1 z.2.2.2 (tx z.2.1 z.2.2.1)

def tone (l : Coeff) : Band :=
  fun s t x k => phi l s k (tx t x)

def weave (s : ℝ) (k : V 3) (z : V 4) : Args :=
  (s,z 0,sp z,k)

variable {l : Coeff} {s t : ℝ} {x k y : V 3}

lemma label_weave : label l ∘ weave s k = seed l s k := by
  funext z; simp [label, weave]

lemma tone_weave : (tone l).all ∘ weave s k = phi l s k := by
  funext z; simp [tone, Band.all, weave]

lemma cd_weave {n : ℕ∞ω} : ContDiff ℝ n (weave s k) := by
  exact contDiff_const.prodMk ((contDiff_apply ℝ ℝ (0 : Fin 4)).prodMk
    (contDiff_id.sp.prodMk contDiff_const))

/-- The outgoing ray-position projection (at fixed input
covector) is regularly invertible by smallness. -/
structure Clear (l : Coeff) (s t : ℝ) (k : V 3) : Prop where
  along (y : V 3) : LC.Along l s (y,k) t
  small (y : V 3) : ‖1 - fderiv ℝ (project l s t k) y‖ ≤ 1/2

namespace Clear

variable (h : Clear l s t k)
include h

lemma diff : Differentiable ℝ (project l s t k) :=
  fun y => (((h.along y).lives.cd1.differentiableAt (by simp)).comp y
    (f := fun y => (s,(y,k),t)) (by fun_prop)).fst

local notation "P" => project l s t k

private lemma contraction (x : V 3) :
    ContractingWith ⟨1/2, by norm_num⟩ (fun y => y - (P y - x)) := by
  have hd (y : V 3) : HasFDerivAt (fun y => y - (P y - x)) (1 - fderiv ℝ P y) y :=
    (hasFDerivAt_id y).sub ((h.diff y).hasFDerivAt.sub_const _)
  refine ⟨show (1:ℝ)/2 < 1 by norm_num,
    lipschitzWith_of_nnnorm_fderiv_le (fun y => (hd y).differentiableAt) (fun y => ?_)⟩
  rw [(hd y).fderiv]
  exact h.small y

lemma forward : P (label l (s,t,x,k)) = x := by
  let z := ContractingWith.fixedPoint _ (h.contraction x)
  have h0 : z - (P z - x) = z := (h.contraction x).fixedPoint_isFixedPt
  have e : P z = x := by simpa [sub_eq_zero] using h0
  have hex : ∃ y, route l s (y,k) (tx t x 0) = tx t x :=
    ⟨z, by rw [tx_zero]; exact congrArg (tx t) e⟩
  have hr : route l s (label l (s,t,x,k),k) (tx t x 0) = tx t x := by
    rw [label, seed]; exact Classical.epsilon_spec hex
  rw [tx_zero, route] at hr
  simpa [project] using congrArg sp hr

lemma residual :
    ‖y - label l (s,t,x,k)‖ ≤ 2 * ‖P y - x‖ := by
  have a := (h.contraction x).dist_le_of_fixedPoint y (y := label l (s,t,x,k)) (by
    rw [Function.IsFixedPt, h.forward, sub_self, sub_zero])
  simp only [dist_eq_norm, sub_sub_cancel] at a
  exact a.trans (by change _ / (1 - (1:ℝ)/2) ≤ _; exact le_of_eq (by ring))

lemma reverse : label l (s,t,P y,k) = y := by
  symm; simpa [sub_eq_zero] using h.residual (y := y) (x := P y)

lemma event : Bichar.event (met l) s (label l (s,t,x,k),k) t = tx t x :=
  congrArg (tx t) h.forward

lemma inv : (fderiv ℝ P y).IsInvertible := by
  obtain ⟨u,e⟩ := isUnit_one_sub_of_norm_lt_one ((h.small y).trans_lt (by norm_num))
  rw [sub_sub_cancel] at e
  exact ⟨.ofUnit u,e⟩

end Clear

/-! ## Smoothness of the label in families -/

variable {E : Type} {F : E → Coeff}

def miss (F : E → Coeff) (p : (E × Args) × V 3) : V 3 :=
  project (F p.1.1) p.1.2.1 p.1.2.2.1 p.1.2.2.2.2 p.2 - p.1.2.2.2.1

lemma miss_y {a : E} :
    fderiv ℝ (fun y => miss F ((a,s,t,x,k),y)) y = fderiv ℝ (project (F a) s t k) y :=
  fderiv_sub_const x

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E}

lemma cd_label [CompleteSpace E] {n : ℕ∞ω} (hn : n ≠ 0)
    (hm : ContDiffAt ℝ n (miss F) ((a,s,t,x,k), label (F a) (s,t,x,k)))
    (hc : ∀ᶠ p in 𝓝 (a,s,t,x,k), Clear (F p.1) p.2.1 p.2.2.1 p.2.2.2.2) :
    ContDiffAt ℝ n (fun p : E × Args => label (F p.1) p.2) (a,s,t,x,k) := by
  let u := (a,s,t,x,k)
  let y := label (F a) (s,t,x,k)
  have hi : (fderiv ℝ (miss F) (u,y) ∘L .inr ℝ (E × Args) (V 3)).IsInvertible := by
    have e : HasFDerivAt (fun y => miss F (u,y))
        (fderiv ℝ (miss F) (u,y) ∘L .inr ℝ (E × Args) (V 3)) y :=
      (hm.differentiableAt hn).hasFDerivAt.comp y ((hasFDerivAt_const ..).prodMk (hasFDerivAt_id y))
    rw [← e.fderiv, miss_y]
    exact hc.self_of_nhds.inv
  have h0 : miss F (u,y) = 0 := sub_eq_zero.mpr hc.self_of_nhds.forward
  apply (hm.contDiffAt_implicitFunction hn hi).congr_of_eventuallyEq
  filter_upwards [hm.eventually_apply_implicitFunction hn hi,hc] with p hp h
  exact (congrArg (fun z => label (F p.1) (p.2.1,p.2.2.1,z,p.2.2.2.2))
    (sub_eq_zero.mp (hp.trans h0)).symm).trans h.reverse

/-! ## Phase identities -/

lemma tone_eq : tone l s t x k = label l (s,t,x,k) ⬝ᵥ k := by
  rw [tone, phi]; rfl

/-- A clear projection, also for nearby times and frequencies,
and regularity of the label. -/
structure Stanza (l : Coeff) (s t : ℝ) (k : V 3) : Prop where
  ev : ∀ᶠ p in 𝓝 (s,t,k), Clear l p.1 p.2.1 p.2.2
  cd (x : V 3) : ContDiffAt ℝ 2 (label l) (s,t,x,k)

private lemma spatial {g : Met} {e : Phase} : sp (cov g s e) = e.2 := by
  simp [cov]

namespace Stanza

variable (h : Stanza l s t k)
include h

lemma clear : Clear l s t k := h.ev.self_of_nhds

lemma cd_tone : ContDiffAt ℝ 2 (tone l).all (s,t,x,k) := by
  unfold Band.all; simp only [tone_eq]
  exact (h.cd x).dotProduct contDiffAt_snd.snd.snd

lemma d : DifferentiableAt ℝ (tone l).all (s,t,x,k) :=
  h.cd_tone.differentiableAt (by simp)

omit h in
lemma curve {σ τ : ℝ → ℝ} {X K : ℝ → V 3}
    {r ds dt : ℝ} {dx dk : V 3} (hh : Stanza l (σ r) (τ r) (K r))
    (hs : HasDerivAt σ ds r) (ht : HasDerivAt τ dt r)
    (hx : HasDerivAt X dx r) (hk : HasDerivAt K dk r) :
    let y := label l (σ r,τ r,X r,K r)
    HasDerivAt (fun u => tone l (σ u) (τ u) (X u) (K u))
      (cov (met l) (τ r) (ray (met l) (σ r) (y,K r) (τ r)) ⬝ᵥ tx dt dx -
        cov (met l) (σ r) (y,K r) 0 * ds + y ⬝ᵥ dk) r := by
  let Y := fun u => label l (σ u,τ u,X u,K u)
  obtain ⟨dy,hy⟩ : ∃ dy, HasDerivAt Y dy r :=
    ⟨_, ((hh.cd _).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
      (f := fun u => (σ u,τ u,X u,K u)) (hs.prodMk (ht.prodMk (hx.prodMk hk)))⟩
  have he : HasDerivAt (fun u => event (met l) (σ u) (Y u,K u) (τ u)) (tx dt dx) r :=
    (ht.tx hx).congr_of_eventuallyEq
      (((hs.prodMk (ht.prodMk hk)).continuousAt.tendsto.eventually hh.ev).mono
        (fun _ h => h.event))
  have hc := Lives.contact_curve (e := fun u => (Y u,K u))
    (x := r) (s := σ) (t := τ) (hh.clear.along (Y r)).lives hs (hy.prodMk hk) ht he
  simp only [tone_eq]
  rw [hc, dot_tx, spatial, add_sub_cancel_left, dotProduct_comm (K r) dy]
  exact hy.dotProduct hk

local notation "Y" => label l (s,t,x,k)
local notation "P" => ray (met l) s (Y,k) t

lemma start : deriv (fun u => tone l u t x k) s = -cov (met l) s (Y,k) 0 := by
  simpa [dot_tx] using (curve h (hasDerivAt_id' s) (hasDerivAt_const s t)
    (hasDerivAt_const s x) (hasDerivAt_const s k)).deriv

lemma stop : deriv (fun u => tone l s u x k) t = cov (met l) t P 0 := by
  simpa [dot_tx] using (curve h (hasDerivAt_const t s) (hasDerivAt_id' t)
    (hasDerivAt_const t x) (hasDerivAt_const t k)).deriv

omit h in
private lemma gradient {n : ℕ} {f : V n → ℝ} {z v : V n} (hd : DifferentiableAt ℝ f z)
    (hh : ∀ c w, c 0 = z → HasDerivAt c w (0 : ℝ) → HasDerivAt (fun u => f (c u)) (v ⬝ᵥ w) 0) :
    grad f z = v := by
  funext j
  obtain ⟨c,rfl,hc⟩ := exists_curve z (Pi.single j 1)
  simpa [grad,pd] using (hd.hasFDerivAt.comp_hasDerivAt 0 hc).unique (hh c _ rfl hc)

lemma pos : (tone l).y s t x k = Y := by
  have hd : DifferentiableAt ℝ (tone l s t x) k :=
    h.d.comp (f := fun v => (s,t,x,v)) k (by fun_prop)
  apply gradient hd
  rintro c w rfl hc
  simpa [dot_tx] using curve h (hasDerivAt_const 0 s) (hasDerivAt_const 0 t)
    (hasDerivAt_const 0 x) hc

lemma mom : (tone l).p s t x k = (P).2 := by
  have hd : DifferentiableAt ℝ (fun x => tone l s t x k) x :=
    h.d.comp (f := fun v => (s,t,v,k)) x (by fun_prop)
  apply gradient hd
  rintro c w rfl hc
  simpa [dot_tx,spatial] using curve h (hasDerivAt_const 0 s) (hasDerivAt_const 0 t)
    hc (hasDerivAt_const 0 k)

lemma arrival : P = (x,(tone l).p s t x k) :=
  Prod.ext h.clear.forward h.mom.symm

lemma generates : (tone l).Generates (met l) s t x k := by
  constructor
  · rw [h.pos]; exact h.arrival
  · rw [h.pos]; exact h.start
  · rw [← h.arrival]; exact h.stop

lemma recovery : (tone l).y s t (ray (met l) s (y,k) t).1 k = y :=
  h.pos.trans h.clear.reverse

lemma cd_seed : ContDiffAt ℝ 2 (seed l s k) (tx t x) := by
  rw [← label_weave]
  exact (show ContDiffAt ℝ 2 (label l) (weave s k (tx t x)) by
    simpa [weave] using h.cd x).comp _ cd_weave.contDiffAt

lemma cd_phi : ContDiffAt ℝ 2 (phi l s k) (tx t x) := by
  unfold phi
  exact h.cd_seed.dotProduct contDiffAt_const

lemma grad_eq : grad (phi l s k) (tx t x) = cov (met l) t P := by
  apply gradient (h.cd_phi.differentiableAt (by simp))
  intro c w e hc
  have h' : Stanza l s (c 0 0) k := by simpa [e] using h
  have d := curve h' (hasDerivAt_const 0 s) (hasDerivAt_pi.mp hc 0) hc.sp (hasDerivAt_const 0 k)
  simpa [tone,e] using d

end Stanza

/-- Spatial seed Jacobian in joint arguments. -/
def roll (l : Coeff) (z : Args) : ℝ :=
  (fderiv ℝ (fun x => label l (z.1,z.2.1,x,z.2.2.2)) z.2.2.1).det

private lemma jdet (f : V 3 → V 3) (y : V 3) :
    (jacmat f y).det = (fderiv ℝ f y).det :=
  LinearMap.det_toMatrix' (fderiv ℝ f y).toLinearMap

lemma jac_eq : jac (seed l s k) (tx t x) = roll l (s,t,x,k) := by
  rw [jac, tx_zero, sp_tx, jdet]; rfl

namespace Stanza
variable (h : Stanza l s t k)
include h

lemma J : (tone l).J s t x k = √|roll l (s,t,x,k)| := by
  simp only [Band.J, h.pos]
  rfl

lemma unroll :
    (fderiv ℝ (project l s t k) (label l (s,t,x,k))).det * roll l (s,t,x,k) = 1 := by
  let Y := fun x => label l (s,t,x,k)
  have hy : DifferentiableAt ℝ Y x :=
    ((h.cd x).differentiableAt (by simp)).comp x (f := fun v => (s,t,v,k)) (by fun_prop)
  have eq := fderiv_comp x (h.clear.diff _) hy
  rw [show project l s t k ∘ Y = id from funext fun _ => h.clear.forward, fderiv_id] at eq
  change ContinuousLinearMap.det _ * (fderiv ℝ Y x).det = _
  rw [ContinuousLinearMap.det, ContinuousLinearMap.det, ← LinearMap.det_comp]
  change ContinuousLinearMap.det (_ ∘L _) = _
  rw [← eq]
  exact LinearMap.det_id

lemma sheet : Sheet l s k (tx t x) := by
  refine ⟨h.cd_phi,h.cd_seed,?_,?_,?_,?_,?_⟩
  · rw [jac_eq]
    exact right_ne_zero_of_mul_eq_one h.unroll
  · rw [tx_zero]
    exact h.clear.along _
  · rw [tx_zero]
    exact h.clear.event
  · rw [tx_zero]
    exact h.grad_eq
  · rw [tx_zero]
    have ht : Tendsto (fun u => (s,u,k)) (𝓝 t) (𝓝 (s,t,k)) :=
      tendsto_const_nhds.prodMk_nhds (tendsto_id.prodMk_nhds tendsto_const_nhds)
    exact (ht.eventually h.ev).mono fun _ h => h.reverse

end Stanza

/-- Phase sensitivity. The event is held fixed while varying a medium. -/
lemma sensitivity {F : ℝ → Coeff}
    (hc : ∀ᶠ u in 𝓝 0, Clear (F u) s t k)
    (hd : DifferentiableAt ℝ (fun u => label (F u) (s,t,x,k)) 0)
    (hf : Bichar.Along (met (F 0)) s (label (F 0) (s,t,x,k),k) t
      (fun z => FamilyAt 2 (fun u => met (F u)) (0,z))) :
    deriv (fun u => tone (F u) s t x k) 0 =
      -action (met (F 0)) (varMet (fun u => met (F u)) 0 1) s (label (F 0) (s,t,x,k),k) t := by
  let Y := fun u => label (F u) (s,t,x,k)
  have he : HasDerivAt (fun u => event (met (F u)) s (Y u,k) t) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (tx t x)).congr_of_eventuallyEq
      (hc.mono (fun _ h => h.event))
  have e := Lives.variation_curve (G := fun u => met (F u)) (e := fun u => (Y u,k))
    (x := 0) (a := fun u => u) (s := fun _ => s) (t := fun _ => t)
    (hc.self_of_nhds.along (Y 0)).lives hf (hasDerivAt_id' 0) (hasDerivAt_const 0 s)
    (hd.hasDerivAt.prodMk (hasDerivAt_const 0 k)) (hasDerivAt_const 0 t) he
  simp only [tone_eq]
  rw [(hd.hasDerivAt.dotProduct (hasDerivAt_const 0 k)).deriv, dotProduct_zero, add_zero,
    dotProduct_comm, eq_neg_iff_add_eq_zero]
  simp only [dotProduct_zero, dot_tx, spatial, mul_zero, zero_add] at e
  exact e.symm

/-! ## Amplitude with rescaling

Work in joint variables for estimates. In the recurrence, the equation
and jump error only require differentiations in the output variables;
we leave these indicated with `res` and `jump`.
-/

/-- Leading displacement factor in joint arguments. -/
def badge (l : Coeff) (z : Args) : Mtx :=
  tag l z.1 z.2.2.2 (tx z.2.1 z.2.2.1)

/-- Amplitude increment in joint arguments. -/
def note (l : Coeff) (imp : Bool) (j : ℕ) (z : Args) : Mtx :=
  part l z.1 imp j z.2.2.2 (tx z.2.1 z.2.2.1)

/-- Interior term in the recurrence, in launch coordinates. -/
def loaded (l : Coeff) (imp : Bool) (j : ℕ) (z : Args) : Mtx :=
  load l z.1 (part l z.1 imp j) z.2.2 z.2.1

/-- Partial amplitude, scaled to order zero at frequency scale K. -/
def tune (l : Coeff) (imp : Bool) (n : ℕ) (K : ℝ) (z : Args) : Mtx :=
  ∑ j ∈ Finset.range (n+1), K⁻¹ ^ j • note l imp j z

variable {imp : Bool} {n j : ℕ} {K : ℝ}

lemma badge_eq : badge l (s,t,x,k) =
    √|roll l (s,t,x,k)| • castM (transport0 l s (label l (s,t,x,k),k) t) := by
  simp only [badge, tag, stamp, jac_eq, tx_zero]; rfl

lemma note_weave : note l imp j ∘ weave s k = part l s imp j k := by
  funext z; simp [weave,note]

lemma note_zero :
    note l imp 0 (s,t,x,k) =
      (if imp then coin l s (label l (s,t,x,k),k) else 1) • badge l (s,t,x,k) := by
  simp only [note, part, initial]
  split
  · rw [mul_smul_comm, mul_one]; rfl
  · rw [mul_one, one_smul]; rfl

lemma loaded_eq :
    loaded l imp j (s,t,y,k) =
      let p := ray (met l) s (y,k) t
      coin l t p • ((badge l (s,t,p.1,k))⁻¹ * res l (part l s imp j k) (tx t p.1)) := by
  rw [loaded,load]
  rfl

lemma stretch {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (f : ℝ → G) :
    ∫ u in s..t, f u = (t-s) • ∫ u in (0:ℝ)..1, f (s+(t-s)*u) := by
  rw [intervalIntegral.smul_integral_comp_add_mul, mul_zero, add_zero, mul_one, add_sub_cancel]

lemma note_next :
    note l imp (j+1) (s,t,x,k) =
      let e := (label l (s,t,x,k),k)
      badge l (s,t,x,k) *
        (correct l s imp (part l s imp j) e -
          (t-s) • ∫ u in (0:ℝ)..1, loaded l imp j (s,s+(t-s)*u,e)) := by
  simp only [note, part, tx_zero]
  rw [stretch]
  rfl

lemma tune_one :
    tune l imp n 1 (s,t,x,k) = series l s imp n k (tx t x) := by
  simp [tune, note, series]

lemma tone_smul (h : 0 < K) :
    tone l s t x (K • k) = K * tone l s t x k :=
  phi_smul h

lemma label_smul (h : 0 < K) :
    label l (s,t,x,K • k) = label l (s,t,x,k) :=
  congrFun (seed_smul h) _

lemma badge_smul (h : 0 < K) :
    badge l (s,t,x,K • k) = badge l (s,t,x,k) :=
  congrFun (tag_smul h) _

lemma note_smul (h : 0 < K) :
    note l imp j (s,t,x,K • k) =
      (K⁻¹ ^ j * if imp then K⁻¹ else 1) • note l imp j (s,t,x,k) :=
  congrFun (part_smul h j k) _

lemma tune_scale (h : 0 < K) :
    (if imp then K else 1) • tune l imp n 1 (s,t,x,K • k) = tune l imp n K (s,t,x,k) := by
  simp only [tune, Finset.smul_sum, inv_one, one_pow, one_smul, note_smul h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, mul_left_comm]
  split
  · rw [mul_inv_cancel₀ h.ne', mul_one]
  · rw [one_mul, mul_one]

lemma tune_zero : tune l imp 0 K = note l imp 0 := by
  funext z; simp [tune]

lemma tune_next : tune l imp (n+1) K =
    tune l imp n K + K⁻¹ ^ (n+1) • note l imp (n+1) := by
  funext z; rw [tune, Finset.sum_range_succ]; rfl

attribute [irreducible] note badge loaded tune label tone roll

/-! ## Varying the medium

We take variations by following lines, so we don't need a normed
structure on the space of media.
-/

def bend (l d : Coeff) (r : ℝ) : Coeff :=
  l + r • d

section
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Directional derivative. -/
def variation (l d : Coeff) (f : Coeff → G) : G :=
  deriv (fun r => f (bend l d r)) 0

variable {d e : Coeff} {f : Coeff → G}

lemma variation_zero :
    variation l 0 f = 0 := by
  simp [variation, bend]

lemma variation_smul (c : ℝ) :
    variation l (c • d) f = c • variation l d f := by
  unfold variation
  have e r : bend l (c • d) r = bend l d (c * r) := by
    rw [bend,bend,mul_comm,smul_smul]
  simp only [e]
  simpa only [mul_zero] using deriv_comp_mul_left c (fun r => f (bend l d r)) 0

lemma variation_congr_smul {g : Coeff → G} {c : ℝ} (h : ∀ l, c • f l = g l) :
    c • variation l d f = variation l d g := by
  rw [variation, variation, ← deriv_const_smul_field]
  congr 2
  exact funext fun _ => h _

lemma variation_eq {v : E}
    (hl : ∀ r : ℝ, F (a + r • v) = bend l d r)
    (hd : DifferentiableAt ℝ (fun b => f (F b)) a) :
    variation l d f = fderiv ℝ (fun b => f (F b)) a v := by
  unfold variation
  simp only [← hl]
  exact (hd.hasFDerivAt.hasLineDerivAt v).lineDeriv

def duo (l d e : Coeff) (w : ℝ × ℝ) : Coeff :=
  l + (w.1 • d + w.2 • e)

lemma variation_duo (hd : DifferentiableAt ℝ (fun w => f (duo l d e w)) 0) (r s : ℝ) :
    variation l (r • d + s • e) f = r • variation l d f + s • variation l e f := by
  have eq (a b : ℝ) : variation l (a • d + b • e) f =
      fderiv ℝ (fun w => f (duo l d e w)) 0 (a,b) :=
    variation_eq (by simp [duo, bend, smul_add, smul_smul]) hd
  have e1 := eq 1 0
  have e2 := eq 0 1
  simp only [one_smul, zero_smul, add_zero, zero_add] at e1 e2
  rw [eq,e1,e2, ← map_smul, ← map_smul, ← map_add]
  congr 1
  exact Prod.ext (by simp) (by simp)

end

def shade (l d : Coeff) (z : Args) : ℝ :=
  variation l d (fun l' => (tone l').all z)

def stroke (l d : Coeff) (imp : Bool) (n : ℕ) (K : ℝ) (z : Args) : Mtx :=
  variation l d (fun l' => tune l' imp n K z)

/-- Linearized amplitude including the variation of the phase. -/
def dial (l d : Coeff) (imp : Bool) (n : ℕ) (K : ℝ) (z : Args) : Mtx :=
  tune l imp n K z + stroke l d imp n K z +
    (K * shade l d z) • Complex.I • tune l imp n K z

variable {d e : Coeff}

lemma shade_scale (h : 0 < K) :
    shade l d (s,t,x,K • k) = K * shade l d (s,t,x,k) :=
  (variation_congr_smul (c := K) (fun _ => (tone_smul h).symm)).symm

lemma stroke_scale (h : 0 < K) :
    (if imp then K else 1) • stroke l d imp n 1 (s,t,x,K • k) =
    stroke l d imp n K (s,t,x,k) :=
  variation_congr_smul fun _ => tune_scale h

lemma dial_scale (h : 0 < K) :
    (if imp then K else 1) • dial l d imp n 1 (s,t,x,K • k) =
    dial l d imp n K (s,t,x,k) := by
  rw [dial, dial, smul_add, smul_add, tune_scale h, stroke_scale h, shade_scale h, one_mul,
    smul_comm _ (_ * _), smul_comm _ Complex.I, tune_scale h]

lemma dial_zero :
    dial l 0 imp n K = tune l imp n K := by
  funext z
  rw [dial, stroke, shade, variation_zero, variation_zero, add_zero, mul_zero, zero_smul, add_zero]

attribute [irreducible] shade stroke dial

/-! ## The master formulas -/

@[instance_reducible]
def makeMaster : Master where
  phase c := tone (clip c)
  amp n c d imp s t x k := dial (clip c) (clipMark d) imp n 1 (s,t,x,k)

attribute [local instance] makeMaster

theorem makeMasterSym : MasterSym where
  phase_smul := tone_smul
  phase_echo {c s t r} h := by
    funext x k
    change tone (clip c) (s+r) (t+r) x k = tone (clip c) s t x k
    rw [tone, tone, ← tx_shift, ← phi_shift, h]

variable {c : Coeff}

lemma front_eq : front c = tone (clip c) :=
  rfl

lemma lead_eq (h : Stanza (clip c) s t k) :
    lead c imp (s,t,x,k) = note (clip c) imp 0 (s,t,x,k) := by
  simp only [lead, front_eq, h.pos, h.J, note_zero, badge_eq]

lemma amp_eq (h : 0 < K) :
    aScale K (amp n c d) imp = dial (clip c) (clipMark d) imp n K := by
  funext z
  exact dial_scale h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.CPU.Ch.WKB.makeMaster SmoothBranching.CPU.Ch.WKB.makeMasterSym

/-! ## Ray contributions

Wave and seam errors are measured by derivatives of the last increment.
The second seam formula (`flux`) is useful to read off the sector
of a propagated wave.
-/

lemma loaded_smul (h : 0 < K) :
    loaded l imp j (s,t,y,K • k) =
      (K⁻¹ * (K⁻¹ ^ j * if imp then K⁻¹ else 1)) • loaded l imp j (s,t,y,k) := by
  rw [loaded,loaded]
  exact load_rescale (a := part l s imp j) (e := (y,k)) (part_smul h j) h

/-- Regular through the given expansion order. -/
structure Ink (l : Coeff) (n : ℕ) (s t : ℝ) (k : V 3) : Prop where
  increments {j : ℕ} (imp : Bool) (x : V 3) :
    j ≤ n → ContDiffAt ℝ ∞ (note l imp j) (s,t,x,k)
  interior {j : ℕ} (imp : Bool) (y : V 3) :
    j < n → ContDiffAt ℝ ∞ (loaded l imp j) (s,t,y,k)

private lemma lift_smul {f : Args → Mtx} (h : ContDiffAt ℝ ∞ f (s,t,x,k))
    (hK : 0 < K) {w : ℝ}
    (e : ∀ s t x k, f (s,t,x,K • k) = w • f (s,t,x,k)) :
    ContDiffAt ℝ ∞ f (s,t,x,K • k) := by
  let A := fun z : Args => (z.1,z.2.1,z.2.2.1,K⁻¹ • z.2.2.2)
  have ha : ContDiff ℝ ∞ A := by unfold A; fun_prop
  have ee : f = fun z => w • f (A z) := by
    funext z
    unfold A
    rw [← e, smul_inv_smul₀ hK.ne']
  rw [ee]
  refine contDiffAt_const.fun_smul (ContDiffAt.comp (g := f) _ ?_ ha.contDiffAt)
  simpa [A,inv_smul_smul₀ hK.ne'] using h

lemma Ink.smul (h : Ink l n s t k) (hK : 0 < K) : Ink l n s t (K • k) where
  increments imp x hj := lift_smul (h.increments imp x hj) hK (fun _ _ _ _ => note_smul hK)
  interior imp y hj := lift_smul (h.interior imp y hj) hK (fun _ _ _ _ => loaded_smul hK)

lemma weave_tx : weave s k (tx t x) = (s,t,x,k) := by simp [weave]

namespace Ink
variable (h : Ink l n s t k)
include h

lemma cd_part (hj : j ≤ n) :
    ContDiffAt ℝ 2 (part l s imp j k) (tx t x) := by
  rw [← note_weave]
  apply ContDiffAt.comp _ _ cd_weave.contDiffAt
  rw [weave_tx]
  exact (h.increments _ _ hj).of_le (by decide)

lemma cd_tune :
    ContDiffAt ℝ ∞ (tune l imp n K) (s,t,x,k) := by
  unfold tune
  exact ContDiffAt.sum fun _ hj => contDiffAt_const.fun_smul
    (h.increments _ _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

lemma cd_series :
    ContDiffAt ℝ 2 (series l s imp n k) (tx t x) := by
  unfold series
  exact ContDiffAt.sum fun _ hj => h.cd_part (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

lemma ca_load (hj : j < n) :
    ContinuousAt (load l s (part l s imp j) (y,k)) t := by
  have hd := (h.interior imp y hj).continuousAt
  unfold loaded at hd
  exact hd.comp (f := fun t => (s,t,y,k)) (by fun_prop)

end Ink

open Micro (cis)

/-- Contribution of one frequency, acting on a constant vector. -/
def hum (l : Coeff) (imp : Bool) (n : ℕ) (s : ℝ) (k : V 3) (v : Ten ℂ) : CFld :=
  fun z => (cis (phi l s k z) • series l s imp n k z) *ᵥ v

structure Run (l : Coeff) (n : ℕ) (s t : ℝ) (k : V 3) : Prop where
  stanza : Stanza l s t k
  ink : Ink l n s t k

variable {v : Ten ℂ}

def playVec (v : Ten ℂ) : Mtx →L[ℝ] Ten ℂ :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun a => a *ᵥ v, fun _ _ => Matrix.add_mulVec ..⟩, fun r a => Matrix.smul_mulVec r a v⟩

namespace Run
variable (h : Run l n s t k)
include h

lemma domain : (s,x,k) ∈ Bichar.domain (met l) :=
  (h.stanza.clear.along x).lives.start

lemma cd_wave :
    ContDiffAt ℝ 2 (fun z => cis (phi l s k z) • series l s imp n k z) (tx t x) :=
  (cd_cis.contDiffAt.comp _ h.stanza.cd_phi).fun_smul h.ink.cd_series

lemma cd : ContDiffAt ℝ 2 (hum l imp n s k v) (tx t x) :=
  (playVec v).contDiff.contDiffAt.comp _ (h.cd_wave (imp := imp))

end Run

open _root_.Set

/-- Wave error. -/
lemma wave
    (h : ∀ u ∈ uIcc s t, ∀ᶠ v in 𝓝 u, Run l n s v k) :
    (l (tx t x)).toComplex.resid (j2 (hum l imp n s k v) (tx t x)) =
    (cis (phi l s k (tx t x)) • res l (part l s imp n k) (tx t x)) *ᵥ v := by
  have he := h t right_mem_uIcc
  have hv : ∀ᶠ z in 𝓝 (tx t x), Sheet l s k z := by
    have hc : Tendsto (fun z : V 4 => z 0) (𝓝 (tx t x)) (𝓝 t) :=
      by simpa using (continuous_apply 0).tendsto (tx t x)
    filter_upwards [hc.eventually he] with z hz
    simpa using hz.stanza.sheet (x := sp z)
  have ht := he.self_of_nhds
  unfold hum; rw [res_mulVec l ht.cd_wave, res_series hv (fun j => ht.ink.cd_part)]
  rw [tx_zero]
  intro j hj u hu
  exact (h u hu).mono fun _ hh => hh.ink.ca_load hj

namespace Run

local notation "z₀" => tx s x
local notation "ζ" => cov (met l) s (x,k)
local notation "ρ" => cis (x ⬝ᵥ k)
local notation "ⅈ" => Complex.I

private lemma star_vec (m : Mtx) (v : Ten ℂ) :
    star (m *ᵥ star v) = bar m *ᵥ v := by
  funext i
  change (starRingEnd ℂ) (∑ j, m i j * (starRingEnd ℂ) (v j)) = _
  simp only [map_sum, map_mul, starRingEnd_self_apply]
  rfl

private lemma cis_flip :
    star (cis (x ⬝ᵥ (-k))) = ρ := by
  simp [cis, ← Complex.exp_conj]

variable (h : Run l n s s k)
include h

lemma initial :
    hum l false n s k v z₀ = ρ • v := by
  rw [hum, phi_start, series_start h.domain, Matrix.smul_mulVec, Matrix.one_mulVec]

lemma pd_start (i : Fin 4) :
    pd i (hum l imp n s k v) z₀ =
    ρ • ((pd i (series l s imp n k) z₀ + ⅈ • ζ i • series l s imp n k z₀) *ᵥ v) := by
  have dp : pd i (phi l s k) z₀ = ζ i := by
    simpa [grad, label, seed_start] using congrFun (h.stanza.grad_eq (x := x)) i
  calc
    _ = pd i (fun z => cis (phi l s k z) • series l s imp n k z) z₀ *ᵥ v :=
      pd_clm_comp (playVec v) ((h.cd_wave (imp := imp)).differentiableAt (by decide))
    _ = _ := by
      rw [pd_cis (h.stanza.cd_phi.differentiableAt (by decide))
        (h.ink.cd_series.differentiableAt (by decide)), dp, phi_start, Matrix.smul_mulVec]

lemma dpart (hj : j ≤ n) : DifferentiableAt ℝ (part l s imp j k) z₀ :=
  (h.ink.cd_part hj).differentiableAt (by decide)

section
variable (hn : (l (tx s x)).a 0 0 = -1)
include hn

lemma seam :
    hum l true n s k v z₀ + star (hum l true n s (-k) (star v) z₀) = 0 := by
  simp only [hum, phi_start, Matrix.smul_mulVec, star_smul, star_vec, cis_flip]
  rw [series_bar h.domain hn, Matrix.neg_mulVec, smul_neg, add_neg_cancel]

lemma seam_pd (hm : Run l n s s (-k)) :
    pd 0 (hum l true n s k v + star (hum l true n s (-k) (star v))) z₀ =
    ρ • (v + jump s (part l s true n) (x,k) *ᵥ v) := by
  have dm : DifferentiableAt ℝ (hum l true n s (-k) (star v)) z₀ :=
    hm.cd.differentiableAt (by decide)
  have e : pd 0 (star (hum l true n s (-k) (star v))) z₀ =
      star (pd 0 (hum l true n s (-k) (star v)) z₀) :=
    pd_clm_comp (starL' ℝ).toContinuousLinearMap dm
  have ds : DifferentiableAt ℝ (star (hum l true n s (-k) (star v))) z₀ :=
    (starL' ℝ).differentiableAt.comp _ dm
  rw [pd_add (h.cd.differentiableAt (by decide)) ds, e,
    h.pd_start, hm.pd_start, star_smul, star_vec, cis_flip,
    ← smul_add, ← Matrix.add_mulVec, series_seam h.domain hn (fun _ => h.dpart)
      (fun _ => hm.dpart), Matrix.add_mulVec, Matrix.one_mulVec]
end

local notation "A" => series l s true n
local notation "P" => part l s true n
local notation "g" => LC.a (l z₀)

/-- Seam readout for one sector of an impulse. -/
lemma flux (hm : Run l n s s (-k)) :
    cis (-(x ⬝ᵥ k)) • ((-2:ℝ) • ∑ i, g 0 i • pd i (hum l true n s k v) z₀) - v =
      ((-2:ℝ) • (∑ i, g 0 i • pd i (A k) z₀) -
        jump s A (x,k) + jump s P (x,k)) *ᵥ v := by
  have u : cis (-(x ⬝ᵥ k)) * ρ = 1 := by simp [cis, ← Complex.exp_add]
  have f : (-2:ℝ) * (∑ i, g 0 i * ζ i) = 2 * speed l s (x,k) := by
    unfold speed
    rw [neg_mul, mul_neg]
    rfl
  simp only [h.pd_start, smul_comm (g 0 _) ρ, ← Finset.smul_sum]
  rw [smul_comm (-2:ℝ) ρ, smul_smul, u, one_smul, sub_eq_iff_eq_add]
  simp only [← Matrix.smul_mulVec, ← Matrix.sum_mulVec, smul_add, Finset.sum_add_distrib,
    smul_comm (g 0 _) ⅈ, smul_smul (g 0 _) (ζ _), ← Finset.smul_sum, ← Finset.sum_smul]
  have e := jump_series h.domain (n := n) (x := x) (fun _ => h.dpart) (fun _ => hm.dpart)
  rw [smul_comm _ ⅈ, smul_smul (-2:ℝ), f, eq_sub_of_add_eq' e]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  abel

end Run

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.WKB
