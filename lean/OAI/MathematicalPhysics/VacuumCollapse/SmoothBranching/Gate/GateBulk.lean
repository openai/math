module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.BulkForms
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.WaveEscapeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Bulk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsBasic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Prolonged wave energy estimates

Proofs for `BulkForms`, then `makeCore` and `makeBulk`.

* The robust pointwise estimate for the prolonged current is
  `Bulk.current_bounds`. It applies whenever we have engineered strict
  negativity as a form on stencil jets at a periodic reference.
* To obtain such negativity we use `Aux.CoreAPI`. On the core containing
  finitely many periodic trapped rays, choose the weight starting from
  elementary potentials near the rays (bulk pin cancellation), and propagate strict
  negativity using escape functions. This part allows for a constant
  twist, as needed for finite-order auxiliary expansion.
* Finally, specialize to the neutral pin region: `BulkAPI`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Function Set
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## BulkFormsProof -/

namespace Bulk

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section

variable {X : Type} [TopologicalSpace X]
  (b : ℝ) (m : ℕ) {g : X → Mat 4 4} {q : X → Coeff E}
  {B : X → Fiber E} {dB : X → Fin 4 → Fiber E} {df : X → V 4 →L[ℝ] ℝ}

public theorem flux_quad (cg : Continuous g) (cB : Continuous B) :
    Quad (fun x => flux (m := m) b (g x) (B x)) where
  cont := by
    unfold flux
    refine continuous_finsetSum _ fun i _ => ?_
    exact continuous_stress (cg.comp continuous_fst) (cB.comp continuous_fst)
      ((kick b).continuous.comp ((continuous_apply i).comp continuous_snd))
  smul x c w := by
    simp only [flux, Pi.smul_apply, map_smul, stress_smul, Finset.smul_sum]

local notation "W" => (Word m → Jet1 E)
local notation "Y" => (Word m → E)

public theorem div_quad (cq : Continuous q) (cB : Continuous B) (cdB : Continuous dB) :
    Quad (fun x (v : W × Y) => div b (q x) (B x) (dB x) v.1 v.2) where
  cont := by
    have cw (i) : Continuous (fun p : X × W × Y => p.2.1 i) :=
      (continuous_apply i).comp continuous_snd.fst
    have cq' : Continuous (fun p : X × W × Y => q p.1) := cq.comp continuous_fst
    have cslot := continuous_slot cq'.snd.fst
      (continuous_pi (fun i => (cw i).snd))
    unfold div
    refine continuous_finsetSum _ fun i _ => ?_
    exact continuous_kickBulk b cq'.fst cq'.snd.fst
      (cB.comp continuous_fst) (cdB.comp continuous_fst) (cw i)
      (((cq'.snd.snd.clm_apply (cw i)).sub ((continuous_apply i).comp cslot)).add
        ((continuous_apply i).comp continuous_snd.snd))
  smul x c v := by
    have e : (fun j => ((c • v.1) j).2) = c • fun j => (v.1 j).2 := rfl
    unfold div
    rw [Prod.smul_fst, Prod.smul_snd, e, slot_smul]
    simp only [Pi.smul_apply, map_smul, ← smul_sub, ← smul_add,
      kickBulk_smul, smul_eq_mul, Finset.mul_sum]

public theorem div_zero_quad (cq : Continuous q) (cB : Continuous B) (cdB : Continuous dB) :
    Quad (fun x (w : W) => div b (q x) (B x) (dB x) w 0) :=
  (div_quad b m cq cB cdB).pre (ContinuousLinearMap.inl ℝ W Y)

public theorem stencil_conic : ClosedConic {w : W | Stencil (fun i => (w i).2)} where
  closed := isClosed_stencil.preimage (continuous_pi fun i => (continuous_apply i).snd)
  smul c _ hw := Stencil.smul hw c

public theorem isOpen_strict [FiniteDimensional ℝ E]
    (cq : Continuous q) (cB : Continuous B) (cdB : Continuous dB) (cdf : Continuous df) :
    IsOpen {x | Strict b (q x) (B x) (dB x) (df x) m} :=
  isOpen_neg (stencil_conic m)
    ((div_zero_quad b m cq cB cdB).add ((flux_quad b m cq.fst cB).map cdf))

end

variable {m : ℕ}

public theorem flux_causal [FiniteDimensional ℝ E] [StressAPI]
    (b : ℝ) {g : Mat 4 4} {B : Fiber E} (hg : GoodWave g) (hB : PosFiber B)
    (w : Word m → Jet1 E) :
    (waveCone g).causal (flux b g B w) :=
  (StressAPI.good hg).causal_sum fun _ _ => StressAPI.causal hg hB _

public theorem flux_pos [FiniteDimensional ℝ E] [StressAPI]
    (b : ℝ) {g : Mat 4 4} {B : Fiber E} (hg : GoodWave g) (hB : PosFiber B)
    {w : Word m → Jet1 E} (hw : w ≠ 0) :
    0 < flux b g B w 0 := by
  rw [flux, Finset.sum_apply]
  apply Finset.sum_pos'
  · exact fun _ _ => (StressAPI.goodWave_iff.mp hg).causal_nonneg (StressAPI.causal hg hB _)
  · have : ∃ i, w i ≠ 0 := by
      by_contra! he
      exact hw (funext he)
    obtain ⟨i, hi⟩ := this
    exact ⟨i, Finset.mem_univ _, StressAPI.positive hg hB (kick_ne_zero b hi)⟩

/-! ### Current robustness -/

variable {B : V 4 → Fiber E} {f : V 4 → ℝ}

theorem divergence [StressAPI] (b : ℝ) (cB : ContDiff ℝ 1 B) (cf : ContDiff ℝ 1 f)
    {g : V 4 → Mat 4 4} {U : Word m → V 4 → E} {x : V 4} (A : Jet1 E →L[ℝ] E)
    (cg : ContDiffAt ℝ 1 g x) (cU : ∀ i, ContDiffAt ℝ 2 (U i) x)
    (hg : GoodWave (g x)) (hB : PosFiber (B x)) :
    ContDiffAt ℝ 1 (current b B f g U) x ∧
    currentDiv (current b B f g U) x =
      Real.exp (f x) *
      (div b (g x, grad g x, A) (B x) (grad B x) (towerJet U x) (towerErr g A U x)
       + fderiv ℝ f x (flux b (g x) (B x) (towerJet U x))) := by
  let J y := flux b (g y) (B y) (towerJet U y)
  let j i y := stress (g y) (B y) (kick b (towerJet U y i))
  have cj i : ContDiffAt ℝ 1 (j i) x :=
    kick_stress_smooth b cg cB.contDiffAt (cU i)
  have cJ : ContDiffAt ℝ 1 J x := ContDiffAt.sum (f := j) (s := Finset.univ) (fun i _ => cj i)
  have ce : ContDiffAt ℝ 1 (fun y => Real.exp (f y)) x := cf.contDiffAt.exp
  refine ⟨ce.smul cJ, ?_⟩
  have idiv : currentDiv J x =
      div b (g x, grad g x, A) (B x) (grad B x) (towerJet U x) (towerErr g A U x) := by
    change currentDiv (fun y => ∑ i, j i y) x = _
    rw [currentDiv_sum (fun i => (cj i).differentiableAt (by simp))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e :
        A (towerJet U x i) - slot (grad g x) (fun j => (towerJet U x j).2) i
          + towerErr g A U x i = wavePrincipal (g x) (U i) x := by
      dsimp only [towerErr, towerJet]
      abel
    dsimp only
    rw [e]
    exact kick_divergence b cg cB.contDiffAt (cU i) hg hB
  change currentDiv (fun y => Real.exp (f y) • J y) x = _
  rw [currentDiv_smul (ce.differentiableAt (by simp)) (cJ.differentiableAt (by simp)),
    idiv, fderiv_exp (cf.differentiable (by simp) x), mul_add, add_comm]
  rfl

theorem continuous_grad {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : V 4 → F} (ha : ContDiff ℝ 1 a) :
    Continuous (grad a) :=
  continuous_pi fun _ => (ha.continuous_fderiv (by simp)).clm_apply continuous_const

theorem periodic_deriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : V 4 → F} {z : V 4} (ha : Periodic a z) : Periodic (fderiv ℝ a) z := by
  intro x
  rw [← fderiv_comp_add_right, funext ha]

theorem periodic_grad {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : V 4 → F} {z : V 4} (ha : Periodic a z) : Periodic (grad a) z := by
  intro x
  rw [← grad_translate, funext ha]

variable [FiniteDimensional ℝ E] [StressAPI] {b : ℝ}
  {T S : Set (V 4)} {p : V 4 → Coeff E}

attribute [local irreducible] flux div

theorem robust_cell
    (pos : ∀ x, PosFiber (B x))
    (cB : ContDiff ℝ 1 B) (cf : ContDiff ℝ 1 f)
    (hS : IsCompact S) (cp : ContinuousOn p S)
    (strict : ∀ x ∈ S, Strict b (p x) (B x) (grad B x) (fderiv ℝ f x) m)
    {C : Set (Coeff E)} (hC : IsCompact C) (hg : ∀ q ∈ C, GoodWave q.1) :
    ∃ K δ ε : ℝ, 0 < K ∧ 0 < δ ∧ 0 < ε ∧
      ∀ x ∈ S, ∀ q ∈ C, ∀ w : Word m → Jet1 E, Stencil (fun i => (w i).2) →
        ∀ y, Bounds K δ (dist q (p x) ≤ ε) ‖w‖ ‖y‖
          (Real.exp (f x) • flux b q.1 (B x) w)
          (Real.exp (f x) * (div b q (B x) (grad B x) w y
            + fderiv ℝ f x (flux b q.1 (B x) w))) := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let x (a : S × C) := a.1.val
  let q (a : S × C) := a.2.val
  have cx : Continuous x := continuous_subtype_val.comp continuous_fst
  have cq : Continuous q := continuous_subtype_val.comp continuous_snd
  have cd : Continuous (fun a => dist (q a) (p (x a))) :=
    cq.dist (cp.domRestrict.comp continuous_fst)
  have qJ := flux_quad b m cq.fst (cB.continuous.comp cx)
  have qD := div_quad b m cq (cB.continuous.comp cx) ((continuous_grad cB).comp cx)
  have cdf := (cf.continuous_fderiv (by simp)).comp cx
  have ce : Continuous (fun a => Real.exp (f (x a))) := (cf.continuous.comp cx).rexp
  let D a (v : (Word m → Jet1 E) × (Word m → E)) :=
    Real.exp (f (x a)) * (div b (q a) (B (x a)) (grad B (x a)) v.1 v.2 +
      fderiv ℝ f (x a) (flux b (q a).1 (B (x a)) v.1))
  have pre := (qJ.map cdf).pre (ContinuousLinearMap.fst ℝ _ (Word m → E))
  have ch : Quad D := (qD.add pre).scale ce
  obtain ⟨K, δ, ε, h1, h2, h3, h⟩ := robust (stencil_conic m) cd (fun _ => dist_nonneg)
    (qJ.scale ce) ch
    (fun a _ hw =>
      mul_pos (Real.exp_pos _) (flux_pos b (hg _ a.2.prop) (pos (x a)) hw))
    (by
      intro a ha w hw hn
      change dist (q a) (p (x a)) = 0 at ha
      dsimp only [D]
      rw [dist_eq_zero.mp ha]
      exact mul_neg_of_pos_of_neg (Real.exp_pos _) (strict (x a) a.1.prop w hw hn))
  exact ⟨K, δ, ε, h1, h2, h3, fun x hx q hq w hw y => h (⟨x, hx⟩, ⟨q, hq⟩) w hw y⟩

/-- Robust current bounds on T once strict negativity holds on a compact
representative cell S. -/
public theorem current_bounds
    (pos : ∀ x, PosFiber (B x))
    (cB : ContDiff ℝ 1 B) (cf : ContDiff ℝ 1 f)
    (rep : ∀ x ∈ T, ∃ z, x + z ∈ S ∧ Periodic p z ∧ Periodic B z ∧ Periodic f z)
    (hS : IsCompact S) (cp : ContinuousOn p S)
    (strict : ∀ x ∈ S, Strict b (p x) (B x) (grad B x) (fderiv ℝ f x) m)
    {C : Set (Coeff E)} (hC : IsCompact C) (hg : ∀ q ∈ C, GoodWave q.1) :
    ∃ K δ ε : ℝ, 0 < K ∧ 0 < δ ∧ 0 < ε ∧
      ∀ {g : V 4 → Mat 4 4} {A : Jet1 E →L[ℝ] E} {U : Word m → V 4 → E} {x : V 4},
        x ∈ T →
        (g x, grad g x, A) ∈ C →
        ContDiffAt ℝ 1 g x →
        (∀ i, ContDiffAt ℝ 2 (U i) x) →
        Stencil (fun i => grad (U i) x) →
        CurrentBounds K δ (dist (g x, grad g x, A) (p x) ≤ ε)
          ‖towerJet U x‖ ‖towerErr g A U x‖ (current b B f g U) x ∧
        (waveCone (g x)).causal (current b B f g U x) := by
  obtain ⟨K, δ, ε, h1, h2, h3, h⟩ := robust_cell pos cB cf hS cp strict hC hg
  refine ⟨K, δ, ε, h1, h2, h3, ?_⟩
  intro g A U x hx hq cg cU hs
  have hg' : GoodWave (g x) := hg _ hq
  refine ⟨?_, Cone.causal.smul (flux_causal b hg' (pos x) _) (Real.exp_pos _).le⟩
  obtain ⟨z, hz, pp, pB, pf⟩ := rep x hx
  obtain ⟨smooth, hd⟩ := divergence b cB cf A cg cU hg' (pos x)
  have hb := h _ hz _ hq (towerJet U x) hs (towerErr g A U x)
  rw [pp, pf, pB, periodic_grad pB, periodic_deriv pf, ← hd] at hb
  exact ⟨smooth, hb.lower, hb.upper, hb.coarse, hb.decay⟩

end Bulk

/-!
## Bulk pin: cancellation on a periodic ray

The flux estimate relies on two potentials. One with gradient k penalizes
all jets except pure null jets along the pin. For these exceptional jets
we show that the other potential already gives strict damping. It consists of
* −m log |k|² to cancel the prolongation commutator (`slot`), modulo
  a term related to the frequency rate on the ray;
* −log h to convert the stress derivative terms to half-density transport.

More explicitly, suppress sum over word indices I and evaluate on pure
jets (0,k⊗v_I). Write d=∂ᵢgⁱʲ kⱼ, h=(g k)₀, prime for ray derivative.
Using the Hamilton equation for k with defect a, the untwisted bulk
plus weight variation, divided by 2h², is

    B'(v,v) + ((d+h')/h - a + φ') B(v,v) + B(v, A(0,k⊗v) − slot)/h.

Here A−slot is the source in the exact prolonged system ignoring errors.
The summed slot term B(v,slot)/h equals

    m (2a − (log |k|²)') B(v,v)

by the algebraic stencil identity. Thus setting φ = −log h − m log |k|²
leaves exactly the Lyapunov derivative evaluated at v, negative definite.
This is the mechanism by which the entire prolonged tower inherits
the **same** ray damping in the neutral case.

See `pure_pin`.
-/

namespace Bulk

open Finset

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-! ### Pointwise identities -/

section

theorem freeTerm_pure (g dg : Mat 4 4) (B dB : Fiber E)
    (v : E) {k : V 4} (hk : bil g k k = 0) (r : Fin 4) :
    freeTerm g dg B dB (pureJet k v) r =
      (2 * (g *ᵥ k) 0 * (dg *ᵥ k) r + 2 * (g *ᵥ k) r * (dg *ᵥ k) 0
        - g 0 r * bil dg k k) * B v v
      + 2 * (g *ᵥ k) 0 * (g *ᵥ k) r * dB v v := by
  calc
    _ = (((dg *ᵥ k) r * (g *ᵥ k) 0 + (g *ᵥ k) r * (dg *ᵥ k) 0) * 2
          - bil dg k k * g 0 r - bil g k k * dg 0 r) * B v v +
        ((g *ᵥ k) r * (g *ᵥ k) 0 * 2 - bil g k k * g 0 r) * dB v v := by
      simp only [freeTerm, pureJet, map_smul, smul_apply, smul_eq_mul,
        map_zero, mul_zero, add_zero, sub_zero]
      simp only [bil, Matrix.mulVec, dotProduct, add_mul, sub_mul, sum_mul]
      simp only [Finset.mul_sum, sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      unfold dStressCoeff stressCoeff
      ring
    _ = _ := by rw [hk]; ring

variable {q : Coeff E} {B : Fiber E} {dB : Fin 4 → Fiber E} {k : V 4}
  {h a : ℝ} {v : E}

theorem raw_pure {k' u : V 4} {h' : ℝ} {B' : Fiber E}
    (hk : bil q.1 k k = 0) (hh : (q.1 *ᵥ k) 0 = h) (hu : q.1 *ᵥ k = h • u)
    (ham : ∀ i, bil (q.2.1 i) k k = -2 * h * (k' i - a * k i))
    (hh' : h' = (∑ i, u i * (q.2.1 i *ᵥ k) 0) + (q.1 *ᵥ k') 0)
    (hB : B' = ∑ i, u i • dB i)
    (source : E) :
    rawbulk q.1 q.2.1 B dB (pureJet k v) source =
      2 * h * (((∑ i, (q.2.1 i *ᵥ k) i) + h' - a * h) * B v v
        + h * B' v v + B v source) := by
  have h1 i :
      freeTerm q.1 (q.2.1 i) B (dB i) (pureJet k v) i =
        2 * h * (((q.2.1 i *ᵥ k) i + u i * (q.2.1 i *ᵥ k) 0
            + q.1 0 i * k' i - a * (q.1 0 i * k i)) * B v v
          + h * (u i * dB i v v)) := by
    rw [freeTerm_pure _ _ _ _ _ hk, ham, hh, hu, Pi.smul_apply, smul_eq_mul]
    ring
  change ∑ i, q.1 0 i * k i = h at hh
  have h2 : (∑ i, q.1 0 i • (pureJet k v).2 i) = h • v := by
    simp only [pureJet, smul_smul, ← sum_smul, hh]
  rw [rawbulk, h2, map_smul, hh', hB]
  simp only [freebulk, h1, ← Finset.mul_sum, sum_add_distrib, ← sum_mul, sum_sub_distrib, hh,
    _root_.sum_apply, smul_apply, smul_eq_mul]
  rw [add_assoc (∑ i, (q.2.1 i *ᵥ k) i), ← mul_assoc (2 : ℝ) h, mul_add (2 * h) _ (B v source)]
  rfl

theorem slot_identity {k' : V 4} {w : Word m → Jet1 E} {v : Word m → E}
    (hs : Stencil (fun i => (w i).2)) (hv : ∀ i, w i = pureJet k (v i))
    (ham : ∀ i, bil (q.2.1 i) k k = -2 * h * (k' i - a * k i))
    (hn : k ⬝ᵥ k ≠ 0) :
    (∑ i, B (v i) (slot q.2.1 (fun j => (w j).2) i)) =
      h * (2 * m * a + 2 * -(m : ℝ) * (k ⬝ᵥ k') / (k ⬝ᵥ k)) * ∑ i, B (v i) (v i) := by
  apply mul_left_cancel₀ hn
  rw [hs.slot_sum (v := v) (d := k' - a • k) (by intro i b; rw [hv]; rfl) B ham,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, ← mul_assoc (k ⬝ᵥ k)]
  congr 1
  field_simp
  ring

def lyap (q : Coeff E) (k : V 4) (h a : ℝ) (m : ℕ) (B B' : Fiber E) (v : E) : ℝ :=
  B' v v + ((∑ i, (q.2.1 i *ᵥ k) i) / h - (2 * m + 1) * a) * B v v
    + B v (q.2.2 (pureJet k v)) / h

theorem pure_neg [StressAPI] {k' u : V 4} {h' : ℝ} {B' : Fiber E}
    (hk : bil q.1 k k = 0) (hh : (q.1 *ᵥ k) 0 = h) (hu : q.1 *ᵥ k = h • u)
    (ham : ∀ i, bil (q.2.1 i) k k = -2 * h * (k' i - a * k i))
    (hh' : h' = (∑ i, u i * (q.2.1 i *ᵥ k) 0) + (q.1 *ᵥ k') 0)
    (hB : B' = ∑ i, u i • dB i)
    (hh0 : 0 < h) (hn : k ⬝ᵥ k ≠ 0)
    (hl : ∀ v, v ≠ 0 → lyap q k h a m B B' v < 0)
    {df : V 4 →L[ℝ] ℝ}
    (hdf : df u = 2 * -(m : ℝ) * (k ⬝ᵥ k') / (k ⬝ᵥ k) + -(h' / h))
    {w : Word m → Jet1 E} (hs : Stencil (fun i => (w i).2)) (hw : w ≠ 0)
    (hp : ∀ i, ∃ v, w i = pureJet k v) :
    ∑ i, (rawbulk q.1 q.2.1 B dB (w i) (q.2.2 (w i) - slot q.2.1 (fun j => (w j).2) i)
      + df (stress q.1 B (w i))) < 0 := by
  choose v hv using hp
  let c := 2 * -(m : ℝ) * (k ⬝ᵥ k') / (k ⬝ᵥ k)
  have term i y : rawbulk q.1 q.2.1 B dB (w i) (q.2.2 (w i) - y) + df (stress q.1 B (w i)) =
      2 * h * (h * lyap q k h a m B B' (v i) +
        (h * (2 * m * a + c) * B (v i) (v i) - B (v i) y)) := by
    change df u = c + -(h' / h) at hdf
    rw [hv, raw_pure hk hh hu ham hh' hB, map_sub, StressAPI.pure _ hk, hh, hu,
      map_smul, map_smul, hdf, smul_eq_mul, smul_eq_mul, lyap]
    field_simp
    ring
  have neg : ∑ i, lyap q k h a m B B' (v i) < 0 := by
    apply sum_neg'
    · intro i _
      rcases eq_or_ne (v i) 0 with e | e
      · simp [lyap, e]
      exact (hl _ e).le
    · have : ∃ i, v i ≠ 0 := by
        by_contra! he
        apply hw
        funext i
        rw [hv, he]
        simp [pureJet]
        rfl
      obtain ⟨i, hi⟩ := this
      exact ⟨i, mem_univ i, hl _ hi⟩
  simp_rw [term]
  rw [← Finset.mul_sum, sum_add_distrib, ← Finset.mul_sum, sum_sub_distrib,
    ← Finset.mul_sum, slot_identity hs hv ham hn, sub_self, add_zero]
  exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg hh0 neg)

end

/-! ### Ray derivative formulas -/

variable {γ k : ℝ → V 4}

theorem hasDeriv_comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : V 4 → F}
    (cf : ContDiff ℝ 1 f) (cγ : ContDiff ℝ 1 γ) (t : ℝ) :
    HasDerivAt (f ∘ γ) (∑ i, deriv γ t i • grad f (γ t) i) t := by
  have h := ((cf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (cγ.differentiable (by simp) t).hasDerivAt)
  rw [fderiv_apply_eq_sum_pd] at h
  exact h

def hCLM : Mat 4 4 →L[ℝ] V 4 →L[ℝ] ℝ :=
  let row : Mat 4 4 →ₗ[ℝ] V 4 :=
    ⟨⟨fun g => g 0, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp ((dotProductBilin ℝ ℝ).comp row))

theorem deriv_h {g : V 4 → Mat 4 4}
    (cg : ContDiff ℝ 1 g) (cγ : ContDiff ℝ 1 γ) (ck : ContDiff ℝ 1 k) (t : ℝ) :
    deriv (fun s => hCLM (g (γ s)) (k s)) t =
      (∑ i, deriv γ t i * (grad g (γ t) i *ᵥ k t) 0)
      + (g (γ t) *ᵥ deriv k t) 0 := by
  have hp : HasDerivAt (fun s => ((g ∘ γ) s, k s))
      ((∑ i, deriv γ t i • grad g (γ t) i), deriv k t) t :=
    (hasDeriv_comp cg cγ t).prodMk (ck.differentiable (by simp) t).hasDerivAt
  calc
    _ = hCLM (g (γ t)) (deriv k t)
        + hCLM (∑ i, deriv γ t i • grad g (γ t) i) (k t) :=
      ((hCLM.isBoundedBilinearMap.hasFDerivAt _).comp_hasDerivAt t hp).deriv
    _ = _ := by
      rw [add_comm]
      simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul]
      rfl

/-! ### Potentials along one ray -/

theorem hWeight {τ : V 4} {h : ℝ → ℝ}
    (ch : ContDiff ℝ 1 h) (ph : Periodic h (τ 0)) (hn : ∀ t, h t ≠ 0) :
    ∃ f, Potential τ f ∧ ∀ x v, fderiv ℝ f x v = -(deriv h (x 0) / h (x 0)) * v 0 := by
  refine ⟨(-(fun t => Real.log (h t))) ∘ timeProj, ⟨?_, ?_⟩, ?_⟩
  · intro x
    exact congrArg (fun a => -Real.log a) (ph (x 0))
  · exact (ch.log hn).neg.comp timeProj.contDiff
  · intro x v
    have ht := (((ch.differentiable (by simp) (timeProj x)).hasDerivAt.log (hn _)).neg)
    rw [(ht.hasFDerivAt.comp x timeProj.hasFDerivAt).fderiv, mul_comm]
    rfl

variable {p : V 4 → Coeff E} {P a : ℝ}

def PureNeg (q : Coeff E) (B : Fiber E) (dB : Fin 4 → Fiber E)
    (df : V 4 →L[ℝ] ℝ) (k : V 4) (m : ℕ) : Prop :=
  ∀ w : Word m → Jet1 E, Stencil (fun i => (w i).2) → w ≠ 0 →
    (∀ i, ∃ v, w i = pureJet k v) →
    ∑ i, (rawbulk q.1 q.2.1 B dB (w i) (q.2.2 (w i) - slot q.2.1 (fun j => (w j).2) i)
      + df (stress q.1 B (w i))) < 0

theorem pure_pin [StressAPI]
    (cg : ContDiff ℝ 1 (fun x => (p x).1))
    (pg : Periodic (fun x => (p x).1) (tx P 0))
    (hg : ∀ x, grad (fun y => (p y).1) x = (p x).2.1)
    (ray : Hamilton P (fun x => (p x).1) (fun x => (p x).2.1) γ k a)
    (damp : Damping P p γ k a m) :
    ∃ B : V 4 → Fiber E, Periodic B (tx P 0) ∧ ContDiff ℝ 1 B ∧ (∀ x, PosFiber (B x)) ∧
      ∃ z f, Potential (tx P 0) z ∧ Potential (tx P 0) f ∧
        ∀ t, (∀ v, fderiv ℝ z (γ t) v = k t ⬝ᵥ v) ∧
          PureNeg (p (γ t)) (B (γ t)) (grad B (γ t)) (fderiv ℝ f (γ t)) (k t) m := by
  let τ : V 4 := tx P 0
  let h t := hCLM (p (γ t)).1 (k t)
  have ch : ContDiff ℝ 1 h := by
    have := hCLM.isBoundedBilinearMap.contDiff.comp ((cg.comp ray.smooth).prodMk ray.smooth_k)
    exact this
  have ph : Periodic h P := by
    intro t
    dsimp [h]
    have e : (p (γ t + τ)).1 = (p (γ t)).1 := pg _
    rw [ray.shift, e, ray.periodic_k]
  have hh t : ((p (γ t)).1 *ᵥ k t) 0 = h t := rfl
  have hn t : h t ≠ 0 := (ray.future t).ne'
  have kn t : k t ⬝ᵥ k t ≠ 0 := by
    intro h0
    apply hn t
    rw [← hh, dotProduct_self_eq_zero.mp h0, Matrix.mulVec_zero]
    rfl
  have vel t : (p (γ t)).1 *ᵥ k t = h t • deriv γ t := ray.velocity t
  have orth t : k t ⬝ᵥ deriv γ t = 0 := by
    have he : k t ⬝ᵥ ((p (γ t)).1 *ᵥ k t) = 0 := ray.null t
    rw [vel, dotProduct_smul, smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (hn t)
  obtain ⟨z, cz, hz⟩ := marker (τ := τ)
    ray.smooth ray.smooth_k ray.shift ray.periodic_k orth
  obtain ⟨f, cf, hf⟩ := logWeight (τ := τ) ray.smooth_k ray.periodic_k kn (-(m : ℝ))
  obtain ⟨j, cj, hj⟩ := hWeight (τ := τ) ch ph hn
  obtain ⟨b, cb, pb, pos, ly⟩ := damp
  let B := b ∘ timeProj
  have cB : ContDiff ℝ 1 B := cb.comp timeProj.contDiff
  have hB t : B (γ t) = b t := congrArg b (ray.time t)
  refine ⟨B, fun x => pb (x 0), cB, fun _ => pos _, z, f + j, cz, cf.add cj, ?_⟩
  intro t
  refine ⟨?_, ?_⟩
  · simpa only [ray.time] using hz (γ t) (by rw [ray.time])
  have time : deriv γ t 0 = 1 := by
    apply mul_left_cancel₀ (hn t)
    rw [mul_one]
    exact ((congrFun (vel t) 0).symm).trans (hh t)
  rw [hB]
  intro w hs hw hp
  apply pure_neg (B' := deriv b t) (h' := deriv h t) (a := a) (k' := deriv k t)
    (ray.null t) (hh t) (vel t) _ _ _ (ray.future t) (kn t) (ly t) _ hs hw hp
  · intro i
    rw [ray.ham, hh]
    field_simp [hn t]
    ring
  · simpa only [hg] using deriv_h cg ray.smooth ray.smooth_k t
  · have he : B ∘ γ = b := funext hB
    simpa only [he] using (hasDeriv_comp cB ray.smooth t).deriv
  · rw [fderiv_add (cf.d _) (cj.d _), add_apply, hf, hj, ray.time, time, mul_one, mul_one]

end Bulk

namespace Bulk

open Filter Topology Set Function

/-! ### Extending data near finitely many rays -/

variable {ι : Type} [Fintype ι] {P : ℝ} {γ : ι → ℝ → V 4}

theorem ray_bump
    (hp : 0 < P) (cγ : ∀ i, ContDiff ℝ 1 (γ i))
    (pγ : ∀ i t, γ i (t + P) = γ i t + tx P 0)
    (time : ∀ i t, γ i t 0 = t)
    (sep : ∀ i j, i ≠ j → ∀ t, γ i t ≠ γ j t) (i : ι) :
    ∃ χ : V 4 → ℝ, ContDiff ℝ 1 χ ∧ Periodic χ (tx P 0) ∧ (∀ x, χ x ∈ Icc 0 1) ∧
      (∀ t, χ =ᶠ[𝓝 (γ i t)] 1) ∧ ∀ j, j ≠ i → ∀ t, χ =ᶠ[𝓝 (γ j t)] 0 := by
  let d (x : V 4) := x - γ i (x 0)
  have cd : ContDiff ℝ 1 d := contDiff_id.sub ((cγ i).comp timeProj.contDiff)
  have pd : Periodic d (tx P 0) := fun x => by
    simp [d, pγ]
  let I := Icc 0 P
  let S := ⋃ j : {j : ι // j ≠ i}, (d ∘ γ j) '' I
  have hs : IsCompact S :=
    isCompact_iUnion fun j => isCompact_Icc.image (cd.continuous.comp (cγ j).continuous)
  have h0 : 0 ∈ Sᶜ := by
    intro h
    obtain ⟨j, t, -, he⟩ := mem_iUnion.mp h
    apply sep _ _ j.property t
    simpa only [comp_apply, d, time, sub_eq_zero] using he
  obtain ⟨r, hr, hb⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (hs.isClosed.isOpen_compl.mem_nhds h0)
  let b : ContDiffBump (0 : V 4) := ⟨r/2, r, half_pos hr, half_lt_self hr⟩
  refine ⟨b ∘ d, (b.contDiff (n := 1)).comp cd, pd.comp b, fun _ => ⟨b.nonneg, b.le_one⟩, ?_, ?_⟩
  · intro t
    have hd := cd.continuous.tendsto (γ i t)
    rw [show d (γ i t) = 0 by simp [d, time]] at hd
    exact b.eventuallyEq_one.comp_tendsto hd
  · intro j hji t
    have hm : d (γ j t) ∈ S := by
      have per : Periodic (d ∘ γ j) P := fun s => by
        simpa only [comp_apply, pγ] using pd (γ j s)
      obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico hp t 0
      exact mem_iUnion.mpr ⟨⟨j, hji⟩, _, Ico_subset_Icc_self (by simpa using hn), per.zsmul n t⟩
    have hlt : r < dist (d (γ j t)) 0 := lt_of_not_ge fun h => hb h hm
    have he := (cd.continuous.dist continuous_const).continuousAt.eventually
      (lt_mem_nhds hlt)
    exact he.mono fun x hx => b.zero_of_le_dist (le_of_lt hx)

variable [Nonempty ι]

/-- Given periodic C¹ functions indexed by disjoint periodic curves,
blend them into one function agreeing with each near the corresponding curve. -/
theorem blend {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hp : 0 < P) (cγ : ∀ i, ContDiff ℝ 1 (γ i))
    (pγ : ∀ i t, γ i (t + P) = γ i t + tx P 0)
    (time : ∀ i t, γ i t 0 = t)
    (sep : ∀ i j, i ≠ j → ∀ t, γ i t ≠ γ j t)
    {s : Set F} (hs : Convex ℝ s) {f : ι → V 4 → F}
    (hf : ∀ i, Periodic (f i) (tx P 0) ∧ ContDiff ℝ 1 (f i) ∧ ∀ x, f i x ∈ s) :
    ∃ g, Periodic g (tx P 0) ∧ ContDiff ℝ 1 g ∧ (∀ x, g x ∈ s) ∧
      ∀ i t, g =ᶠ[𝓝 (γ i t)] f i := by
  classical
  suffices ∀ u : Finset ι, ∃ g, Periodic g (tx P 0) ∧ ContDiff ℝ 1 g ∧ (∀ x, g x ∈ s) ∧
      ∀ i ∈ u, ∀ t, g =ᶠ[𝓝 (γ i t)] f i by simpa using this Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty =>
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨_, (hf i).1, (hf i).2.1, (hf i).2.2, by simp⟩
  | @insert i u hi hu =>
    obtain ⟨g, pg, cg, hg, hge⟩ := hu
    obtain ⟨χ, cχ, pχ, hχ, hone, hzero⟩ := ray_bump hp cγ pγ time sep i
    obtain ⟨pi, ci, hi'⟩ := hf i
    refine ⟨fun x => χ x • f i x + (1 - χ x) • g x, ?_, ?_, ?_, ?_⟩
    · intro x
      dsimp
      rw [pχ, pi, pg]
    · exact (cχ.smul ci).add ((contDiff_const.sub cχ).smul cg)
    · exact fun x => hs (hi' x) (hg x) (hχ x).1 (sub_nonneg.mpr (hχ x).2) (add_sub_cancel _ _)
    · intro j hj' t
      rcases Finset.mem_insert.mp hj' with rfl | hj
      · filter_upwards [hone t] with x hx
        simp [hx]
      · have hji : j ≠ i := by rintro rfl; exact hi hj
        filter_upwards [hzero j hji t, hge j hj t] with x hx he
        simp [hx, he]

theorem blend_potential
    (hp : 0 < P) (cγ : ∀ i, ContDiff ℝ 1 (γ i))
    (pγ : ∀ i t, γ i (t + P) = γ i t + tx P 0)
    (time : ∀ i t, γ i t 0 = t)
    (sep : ∀ i j, i ≠ j → ∀ t, γ i t ≠ γ j t)
    {f : ι → V 4 → ℝ} (hf : ∀ i, Potential (tx P 0) (f i)) :
    ∃ g, Potential (tx P 0) g ∧ ∀ i t, g =ᶠ[𝓝 (γ i t)] f i := by
  obtain ⟨g, pg, cg, -, he⟩ := blend hp cγ pγ time sep (convex_univ : Convex ℝ (univ : Set ℝ))
    (f := f) fun i => ⟨(hf i).1, (hf i).2, fun _ => trivial⟩
  exact ⟨_, ⟨pg, cg⟩, he⟩

theorem gap_family
    (cγ : ∀ i, ContDiff ℝ 1 (γ i))
    (pγ : ∀ i t, γ i (t + P) = γ i t + tx P 0) :
    ∃ d : V 4 → ℝ, Periodic d (tx P 0) ∧ Continuous d ∧ (∀ x, 0 ≤ d x) ∧
      (∀ i x, d x ≤ dist x (γ i (x 0))) ∧
      ∀ x, d x = 0 → ∃ i, x = γ i (x 0) := by
  let f i (x : V 4) := dist x (γ i (x 0))
  have h := Finset.univ_nonempty (α := ι)
  refine ⟨fun x => Finset.univ.inf' h (fun i => f i x), ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simp [f, pγ]
  · exact Continuous.finset_inf'_apply h
      (fun i _ => continuous_id.dist ((cγ i).continuous.comp (continuous_apply 0)))
  · exact fun x => Finset.le_inf' h _ fun _ _ => dist_nonneg
  · exact fun i x => Finset.inf'_le (fun j => f j x) (Finset.mem_univ i)
  · intro x hx
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' h (fun i => f i x)
    exact ⟨i, dist_eq_zero.mp (hi.symm.trans hx)⟩

end Bulk

/-! ## Weight construction -/

namespace Bulk

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ}

/-- Starting test: there is a future null covector k matching dz, with
strict weighted negativity on pure k-jets. -/
def Start (q : Coeff E) (B : Fiber E) (dB : Fin 4 → Fiber E)
    (dz df : V 4 →L[ℝ] ℝ) (m : ℕ) : Prop :=
  ∃ k : V 4, bil q.1 k k = 0 ∧ 0 < (q.1 *ᵥ k) 0 ∧ (∀ v, dz v = k ⬝ᵥ v)
    ∧ PureNeg q B dB df k m

/-- The test implies strict negativity if the marker penalty vanishes:
then every jet is pure, so the twist doesn't affect the divergence. -/
theorem Start.key [FiniteDimensional ℝ E] [StressAPI]
    {q : Coeff E} {B : Fiber E} {dB : Fin 4 → Fiber E} {dz df : V 4 →L[ℝ] ℝ}
    (h : Start q B dB dz df m) (hq : GoodWave q.1) (hB : PosFiber B)
    (b : ℝ) (w : Word m → Jet1 E) (hs : Stencil (fun i => (w i).2)) (hw : w ≠ 0) :
    dz (flux b q.1 B w) ≤ 0 ∧
    (dz (flux b q.1 B w) = 0 → div b q B dB w 0 + df (flux b q.1 B w) < 0) := by
  obtain ⟨k, hn, hf, hz, hneg⟩ := h
  have slice := StressAPI.goodWave_iff.mp hq
  have hk : (waveCone q.1).causal (q.1 *ᵥ k) :=
    slice.causal_iff.mpr ⟨(hq.1.bil_lower k k).trans_le hn.le, hf.le⟩
  have hk0 : k ≠ 0 := by rintro rfl; simp at hf
  have nonpos i : dz (stress q.1 B (kick b (w i))) ≤ 0 := by
    rw [hz, ← slice.toLorentz.bil_raise_left, hq.1.inv_inv]
    exact slice.good.bil_causal hk (StressAPI.causal hq hB _)
  rw [flux, map_sum]
  refine ⟨Finset.sum_nonpos (fun i _ => nonpos i), fun he => ?_⟩
  have pure i : ∃ v, w i = pureJet k v := by
    have he' := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => nonpos i)).mp he i (Finset.mem_univ _)
    rw [hz] at he'
    obtain ⟨v, hv⟩ := StressAPI.null_pure hq hB hn hk0 he'
    exact ⟨v, (kick_eq_iff b (by rfl)).mp hv⟩
  rw [div, map_sum, ← Finset.sum_add_distrib]
  apply lt_of_eq_of_lt _ (hneg w hs hw pure)
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨v, hv⟩ := pure i
  rw [Pi.zero_apply, add_zero, hv, kickBulk_pure _ _ _ _ _ hn, kick_of_fst_eq_zero b (by rfl)]

theorem step (R : Region) : (tx R.period 0 : V 4) = R.step := by
  funext i
  cases i using Fin.cases <;> simp [Region.step]

attribute [local irreducible] flux div Strict Start

/-- Given starting potentials passing the test on the zero set of the gap,
the recurrence hypothesis lets us use the escape argument to produce
a log weight yielding strict negativity across the core. -/
theorem core_of_start [FiniteDimensional ℝ E] [StressAPI] [WaveEscapeAPI]
    {R : Region} {p : V 4 → Coeff E} (pp : Periodic p R.step)
    (cp : ContinuousOn p R.K) (hg : ∀ x ∈ R.K, GoodWave (p x).1)
    {d z φ : V 4 → ℝ} (pd : Periodic d (tx R.period 0)) (cd : Continuous d)
    (hd : ∀ x, 0 ≤ d x) (att : AttractsTo R (fun x => (waveCone (p x).1).causal) d)
    {B : V 4 → Fiber E} (pB : Periodic B (tx R.period 0)) (cB : ContDiff ℝ 1 B)
    (pos : ∀ x, PosFiber (B x))
    (hz : Potential (tx R.period 0) z) (hφ : Potential (tx R.period 0) φ)
    (start : ∀ x, d x = 0 →
      Start (p x) (B x) (grad B x) (fderiv ℝ z x) (fderiv ℝ φ x) m) :
    Auxiliary.Core R.period R.K p m := by
  refine ⟨B, pB, cB, pos, fun b => ?_⟩
  rw [step] at pd pB hz hφ ⊢
  have esc := WaveEscapeAPI.escapeFor cp.fst (pp.comp _) hg cd pd att
  have : CompactSpace R.cell := isCompact_iff_compactSpace.mp R.cell_compact
  have cl : Continuous (Subtype.val : R.cell → V 4) := continuous_subtype_val
  have cq := (cp.mono R.cell_subset_K).domRestrict
  have cb := cB.continuous.comp cl
  have qF := flux_quad b m cq.fst cb
  have qD := div_zero_quad b m cq cb ((continuous_grad cB).comp cl)
  obtain ⟨f, hf, neg⟩ := weight (stencil_conic m) cl qF qD
    (fun x _ hw => flux_pos b (hg _ x.prop.1) (pos x) hw)
    (cd.comp cl) (fun x => hd x) hφ hz
    (fun x hx => (start x hx).key (hg _ x.prop.1) (pos x) b)
    (by
      intro ε hε L
      obtain ⟨f, pf, cf, df⟩ := esc ε hε L
      exact ⟨f, ⟨pf, cf⟩, fun x w =>
        df x x.prop.1 _ (flux_causal b (hg _ x.prop.1) (pos x) w)⟩)
  refine ⟨f, hf.1, hf.2, ?_⟩
  apply R.periodic_all
  · intro x
    dsimp
    rw [pp, pB, periodic_grad pB, periodic_deriv hf.1]
  · intro x hx
    unfold Strict
    exact neg ⟨x, hx⟩

public theorem convex_posFiber : Convex ℝ {B : Fiber E | PosFiber B} := by
  intro B hB C hC a b ha hb he
  change PosFiber B at hB
  change PosFiber C at hC
  constructor
  · intro x y
    change a * B x y + b * C x y = a * B y x + b * C y x
    rw [hB.symm x y, hC.symm x y]
  · intro x hx
    change 0 < a * B x x + b * C x x
    rcases ha.eq_or_lt with h | h
    · subst a
      have hb' : 0 < b := (zero_add b ▸ he : b = 1) ▸ one_pos
      rw [zero_mul, zero_add]
      exact mul_pos hb' (hC.pos x hx)
    · exact add_pos_of_pos_of_nonneg (mul_pos h (hB.pos x hx)) (mul_nonneg hb (hC.pos x hx).le)

end Bulk

/-! ### Core theorem -/

open Bulk

public theorem Auxiliary.makeCore [StressAPI] [WaveEscapeAPI] : Auxiliary.CoreAPI := by
  constructor
  intro E _ _ _ R p m pp cp cg pg hg rays hfin hne sep damp att
  let γ (i : rays) := i.val.1
  let a (i : rays) := i.val.2
  choose k ham hdamp using (show ∀ i, ∃ k,
      Hamilton R.period (fun x => (p x).1) (fun x => (p x).2.1) (γ i) k (a i) ∧
      Damping R.period p (γ i) k (a i) m
      from fun i => damp i i.prop)
  have : Nonempty rays := hne.to_subtype
  let := hfin.fintype
  have cγ i := (ham i).smooth
  have pγ i := (ham i).shift
  have time i := (ham i).time
  have s (i j : rays) (h : i ≠ j) (t) : γ i t ≠ γ j t :=
    sep i i.prop j j.prop (fun e => h (Subtype.ext e)) t
  obtain ⟨d, pd, cd, hd, dl, dz⟩ := gap_family cγ pγ
  have hper : Periodic (fun x => (p x).1) (tx R.period 0) := by
    rw [step]; exact pp.comp _
  choose B per smooth pos more using
    (fun i => pure_pin cg hper pg (ham i) (hdamp i))
  choose z φ hz hφ hs using more
  obtain ⟨B', pB', cB', pos', hb⟩ :=
    blend R.period_pos cγ pγ time s convex_posFiber (f := B)
      (fun i => ⟨per i, smooth i, pos i⟩)
  obtain ⟨z', hz', ez⟩ := blend_potential R.period_pos cγ pγ time s hz
  obtain ⟨φ', hφ', eφ⟩ := blend_potential R.period_pos cγ pγ time s hφ
  apply core_of_start pp cp hg pd cd hd
    (att d hd (fun _ hi => dl ⟨_, hi⟩)) pB' cB' pos' hz' hφ'
  intro x hx
  obtain ⟨i, hi⟩ := dz x hx
  rw [hi]
  let t := x 0
  rw [(hb i t).eq_of_nhds, grad_congr (hb i t), (ez i t).fderiv_eq, (eφ i t).fderiv_eq]
  exact ⟨k i t, (ham i).null t, (ham i).future t, hs i t⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Gate.Auxiliary.makeCore

/-! ### Specialization to neutral pin -/

open Filter

theorem Profile.core [Auxiliary.CoreAPI]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Region} {p : V 4 → Coeff E} (hp : Profile R p) (m : ℕ) :
    Auxiliary.Core R.period R.K p m := by
  obtain ⟨γ, k, pin, damp⟩ := hp.pin
  apply Auxiliary.CoreAPI.core R p m hp.periodic hp.cont hp.smooth hp.grad_eq hp.good
    {(γ, 0)} (finite_singleton _) (singleton_nonempty _)
  · rintro _ rfl _ rfl h
    exact (h rfl).elim
  · rintro _ rfl
    exact ⟨k, pin.toHamilton, damp.mono (by simp)⟩
  · intro d hd dl σ hσ hK hc
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (pin.attracts σ hσ hK hc)
      (fun _ => hd _) (fun _ => dl (γ, 0) (mem_singleton _) _)

public theorem makeBulk [StressAPI] [Auxiliary.CoreAPI] : BulkAPI := by
  constructor
  intro E _ _ _ R p hp m C hC hg
  obtain ⟨B, pB, cB, pos, h⟩ := hp.core m
  obtain ⟨f, pf, cf, strict⟩ := h 0
  rw [step] at pB pf
  obtain ⟨K, δ, ε, h1, h2, h3, hb⟩ := current_bounds (T := R.K) pos cB cf
    (by
      intro x hx
      obtain ⟨n, hn⟩ := R.exists_add_zsmul_mem_cell hx
      exact ⟨_, hn, hp.periodic.zsmul n, pB.zsmul n, pf.zsmul n⟩)
    R.cell_compact (hp.cont.mono R.cell_subset_K)
    (fun x hx => strict x hx.1) hC hg
  exact ⟨K, δ, ε, current 0 B f, h1, h2, h3, hb⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Gate.makeBulk

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate
