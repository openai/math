module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPathDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportShift
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.CalcArrayCalc
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseFacts
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportCos
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPoint
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveTransportMetric
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFirstZero
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPD
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierPeriod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Path and cocycle helpers

Shared implementation for wave ray paths and HF flows.

* Flow segments carrying predicates.
* Linear fiber cocycles along them; powers of frequency.
* Complete ray flow under periodicity and homogeneity.
* Wave specializations.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PathAux

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped Price

open Ray (Phase event freq)
open Set Filter Topology Function
open scoped Matrix.Norms.Elementwise

section
open CAt.Extensions StableAttractors.Extensions

variable {d : ℕ} {s t u : ℝ} {z : Phase d}
variable {v : ℝ → Phase d → Phase d}

/-- A regular ODE segment also staying in a prescribed region.
Used with several different predicates; cf. `Ray.Segment` for metric rays. -/
structure Seg (v : ℝ → Phase d → Phase d) (P : ℝ → Phase d → Prop)
    (s t : ℝ) (z : Phase d) : Prop where
  flows : Ode.Flows v s t z
  stays : ∀ r ∈ uIcc s t, P r (Ode.flow v s r z)

variable {P : ℝ → Phase d → Prop}

namespace Seg

theorem self (hv : Ode.Regular v s z) (hp : P s z) : Seg v P s s z :=
  ⟨hv.flows, by simpa⟩

variable (h : Seg v P s t z)
include h

theorem start : P s z := by simpa using h.stays s left_mem_uIcc

theorem finish : P t (Ode.flow v s t z) := h.stays t right_mem_uIcc

theorem mono (hu : u ∈ uIcc s t) : Seg v P s u z :=
  ⟨h.flows.mono hu, fun r hr => h.stays r (uIcc_subset_uIcc_left hu hr)⟩

theorem symm : Seg v P t s (Ode.flow v s t z) := by
  refine ⟨h.flows.symm, fun r hr => ?_⟩
  rw [uIcc_comm] at hr
  rw [h.flows.flow_change (h.flows.mono hr)]
  exact h.stays r hr

theorem trans (g : Seg v P t u (Ode.flow v s t z)) : Seg v P s u z := by
  refine ⟨h.flows.trans g.flows, fun r hr => ?_⟩
  rcases uIcc_subset_uIcc_union_uIcc (b := t) hr with hr | hr
  · exact h.stays r hr
  · rw [← h.flows.flow_trans (g.flows.mono hr)]
    exact g.stays r hr

theorem change (g : Seg v P s u z) : Seg v P t u (Ode.flow v s t z) :=
  h.symm.trans (by rwa [h.flows.flow_symm])

theorem eventually (hp : ∀ r ∈ uIcc s t,
    ∀ᶠ w in 𝓝 (r, Ode.flow v s r z), P w.1 w.2) :
    ∀ᶠ w in 𝓝 (s, t, z), Seg v P w.1 w.2.1 w.2.2 := by
  have hu : ∀ᶠ w in 𝓝 (s, t, z), ∀ r ∈ uIcc w.1 w.2.1, P r (Ode.flow v w.1 r w.2.2) := by
    apply eventually_all_uIcc continuousAt_fst continuousAt_snd.fst
    intro r hr
    have hc : ContinuousAt (fun y => (y.1.1, y.2, y.1.2.2)) ((s, t, z), r) := by fun_prop
    exact (continuousAt_snd.prodMk (hc.thenPost (h.flows.mono hr).continuousAt)).eventually
      (hp r hr)
  filter_upwards [h.flows.eventually, hu] with _ hf hg using ⟨hf, hg⟩

end Seg

theorem Seg.of_sol {Z : ℝ → Phase d} (hi : Z s = z)
    (h : ∀ r ∈ uIcc s t, P r (Z r) ∧ Ode.Regular v r (Z r) ∧
      HasDerivWithinAt Z (v r (Z r)) (uIcc s t) r) :
    Seg v P s t z ∧ ∀ r ∈ uIcc s t, Ode.flow v s r z = Z r := by
  subst z
  have hs : Ode.Sol v Z (uIcc s t) := fun r hr => (h r hr).2
  have he := fun r (hr : r ∈ uIcc s t) => (hs.mono (uIcc_subset_uIcc_left hr)).flow_eq
  exact ⟨⟨hs.flows, fun r hr => (he r hr).symm ▸ (h r hr).1⟩, he⟩

/-- Spatial translation plus frequency dilation. -/
def move (y : X d) (c : ℝ) (z : Phase d) : Phase d := (z.1+y, c • z.2)

theorem shift_mem (a : ℝ) : u+a ∈ uIcc (s+a) (t+a) ↔ u ∈ uIcc s t := by
  simp only [mem_uIcc, add_le_add_iff_right]

theorem Seg.move_to {w : ℝ → Phase d → Phase d} (h : Ode.Flows v s t z)
    (a : ℝ) (y : X d) (c : ℝ)
    (he : ∀ r ∈ uIcc s t,
      let x := Ode.flow v s r z
      let x' := move y c x
      w (r+a) x' = Ray.dil c (v r x) ∧ Ode.Regular w (r+a) x' ∧ P (r+a) x') :
    Seg w P (s+a) (t+a) (move y c z) ∧
      ∀ r ∈ uIcc s t, Ode.flow w (s+a) (r+a) (move y c z) = move y c (Ode.flow v s r z) := by
  let Z (r : ℝ) := move y c (Ode.flow v s (r-a) z)
  have hi : Z (s+a) = move y c z := by simp [Z]
  obtain ⟨hs, hZ⟩ := of_sol (v := w) (t := t+a) (P := P) hi (fun r hr => by
    have hr' : r-a ∈ uIcc s t := (shift_mem a).mp (by simpa)
    obtain ⟨hw, hw', hp⟩ := he _ hr'
    rw [sub_add_cancel] at hw hw' hp
    refine ⟨hp, hw', ?_⟩
    have hd := (h.mono hr').hasDerivAt.comp_sub_const r a
    unfold Z; rw [hw]
    exact ((hd.fst_val.add_const y).prodMk (hd.snd_val.const_smul c)).hasDerivWithinAt)
  exact ⟨hs, fun r hr => by rw [hZ _ ((shift_mem a).mpr hr)]; simp [Z]⟩

/-! ### Fiber cocycle -/

section Fiber
variable {𝕜 ι : Type} [RCLike 𝕜] [Fintype ι]
local notation "A" => Matrix ι ι 𝕜

/-- A segment along which the fiber transport and its frequency weights are regular.
The trajectories and both transports will depend smoothly on data if `1 ≤ k`. -/
abbrev FiberSeg (v : ℝ → Phase d → Phase d) (b : ℝ → Phase d → A) (k : ℕ∞) :=
  Seg v fun t z => z.2 ≠ 0 ∧ CAt k (uncurry v) (t, z) ∧ CAt k (uncurry b) (t, z)

variable [DecidableEq ι]

/-- See `Wave.transport`, `HF.Flow.fiber`. -/
def fiber (v : ℝ → Phase d → Phase d) (b : ℝ → Phase d → A)
    (s t : ℝ) (z : Phase d) :=
  Ode.flow (fun r U => b r (Ode.flow v s r z) * U) s t 1

/-- Weight by a power of the final-to-initial frequency ratio;
see `Wave.weightedTransport`, `HF.Flow.wt`. -/
def wt (v : ℝ → Phase d → Phase d) (b : ℝ → Phase d → A)
    (j s t : ℝ) (z : Phase d) :=
  ((freq (Ode.flow v s t z) / freq z)^j) • fiber v b s t z

theorem fiber_self (b : ℝ → Phase d → A) : fiber v b s s z = 1 :=
  Ode.flow_self

theorem wt_self (b : ℝ → Phase d → A) (j : ℝ) (hz : z.2 ≠ 0) :
    wt v b j s s z = 1 := by
  rw [wt, Ode.flow_self, fiber_self, div_self (Ray.freq_pos.mpr hz).ne', Real.one_rpow, one_smul]

namespace Seg
open VacuumCollapse.Extensions

-- State abstractly so the operator norm topology is in scope.

private theorem bil_flows {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {k : ℕ∞} {f : ℝ → E} (hf : COn k f (uIcc s t)) (x : F) (B : E →L[ℝ] F →L[ℝ] F) :
    Ode.Flows (fun r => (B (f r) : F → F)) s t x :=
  Ode.Coeff.flows («A» := fun r => B (f r)) (fun r hr => ((hf r hr).clm B).lower bot_le) x

variable {b : ℝ → Phase d → Matrix ι ι 𝕜} {k : ℕ∞} (h : FiberSeg v b k s t z)
include h

omit [DecidableEq ι] in
theorem flow_cAt :
    CAt k (fun p : ℝ × ℝ × Phase d => Ode.flow v p.1 p.2.1 p.2.2) (s, t, z) :=
  h.flows.contDiffAt fun r hr => (h.stays r hr).2.1

omit [DecidableEq ι] in
private theorem b_cAt :
    CAt k (fun p : ℝ × ℝ × Phase d => b p.2.1 (Ode.flow v p.1 p.2.1 p.2.2)) (s, t, z) :=
  (contDiffAt_snd.fst.prodMk h.flow_cAt).thenPost h.finish.2.2

variable {κ : Type} [Fintype κ]

omit [DecidableEq ι] in
private theorem fiberFlows (X : Matrix ι κ 𝕜) :
    Ode.Flows (fun r U => b r (Ode.flow v s r z) * U) s t X := by
  have hb : COn k (fun r => b r (Ode.flow v s r z)) (uIcc s t) :=
    fun r hr => (h.mono hr).b_cAt.right.left
  exact (bil_flows hb X Matrix.mulRealCLM : _)

theorem fiber_deriv :
    HasDerivAt (fun r => fiber v b s r z) (b t (Ode.flow v s t z) * fiber v b s t z) t :=
  (h.fiberFlows 1).hasDerivAt

theorem fiber_unique {g : ℝ → Matrix ι κ 𝕜}
    (hg : ∀ r ∈ uIcc s t, HasDerivWithinAt g (b r (Ode.flow v s r z) * g r) (uIcc s t) r) :
    g t = fiber v b s t z * g s := by
  have hf := h.fiberFlows (g s)
  refine (hf.flow_of_sol hg rfl).symm.trans
    (hf.flow_of_sol (z := fun r => fiber v b s r z * g s) ?_ (by rw [fiber_self, Matrix.one_mul]))
  intro r hr
  have d := (h.mono hr).fiber_deriv.matrix_mul_vc (hasDerivAt_const r (g s))
  rw [Matrix.mul_zero, add_zero, Matrix.mul_assoc] at d
  exact d.hasDerivWithinAt

theorem fiber_trans (g : FiberSeg v b k t u (Ode.flow v s t z)) :
    fiber v b t u (Ode.flow v s t z) * fiber v b s t z = fiber v b s u z := by
  refine (g.fiber_unique (g := fun r => fiber v b s r z) (fun r hr => ?_)).symm
  rw [h.flows.flow_trans (g.flows.mono hr)]
  exact (h.trans (g.mono hr)).fiber_deriv.hasDerivWithinAt

theorem wt_trans (g : FiberSeg v b k t u (Ode.flow v s t z)) (j : ℝ) :
    wt v b j t u (Ode.flow v s t z) * wt v b j s t z = wt v b j s u z := by
  have hs := Ray.freq_pos.mpr h.start.1
  have ht := Ray.freq_pos.mpr h.finish.1
  have hu := Ray.freq_pos.mpr (h.trans g).finish.1
  unfold wt
  rw [h.flows.flow_trans g.flows, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← Real.mul_rpow (div_pos hu ht).le (div_pos ht hs).le, div_mul_div_cancel₀ ht.ne',
    h.fiber_trans g]

theorem fiber_cAt (hk : 1 ≤ k) :
    CAt k (fun p : ℝ × ℝ × Phase d => fiber v b p.1 p.2.1 p.2.2) (s, t, z) := by
  let w (p : ℝ × Phase d) (r : ℝ) (x : A) := b r (Ode.flow v p.1 r p.2) * x
  have hw (r) (hr : r ∈ uIcc s t) (x : A) :
      CAt k (fun y : (ℝ × Phase d) × ℝ × A => w y.1 y.2.1 y.2.2) ((s, z), r, x) := by
    have hx : CAt k (fun y => y) ((s, z), r, x) := contDiffAt_id
    have hu := (hx.fst.fst.prodMk (hx.snd.fst.prodMk hx.fst.snd)).thenPost (h.mono hr).b_cAt
    exact (hu.matrix_mul_vc hx.snd.snd : _)
  have H := (Ode.contDiffAt_flow_param (v := w) (a := (s, z)) hk (h.fiberFlows 1)
    (fun r hr => hw r hr _)).1
  have hx : CAt k (fun y => y) (s, t, z) := contDiffAt_id
  exact ((hx.fst.prodMk hx.snd.snd).prodMk
    (hx.fst.prodMk (hx.snd.fst.prodMk (CAt.const (1:A))))).thenPost H

theorem wt_cAt (hk : 1 ≤ k) (j : ℝ) :
    CAt k (fun p : ℝ × ℝ × Phase d => wt v b j p.1 p.2.1 p.2.2) (s, t, z) := by
  have hx : CAt k (fun y => y) (s, t, z) := contDiffAt_id
  have h1 := h.flow_cAt.thenPost ((Ray.freq_reg h.finish.1).lower le_top)
  have h2 := hx.snd.snd.thenPost ((Ray.freq_reg h.start.1).lower le_top)
  have hs := Ray.freq_pos.mpr h.start.1
  have ht := Ray.freq_pos.mpr h.finish.1
  have h3 := (h1.fun_div h2 hs.ne').rpow (CAt.const j) (div_pos ht hs).ne'
  exact (h3.smul (h.fiber_cAt hk) : _)

theorem wt_deriv (j : ℝ) :
    let x := Ode.flow v s t z
    let r := x.2 ⬝ᵥ (v t x).2 / freq x ^ 2
    HasDerivAt (fun p => wt v b j s p z)
      ((b t x + (j*r) • (1 : A)) * wt v b j s t z) t := by
  intro x r
  have hs := Ray.freq_pos.mpr h.start.1
  have ht : 0 < freq x := Ray.freq_pos.mpr h.finish.1
  have hf : HasDerivAt (fun p => freq (Ode.flow v s p z))
      (x.2 ⬝ᵥ (v t x).2 / freq x) t := by
    have hv := h.flows.hasDerivAt.snd_val
    have h0 := h.finish.1
    have hl := (differentiableAt_len h0).hasFDerivAt.comp_hasDerivAt t hv
    rw [fderiv_len h0] at hl
    exact hl
  have hd : HasDerivAt (fun p => (freq (Ode.flow v s p z) / freq z)^j)
      (j*r * (freq x / freq z)^j) t := by
    convert (hf.div_const (freq z)).rpow_const (p := j) (Or.inl (div_pos ht hs).ne') using 1
    rw [Real.rpow_sub_one (div_pos ht hs).ne']
    unfold r
    field_simp
  unfold wt
  rw [add_mul, mul_smul_comm, smul_mul_assoc, one_mul, smul_smul]
  exact hd.fun_smul h.fiber_deriv

/-- Compare fibers when generators differ just by a logarithmic derivative. -/
theorem fiber_factor {w : ℝ → Phase d → Phase d} {c : ℝ → Phase d → A} {x : Phase d}
    (g : FiberSeg w c k s t x) {f : ℝ → ℝ} (hf : f s ≠ 0)
    (he : ∀ r ∈ uIcc s t, ∃ a : ℝ,
      c r (Ode.flow w s r x) = b r (Ode.flow v s r z) + a • (1 : A) ∧
      HasDerivWithinAt f (a * f r) (uIcc s t) r) :
    fiber w c s t x = (f t / f s) • fiber v b s t z := by
  have hu : f t • fiber v b s t z = fiber w c s t x * (f s • fiber v b s s z) := by
    refine g.fiber_unique (g := fun r => f r • fiber v b s r z) (fun r hr => ?_)
    obtain ⟨a, he', hd⟩ := he r hr
    rw [he', add_mul, mul_smul_comm, smul_mul_assoc, one_mul, smul_smul]
    exact hd.fun_smul (h.mono hr).fiber_deriv.hasDerivWithinAt
  rw [div_eq_inv_mul, ← smul_smul, hu, mul_smul_comm, inv_smul_smul₀ hf, fiber_self, mul_one]

/-- Move rays and transport by simultaneous spacetime translation and momentum dilation.
`P` is the regularity predicate for the target flow. -/
theorem fiber_move_to {w : ℝ → Phase d → Phase d} {b' : ℝ → Phase d → A}
    (a : ℝ) (y : X d) {c : ℝ} (hc : c ≠ 0)
    (hg : Seg w P (s+a) (t+a) (move y c z) → FiberSeg w b' k (s+a) (t+a) (move y c z))
    (he : ∀ r ∈ uIcc s t,
      let x := Ode.flow v s r z
      let x' := move y c x
      (w (r+a) x' = Ray.dil c (v r x) ∧ Ode.Regular w (r+a) x' ∧ P (r+a) x') ∧
        b' (r+a) x' = b r x) :
    Seg w P (s+a) (t+a) (move y c z) ∧
      ∀ r ∈ uIcc s t,
        Ode.flow w (s+a) (r+a) (move y c z) = move y c (Ode.flow v s r z) ∧
        fiber w b' (s+a) (r+a) (move y c z) = fiber v b s r z ∧
        ∀ j, wt w b' j (s+a) (r+a) (move y c z) = wt v b j s r z := by
  obtain ⟨g, he'⟩ := move_to h.flows a y c (fun r hr => (he r hr).1)
  let F r := fiber w b' (s+a) (r+a) (move y c z)
  have hs : F s = 1 := fiber_self _
  have hd (r) (hr : r ∈ uIcc s t) : HasDerivAt F (b r (Ode.flow v s r z) * F r) r := by
    rw [← (he r hr).2, ← he' r hr]
    exact ((hg g).mono ((shift_mem a).mpr hr)).fiber_deriv.comp_add_const r a
  refine ⟨g, fun r hr => ?_⟩
  have hf : F r = fiber v b s r z := by
    rw [(h.mono hr).fiber_unique
      (fun p hp => (hd p (uIcc_subset_uIcc_left hr hp)).hasDerivWithinAt), hs, mul_one]
  refine ⟨he' r hr, hf, fun j => ?_⟩
  unfold F at hf
  rw [wt, wt, he' r hr, hf]
  simp only [freq, move, len_smul, mul_div_mul_left _ _ (abs_ne_zero.mpr hc)]

end Seg
end Fiber

/-! ### Global homogeneous flow -/

open HF Torus

theorem move_ne {y : X d} {c : ℝ} (hc : c ≠ 0) (hz : z.2 ≠ 0) :
    (move y c z).2 ≠ 0 :=
  smul_ne_zero hc hz

theorem hom_move {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Phase d → E} {m : ℝ} (hf : Hom m f)
    (n : Z d) {c : ℝ} (hc : 0 < c) (hz : z.2 ≠ 0) :
    f (move (step n) c z) = c^m • f z :=
  (hf.per _ (smul_ne_zero hc.ne' hz) z.1 n).trans (hf.dil c hc z hz)

abbrev NonzeroSeg (v : ℝ → Phase d → Phase d) :=
  Seg v (fun _ z => z.2 ≠ 0)

def hamrhs (p : ℝ → Phase d → ℝ) (r : ℝ) := Ray.hamil (p r)

variable {k : ℕ∞} {I : Set ℝ}

variable {p : ℝ → Phase d → ℝ} (h : TCos I (k+1) 1 p)
include h

theorem ham_fst : TCos I k 0 (fun r z => (hamrhs p r z).1) := by
  simpa only [sub_self] using! TCos.pi (fun i => h.pd_freq i)

theorem ham_snd : TCos I k 1 (fun r z => (hamrhs p r z).2) :=
  (TCos.pi (fun i => (h.pd_x i).neg) : _)

theorem ham_cat (ht : t ∈ I) (hz : z.2 ≠ 0) :
    CAt k (uncurry (hamrhs p)) (t, z) :=
  (((ham_fst h).cat t ht z hz).prodMk ((ham_snd h).cat t ht z hz) : _)

variable (hk : 1 ≤ k)
include hk

theorem ham_regular (ht : t ∈ I) (hz : z.2 ≠ 0) : Ode.Regular (hamrhs p) t z :=
  Ode.regular_of_contDiffAt ((ham_cat h ht hz).lower hk) (by simp)

theorem ham_move (ht : t ∈ I) (hz : z.2 ≠ 0) (n : Z d) {c : ℝ} (hc : 0 < c) :
    hamrhs p t (move (step n) c z) = Ray.dil c (hamrhs p t z) ∧
      Ode.Regular (hamrhs p) t (move (step n) c z) ∧ (move (step n) c z).2 ≠ 0 := by
  have hne := move_ne (y := step n) hc.ne' hz
  refine ⟨Prod.ext ?_ ?_, ham_regular h hk ht hne, hne⟩
  · simpa only [Real.rpow_zero, one_smul] using!
      hom_move ((ham_fst h).hom t ht) n hc hz
  · simpa only [Real.rpow_one] using! hom_move ((ham_snd h).hom t ht) n hc hz

theorem seg_move (hi : uIcc s t ⊆ I) (n : Z d) {c : ℝ} (hc : 0 < c)
    (hs : NonzeroSeg (hamrhs p) s t z) :
    NonzeroSeg (hamrhs p) s t (move (step n) c z) ∧
      ∀ r ∈ uIcc s t, Ode.flow (hamrhs p) s r (move (step n) c z) =
        move (step n) c (Ode.flow (hamrhs p) s r z) := by
  simpa only [add_zero] using Seg.move_to (P := fun _ z => z.2 ≠ 0) (w := hamrhs p)
    hs.flows 0 (step n) c (fun r hr => by
      rw [add_zero]
      exact ham_move h hk (hi hr) (hs.stays r hr) n hc)

private theorem short (hs : s ∈ I) :
    ∀ᶠ w in 𝓝 (s, s), uIcc w.1 w.2 ⊆ I →
      ∀ z : Phase d, z.2 ≠ 0 → NonzeroSeg (hamrhs p) w.1 w.2 z := by
  let K : Set (Phase d) := Metric.closedBall 0 Real.pi ×ˢ Metric.sphere 0 1
  have hK : IsCompact K := (isCompact_closedBall ..).prod (isCompact_sphere ..)
  have he : ∀ᶠ w in 𝓝 (s, s), ∀ z ∈ K, NonzeroSeg (hamrhs p) w.1 w.2 z := by
    apply eventually_all_compact hK
    intro z hz
    have hn : z.2 ≠ 0 := Metric.ne_of_mem_sphere hz.2 one_ne_zero
    have g : NonzeroSeg (hamrhs p) s s z := Seg.self (ham_regular h hk hs hn) hn
    have hc : ContinuousAt (fun u => (u.1.1, u.1.2, u.2)) ((s, s), z) := by fun_prop
    exact hc.eventually (g.eventually fun r hr => continuousAt_snd.snd.eventually_ne (g.stays r hr))
  filter_upwards [he] with w hw
  intro hi z hz
  obtain ⟨n, hn⟩ := (existsUnique_cube z.1).exists
  let x := move (step n) (‖z.2‖⁻¹) z
  have hp := norm_pos_iff.mpr hz
  have hx : x ∈ K :=
    ⟨cube_subset_ball _ hn, by simp [x, move, norm_smul, hp.ne']⟩
  simpa [x, move, step_neg, hp.ne'] using (seg_move h hk hi (-n) hp (hw _ hx)).1

/-- Completeness on the punctured cotangent bundle.
Use local existence on a normalized compact set, transfer and compose. -/
theorem complete (hi : uIcc s t ⊆ I) (hz : z.2 ≠ 0) : NonzeroSeg (hamrhs p) s t z := by
  let P (a b : ℝ) := ∀ x : Phase d, x.2 ≠ 0 → NonzeroSeg (hamrhs p) a b x
  refine isPreconnected_uIcc.induction₂' P ?_ ?_
    left_mem_uIcc right_mem_uIcc z hz
  · intro a ha
    have hab : ContinuousAt (fun b => (a, b)) a := continuousAt_const.prodMk continuousAt_id
    have hba : ContinuousAt (fun b => (b, a)) a := continuousAt_id.prodMk continuousAt_const
    have he := short h hk (hi ha)
    filter_upwards [self_mem_nhdsWithin,
        (hab.eventually he).filter_mono nhdsWithin_le_nhds,
        (hba.eventually he).filter_mono nhdsWithin_le_nhds] with b hb h₁ h₂
    exact ⟨h₁ ((uIcc_subset_uIcc ha hb).trans hi), h₂ ((uIcc_subset_uIcc hb ha).trans hi)⟩
  · intro a b c _ _ _ hab hbc x hx
    exact (hab x hx).trans (hbc _ (hab x hx).finish)

end

/-! ### Wave rays -/

open HF Torus

variable {s t u : ℝ} {k : ℕ∞} {I : Set ℝ}
variable {q Q : X 4 → WP} {e E : Bool} {z Z' : Phase 3}

abbrev rhs (q : X 4 → WP) (e : Bool) := hamrhs (ham q e)

/-- Region for `RayPath`. -/
abbrev Mode (q : X 4 → WP) (t : ℝ) (z : Phase 3) :=
  z.2 ≠ 0 ∧ (q (event t z)).Good ∧ CAt 2 q (event t z)

theorem Mode.cat (h : Mode q t z) (hq : CAt (k+1) q (event t z)) (e : Bool) :
    CAt k (uncurry (rhs q e)) (t, z) :=
  cAt_hamil hq (h.2.1.2 _ h.1) e

theorem Mode.reg (h : Mode q t z) (e : Bool) : Ode.Regular (rhs q e) t z :=
  Ode.regular_of_contDiffAt (h.cat (k := 1) h.2.2 e) (by simp)

theorem ray_seg : RayPath q e s t z ↔ Seg (rhs q e) (Mode q) s t z :=
  ⟨fun h => ⟨h.flows, fun r hr => ⟨h.ne r hr, h.good r hr, h.c2 r hr⟩⟩,
    fun h => ⟨h.flows, fun r hr => (h.stays r hr).1,
      fun r hr => (h.stays r hr).2.1, fun r hr => (h.stays r hr).2.2⟩⟩

/-- Match branches with a frequency rescaling; negative allowed to relate opposite signs. -/
structure ScaleOK (e E : Bool) (c : ℝ) : Prop where
  ne : c ≠ 0
  cov_eq (p : WP) (ξ : X 3) : cov p E (c • ξ) = c • cov p e ξ

variable {c : ℝ}

theorem ScaleOK.pos (e : Bool) (hc : 0 < c) : ScaleOK e e c :=
  ⟨hc.ne', fun p ξ => by rw [cov, root_smul _ _ _ hc.le, ← mul_neg, X.cons_smul]; rfl⟩

theorem ScaleOK.flip (e : Bool) : ScaleOK e (!e) (-1) :=
  ⟨by simp, fun p ξ => by rw [neg_one_smul, neg_one_smul, cov, root_neg, X.cons_neg]; rfl⟩

abbrev Match (q Q : X 4 → WP) (x y : X 4) :=
  CAt 2 Q y ∧ Q y = q x ∧ fderiv ℝ Q y = fderiv ℝ q x

private theorem Match.ellDer {x y : X 4} (h : Match q Q x y) (hq : CAt 2 q x) (i) :
    ellDer Q i y = ellDer q i x := by
  unfold Wave.ellDer
  rw [pd_chain _ ((WP.cAt_ell _).diff le_top) (h.1.diff (by decide)),
    pd_chain _ ((WP.cAt_ell _).diff le_top) (hq.diff (by decide)), h.2.1]
  unfold pd
  rw [h.2.2]

private theorem Match.vec {x y : X 4} (h : Match q Q x y) (hq : CAt 2 q x)
    (hc : c ≠ 0) (ζ : X 4) :
    hamVec Q y (c • ζ) = Ray.dil c (hamVec q x ζ) := by
  ext i <;>
    simp only [hamVec, Ray.dil, force4, Prod.smul_fst, Prod.smul_snd, h.2.1,
      Mat.mv_smul, Pi.smul_apply, smul_eq_mul, mul_inv_rev]
  · price +ideal only [hc]
  · rw [h.ellDer hq, Mat.bil_smul_left, Mat.bil_smul_right, smul_eq_mul, smul_eq_mul]
    price +ideal only [hc]

theorem Mode.transfer (h : Mode q t z)
    (he : Match q Q (event t z) (event u Z')) (hc : ScaleOK e E c) (hz : Z'.2 = c • z.2) :
    rhs Q E u Z' = Ray.dil c (rhs q e t z) ∧
      Ode.Regular (rhs Q E) u Z' ∧ Mode Q u Z' := by
  have g : Mode Q u Z' :=
    ⟨hz ▸ smul_ne_zero hc.ne h.1, he.2.1.symm ▸ h.2.1, he.1⟩
  refine ⟨?_, g.reg _, g⟩
  unfold rhs hamrhs
  rw [hamil_eq (g.2.2.diff (by decide)) g.2.1 g.1, hamil_eq (h.2.2.diff (by decide)) h.2.1 h.1]
  simp only [liftCov, he.2.1, hz, hc.cov_eq, he.vec h.2.2 hc.ne]
  rfl

theorem event_move (a : ℝ) (y : X 3) :
    event (t+a) (move y c z) = event t z + X.cons a y :=
  X.cons_add t a z.1 y

theorem ray_move (h : RayPath q e s t z) (a : ℝ) (y : X 3) (hc : ScaleOK e E c)
    (he : ∀ r ∈ uIcc s t, let x := event r (traj q e s r z); Match q Q x (x + X.cons a y)) :
    RayPath Q E (s+a) (t+a) (move y c z) ∧
      ∀ r ∈ uIcc s t, traj Q E (s+a) (r+a) (move y c z) = move y c (traj q e s r z) := by
  rw [ray_seg] at h ⊢
  refine Seg.move_to h.flows a y c (fun r hr => Mode.transfer (h.stays r hr) ?_ hc rfl)
  rw [event_move]
  exact he r hr

theorem ray_scale (h : RayPath q e s t z) (hc : ScaleOK e E c) :
    RayPath q E s t (Ray.dil c z) ∧
      traj q E s t (Ray.dil c z) = Ray.dil c (traj q e s t z) := by
  obtain ⟨h1, h2⟩ := ray_move (Q := q) h 0 0 hc (fun r hr => by
    intro x; rw [X.cons_zero_zero, add_zero]
    exact ⟨h.c2 r hr, rfl, rfl⟩)
  simpa [Ray.dil, move] using And.intro h1 (h2 t right_mem_uIcc)

private theorem euler (h : Mode q t z) (e : Bool) :
    z.2 ⬝ᵥ (rhs q e t z).1 = root (q (event t z)) e z.2 := by
  let w := (hamVec q (event t z) (cov (q (event t z)) e z.2)).1
  have ht : w 0 = 1 := hamVec_time (h.2.1.speed_ne e h.1)
  have hn : cov (q (event t z)) e z.2 ⬝ᵥ w = 0 := by
    simp only [w, hamVec, Prod.smul_fst, dotProduct_smul, ← Mat.bil_eq_dot, h.2.1.null, smul_zero]
  rw [X.dot_tail, ht, mul_one, cov, X.cons_zero, X.tail_cons] at hn
  unfold rhs hamrhs
  rw [hamil_eq (h.2.2.diff (by decide)) h.2.1 h.1]
  exact (neg_add_eq_zero.mp hn).symm

/-- A wave ray with regular coefficients cannot pass through the zero section.
Otherwise by homogeneity and continuity every momentum there would give the same
base velocity; pairing with momenta gives a linear root, impossible by strict hyperbolicity. -/
theorem reg_ne (hq : CAt 2 q (event t z)) (hg : (q (event t z)).Good)
    (hv : Ode.Regular (rhs q e) t z) : z.2 ≠ 0 := by
  intro hz
  let p := q (event t z)
  let v := (rhs q e t z).1
  have hd (ξ : X 3) (hne : ξ ≠ 0) : ξ ⬝ᵥ v = root p e ξ := by
    have h : Mode q t (z.1, ξ) := ⟨hne, hg, hq⟩
    have ht : Tendsto (fun c : ℝ => (t, (z.1, c • ξ))) (𝓝[>] 0) (𝓝 (t, z)) := by
      rw [show (t, z) = (t, (z.1, (0:ℝ) • ξ)) from congrArg _ (Prod.ext rfl (by simp [hz]))]
      change ContinuousWithinAt _ _ _
      fun_prop
    have he : v = (rhs q e t (z.1, ξ)).1 := by
      apply tendsto_nhds_unique_of_eventuallyEq
        (hv.continuousAt.fst.tendsto.comp ht) tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin] with c hc
      exact (congrArg Prod.fst (h.transfer (u := t) (Z' := (z.1, c • ξ)) (Q := q)
        ⟨hq, rfl, rfl⟩ (ScaleOK.pos e hc) rfl).1 : _)
    rw [he]
    exact euler h e
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : X 3)
  have h : root p (!e) ξ = root p e ξ := by
    have he := root_neg p e (-ξ)
    rw [neg_neg, ← hd (-ξ) (neg_ne_zero.mpr hξ), neg_dotProduct, neg_neg, hd ξ hξ] at he
    exact he
  cases e
  · exact (hg.root_lt hξ).ne' h
  · exact (hg.root_lt hξ).ne h

theorem ham_tcos
    (hr : ∀ x : X 4, x 0 ∈ I → CAt k q x)
    (hp : ∀ r ∈ I, Per (slice q r))
    (hg : ∀ x : X 4, x 0 ∈ I → (q x).Good) (e : Bool) :
    TCos I k 1 (ham q e) := by
  refine ⟨fun r h => ⟨?_, ?_⟩, fun r h z hz => cAt_ham (hr _ h) ((hg _ h).2 _ hz) _⟩
  · intro ξ _ x n
    exact (congrArg (fun p => root p e ξ) (hp r h x n) : _)
  · intro c hc z _
    rw [Real.rpow_one]
    exact root_smul _ _ _ hc.le

/-! ### Tracks -/

variable {ι : Type} {L M : LinearEq ι}

/-- Pointwise bmat invariance from first jet and RHS drift match. -/
theorem bmat_eq [DecidableEq ι]
    (h : M.prin (event u Z') = L.prin (event t z))
    (hd : ∀ i, ellDer M.prin i (event u Z') = ellDer L.prin i (event t z))
    (hb : (M (event u Z')).b = (L (event t z)).b)
    (hc : ScaleOK e E c) (hz : Z'.2 = c • z.2) :
    bmat M E u Z' = bmat L e t z := by
  change gen M (event u Z') (cov (M.prin _) E _) = gen L (event t z) (cov (L.prin _) e _)
  rw [h, hz, hc.cov_eq, gen_smul _ _ _ hc.ne]
  have h' : (M (event u Z')).p = (L (event t z)).p := h
  simp only [gen, speedDer, h, h', hd, hb]

variable [Fintype ι]

theorem track_seg : Track L e s t z ↔
    Seg (rhs L.prin e) (fun r x => Mode L.prin r x ∧ CAt 1 L (event r x)) s t z :=
  ⟨fun h => ⟨h.flows, fun r hr => ⟨(ray_seg.mp h.toRayPath).stays r hr, h.reg r hr⟩⟩,
   fun h => ⟨ray_seg.mpr ⟨h.flows, fun r hr => (h.stays r hr).1⟩, fun r hr => (h.stays r hr).2⟩⟩

theorem fiber_track_k [DecidableEq ι] (h : Track L e s t z)
    (hp : ∀ r ∈ uIcc s t, CAt (k+1) L.prin (event r (traj L.prin e s r z)))
    (hr : ∀ r ∈ uIcc s t, CAt k L (event r (traj L.prin e s r z))) :
    FiberSeg (rhs L.prin e) (bmat L e) k s t z := by
  refine ⟨h.flows, fun r hu => ?_⟩
  have hm := ((track_seg.mp h).stays r hu).1
  exact ⟨hm.1, hm.cat (hp r hu) _, cAt_bmat (hr r hu) (hp r hu) (hm.2.1.2 _ hm.1) _⟩

theorem fiber_track [DecidableEq ι] (h : Track L e s t z) :
    FiberSeg (rhs L.prin e) (bmat L e) 1 s t z :=
  fiber_track_k h h.c2 h.reg

/-- Jet matching sufficient to transfer a `Track` (at the destination we also
include regularity). -/
abbrev TrackMatch (L M : LinearEq ι) (x y : X 4) :=
  CAt 1 M y ∧ CAt 2 M.prin y ∧ M.prin y = L.prin x ∧
    fderiv ℝ M.prin y = fderiv ℝ L.prin x ∧ (M y).b = (L x).b

theorem TrackMatch.match_wp {x y : X 4} (h : TrackMatch L M x y) :
    Match L.prin M.prin x y :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

theorem track_move [DecidableEq ι] (h : Track L e s t z) (a : ℝ) (y : X 3) (hc : ScaleOK e E c)
    (he : ∀ r ∈ uIcc s t,
      let x := event r (traj L.prin e s r z); TrackMatch L M x (x + X.cons a y)) :
    Track M E (s+a) (t+a) (move y c z) ∧
      ∀ r ∈ uIcc s t,
        traj M.prin E (s+a) (r+a) (move y c z) = move y c (traj L.prin e s r z) ∧
        transport M E (s+a) (r+a) (move y c z) = transport L e s r z ∧
        ∀ j, weightedTransport M E j (s+a) (r+a) (move y c z) = weightedTransport L e j s r z := by
  rw [track_seg]
  refine (fiber_track h).fiber_move_to a y hc.ne (fun g => fiber_track (track_seg.mpr g)) ?_
  intro r hr
  have m : TrackMatch L M (event r (traj L.prin e s r z))
      (event (r+a) (move y c (traj L.prin e s r z))) := by rw [event_move]; exact he r hr
  obtain ⟨hv, hreg, hm⟩ := ((track_seg.mp h).stays r hr).1.transfer m.match_wp hc rfl
  exact ⟨⟨hv, hreg, hm, m.1⟩,
    bmat_eq m.match_wp.2.1 (m.match_wp.ellDer (h.c2 r hr)) m.2.2.2.2 hc rfl⟩

theorem track_scale [DecidableEq ι] (h : Track L e s t z) (hc : ScaleOK e E c) :
    Track L E s t (Ray.dil c z) ∧
      transport L E s t (Ray.dil c z) = transport L e s t z ∧
        ∀ j, weightedTransport L E j s t (Ray.dil c z) = weightedTransport L e j s t z := by
  obtain ⟨g, hg⟩ := track_move (M := L) h 0 0 hc (fun r hr => by
    simp only [X.cons_zero_zero, add_zero]
    exact ⟨h.reg r hr, h.c2 r hr, rfl, rfl, rfl⟩)
  simpa [Ray.dil, move] using And.intro g (hg t right_mem_uIcc).2

/-! ### Periodicity -/

variable (h : L.Backdrop k I)
include h

theorem shift_period (n : Z 3) {x : X 4} (hx : x 0 ∈ I) :
    L (x + X.cons 0 (step n)) = L x := by
  have he := h.per _ hx x.tail n
  change L (X.cons (x 0) (x.tail + step n)) = L _ at he
  rwa [← add_zero (x 0), X.cons_add, add_zero, X.cons_tail] at he

theorem bmat_tcos [DecidableEq ι] (ho : IsOpen I) {l : ℕ∞} (hl : l+1 ≤ k) (e : Bool) :
    TCos I l 0 (bmat L e) := by
  refine ⟨fun t ht => ⟨?_, ?_⟩, fun t ht z hz => cAt_bmat
    ((h.reg _ ht).lower (le_self_add.trans hl))
    ((h.reg _ ht).lower hl).fst ((h.good _ ht).2 _ hz) e⟩
  · intro ξ _ x n
    let p := event t (x, ξ)
    let a := X.cons 0 (step n)
    have he : (fun y => L (y+a)) =ᶠ[𝓝 p] L :=
      ((continuous_apply (0:Fin 4)).continuousAt (x := p)).eventually (ho.eventually_mem ht)
        |>.mono fun _ hy => shift_period h n hy
    have e' : event t (x + step n, ξ) = p + a := by simpa using! X.cons_add t 0 x (step n)
    refine bmat_eq ?_ (fun i => ?_) ?_ (ScaleOK.pos e one_pos) (one_smul ℝ _).symm
    all_goals rw [e']
    · exact congrArg Prod.fst he.eq_of_nhds
    · let f (y : X 4) := (L.prin y).ell
      have hf : (fun y => f (y+a)) =ᶠ[𝓝 p] f := he.mono fun _ h0 => congrArg (WP.ell ∘ Prod.fst) h0
      simpa only [pd_comp_add_right] using! pd_congr i hf
    · exact congrArg Coeff.b he.eq_of_nhds
  · intro c hc z _
    rw [Real.rpow_zero, one_smul]
    exact bmat_eq rfl (fun _ => rfl) rfl (ScaleOK.pos e hc) rfl

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.PathAux
