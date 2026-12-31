module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Block.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP.Model
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Uniqueness
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP.ModelProof
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSolveSmooth
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveLawCalc
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep.PrepAxis
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import OAI.MathematicalPhysics.VacuumCollapse.VIPulseAPSystemCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision
import Mathlib.Analysis.Calculus.TangentCone.Prod

/-!
# Matching to second order: analysis on two fixed rectangles

The fine spin pulse estimate by mode extraction. First general
calculus, then derivation of the extra gain on last Weyl in the
stretched pulse (`Stretched.faint`), then matching after the pulse
given boundary information (`Post.expansion`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching SmoothBranching.Extensions

open _root_.Filter _root_.Set
open scoped Topology _root_.ContDiff SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-!
## Modes through zero on a fixed domain

Here is the elementary mechanism for extracting our two orders of
matching. We have exact fields and model fields, both regular through
parameter zero. Initially they have identical value there, globally.
Suppose we show that on the domain their first-order terms agree.
We still get a regular second-order remainder on the **closed**
domain, with extension, by also peeling away the first-order term
off-domain. Restricting to the domain gives an exact representation,
which can be differentiated at the boundary using unique differentiability.

To linearize field equations on modes in this procedure, we just use
limits of secants, with the strict derivative chain rule.
-/

section

open Function

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

public abbrev small : Filter ℝ := 𝓝[>] 0

public theorem small_le : small ≤ 𝓝 0 := nhdsWithin_le_nhds
public theorem eventually_pos : ∀ᶠ e in small, 0 < e := self_mem_nhdsWithin

/-- Zero mode estimate. -/
@[expose] public def Faint (n : ℕ) (f : ℝ → E) : Prop :=
  Tendsto (fun e => (e ^ n)⁻¹ • f e) small (𝓝 0)

theorem Faint.of_le {n m : ℕ} {f : ℝ → E} (h : Faint m f) (hn : n ≤ m) :
    Faint n f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have ht : Tendsto (fun e => e ^ k) small (𝓝 (0 ^ k)) :=
    (tendsto_id.mono_left small_le).pow k
  have ht' := ht.smul h
  rw [smul_zero] at ht'
  refine ht'.congr' ?_
  filter_upwards [eventually_pos] with e he
  rw [pow_add, mul_inv_rev, mul_smul, smul_inv_smul₀ (pow_ne_zero k he.ne')]

theorem faint_sq {f : ℝ → E} (hz : f 0 = 0) (h : HasDerivAt f 0 0) :
    Faint 2 (fun e => f (e ^ 2)) := by
  have ht : Tendsto (fun e => e ^ 2) small (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_id.mono_left small_le).pow 2
    · exact eventually_pos.mono fun e he => pow_ne_zero 2 he.ne'
  simpa only [Function.comp_def, slope_def_module, hz, sub_zero, Faint] using
    (hasDerivAt_iff_tendsto_slope.mp h).comp ht

variable {D : Set E} {u v r : ℝ → E → F} {x h : E → F} {p : E} {k m n : ℕ}

/-- Joint regularity through zero. -/
@[expose] public def Regular (k : ℕ) (D : Set E) (u : ℝ → E → F) : Prop :=
  ∀ p ∈ D, ContDiffAt ℝ k (uncurry u) (0, p)

theorem Regular.of_le (h : Regular m D u) (hk : k ≤ m) : Regular k D u :=
  fun _ hp => (h _ hp).of_le (by exact_mod_cast hk)

public lemma slice (h : ContDiffAt ℝ k (uncurry u) (0, p)) :
    TendsCAt k small u (u 0) p :=
  ((tendsCAt_const (tendsto_id.mono_left small_le)).prodMk (tendsCAt_id (n := k) (x := p))).andThen
    h.tendsCAt

def jet (f : E → F) (p : E) := (f p, fderiv ℝ f p)

lemma jet_limit (t : TendsCAt (1 : ℕ) small u x p) :
    Tendsto (fun e => jet (u e) p) small (𝓝 (jet x p)) :=
  (t.tendsto_apply tendsto_const_nhds).prodMk_nhds
    ((t.fderiv_right (m := 0) (by simp)).tendsto_apply tendsto_const_nhds)

lemma ev_diff (t : TendsCAt (1 : ℕ) small u x p) :
    ∀ᶠ e in small, DifferentiableAt ℝ (u e) p :=
  ((tendsto_id.prodMk tendsto_const_nhds).eventually
    (t.eventually_contDiffAt le_rfl (by simp))).mono
    fun _ h => h.differentiableAt (by simp)

def peel (u : ℝ → E → F) (e : ℝ) (p : E) : F :=
  Division.quot Prod.fst (fun z => u z.1 z.2 - u 0 z.2) (e, p)

theorem peel_eq (u : ℝ → E → F) (e : ℝ) (p : E) :
    e • peel u e p = u e p - u 0 p :=
  Division.smul_quot (f := Prod.fst) (g := fun z => u z.1 z.2 - u 0 z.2) (x := (e, p))
    (fun (h : e = 0) => by rw [h]; exact sub_self _)

theorem Regular.peel [FiniteDimensional ℝ E] [CompleteSpace F] (h : Regular (k + 1) D u) :
    Regular k D (peel u) := by
  intro p hp
  change ContDiffAt ℝ k (Division.quot Prod.fst (fun z => u z.1 z.2 - u 0 z.2)) (0, p)
  refine Division.contDiffAt_quot (WithTop.coe_le_coe.mpr le_top) contDiffAt_fst ?_ ?_ ?_
  · have h' := h p hp
    push_cast at h'
    exact h'.sub (h'.comp ((0 : ℝ), p) (f := fun z : ℝ × E => ((0 : ℝ), z.2))
      (contDiffAt_const.prodMk contDiffAt_snd))
  · rw [hasFDerivAt_fst.fderiv]
    intro he
    exact one_ne_zero (α := ℝ) (DFunLike.congr_fun he (1, 0))
  · exact .of_forall fun _ hz => by rw [hz, sub_self]

/-- Field with joint regularity, given base value. -/
public structure Joint (k : ℕ) (D : Set E) (u : ℝ → E → F) (x : E → F) : Prop where
  reg : Regular k D u
  base : u 0 = x

public theorem Joint.of_le (j : Joint m D u x) (hk : k ≤ m) : Joint k D u x :=
  ⟨j.reg.of_le hk, j.base⟩

theorem Joint.zero : Joint k D (0 : ℝ → E → F) 0 :=
  ⟨fun _ _ => contDiffAt_const, rfl⟩

theorem Joint.lim (j : Joint k D u x) (hp : p ∈ D) :
    TendsCAt k small u x p :=
  j.base ▸ slice (j.reg p hp)

/-- Exact divisibility on the closed domain with regular extension of remainder. -/
public structure Expansion (k n : ℕ) (D : Set E) (u v r : ℝ → E → F) : Prop where
  reg : Regular k D r
  eqn : ∀ e, ∀ p ∈ D, u e p - v e p = e ^ n • r e p

theorem Expansion.of_le (a : Expansion m n D u v r) (hk : k ≤ m) :
    Expansion k n D u v r := ⟨a.reg.of_le hk, a.eqn⟩

section
variable [FiniteDimensional ℝ E] [CompleteSpace F]

theorem Joint.start (ju : Joint (k + 1) D u x) (jv : Joint (k + 1) D v x) :
    Expansion k 1 D u v (peel (u - v)) where
  reg := Regular.peel fun p hp => (ju.reg p hp).sub (jv.reg p hp)
  eqn e p _ := by
    simp only [pow_one, peel_eq, Pi.sub_apply, ju.base, jv.base, sub_self, sub_zero]

theorem Expansion.step (a : Expansion (k + 1) n D u v r) (hz : ∀ p ∈ D, r 0 p = 0) :
    Expansion k (n + 1) D u v (peel r) where
  reg := a.reg.peel
  eqn e p hp := by rw [pow_succ, mul_smul, peel_eq, hz p hp, sub_zero, a.eqn e p hp]

end

/-- Pointwise extraction of a mode in comparing solution (left)
with reference (right). Also track needed regularity. -/
structure ModeAt (n : ℕ) (u v : ℝ → E → F) (x h : E → F) (p : E) : Prop where
  cd : ContDiffAt ℝ 1 h p
  left : TendsCAt (1 : ℕ) small u x p
  right : TendsCAt (1 : ℕ) small v x p
  slope : Tendsto (fun e => (e ^ n)⁻¹ • (jet (u e) p - jet (v e) p)) small (𝓝 (jet h p))

theorem ModeAt.val (a : ModeAt n u v x h p) :
    Tendsto (fun e => (e ^ n)⁻¹ • (u e p - v e p)) small (𝓝 (h p)) :=
  (a.slope.fst_nhds : Tendsto _ _ _)

theorem ModeAt.diff (a : ModeAt n u v x h p) : DifferentiableAt ℝ h p :=
  a.cd.differentiableAt one_ne_zero

theorem Expansion.modeAt (a : Expansion 1 n D u v r)
    (ju : Joint 1 D u x) (jv : Joint 1 D v x) (hd : UniqueDiffOn ℝ D) (hp : p ∈ D) :
    ModeAt n u v x (r 0) p where
  cd := by simpa using (slice (a.reg p hp)).contDiffAt
  left := ju.lim hp
  right := jv.lim hp
  slope := by
    have tr := slice (a.reg p hp)
    refine (jet_limit tr).congr' ?_
    filter_upwards [eventually_pos, ev_diff (ju.lim hp), ev_diff (jv.lim hp), ev_diff tr]
      with e he hu hv hr
    have hd' : fderiv ℝ (u e) p - fderiv ℝ (v e) p = e ^ n • fderiv ℝ (r e) p := by
      refine hd.eq hp (hu.hasFDerivAt.sub hv.hasFDerivAt).hasFDerivWithinAt ?_
      exact (hr.hasFDerivAt.const_smul (e ^ n)).hasFDerivWithinAt.congr
        (fun q hq => a.eqn e q hq) (a.eqn e p hp)
    have heq : jet (u e) p - jet (v e) p = e ^ n • jet (r e) p :=
      Prod.ext (a.eqn e p hp) hd'
    rw [heq, inv_smul_smul₀ (pow_ne_zero n he.ne')]

/-- If modes through order two are known to vanish, we can extract
the third-order remainder, regular with loss of three derivatives. -/
theorem third [FiniteDimensional ℝ E] [CompleteSpace F] (hd : UniqueDiffOn ℝ D)
    (ju : Joint (k + 3) D u x) (jv : Joint (k + 3) D v x)
    (unique : ∀ (n : ℕ) (h : E → F), n ≤ 2 → (∀ p ∈ D, ModeAt n u v x h p) →
      ∀ p ∈ D, h p = 0) :
    ∃ r, Expansion k 3 D u v r := by
  have step {m n r} (a : Expansion (m + 1) n D u v r) (hn : n ≤ 2) :
      Expansion m (n + 1) D u v (peel r) := by
    refine a.step (unique _ _ hn (fun p hp => ?_))
    exact (a.of_le (by omega)).modeAt (ju.of_le (by omega)) (jv.of_le (by omega)) hd hp
  exact ⟨_, step (step (ju.start jv) (by decide)) le_rfl⟩

end

/-!
## Geometry of the fixed rectangle
-/

section

@[expose] public def rect (T : ℝ) : Box := ⟨0, T, 0, fun _ => 0.7⟩

lemma rect_good {T : ℝ} (hT : 0 < T) : (rect T).Good where
  time := hT
  depth _ _ := show (0 : ℝ) < 0.7 by norm_num
  cd_bot _ _ := .of_forall fun _ => contDiffAt_const
  cd_top _ _ := .of_forall fun _ => contDiffAt_const

public lemma unique_rectangle {a b c : ℝ} (h : a < b) (hw : 0 < c) :
    UniqueDiffOn ℝ (Box.mk a b 0 (fun _ => c)).set := by
  have : (Box.mk a b 0 (fun _ => c)).set = (Icc a b ×ˢ Icc 0 c) ×ˢ {0}ᶜ :=
    Set.ext fun _ => and_assoc.symm
  rw [this]
  exact ((uniqueDiffOn_Icc h).prod (uniqueDiffOn_Icc hw)).prod isOpen_compl_singleton.uniqueDiffOn

lemma rect_unique {T : ℝ} (hT : 0 < T) : UniqueDiffOn ℝ (rect T).set :=
  unique_rectangle hT (by norm_num)

open Prep

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {f : Pt → E} {T : ℝ}

lemma transport (c : Coord Pt) (g : Pt × E → E) {S : Set Pt}
    (along : ∀ p ∈ S, ∀ t ∈ uIcc 0 (c.get p), c.put t p ∈ S)
    (cd : ∀ p ∈ S, ∀ y, CD 1 g (p, y))
    (zero : ∀ p, g (p, 0) = 0)
    (ini : ∀ p ∈ S, c.get p = 0 → f p = 0)
    (df : ∀ p ∈ S, DifferentiableAt ℝ f p)
    (ode : ∀ p ∈ S, Prep.dir c.v f p = g (p, f p)) :
    ∀ p ∈ S, f p = 0 := by
  intro p hp
  trans c.solve 0 g 0 p
  · refine c.eq_solve (ini _ (along p hp _ left_mem_uIcc) (c.get_put ..)) ?_
    intro t ht
    have h := along p hp t ht
    exact ⟨df _ h, cd _ h _, ode _ h⟩
  · symm
    refine c.eq_solve (u := fun _ => 0) rfl (fun t ht =>
      ⟨differentiableAt_const _, cd _ (along p hp t ht) _, by simp [Prep.dir, zero]⟩)

lemma transport_v
    (ha : ∀ p ∈ (rect T).axis, f p = 0)
    (hf : ∀ p ∈ (rect T).set, DifferentiableAt ℝ f p)
    (hd : ∀ p ∈ (rect T).set, fderiv ℝ f p dv = 0) :
    ∀ p ∈ (rect T).set, f p = 0 := by
  refine transport cv (fun _ => 0) ?_ (fun _ _ _ => contDiffAt_const) (fun _ => rfl)
    (fun p hp hi => ha p ⟨hp, hi⟩) hf hd
  intro p hp t ht
  rw [uIcc_of_le (show 0 ≤ cv.get p from hp.1.1)] at ht
  rw [cv_put]
  exact ⟨⟨ht.1, ht.2.trans hp.1.2⟩, hp.2⟩

end

/-!
## The last Weyl component in the stretched pulse

We need o(e²), not just O(e²). This matters at **all depths**,
including the interface to the post-pulse solution.

The B equations, divided first by e, show the order-one modes of
components ψ₂, ψ₃, ψ₄ are simply transported in the time direction.
This is because at zero stretch we're at the plane state and angular
derivatives come with a factor of stretch. By the incoming conditions
these modes vanish. But now we can repeat the argument at **second**
order on the B equation transporting ψ₄. It works because its
couplings are only to components ψ₂ through ψ₄.
-/

section

open Block

@[local simp] lemma flat_k (w) : flatState.k w = 0 := by simp [State.k_row, Flat.a, Flat.q]

@[local simp] lemma flat_Z (w) : flatState.Z w = basis 1 := by
  ext i : 1
  fin_cases i <;> simp [State.Z, Flat.z, Flat.det, basis_apply]

@[local simp] lemma flat_Y (w) : flatState.Y w 1 = basis 0 := by
  simp [State.Y_row, Flat.z, basis_apply]

/-- Minimal information needed from the stretched solution. -/
public structure Stretched (m : ℝ) (u : ℝ → Pt → State) : Prop where
  joint : Joint 3 (rect 1).set u (fun _ => flatState)
  full : ∀ p ∈ (rect 1).set, ∀ᶠ e in small, FullAt e 1 (u e) p
  axis : ∀ p ∈ (rect 1).axis, ∀ᶠ e in small,
    ∀ j, (u e p).ψ j = e ^ 2 • (if j = 2 then (m : ℂ) else 0)

namespace Stretched
open scoped AP.Reg

def field (u : ℝ → Pt → State) (j : ℕ) (e : ℝ) (p : Pt) : ℂ :=
  (u e p).ψ j

variable {m : ℝ} {u : ℝ → Pt → State} {p : Pt} {n lo : ℕ} {h : ℕ → Pt → ℂ}

/-- We can extract the mode starting at component `lo`. -/
def Modes (u : ℝ → Pt → State) (n lo : ℕ) (h : ℕ → Pt → ℂ) : Prop :=
  ∀ j, lo ≤ j → ∀ p ∈ (rect 1).set, ModeAt n (field u j) 0 0 (h j) p

lemma left (s : Stretched m u) (hp : p ∈ (rect 1).set) :
    Tendsto (fun e => u e p) small (𝓝 flatState) :=
  (s.joint.lim hp).tendsto_apply tendsto_const_nhds

lemma Modes.val (modes : Modes u n lo h) (hp : p ∈ (rect 1).set) (j) (hj : lo ≤ j) :
    Tendsto (fun e => (e ^ n)⁻¹ • (u e p).ψ j) small (𝓝 (h j p)) := by
  simpa only [Pi.zero_apply, sub_zero, field] using (modes j hj p hp).val

lemma Modes.jet (modes : Modes u n lo h) (hp : p ∈ (rect 1).set) (j) (hj : lo ≤ j) :
    Tendsto (fun e => (e ^ n)⁻¹ • fderiv ℝ (field u j e) p) small (𝓝 (fderiv ℝ (h j) p)) := by
  simpa [KP.jet] using (modes j hj p hp).slope.snd_nhds

lemma Modes.grad (modes : Modes u n lo h) (hp : p ∈ (rect 1).set) (j) (hj : lo ≤ j) :
    Tendsto (fun e => (e ^ n)⁻¹ • D e (field u j e) p) small (𝓝 (D 0 (h j) p)) := by
  have hd := (ap_Drow_tuple 0 _).continuousAt.tendsto.comp
    ((tendsto_id.mono_left small_le).prodMk_nhds
      ((tendsto_const_nhds (x := p.u)).prodMk_nhds (modes.jet hp j hj)))
  rw [D_Drow]
  refine hd.congr (fun e => ?_)
  simpa only [Complex.coe_smul] using!
    Drow_smul e p.u (fderiv ℝ (field u j e) p) ((e ^ n)⁻¹ : ℝ)

lemma term_limit {f g : ℝ → ℂ} {a : ℂ} (c : ℂ)
    (hf : Tendsto f small (𝓝 0)) (hg : Tendsto (fun e => (e ^ n)⁻¹ • g e) small (𝓝 a)) :
    Tendsto (fun e => (e ^ n)⁻¹ • (c * f e * g e)) small (𝓝 0) := by
  simpa only [mul_smul_comm, mul_zero, zero_mul] using
    (hf.const_mul c).mul hg

lemma low_limit (s : Stretched m u) (modes : Modes u n lo h)
    (hp : p ∈ (rect 1).set) (j) (hj : lo ≤ j - 1) :
    Tendsto (fun e => (e ^ n)⁻¹ • (u e p).nabLow p.w j) small (𝓝 0) := by
  refine tendsto_pi_nhds.mpr (fun i => ?_)
  have aux (q : State → Row) (cq : ContinuousAt q flatState) (hq : q flatState = 0) :
      Tendsto (fun e => q (u e p) i) small (𝓝 0) := by
    have ht := cq.tendsto.comp (s.left hp)
    rw [hq] at ht
    exact tendsto_pi_nhds.mp ht i
  have ha := aux State.a State.aL.continuous.continuousAt Flat.a
  have hc := aux State.c State.cL.continuous.continuousAt Flat.c
  have ht := aux State.t State.tL.continuous.continuousAt Flat.t
  have hk := aux (fun x => x.k p.w) (by
    apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 1)
    ap_reg) (flat_k _)
  have hj' := modes.val hp j (by omega)
  have h₁ := term_limit (-(4 - 2 * j)) ha hj'
  have h₂ := term_limit (1 + j) hk hj'
  have h₃ := term_limit ((4 - (j : ℂ)) * p.w) hc (modes.val hp (j + 1) (by omega))
  have h₄ := term_limit j ht (modes.val hp (j - 1) hj)
  simpa only [Pi.smul_apply, Pi.zero_apply, State.nabLow, smul_sub, sub_zero] using
    ((h₁.sub h₂).sub h₃).sub h₄

lemma nab_limit (s : Stretched m u) (modes : Modes u n lo h)
    (hp : p ∈ (rect 1).set) (j) (hj : lo ≤ j - 1) :
    Tendsto (fun e => (e ^ n)⁻¹ • nab e (u e) p j) small (𝓝 (D 0 (h j) p)) := by
  simpa only [add_zero, ← smul_add] using!
    (modes.grad hp j (by omega)).add (s.low_limit modes hp j hj)

lemma pair_limit {f g : ℝ → Row} {a b : Row}
    (hf : Tendsto (fun e => (e ^ n)⁻¹ • f e) small (𝓝 a))
    (hg : Tendsto g small (𝓝 b)) :
    Tendsto (fun e => (e ^ n)⁻¹ • pair (f e) (g e)) small (𝓝 (pair a b)) :=
  ((ap_pair_tuple 0 _).continuousAt.tendsto.comp (hf.prodMk_nhds hg)).congr fun _ =>
    pair_real_smul_left ..

lemma time_deriv (s : Stretched m u) (modes : Modes u n lo h)
    (hp : p ∈ (rect 1).set) (j) (hj : lo ≤ j - 1) (hj' : j < 4) :
    fderiv ℝ (h (j + 1)) p dv = 0 := by
  have hy : Tendsto (fun e => (u e p).Y p.w 1) small (𝓝 (basis 0)) := by
    rw [← flat_Y p.w]
    have c : ContinuousAt (fun s : State => s.Y p.w 1) flatState := by
      apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 1)
      ap_reg
      exact Flat.good p.w one_pos
    exact c.tendsto.comp (s.left hp)
  have hz : Tendsto (fun e => rc ((u e p).Z p.w)) small (𝓝 (rc (basis 1))) := by
    rw [← flat_Z p.w]
    have c : ContinuousAt (fun s : State => rc (s.Z p.w)) flatState := by
      apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 1)
      ap_reg
      simp [Flat.det]
    exact c.tendsto.comp (s.left hp)
  have hlim := (pair_limit (s.nab_limit modes hp (j + 1) (by omega)) hy).sub
    (pair_limit (s.nab_limit modes hp j hj) hz)
  have hzero : D 0 (h j) p 2 = 0 := by simp [D]
  rw [pair_basis_right, rc_basis, flip_1, pair_basis_right, hzero, sub_zero, D_0] at hlim
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [s.full p hp] with e he
  rw [← smul_sub]
  change 0 = (e ^ n)⁻¹ • B e 1 (u e) p j
  rw [he.b j hj', smul_zero]

lemma vanishing (s : Stretched m u) (modes : Modes u n lo h)
    (j) (hj : lo ≤ j - 2) (hj' : 0 < j) (hn : j = 2 → n = 1) :
    ∀ p ∈ (rect 1).set, h j p = 0 := by
  have hj'' : lo ≤ j := by omega
  by_cases hj5 : 5 ≤ j
  · intro p hp
    apply tendsto_nhds_unique (modes.val hp j hj'')
    simpa only [State.ψ_of_ge _ hj5, smul_zero] using
      (tendsto_const_nhds (x := (0 : ℂ)) (f := small))
  apply transport_v ?_ (fun p hp => (modes j hj'' p hp).diff)
  · intro p hp
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj'.ne'
    exact s.time_deriv modes hp i hj (by omega)
  · intro p hp
    apply tendsto_nhds_unique (modes.val hp.1 j hj'')
    by_cases hj2 : j = 2
    · have ht : Tendsto (fun e => e • (m : ℂ)) small (𝓝 0) := by
        simpa using (tendsto_id.mono_left small_le).smul_const (m : ℂ)
      refine ht.congr' ?_
      filter_upwards [s.axis p hp, eventually_pos] with e he he'
      rw [he j, ite_eq_left hj2, hn hj2, pow_one, sq, mul_smul, inv_smul_smul₀ he'.ne']
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [s.axis p hp] with e he
      rw [he j, ite_eq_right hj2, smul_zero, smul_zero]

public lemma faint (s : Stretched m u) (hp : p ∈ (rect 1).set) :
    Faint 2 (fun e => (u e p).ψ 4) := by
  have jf (j) : Joint 3 (rect 1).set (field u j) 0 := by
    refine ⟨fun p hp => (State.ψL j).contDiff.comp_contDiffAt _ (s.joint.reg p hp), ?_⟩
    funext q
    rw [field, s.joint.base, Flat.psi, Pi.zero_apply]
  have jf' (j) := (jf j).of_le (k := 1) (by decide)
  have hd := rect_unique zero_lt_one
  let r j := peel (field u j - 0)
  have a (j) : Expansion 2 1 (rect 1).set (field u j) 0 (r j) :=
    (jf j).start .zero
  have h₁ : Modes u 1 0 (fun j => r j 0) := fun j _ _ hq =>
    ((a j).of_le (by decide)).modeAt (jf' j) .zero hd hq
  have h₂ : Modes u 2 2 (fun j => peel (r j) 0) := by
    intro j hj q hq
    have hz := s.vanishing h₁ j (Nat.zero_le _) (by omega) (fun _ => rfl)
    exact ((a j).step hz).modeAt (jf' j) .zero hd hq
  have ht := h₂.val hp 4 (by decide)
  rw [s.vanishing h₂ 4 (by decide) (by decide) (by decide) p hp] at ht
  exact ht

end Stretched

end

/-!
## Matching through second order on the block after the pulse

This is for a family regular through the stretch parameter zero.
Subtracting model from solution, a leading mode of the difference
through order two satisfies linearized AP equations. For the axis
trace, use the radial and A equations, given agreement in the last
Weyl component. In the interior, use symmetric hyperbolic uniqueness
for the reduced system.
-/

@[expose] public section

def refField (a : V 3) (e : ℝ) : Pt → State := model 1 (e ^ 2 • a)

structure Post (k : ℕ) (T : ℝ) (a : V 3) (u : ℝ → Pt → State) : Prop where
  speed : ∀ p : Pt, p.w = 0.7 → 0 ≤ (model 1 0 p).speed p.w 1
  joint : Joint k (rect T).set u (model 1 0)
  full : ∀ p ∈ (rect T).set, ∀ᶠ e in small, FullAt 1 1 (u e) p
  axis : ∀ p ∈ (rect T).axis, Faint 2 (fun e => (u e p).ψ 4)
  base : ∀ p ∈ (rect T).base, Faint 2 (fun e => u e p - refField a e p)

end

namespace Post

/-! ### Mode equations -/

abbrev J := Pt × State × (Pt →L[ℝ] State)

abbrev rest := model 1 0
def here (p : Pt) := (p, jet rest p)

/-- Linearized equations: the mode with its gradient is annihilated by
the differential of any smooth combination (constant coefficients)
of the residuals. This way we never compute the full linearization. -/
structure LinearAt (h : Pt → State) (p : Pt) : Prop where
  cd : ContDiffAt ℝ 1 h p
  vanish (Q : J → State) (L : State × State →L[ℝ] State)
    (smooth : ContDiffAt ℝ 1 Q (here p))
    (read : ∀ f, DifferentiableAt ℝ f p → Q (p, jet f p) = L (splitRes 1 1 f p)) :
    fderiv ℝ Q (here p) (0, jet h p) = 0

variable {p : Pt} {T : ℝ} {a : V 3} {k n : ℕ} {u : ℝ → Pt → State} {h : Pt → State}

lemma linear [ModelTheory] (post : Post k T a u) (hn : n ≤ 2) (hp : p ∈ (rect T).set)
    (m : ModeAt n u (refField a) rest h p) : LinearAt h p where
  cd := m.cd
  vanish Q L smooth read := by
    have slope : Tendsto (fun e => (e ^ n)⁻¹ •
        ((p, jet (u e) p) - (p, jet (refField a e) p))) small (𝓝 (0, jet h p)) := by
      simpa using (tendsto_const_nhds (x := (0 : Pt))).prodMk_nhds m.slope
    have limit := smooth.tendsCAt.tendsto_smul_sub
      (tendsto_const_nhds.prodMk_nhds (jet_limit m.right))
      (tendsto_const_nhds.prodMk_nhds (jet_limit m.left)) slope
    obtain ⟨hz, hd⟩ := throughFirst 1 a hp.2.2 (-L)
    refine tendsto_nhds_unique limit
      (Tendsto.congr' ?_ ((faint_sq hz hd).of_le hn))
    filter_upwards [post.full p hp, ev_diff m.left] with e he hd
    rw [read _ hd, he.split hd, map_zero, zero_sub,
      read (refField a e) (ModelTheory.diff 1 _ p hp.2.2)]
    rfl

lemma line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (x y : E) :
    HasDerivAt (fun t : ℝ => x + t • y) y 0 :=
  .const_add x (ContinuousLinearMap.toSpanSingleton ℝ y).hasFDerivAt

/-! ### Interior: reduced principal error on a mode

Differentiating in the last variable gives the frozen principal
part operator; the differential in value is locally bounded.
-/

def reduced (z : J) :=
  apLaw.eval ((apParam 1 1 z.1, z.2.1), fun i => z.2.2 (leg z.1 i))

def coeff (p : Pt) := ‖fderiv ℝ reduced (here p)‖

lemma cd_reduced (p : Pt) : ContDiffAt ℝ 1 reduced (here p) := by
  let f (z : J) := ((apParam 1 1 z.1, z.2.1), fun i => z.2.2 (leg z.1 i))
  have hg : (f (here p)).1 ∈ apLaw.dom := good_model ..
  refine ((apLaw_sound.cd_eval hg (f (here p)).2).of_le (by decide)).comp _ (f := f) ?_
  apply ContDiffAt.prodMk
  · exact (contDiffAt_const.prodMk (contDiffAt_fst.fst.snd.prodMk contDiffAt_const)).prodMk
      contDiffAt_snd.fst
  · exact contDiffAt_pi.mpr fun i =>
      contDiffAt_snd.snd.clm_apply ((contDiffAt_leg i).comp _ contDiffAt_fst)

lemma coeff_cont [ModelTheory] (hp : p.u ≠ 0) : ContinuousAt coeff p := by
  have cd := ModelTheory.cd 1 0 p hp
  have c : ContinuousAt here p :=
    continuousAt_id.prodMk (cd.continuousAt.prodMk (cd.continuousAt_fderiv (by decide)))
  exact (((cd_reduced p).continuousAt_fderiv one_ne_zero).comp c).norm

lemma LinearAt.bound (m : LinearAt h p) :
    ‖Operator.apply (apMat 1 1 rest) h p‖ ≤ coeff p * ‖h p‖ := by
  let D := fderiv ℝ reduced (here p)
  have hz : D (0, jet h p) = 0 :=
    m.vanish reduced reduceMap (cd_reduced p) (fun f df =>
      (Law.resid_eq (S := apLaw) (apParam 1 1) f p).symm.trans (apRes_reduceMap df))
  let d : J := (0, 0, fderiv ℝ h p)
  have he : Operator.apply (apMat 1 1 rest) h p = D d := by
    have hd := ((cd_reduced p).differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt d
    have aff (t : ℝ) : reduced (here p + t • d) =
        reduced (here p) + t • Operator.apply (apMat 1 1 rest) h p := by
      simp only [Operator.apply, apMat, here, jet, reduced, d, Law.eval, Prod.fst_add,
        Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_zero, add_zero, add_apply, smul_apply,
        map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      rw [add_right_comm]
    rw [HasLineDerivAt, funext aff] at hd
    exact (line ..).unique hd
  rw [he, show d = (0, jet h p) - (0, h p, 0) by simp [d, jet],
    map_sub, hz, zero_sub, norm_neg]
  simpa [Prod.norm_def] using! D.le_opNorm (0, h p, 0)

/-! ### Axis

The incoming trace is a hierarchy of ODEs. For a mode,
once previous levels vanish we get a closed linear ODE on the
current level. All by differentiating the existing axis system.
-/

section

open Prep Prep.Axis

/-- Axis residual for level k>0. -/
def row (k : ℕ) (z : J) :=
  mask k (z.2.2 dw) - rhsModel k z.1 z.2.1 1 1 z.2.1 z.2.2

lemma cd_row (k : ℕ) (p : Pt) : ContDiffAt ℝ 1 (row k) (here p) :=
  ((mask k).contDiff.comp_contDiffAt _ (contDiffAt_snd.snd.clm_apply contDiffAt_const)).sub
    (cd_rhsModel contDiffAt_fst contDiffAt_snd.fst contDiffAt_const contDiffAt_const
      contDiffAt_snd.fst contDiffAt_snd.snd (fun _ => (good_model ..).2.ne'))

lemma row_jet (k : ℕ) (f) :
    row k (p, jet f p) = mask k (Prep.dir dw f p) - mask k (src 1 1 f p) := by
  simp only [row, jet, rhsModel, put, sub_self, map_zero, add_zero]
  rfl

open ContinuousLinearMap in
lemma LinearAt.row_zero (m : LinearAt h p) (hk : k ≠ 0) :
    fderiv ℝ (row k) (here p) (0, jet h p) = 0 := by
  refine m.vanish _ (mask k ∘L fst ..) (cd_row k p) ?_
  intro f df
  rw [row_jet, ← map_sub, comp_apply, coe_fst']
  refine (mask_pos_eq ..).mpr ⟨?_, ?_⟩ k hk
  · rfl
  intro j hj
  rw [State.sub_ψ, ← A_src df _ _ (by omega)]
  simp [splitRes, show j < 5 by omega, hj]

abbrev R := rhs 1 1 rest

/-- Linearization in the single unknown level. -/
def lin (k : ℕ) (z : Pt × State) :=
  fderiv ℝ (R k) (z.1, mask k (rest z.1)) (0, z.2)

variable [ModelTheory]

lemma cd_R (k : ℕ) (hp : p.u ≠ 0) (y) : ContDiffAt ℝ 2 (R k) (p, y) := by
  have h := ModelTheory.cd 1 0 p hp
  exact cd_rhsModel contDiffAt_fst contDiffAt_snd contDiffAt_const contDiffAt_const
    ((h.of_le (show 2 ≤ _ by decide)).comp (p, y) (f := Prod.fst) contDiffAt_fst)
    ((h.fderiv_right (m := 2) (by decide)).comp (p, y) (f := Prod.fst) contDiffAt_fst)
    (fun _ => (good_model ..).2.ne')

lemma cd_lin (k : ℕ) (hp : p.u ≠ 0) (y) : CD 1 (lin k) (p, y) := by
  have h := ModelTheory.cd 1 0 p hp
  have cd := (mask k).contDiff.comp_contDiffAt (n := (1 : ℕ)) p (h.of_le (by decide))
  exact (((cd_R k hp (mask k (rest p))).fderiv_right (m := (1 : ℕ)) (by decide)).comp (p, y)
    (f := fun z => (z.1, mask k (rest z.1)))
    (contDiffAt_fst.prodMk (cd.comp (p, y) (f := Prod.fst) contDiffAt_fst))).clm_apply
    (contDiffAt_const.prodMk contDiffAt_snd)

lemma LinearAt.ode (m : LinearAt h p) (hT : 0 < T) (hk : k ≠ 0)
    (ih : ∀ i < k, ∀ q ∈ (rect T).axis, mask i (h q) = 0)
    (hp : p ∈ (rect T).axis) :
    mask k (Prep.dir dw h p) = lin k (p, mask k (h p)) := by
  have d₁ := ((cd_row k p).differentiableAt one_ne_zero).hasFDerivAt.hasLineDerivAt (0, jet h p)
  have d₂ := ((cd_R k hp.1.2.2 (mask k (rest p))).differentiableAt
    (by decide)).hasFDerivAt.hasLineDerivAt (0, mask k (h p))
  rw [m.row_zero hk, HasLineDerivAt] at d₁
  rw [HasLineDerivAt] at d₂
  have ds : DifferentiableAt ℝ rest p := ModelTheory.diff 1 0 p hp.1.2.2
  have dh := m.cd.differentiableAt one_ne_zero
  have path (t : ℝ) : row k (here p + t • (0, jet h p)) =
      mask k (Prep.dir dw rest p) + t • mask k (Prep.dir dw h p) -
        R k ((p, mask k (rest p)) + t • (0, mask k (h p))) := by
    have df := (ds.hasFDerivAt.add (dh.hasFDerivAt.const_smul t))
    have src := src_as_rhs (e := 1) (l := 1) (det_axis (rect_good hT)) hp
      df.differentiableAt ds hk (fun i hi q hq => by simp [ih i hi q hq])
    rw [show here p + t • (0, jet h p) = (p, jet (rest + t • h) p) by
          simp [here, jet, df.fderiv], row_jet, src]
    simp [Prep.dir, R, df.fderiv]
  rw [funext path] at d₁
  exact sub_eq_zero.mp (((line ..).sub d₂).unique d₁)

lemma axis_unique (hT : 0 < T)
    (m : ∀ p ∈ (rect T).axis, LinearAt h p)
    (base : ∀ p ∈ (rect T).base, h p = 0)
    (last : ∀ p ∈ (rect T).axis, (h p).ψ 4 = 0) :
    ∀ p ∈ (rect T).axis, h p = 0 := by
  have dh (p) (hp) := (m p hp).cd.differentiableAt one_ne_zero
  have all (k : ℕ) : ∀ p ∈ (rect T).axis, mask k (h p) = 0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases eq_or_ne k 0 with rfl | hk
      · intro p hp
        rw [← map_zero (mask 0), mask_zero_eq, last p hp, State.zero_ψ]
      refine transport cw (lin k) (f := fun p => mask k (h p)) (slab_axis (B := rect T)).along
        (fun _ hp => cd_lin _ hp.1.2.2) (fun _ => map_zero _) ?_
        (fun p hp => (mask k).differentiableAt.comp p (dh p hp)) ?_
      · intro p hp hw
        rw [base p ⟨hp.1, hw⟩, map_zero]
      · exact fun p hp => (dir_map dw _ (dh p hp)).trans ((m p hp).ode hT hk ih hp)
  exact fun p hp => mask_ext (fun k _ => by rw [all k p hp, map_zero])

end

/-! ### Both boundaries and box uniqueness -/

lemma model_ψ4 (a : V 3) (p : Pt) : (model 1 a p).ψ 4 = 0 := rfl

variable [ModelTheory]

lemma joint_ref (k : ℕ) (T : ℝ) (a : V 3) :
    Joint k (rect T).set (refField a) (model 1 0) where
  reg p hp := by
    let g (z : ℝ × Pt) := ((1 : ℝ), z.1 ^ 2 • a, z.2)
    have hg : ContDiffAt ℝ ∞ g (0, p) :=
      contDiffAt_const.prodMk (((contDiffAt_fst.pow 2).smul contDiffAt_const).prodMk contDiffAt_snd)
    exact ((ModelTheory.smooth 1 _ p hp.2.2).comp (0, p) (f := g) hg).of_le
      (WithTop.coe_le_coe.mpr le_top)
  base := by simp [refField]

lemma unique (post : Post k T a u) (hn : n ≤ 2)
    (mode : ∀ p ∈ (rect T).set, ModeAt n u (refField a) rest h p) (hT : 0 < T) :
    ∀ p ∈ (rect T).set, h p = 0 := by
  have m (p) (hp) := linear post hn hp (mode p hp)
  have base (p) (hp : p ∈ (rect T).base) : h p = 0 :=
    tendsto_nhds_unique (mode p hp.1).val ((post.base p hp).of_le hn)
  have axis := axis_unique hT (fun p hp => m p hp.1) base (fun p hp => by
    have ht := ((State.ψL 4).continuous.tendsto _).comp (mode p hp.1).val
    simp only [Function.comp_def, map_smul, map_sub, State.ψL_apply, refField,
      model_ψ4, sub_zero] at ht
    exact tendsto_nhds_unique ht ((post.axis p hp).of_le hn))
  refine Uniqueness.vanish_box (e := 1) (l := 1) (s := rest)
    (rect_good hT).tidy (fun _ _ => contDiffAt_const)
    (fun p hp => (ModelTheory.cd 1 0 p hp.2.2).of_le (by decide))
    (fun p _ => good_model ..)
    (fun p hp => (mode p hp).cd) ?_ ?_ axis base
  · intro p hp
    obtain ⟨C, hC⟩ := exists_gt (coeff p)
    refine ⟨C, ?_⟩
    filter_upwards [(coeff_cont hp.2.2).eventually (gt_mem_nhds hC)] with q hcq
    exact fun hq => (m q (interior_subset hq)).bound.trans
      (mul_le_mul_of_nonneg_right hcq.le (norm_nonneg _))
  · intro p _ hp
    rw [show deriv (rect T).top p.v = 0 by simp [rect]]
    exact post.speed p hp

public theorem expansion (s : Post (k + 3) T a u) (hT : 0 < T) :
    ∃ r, Expansion k 3 (rect T).set u (refField a) r :=
  third (rect_unique hT) s.joint (joint_ref _ T a)
    (fun _ _ hn mode => unique s hn mode hT)

end Post

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.KP
