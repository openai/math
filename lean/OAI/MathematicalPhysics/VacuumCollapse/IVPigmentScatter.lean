module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Scatter
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Pigment.Illumination
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Flight.RigMCoreLeg
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CartanTetrad
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import Mathlib.Algebra.Module.Submodule.Union
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UltraHalo
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Packing
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Arsinh
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Caustic
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse

open scoped Stabilization.Names

open_stabilization_methods

open Stabilization

/-!
# Physical quartet clearance by perturbation

Given one event and stencil with full lens and cost control in a
neighborhood, produce any fixed number of near copies, moving both the
event and the rays. This lets us repeat a strict test in the four-wave packet
argument with no spurious interactions across legs (cf. Mc2.2).

Main result: `scatter`. Plan:

1. Steer to make a pair safe (`Separation`), realizing the change on the
   stencil (`Local`). Keep doing this at diminishing scales until every
   ordered pair of legs is safe.
2. From this new chord, make copies by moving the event slightly along
   a line. Pairs, even across copies, are still safe: near collisions
   can only occur near launch.
3. Now all we need is local geometry. Choosing the line appropriately,
   local collisions account only for designed interactions, never a
   spurious one (`Local`).

This supplies the **cross-leg clearance** part of Mc2.2, in the form
needed for our four-wave test. As in the manuscript we use freedom of
direction within a valid quartet, vertex motion and quantitative local
inversion at the tails with small exponential losses. However, we need
only a finite list rather than open patches, and only interactions across
distinct legs matter. And here we need clearance already for a given period.
Thus instead of global cone injectivity and long repetition to separate
echoes, we use dimension counting with propagation bounds to avoid
spurious collisions (including echoes), at a scale still comfortably
coarser than packet width.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section
open SmoothBranching SmoothBranching.Extensions

/-!
## Local geometry for scattering quartets

Three elementary freedoms of a good chord:

* Turn one ray arbitrarily, keeping the event and a second ray fixed.
  We use a null rotation from the little group fixing the latter.
* Slide the event arbitrarily. We use a smooth choice of frame.
* Separate copies by moving their events on one line transverse
  to each plane of two distinct ray tangents. This works locally uniformly:
  a pair of nearby rays (nearby to distinct legs) sees a linear lower bound
  for collision distance in terms of event separation along this line
  and the two elapsed times.

The first two have to act on whole stencils, preserving validity. We
get a Lipschitz bound for how much it costs to adjust all the momenta.
-/

/-! ### Pairwise separation in a stencil -/

section
namespace Stabilization.Stencil
open Stabilization.Branching

open scoped _root_.Matrix

variable (s : Stencil) {i j : Fin 4} {r : ℝ}

theorem corner_injective : Function.Injective s.corner := by
  let get : V 2 → Fin 4 := fun v =>
    if 0 < v 0 then (if 0 < v 1 then 0 else 2)
    else (if 0 < v 1 then 3 else 1)
  suffices Function.LeftInverse get s.corner from this.injective
  intro k
  have ha := (neg_neg_of_pos s.a_pos).not_gt
  have hb := (neg_neg_of_pos s.b_pos).not_gt
  fin_cases k
  · exact (ite_eq_left s.a_pos).trans (ite_eq_left s.b_pos)
  · exact (ite_eq_right ha).trans (ite_eq_right hb)
  · exact (ite_eq_left s.a_pos).trans (ite_eq_right hb)
  · exact (ite_eq_right ha).trans (ite_eq_left s.b_pos)

theorem dir_injective (hr : r ≠ 0) : Function.Injective (s.dir r) := by
  intro i j e
  apply s.corner_injective
  funext k
  apply mul_left_cancel₀ hr
  fin_cases k
  · exact congrFun e 0
  · exact congrFun e 1

theorem dir_unit (hr : r ∈ Set.Ioc (0:ℝ) 1) (k : Fin 4) :
    s.dir r k ⬝ᵥ s.dir r k = 1 := by
  rw [dotProduct, Fin.sum_univ_three]
  change (r * _) * (r * _) + (r * _) * (r * _) + √(1-r^2) * √(1-r^2) = 1
  rw [← sq, ← sq, ← sq, mul_pow, mul_pow, ← mul_add, corner_sq, mul_one,
    Real.sq_sqrt (sub_nonneg.mpr (pow_le_one₀ hr.1.le hr.2)), add_sub_cancel]

variable {s} {G : Mat 4 4} {ξ : Fin 4 → V 4}

theorem IsValid.bil_ne_zero (h : s.IsValid G ξ) (ne : i ≠ j) :
    bil G⁻¹ (ξ i) (ξ j) ≠ 0 := by
  obtain ⟨F, r, c, hr, hc, p, h⟩ := h
  rw [← bil_inv_pull G (frame_det p), h, h, p, inv_eta, bil_smul_left, bil_smul_right]
  refine mul_ne_zero (mul_ne_zero (sign_ne_zero i) hc)
    (mul_ne_zero (mul_ne_zero (sign_ne_zero j) hc) ?_)
  rw [bil_eta_tx, one_mul, neg_dotProduct, dotProduct_neg, neg_neg]
  intro e
  have e' : s.dir r i ⬝ᵥ s.dir r j = 1 := neg_add_eq_zero.mp e |>.symm
  apply ne
  apply s.dir_injective hr.1.ne'
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, e',
    dir_unit s hr, dir_unit s hr, dotProduct_comm, e', sub_self]

end Stabilization.Stencil
end

/-! ### Null rotation -/

section
namespace Stabilization.NullRotation
open Stabilization.Branching

open scoped _root_.Matrix

variable {n : ℕ} (g : Mat n n) (b z : V n)

/-- Null rotation of covectors. Assumes b null, z orthogonal to b. -/
def turn (v : V n) : V n :=
  v + bil g⁻¹ v b • z - (bil g⁻¹ v z + bil g⁻¹ z z / 2 * bil g⁻¹ v b) • b

variable {g b z}

theorem zero (g : Mat n n) (b v : V n) : turn g b 0 v = v := by
  simp only [turn, smul_zero, add_zero, bil_zero_right, zero_div, zero_mul, zero_smul, sub_zero]

section Orthogonal
variable (hg : g.IsSymm) (hb : bil g⁻¹ b b = 0) (hz : bil g⁻¹ z b = 0)
include hg hb hz

theorem fixed : turn g b z b = b := by
  rw [turn, hb, hg.inv.bil_comm b, hz, mul_zero, add_zero, zero_smul, zero_smul,
    add_zero, sub_zero]

theorem isometry (v : V n) :
    bil g⁻¹ (turn g b z v) (turn g b z v) = bil g⁻¹ v v := by
  rw [turn, bil_sub_self hg.inv, bil_add_self hg.inv, bil_smul_right, bil_smul_smul,
    bil_smul_right, bil_add_left, bil_smul_left, hz, mul_zero, add_zero, bil_smul_smul, hb,
    mul_zero, add_zero]
  ring

theorem pullback (nd : g.det ≠ 0) :
    ∃ A : Mat n n, pull g A = g ∧ ∀ v, Aᵀ *ᵥ v = turn g b z v := by
  let T : Mat n n := 1 + Matrix.vecMulVec z (g⁻¹ *ᵥ b) -
    Matrix.vecMulVec b (g⁻¹ *ᵥ z + (bil g⁻¹ z z / 2) • (g⁻¹ *ᵥ b))
  have h (v) : T *ᵥ v = turn g b z v := by
    dsimp only [T]
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.vecMulVec_mulVec, Matrix.vecMulVec_mulVec, dotProduct_comm, dotProduct_comm _ v,
      dotProduct_add, dotProduct_smul, smul_eq_mul, op_smul_eq_smul, op_smul_eq_smul]
    rfl
  have iso : pull g⁻¹ T = g⁻¹ := by
    refine bil_ext_self (hg.inv.pull T) hg.inv fun v => ?_
    rw [bil_pull, h, isometry hg hb hz]
  have det : T.det ≠ 0 :=
    (pull_det_ne_iff.mp (iso.symm ▸ mat_inv_det_ne nd)).2
  refine ⟨Tᵀ, ?_, by rwa [Matrix.transpose_transpose]⟩
  have p := push_inv_pull g⁻¹ det
  rw [iso, mat_inv_inv nd] at p
  rwa [pull, Matrix.transpose_transpose]

end Orthogonal

/-- The choice of null rotation to send a null a to a null c with the
same (nonzero) pairing against b. -/
theorem to_other {a c : V n}
    (hg : g.IsSymm) (hb : bil g⁻¹ b b = 0) (ha : bil g⁻¹ a a = 0) (hc : bil g⁻¹ c c = 0)
    (hne : bil g⁻¹ a b ≠ 0) (e : bil g⁻¹ c b = bil g⁻¹ a b)
    (h : z = (bil g⁻¹ a b)⁻¹ • (c - a)) :
    bil g⁻¹ z b = 0 ∧ turn g b z a = c := by
  have hz : bil g⁻¹ z b = 0 := by
    rw [h, bil_smul_left, bil_sub_left, e, sub_self, mul_zero]
  obtain ⟨k, hk⟩ : ∃ k : ℝ, turn g b z a = c - k • b := by
    rw [turn, h, smul_smul, mul_inv_cancel₀ hne, one_smul, add_sub_cancel]
    exact ⟨_, rfl⟩
  rw [← isometry hg hb hz a, hk, bil_sub_self hg.inv, hc, bil_smul_smul, hb, mul_zero,
    add_zero, zero_sub, neg_eq_zero, mul_eq_zero_iff_left two_ne_zero, bil_smul_right, e,
    mul_eq_zero_iff_right hne] at ha
  simp [hz, hk, ha]

end Stabilization.NullRotation
end

/-! ### Good chord -/

namespace SmoothBranching.Stab.Pigment.Scatter
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.Ultra.Grow
open Stabilization.Branching Stabilization.Branching.Stab
open _root_.Set _root_.Filter
open SmoothBranching.Ultra SmoothBranching.Bichar Stabilization SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom SmoothBranching.Rig.Flight Stabilization.Branching.Rig.Flight
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open SmoothBranching.Stab.Port (Sky)

/-- Complete ray through every nearby launch. -/
@[expose] public def Good (g : Met) (s : Stencil) (h : Chord) (ν : ℝ) : Prop :=
  0 < h.x 0 ∧ h.Valid s g ∧
    ∀ i, ∃ B, ∀ᶠ z : Sky in 𝓝 (h.sky i), ∀ t,
      Reach g z.1 z.2 t ∧ Bounds B ν g z.1 z.2 t ∧ Flight.Lens B ν g z.1 z.2 t

section Local
abbrev Quartet := Fin 4 → V 3

variable {s : Stencil} {g : Met} {h : Chord} {ν : ℝ} {i j : Fin 4}

namespace Good

variable (good : Good g s h ν)
include good

theorem reach (i : Fin 4) (t : ℝ) : Reach g h.x (h.p i) t := by
  obtain ⟨_, b⟩ := good.2.2 i
  exact (b.self_of_nhds t).1

lemma regular : Regular g h.x := (good.reach 0 0).regular

lemma sliced : Sliced (g h.x) := good.regular.sliced
lemma nonzero (i) : h.p i ≠ 0 := (good.reach i 0).nonzero

local notation "G" => g h.x

lemma bil_ne (ne : i ≠ j) :
    bil G⁻¹ (wav G (h.p i)) (wav G (h.p j)) ≠ 0 := by
  intro e
  apply Stencil.IsValid.bil_ne_zero good.2.1 ne
  rw [Chord.ξ, Chord.ξ, bil_smul_left, bil_smul_right, e, mul_zero, mul_zero]

lemma tang_ne (ne : i ≠ j) : tang G (h.p i) ≠ tang G (h.p j) := by
  intro e
  apply good.bil_ne ne
  rw [bil, raise_wav good.sliced (good.nonzero j), dotProduct_smul, ← e,
    wav_tang good.sliced (good.nonzero i), smul_zero]

/-! ### Lifting smooth isometries to the stencil -/

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "D" => Quartet × E
local notation "o" => ((h.p, 0) : D)

omit good in
lemma fst_cd (i) : ContDiffAt ℝ 1 (fun z : D => z.1 i) o :=
  contDiffAt_pi.mp contDiffAt_fst i

lemma cd_initial (i) : ContDiffAt ℝ 1 (fun z : D => wav G (z.1 i)) o := by
  refine (cd_wav good.sliced (good.nonzero i)).comp (f := fun z : D => (G, z.1 i)) o ?_
  exact contDiffAt_const.prodMk (fst_cd i)

lemma initial_ne (i) : ∀ᶠ z : D in 𝓝 o, z.1 i ≠ 0 :=
  (fst_cd i).continuousAt.eventually_ne (good.nonzero i)

def Isometric (g : Met) (h : Chord) (p : Quartet) (y : V 4) (w : Fin 4 → V 4) : Prop :=
  ∃ A, pull (g h.x) A = g y ∧ ∀ i, w i = Aᵀ *ᵥ wav (g h.x) (p i)

/-- A smooth deformation by isometries sends the sky data to new valid
sky data (locally), with a Lipschitz bound uniform over nearby chords.
The deformation parameter ranges over E and 0 means no change. -/
lemma lift
    {y : D → V 4} (hy : Tendsto y (𝓝 o) (𝓝 h.x))
    {w : D → Fin 4 → V 4} (cd : ∀ i, ContDiffAt ℝ 1 (fun z => w z i) o)
    (h₀ : ∀ᶠ p in 𝓝 h.p, ∀ i, w (p, 0) i = wav G (p i))
    (hw : ∀ᶠ z in 𝓝 o, Isometric g h z.1 (y z) (w z)) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 o, Chord.Valid ⟨h.x, z.1⟩ s g →
      let q := fun i => sp (w z i)
      Chord.Valid ⟨y z, q⟩ s g ∧ dist q z.1 ≤ C * ‖z.2‖ := by
  -- Transformed waves still have the right time orientation, by continuity.
  have neg : ∀ᶠ z in 𝓝 o, ∀ i, ((g (y z))⁻¹ *ᵥ w z i) 0 < 0 := by
    refine eventually_all.mpr fun i => ?_
    have cw := (cd i).continuousAt.tendsto
    rw [h₀.self_of_nhds i] at cw
    have cg := (good.regular.cd.continuousAt.tendsto.comp hy).matrix_inv good.sliced.det_ne
    exact (tendsto_pi_nhds.mp (cg.matrix_mulVec cw) 0)
      (gt_mem_nhds (wav_spec good.sliced (good.nonzero i)).neg)
  -- Lipschitz control near o.
  let q (z : D) (i) := sp (w z i)
  have cq : ContDiffAt ℝ 1 q o := contDiffAt_pi.mpr fun i => (cd i).sp
  obtain ⟨C, U, hu, lip⟩ := cq.exists_lipschitzOnWith
  have proj : Tendsto Prod.fst (𝓝 o) (𝓝 h.p) := continuousAt_fst
  refine ⟨C, ?_⟩
  filter_upwards [hy.eventually good.regular.sliced_near, eventually_all.mpr good.initial_ne,
    hw, neg, hu, (proj.prodMk_nhds tendsto_const_nhds) hu, proj.eventually h₀]
    with z sy nz iso neg mz mz' hz valid
  constructor
  · obtain ⟨A, ha, eq⟩ := iso
    have det := (pull_det_ne_iff.mp (ha.symm ▸ sy.det_ne)).2
    have pull := Stencil.IsValid.pull valid det
    rw [ha] at pull
    have f : Chord.ξ ⟨y z, q z⟩ g = fun i => Aᵀ *ᵥ Chord.ξ ⟨h.x, z.1⟩ g i := by
      funext i
      have hw' : Wav (g (y z)) (w z i) := by
        refine ⟨?_, neg i⟩
        rw [← ha, eq, bil_inv_pull _ det, (wav_spec good.sliced (nz i)).null]
      change _ • wav _ (sp (w z i)) = _ *ᵥ (_ • _)
      rw [← hw'.eq sy, Matrix.mulVec_smul, eq]
    rwa [← f] at pull
  · have e : q (z.1, 0) = z.1 := funext fun i => by dsimp only [q]; rw [hz, sp_wav]
    have d := lip.dist_le_mul z mz (z.1, 0) mz'
    rwa [e, Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)] at d

end

section
local notation "D" => Quartet × V 4

local notation "o" => ((h.p, 0) : D)

/-- Translate the event. -/
theorem slide :
    ∃ C : ℝ, ∀ᶠ z : D in 𝓝 o, Chord.Valid ⟨h.x, z.1⟩ s g →
      ∃ q, Chord.Valid ⟨h.x + z.2, q⟩ s g ∧ dist q z.1 ≤ C * ‖z.2‖ := by
  let y (z : D) := h.x + z.2
  let A z := (sliceCoframe G)⁻¹ * sliceCoframe (g (y z))
  let w z i := (A z)ᵀ *ᵥ wav G (z.1 i)
  have yo : y o = h.x := add_zero _
  have cy : ContDiffAt ℝ 1 y o := contDiffAt_const.add contDiffAt_snd
  have hy := yo ▸ cy.continuousAt.tendsto
  have cg : ContDiffAt ℝ 1 (g ∘ y) o :=
    (show ContDiffAt ℝ 1 g (y o) by rw [yo]; exact good.regular.cd.of_le (by simp)).comp o cy
  have det := good.sliced.det_sliceCoframe_pos.ne'
  have ca : ContDiffAt ℝ 1 A o := by
    have s : Sliced (g (y o)) := by rw [yo]; exact good.sliced
    exact contDiffAt_const.matrix_mul
      (s.contDiffAt_sliceCoframe.comp (f := g ∘ y) o cg)
  have base : ∀ᶠ p in 𝓝 h.p, ∀ i, w (p, 0) i = wav G (p i) :=
    .of_forall fun _ _ => by
      dsimp only [w, A, y]
      rw [add_zero, mat_inv_mul det, Matrix.transpose_one, Matrix.one_mulVec]
  have iso : ∀ᶠ z in 𝓝 o, Isometric g h z.1 (y z) (w z) := by
    filter_upwards [hy.eventually good.regular.sliced_near] with z s
    refine ⟨A z, ?_, fun _ => rfl⟩
    have id := pull_pull_inv (eta 4) det
    rw [good.sliced.sliceCoframe_pull] at id
    dsimp only [A]
    rw [pull_mul, id, s.sliceCoframe_pull]
  obtain ⟨C, hC⟩ := good.lift hy
    (fun i => ca.matrix_transpose.matrix_mulVec (good.cd_initial i)) base iso
  exact ⟨C, hC.mono fun _ h valid => ⟨_, h valid⟩⟩

end

section
local notation "D" => Quartet × V 3
local notation "o" => ((h.p, 0) : D)

/-- Turn leg i arbitrarily, keeping leg j fixed.
The ray of leg i doesn't care about the resulting positive scale. -/
theorem turn (ne : i ≠ j) :
    ∃ C : ℝ, ∀ᶠ z : D in 𝓝 o, Chord.Valid ⟨h.x, z.1⟩ s g →
      ∃ q, Chord.Valid ⟨h.x, q⟩ s g ∧ dist q z.1 ≤ C * ‖z.2‖ ∧
        (∃ c : ℝ, 0 < c ∧ q i = c • (z.1 i + z.2)) ∧ q j = z.1 j := by
  let w (z : D) k := wav G (z.1 k)
  let a z := w z i
  let b z := w z j
  let target (z : D) := z.1 i + z.2
  -- Normalize target wave a' by a factor c so the pairing with b is unchanged.
  let a' z := wav G (target z)
  let d z := bil G⁻¹ (a z) (b z)
  let d' z := bil G⁻¹ (a' z) (b z)
  let c z := d z / d' z
  let boost z := (d z)⁻¹ • (c z • a' z - a z)
  let W z k := NullRotation.turn G (b z) (boost z) (w z k)
  have t₀ (p) : target (p, 0) = p i := add_zero _
  have a₀ (p) : a' (p, 0) = a (p, 0) := congrArg (wav G) (t₀ p)
  have d₀ (p) : d' (p, 0) = d (p, 0) := by dsimp only [d, d']; rw [a₀]
  have c₀ (p) (hne : d (p, 0) ≠ 0) : c (p, 0) = 1 := by dsimp only [c]; rw [d₀, div_self hne]
  have to_ne : target o ≠ 0 := by rw [t₀]; exact good.nonzero i
  have do_ne : d o ≠ 0 := good.bil_ne ne
  have d'o_ne : d' o ≠ 0 := by rwa [d₀]
  -- Regularity.
  have hw (k) : ContDiffAt ℝ 1 (fun z => w z k) o := good.cd_initial k
  have ht : ContDiffAt ℝ 1 target o := (fst_cd i).add contDiffAt_snd
  have ha' : ContDiffAt ℝ 1 a' o :=
    (cd_wav good.sliced to_ne).comp (f := fun z => (G, target z)) o (contDiffAt_const.prodMk ht)
  have hd : ContDiffAt ℝ 1 d o := contDiffAt_const.bil (hw i) (hw j)
  have hd' : ContDiffAt ℝ 1 d' o := contDiffAt_const.bil ha' (hw j)
  have hc : ContDiffAt ℝ 1 c o := hd.div hd' d'o_ne
  have hb : ContDiffAt ℝ 1 boost o := (hd.inv do_ne).smul ((hc.smul ha').sub (hw i))
  have hW (k) : ContDiffAt ℝ 1 (fun z => W z k) o := by
    have hg : ContDiffAt ℝ 1 (fun _ => G⁻¹) o := contDiffAt_const
    have hp := hg.bil (hw k) (hw j)
    exact ((hw k).add (hp.smul hb)).sub
      (((hg.bil (hw k) hb).add (((hg.bil hb hb).div_const 2).mul hp)).smul (hw j))
  -- At zero turn: identity.
  have nd := hd.continuousAt.eventually_ne do_ne
  have base : ∀ᶠ p in 𝓝 h.p, ∀ k, W (p, 0) k = wav G (p k) := by
    refine ((tendsto_id.prodMk_nhds tendsto_const_nhds).eventually nd).mono fun p hp k => ?_
    dsimp only [W, boost]
    rw [c₀ p hp, one_smul, a₀, sub_self, smul_zero, NullRotation.zero]
  -- Effect near base.
  have effect : ∀ᶠ z in 𝓝 o,
      Isometric g h z.1 h.x (W z) ∧ 0 < c z ∧
      W z i = c z • a' z ∧ W z j = w z j := by
    filter_upwards [nd, hd'.continuousAt.eventually_ne d'o_ne,
      hc.continuousAt.eventually (lt_mem_nhds (show 0 < c o by rw [c₀ _ do_ne]; exact one_pos)),
      good.initial_ne i, good.initial_ne j, ht.continuousAt.eventually_ne to_ne]
      with z nz nz' cp ni nj nt
    have eq : bil G⁻¹ (c z • a' z) (b z) = d z := by
      rw [bil_smul_left]
      exact div_mul_cancel₀ _ nz'
    have hG := good.sliced
    have null := (wav_spec hG nj).null
    obtain ⟨perp, hit⟩ := NullRotation.to_other (z := boost z)
      hG.isSymm null (wav_spec hG ni).null ((wav_spec hG nt).smul cp).null nz eq rfl
    obtain ⟨A, ha, hA⟩ := NullRotation.pullback hG.isSymm null perp hG.det_ne
    exact ⟨⟨A, ha, fun k => (hA (w z k)).symm⟩, cp, hit, NullRotation.fixed hG.isSymm null perp⟩
  -- Apply the lift.
  obtain ⟨C, hC⟩ := good.lift tendsto_const_nhds hW base (effect.mono fun _ h => h.1)
  refine ⟨C, ?_⟩
  filter_upwards [hC, effect] with z h ⟨_, cp, hi, hj⟩ valid
  refine ⟨_, (h valid).1, (h valid).2, ⟨c z, cp, ?_⟩, ?_⟩
  · rw [hi, sp_smul]
    exact congrArg (c z • ·) (sp_wav _ _)
  · rw [hj]; exact sp_wav _ _

end

/-! ### Local separation -/

omit good in
lemma transverse (v : Fin 4 → V 4) (hv : Function.Injective v)
    (ht : ∀ i, v i 0 = 1) :
    ∃ w : V 4, ∀ i j, i ≠ j → ∃ C : ℝ, 0 < C ∧ ∀ a s t : ℝ,
      max |a| (max |s| |t|) ≤ C * ‖a • w + s • v i - t • v j‖ := by
  let P (ij : Fin 4 × Fin 4) : (ℝ × ℝ) →ₗ[ℝ] V 4 :=
    (LinearMap.snd ..).smulRight (v ij.2) - (LinearMap.fst ..).smulRight (v ij.1)
  have small (ij) : (P ij).range ≠ ⊤ := by
    intro e
    have le := (P ij).finrank_range_le
    rw [e, finrank_top] at le
    simp [V, Module.finrank_prod] at le
  obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ small
  refine ⟨w, fun i j ne => ?_⟩
  let L : (ℝ × ℝ × ℝ) →ₗ[ℝ] V 4 :=
    (LinearMap.fst ..).smulRight w - (P (i, j)).comp (LinearMap.snd ..)
  suffices inj : Function.Injective L by
    obtain ⟨C, hc, lower⟩ := L.injective_iff_antilipschitz.mp inj
    refine ⟨C, hc, fun a s t => ?_⟩
    rw [← sub_sub_eq_add_sub]
    exact lower.le_mul_norm (map_zero _) (a, s, t)
  apply (injective_iff_map_eq_zero L).mpr
  rintro ⟨a, s, t⟩ e
  change a • w - _ = 0 at e
  rw [sub_eq_zero] at e
  have ha : a = 0 := by
    by_contra nz
    exact hw (i, j) (((P (i, j)).range.smul_mem_iff nz).mp ⟨(s, t), e.symm⟩)
  subst a
  change _ = t • v j - s • v i at e
  rw [zero_smul, eq_comm, sub_eq_zero] at e
  have time : t*v j 0 = s*v i 0 := congrFun e 0
  rw [ht, ht, mul_one, mul_one] at time
  subst t
  have hs : s = 0 := by
    by_contra nz
    exact hv.ne ne.symm ((smul_right_inj nz).mp e)
  rw [hs]
  rfl

local notation "D" => Port.Sky × ℝ

/-- First-order approximation along rays, locally uniform in launch. -/
lemma approximation (i : Fin 4) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z : D in 𝓝 (h.sky i, h.x 0),
      ‖pos g z.1.1 z.1.2 z.2 - (z.1.1 + (z.2 - z.1.1 0) • tang G (h.p i))‖
        ≤ ε * |z.2 - z.1.1 0| := by
  let o := (h.sky i, h.x 0)
  let X (z : D) := pos g z.1.1 z.1.2 z.2
  have reach := good.reach i (h.x 0)
  have start : ContDiffAt ℝ 1 (fun z : D => z.1.1 0) o :=
    contDiffAt_pi.mp contDiffAt_fst.fst 0
  have init : ContDiffAt ℝ 1 (fun z : D => (z.1.1 0, (sp z.1.1, z.1.2), z.2)) o :=
    start.prodMk ((contDiffAt_fst.fst.sp.prodMk contDiffAt_fst.snd).prodMk contDiffAt_snd)
  have cx : ContDiffAt ℝ 1 X o := cdComp init (Lives.cd1_event reach.lives)
  let L := fderiv ℝ X o
  have dx : HasStrictFDerivAt X L o := cx.hasStrictFDerivAt one_ne_zero
  have velocity : L (0, 1) = tang G (h.p i) := by
    have vel := reach.deriv
    rw [pos_start, mom_start] at vel
    exact (dx.hasFDerivAt.comp_hasDerivAt (h.x 0)
      ((hasDerivAt_const _ (h.sky i)).prodMk (hasDerivAt_id' _))).unique vel
  have launch : Tendsto (fun z : D => (z.1, z.1.1 0)) (𝓝 o) (𝓝 o) :=
    continuousAt_fst.tendsto.prodMk_nhds start.continuousAt.tendsto
  filter_upwards [(tendsto_id.prodMk_nhds launch).eventually (dx.isLittleO.bound he)] with z sec
  have e : id z - (z.1, z.1.1 0) = (z.2-z.1.1 0) • ((0, 1) : D) :=
    Prod.ext (by simp) (by simp)
  have n : ‖((0, 1) : D)‖ = 1 := by simp
  rwa [e, map_smul, velocity, norm_smul, n, mul_one, show X (z.1, z.1.1 0) = z.1.1 from pos_start,
    sub_sub] at sec

omit good in
lemma absorb {d m gap C : ℝ} (hc : 0 < C) (lo : m ≤ C * gap)
    (err : gap ≤ d + (4*C)⁻¹ * m + (4*C)⁻¹ * m) :
    m ≤ (2*C) * d := by
  have : m ≤ C*d + m/2 :=
    lo.trans <| (mul_le_mul_of_nonneg_left err hc.le).trans_eq (by field_simp; ring)
  linarith only [this]

def Separation (g : Met) (w : V 4) (C : ℝ) (y z : D) : Prop :=
  ∀ a : ℝ, y.1.1 - z.1.1 = a • w →
    max |a| (max |y.2 - y.1.1 0| |z.2 - z.1.1 0|) ≤
      C * dist (pos g y.1.1 y.1.2 y.2) (pos g z.1.1 z.1.2 z.2)

/-- Separation on a neighborhood, for launch events collinear along w. -/
def Separates (g : Met) (h : Chord) (w : V 4) : Prop :=
  ∀ i j, i ≠ j → ∃ C, ∀ᶠ p in 𝓝 ((h.sky i, h.x 0), (h.sky j, h.x 0)),
    Separation g w C p.1 p.2

theorem separates : ∃ w, Separates g h w := by
  let v i := tang G (h.p i)
  have inj : Function.Injective v := Function.injective_iff_pairwise_ne.mpr fun _ _ => good.tang_ne
  obtain ⟨w, lower⟩ := transverse v inj (fun _ => rfl)
  refine ⟨w, fun i j ne => ?_⟩
  obtain ⟨C, hc, lo⟩ := lower i j ne
  have he : 0 < (4*C)⁻¹ := by positivity
  refine ⟨2*C, ?_⟩
  filter_upwards [continuousAt_fst.eventually (good.approximation i he),
    continuousAt_snd.eventually (good.approximation j he)]
  rintro ⟨⟨⟨x, p⟩, t⟩, ⟨⟨y, q⟩, u⟩⟩ hx hy a hxy
  let s := t - x 0
  let r := u - y 0
  let X := x + s • v i
  let Y := y + r • v j
  change x - y = _ at hxy
  have lo' := lo a s r
  rw [← hxy, sub_add_eq_add_sub, sub_sub, ← dist_eq_norm] at lo'
  apply absorb hc lo'
  apply (dist_triangle X (pos g y q u) Y).trans
  apply add_le_add
  · rw [add_comm]
    apply (dist_triangle X (pos g x p t) _).trans
    apply add_le_add_left
    rw [dist_comm, dist_eq_norm]
    exact hx.trans (mul_le_mul_of_nonneg_left ((le_max_left ..).trans (le_max_right ..)) he.le)
  rw [dist_eq_norm]
  exact hy.trans (mul_le_mul_of_nonneg_left ((le_max_right ..).trans (le_max_right ..)) he.le)

end Good

end Local

/-!
## Eliminate far collisions of two rays

Over the long time range, rays near the good quartet:

* propagate with subpower losses (using `Hop`);
* have radius of order `R t = 1 + |t|`;
* separate when shot with different directions: fixed-time endpoint
  displacement controls angular displacement with subpower losses,
  away from launch time (using `Lens` and the jet bounds in `Hop`).

Keep one ray fixed and steer the other at the launch time `q`.
If for every direction in a transverse disk there is a near collision
with an echo, away from `q`, we can

* choose these collisions by an internal function,
* key them by a **scalar** (echo number and compacted time on the fixed ray).

Pigeonholing the key gives two very similar collisions for two well-separated
directions. This contradicts the lens secant estimate.
-/

section Separation
/-!
### Quantitative pigeonhole principle

For a scalar key assigned (in any way) to points in a 2-dimensional
disk, find two well-separated points with much closer keys. This is the
dimension gap behind separation of scattered ray pairs at far times:
two angular freedoms versus just one flight-time variable.
-/

section
open MeasureTheory Metric Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem pigeon {r ε δ R : ℝ} (hr : 0 < r) (hε : 0 < ε) (hδ : 0 < δ) (hR : 0 ≤ R)
    (gap : 1 + 2*R/δ < (r/ε) ^ finrank ℝ E) (f : E → ℝ) (bd : ∀ x, ‖x‖ < r → |f x| ≤ R) :
    ∃ x y, ‖x‖ < r ∧ ‖y‖ < r ∧ ε ≤ dist x y ∧ dist (f x) (f y) < δ := by
  by_contra! no
  -- A δ-mesh in the image lifts to an ε-mesh (for covering) in the disk.
  have b : ∀ z ∈ f '' ball 0 r, dist z 0 ≤ R := by
    rintro _ ⟨x, hx, rfl⟩
    rw [dist_zero_right]
    exact bd x (mem_ball_zero_iff.mp hx)
  obtain ⟨s, h⟩ := Packing.exists_mesh hδ hR b
  choose! p mem val using h.sub
  have sub : ball 0 r ⊆ ⋃ z ∈ s, ball (@p z) ε := by
    intro x hx
    obtain ⟨z, hz, close⟩ := h.cover _ ⟨x, hx, rfl⟩
    rw [← val hz] at close
    refine Set.mem_iUnion₂.mpr ⟨z, hz, mem_ball.mpr <| lt_of_not_ge fun far => close.not_ge ?_⟩
    exact no x _ (mem_ball_zero_iff.mp hx) (mem_ball_zero_iff.mp (mem hz)) far
  -- Compare volumes.
  have ma := h.card_le hR b
  rw [finrank_self, pow_one] at ma
  apply (ma.trans_lt gap).not_ge
  borelize E
  let ν : Measure E := Measure.addHaar
  have vols := (measure_mono (μ := ν) sub).trans (measure_biUnion_finset_le ..)
  rw [← div_mul_cancel₀ r hε.ne', ν.addHaar_ball_mul_of_pos _ (div_pos hr hε)] at vols
  simp only [ν.addHaar_ball_center, Finset.sum_const, nsmul_eq_mul] at vols
  rwa [ENNReal.mul_le_mul_iff_left (measure_ball_pos ν _ hε).ne' measure_ball_lt_top.ne,
    ← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)] at vols

theorem pigeon_disk (dim : finrank ℝ E = 2) {r : ℝ} (hr : 0 < r) (sm : r < 1 / 3)
    (f : E → ℝ) (bd : ∀ x, ‖x‖ < r → |f x| ≤ r⁻¹) :
    ∃ x y, ‖x‖ < r ∧ ‖y‖ < r ∧ r^6 ≤ dist x y ∧ dist (f x) (f y) < r^8 := by
  refine pigeon hr (pow_pos hr _) (pow_pos hr _) (inv_pos.mpr hr).le ?_ f bd
  rw [dim]
  field_simp
  apply lt_of_le_of_lt _ ((lt_div_iff₀ (by norm_num : (0:ℝ) < 3)).mp sm)
  apply mul_le_mul_of_nonneg_left _ hr.le
  rw [show (3:ℝ) = 1 + 2 by norm_num]
  exact add_le_add_left (pow_le_one₀ hr.le (sm.le.trans (by norm_num))) _

end

section Optics

/-! ### General secant estimate from a second jet bound -/

section Secant
open Metric

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma secant_le {f : E → F} {x y z : E} {r A : ℝ}
    (h : ∀ w ∈ closedBall x r, ContDiffAt ℝ 2 f w ∧ jnorm 2 f w ≤ A)
    (hy : y ∈ closedBall x r) (hz : z ∈ closedBall x r) :
    ‖f y - f z - fderiv ℝ f x (y-z)‖ ≤ A * r * ‖y-z‖ := by
  have hx : x ∈ closedBall x r :=
    mem_closedBall_self (dist_nonneg.trans (mem_closedBall.mp hy))
  have nn := (jnorm_nonneg ..).trans (h x hx).2
  have ddf : ∀ w ∈ closedBall x r, DifferentiableAt ℝ (fderiv ℝ f) w ∧
      ‖fderiv ℝ (fderiv ℝ f) w‖ ≤ A := by
    intro w hw
    obtain ⟨cd, j⟩ := h w hw
    exact ⟨(cd.fderiv_right (m := 1) le_rfl).differentiableAt (by simp),
      (fderiv_le_jnorm le_rfl).trans (jnorm_fderiv_le.trans j)⟩
  refine (convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le'
    (fun w hw => (h w hw).1.differentiableAt (by simp)) (fun w hw => ?_) hz hy
  refine ((convex_closedBall ..).norm_image_sub_le_of_norm_fderiv_le
    (fun w hw => (ddf w hw).1) (fun w hw => (ddf w hw).2) hx hw).trans ?_
  exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hw) nn

lemma secant_lower {β : Budget} {f : Hy (E → F)} {x y z : Hy E} {A : Hy ℝ}
    (h : ∀ w : Hy E, dist w x ≺[β] 1 → JetAt β 2 A f w)
    (hy : dist y x ≺[β] 1) (hz : dist z x ≺[β] 1)
    (lo : A * dist y z ≲[β] ‖fderiv ℝ f x (y-z)‖) :
    A * dist y z ≲[β] dist (f y) (f z) := by
  let r : Hy ℝ := dist y x + dist z x
  have hr : r ≺[β] 1 := by unfold r; ugrow [hy, hz]
  obtain ⟨C, hc, _, hh⟩ := jetAt_uniform β (· ∈ closedBall x r) (fun _ => 2)
    (fun _ => A) (fun _ => f) (fun w => w)
    (fun w hw => h w (by
      ugrow [hr, show Ev (0 ≤ dist w x ∧ dist w x ≤ r) from hw.mono fun hw => ⟨dist_nonneg, hw⟩]))
  have err : Ev (‖fderiv ℝ f x (y-z)‖ ≤ dist (f y) (f z) + C * |A| * r * dist y z) := by
    filter_upwards [hh] with i hi
    rw [dist_eq_norm, dist_eq_norm]
    refine (norm_le_norm_add_norm_sub _ _).trans (add_le_add_right ?_ _)
    exact secant_le hi (le_add_of_nonneg_right dist_nonneg) (le_add_of_nonneg_left dist_nonneg)
  ugrow [err, lo, hr, hc]

end Secant

/-- Relate the phase derivative in the lens test to the derivative of
position as a function of spatial momentum. -/
lemma phaseD_le {f : Bichar.Phase → Bichar.Phase} (x p v : V 3) (t : ℝ) :
    ‖(fderiv ℝ f (x, p) (0, v)).1‖ ≤ ‖fderiv ℝ (fun q => tx t (f (x, q)).1) p v‖ := by
  by_cases hd : DifferentiableAt ℝ f (x, p)
  · have hf := hd.hasFDerivAt.comp p ((hasFDerivAt_const x p).prodMk (hasFDerivAt_id p))
    have d := (txCLE 3).hasFDerivAt.comp p ((hasFDerivAt_const t p).prodMk hf.fst)
    have d' : fderiv ℝ (fun q => tx t (f (x, q)).1) p v =
        tx 0 (fderiv ℝ f (x, p) (0, v)).1 := DFunLike.congr_fun d.fderiv v
    rw [d']
    simpa only [sp_tx] using norm_sp_le (tx 0 (fderiv ℝ f (x, p) (0, v)).1)
  · rw [fderiv_zero_of_not_differentiableAt hd]
    simp

/-! ### Long but controlled times -/

def R (t : ℝ) := 1 + |t|

lemma R_pos (t : ℝ) : 0 < R t := add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)

def Tested [Zoom] [Depth] (t : Hy ℝ) : Prop :=
  Ev (|t| ≤ Real.exp (10*T))

section
variable [Zoom] [Depth] [Early] [Slow]

lemma log_bound {x : Hy ℝ} (pos : Ev (0 < x)) (hx : x ≲[subp] Real.exp (10*T))
    (hi : x⁻¹ ≲[subp] Real.exp (10*T)) :
    Real.log x ≲ T := by
  have tiny : Real.exp (-T) ≺[subp] 1 := by
    tempoR [exp_tail (.refl T) T_tick.1 1, show Ev (0 < Real.exp (-T)) from
      .of_forall (Real.exp_pos _)]
  have gap : Real.exp (10*T) ≺[subp] Real.exp (11*T) := by
    have h : Ev (Real.exp (10*T) = Real.exp (11*T) * Real.exp (-T) ∧ 0 < Real.exp (11*T)) :=
      .of_forall ⟨by rw [← Real.exp_add, show 11*T + -T = 10*T by ring], Real.exp_pos _⟩
    ugrow [h, tiny]
  have h : Ev (x ≤ Real.exp (11*T) ∧ x⁻¹ ≤ Real.exp (11*T)) := by
    ugrow [hx, hi, gap, show Ev (0 < Real.exp (11*T)) from .of_forall (Real.exp_pos _)]
  have l : Ev (Real.log x ≤ 11*T ∧ -(Real.log x) ≤ 11*T) := by
    filter_upwards [pos, h] with i p ⟨a, b⟩
    rw [← Real.log_inv]
    exact ⟨(Real.log_le_iff_le_exp p).mpr a, (Real.log_le_iff_le_exp (inv_pos.mpr p)).mpr b⟩
  ugrow [l]

lemma window : Ev (1 ≤ Real.exp (10*T)) :=
  T_tick.1.mono fun h => Real.one_le_exp (by positivity)

lemma age_upper {x : Hy (V 4)} {t : Hy ℝ}
    (hx : rad x ≐[subp] 1) (hq : x 0 ≲[subp] 1) (ht : Tested t) :
    age x t ≲ T := by
  have p : Ev (0 ≤ rad x) := .of_forall (rad_nonneg _)
  unfold Tested at ht
  apply log_bound
  · ugrow [p]
  · ugrow [ht, hq, hx, window]
  · ugrow [p, window]

omit [Depth] [Early] [Slow] in
lemma age_lower {x : Hy (V 4)} {t : Hy ℝ}
    (hx : rad x ≐[subp] 1) (ht : 1 ≲[subp] t - x 0) :
    Ev (0 ≤ min 1 (age x t)) ∧ 1 ≲[subp] min 1 (age x t) := by
  let y : Hy ℝ := |t - x 0| / rad x
  have e : Ev (0 ≤ y ∧ y / (1+y) ≤ min 1 (age x t)) := by
    refine .of_forall ?_
    intro i
    have yn : 0 ≤ y := div_nonneg (abs_nonneg _) (rad_nonneg _)
    have p : 0 < 1+y := by positivity
    rw [show y / (1+y) = 1-(1+y)⁻¹ by field_simp; ring]
    exact ⟨yn, le_min (sub_le_self _ (inv_nonneg.mpr p.le))
      (Real.one_sub_inv_le_log_of_pos p)⟩
  unfold y at e
  ugrow [hx, ht, e]

end

/-! ### Scene -/

variable [Zoom]

/-- Data of the scattering problem. All budget comparisons in the construction
are with subpower loss unless noted. The input data are standard even at
the finer level of macroscopic loss, so local arguments can pass from
a standard point to nearby points. -/
structure Scene where
  g : Hy Met
  s : Hy Stencil
  h : Hy Chord
  ν : Hy ℝ
  hg : Std 2 g
  hs : Std 2 s
  hh : Std 2 h
  hn : Std 2 ν
  rate : ν ≲ Flight.rate S
  air : Air mac g
  good : Ev (Good g s h ν)

namespace Scene

variable {d : Scene}

/-- Launch data near one good ray. -/
def Active (d : Scene) (z : Hy Sky) : Prop :=
  ∃ i, NearStd 2 (d.h.sky i) z

variable [Early]

/-- Transfer a local assertion with an existential constant. -/
lemma local_bound {E : Type} [TopologicalSpace E]
    {x y : Hy E} {P : Hy (ℝ → E → Prop)}
    (near : NearStd 2 x y) (h : Ev (∃ C, ∀ᶠ z in 𝓝 x, P C z))
    (hp : Std 2 P) :
    ∃ C : Hy ℝ, (C ≲[subp] 1) ∧ Ev (P C y) := by
  have hs := hp.map₂ near.std (fun p x C => ∀ᶠ z in 𝓝 x, p C z)
  obtain ⟨C, hc, b⟩ := hs.ev_exists.mp h
  exact ⟨C, hc.level_bound.mono mac_subp, near.ev (hp.app hc) b⟩

namespace Active

variable {z : Hy Sky} (h : d.Active z)
include h

lemma start :
    ∃ B : Hy ℝ, (B ≲[subp] 1) ∧ Ev (∀ t, Reach d.g z.1 z.2 t ∧
      Bounds B d.ν d.g z.1 z.2 t ∧ Lens B d.ν d.g z.1 z.2 t) := by
  obtain ⟨i, near⟩ := h
  exact local_bound near (d.good.mono fun hg => hg.2.2 i) (by ustd [d.hg, d.hn])

lemma momentum_ne : Ev (z.2 ≠ 0) := by
  obtain ⟨_, _, a⟩ := h.start
  exact a.mono fun b => (b 0).1.nonzero

lemma sizes :
    (rad z.1 ≐[subp] 1) ∧ (rad z.2 ≐[subp] 1) ∧ z.1 0 ≲[subp] 1 := by
  obtain ⟨i, near⟩ := h
  have nz : Ev (rad (d.h.sky i).1 ≠ 0 ∧ rad (d.h.sky i).2 ≠ 0) := by
    filter_upwards [d.good] with _ g
    obtain ⟨_, b⟩ := g.2.2 i
    have reach := (b.self_of_nhds 0).1
    exact ⟨(rad_pos_iff.mpr reach.start).ne', (rad_pos_iff.mpr reach.nonzero).ne'⟩
  have x := (near.fst.map_const continuous_rad).order_one nz.left
  have p := (near.snd.map_const continuous_rad).order_one nz.right
  have t := (near.fst.map_const (continuous_apply 0)).bound
  ugrow [x, p, t, mac_subp]

lemma radius (t : Hy ℝ) : rad (pos d.g z.1 z.2 t) ≐[subp] R t := by
  obtain ⟨B, hB, a⟩ := h.start
  have lo := a.mono fun b => (b t).2.1.lower
  have hi := a.mono fun b => (b t).2.1.upper
  unfold R
  ugrow [lo, hi, hB, h.sizes,
    show Ev (0 ≤ rad z.1 ∧ 0 ≤ rad (pos d.g z.1 z.2 t))
      from .of_forall ⟨rad_nonneg _, rad_nonneg _⟩]

variable [Depth] [Slow] {t : Hy ℝ}

lemma age_bound (ht : Tested t) : age z.1 t ≲ T :=
  age_upper h.sizes.1 h.sizes.2.2 ht

lemma lens (ht : Tested t) (far : 1 ≲[subp] t - z.1 0)
    (v : Hy (V 3)) (perp : Ev (z.2 ⬝ᵥ v = 0)) :
    R t * ‖v‖ ≲[subp] ‖fderiv ℝ (fun p => pos d.g z.1 p t) z.2 v‖ := by
  obtain ⟨B, hB, a⟩ := h.start
  let D : Hy (V 3) := (phaseD (ray d.g) (z.1 0) (sp z.1, z.2) t (0, v)).1
  have le : Ev (‖D‖ ≤ ‖fderiv ℝ (fun p => pos d.g z.1 p t) z.2 v‖) :=
    .of_forall (phaseD_le (f := fun e => ray d.g (z.1 0) e t) _ _ _ _)
  have lo : Ev (rad z.1 * ‖v‖ * min 1 (age z.1 t) ≤
      cost B d.ν z.1 t * (‖D‖ / rad (pos d.g z.1 z.2 t))) :=
    (a.and perp).mono fun hl => (hl.1 t).2.2 v hl.2
  have hc := cost_bound hB d.rate (h.age_bound ht)
  ugrow [le, lo, hc, h.sizes.1, age_lower h.sizes.1 far, h.radius t,
    show Ev (0 ≤ rad z.1) from .of_forall (rad_nonneg _)]

variable [TrailTheory]

lemma hop (ht : Tested t) : Hop subp d.g z.1 z.2 t := by
  obtain ⟨B, hB, a⟩ := h.start
  exact ((d.air.mono mac_subp).arc
    (a.mono fun b => (b t).1) (by ugrow [h.sizes])
    (a.mono fun b s _ => (b s).2.1)
    hB d.rate (h.age_bound ht)).toHop

/-- At tested time t along the ray from z: stability to perturbations
in both launch data and endpoint time. -/
lemma follow (ht : Tested t) {y : Hy Sky} {s δ : Hy ℝ}
    (hd : δ ≺[subp] 1) (hy : dist y z ≲[subp] δ) (hs : s-t ≲[subp] δ * R t) :
    dist (pos d.g y.1 y.2 s) (pos d.g z.1 z.2 t) ≲[subp] δ * R t := by
  simp only [dist_eq_norm]
  have r : Flight.radius d.g z.1 z.2 t ≐[subp] R t := h.radius t
  have proj : Ev (‖y.1-z.1‖ ≤ dist y z ∧ ‖y.2-z.2‖ ≤ dist y z) := by
    simp only [dist_eq_norm]
    exact .of_forall ⟨le_max_left .., le_max_right ..⟩
  refine ((h.hop ht).follow hd ?_ ?_ ?_).1.trans (by ugrow [r])
  · ugrow [hy, proj, h.sizes.1]
  · ugrow [hy, proj, h.sizes.1]
  · ugrow [hs, r]

lemma jet (ht : Tested t) (w : Hy (V 3)) (hw : dist w z.2 ≺[subp] 1) :
    AllJetAt subp (R t) (fun p => pos d.g z.1 p t) w := by
  have k := h.hop ht
  have size := h.sizes.1
  simp only [dist_eq_norm] at hw
  refine (k.steady (X := fun _ => z.1) (P := fun p => p) (Q := fun _ => t) (z := w)
    le_rfl ?_ (by ugrow [size, hw]) (by simp only [sub_self]; ugrow [k.end_pos]) (.const k.base_sizes.1)
    (AllJetAt.id ?_ |>.mono (by ugrow [size])) (.const k.base_sizes.2.2.abs)).1.mono
    (h.radius t).1
  · simp only [sub_self, norm_zero]; ugrow [size]
  · ugrow [k.base_sizes.2.1, size, hw,
      show Ev (‖w‖ ≤ ‖w-z.2‖ + ‖z.2‖) from .of_forall (norm_le_norm_sub_add ..)]

/-- Secant lower bound at fixed time t on the disk of nearby momenta
in the plane transverse to z's momentum. -/
lemma lower (ht : Tested t) (far : 1 ≲[subp] t - z.1 0)
    {p q : Hy (V 3)} (hp : dist p z.2 ≺[subp] 1) (hq : dist q z.2 ≺[subp] 1)
    (perp : Ev (z.2 ⬝ᵥ (p-q) = 0)) :
    R t * dist p q ≲[subp] dist (pos d.g z.1 p t) (pos d.g z.1 q t) := by
  refine secant_lower (fun w hw => h.jet ht w hw 2) hp hq ?_
  simp only [dist_eq_norm]
  exact h.lens ht far (p-q) perp

end Active
end Scene
end Optics

/-! ### Near collisions and safety -/

/-- Trial collision between times t and u, echo k applied to the second. -/
structure Trial where
  k : ℤ
  t : ℝ
  u : ℝ
  deriving Inhabited

namespace Scene

def gap (g : Met) (z y : Sky) (w : Trial) : ℝ :=
  dist (pos g z.1 z.2 w.t) (Cyl.dy w.k (pos g y.1 y.2 w.u))

variable [Zoom] [Depth]

/-- Near collision to relative precision δ. -/
structure Touch (d : Scene) (δ : Hy ℝ) (z y : Hy Sky) (w : Hy Trial) : Prop where
  t : Tested w.t
  u : Tested w.u
  small : gap d.g z y w ≲[subp] δ * R w.t

/-- Any collision (to relative precision δ) must be near launch. One-sided:
we control only the first ray's time. -/
def Safe (d : Scene) (δ : Hy ℝ) (z y : Hy Sky) : Prop :=
  ∀ w : Hy Trial, d.Touch δ z y w → w.t - d.h.x 0 ≺[subp] 1

/-! ### Near collisions: symmetry and stability -/

variable {d : Scene} {z y z' y' : Hy Sky} {δ : Hy ℝ} {w w' : Hy Trial}

section
variable {E : Type} [PseudoMetricSpace E] {x y z : Hy E}

omit [Depth] in
lemma chain (a : dist x y ≲[subp] δ) (b : dist y z ≲[subp] δ) :
    dist x z ≲[subp] δ := by
  have e : Ev (0 ≤ dist x z ∧ dist x z ≤ dist x y + dist y z) :=
    .of_forall ⟨dist_nonneg, dist_triangle ..⟩
  ugrow [a, b, e]

omit [Depth] in
lemma rev (a : dist x y ≲[subp] δ) : dist y x ≲[subp] δ := by
  simpa only [dist_comm] using a

end

omit [Zoom] [Depth] in
lemma dist_dy (k : ℤ) (x y : V 4) :
    dist (Cyl.dy k x) (Cyl.dy k y) = 2 ^ k * dist x y := by
  rw [Cyl.dy, Cyl.dy, dist_smul₀, Real.norm_of_nonneg (by positivity)]

omit [Depth] in
lemma echo {x y : Hy (V 4)} (k : Hy ℤ) {A B : Hy ℝ}
    (a : dist x y ≲[subp] δ * A) (h : 2 ^ k * A ≲[subp] B) :
    dist (Cyl.dy k x) (Cyl.dy k y) ≲[subp] δ * B := by
  simp only [dist_dy]
  ugrow [a, h]

omit [Depth] in
lemma time_proj {x y : Hy (V 4)} (a : dist x y ≲[subp] δ) : x 0 - y 0 ≲[subp] δ := by
  have e : Ev (|x 0 - y 0| ≤ dist x y) := .of_forall (dist_le_pi_dist x y 0)
  ugrow [a, e]

namespace Touch

variable (h : d.Touch δ z y w)
include h

lemma close :
    dist (pos d.g z.1 z.2 w.t) (Cyl.dy w.k (pos d.g y.1 y.2 w.u)) ≲[subp] δ * R w.t :=
  h.small

lemma times :
    w.t - 2 ^ w.k * w.u ≲[subp] δ * R w.t := time_proj h.close

variable [Early]

lemma scale (hz : d.Active z) (hy : d.Active y) (hd : δ ≺[subp] 1) :
    2 ^ w.k * R w.u ≐[subp] R w.t := by
  have r := hz.radius w.t
  have c : dist (Cyl.dy w.k (pos d.g y.1 y.2 w.u)) (pos d.g z.1 z.2 w.t)
      ≺[subp] rad (pos d.g z.1 z.2 w.t) := by
    ugrow [rev h.close, hd, r, show Ev (0 < R w.t) from .of_forall (R_pos _)]
  simp only [dist_eq_norm] at c
  have s := Hop.change_rad c
  simp only [Cyl.rad_dy] at s
  ugrow [s, r, hy.radius w.u]

lemma reverse (hz : d.Active z) (hy : d.Active y) (hd : δ ≺[subp] 1) :
    d.Touch δ y z ⟨-w.k, w.u, w.t⟩ := by
  have s : 2 ^ (-w.k) * R w.t ≲[subp] R w.u := by
    simp only [zpow_neg]
    ugrow [h.scale hz hy hd]
  have a := echo (-w.k) (rev h.close) s
  simp only [Cyl.dy_neg_dy] at a
  exact ⟨h.u, h.t, a⟩

lemma stable [Slow] [TrailTheory] (hz : d.Active z) (hy : d.Active y)
    (hd : δ ≺[subp] 1) (dz : dist z' z ≲[subp] δ) (dy : dist y' y ≲[subp] δ) :
    d.Touch δ z' y' w := by
  have same (t : Hy ℝ) : t - t ≲[subp] δ * R t := by simp only [sub_self]; ugrow []
  have a := hz.follow h.t hd dz (same w.t)
  have b := hy.follow h.u hd dy (same w.u)
  exact ⟨h.t, h.u, chain (chain a h.close) (echo w.k (rev b) (h.scale hz hy hd).1)⟩

end Touch

lemma Safe.stable [Early] [Slow] [TrailTheory] (h : d.Safe δ z y)
    (hz : d.Active z') (hy : d.Active y') (hd : δ ≺[subp] 1)
    (dz : dist z' z ≲[subp] δ) (dy : dist y' y ≲[subp] δ) :
    d.Safe δ z' y' := fun w t => h w (t.stable hz hy hd (rev dz) (rev dy))

lemma Safe.mono (h : d.Safe δ z y) {δ' : Hy ℝ} (h' : δ' ≲[subp] δ) :
    d.Safe δ' z y := fun w t => h w ⟨t.t, t.u, t.small.trans (h'.mul (.refl _))⟩

/-! ### Internal selector of bad trials

To get an internal choice function despite the external budget,
write the Bad condition with a single score required ≲[subp] 1
and pick a trial that approximately minimizes the score.
-/

section
omit [Zoom] [Depth]
variable {α : Type} [Nonempty α]

lemma approx (P : α → Prop) (f : α → ℝ) :
    ∃ x, ∀ y, P y → P x ∧ |f x| ≤ |f y| + 1 := by
  let s := (fun x => |f x|) '' {x | P x}
  by_cases h : s.Nonempty
  · have bb : BddBelow s := ⟨0, by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg _⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, lt⟩ := exists_lt_of_csInf_lt h (lt_add_one _)
    exact ⟨x, fun y hy => ⟨hx, lt.le.trans (add_le_add_left (csInf_le bb ⟨y, hy, rfl⟩) _)⟩⟩
  · exact ⟨Classical.ofNonempty, fun y hy => (h ⟨_, y, hy, rfl⟩).elim⟩

def pick (P : α → Prop) (f : α → ℝ) := (approx P f).choose

lemma picked {P : Hy (α → Prop)} {f : Hy (α → ℝ)} {x : Hy α} {β : Budget}
    (h : Ev (P x) ∧ f x ≲[β] 1) :
    Ev (P (pick P f)) ∧ f (pick P f) ≲[β] 1 := by
  have e : Ev (P (pick P f) ∧ |f (pick P f)| ≤ |f x| + 1) :=
    h.1.mono fun hx => (approx P f).choose_spec x hx
  exact ⟨e.left, by ugrow [e.right, h.2]⟩

end

def Bad (d : Scene) (δ : Hy ℝ) (z y : Hy Sky) (w : Hy Trial) : Prop :=
  d.Touch δ z y w ∧ 1 ≲[subp] w.t - d.h.x 0

def admissible (M q : ℝ) (w : Trial) : Prop :=
  |w.t| ≤ Real.exp (10*M) ∧ |w.u| ≤ Real.exp (10*M) ∧ w.t - q ≠ 0

def score (g : Met) (q δ : ℝ) (z y : Sky) (w : Trial) : ℝ :=
  |gap g z y w / (δ * R w.t)| + |(w.t - q)⁻¹|

lemma bad_iff (hd : Ev (0 < δ)) :
    d.Bad δ z y w ↔ Ev (admissible T (d.h.x 0) w) ∧
      score d.g (d.h.x 0) δ z y w ≲[subp] 1 := by
  unfold Bad score admissible
  constructor
  · rintro ⟨⟨t, u, s⟩, far⟩
    exact ⟨Ev.and t (Ev.and u (by ugrow [far])), by ugrow [s, far]⟩
  · rintro ⟨a, s⟩
    have hR : Ev (0 < R w.t) := .of_forall (R_pos _)
    exact ⟨⟨a.left, a.right.left, by ugrow [s, hd, hR]⟩, by ugrow [s, a.right.right]⟩

lemma selector (d : Scene) (y : Hy Sky) (hd : Ev (0 < δ)) :
    ∃ F : Hy (Sky → Trial), ∀ z : Hy Sky, ¬d.Safe δ z y → d.Bad δ z y (F z) := by
  refine ⟨fun z => pick (admissible T (d.h.x 0)) (score d.g (d.h.x 0) δ z y), fun z h => ?_⟩
  unfold Safe Budget.StrictBound at h
  push Not at h
  obtain ⟨x, b⟩ := h
  exact (bad_iff hd).mpr (picked ((bad_iff hd).mp b))

/-! ### Key a trial by echo and time

We compact time on the right scale for the propagation estimates:
d(arsinh u) ∼ du / R(u). Both echo number k and compacted time
are O(T) at collisions. Thus in the key k·T² + arsinh u the two
fields don't overlap and the key is ≲[subp] 1.
-/

open Real (arsinh)

def key (M : ℝ) (w : Trial) := w.k * M^2 + arsinh w.u

omit [Zoom] [Depth] in
lemma arsinh_diff (x y : ℝ) :
    |x-y| ≤ (R x + R y) * |arsinh x - arsinh y| := by
  let a := arsinh x
  let b := arsinh y
  have e (z : ℝ) : Real.cosh (arsinh z) ≤ R z := by
    rw [Real.cosh_arsinh]
    refine Real.sqrt_le_iff.mpr ⟨(R_pos z).le, ?_⟩
    rw [R, add_sq, sq_abs, one_pow]
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  have bound : ∀ t ∈ uIcc a b, ‖Real.cosh t‖ ≤ R x + R y := by
    intro t ht
    rw [Real.norm_of_nonneg (Real.cosh_pos _).le]
    have m : |t| ≤ max |a| |b| := uIcc_subset_Icc
      (abs_le.mp (le_max_left ..)) (abs_le.mp (le_max_right ..)) ht |> abs_le.mpr
    rcases le_max_iff.mp m with s|s
    · exact le_add_of_le_of_nonneg ((Real.cosh_le_cosh.mpr s).trans (e x)) (R_pos _).le
    · exact le_add_of_nonneg_of_le (R_pos _).le ((Real.cosh_le_cosh.mpr s).trans (e y))
  simpa only [Real.norm_eq_abs, a, b, Real.sinh_arsinh] using
    (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (Real.hasDerivAt_sinh t).hasDerivWithinAt) bound right_mem_uIcc left_mem_uIcc

variable [Early] [Slow]

lemma arsinh_size {u : Hy ℝ} (hu : Tested u) : arsinh u ≲ T := by
  suffices Real.log (Real.exp (arsinh u)) ≲ T by simpa only [Real.log_exp] using this
  unfold Tested at hu
  apply log_bound (.of_forall (Real.exp_pos _))
  · simp only [Real.exp_arsinh]
    ugrow [hu, window]
  · simp only [← Real.exp_neg, ← Real.arsinh_neg]
    simp only [Real.exp_arsinh]
    ugrow [hu, window]

lemma Touch.echo_bound (h : d.Touch δ z y w)
    (hz : d.Active z) (hy : d.Active y) (hd : δ ≺[subp] 1) :
    ↑w.k ≲ T := by
  have scale := h.scale hz hy hd
  unfold R at scale
  have test : Ev (|w.t| ≤ Real.exp (10*T) ∧ |w.u| ≤ Real.exp (10*T)) :=
    Ev.and h.t h.u
  have log : Real.log (2 ^ w.k) ≲ T :=
    log_bound (.of_forall (by intro; positivity))
      (by ugrow [scale, test, window]) (by ugrow [scale, test, window])
  simp only [Real.log_zpow] at log
  ugrow [log, Real.log_pos (by norm_num : (1:ℝ)<2)]

lemma Touch.key_size (h : d.Touch δ z y w)
    (hz : d.Active z) (hy : d.Active y) (hd : δ ≺[subp] 1) :
    key T w ≲[subp] 1 := by
  unfold key
  ugrow [h.echo_bound hz hy hd, arsinh_size h.u, T_tick.2.2.1]

lemma key_close (hu : Tested w.u) (hu' : Tested w'.u) (hd : δ ≺[subp] 1)
    (h : key T w' - key T w ≲[subp] δ) :
    Ev (w'.k = w.k) ∧ (w'.u - w.u ≲[subp] δ * R w.u) ∧ (R w'.u ≐[subp] R w.u) := by
  have diff : Ev (key T w' - key T w =
      ((w'.k : ℝ) - w.k) * T^2 + (arsinh w'.u - arsinh w.u)) :=
    .of_forall (by intro; rw [key, key, sub_mul]; abel)
  have e : Ev (|(w'.k : ℝ) - w.k| < 1) := by
    -- h gives subp bound δ, strict 1 hence base bound 1
    ugrow [diff, h, hd, T_tick.2.1, arsinh_size hu, arsinh_size hu']
  have ek : Ev (w'.k = w.k) := by
    filter_upwards [e] with _ e
    exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast e))
  have ed : arsinh w'.u - arsinh w.u ≲[subp] δ := by
    ugrow [h, diff, show Ev ((w'.k : ℝ) = w.k) from ek.mono fun e => by rw [e]]
  refine ⟨ek, ?_⟩
  have eu := show Ev _ from Ev.of_forall (arsinh_diff w'.u w.u)
  unfold R at eu ⊢
  ugrow [eu, ed, hd]

lemma Active.follow_time [TrailTheory] (hz : d.Active z) {t s : Hy ℝ}
    (ht : Tested t) (hd : δ ≺[subp] 1) (hs : s-t ≲[subp] δ * R t) :
    dist (pos d.g z.1 z.2 s) (pos d.g z.1 z.2 t) ≲[subp] δ * R t :=
  hz.follow ht hd (by simp only [dist_self]; ugrow []) hs

/-- Two nearby keys force the two steered rays close **at the same time**. -/
lemma along [TrailTheory]
    (hz : d.Active z) (hz' : d.Active z') (hy : d.Active y)
    (hd : δ ≺[subp] 1) (a : d.Touch δ z y w) (a' : d.Touch δ z' y w')
    (h : key T w' - key T w ≲[subp] δ) :
    dist (pos d.g z.1 z.2 w.t) (pos d.g z'.1 z'.2 w.t) ≲[subp] δ * R w.t := by
  obtain ⟨ek, eu, r⟩ := key_close a.u a'.u hd h
  have s := a.scale hz hy hd
  have rt : R w'.t ≲[subp] R w.t := by
    ugrow [r, s, a'.scale hz' hy hd, show Ev ((2:ℝ)^w'.k = 2^w.k) from
      ek.mono fun e => by rw [e]]
  -- Follow the fixed ray across the two trials.
  have m := echo w.k (hy.follow_time a.u hd eu) s.1
  have c : dist (pos d.g z'.1 z'.2 w'.t) (Cyl.dy w.k (pos d.g y.1 y.2 w'.u))
      ≲[subp] δ * R w.t := by
    have e : Ev (dist (pos d.g z'.1 z'.2 w'.t) (Cyl.dy w.k (pos d.g y.1 y.2 w'.u)) =
        gap d.g z' y w') := ek.mono fun e => by rw [← e]; rfl
    ugrow [e, a'.small, rt]
  have d₁ := chain (chain c m) (rev a.close)
  -- Collisions therefore close in time; return to w.t.
  have st : w'.t - w.t ≲[subp] δ * R w.t := time_proj d₁
  exact chain (rev d₁) (hz'.follow_time a.t hd st)

/-! ### Pigeonhole argument -/

omit [Depth] [Early] [Slow] in
lemma pigeon {p : Hy (V 3)} (hp : Ev (p ≠ 0)) {μ : Hy ℝ} (hm : Ev (0 < μ))
    (tiny : μ ≺[subp] 1)
    (K : Hy (V 3 → ℝ)) (bd : ∀ v : Hy (V 3), Ev (‖v‖ < μ) → K v ≲[subp] 1) :
    Ev (∃ v v', ‖v‖ < μ ∧ ‖v'‖ < μ ∧ p ⬝ᵥ (v-v') = 0 ∧
      μ^6 ≤ dist v v' ∧ dist (K v) (K v') < μ^8) := by
  have b : Ev (∀ v, ‖v‖ < μ → |K v| ≤ μ⁻¹) :=
    ev_forall.mpr fun v => ev_imp.mpr fun h => by ugrow [bd v h, hm, tiny]
  have sm : Ev (μ < 1 / 3) := by ugrow [tiny]
  filter_upwards [hp, hm, sm, b] with _ hp hm sm b
  obtain ⟨v, v', h, h', d, k⟩ := pigeon_disk (waveSide_dim hp) hm sm
    (fun x => K x) (fun x => b x)
  exact ⟨v, v', h, h', (v-v').2, d, k⟩

/-- With freedom to turn a ray a tiny amount μ, we can make a pair safe
at a smaller scale μ⁸. -/
theorem steer [TrailTheory] {p : Hy (V 3)}
    (hp : d.Active (d.h.x, p)) (hy : d.Active y)
    {μ : Hy ℝ} (hm : Ev (0 < μ)) (tiny : μ ≺[subp] 1) :
    ∃ v : Hy (V 3), (‖v‖ ≲[subp] μ) ∧ d.Safe (μ^8) (d.h.x, p+v) y := by
  by_contra! no
  obtain ⟨F, hF⟩ := selector d y (δ := μ^8) (by ugrow [hm])
  have hd : μ^8 ≺[subp] 1 := by ugrow [tiny]
  let z : Hy (V 3 → Sky) := fun v => (d.h.x, p+v)
  let K : Hy (V 3 → ℝ) := fun v => key T (F (z v))
  have disk (v : Hy (V 3)) (hv : Ev (‖v‖ < μ)) :
      (dist (p+v) p ≺[subp] 1) ∧ d.Active (z v) ∧ d.Bad (μ^8) (z v) y (F (z v)) := by
    have e : dist (p+v) p ≺[subp] 1 := by
      simp only [dist_eq_norm, add_sub_cancel_left]
      ugrow [hv, tiny]
    refine ⟨e, ?_, hF (z v) (no v (by ugrow [hv]))⟩
    obtain ⟨i, near⟩ := hp
    exact ⟨i, near.fst.prod (near.snd.of_close (by ugrow [e, mac_subp]))⟩
  have bd (v : Hy (V 3)) (hv : Ev (‖v‖ < μ)) : K v ≲[subp] 1 :=
    let ⟨_, ac, t, _⟩ := disk v hv
    t.key_size ac hy hd
  -- Two directions separated by at least μ⁶, whose keys only differ by μ⁸.
  have pair := pigeon hp.momentum_ne hm tiny K bd
  simp only [ev_exists, ev_and] at pair
  obtain ⟨v, v', hv, hv', perp, sep, k⟩ := pair
  obtain ⟨e, ac, a, far⟩ := disk v hv
  obtain ⟨e', ac', a', _⟩ := disk v' hv'
  have close : K v' - K v ≲[subp] μ^8 := by
    have k' : Ev (|K v'-K v| < μ^8) := k.mono fun hk => by rwa [dist_comm] at hk
    ugrow [k']
  -- Lens secant estimate forces the directions ≲ μ⁸ apart, absurd.
  have upper := along ac ac' hy hd a a' close
  have lower := hp.lower a.t far e e' (by simpa only [add_sub_add_left_eq_sub] using perp)
  have both := lower.trans upper
  simp only [dist_add_left] at both
  apply tiny
  ugrow [sep, both, hm, show Ev (0 < R (F (z v)).t) from .of_forall (R_pos _)]

end Scene

end Separation

/-!
## Scattering a quartet
-/

namespace Scene

variable [Zoom] {d : Scene} {x : Hy (V 4)} {p : Hy Quartet}

/-! ### Safe chord -/

structure Near (d : Scene) (x : Hy (V 4)) (p : Hy Quartet) : Prop where
  close : NearStd 2 (d.h.x, d.h.p) (x, p)
  valid : Ev (Chord.Valid ⟨x, p⟩ d.s d.g)

lemma Near.sky (h : d.Near x p) (i) : NearStd 2 (d.h.sky i) (x, p i) :=
  h.close.fst.prod (h.close.snd.map_const (continuous_apply i))

lemma Near.active (h : d.Near x p) (i) : d.Active (x, p i) := ⟨i, h.sky i⟩

variable {δ : Hy ℝ}

lemma sky_dist {y : Hy (V 4)} {q : Hy Quartet} (h : dist (y, q) (x, p) ≲[subp] δ) (i) :
    dist (y, q i) (x, p i) ≲[subp] δ := by
  have e : Ev (0 ≤ dist (y, q i) (x, p i) ∧ dist (y, q i) (x, p i) ≤ dist (y, q) (x, p)) :=
    .of_forall ⟨dist_nonneg, max_le_max le_rfl (dist_le_pi_dist q p i)⟩
  ugrow [e, h]

variable [Early]

/-- Transfer an adjustment lemma like `Good.turn` or `Good.slide`, with
extra conclusion P. -/
lemma Near.adjust {E : Type} [NormedAddCommGroup E] (h : d.Near d.h.x p)
    (Y : Hy (E → V 4)) (P : Quartet → E → Quartet → Prop)
    (std : Std 2 Y)
    (adj : Ev (∃ C, ∀ᶠ z : Quartet × E in 𝓝 (d.h.p, 0),
      Chord.Valid ⟨d.h.x, z.1⟩ d.s d.g →
      ∃ q, Chord.Valid ⟨Y z.2, q⟩ d.s d.g ∧ dist q z.1 ≤ C * ‖z.2‖ ∧ P z.1 z.2 q))
    (tiny : δ ≺[subp] 1) {v : Hy E} (hv : ‖v‖ ≲[subp] δ)
    (hy : dist (Y v) d.h.x ≲[subp] δ) :
    ∃ q : Hy Quartet, d.Near (Y v) q ∧ (dist (Y v, q) (d.h.x, p) ≲[subp] δ) ∧ Ev (P p v q) := by
  have nv : NearStd 2 0 v :=
    (NearStd.iff_dist (.const 0)).mpr (by simp only [dist_zero_right]; ugrow [hv, tiny, mac_subp])
  obtain ⟨C, hc, a⟩ := local_bound (h.close.snd.prod nv) adj (by ustd [std, d.hs, d.hg, d.hh])
  obtain ⟨q, hq⟩ := ev_exists.mp (h.valid.mp a)
  have close : dist (Y v, q) (d.h.x, p) ≲[subp] δ := by
    have e : Ev (0 ≤ dist (Y v, q) (d.h.x, p) ∧
        dist (Y v, q) (d.h.x, p) ≤ dist (Y v) d.h.x + C * ‖v‖) := by
      filter_upwards [hq.right.left] with _ d
      exact ⟨dist_nonneg, (max_le (le_add_of_nonneg_right dist_nonneg)
        (le_add_of_nonneg_left dist_nonneg)).trans (add_le_add_right d _)⟩
    ugrow [e, hy, hc, hv]
  exact ⟨q, ⟨h.close.of_close (by ugrow [close, tiny, mac_subp]), hq.left⟩, close, hq.right.right⟩

lemma Near.slide (h : d.Near d.h.x p) (tiny : δ ≺[subp] 1) {v : Hy (V 4)}
    (hv : ‖v‖ ≲[subp] δ) :
    ∃ q : Hy Quartet, d.Near (d.h.x+v) q ∧ dist (d.h.x+v, q) (d.h.x, p) ≲[subp] δ := by
  obtain ⟨q, n, b, _⟩ := h.adjust (fun w => d.h.x + w) (fun _ _ _ => True) (by ustd [d.hh])
    (by simpa only [and_true] using d.good.mono fun g => g.slide)
    tiny hv (by simpa only [dist_eq_norm, add_sub_cancel_left] using hv)
  exact ⟨q, n, b⟩

section
variable [Depth] [Slow] [TrailTheory]

/-- Make a pair safe at scale δ⁸, paying δ. -/
lemma Near.turn (h : d.Near d.h.x p) (hd : Ev (0 < δ)) (tiny : δ ≺[subp] 1)
    {i j} (ne : i ≠ j) :
    ∃ q : Hy Quartet, d.Near d.h.x q ∧ (dist (d.h.x, q) (d.h.x, p) ≲[subp] δ) ∧
      d.Safe (δ^8) (d.h.x, q i) (d.h.x, q j) := by
  obtain ⟨v, hv, safe⟩ := steer (h.active i) (h.active j) hd tiny
  obtain ⟨q, n, b, e⟩ := h.adjust (fun _ => d.h.x)
    (fun p v q => (∃ c : ℝ, 0 < c ∧ q i = c • (p i + v)) ∧ q j = p j)
    (by ustd [d.hh]) (d.good.mono fun g => g.turn ne) tiny hv
    (by simp only [dist_self]; ugrow [])
  refine ⟨q, n, b, fun w t => safe w ⟨t.t, t.u, ?_⟩⟩
  have eq : Ev (gap d.g (d.h.x, p i+v) (d.h.x, p j) w = gap d.g (d.h.x, q i) (d.h.x, q j) w) := by
    filter_upwards [e] with _ ⟨⟨c, hc, hi⟩, hj⟩
    rw [hi, hj]
    simp only [gap, pos_smul hc]
  ugrow [eq, t.small]

abbrev Pair := {ij : Fin 4 × Fin 4 // ij.1 ≠ ij.2}

/-- Iterate over a finite set of pairs. -/
lemma many (d : Scene) (hd : Ev (0 < δ)) (tiny : δ ≺[subp] 1) (s : Finset Pair) :
    ∃ p : Hy Quartet, d.Near d.h.x p ∧
      ∀ ij ∈ s, d.Safe δ (d.h.x, p ij.val.1) (d.h.x, p ij.val.2) := by
  induction s using Finset.induction_on generalizing δ with
  | empty =>
    exact ⟨d.h.p, ⟨.refl (by ustd [d.hh]), d.good.mono fun g => g.2.1⟩, by simp⟩
  | @insert ij s _ ih =>
    let μ : Hy ℝ := δ ^ (0.125:ℝ)
    have hm : Ev (0 < μ) ∧ (μ ≺[subp] 1) ∧ (δ ≲[subp] μ^8) ∧ δ ≲[subp] μ := by
      unfold μ
      ugrow [hd, tiny]
    obtain ⟨p, n, old⟩ := ih hm.1 hm.2.1
    obtain ⟨q, n', b, safe⟩ := n.turn hm.1 hm.2.1 ij.property
    refine ⟨q, n', fun a ha => ?_⟩
    rcases Finset.mem_insert.mp ha with rfl | mem
    · exact safe.mono hm.2.2.1
    · exact ((old a mem).stable (n'.active _) (n'.active _) hm.2.1
        (sky_dist b _) (sky_dist b _)).mono hm.2.2.2

end

/-! ### Spaced copies -/

variable [Depth] {m : ℕ}

def label (a : Fin m) : ℝ := a.val

structure Copies (d : Scene) (δ : Hy ℝ) (w : Hy (V 4)) (f : Fin m → Hy Chord) : Prop where
  near (a) : d.Near (f a).x (f a).p
  line (a) : Ev ((f a).x = d.h.x + (δ * label a) • w)
  safe {i j} (ne : i ≠ j) (a b) : d.Safe δ ((f a).sky i) ((f b).sky j)

lemma copies [Slow] [TrailTheory] (d : Scene) (hd : Ev (0 < δ)) (tiny : δ ≺[subp] 1)
    {w : Hy (V 4)} (hw : Std 2 w) (m : ℕ) :
    ∃ f : Fin m → Hy Chord, d.Copies δ w f := by
  obtain ⟨p, n, safe⟩ := many d hd tiny Finset.univ
  let v (a : Fin m) : Hy (V 4) := (δ * label a) • w
  have b (a) : ‖v a‖ ≲[subp] δ := by
    simp only [v, norm_smul, Real.norm_eq_abs]
    ugrow [(hw.map norm).level_bound, mac_subp]
  choose q near dist using fun a => n.slide tiny (b a)
  refine ⟨fun a => ⟨d.h.x + v a, q a⟩, near, fun _ => .of_forall rfl, ?_⟩
  exact fun {i j} ne a b => (safe ⟨(i, j), ne⟩ (Finset.mem_univ _)).stable
    ((near a).active i) ((near b).active j) tiny (sky_dist (dist a) i) (sky_dist (dist b) j)

/-! ### Finishing: local collisions -/

omit [Zoom] [Early] [Depth] in
lemma isolated {k : ℤ} (h : |(2:ℝ)^k - 1| < 0.5) : k = 0 := by
  have mono := zpow_right_strictMono₀ (by norm_num : (1:ℝ)<2)
  have lo : -1 < k := by
    apply mono.lt_iff_lt.mp
    rw [zpow_neg_one]
    linarith only [(abs_lt.mp h).1]
  have hi : k < 1 := by
    apply mono.lt_iff_lt.mp
    rw [zpow_one]
    linarith only [(abs_lt.mp h).2]
  omega

variable {τ : Hy ℝ} {l : Hy Trial}

/-- For a pair safe both ways, both times are near launch.
Thus there can't be a nontrivial echo either. -/
lemma localize {z y : Hy Port.Sky}
    (hz : d.Active z) (hy : d.Active y)
    (sz : d.Safe τ z y) (sy : d.Safe τ y z)
    (ht : τ ≺[subp] 1) (a : d.Touch τ z y l) :
    NearStd 2 (d.h.x 0) l.t ∧ NearStd 2 (d.h.x 0) l.u ∧
      (gap d.g z y l ≲[subp] τ) ∧ Ev (l.k = 0) := by
  have q : Std 2 (d.h.x 0) := d.hh.map (fun h => h.x 0)
  have hq : d.h.x 0 ≐[subp] 1 := by
    ugrow [(NearStd.refl q).order_one (d.good.mono fun g => g.1.ne'), mac_subp]
  have t := sz l a
  have r : R l.t ≲[subp] 1 := by unfold R; ugrow [t, hq]
  have s : l.u - d.h.x 0 ≺[subp] 1 := sy _ (a.reverse hz hy ht)
  have near (x : Hy ℝ) (b : x - d.h.x 0 ≺[subp] 1) : NearStd 2 (d.h.x 0) x :=
    (NearStd.iff_dist q).mpr (by simp only [Real.dist_eq]; ugrow [b, mac_subp])
  refine ⟨near _ t, near _ s, by ugrow [a.small, r], ?_⟩
  have id : Ev ((2^l.k-1)*l.u =
      (l.t-d.h.x 0) - (l.u-d.h.x 0) - (l.t-2^l.k*l.u)) :=
    .of_forall (by intro; rw [sub_mul, one_mul]; abel)
  have e : Ev (|(2:ℝ)^l.k - 1| < 0.5) := by
    ugrow [id, t, s, hq, a.times, r, ht]
  exact e.mono isolated

variable {w : Hy (V 4)} {f : Fin m → Hy Chord}

/-- Spacing the copies at scale δ means tests at finer scale τ
incur no cross-copy collision, when the spacing direction separates. -/
lemma Copies.collision (h : d.Copies δ w f)
    (hw : Std 2 w) (sep : Ev (Good.Separates d.g d.h w))
    (ht : τ ≺[subp] 1) (lt : τ ≺[subp] δ)
    {i j} (ne : i ≠ j) (a b : Fin m)
    (touch : d.Touch τ ((f a).sky i) ((f b).sky j) l) :
    let g : Hy ℝ := gap d.g ((f a).sky i) ((f b).sky j) l
    a = b ∧ Ev (l.k = 0) ∧
      (l.t - (f a).x 0 ≲[subp] g) ∧ (l.u - (f b).x 0 ≲[subp] g) := by
  intro g
  obtain ⟨t, u, small, k⟩ := localize ((h.near a).active i) ((h.near b).active j)
    ((h.safe ne a b).mono lt.bound) ((h.safe ne.symm b a).mono lt.bound) ht touch
  obtain ⟨C, hc, p⟩ := local_bound
    ((((h.near a).sky i).prod t).prod (((h.near b).sky j).prod u))
    (sep.mono fun e => e i j ne) (by ustd [d.hg, hw])
  have e : Ev (|δ * (label a - label b)| ≤ C * g ∧
      |l.t - (f a).x 0| ≤ C * g ∧ |l.u - (f b).x 0| ≤ C * g) := by
    filter_upwards [p, k, h.line a, h.line b] with _ p k a' b'
    simp only [g, gap, k, Cyl.dy_zero, ← max_le_iff]
    apply p
    change (f a).x - (f b).x = _
    rw [a', b', add_sub_add_left_eq_sub, mul_sub, sub_smul]
  change g ≲[subp] τ at small
  have eq : label a = label b := sub_eq_zero.mp (by ugrow [e.left, small, hc, lt])
  exact ⟨Fin.ext (Nat.cast_injective eq), k, by ugrow [e.right, hc]⟩

end Scene

/-- Produce near copies with clearance between any pair of distinct leg labels. -/
public theorem scatter [TrailTheory] [Zoom] [Early] [Depth] [Slow]
    {p : Hy ℕ} (hp : Ev (0 < p))
    {g : Hy Met} {s : Hy Stencil} {h : Hy Chord} {ν : Hy ℝ}
    (hg : Std 2 g) (hs : Std 2 s) (hh : Std 2 h) (hn : Std 2 ν)
    (hr : ν ≲ rate S)
    (ha : Air mac g)
    (ok : Ev (Good g s h ν)) (m : ℕ) :
    ∃ f : Fin m → Hy Chord,
      Clear p (fun i j => Flight.pos g (f j).x ((f j).p i)) (fun j => (f j).x 0) ∧
      ∀ j, Ev ((f j).Valid s g) ∧ ∀ i, dist ((f j).sky i) (h.sky i) ≺[mac] 1 := by
  let d : Scene := ⟨g, s, h, ν, hg, hs, hh, hn, hr, ha, ok⟩
  have std : Std 2 (Good.Separates d.g d.h) := by ustd [d.hg, d.hh]
  obtain ⟨w, hw, sep⟩ := std.ev_exists.mp (ok.mono fun g => g.separates)
  let τ : Hy ℝ := r ^ (0.2:ℝ)
  have ht : Ev (0 < τ) ∧ τ ≺[subp] 1 := by unfold τ; ugrow [r_tick, b_small]
  have lt : τ ≺[subp] √τ := by ugrow [ht]
  obtain ⟨f, c⟩ := d.copies (δ := √τ) (by ugrow [ht]) (by ugrow [ht]) hw m
  refine ⟨f, ?_, fun a => ⟨(c.near a).valid, fun i => ((c.near a).sky i).close⟩⟩
  intro i j ne a b n t u test _ gap
  have rad := ((c.near a).active i).radius t
  obtain ⟨eq, k, g⟩ := c.collision hw sep ht.2 lt ne a b (l := ⟨n*p, t, u⟩)
    ⟨test.left, test.right, gap.trans (Budget.Bound.mul (.refl _) rad.1)⟩
  exact ⟨eq, (k.and hp).mono (fun a =>
    (mul_eq_zero.mp a.1).resolve_right (Nat.cast_ne_zero.mpr a.2.ne')), g⟩

end SmoothBranching.Stab.Pigment.Scatter

end

end OAI.MathematicalPhysics.VacuumCollapse
