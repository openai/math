module

public import OAI.MathematicalPhysics.VacuumCollapse.IVDualMachine
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection.DualLace
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBWind
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringAct
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.CovarianceAPI
public import OAI.MathematicalPhysics.VacuumCollapse.IVDualSpiral
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# A reflection principle on disks (statement)

## Geometry of the reflection disk

Reflection of spectra uses only a small central disk. This is the
entire expanding shop, a little smaller than the shrinking one.
We do need both radii and both support conditions to relate this
problem to the original one.
-/

set_option autoImplicit false
noncomputable section
open SmoothBranching

@[expose] public section

open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Cyl

inductive Side | w | e

def Side.other : Side → Side
  | .w => .e
  | .e => .w

def Side.ch : Side → Ch
  | .w => .i
  | .e => .e

abbrev Side.σ (s : Side) := s.ch.sgn

@[simp] lemma Side.other_other (s : Side) : s.other.other = s := by cases s <;> rfl

@[simp] lemma Side.σ_other (s : Side) : s.other.σ = -s.σ := by
  cases s
  · exact (neg_neg 1).symm
  · rfl

inductive Bay | small | large

def Side.here : Side → Bay
  | .w => .large
  | .e => .small

lemma radius_band : radius ∈ Icc 0.120 0.132 :=
  ⟨by norm_num [radius, rflip], by norm_num [radius, rflip]⟩

/-- Chamber where the vacuum and gauge calculation transfers. -/
def lens : Set (V 4) := {x | rad (sp x) < radius}

def Side.zone : Side → Set (V 3)
  | .w => ki
  | .e => ke 0.196

lemma lens_open : IsOpen lens :=
  isOpen_lt (continuous_rad.comp continuous_sp) continuous_const

namespace Bay

def r : Bay → ℝ
  | .small => radius
  | .large => 0.133

def rim : Bay → Set (V 3)
  | .small => ballE 0.130
  | .large => outer 0.133

def port (b : Bay) (s : Side) : Shop where
  out := match s with | .w => ball b.r | .e => univ
  inner _ := match s with | .w => ∅ | .e => b.rim
  st := ballStencil

variable (b : Bay)

lemma low : radius ≤ b.r := by
  cases b
  · exact le_rfl
  · exact radius_band.2.trans (by norm_num [r])

lemma band : b.r ∈ Icc 0.120 0.133 := by
  refine ⟨radius_band.1.trans b.low, ?_⟩
  cases b
  · exact radius_band.2.trans (by norm_num)
  · exact le_rfl

lemma pos : 0 < b.r := lt_of_lt_of_le (by norm_num) b.band.1

lemma half : b.r < 1 / 2 := b.band.2.trans_lt (by norm_num)

private lemma band' : b.r ∈ Icc 0.05 0.25 :=
  ⟨le_trans (by norm_num) b.band.1, b.band.2.trans (by norm_num)⟩

lemma rim_eq : b.rim = outer b.r := by
  cases b
  · exact ballE_eq_outer (r := 0.130) (by norm_num) (by norm_num)
  · rfl

lemma facing (s : Side) : (b.port s).BackToBack (b.port s.other) := by
  have h : (b.port .w).BackToBack (b.port .e) := by
    intro t
    change closure ∅ = univᶜ ∧ closure b.rim = (ball b.r)ᶜ
    refine ⟨by simp, ext fun _ => ?_⟩
    rw [rim_eq, mem_closure_outer b.pos b.half, mem_compl_iff, mem_ball, not_lt]
  cases s
  · exact h
  · exact h.symm

private lemma outer_stencil [PanelAPI] : outerStencil.Inward b.rim := by
  rw [rim_eq]
  exact PanelAPI.forOuter.2 b.r b.band'

lemma accepts [PanelAPI] (s : Side) : ∃ st, (b.port s).Accepts st := by
  cases s
  · exact ⟨_, PanelAPI.forBall.2 b.r b.band', fun _ => Shop.inward_empty _⟩
  · exact ⟨_, Shop.inward_univ _, fun _ => b.outer_stencil⟩

lemma good [PanelAPI] (s : Side) : (b.port s).Good := by
  cases s
  · exact ⟨PanelAPI.forBall.2 b.r b.band',
      fun _ => ⟨ballStencil, Shop.inward_empty _⟩, fun _ => empty_subset _⟩
  · exact ⟨Shop.inward_univ _, fun _ => ⟨_, b.outer_stencil⟩, fun _ => subset_univ _⟩

lemma covers (s : Side) :
    (closure (b.port s).out \ (b.port s).inner 0) ∩ cube ⊆ {x | rad x ≤ b.r} := by
  rintro x ⟨⟨hx, hn⟩, hc⟩
  apply (torRad_eq hc).ge.trans
  cases s
  · exact (mem_closure_ball b.pos b.half).mp hx
  · exact not_lt.mp fun hl => hn (show x ∈ b.rim from b.rim_eq.symm ▸ mem_outer.mpr hl)

lemma active (s : Side) : ball radius ⊆ (b.port s).out := by
  cases s
  · exact ball_mono b.low
  · exact subset_univ _

lemma relax (s : Side) (t) : (b.port s).inner t ⊆ (small.port s).inner t := by
  cases s
  · exact Subset.rfl
  · change b.rim ⊆ small.rim
    rw [rim_eq, rim_eq]
    exact outer_anti b.low

lemma not_active {s : Side} {t x} (h : x ∈ (b.port s).inner t) :
    x ∉ ball radius := fun hx =>
  (show x ∈ (b.port s.other).outᶜ from (b.facing s t).1 ▸ subset_closure h)
    (b.active s.other hx)

end Bay

lemma lens_tx (t : ℝ) (x : V 3) : tx t x ∈ lens ↔ rad x < radius := by simp [lens]

lemma lens_active {x} (hx : x ∈ lens) : sp x ∈ ball radius :=
  mem_ball.mpr ((torRad_le _).trans_lt hx)

lemma lens_cube {x} (hx : x ∈ lens) : sp x ∈ cube :=
  mem_cube_of_rad ((show rad (sp x) < radius from hx).trans Bay.small.half).le

lemma Side.manages (s : Side) : {x | rad x ≤ s.here.r} ⊆ s.zone := by
  cases s
  · exact Subset.rfl
  · change _ ⊆ ke 0.196
    rw [ke_eq (by norm_num)]
    intro x hx
    exact (show rad x ≤ radius from hx).trans (by norm_num [radius, rflip])

lemma lens_zone {x} (hx : x ∈ lens) (s : Side) : sp x ∈ s.zone :=
  s.manages ((show rad (sp x) < radius from hx).le.trans s.here.low)

lemma Side.compact (s : Side) : IsCompact s.zone := by
  cases s
  · exact isCompact_ki
  · exact isCompact_ke _

open Bay SmoothBranching.Micro Stabilization.Branching.Micro

abbrev home (s : Side) := small.port s

variable {E : Type} [NormedAddCommGroup E]

/-- Support condition of the small shop. This means vanishing
outside the disk for East; vacuous for West. -/
def Bound (s : Side) (f : Ground E) : Prop :=
  ∀ t, (home s).Safe t (f t)

lemma bound_w (f : Ground E) : Bound .w f :=
  fun _ _ hx => hx.elim

lemma Bound.relax {s : Side} {f : Ground E} (h : Bound s f) (b : Bay) (t) :
    (b.port s).Safe t (f t) := fun _ hx => h t _ (b.relax s t hx)

lemma Bound.inside {f : Ground E} (h : Bound .e f) (hc : ∀ t, Continuous (f t)) :
    Inside f := by
  intro x hx hr
  have e : EqOn (f (x 0)) 0 small.rim := fun _ h' => h _ _ h'
  refine e.closure (hc _) continuous_const ?_
  rw [rim_eq, mem_closure_outer small.pos small.half, torRad_eq hx]
  exact hr

lemma agree {s : Side} {f g : Ground E} (bf : Bound s f) (bg : Bound s g)
    (he : EqOn f.uncurry g.uncurry lens)
    {t} (cf : Continuous (f t)) (cg : Continuous (g t))
    (pf : TPer (f t)) (pg : TPer (g t)) :
    EqOn (f t) (g t) (home s).out := by
  have h : EqOn (f t) (g t) (ball radius) := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_grid_cube x
    rw [← pf x k, ← pg x k, ← uncurry_tx f, ← uncurry_tx g]
    exact he (by rw [lens_tx, ← torRad_eq hk, torRad_per]; exact mem_ball.mp hx)
  cases s
  · exact h
  intro x _
  rcases le_or_gt (torRad x) radius with hx | hx
  · exact h.closure cf cg ((mem_closure_ball small.pos small.half).mpr hx)
  · have hi : x ∈ small.rim := small.rim_eq.symm ▸ mem_outer.mpr hx
    exact (bf t x hi).trans (bg t x hi).symm

end

/-!
## Ordered reduction on a disk

Basic data for reflection, independent of any solver.
-/

@[expose] public section

open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Cyl SmoothBranching.EAlg Stabilization.Branching.EAlg

local notation "U" => Ground (Ten ℝ)

/-- Reduction data. -/
structure Loom where
  γ : ℕ
  scene : Scene
  u : U

namespace Loom

abbrev red (l : Loom) := l.scene.realMach l.γ 0 0 l.u
abbrev aux (l : Loom) (a : Aux) := l.scene.auxMach l.γ a l.u

structure Orderly (l : Loom) (s : Side) (P : ℝ) (k : ℕ) : Prop where
  one : 1 ≤ P
  shape : Shape k l.scene
  period : l.scene.Periodic P
  profile : Profile k l.u
  periodic : Function.Periodic l.u P
  ready : Ready l.γ univ l.u
  paint : l.scene.paint = Paint.basic s.σ
  no_alloc : l.scene.setup.na = 0
  locus : l.scene.setup.locus ⊆ lens

def Vacuum (l : Loom) (s : Side) : Prop :=
  l.scene.C l.u = 0 ∧ EqOn (weft s.ch l.u) 0 lens

/-- One background for two reductions. -/
def Twins (l n : Loom) : Prop :=
  EqOn (Ha.met n.u) (revMet (Ha.met l.u)) lens

lemma Orderly.lower {l : Loom} {s : Side} {P} {k j : ℕ} (h : l.Orderly s P k)
    (le : j ≤ k) : l.Orderly s P j :=
  { h with shape := h.shape.of_le (by exact_mod_cast le)
           profile := h.profile.of_le (by exact_mod_cast le) }

end Loom

/-- Equation on the open disk. -/
abbrev Clear {E : Type} [Zero E] (f : Ground E) : Prop := EqOn f.uncurry 0 lens

structure Fine {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Side) (k : ℕ) (f : Ground E) : Prop where
  profile : Profile k f
  bound : Bound s f

lemma Fine.lower {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Side} {k j : ℕ} {f : Ground E} (h : Fine s k f)
    (le : j ≤ k) : Fine s j f :=
  ⟨h.profile.of_le (by exact_mod_cast le), h.bound⟩

/-- Low background assumptions for the local Ward calculation. -/
structure Loom.Silver (l : Loom) (s : Side) (P : ℝ) : Prop extends l.Orderly s P 200 where
  good (x) : Reduced.Good (l.u.uncurry x)
  vacuum : l.Vacuum s
  shiny : l.red.Shiny P 200
  aux_shiny (a) : (l.aux a).Shiny P 200
  raw (v) : l.red.raw v = l.scene.dF l.u v
  aux_raw (a v) : (l.aux a).raw v = l.scene.aux a l.u v

end

/-!
## Physical fields on twins

Clock reversal of the physical metric and stress. All that matters
here is the identity on the open disk.
-/

@[expose] public section

open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Cyl SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.WJ Stabilization.Branching.WJ
open scoped Matrix

lemma rev_lens {x} (hx : x ∈ lens) : revT x ∈ lens :=
  show rad (sp (revT x)) < radius by rw [sp_revT]; exact hx

lemma seam_rev (s : Side) (x) : seam s.ch (revT x) = seam s.other.ch x := by
  cases s <;> simp [seam, scaleLog, Side.other, Side.ch, Ch.sgn]

namespace Loom.Twins

variable {l n : Loom} {x : V 4}

lemma symm (h : l.Twins n) : n.Twins l := by
  intro x hx
  rw [revMet, h (rev_lens hx), ← revMet, revMet_revMet]

lemma gland_rev (h : l.Twins n) (s : Side) (hx : x ∈ lens) :
    gland s.other.ch n.u x = pullMat revM *ᵥ gland s.ch l.u (revT x) := by
  apply mat_injective
  rw [mat_gland, mat_pullMat, mat_gland, seam_rev, Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg (_ • ·) (h hx)

lemma vacuum_rev [CovarianceAPI] {s : Side} {P}
    (h : l.Twins n) (hl : l.Silver s P) :
    EqOn (weft s.other.ch n.u) 0 lens := by
  intro x hx
  have e := j2_congr ((lens_open.eventually_mem hx).mono fun y hy =>
    show gland s.other.ch n.u y = pullMat (jacmat revT y) *ᵥ gland s.ch l.u (revT y) by
      rw [jac_revT]
      exact h.gland_rev s hy)
  rw [weft, e, ein_pullMat ((contDiff_revT.of_le (by decide)).contDiffAt)
    (by rw [jac_revT]; exact det_revM_ne)
    (gland_cd _ ((hl.profile.cd.of_le (by decide)).contDiffAt)) (gland_det _ (hl.good _)),
    ← weft, hl.vacuum.2 (rev_lens hx), Pi.zero_apply, Matrix.mulVec_zero]
  rfl

end Loom.Twins

end

/-!
## Einstein reflection on the small disk

We compare *primal* mode equations at one station to the
*literal dual* mode equations at a second station using a common
metric. The twist shifts by twice the log-scale change per step.
The Ward argument only requires solvability and uniqueness
properties on two auxiliary equations (`Tailored`); thus it can run
independently of all seam machinery.

`Shuttle` states this result, with all equations and all
identifications of solutions on an open disk.
-/

@[expose] public section

open Stabilization.Branching

open Set SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Return

local notation "U" => Ground (Ten ℝ)
local notation "W" => Ground (Vec ℝ)

abbrev Side.step (s : Side) (P : ℝ) := 2 * s.σ * P

section
variable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Twisted family with classical regularity and one-sided
support condition. -/
structure Yarn (s : Side) (P : ℝ) (k : ℕ)
    (S : Z ≃ₗ[ℝ] Z) (u : Z → Ground E) : Prop extends Spiral P S u where
  fine (z) : Fine s k (u z)

lemma Yarn.lower {s P k S} {u : Z → Ground E}
    (h : Yarn s P k S u) {j} (le : j ≤ k) : Yarn s P j S u :=
  ⟨h.toSpiral, fun z => (h.fine z).lower le⟩

end

/-- Auxiliary properties supplied by the spectral bounds. -/
structure Loom.Tailored (l : Loom) (s : Side) (P : ℝ) : Prop extends l.Silver s P where
  silent {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
      {S : Z ≃ₗ[ℝ] Z} (h : Grows S (-P)) (a : Aux)
      {u : Z → W} (hu : Yarn s P 40 S u)
      (V : Submodule ℝ Z) (hv : ∀ z ∈ V, S z ∈ V)
      (he : ∀ z ∈ V, Clear ((l.aux a).raw (u z))) :
    ∀ z ∈ V, Clear (u z)
  solve {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
      {S : Z ≃ₗ[ℝ] Z} (h : Grows S (-P))
      {f : Z → W} (hf : Yarn s.other P 100 S f) :
    ∃ u : Z → W, Yarn s.other P 60 S u ∧
      ∀ z, EqOn ((l.aux .c).dual.raw (u z)).uncurry (f z).uncurry lens

def Shuttle : Prop :=
  ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {S : Z ≃ₗ[ℝ] Z} {h : Z → U} {s P} {l n : Loom},
  l.Tailored s P → n.Tailored s.other P → l.Twins n →
  Grows S (-P) → Grows (turnBy (s.step P) S) (-P) →
  Yarn s P 120 S h → (∀ z, Clear (l.red.raw (h z))) →
  ∃ (v : Z → U) (a : Z → W),
    Yarn s P 40 (turnBy (s.step P) S) v ∧
    (∀ z, Clear (n.red.dual.raw (v z))) ∧
    (∀ z, Clear (v z) → Clear (h z)) ∧
    Yarn s P 2 S a ∧
    ∀ z, ThreadEq s.ch l.u n.u (h z) (v z).rev (a z)

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Reflection
