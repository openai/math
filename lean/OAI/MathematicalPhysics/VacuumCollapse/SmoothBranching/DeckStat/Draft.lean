module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Twin
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasConservation
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Setup
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Supplement
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# World draft

Work in the coordinates of one leg (`Plan` world coordinates,
time oriented outwards). The supplied geometry covers a triangle
and a margin. We want periodic effective inputs and also to move
the weld bottom in its collars. This is the geometric, pre-periodic
stage of Rg1–2. Triangle shapes are now a parameter (`sh`), so any
side can have either shape (in particular for the PRS variant).

`Model` contains the fields we manipulate: metric, scale and
brightness. The `Law` (no auxiliary stress) is to be preserved
throughout the quiet region, but not required on the whole extension.
Like the leg, we keep working on a full coordinate space, not a
manifold with boundary.

`Draft` specifies a pair of families of world models large enough
for periodic closure. It will be produced in two steps: first global
extension in space and time for each side (`Seed`); then move the
seams.

* `seed`: bridge to the cylinder is prescribed near the
  triangle's bottom disk. Extend that map through the missing
  central disk by interpolation (`Fill.fill`), and glue in
  cylinder fields via the resulting map. Then do the full
  extension by a cutoff staying in the sliced class and
  compatible with the biface scale sign. Explicit wide Minkowski
  metric and polynomial cone function in this step.
* `draft`: shift both disks in cylinder time, with a common
  cutoff. On either leg this is implemented by a coordinate
  change near the support of the cutoff (inverse function
  theorem; `Slide`). This also transports the signed root.
  The quiet equations are kept on an open margin by covariance.
  Thus as required we keep the reference geometry for all
  small offsets, before any actual-vacuum construction is done.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
set_option genSizeOf false

sb_fix_matrix

@[expose] public section
noncomputable section

namespace Closure
open SmoothBranching.Extensions

open _root_.Set _root_.Filter
open scoped Topology _root_.Matrix _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed
open Cartan Attach.Door Bichar Render.Gas

/-! ## Models -/

@[ext]
structure State where
  g : Mat 4 4
  Ω : ℝ
  f : V 3 → ℝ

abbrev Model := V 4 → State

namespace Model

variable (m : Model)

abbrev g (z : V 4) := (m z).g

abbrev Ω (z : V 4) := (m z).Ω

abbrev f (z : V 4) := (m z).f

def stress (z : V 4) := tensor (m.g z) (m.f z)

def physical (z : V 4) := (m.Ω z)⁻¹ ^ 2 • m.g z

/-- Regular states in a model or family of models. Homogeneity is
included since it's needed throughout, even away from equations. -/
structure Regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (v : E → State) (z : E) : Prop where
  cdg : ContDiffAt ℝ n (fun y => (v y).g) z
  cdo : ContDiffAt ℝ n (fun y => (v y).Ω) z
  cdf {p : V 3} : p ≠ 0 → ContDiffAt ℝ n (fun q : E × V 3 => (v q.1).f q.2) (z, p)
  sliced : Sliced (v z).g
  homo : Homo (-4) (v z).f
  zero : (v z).f 0 = 0

structure Law (z : V 4) : Prop where
  liouville {p : V 3} : p ≠ 0 → Render.Gas.liouville m.g m.f z p = 0
  einstein : m.Ω z ≠ 0 → Coord.einstein m.physical z = m.Ω z ^ 2 • m.stress z

/-- Far state with metric `G`. -/
def far (G : Mat 4 4) : State := ⟨G, -1, 0⟩

def cylinder (g : Met) (b : Glow) : Model := fun z => ⟨g z, 1, b z⟩

def quiet (P : Plan) (i : Side) : Model :=
  fun z => ⟨(P.c i).g z, (P.c i).Ω z, P.f i z⟩

/-- Pull one state. Scale is transported unchanged. -/
def send (A : Mat 4 4) (σ : ℝ) (q : State) : State :=
  let H := pull q.g A
  ⟨H, q.Ω, q.f ∘ cross H A σ⟩

def back (φ : V 4 → V 4) (σ : ℝ) : Model :=
  fun z => send (jacmat φ z) σ (m (φ z))

/-- Pointwise transfer of states (target `q`, source `p`). -/
structure Maps (A : Mat 4 4) (σ : ℝ) (p q : State) : Prop where
  transfer : Transfer q.g A σ p.g 1
  omega : p.Ω = q.Ω
  gas (ξ) : p.f ξ = q.f (cross p.g A σ ξ)

/-- Isometric match to another model at this germ. -/
structure Match (φ : V 4 → V 4) (σ : ℝ) (m' : Model) (z : V 4) : Prop where
  cd : ContDiffAt ℝ 3 φ z
  maps : ∀ᶠ y in 𝓝 z, Maps (jacmat φ y) σ (m y) (m' (φ y))

/-- Match through the bottom slice with a prescribed map `χ` there. -/
structure Plate (φ : V 4 → V 4) (σ : ℝ) (m' : Model) (χ : V 3 → V 4)
    (y : V 3) : Prop extends Match m φ σ m' (tx 0 y) where
  slice : φ ∘ tx 0 =ᶠ[𝓝 y] χ

end Model

open Model

/-! ## Static requirements -/

structure Ends (P : Plan) (sh : Side → Side) (i : Side) (m : Model) : Prop where
  /-- Far away: in particular, outside a strict fraction of the period box. -/
  plateau : ∃ G, ∀ ⦃z⦄, P.W/4 ≤ ‖sp z‖ → m z = far G
  /-- Dark on outer part of bottom. -/
  dark {y} : P.R/4 ≤ rad y → m.f (tx 0 y) = 0
  one {y} : rad y ≤ P.R → ∀ᶠ z in 𝓝 (tx 0 y), m.Ω z = 1
  /-- Only scale zeros through the final triangle time belong to the triangle. -/
  zeros {z : V 4} : z 0 ∈ Icc 0 (P.finish (sh i)) → m.Ω z = 0 → z ∈ P.K (sh i)

/-- Matching requirements near the triangle + full chamber disk. -/
structure Overlay (P : Plan) (sh : Side → Side) (i : Side) (g : Met) (b : Glow)
    (n : ℕ) (m : Model) (φ : V 4 → V 4) : Prop where
  agrees {z} : z ∈ P.K (sh i) → m =ᶠ[𝓝 z] quiet P i
  disk {y} : rad y ≤ 5*P.D → ContDiffAt ℝ n φ (tx 0 y) ∧
    Plate m φ i.sign (cylinder g b) (i.chart (P.pat 0) ∘ tx 0) y

/-- A world model at zero displacement. Here we keep a common
spacetime map near the chamber disk, to implement the shift. -/
structure Seed (P : Plan) (sh : Side → Side) (i : Side) (g : Met) (b : Glow)
    (n : ℕ) (m : Model) (φ : V 4 → V 4) : Prop
    extends Overlay P sh i g b n m φ, Ends P sh i m where
  reg (z) : Regular n m z

/-! ## Draft specification -/

/-- Requirements at one offset. -/
structure Sheet (P : Plan) (sh : Side → Side) (i : Side) (g : Met) (b : Glow)
    (n : ℕ) (m : ℝ → Model) (ℓ : ℝ) : Prop extends Ends P sh i (m ℓ) where
  reg (z) : Regular n (Function.uncurry m) (ℓ, z)
  chamber {y} : rad y ≤ 4*P.D →
    ∃ φ, Plate (m ℓ) φ i.sign (cylinder g b) (i.chart (P.pat ℓ) ∘ tx 0) y

/-- Model carries quiet geometry at a point. This property will be
required on neighborhoods. We ask for literal agreement at zero
offset, and also near the scale zeros and in the exterior. -/
structure Carries (P : Plan) (i : Side) (m : Model) (ℓ : ℝ) (z : V 4) : Prop where
  omega : m.Ω z = (P.c i).Ω z
  agrees : ℓ = 0 ∨ m.Ω z ≠ 1 ∨ P.R/3 ≤ rad (sp z) → m z = quiet P i z
  law : m.Law z

def SameLeg (P : Plan) (p f : Model) : Prop :=
  ∀ ⦃y⦄, rad y ∈ Icc P.D P.R →
    Coord.sliceData f.g 0 y = (Coord.sliceData p.g 0).flipK y ∧
    ∀ ξ, f.f (tx 0 y) ξ = p.f (tx 0 y) (-ξ)

def Rooted (P : Plan) (n : ℕ) (m : Model) (root : ℝ × V 3 × V 3 → ℝ) (ℓ : ℝ) : Prop :=
  ∀ ⦃y ξ⦄, rad y ∈ Icc (2*P.D) (P.R/3) → ξ ≠ 0 →
    ContDiffAt ℝ n root (ℓ, y, ξ) ∧ m.f (tx 0 y) ξ = root (ℓ, y, ξ) ^ 2

/-- World draft. -/
structure Draft (P : Plan) (sh : Side → Side) (g : Met) (b : Glow) (n : ℕ)
    (m : Side → ℝ → Model) (root : ℝ × V 3 × V 3 → ℝ) : Prop where
  sheet (i) : ∀ᶠ ℓ in 𝓝 0, Sheet P sh i g b n (m i) ℓ
  quiet (i) {z} : z ∈ P.K (sh i) →
    ∀ᶠ p : ℝ × V 4 in 𝓝 (0, z), Carries P i (m i p.1) p.1 p.2
  same : ∀ᶠ ℓ in 𝓝 0, SameLeg P (m .past ℓ) (m .future ℓ)
  rooted : ∀ᶠ ℓ in 𝓝 0, Rooted P n (m .past ℓ) root ℓ

/-! ## Seam offsets

No draft is needed for upright persistence, or to know that the cut
map still visits the clean zone where needed.
-/

variable {sh : Side → Side}
variable {P : Plan} {i : Side} {ℓ : ℝ} {n : ℕ} {z : V 4}
variable {g : Met} {b : Glow} {zone : Set (V 4)}

namespace Offset

lemma plus (P : Plan) (ℓ : ℝ) (y) :
    (P.pat ℓ).plus y = ℓ + (P.pat 0).plus y := by
  simp [Pattern.plus, Plan.pat]

lemma minus (P : Plan) (ℓ : ℝ) (y) :
    (P.pat ℓ).minus y = ℓ + (P.pat 0).minus y := by
  simp [Pattern.minus, Plan.pat, sub_eq_add_neg]

lemma chart (P : Plan) (i : Side) (ℓ : ℝ) (z) :
    i.chart (P.pat ℓ) z = tx ℓ 0 + i.chart (P.pat 0) z := by
  cases i
  · rw [Side.chart, Side.chart, Pattern.minusChart, Pattern.minusChart, minus, ←tx_add,
      zero_add, add_sub_assoc]
  · rw [Side.chart, Side.chart, Pattern.plusChart, Pattern.plusChart, plus, ←tx_add,
      zero_add, add_assoc]

lemma bend :
    tx ℓ 0 + z ∈ (P.pat ℓ).bend ↔ z ∈ (P.pat 0).bend := by
  simp only [Pattern.bend, Pattern.slab, mem_inter_iff, mem_ofPred_eq, Pi.add_apply,
    tx_zero, sp_add, sp_tx, zero_add, mem_Icc]
  rw [plus, minus, add_le_add_iff_left, add_le_add_iff_left]
  rfl

lemma uprightAt (m : Mat 4 4) :
    (P.pat ℓ).UprightAt m z ↔ (P.pat 0).UprightAt m z := by
  have grad_eq {f f₀ : V 3 → ℝ} (h : ∀ y, f y = ℓ + f₀ y) :
      grad (fun p => p 0 - f (sp p)) z = grad (fun p => p 0 - f₀ (sp p)) z := by
    have e : (fun p => p 0 - f (sp p)) = (fun p : V 4 => p 0 - f₀ (sp p) - ℓ) :=
      funext fun _ => by rw [h, add_comm ℓ, sub_add_eq_sub_sub]
    funext i
    rw [grad, grad, pd, pd, e, fderiv_sub_const]
  rw [Pattern.UprightAt, grad_eq (plus P ℓ), grad_eq (minus P ℓ), Pattern.UprightAt]

lemma clean (h : P.Clean n 0 g) :
    ∀ᶠ ℓ in 𝓝 0, P.Clean n ℓ g := by
  have e : ∀ᶠ ℓ : ℝ in 𝓝 0, ∀ z ∈ (P.pat 0).bend,
      (P.pat 0).UprightAt (g (tx ℓ 0 + z)) (tx ℓ 0 + z) := by
    refine h.good.compact_bend.eventually_forall_of_forall_eventually fun z hz => ?_
    have t : Tendsto (fun q => tx q.1 0 + q.2) (𝓝 (0, z)) (𝓝 z) := by
      have c : Continuous (fun q : ℝ × V 4 => tx q.1 0 + q.2) :=
        (continuous_fst.tx continuous_const).add continuous_snd
      simpa using c.tendsto (0, z)
    exact (t.eventually (h.upright.near h.good (fun _ => h.sliced)
      (fun _ hz => (h.cd hz).continuousAt) (h.good.bend_ne hz) hz.1)).mono fun _ hx => hx.2
  filter_upwards [e, continuous_abs.continuousAt.eventually
    (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 0.001))] with ℓ hu small
  have hp := P.pat_good (by simpa [Plan.pat] using h.good.large) small
  refine ⟨h.R_pos, hp, hp.of_bend (fun _ => h.sliced) ?_, h.sliced, h.cd⟩
  intro x hx
  rw [uprightAt]
  have hz : x - tx ℓ 0 ∈ (P.pat 0).bend := by
    rw [← bend (ℓ := ℓ)]
    simpa using hx
  simpa using hu _ hz

end Offset

/-- Implication under a closed guard; check neighborhoods at the guard. -/
lemma near_if {E : Type*} [TopologicalSpace E] {S : Set E} (hs : IsClosed S)
    {x : E} {p : E → Prop} (h : x ∈ S → ∀ᶠ y in 𝓝 x, p y) :
    ∀ᶠ y in 𝓝 x, y ∈ S → p y := by
  by_cases hx : x ∈ S
  · exact (h hx).mono fun _ hy _ => hy
  · exact (hs.isOpen_compl.eventually_mem hx).mono fun _ hy hy' => (hy hy').elim

lemma Offset.visits (h : P.Kit sh n zone g b) (hz : z ∈ P.K (sh i)) :
    ∀ᶠ q : ℝ × V 4 in 𝓝 (0, z), q.2 0 = 0 → rad (sp q.2) ≤ 5*P.D →
      i.chart (P.pat q.1) q.2 ∈ interior zone := by
  refine near_if (isClosed_eq ((continuous_apply _).comp continuous_snd) continuous_const)
    (fun ht => near_if (isClosed_le
      ((continuous_rad.comp continuous_sp).comp continuous_snd) continuous_const) fun hr => ?_)
  obtain ⟨y, rfl⟩ : ∃ y, tx 0 y = z := ⟨sp z, by rw [← show z 0 = 0 from ht, tx_sp]⟩
  have hy : y ∈ P.disk (sh i) := ⟨hz, by simpa using hr⟩
  have c : Continuous (fun q : ℝ × V 4 => i.chart (P.pat q.1) q.2) := by
    rw [funext (fun _ => Offset.chart ..)]
    exact (continuous_fst.tx continuous_const).add
      ((i.cd_chart h.good).continuous.comp continuous_snd)
  apply (c.tendsto _).eventually
  apply isOpen_interior.eventually_mem
  have eq := (h.works i).slice hy |>.eq_of_nhds
  change (i.chart (P.pat 0) ∘ tx 0) y ∈ interior zone
  rw [←eq]
  exact ((h.works i).match_disk hy).self_of_nhds.1

/-! ## Transfer operations -/

variable {σ τ : ℝ} {A B G H : Mat 4 4} {φ ψ : V 4 → V 4}
variable {p q : State} {m m' : Model}

/-- A linear map into a given metric is suitable with this orientation. -/
abbrev Lift (G A : Mat 4 4) (σ : ℝ) := Transfer G A σ (pull G A) 1

namespace Lift

lemma of_transfer (h : Transfer G A σ H 1) : Lift G A σ := by
  unfold Lift
  rwa [h.eqn, one_smul]

lemma mul (h : Lift G A σ) (h' : Lift (pull G A) B τ) : Lift G (A * B) (σ * τ) :=
  of_transfer (by simpa using h.trans h')

lemma one (h : Sliced G) : Lift G 1 1 := by
  rw [Lift, pull_one]
  exact ⟨h, h, one_pos, by rw [pull_one, one_smul], by simp, fun _ => by simp⟩

lemma eventually {X : Type*} {l : Filter X} {g a : X → Mat 4 4} (h : Lift G A σ)
    (hg : Tendsto g l (𝓝 G)) (ha : Tendsto a l (𝓝 A))
    (hs : ∀ᶠ x in l, Sliced (g x)) :
    ∀ᶠ x in l, Lift (g x) (a x) σ := by
  have flow {H : Mat 4 4} (h : Sliced H) :
      (Cone.ofSlice H).causal (sliceFlow H) ∧ sliceFlow H ≠ 0 := by
    refine ⟨h.causal_iff.mpr ?_, fun e => ?_⟩
    · rw [h.sliceFlow_sq, h.sliceFlow_zero]
      exact ⟨(inv_neg''.mpr h.inv_neg).le, zero_le_one⟩
    · simpa [e] using h.sliceFlow_zero
  have t := hg.pull ha
  have hh := t.eventually_sliced h.chart (hs.mono fun _ h => h.isSymm.pull _)
  have pos := h.orient_pos (flow h.chart).1 (flow h.chart).2
  have tv := ha.matrix_mulVec (t.sliceFlow h.chart)
  have hp := ((tendsto_pi_nhds.mp tv 0).const_mul σ).eventually (lt_mem_nhds pos)
  filter_upwards [hs, hh, hp] with x hg hh hpos
  exact .of_causal hg hh one_pos (one_smul _ _).symm h.sign (flow hh).1 (flow hh).2 hpos.le

end Lift

namespace Model

lemma send_one (p : State) : send 1 1 p = p := by
  unfold send
  rw [pull_one]
  refine State.ext rfl rfl (funext fun ξ => ?_)
  change p.f (cross _ _ _ ξ) = _
  simp [cross]

lemma back_eq (m : Model) (e : φ =ᶠ[𝓝 z] id) : m.back φ 1 z = m z := by
  rw [back, e.eq_of_nhds, e.jacmat_eq, jacmat_id, send_one, id]

namespace Maps

variable (h : Maps A σ p q)
include h

lemma metric : p.g = pull q.g A := by rw [h.transfer.eqn, one_smul]

lemma eq : p = send A σ q := by
  refine State.ext h.metric h.omega (funext fun ξ => ?_)
  rw [h.gas, h.metric]
  rfl

omit h in
lemma of_lift (h : Lift q.g A σ) : Maps A σ (send A σ q) q :=
  ⟨h, rfl, fun _ => rfl⟩

omit h in
lemma one (hs : Sliced p.g) : Maps 1 1 p p := by
  simpa only [send_one] using (of_lift (Lift.one hs))

lemma symm : Maps A⁻¹ σ q p :=
  ⟨by simpa using h.transfer.symm, h.omega.symm, fun ξ => by rw [h.gas, h.transfer.cross_right]⟩

lemma comp {r : State} (h' : Maps B τ r p) : Maps (A * B) (σ * τ) r q :=
  ⟨by simpa using h.transfer.trans h'.transfer, h'.omega.trans h.omega,
   fun _ => by rw [h'.gas, h.gas, h'.transfer.cross_trans]⟩

end Maps

namespace Match

variable (h : Match m φ σ m' z)
include h

lemma here : Maps (jacmat φ z) σ (m z) (m' (φ z)) := h.maps.self_of_nhds

lemma eq : m =ᶠ[𝓝 z] m'.back φ σ := h.maps.mono fun _ h => h.eq

lemma eventually : ∀ᶠ y in 𝓝 z, Match m φ σ m' y := by
  filter_upwards [h.cd.eventually (by decide), h.maps.eventually_nhds] with _ h e using ⟨h, e⟩

lemma enters : Enters m'.g φ σ m.g z :=
  ⟨h.cd.of_le (by decide), h.maps.mono fun _ h => h.transfer⟩

omit h in
lemma of_lift (hc : ContDiffAt ℝ 3 φ z)
    (hl : ∀ᶠ y in 𝓝 z, Lift (m.g (φ y)) (jacmat φ y) σ) :
    Match (m.back φ σ) φ σ m z :=
  ⟨hc, hl.mono fun _ => Maps.of_lift⟩

lemma congr {m₁ m₁' : Model} {ψ : V 4 → V 4} (e : m₁ =ᶠ[𝓝 z] m)
    (e' : m₁' =ᶠ[𝓝 (φ z)] m') (ef : ψ =ᶠ[𝓝 z] φ) :
    Match m₁ ψ σ m₁' z := by
  refine ⟨h.cd.congr_of_eventuallyEq ef, ?_⟩
  filter_upwards [h.maps, e, h.cd.continuousAt.eventually e', ef.eventuallyEq_nhds] with y h e e' ef
  rwa [e, ef.jacmat_eq, ef.eq_of_nhds, e']

lemma congr_left {m₁ : Model} (e : m₁ =ᶠ[𝓝 z] m) : Match m₁ φ σ m' z :=
  h.congr e .rfl .rfl

omit h in
lemma comp {m₁ : Model} (h : Match m φ σ m' (ψ z)) (h' : Match m₁ ψ τ m z) :
    Match m₁ (φ ∘ ψ) (σ * τ) m' z := by
  refine ⟨h.cd.comp z h'.cd, ?_⟩
  filter_upwards [h'.eventually, h'.cd.continuousAt.eventually h.eventually] with y h' h
  rw [jacmat_comp h.enters.diff h'.enters.diff]
  exact h.here.comp h'.here

lemma phys : m.physical =ᶠ[𝓝 z] Coord.pullback φ m'.physical := by
  filter_upwards [h.maps] with y h
  rw [physical, g, Ω, Coord.pullback, physical, h.omega, h.metric, smul_pull]

lemma gas_eq (p) : m.f z p = m'.f (φ z) (cross (m.g z) (jacmat φ z) σ p) :=
  h.here.gas p

end Match

/-! ## Regularity -/

/-- Variant with explicit center equation (for nested products). -/
lemma Extensions.ContDiffAt.sb_chain {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : ℕ∞ω} {f : E → F} {g : F → G} {y} (x) (hg : ContDiffAt ℝ n g y)
    (hf : ContDiffAt ℝ n f x) (e : f x = y := by rfl) :
    ContDiffAt ℝ n (g ∘ f) x :=
  .comp x (e.symm ▸ hg) hf

namespace Regular
open Model.Extensions

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {v v' : E → State} {x : E} {y : F}

variable (h : Regular n v x)
include h

lemma of_le {k} (hk : k ≤ n) : Regular k v x :=
  have hk' : (k : ℕ∞ω) ≤ n := by exact_mod_cast hk
  ⟨h.cdg.of_le hk', h.cdo.of_le hk', fun hp => (h.cdf hp).of_le hk', h.sliced, h.homo, h.zero⟩

omit h in
lemma comp {φ : F → E} (h : Regular n v (φ y)) (hc : ContDiffAt ℝ n φ y) :
    Regular n (v ∘ φ) y :=
  ⟨h.cdg.comp y hc, h.cdo.comp y hc, fun {p} hp =>
    (h.cdf hp).sb_chain (y, p) ((hc.sb_chain (y, p) contDiffAt_fst).prodMk contDiffAt_snd),
    h.sliced, h.homo, h.zero⟩

lemma congr (e : v' =ᶠ[𝓝 x] v) : Regular n v' x where
  cdg := h.cdg.congr_of_eventuallyEq (e.fun_comp _)
  cdo := h.cdo.congr_of_eventuallyEq (e.fun_comp _)
  cdf {p} hp := (h.cdf hp).congr_of_eventuallyEq (((continuous_fst.tendsto (x, p)).eventually
    (show ∀ᶠ y in 𝓝 x, v' y = v y from e)).mono fun q eq => congrArg (fun z => z.f q.2) eq)
  sliced := by rw [e.eq_of_nhds]; exact h.sliced
  homo := by rw [e.eq_of_nhds]; exact h.homo
  zero := by rw [e.eq_of_nhds]; exact h.zero

lemma cd_stress : ContDiffAt ℝ n (fun y => tensor (v y).g (v y).f) x :=
  cd_tensor (B := fun y => (v y).f) h.cdg h.sliced (fun _ => h.cdf)
    (WithTop.coe_le_coe.mpr le_top)

lemma right {p : V 3} (hp : p ≠ 0) : ContDiffAt ℝ n (v x).f p :=
  (h.cdf hp).sb_chain p ((contDiffAt_const (c := x)).prodMk contDiffAt_id)

lemma send {a : E → Mat 4 4} (ha : ContDiffAt ℝ n a x)
    (hl : Lift (v x).g (a x) σ) :
    Regular n (fun y => send (a y) σ (v y)) x where
  cdg := h.cdg.pull ha
  cdo := h.cdo
  cdf {p} hp := by
    have hc := cd_cross ((h.cdg.pull ha).sb_chain (x, p) contDiffAt_fst)
      (ha.sb_chain (x, p) contDiffAt_fst) (contDiffAt_const (c := σ)) contDiffAt_snd
      hl.chart hl.det hp
    exact (h.cdf (hl.cross_ne hp)).sb_chain _ (contDiffAt_fst.prodMk hc)
  sliced := hl.chart
  homo := hl.homo h.homo
  zero := by change (v x).f (cross _ _ _ _) = 0; rw [cross_zero]; exact h.zero

end Regular

namespace Regular

lemma fixed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : E → Model} {x : E} (h : Regular n (Function.uncurry s) (x, z)) :
    Regular n (s x) z :=
  h.comp (φ := Prod.mk x) (contDiffAt_const.prodMk contDiffAt_id)

lemma back (h : Regular n m (φ z)) (hc : ContDiffAt ℝ (n+1) φ z)
    (hl : Lift (m.g (φ z)) (jacmat φ z) σ) :
    Regular n (m.back φ σ) z :=
  (h.comp (hc.of_le le_self_add)).send (hc.jacmat le_rfl) hl

lemma tensor_pull (h : Regular n m z) (hm : Maps A σ p (m z)) :
    pull (m.stress z) A = tensor p.g p.f := by
  have e := hm.transfer.tensor_cross (fun _ hp => (h.right hp).continuousAt) h.homo
  rw [stress, e, inv_one, one_smul, ←funext hm.gas]

lemma metric (h : ∀ᶠ y in 𝓝 z, Regular n m y) :
    Coord.IsMetricAt n m.g z :=
  ⟨h.self_of_nhds.cdg, h.mono (fun _ h => h.sliced.isSymm), h.self_of_nhds.sliced.det_ne⟩

lemma phys_sliced (h : Regular n m z) (ho : m.Ω z ≠ 0) : Sliced (m.physical z) :=
  h.sliced.smul (sq_pos_of_ne_zero (inv_ne_zero ho))

lemma phys_metric (h : ∀ᶠ y in 𝓝 z, Regular n m y) (ho : m.Ω z ≠ 0) :
    Coord.IsMetricAt n m.physical z :=
  have r := h.self_of_nhds
  ⟨((r.cdo.inv ho).pow 2).smul r.cdg, h.mono (fun _ h => h.sliced.isSymm.smul _),
    (r.phys_sliced ho).det_ne⟩

end Regular

/-! ## Equations -/

namespace Match

variable (h : Match m φ σ m' z)
include h

lemma regular (hr : Regular n m' (φ z)) (hc : ContDiffAt ℝ (n+1) φ z) :
    Regular n m z :=
  (hr.back hc (Lift.of_transfer h.here.transfer)).congr h.eq

lemma regular₂ (hr : Regular 2 m' (φ z)) : Regular 2 m z :=
  h.regular hr (by exact_mod_cast h.cd)

lemma transferAt (hr : ∀ᶠ y in 𝓝 (φ z), Regular 2 m' y) :
    TransferAt m'.g φ σ m.g (fun _ => 1) z :=
  ⟨h.cd.of_le (by decide), differentiableAt_const _,
    hr.self_of_nhds.cdg.of_le (by decide), (h.regular₂ hr.self_of_nhds).cdg.of_le (by decide),
    hr.mono (fun _ h => h.sliced), h.maps.mono fun _ h => h.transfer⟩

lemma liouville_iff (hr : ∀ᶠ y in 𝓝 (φ z), Regular 2 m' y) :
    (∀ p, p ≠ 0 → liouville m.g m.f z p = 0) ↔
    (∀ q, q ≠ 0 → liouville m'.g m'.f (φ z) q = 0) :=
  (h.transferAt hr).iff_zero (fun _ hp => (hr.self_of_nhds.cdf hp).differentiableAt
    (by decide)) (h.maps.mono fun _ h _ _ => h.gas _)

/-- Pulling a model preserves the quiet equations. -/
lemma law [CurvatureAPI] (hn : 2 ≤ n) (hr : ∀ᶠ y in 𝓝 (φ z), Regular n m' y)
    (hl : m'.Law (φ z)) : m.Law z where
  liouville hp := (h.liouville_iff (hr.mono fun _ h => h.of_le hn)).mpr (fun _ => hl.liouville) _ hp
  einstein ho := by
    have eq : m.Ω z = m'.Ω (φ z) := h.here.omega
    rw [eq] at ho ⊢
    rw [Coord.einstein_congr h.phys, einstein_pullback
      ((Regular.phys_metric hr ho).of_le (by exact_mod_cast hn)) h.cd h.enters.det,
      Coord.pullback, hl.einstein ho, smul_pull, hr.self_of_nhds.tensor_pull h.here]
    rfl

end Match

lemma Match.id (hs : ∀ᶠ y in 𝓝 z, Sliced (m.g y)) : Match m id 1 m z :=
  ⟨contDiffAt_id, hs.mono fun _ h => by rw [jacmat_id]; exact Maps.one h⟩

lemma phys_eq (e : ∀ᶠ y in 𝓝 z, m.Ω y = 1) : m.physical =ᶠ[𝓝 z] m.g :=
  e.mono fun _ h => by rw [physical, h, inv_one, one_pow, one_smul]

/-! ## Plates -/

variable {χ : V 3 → V 4} {m₁ : Model} {y : V 3}

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Agrees.cross_eq {G g' : Met} (h : Agrees G φ ψ σ τ g g' y) (p) :
    cross (g (tx 0 y)) (jacmat φ (tx 0 y)) σ p =
    cross (g' (tx 0 y)) (jacmat ψ (tx 0 y)) τ ((τ * σ) • p) := by
  have e := h.transfer.cross_trans (jacmat ψ (tx 0 y)) τ p
  rw [h.sliceJac.cross h.transfer.det, h.mul_bridge, ←mul_assoc, h.right.transfer.sign, one_mul] at e
  simpa using e.symm

namespace Plate

lemma eventually (h : Plate m φ σ m' χ y) : ∀ᶠ x in 𝓝 y, Plate m φ σ m' χ x := by
  filter_upwards [((continuous_const.tx continuous_id).tendsto y).eventually h.toMatch.eventually,
    h.slice.eventuallyEq_nhds] with _ h e using ⟨h, e⟩

lemma congr_left (h : Plate m φ σ m' χ y) (e : m₁ =ᶠ[𝓝 (tx 0 y)] m) :
    Plate m₁ φ σ m' χ y :=
  ⟨h.toMatch.congr_left e, h.slice⟩

variable (h : Plate m φ σ m' χ y) (h' : Plate m₁ ψ τ m' χ y)
include h h'

lemma agrees : Agrees m'.g φ ψ σ τ m.g m₁.g y :=
  ⟨h.enters, h'.enters, h.slice.trans h'.slice.symm⟩

lemma gas_eq (p) : m.f (tx 0 y) p = m₁.f (tx 0 y) ((τ * σ) • p) := by
  rw [h.toMatch.gas_eq, h'.toMatch.gas_eq, (h.agrees h').cross_eq, (h.agrees h').eq]

/-- Flip relation across a common seam. -/
lemma flip [SecondAPI] (hm : Coord.IsMetricAt 1 m'.g (φ (tx 0 y))) (hs : τ = -σ) :
    Coord.sliceData m.g 0 y = (Coord.sliceData m₁.g 0).flipK y ∧
    ∀ ξ, m.f (tx 0 y) ξ = m₁.f (tx 0 y) (-ξ) :=
  ⟨(h.agrees h').flip hm hs, fun ξ => by rw [h.gas_eq h', hs, neg_mul, h.here.transfer.sign,
    neg_one_smul]⟩

end Plate

/-! ## Quiet models -/

lemma cylinder_regular (hu : Plan.Under n zone g b) (hz : z ≠ 0) :
    Regular n (cylinder g b) z :=
  ⟨hu.cd hz, contDiffAt_const, (hu.radiant hz).cd, hu.sliced hz,
    (hu.radiant hz).homo, (hu.radiant hz).zero⟩

lemma quiet_law (h : P.Kit sh n zone g b) (hz : z ∈ P.K (sh i)) :
    ∀ᶠ y in 𝓝 z, Regular n (quiet P i) y ∧ (quiet P i).Law y :=
  ((h.works i).effective hz).mono fun _ ⟨hc, hg, he⟩ =>
    ⟨⟨hc.cd_g, hc.cd_Ω, hg.cd, hc.sliced.self_of_nhds, hg.homo, hg.zero⟩, hg.liouville, he⟩

lemma quiet_plate (h : P.Kit sh n zone g b) (hn : 3 ≤ n) (hy : y ∈ P.disk (sh i)) :
    Plate (quiet P i) (P.χ i) i.sign (cylinder g b) (i.chart (P.pat 0) ∘ tx 0) y := by
  have e := (h.works i).match_disk hy
  refine ⟨⟨e.self_of_nhds.2.1.of_le (by exact_mod_cast hn), ?_⟩, (h.works i).slice hy⟩
  have hyr : rad y ≤ P.R := hy.2.trans (by linarith only [h.D_pos, h.D_lt])
  filter_upwards [e, (h.works i).one hy.1 hyr] with x ⟨_, _, ht, hf⟩ ho using ⟨ht, ho, hf⟩

lemma data_quiet [SecondAPI] (e : m =ᶠ[𝓝 (tx 0 y)] quiet P i)
    (ho : ∀ᶠ z in 𝓝 (tx 0 y), m.Ω z = 1) :
    Coord.sliceData m.g 0 y = P.data i y :=
  Coord.sliceData_congr ((phys_eq ho).symm.trans
    (e.fun_comp (fun p => p.Ω⁻¹ ^ 2 • p.g)))

end Model

/-! ## Extension tools -/

lemma mask {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} {Q : E → Prop} (hK : IsCompact K) (hQ : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, Q y) :
    ∃ w : E → ℝ, ContDiff ℝ ∞ w ∧ (∀ x, w x ∈ Icc 0 1) ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, w y = 1) ∧
      IsCompact (tsupport w) ∧ ∀ x ∈ tsupport w, Q x := by
  obtain ⟨L, hL, hKL, -⟩ := exists_compact_between hK isOpen_univ (subset_univ _)
  obtain ⟨w, cd, range, one, supp⟩ := Quiet.cutoff (P := fun x => Q x ∧ x ∈ L) hK
    fun x hx => (hQ x hx).and (mem_interior_iff_mem_nhds.mp (hKL hx))
  have h x (hx : x ∈ tsupport w) :=
    (supp x).resolve_right (fun h => notMem_tsupport_iff_eventuallyEq.mpr h hx)
  exact ⟨w, cd, range, one, hL.of_isClosed_subset (isClosed_tsupport _) (fun x hx => (h x hx).2),
    fun x hx => (h x hx).1⟩

lemma finite_order : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top

/-- Paste two germs along closed sets. -/
lemma paste {X Y : Type*} [TopologicalSpace X] [NormalSpace X] {s t : Set X} {f g : X → Y}
    (hs : IsClosed s) (ht : IsClosed t) (h : ∀ x ∈ s ∩ t, f =ᶠ[𝓝 x] g) :
    ∃ u, (∀ x ∈ s, u =ᶠ[𝓝 x] f) ∧ ∀ x ∈ t, u =ᶠ[𝓝 x] g := by
  classical
  have incl : s ⊆ tᶜ ∪ interior {x | f x = g x} := by
    intro x hx
    by_cases xt : x ∈ t
    · exact .inr (mem_interior_iff_mem_nhds.mpr (h x ⟨hx, xt⟩))
    · exact .inl xt
  obtain ⟨v, hv, sv, vc⟩ := normal_exists_closure_subset hs (ht.isOpen_compl.union
    isOpen_interior) incl
  refine ⟨fun x => if x ∈ v then f x else g x,
    fun x hx => (hv.eventually_mem (sv hx)).mono fun _ h => ite_eq_left h, fun x hx => ?_⟩
  by_cases xv : x ∈ closure v
  · have e := (vc xv).resolve_left (by simpa)
    exact (isOpen_interior.eventually_mem e).mono fun y hy => by
      by_cases h : y ∈ v
      · have e := interior_subset hy
        exact (ite_eq_left h).trans e
      · exact ite_eq_right h
  · exact (isClosed_closure.isOpen_compl.eventually_mem xv).mono fun _ hy =>
      ite_eq_right fun h => hy (subset_closure h)

section Mix
variable {E F : Type*}

def mix [AddCommGroup E] [Module ℝ E] (a : ℝ) (x y : E) := (1-a) • x + a • y

lemma mix_eq [AddCommGroup E] [Module ℝ E] (a : ℝ) (x y : E) :
    mix a x y = x + a • (y-x) := by
  rw [mix, sub_smul, one_smul, smul_sub]
  abel

lemma mix_zero [AddCommGroup E] [Module ℝ E] (x y : E) : mix 0 x y = x := by simp [mix]

lemma mix_one [AddCommGroup E] [Module ℝ E] (x y : E) : mix 1 x y = y := by simp [mix]

lemma mix_pos {a x y : ℝ} (ha : a ∈ Icc 0 1) (hx : 0 < x) (hy : 0 < y) :
    0 < mix a x y :=
  (convex_Ioi (0:ℝ)) hx hy (sub_nonneg.mpr ha.2) ha.1 (sub_add_cancel _ _)

lemma mix_neg {a x y : ℝ} (ha : a ∈ Icc 0 1) (hx : x < 0) (hy : y < 0) :
    mix a x y < 0 :=
  (convex_Iio (0:ℝ)) hx hy (sub_nonneg.mpr ha.2) ha.1 (sub_add_cancel _ _)

lemma mix_cd [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {a : E → ℝ} {f g : E → F} {x} {k : ℕ∞ω}
    (ha : ContDiffAt ℝ k a x) (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y => mix (a y) (f y) (g y)) x :=
  ((contDiffAt_const.sub ha).smul hf).add (ha.smul hg)

lemma mix_jac {a : V 4 → ℝ} (ha : DifferentiableAt ℝ a z)
    (hf : DifferentiableAt ℝ φ z) (hg : DifferentiableAt ℝ ψ z) (e : ψ z = φ z) :
    jacmat (fun y => mix (a y) (φ y) (ψ y)) z =
      mix (a z) (jacmat φ z) (jacmat ψ z) := by
  simp only [mix_eq]
  refine Matrix.ext_of_mulVec_single fun i => ?_
  rw [jacmat_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
    jacmat_mulVec, jacmat_mulVec, fderiv_fun_add hf (ha.fun_smul (hg.fun_sub hf)),
    fderiv_fun_smul ha (hg.fun_sub hf), fderiv_fun_sub hg hf]
  simp [e]

end Mix

/-! ## Filling the chamber disk

In the future shape almost all of this is given. To pass through the
missing part (inside the future horizon), we can extend the map
into the cylinder. On the bottom its value is prescribed; one
can interpolate two extensions since the Jacobians there are
compatible. Along this map we will fill in the fields too.
-/

namespace Fill

variable {a : ℝ} {y : V 3}

lemma mix_shape (ha : a ∈ Icc 0 1) (h : SliceJac A (1 : Mat 3 3)) (hp : 0 < A 0 0)
    (hg : Sliced G) : Lift G (mix a 1 A) 1 := by
  have s : SliceJac (mix a 1 A) (1 : Mat 3 3) := by
    rw [SliceJac, mix, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, h,
      Matrix.mul_one, Matrix.one_mul, ←add_smul, sub_add_cancel, one_smul]
  have p : 0 < mix a 1 A 0 0 :=
    mix_pos ha (show 0 < (1 : Mat 4 4) 0 0 by simp) hp
  exact s.transfer hg (by rw [s.det, Matrix.det_one, mul_one]; exact p.ne') (by simp)
    (by rw [one_mul]; exact p)

lemma mix_lift {g₁ g₂ : Met} (ha : a ∈ Icc 0 1)
    (h : Agrees g φ ψ σ σ g₁ g₂ y) :
    Lift (g (ψ (tx 0 y))) (mix a (jacmat ψ (tx 0 y)) (jacmat φ (tx 0 y))) σ := by
  have p := h.sliceJac.oriented h.transfer
  rw [h.right.transfer.sign, one_mul] at p
  have h' := Lift.of_transfer h.right.transfer
  have t := h'.mul (mix_shape ha h.sliceJac p h'.chart)
  rwa [mul_one, mix, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_one, h.mul_bridge] at t

/-- Suitable through a bottom point. -/
structure Good (P : Plan) (i : Side) (g : Met) (k : ℕ) (φ : V 4 → V 4) (y : V 3) : Prop where
  cd : ContDiffAt ℝ k φ (tx 0 y)
  slice : φ ∘ tx 0 =ᶠ[𝓝 y] i.chart (P.pat 0) ∘ tx 0
  lift : Lift (g (φ (tx 0 y))) (jacmat φ (tx 0 y)) i.sign

variable (h : P.Kit sh n zone g b) (hu : Plan.Under n zone g b) (hn : 3 ≤ n)
include h hu hn

/-- Produce a map suitable through the whole bottom,
agreeing near the disk that's given. -/
lemma fill (i : Side) :
    ∃ φ, (∀ y, Good P i g n φ y) ∧
      ∀ y ∈ P.disk (sh i), φ =ᶠ[𝓝 (tx 0 y)] P.χ i := by
  let χ := P.χ i
  let ψ := i.chart (P.pat 0)
  have c := h.clean hu
  have ce := c.chart_enters i
  have cd : ContDiff ℝ n ψ := (i.cd_chart h.good).of_le finite_order
  have good : ∀ y ∈ P.disk (sh i), ∀ᶠ x in 𝓝 y,
      Agrees g χ ψ i.sign i.sign (P.c i).g (i.metric (P.pat 0) g) x ∧
      ContDiffAt ℝ n χ (tx 0 x) := by
    intro y hy
    exact (Agrees.eventually ⟨(h.works i).enters (by omega) hy, ce y, (h.works i).slice hy⟩).and
      (((continuous_const.tx continuous_id).tendsto y).eventually
        (((h.works i).match_disk hy).mono fun _ hx => hx.2.1))
  obtain ⟨w, wcd, range, one, _, supp⟩ := mask (P.compact_disk (sh i)) good
  let φ (z : V 4) := mix (w (sp z)) (ψ z) (χ z)
  have t (y : V 3) : Tendsto sp (𝓝 (tx 0 y)) (𝓝 y) := by simpa using continuous_sp.tendsto (tx 0 y)
  refine ⟨φ, ?_, fun y hy =>
    ((t y).eventually (one y hy)).mono fun z hz => by simp only [φ, hz, mix_one, χ]⟩
  intro y
  by_cases hy : y ∈ tsupport w
  · obtain ⟨ag, hc⟩ := supp y hy
    have e : φ ∘ tx 0 =ᶠ[𝓝 y] ψ ∘ tx 0 :=
      ag.slice.mono fun x hx => by
        change χ (tx 0 x) = _ at hx
        simp only [Function.comp_apply, φ, mix_eq, hx, sub_self, smul_zero, add_zero]
    have a : ContDiffAt ℝ n (fun z => w (sp z)) (tx 0 y) :=
      (wcd.of_le finite_order).contDiffAt.comp _ contDiffAt_id.sp
    refine ⟨mix_cd a cd.contDiffAt hc, e, ?_⟩
    have j := mix_jac (a.differentiableAt (by exact_mod_cast (show n ≠ 0 by omega)))
      ag.right.diff ag.left.diff ag.eq
    rw [show φ (tx 0 y) = _ from e.eq_of_nhds, j]
    exact mix_lift (range _) ag
  · have e : φ =ᶠ[𝓝 (tx 0 y)] ψ := by
      filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hy).comp_tendsto (t y)] with z hz
      simp only [φ, show w (sp z) = 0 from hz, mix_zero]
    exact ⟨cd.contDiffAt.congr_of_eventuallyEq e,
      e.comp_tendsto ((continuous_const.tx continuous_id).tendsto y),
      by rw [e.eq_of_nhds, e.jacmat_eq]; exact Lift.of_transfer (ce y).transfer⟩

lemma liftDisk (hy : Good P i g n φ y) {k} (hk : k + 1 ≤ n) :
    Plate ((cylinder g b).back φ i.sign) φ i.sign (cylinder g b)
      (i.chart (P.pat 0) ∘ tx 0) y ∧
    ∀ᶠ z in 𝓝 (tx 0 y), Regular k ((cylinder g b).back φ i.sign) z := by
  have ne : φ (tx 0 y) ≠ 0 := (show φ (tx 0 y) = _ from hy.slice.eq_of_nhds).trans_ne
    (i.chart_ne h.good y)
  have c := hy.cd.continuousAt
  have jc := (hy.cd.of_le (by exact_mod_cast hn : (3:ℕ∞ω) ≤ n)).jacmat
    (by decide : (1:ℕ∞ω)+1 ≤ 3)
  have t := hy.lift.eventually ((hu.cd ne).continuousAt.tendsto.comp c) jc.continuousAt
    ((c.eventually_ne ne).mono fun _ => hu.sliced)
  refine ⟨⟨Match.of_lift (hy.cd.of_le (by exact_mod_cast hn)) t, hy.slice⟩, ?_⟩
  filter_upwards [hy.cd.eventually (by simp), t, c.eventually_ne ne] with z hc ht hne
  exact ((cylinder_regular hu hne).of_le (by omega)).back (hc.of_le (by exact_mod_cast hk)) ht

end Fill

def bottom (r : ℝ) : Set (V 4) := tx 0 '' {y | rad y ≤ r}

def patch (P : Plan) (i : Side) := P.K i ∪ bottom (5*P.D)

lemma compact_bottom (r) : IsCompact (bottom r) :=
  (isCompact_rad_le r).image (continuous_const.tx continuous_id)

lemma compact_patch (P : Plan) (i : Side) : IsCompact (patch P i) :=
  (P.compact_K i).union (compact_bottom _)

namespace Overlay

lemma congr (h : Overlay P sh i g b n m φ)
    (e : ∀ z ∈ patch P (sh i), m' =ᶠ[𝓝 z] m) :
    Overlay P sh i g b n m' φ where
  agrees hz := (e _ (.inl hz)).trans (h.agrees hz)
  disk hy := ⟨(h.disk hy).1, (h.disk hy).2.congr_left (e _ (.inr ⟨_, hy, rfl⟩))⟩

lemma exists_patch (h : P.Kit sh n zone g b) (hu : Plan.Under n zone g b) (hn : 3 ≤ n)
    (i : Side) {k} (hk : k + 1 ≤ n) :
    ∃ m φ, Overlay P sh i g b k m φ ∧ ∀ z ∈ patch P (sh i), ∀ᶠ x in 𝓝 z, Regular k m x := by
  obtain ⟨φ, good, eq⟩ := Fill.fill h hu hn i
  have e : ∀ z ∈ P.K (sh i) ∩ bottom (5*P.D),
      quiet P i =ᶠ[𝓝 z] (cylinder g b).back φ i.sign := by
    rintro _ ⟨hz, y, hy, rfl⟩
    have yd : y ∈ P.disk (sh i) := ⟨hz, hy⟩
    exact ((quiet_plate h hn yd).toMatch.congr .rfl .rfl (eq y yd)).eq
  obtain ⟨m, left, right⟩ := paste (P.compact_K (sh i)).isClosed (compact_bottom _).isClosed e
  have lift y := Fill.liftDisk h hu hn (good y) hk
  have kn : k ≤ n := by omega
  refine ⟨m, φ, ⟨fun hz => left _ hz, fun {y} hy =>
    ⟨(good y).cd.of_le (by exact_mod_cast kn), (lift y).1.congr_left (right _ ⟨_, hy, rfl⟩)⟩⟩, ?_⟩
  rintro z (hz | ⟨y, hy, rfl⟩)
  · filter_upwards [quiet_law h hz, (left z hz).eventuallyEq_nhds] with _ h e
    exact (h.1.of_le kn).congr e
  · filter_upwards [(lift y).2, (right _ ⟨_, hy, rfl⟩).eventuallyEq_nhds] with _ h e
    exact h.congr e

variable {k : ℕ} {y : V 3} (h : Overlay P sh i g b k m φ)
include h

lemma disk_one (hy : rad y ≤ 5*P.D) : ∀ᶠ z in 𝓝 (tx 0 y), m.Ω z = 1 :=
  (h.disk hy).2.maps.mono fun _ h => h.omega

lemma one (r : P.Kit sh n zone g b) (hy : rad y ≤ P.R) :
    ∀ᶠ z in 𝓝 (tx 0 y), m.Ω z = 1 := by
  by_cases hd : rad y ≤ 5*P.D
  · exact h.disk_one hd
  · have hz : tx 0 y ∈ P.K (sh i) := Plan.tx_mem_K.mpr
      ⟨hy.trans (by linarith only [r.R_pos]), fun _ => by linarith only [r.a_lt, r.D_pos, hd]⟩
    filter_upwards [h.agrees hz, (r.works i).one hz hy] with z e ho
    rw [Model.Ω, e]
    exact ho

end Overlay

/-! ## Scale sign

Off the patch there should be no scale zeros in the core time interval.
We keep to the inside/outside signs of the triangle face. -/

def front (P : Plan) (z : V 4) := 10*P.R - z 0 - rad (sp z)

def Signed (P : Plan) (i : Side) (z : V 4) (a : ℝ) :=
  z 0 ∈ Icc 0 (P.finish i) → (0 < front P z → 0 < a) ∧ (front P z < 0 → a < 0)

lemma Signed.mix {a b t} (ha : Signed P i z a) (hb : Signed P i z b) (ht : t ∈ Icc 0 1) :
    Signed P i z (mix t a b) :=
  fun hz => ⟨fun h => mix_pos ht ((ha hz).1 h) ((hb hz).1 h),
    fun h => mix_neg ht ((ha hz).2 h) ((hb hz).2 h)⟩

lemma Signed.mem {a} (ha : Signed P i z a) (hz : z 0 ∈ Icc 0 (P.finish i)) (e : a = 0) :
    z ∈ P.K i := by
  have hf : front P z = 0 := le_antisymm
    (not_lt.mp fun h => ((ha hz).1 h).ne e.symm) (not_lt.mp fun h => ((ha hz).2 h).ne e)
  refine ⟨hz.1, (sub_eq_zero.mp hf).symm.le, ?_⟩
  rintro rfl
  have hi : z 0 ≤ (10 * P.R - P.a) / 2 := hz.2
  rw [Plan.h, ←sub_eq_zero.mp hf]
  linarith only [hi]

lemma Signed.of_sign {a} (h : ∀ _ : z 0 ∈ Icc 0 (P.finish i),
    Real.sign a = Real.sign (front P z)) : Signed P i z a := by
  intro hz
  constructor
  · intro hf
    have e := (h hz).trans (Real.sign_of_pos hf)
    have ne : a ≠ 0 := Real.sign_eq_zero_iff.not.mp (by rw [e]; norm_num)
    simpa [e] using Real.sign_mul_pos_of_ne_zero a ne
  · intro hf
    have e := (h hz).trans (Real.sign_of_neg hf)
    have ne : a ≠ 0 := Real.sign_eq_zero_iff.not.mp (by rw [e]; norm_num)
    simpa [e] using Real.sign_mul_pos_of_ne_zero a ne

lemma background (h : P.Kit sh n zone g b) (i : Side) :
    ∃ f, ContDiff ℝ ∞ f ∧ (∀ z, Signed P i z (f z)) ∧
      (∀ z, P.W/4 ≤ ‖sp z‖ → f z = -1) := by
  let q (z : V 4) := (10*P.R-z 0)^2 - rad (sp z)^2
  have cd : ContDiff ℝ ∞ q := by
    simp only [q, rad_sq]
    exact ((contDiff_const.sub (contDiff_apply ℝ ℝ _)).pow 2).sub
      (contDiff_id.sp.dotProduct contDiff_id.sp)
  have hs z : Signed P i z (q z) := by
    intro hz
    have ha : 0 ≤ 10*P.R-z 0 := sub_nonneg.mpr (hz.2.trans (by
      cases i
      · exact le_rfl
      · rw [Plan.finish]; linarith only [h.R_pos, h.radius.1]))
    exact ⟨fun hf => sub_pos.mpr (pow_lt_pow_left₀ (sub_pos.mp hf) (rad_nonneg _) (by decide)),
      fun hf => sub_neg.mpr (pow_lt_pow_left₀ (sub_neg.mp hf) ha (by decide))⟩
  have ext : ∀ x : V 3, rad x ≤ 10*P.R → ∀ᶠ y in 𝓝 x, ‖y‖ < P.W/4 := by
    intro x hx
    exact (continuous_norm.tendsto x).eventually (gt_mem_nhds
      (((norm_le_rad _).trans hx).trans_lt (by rw [Plan.W]; linarith only [h.R_pos])))
  obtain ⟨w, wcd, range, one, -, supp⟩ := mask (isCompact_rad_le _) ext
  refine ⟨fun z => mix (w (sp z)) (-1) (q z),
    contDiff_iff_contDiffAt.mpr fun _ =>
      mix_cd (wcd.comp contDiff_id.sp).contDiffAt contDiffAt_const cd.contDiffAt, ?_, ?_⟩
  · intro z
    dsimp only
    by_cases hx : rad (sp z) ≤ 10*P.R
    · rw [(one _ hx).self_of_nhds, mix_one]
      exact hs z
    · refine Signed.mix (fun hz => ⟨fun hf => ?_, fun _ => by norm_num⟩) (hs z) (range _)
      exact False.elim (hx ((sub_pos.mp hf).le.trans (sub_le_self _ hz.1)))
  · intro z hz
    dsimp only
    rw [image_eq_zero_of_notMem_tsupport (fun h => (supp _ h).not_ge hz), mix_zero]

def Dark (P : Plan) (z : V 4) (p : State) :=
  z 0 = 0 → P.R/4 ≤ rad (sp z) → p.f = 0

namespace Overlay

variable {k : ℕ} (h : Overlay P sh i g b k m φ) (r : P.Kit sh n zone g b)
include r

omit h in
lemma radius (hz : z ∈ patch P (sh i)) : rad (sp z) ≤ 10*P.R := by
  rcases hz with hz | ⟨y, hy, rfl⟩
  · exact Plan.rad_le hz
  · rw [sp_tx]
    exact (show rad y ≤ _ from hy).trans (by linarith only [r.D_lt, r.R_pos])

include h

lemma signed (hz : z ∈ patch P (sh i)) : ∀ᶠ x in 𝓝 z, Signed P (sh i) x (m.Ω x) := by
  rcases hz with hz | ⟨y, hy, rfl⟩
  · filter_upwards [h.agrees hz, (r.works i).sign hz] with x e s
    rw [Model.Ω, e]
    exact .of_sign s
  · have c : Continuous (front P) := (continuous_const.sub (continuous_apply _)).sub
      (continuous_rad.comp continuous_sp)
    have pos : 0 < front P (tx 0 y) := by
      rw [front, sp_tx, tx_zero]
      linarith only [r.D_lt, r.R_pos, show rad y ≤ 5*P.D from hy]
    filter_upwards [h.disk_one hy, (c.tendsto _).eventually (lt_mem_nhds pos)] with x e p
    rw [e]
    exact fun _ => ⟨fun _ => one_pos, fun h => False.elim (p.not_gt h)⟩

lemma dark (hz : z ∈ patch P (sh i)) : ∀ᶠ x in 𝓝 z, Dark P x (m x) := by
  by_cases hr : P.R/4 ≤ rad (sp z)
  swap
  · filter_upwards [((continuous_rad.comp continuous_sp).tendsto z).eventually
      (gt_mem_nhds (not_le.mp hr))] with x hx using fun _ h => False.elim (hx.not_ge h)
  have hk : z ∈ P.K (sh i) := by
    rcases hz with hz | ⟨y, hy, rfl⟩
    · exact hz
    · rw [sp_tx] at hr
      linarith only [hr, show rad y ≤ 5*P.D from hy, r.D_lt]
  have e := (r.works i).dark ⟨hr, Plan.rad_le hk⟩
  filter_upwards [h.agrees hk, (continuous_sp.tendsto z).eventually e] with x eq ex
  intro ht _
  rw [eq]
  rwa [←ht, tx_sp] at ex

end Overlay

/-! ## Global extension -/

lemma mix_sliced {u : V 4} (hg : Sliced G) (hh : Sliced H)
    (hu : bil G u u < 0) (hv : bil H u u < 0) {t} (ht : t ∈ Icc 0 1) :
    Sliced (mix t G H) := by
  refine sliced_of_pos (u := u) ((hg.isSymm.smul _).add (hh.isSymm.smul _)) ?_ ?_
  · rw [mix, add_bil, smul_bil, smul_bil]
    exact mix_neg ht hu hv
  · intro v e ne
    rw [mix, add_bil, smul_bil, smul_bil]
    exact mix_pos ht (hg.bil_pos e ne) (hh.bil_pos e ne)

/-- On a compactum of sliced metrics there is one wide metric
that permits interpolation throughout. -/
lemma wide {s : Set (V 4)} (hs : IsCompact s)
    (hc : ContinuousOn g s) (hg : ∀ z ∈ s, Sliced (g z)) :
    ∃ G, Sliced G ∧ ∀ z ∈ s, ∀ t ∈ Icc 0 1, Sliced (mix t G (g z)) := by
  have c : ContinuousOn (fun z => rad (sp (sliceFlow (g z)))) s :=
    fun z hz => ((continuous_rad.comp continuous_sp).tendsto _).comp
      ((hc z hz).tendsto.sliceFlow (hg z hz))
  obtain ⟨C, hC⟩ := hs.bddAbove_image c
  obtain ⟨a, ha, hCa⟩ : ∃ a, 0 < a ∧ C < a := by simpa using exists_gt (max 0 C)
  have h := (Resize.slice a 1 0).sliced (sliced_eta 4) (Resize.det ha.ne' one_ne_zero _)
  refine ⟨_, h, fun z hz t ht =>
    mix_sliced (u := sliceFlow (g z)) h (hg z hz) ?_ ?_ ht⟩
  · rw [bil_pull, Resize.jac_mulVec, bil_eta, Resize.time, Resize.space,
      (hg z hz).sliceFlow_zero, mul_one, one_smul, ←rad_sq, ←sq]
    rw [neg_add_eq_sub]
    exact sub_neg.mpr <| pow_lt_pow_left₀ ((hC ⟨z, hz, rfl⟩).trans_lt hCa) (rad_nonneg _) (by decide)
  · rw [(hg z hz).sliceFlow_sq]
    exact inv_neg''.mpr (hg z hz).inv_neg

namespace Fade

/-- Blend all three fields using one mask, with a dark exterior. -/
def blend (G : Mat 4 4) (r w : V 4 → ℝ) (m : Model) : Model :=
  fun z => ⟨mix (w z) G (m.g z), mix (w z) (r z) (m.Ω z), (w z) • (m.f z)⟩

variable {w : V 4 → ℝ}

lemma zero (G) (r) (m : Model) (h : w z = 0) : blend G r w m z = ⟨G, r z, 0⟩ := by
  rw [blend, h, mix_zero, mix_zero, zero_smul]

lemma one (G) (r) (m : Model) (h : w z = 1) : blend G r w m z = m z := by
  rw [blend, h, mix_one, mix_one, one_smul]

lemma regular {r} (hG : Sliced G) (hr : ContDiff ℝ n r) (hw : ContDiff ℝ n w)
    (h : z ∈ tsupport w → Regular n m z ∧ Sliced (mix (w z) G (m.g z))) :
    Regular n (blend G r w m) z := by
  by_cases hz : z ∈ tsupport w
  · obtain ⟨reg, s⟩ := h hz
    refine ⟨mix_cd hw.contDiffAt contDiffAt_const reg.cdg,
      mix_cd hw.contDiffAt hr.contDiffAt reg.cdo, fun hp =>
        (hw.comp contDiff_fst).contDiffAt.mul (reg.cdf hp), s, ?_, ?_⟩
    · intro t p ht hp
      change w z * (m z).f (t • p) = _ * (w z * (m z).f p)
      rw [reg.homo ht hp, mul_left_comm]
    · change w z * (m z).f 0 = 0
      rw [reg.zero, mul_zero]
  · have reg : Regular n (fun x => ⟨G, r x, 0⟩) z :=
      ⟨contDiffAt_const, hr.contDiffAt, fun _ => contDiffAt_const, hG,
        fun {_ _} _ _ => (mul_zero _).symm, rfl⟩
    exact reg.congr ((notMem_tsupport_iff_eventuallyEq.mp hz).mono fun _ hx => zero G r m hx)

end Fade

/-- Globally extend the quiet model, including filling the disk.
No equations are imposed in the transition; here we just need
a sliced metric, sign compatibility and suitable support. -/
lemma seed (h : P.Kit sh n zone g b) (hu : Plan.Under n zone g b) (hn : 3 ≤ n)
    (i : Side) {k} (hk : k+1 ≤ n) :
    ∃ m φ, Seed P sh i g b k m φ := by
  obtain ⟨m, φ, ov, reg⟩ := Overlay.exists_patch h hu hn i hk
  have good : ∀ z ∈ patch P (sh i), ∀ᶠ x in 𝓝 z,
      Regular k m x ∧ Signed P (sh i) x (m.Ω x) ∧ Dark P x (m x) ∧ ‖sp x‖ < P.W/4 := by
    intro z hz
    have s := ((norm_le_rad _).trans (Overlay.radius h hz)).trans_lt
      (show 10*P.R < P.W/4 by rw [Plan.W]; linarith only [h.R_pos])
    exact (reg z hz).and ((ov.signed h hz).and ((ov.dark h hz).and
      ((continuous_sp.norm.tendsto z).eventually (gt_mem_nhds s))))
  obtain ⟨w, cd, range, one, compact, supp⟩ := mask (compact_patch P (sh i)) good
  obtain ⟨r, rc, rs, rf⟩ := background h (sh i)
  obtain ⟨G, hG, hg⟩ := wide (g := m.g) compact
    (fun x hx => (supp x hx).1.cdg.continuousAt.continuousWithinAt)
    (fun x hx => (supp x hx).1.sliced)
  have ov' : Overlay P sh i g b k (Fade.blend G r w m) φ :=
    ov.congr fun z hz => (one z hz).mono fun _ => Fade.one G r m
  refine ⟨_, _, ov', ⟨⟨G, ?_⟩, ?_, ov'.one h, ?_⟩, ?_⟩
  · intro z hz
    have e := image_eq_zero_of_notMem_tsupport (fun h => (supp z h).2.2.2.not_ge hz)
    rw [Fade.zero _ _ _ e, rf z hz]
    rfl
  · intro y hy
    by_cases hs : tx 0 y ∈ tsupport w
    · have e := (supp _ hs).2.2.1 (tx_zero ..) (by rwa [sp_tx])
      change _ • (m _).f = _
      rw [e, smul_zero]
    · rw [Model.f, Fade.zero _ _ _ (image_eq_zero_of_notMem_tsupport hs)]
  · intro z hz
    refine Signed.mem ?_ hz
    by_cases hs : z ∈ tsupport w
    · exact (rs z).mix (supp z hs).2.1 (range _)
    · rw [Model.Ω, Fade.zero _ _ _ (image_eq_zero_of_notMem_tsupport hs)]
      exact rs z
  · exact fun z => Fade.regular hG (rc.of_le finite_order) (cd.of_le finite_order)
      (fun hs => ⟨(supp z hs).1, hg z hs _ (range z)⟩)

/-! ## Shifting a map by local inversion -/

namespace Slide
open Model.Extensions

/-- A strict winner among inverse images, if it exists. This lets us
use inverse branches consistently near the diagonal. -/
def nearest (φ : V 4 → V 4) (z y : V 4) :=
  Classical.epsilon fun v => φ v = y ∧ ∀ u, φ u = y → dist u z ≤ dist v z → u = v

lemma nearest_eq {y v} (e : φ v = y)
    (h : ∀ u, φ u = y → dist u z ≤ dist v z → u = v) :
    nearest φ z y = v := by
  let w := nearest φ z y
  obtain ⟨ew, hw⟩ : φ w = y ∧ ∀ u, φ u = y → dist u z ≤ dist w z → u = w :=
    Classical.epsilon_spec (p := fun v => φ v = y ∧ ∀ u, φ u = y → dist u z ≤ dist v z → u = v)
      ⟨_, e, h⟩
  exact (le_total (dist w z) (dist v z)).elim (h _ ew) fun l => (hw _ e l).symm

lemma near_inverse (hc : ContDiffAt ℝ n φ z) (hd : (jacmat φ z).det ≠ 0) (hn : n ≠ 0) :
    ContDiffAt ℝ n (Function.uncurry (nearest φ)) (z, φ z) ∧
    ∀ᶠ p in 𝓝 (z, φ z), φ (nearest φ p.1 p.2) = p.2 := by
  have hn' : (n : ℕ∞ω) ≠ 0 := by exact_mod_cast hn
  have det : (fderiv ℝ φ z).det ≠ 0 :=
    (LinearMap.det_toMatrix' (fderiv ℝ φ z).toLinearMap).symm.trans_ne hd
  let A := (fderiv ℝ φ z).toContinuousLinearEquivOfDetNeZero det
  have hA : HasFDerivAt φ (A : V 4 →L[ℝ] V 4) z := (hc.differentiableAt hn').hasFDerivAt
  obtain ⟨g, c, l, r⟩ : ∃ g, ContDiffAt ℝ n g (φ z) ∧ (∀ᶠ x in 𝓝 z, g (φ x) = x) ∧
      ∀ᶠ y in 𝓝 (φ z), φ (g y) = y :=
    have d := hc.hasStrictFDerivAt' hA hn'
    ⟨_, hc.to_localInverse hA hn', d.eventually_left_inverse, d.eventually_right_inverse⟩
  obtain ⟨ε, pos, ball⟩ := Metric.mem_nhds_iff.mp l
  have t := continuous_snd.tendsto (z, φ z)
  have v := continuous_fst.tendsto (z, φ z)
  have small := ((c.continuousAt.tendsto.comp t).dist v).add (v.dist (tendsto_const_nhds (x := z)))
  rw [l.self_of_nhds] at small
  have e : ∀ᶠ p in 𝓝 (z, φ z), nearest φ p.1 p.2 = g p.2 := by
    filter_upwards [t.eventually r, small.eventually (gt_mem_nhds (a := ε) (by simpa))] with p hp hs
    refine nearest_eq hp fun u hu hle => ?_
    have e : g (φ u) = u := ball <| Metric.mem_ball.mpr <|
      (dist_triangle u p.1 z).trans_lt ((add_le_add_left hle _).trans_lt hs)
    rw [←hu, e]
  refine ⟨(c.sb_chain (z, φ z) contDiffAt_snd).congr_of_eventuallyEq e, ?_⟩
  filter_upwards [e, t.eventually r] with p e r
  rwa [e]

def move (φ : V 4 → V 4) (w : V 4 → ℝ) (ℓ : ℝ) (z : V 4) :=
  nearest φ z (tx (ℓ*w z) 0 + φ z)

def moved (m : Model) (φ : V 4 → V 4) (w : V 4 → ℝ) (ℓ : ℝ) :=
  m.back (move φ w ℓ) 1

variable {w : V 4 → ℝ} {y : V 3}

lemma rest (h : ℓ * w z = 0) : move φ w ℓ z = z := by
  simp only [move, h, tx_zero_zero, zero_add]
  exact nearest_eq rfl fun u _ h => dist_le_zero.mp (by simpa using h)

lemma rest_zero : move φ w 0 = id :=
  funext fun _ => rest (zero_mul _)

lemma rest_out (h : z ∉ tsupport w) : move φ w ℓ =ᶠ[𝓝 z] id :=
  (notMem_tsupport_iff_eventuallyEq.mp h).mono fun _ hx => rest (mul_eq_zero_of_right _ hx)

lemma fixed (h : z ∉ tsupport w) : moved m φ w ℓ z = m z :=
  m.back_eq (rest_out h)

structure Active (P : Plan) (i : Side) (g : Met) (b : Glow) (n : ℕ)
    (m : Model) (φ : V 4 → V 4) (z : V 4) : Prop where
  small : rad (sp z) < 5*P.D
  cd : ContDiffAt ℝ (n+1) φ z
  plate : Match m φ i.sign (cylinder g b) z

structure Ready (P : Plan) (sh : Side → Side) (i : Side) (g : Met) (b : Glow) (n : ℕ)
    (m : Model) (φ : V 4 → V 4) (w : V 4 → ℝ) : Prop
    extends Seed P sh i g b (n+1) m φ where
  order : 3 ≤ n
  cd : ContDiff ℝ ∞ w
  compact : IsCompact (tsupport w)
  full {y : V 3} : rad y ≤ 4*P.D → ∀ᶠ z in 𝓝 (tx 0 y), w z = 1
  active {z : V 4} : z ∈ tsupport w → Active P i g b n m φ z

lemma Active.near (h : Seed P sh i g b (n+1) m φ) (hD : 0 < P.D)
    (hz : z ∈ bottom (4*P.D)) :
    ∀ᶠ x in 𝓝 z, Active P i g b n m φ x := by
  obtain ⟨y, hy, rfl⟩ := hz
  have ylt := (show rad y ≤ _ from hy).trans_lt (show _ < 5*P.D by linarith only [hD])
  obtain ⟨cd, plt⟩ := h.disk ylt.le
  filter_upwards [((continuous_rad.comp continuous_sp).tendsto (tx 0 y)).eventually
    (gt_mem_nhds (a := 5*P.D) (by simpa)), cd.eventually (by simp), plt.toMatch.eventually]
    with x hx hc hp
  exact ⟨hx, by simpa using hc, hp⟩

/-- Use one common mask across the two sides. -/
lemma ready {m : Side → Model} {φ : Side → V 4 → V 4}
    (h : ∀ i, Seed P sh i g b (n+1) (m i) (φ i)) (hn : 3 ≤ n) (hD : 0 < P.D) :
    ∃ w, ∀ i, Ready P sh i g b n (m i) (φ i) w := by
  obtain ⟨w, cd, -, one, c, s⟩ := mask (compact_bottom (4*P.D))
    fun _ hz => (Active.near (h .past) hD hz).and (Active.near (h .future) hD hz)
  refine ⟨w, fun i => ⟨h i, hn, cd, c, fun hy => one _ ⟨_, hy, rfl⟩, ?_⟩⟩
  intro z hz
  cases i
  · exact (s z hz).1
  · exact (s z hz).2

lemma cd_joint_jac {ψ : ℝ → V 4 → V 4}
    (h : ContDiffAt ℝ (n+1) (Function.uncurry ψ) (ℓ, z)) :
    ContDiffAt ℝ n (fun p : ℝ × V 4 => jacmat (ψ p.1) p.2) (ℓ, z) := by
  have h' : ContDiffAt ℝ (n+1)
      (Function.uncurry (fun p : ℝ × V 4 => ψ p.1)) ((ℓ, z), z) :=
    h.sb_chain ((ℓ, z), z) (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hd := h'.fderiv (g := Prod.snd) contDiffAt_snd (le_refl ((n:ℕ∞ω)+1))
  exact contDiffAt_matrix.mpr fun i j =>
    contDiffAt_pi.mp (hd.clm_apply (contDiffAt_const (c := Pi.single j 1))) i

structure Holds (i : Side) (g : Met) (b : Glow) (n : ℕ)
    (m : Model) (φ : V 4 → V 4) (w : V 4 → ℝ) (ℓ : ℝ) (z : V 4) : Prop where
  cd : ContDiffAt ℝ (n+1) (Function.uncurry (move φ w)) (ℓ, z)
  eq : φ (move φ w ℓ z) = tx (ℓ*w z) 0 + φ z
  lift : Lift (m.g (move φ w ℓ z)) (jacmat (move φ w ℓ) z) 1
  plate : z ∈ tsupport w → Match m φ i.sign (cylinder g b) (move φ w ℓ z)

namespace Ready

variable (h : Ready P sh i g b n m φ w)
include h

lemma inside (hz : z ∈ tsupport w) :
    ∀ᶠ p in 𝓝 (0, z), Holds i g b n m φ w p.1 p.2 := by
  have a := h.active hz
  obtain ⟨cd, r⟩ := near_inverse (n := n+1) (by simpa using a.cd) a.plate.enters.det (by omega)
  let f (p : ℝ × V 4) := (p.2, tx (p.1*w p.2) 0 + φ p.2)
  have cf : ContDiffAt ℝ (n+1) f (0, z) := by
    have cw : ContDiff ℝ (n+1) w := by simpa using h.cd.of_le (finite_order (n := n+1))
    exact contDiffAt_snd.prodMk (((contDiffAt_fst.mul (cw.comp contDiff_snd).contDiffAt).tx
      contDiffAt_const).add (a.cd.sb_chain (0, z) contDiffAt_snd))
  have ef : f (0, z) = (z, φ z) := by simp [f]
  have tf := cf.continuousAt.tendsto
  rw [ef] at tf
  push_cast at cd
  have cm : ContDiffAt ℝ (n+1) (Function.uncurry (move φ w)) (0, z) :=
    cd.sb_chain _ cf ef
  have t : Tendsto (Function.uncurry (move φ w)) (𝓝 (0, z)) (𝓝 z) := by
    simpa [Function.uncurry, rest_zero] using cm.continuousAt.tendsto
  have tj := (cd_joint_jac cm).continuousAt.tendsto
  simp only [rest_zero, jacmat_id] at tj
  have l := (Lift.one (h.reg z).sliced).eventually
    ((h.reg z).cdg.continuousAt.tendsto.comp t) tj (.of_forall fun _ => (h.reg _).sliced)
  filter_upwards [cm.eventually (by simp), tf.eventually r, l, t.eventually a.plate.eventually]
    with p hc he hl hp
  exact ⟨hc, he, hl, fun _ => hp⟩

lemma holds : ∀ᶠ ℓ in 𝓝 0, ∀ z, Holds i g b n m φ w ℓ z := by
  filter_upwards [h.compact.eventually_forall_of_forall_eventually (fun _ hz => h.inside hz)]
    with ℓ hall z
  by_cases hz : z ∈ tsupport w
  · exact hall z hz
  have e : move φ w ℓ =ᶠ[𝓝 z] id := rest_out hz
  refine ⟨contDiffAt_snd.congr_of_eventuallyEq ?_, ?_, ?_, fun hx => (hz hx).elim⟩
  · filter_upwards [(continuous_snd.tendsto (ℓ, z)).eventually
      (notMem_tsupport_iff_eventuallyEq.mp hz)] with p hp
    exact rest (mul_eq_zero_of_right _ hp)
  · rw [e.eq_of_nhds, image_eq_zero_of_notMem_tsupport hz, mul_zero, tx_zero_zero, zero_add, id]
  · rw [e.jacmat_eq, jacmat_id]
    exact Lift.one (h.reg _).sliced

lemma tendsto (z : V 4) :
    Tendsto (Function.uncurry (move φ w)) (𝓝 (0, z)) (𝓝 z) := by
  simpa [Function.uncurry, rest_zero] using
    (h.holds.self_of_nhds z).cd.continuousAt.tendsto

variable (hh : ∀ z, Holds i g b n m φ w ℓ z)
include hh

lemma match_move (z : V 4) : Match (moved m φ w ℓ) (move φ w ℓ) 1 m z :=
  .of_lift (((hh z).cd.of_le (show (3:ℕ∞ω) ≤ _ by
    exact_mod_cast (Nat.le_succ_of_le h.order))).sb_chain z
      ((contDiffAt_const (c := ℓ)).prodMk contDiffAt_id)) (.of_forall fun _ => (hh _).lift)

lemma omega (z : V 4) : (moved m φ w ℓ).Ω z = m.Ω z := by
  by_cases hz : z ∈ tsupport w
  · exact (h.match_move hh z).here.omega.trans
      (((hh z).plate hz).here.omega.trans ((h.active hz).plate.here.omega.symm))
  · exact congrArg State.Ω (fixed hz)

lemma plate {χ : V 3 → V 4} (hy : rad y ≤ 5*P.D)
    (e : (fun x => tx (ℓ*w (tx 0 x)) 0 + i.chart (P.pat 0) (tx 0 x)) =ᶠ[𝓝 y] χ) :
    Plate (moved m φ w ℓ) (φ ∘ move φ w ℓ) i.sign (cylinder g b) χ y := by
  have p := (h.disk hy).2
  have q : Match m φ i.sign (cylinder g b) (move φ w ℓ (tx 0 y)) := by
    by_cases hz : tx 0 y ∈ tsupport w
    · exact (hh _).plate hz
    · rw [(rest_out hz).eq_of_nhds]; exact p.toMatch
  refine ⟨(mul_one i.sign) ▸ q.comp (h.match_move hh _), ?_⟩
  refine EventuallyEq.trans ?_ e
  filter_upwards [p.slice] with x hx
  dsimp only [Function.comp_apply] at *
  rw [(hh _).eq, hx]

lemma reg_joint (z : V 4) : Regular n (Function.uncurry (moved m φ w)) (ℓ, z) :=
  (((h.reg _).of_le (Nat.le_succ n)).comp ((hh z).cd.of_le le_self_add)).send
    (cd_joint_jac (hh z).cd) (hh z).lift

variable (r : P.Kit sh (n+2) zone g b)
include r

omit hh in
lemma out (hz : P.R/4 ≤ rad (sp z)) : z ∉ tsupport w :=
  fun hs => (h.active hs).small.not_ge ((by linarith only [r.D_lt] : 5*P.D ≤ P.R/4).trans hz)

lemma sheet : Sheet P sh i g b n (moved m φ w) ℓ where
  plateau := by
    obtain ⟨G, p⟩ := h.plateau
    exact ⟨G, fun _ hz => (fixed (h.out r ((show P.R/4 ≤ P.W/4 by
      rw [Plan.W]; linarith only [r.R_pos]).trans (hz.trans (norm_le_rad _))))).trans (p hz)⟩
  dark hy := by
    rw [Model.f, fixed (h.out r (by rwa [sp_tx]))]
    exact h.dark hy
  one hy := (h.one hy).mono fun z e => (h.omega hh z).trans e
  zeros ht ho := h.zeros ht ((h.omega hh _).symm.trans ho)
  reg := h.reg_joint hh
  chamber {y} hy := by
    refine ⟨_, h.plate hh (hy.trans (by linarith only [r.D_pos])) ?_⟩
    filter_upwards [((continuous_const.tx continuous_id).tendsto y).eventually (h.full hy)]
      with x hx
    dsimp only [Function.comp_apply, id] at *
    rw [hx, mul_one, Offset.chart P i ℓ]

omit hh in
lemma carries [CurvatureAPI] (hz : z ∈ P.K (sh i)) :
    ∀ᶠ p in 𝓝 (0, z), Carries P i (moved m φ w p.1) p.1 p.2 := by
  have e := h.agrees hz
  filter_upwards [
    (continuous_fst.tendsto (0, z)).eventually h.holds,
    (continuous_snd.tendsto ((0:ℝ), z)).eventually e,
    (h.tendsto z).eventually e.eventuallyEq_nhds,
    (h.tendsto z).eventually (quiet_law r hz).eventually_nhds]
    with ⟨ℓ, x⟩ hh ex eq l
  have v := (h.match_move hh x).congr .rfl eq.symm .rfl
  refine ⟨(h.omega hh x).trans (congrArg State.Ω ex), ?_, v.law (show 2 ≤ n+2 by omega)
    (l.mono fun _ => And.left) l.self_of_nhds.2⟩
  rintro (eℓ | ho | hr)
  · change ℓ = 0 at eℓ
    subst ℓ
    exact (m.back_eq (by rw [rest_zero])).trans ex
  · exact (fixed (fun hx => ho ((h.omega hh x).trans (h.active hx).plate.here.omega))).trans ex
  · exact (fixed (h.out r ((show P.R/4 ≤ P.R/3 by linarith only [r.R_pos]).trans hr))).trans ex

lemma seam (hy : P.D ≤ rad y) (hd : rad y ≤ 5*P.D) :
    Plate (moved m φ w ℓ) (φ ∘ move φ w ℓ) i.sign (cylinder g b)
      (fun x => tx (ℓ*w (tx 0 x)) x) y := by
  refine h.plate hh hd ?_
  have gt : 2*(P.pat 0).B < rad y := lt_of_lt_of_le
    (show 2*P.B < 3*P.B by linarith only [r.B_pos]) hy
  filter_upwards [(continuous_rad.tendsto y).eventually (lt_mem_nhds gt)] with x hx
  have e : i.chart (P.pat 0) (tx 0 x) = tx 0 x := by
    cases i
    · rw [Side.chart, Pattern.minus_bottom, r.good.minus_outer hx.le]; rfl
    · rw [Side.chart, Pattern.plus_bottom, r.good.plus_outer hx.le]; rfl
  rw [e, ←tx_add, add_zero, zero_add]

lemma middle [SecondAPI] (hd : 5*P.D ≤ rad y) (hy : rad y ≤ P.R) :
    Coord.sliceData (moved m φ w ℓ).g 0 y = P.data i y ∧
    (moved m φ w ℓ).f (tx 0 y) = P.f i (tx 0 y) := by
  have hz : tx 0 y ∈ P.K (sh i) := Plan.tx_mem_K.mpr
    ⟨hy.trans (by linarith only [r.R_pos]), fun _ => by linarith only [r.a_lt, r.D_pos, hd]⟩
  have hs : tx 0 y ∉ tsupport w := fun hs => (h.active hs).small.not_ge (by rwa [sp_tx])
  have e := ((isClosed_tsupport w).isOpen_compl.eventually_mem hs).mono
    fun _ hx => fixed (m := m) (φ := φ) (ℓ := ℓ) hx
  have q := EventuallyEq.trans e (h.agrees hz)
  exact ⟨data_quiet q ((h.sheet hh r).one hy), congrArg State.f q.eq_of_nhds⟩

end Ready

lemma same [SecondAPI] (hp : Ready P sh .past g b n m φ w)
    (hf : Ready P sh .future g b n m' ψ w) (r : P.Kit sh (n+2) zone g b)
    (u : Plan.Under (n+2) zone g b) :
    ∀ᶠ ℓ in 𝓝 0, SameLeg P (moved m φ w ℓ) (moved m' ψ w ℓ) := by
  filter_upwards [hp.holds, hf.holds] with ℓ p f y hy
  rcases le_total (rad y) (5*P.D) with hd | hd
  · have s := hf.seam f r hy.1 hd
    refine s.flip (hp.seam p r hy.1 hd) ((u.metric ?_).of_le ?_) rfl
    · intro e
      have e' : tx (ℓ*w (tx 0 y)) y = 0 := s.slice.eq_of_nhds.symm.trans e
      have : y = 0 := by simpa using congrArg sp e'
      exact rad_pos_iff.mp (r.D_pos.trans_le hy.1) this
    · exact_mod_cast (show 1 ≤ n+2 by omega)
  · obtain ⟨pd, pb⟩ := hp.middle p r hd hy.2
    obtain ⟨fd, fb⟩ := hf.middle f r hd hy.2
    rw [fd, fb, pb, Data.flipK, Data.h, Data.k, pd]
    exact (r.common hy).self_of_nhds

/-- Pull the signed root from a spacetime neighborhood as well. -/
lemma rooted (h : Ready P sh .past g b n m φ w) (r : P.Kit sh (n+2) zone g b) :
    ∃ root, ∀ᶠ ℓ in 𝓝 0, Rooted P n (moved m φ w ℓ) root ℓ := by
  obtain ⟨s, hs⟩ := r.root
  let M := moved m φ w
  let f := move φ w
  let ok (z) := ∀ ξ, ξ ≠ 0 → ContDiffAt ℝ n (Function.uncurry s) (z, ξ) ∧ m.f z ξ = s z ξ ^ 2
  let k : Set (V 3) := {y | rad y ∈ Icc (2*P.D) (P.R/3)}
  have good : ∀ᶠ ℓ in 𝓝 0, ∀ y ∈ k, ok (f ℓ (tx 0 y)) := by
    have c : IsCompact k := (isCompact_rad_le (n:=3) (P.R/3)).of_isClosed_subset
      (isClosed_Icc.preimage continuous_rad) (fun _ h => h.2)
    refine c.eventually_forall_of_forall_eventually fun y hy => ?_
    have hz : tx 0 y ∈ P.K (sh .past) := Plan.tx_mem_K.mpr
      ⟨hy.2.trans (by linarith only [r.R_pos]), fun _ => le_trans
        (by linarith only [r.a_lt, r.D_pos]) hy.1⟩
    apply ((h.tendsto _).comp ((continuous_fst.prodMk
      (continuous_const.tx continuous_snd)).tendsto (0, y))).eventually (p := ok)
    filter_upwards [hs hy, h.agrees hz] with z hz e ξ hξ
    exact ⟨(hz _ hξ).1.of_le (by exact_mod_cast (show n ≤ n+2 by omega)),
      by rw [Model.f, e]; exact (hz _ hξ).2⟩
  refine ⟨fun p => s (f p.1 (tx 0 p.2.1)) (cross ((M p.1).g (tx 0 p.2.1))
    (jacmat (f p.1) (tx 0 p.2.1)) 1 p.2.2), ?_⟩
  filter_upwards [good, h.holds] with ℓ good hh y ξ hy hξ
  have a := (h.match_move hh (tx 0 y)).here
  obtain ⟨cd, e⟩ := good y hy _ (a.transfer.cross_ne hξ)
  refine ⟨?_, (a.gas ξ).trans e⟩
  have pt : ContDiffAt ℝ n (fun p : ℝ × V 3 × V 3 => (p.1, tx 0 p.2.1)) (ℓ, y, ξ) :=
    contDiffAt_fst.prodMk (contDiffAt_const.tx contDiffAt_snd.fst)
  have v := (hh (tx 0 y)).cd
  have c := cd_cross ((h.reg_joint hh (tx 0 y)).cdg.sb_chain _ pt)
    ((cd_joint_jac v).sb_chain _ pt) (contDiffAt_const (c := 1))
    contDiffAt_snd.snd a.transfer.chart a.transfer.det hξ
  exact cd.sb_chain _ (((v.of_le le_self_add).sb_chain _ pt).prodMk c)

end Slide

/-- Complete the geometric draft: extend and move both sides. -/
lemma draft [CurvatureAPI] [SecondAPI] (hn : 3 ≤ n)
    (r : P.Kit sh (n+2) zone g b) (u : Plan.Under (n+2) zone g b) :
    ∃ m root, Draft P sh g b n m root := by
  choose m φ hm using (fun i => seed r u (by omega) i (k := n+1) le_rfl)
  obtain ⟨w, h⟩ := Slide.ready hm hn r.D_pos
  obtain ⟨root, e⟩ := Slide.rooted (h .past) r
  exact ⟨fun i => Slide.moved (m i) (φ i) w, root,
    fun i => (h i).holds.mono fun _ hh => (h i).sheet hh r,
    fun i _ => (h i).carries r,
    Slide.same (h _) (h _) r u, e⟩

end Closure

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat
