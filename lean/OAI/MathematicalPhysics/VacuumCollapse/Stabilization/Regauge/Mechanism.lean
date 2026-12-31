module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.MR.Field
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraCubeIFT
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Bench
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Descent
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBCore
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.ClipAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierFrequency
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# The stability input and its function spaces

Defines convergence and plots for fields (also used downstream),
the displacement space and the stability input `Mechanism`. Reduces
the linear solve needed in the ultrapower to that input.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix SmoothBranching.FilterAll
open Stabilization.Branching

open _root_.Set _root_.Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise
  SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)
local notation "D" => Ground (V 4)

/-!
## Smoothly converging plots through cubes of fields

Adapted from Stab/MR/Proof to make available for arbitrary ground
fields. This is a convenient way to control low jets of a cube
of push-forwards of metrics: we can calculate in `TendsCAt` under
inversion and pullback, then return to cube estimates.
-/

section Plot

open SmoothBranching.Ultra Stabilization.Branching.Ultra
open scoped SmoothBranching.FastInstances.Normed

open SmoothBranching.Stab.MR Stabilization.Branching.Stab.MR

variable {b : Hy Box} {d : ℕ}

/-- Recover cube bound from a converging plot through all vertices. -/
public lemma recoup {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hd : Ev (b.dim ≤ d)) (hm : b.mesh ≺ 1)
    {fi : Hy (V d → F)} {g : V d → F}
    (ht : TendsCAt d uf @fi g 0)
    {y : HC F}
    (he : ∀ s : Hy (Finset ℕ), Ev (s ⊆ b.axes) →
      Ev (fi (vertex s (b.node d)) = vertex s y)) :
    b.N y ≲ 1 := by
  have h : Ev (b.At (fi (b.node d) = y)) := by
    simp only [Box.At, onCube_iff]
    exact ev_forall.mpr fun s => ev_imp.mpr (he s)
  exact (ht.cube hd (nodeNear hd hm) (nodeBound hd)).congr
    (h.mono fun h => b.N_congr h) (.of_forall rfl)

public lemma recover {F : Type} [AddCommGroup F] [Module ℝ F]
    (hd : Ev (b.dim ≤ d)) {s : Hy (Finset ℕ)} (hs : Ev (s ⊆ b.axes)) (x : HC F) :
    Ev (b.plot d x (vertex s (b.node d)) = vertex s x) :=
  filter_all _i => (Box.plot_node ¡hd x).vertex ¡hs

section
variable {E : Type} [AddCommGroup E] [Module ℝ E]

private def uncurryLinear : Ground E →ₗ[ℝ] V 4 → E :=
  ⟨⟨Ground.uncurry, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private lemma uncurry_coeff {z : Box} (s) (x : Cu (Ground E)) :
    z.coeff s x.uncurry = (z.coeff s x).uncurry := by
  change _ = uncurryLinear (z.coeff s x)
  rw [Box.coeff, Box.coeff, map_smul, map_cdif]
  rfl

public lemma uncurry_plot {z : Box} (x : Cu (Ground E)) (p : V d) :
    (z.plot d x p).uncurry = z.plot d x.uncurry p :=
  z.map_plot uncurryLinear d x p

end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x : HC (Ground E)} {k n : ℕ}

/-- Convergence of the canonical multi-affine extension of a
cube of fields, jointly in plot parameter and point. -/
@[expose] public def Plots (b : Hy Box) (n : ℕ)
    (x : HC (Ground E)) (g : V d → Ground E) : Prop :=
  ∀ p y, TendsCAt n uf
    (fun _ z => (b.plot d x z.1).uncurry z.2)
    (fun z => (g z.1).uncurry z.2) (p, y)

variable [FiniteDimensional ℝ E] [IsoAPI]

public lemma plots (hd : Ev (b.dim ≤ d)) (hk : n + 2 ≤ k)
    (hx : x ≲g[(Iso k univ).box b] 1) {u : Ground E}
    (he : Approach n univ uf (fun _ => vertex ∅ x) u) :
    ∃ g : V d → Ground E, g 0 = u ∧ Plots b n x g := by
  obtain ⟨g, hg, ht⟩ := plot_tends_family (u := x.uncurry) hd he (fun s hs _ => by
    obtain ⟨v, hv⟩ := IsoAPI.exists_approach hk (hx.coeff hs)
    simp only [uncurry_coeff]
    exact ⟨v.uncurry, hv⟩)
  refine ⟨fun p => Ground.curry (g p), by simp [hg], fun p y => ?_⟩
  simp only [Ground.uncurry_curry, uncurry_plot]
  exact ht p y trivial

public lemma plots_some (hd : Ev (b.dim ≤ d)) (hk : n + 2 ≤ k)
    (hx : x ≲g[(Iso k univ).box b] 1) :
    ∃ g : V d → Ground E, Plots b n x g := by
  obtain ⟨u, hu⟩ := IsoAPI.exists_approach hk
    (hx.vertex (s := ∅) (.of_forall (by simp)))
  obtain ⟨g, -, hg⟩ := plots hd hk hx hu
  exact ⟨g, hg⟩

end Plot

/-!
## Periodic fields and convergence

Our fields are periodic under a cocompact lattice: integer space
translations and the time period. `Echo` packages both
periodicities. `Converges` is local C^n convergence, with
periodicities imposed eventually; the convergence is actually
uniform and implies isotropic smallness. `EchoPlot` adds
parameters.
-/

section Echo

open SmoothBranching.Ultra Stabilization.Branching.Ultra
open scoped SmoothBranching.FastInstances.Normed
open SmoothBranching.Stab.MR Stabilization.Branching.Stab.MR SmoothBranching.Micro Stabilization.Branching.Micro

@[expose] public section

def Shift (P : ℝ) (w : V 4) : Prop :=
  ∃ (j : ℤ) (k : Λ 3), w = tx (j • P) (grid k)

variable {P : ℝ}

theorem Shift.time (P : ℝ) : Shift P (tx P 0) :=
  ⟨1, 0, by rw [grid_zero, one_smul]⟩

theorem Shift.space (P : ℝ) (k : Λ 3) : Shift P (tx 0 (grid k)) :=
  ⟨0, k, by simp⟩

def strip (P : ℝ) : Set (V 4) :=
  (fun q : ℝ × V 3 => tx q.1 q.2) '' (Icc 0 P ×ˢ Icc 0 1)

theorem compact_strip (P : ℝ) : IsCompact (strip P) :=
  (isCompact_Icc.prod isCompact_Icc).image (continuous_fst.tx continuous_snd)

theorem pack (hP : 0 < P) (z : V 4) :
    ∃ w, Shift P w ∧ z + w ∈ strip P := by
  obtain ⟨j, hj⟩ := (existsUnique_add_zsmul_mem_Ico hP (z 0) 0).exists
  rw [zero_add] at hj
  let k : Λ 3 := -fun i => ⌊sp z i⌋
  refine ⟨_, ⟨j, k, rfl⟩, (z 0 + j • P, sp z + grid k), ⟨Ico_subset_Icc_self hj, ?_⟩, ?_⟩
  · unfold k
    rw [grid_neg]
    exact ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩
  · simp [tx_add]

section
variable {E : Type} {f : Ground E}

def Echo (P : ℝ) (f : Ground E) : Prop :=
  ∀ ⦃w⦄, Shift P w → Function.Periodic f.uncurry w

namespace Echo

theorem periodic (h : Echo P f) : Function.Periodic f P := by
  intro t
  funext x
  simpa [Ground.uncurry, sp_add] using h (.time P) (tx t x)

theorem per (h : Echo P f) : f.Per univ := by
  intro t _ x k
  simpa [Ground.uncurry, sp_add] using h (.space P k) (tx t x)

theorem mk (hs : f.Per univ) (ht : Function.Periodic f P) : Echo P f := by
  rintro _ ⟨j, k, rfl⟩ z
  simpa only [Ground.uncurry, Pi.add_apply, sp_add, sp_tx, tx_zero, ht.zsmul j _] using
    hs (z 0) trivial (sp z) k

theorem zero [Zero E] : Echo P (0 : Ground E) := fun _ _ _ => rfl

theorem sub [Sub E] {g : Ground E} (h : Echo P f) (h' : Echo P g) :
    Echo P (f - g) :=
  fun _ hw => (h hw).sub (h' hw)

theorem smul [SMul ℝ E] (h : Echo P f) (r : ℝ) : Echo P (r • f) :=
  fun _ hw => (h hw).smul r

theorem plot [AddCommGroup E] [Module ℝ E] {b : Box} {x : Cu (Ground E)}
    (hx : b.At (Echo P x)) {d : ℕ} (p : V d) :
    Echo P (b.plot d x p) := by
  intro w hw
  rw [uncurry_plot]
  exact Box.plot_periodic _ (fun _ ha => hx ha hw) p

end Echo
end

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type} {l : Filter ι} {n m : ℕ}

structure Converges (P : ℝ) (n : ℕ) (l : Filter ι) (f : ι → Ground E) (g : Ground E) : Prop where
  tends (z : V 4) : TendsCAt n l (fun i => (f i).uncurry) g.uncurry z
  ev : ∀ᶠ i in l, Echo P (f i)

namespace Converges

variable {f : ι → Ground E} {g : Ground E}

theorem of_le (h : Converges P n l f g) (hle : m ≤ n) : Converges P m l f g :=
  ⟨fun z => (h.tends z).of_le (Nat.cast_le.mpr hle), h.ev⟩

theorem approach (h : Converges P n l f g) : Approach n univ l f g :=
  fun z _ => h.tends z

theorem cd (h : Converges P n l f g) : ContDiff ℝ n g.uncurry :=
  contDiff_iff_contDiffAt.mpr fun z => (h.tends z).contDiffAt

theorem echo [l.NeBot] (h : Converges P n l f g) : Echo P g := by
  intro w hw z
  exact tendsto_nhds_unique_of_eventuallyEq
    ((h.tends _).tendsto_apply tendsto_const_nhds)
    ((h.tends _).tendsto_apply tendsto_const_nhds)
    (h.ev.mono fun _ hi => hi hw z)

theorem const (he : Echo P g) (hc : ContDiff ℝ n g.uncurry) :
    Converges P n l (fun _ => g) g :=
  ⟨fun _ => hc.contDiffAt.tendsCAt, .of_forall fun _ => he⟩

theorem ev_cd (h : Converges P n l f g) (hP : 0 < P) :
    ∀ᶠ i in l, ContDiff ℝ n (f i).uncurry := by
  have hw : ∀ᶠ i in l, ∀ z ∈ strip P, ContDiffAt ℝ n (f i).uncurry z :=
    (compact_strip P).eventually_all fun z _ =>
      (h.tends z).eventually_contDiffAt le_rfl (by simp)
  filter_upwards [hw, h.ev] with i hi he
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨w, hw, hz⟩ := pack hP z
  rw [← funext (he hw)]
  exact (hi _ hz).comp (f := fun z => z + w) z (contDiffAt_id.add contDiffAt_const)

theorem ev_range (h : Converges P n l f g) (hP : 0 < P) {domain : Set E}
    (hU : ∀ z, domain ∈ 𝓝 (g.uncurry z)) :
    ∀ᶠ i in l, ∀ z, (f i).uncurry z ∈ domain := by
  have hw : ∀ᶠ i in l, ∀ z ∈ strip P, (f i).uncurry z ∈ domain :=
    (compact_strip P).eventually_all fun z _ => (h.tends z).tendsto (hU z)
  filter_upwards [hw, h.ev] with i hi he z
  obtain ⟨w, hw, hz⟩ := pack hP z
  exact he hw z ▸ hi _ hz

theorem ev_iso [l.NeBot] (h : Converges P n l f g) (hP : 0 < P)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, Iso n univ (f i - g) ε := by
  have hw : ∀ᶠ i in l, ∀ z ∈ strip P, jnorm n (f i - g).uncurry z ≤ ε :=
    (compact_strip P).eventually_all fun z _ =>
      ((h.tends z).tendsto_jnorm_sub le_rfl).eventually (ge_mem_nhds hε)
  filter_upwards [hw, h.ev, h.ev_cd hP] with i hi he hc
  have hclass : (f i - g).Class n univ := fun _ _ _ => (hc.sub h.cd).contDiffAt
  refine (Iso_jnorm_iff .univ hclass).mpr ⟨hε.le, fun z _ => ?_⟩
  obtain ⟨w, hw, hz⟩ := pack hP z
  rw [← funext ((he.sub h.echo) hw), jnorm_comp_add_right]
  exact hi _ hz

theorem small_iso {f : Hy (Ground E)} (h : Converges P n uf @f g) (hP : 0 < P) :
    f - g ≺₀g[Iso n univ] 1 :=
  Iso_valid.evValid.little_one.mpr fun _ => h.ev_iso hP

theorem prod {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f' : ι → Ground F} {g' : Ground F}
    (h : Converges P n l f g) (h' : Converges P n l f' g') :
    Converges P n l (fun i t x => (f i t x, f' i t x)) (fun t x => (g t x, g' t x)) :=
  ⟨fun z => (h.tends z).prodMk (h'.tends z), (h.ev.and h'.ev).mono fun _ he _ hw z =>
    Prod.ext (he.1 hw z) (he.2 hw z)⟩

end Converges

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Joint convergence of a parametrized family at the base
parameter 0. Both the approximating and limiting families must be
periodic in a neighborhood (we do *not* assume convergence at
parameters different from 0). -/
structure EchoPlot (P : ℝ) (n : ℕ) (l : Filter ι)
    (f : ι → X → Ground E) (g : X → Ground E) : Prop where
  tends (z : V 4) :
    TendsCAt n l (fun i x => (f i x.1).uncurry x.2)
      (fun x => (g x.1).uncurry x.2) (0, z)
  ev : ∀ᶠ x in l ×ˢ 𝓝 0, Echo P (f x.1 x.2)
  ev_lim : ∀ᶠ p in 𝓝 0, Echo P (g p)

namespace EchoPlot

variable {f : ι → X → Ground E} {g : X → Ground E}

theorem of_le (h : EchoPlot P n l f g) (hle : m ≤ n) : EchoPlot P m l f g :=
  ⟨fun z => (h.tends z).of_le (Nat.cast_le.mpr hle), h.ev, h.ev_lim⟩

theorem trace (h : EchoPlot P n l f g) :
    Converges P n (l ×ˢ 𝓝 0) (fun x => f x.1 x.2) (g 0) :=
  ⟨fun z =>
    ((tendsCAt_const tendsto_snd).prodMk tendsCAt_id).andThen
      ((h.tends z).reindex tendsto_fst),
    h.ev⟩

theorem trace_lim (h : EchoPlot P n l f g) :
    Converges P n (𝓝 0) g (g 0) :=
  ⟨fun z =>
    ((tendsCAt_const tendsto_id).prodMk tendsCAt_id).andThen
      (h.tends z).contDiffAt.tendsCAt, h.ev_lim⟩

theorem center (h : EchoPlot P n l f g) :
    Converges P n l (fun i => f i 0) (g 0) :=
  ⟨fun z =>
    ((tendsCAt_const tendsto_const_nhds).prodMk tendsCAt_id).andThen (h.tends z),
    (tendsto_id.prodMk tendsto_const_nhds).eventually h.ev⟩

end EchoPlot

theorem Converges.plot [l.NeBot] {f : ι → Ground E} {g : Ground E}
    (h : Converges P n l f g) :
    EchoPlot P n l (fun i (_ : X) => f i) (fun _ => g) :=
  ⟨fun z => tendsCAt_snd.andThen (h.tends z),
    tendsto_fst.eventually h.ev, .of_forall fun _ => h.echo⟩

section
open SmoothBranching.Ultra.Extensions
variable {d : ℕ} {b : Hy Box} {x : HC (Ground E)}

theorem Plots.echoPlot {g : V d → Ground E}
    (h : Plots b n x g) (he : Ev (b.At (Echo P x))) :
    EchoPlot P n uf (fun _ => b.plot d x) g := by
  refine ⟨h 0, ?_, .of_forall fun p => ?_⟩
  · filter_upwards [tendsto_fst.eventually he] with z hz using Echo.plot hz _
  · have hc : Converges P n uf (fun _ => b.plot d x p) (g p) :=
      ⟨fun z => ((tendsCAt_const tendsto_const_nhds).prodMk tendsCAt_id).andThen
        (h p z), he.mono fun hp => Echo.plot hp p⟩
    exact hc.echo

theorem EchoPlot.recoup {f : Hy (V d → Ground E)} {g : V d → Ground E}
    (h : EchoPlot P d uf @f g)
    (hP : 0 < P) (hd : Ev (b.dim ≤ d)) (hm : b.mesh ≺ 1)
    (hx : ∀ a : Hy (Finset ℕ), Ev (a ⊆ b.axes) →
      Ev (f (vertex a (b.node d)) = vertex a x))
    (z : Hy (V 4)) :
    b.N (x.uncurry z) ≲ 1 := by
  obtain ⟨w, hw⟩ := ev_exists.mp (.of_forall (pack hP z))
  obtain ⟨y, -, hy⟩ := (compact_strip P).exists_near (hw.mono fun hw => hw.2)
  refine Regauge.recoup hd hm
    ((tendsCAt_id.prodMk (tendsCAt_const hy)).andThen (h.tends y))
    (fun a ha => ?_)
  have he : Ev (Echo P (f (vertex a (b.node d)))) :=
    (tendsto_id.prodMk (nodeNear hd hm a ha)).eventually h.ev
  exact filter_all _i =>
    ((¡he) (¡hw).1 z).trans (congrArg (fun u : Ground E => u.uncurry z) (¡(hx a ha)))

end

theorem Echo.fderiv {u : Ground E} (h : Echo P u) {w : V 4} (hw : Shift P w) :
    Function.Periodic (fderiv ℝ u.uncurry) w := by
  intro z
  rw [← fderiv_comp_add_right, funext (h hw)]

theorem Echo.j1 {u : Ground E} (h : Echo P u) : Echo P u.j1 := by
  intro w hw z
  rw [uncurry_j1]
  unfold WJ.j1 grad pd
  rw [h hw z, h.fderiv hw z]

theorem EchoPlot.j1 {f : ι → X → Ground E} {g : X → Ground E}
    (h : EchoPlot P n l f g) (hm : m + 1 ≤ n) :
    EchoPlot P m l (fun i p => (f i p).j1) (fun p => (g p).j1) := by
  refine ⟨fun z => ?_, h.ev.mono fun _ he => he.j1, h.ev_lim.mono fun _ he => he.j1⟩
  simp only [uncurry_j1, WJ.j1]
  refine ((h.of_le (Nat.le_of_succ_le hm)).tends z).prodMk (TendsCAt.pi fun i => ?_)
  exact ((h.tends z).fderiv2 (by exact_mod_cast hm)).clm_apply
    (tendsCAt_const tendsto_const_nhds)

theorem Converges.j1 [l.NeBot] {f : ι → Ground E} {g : Ground E}
    (h : Converges P n l f g) (hm : m + 1 ≤ n) :
    Converges P m l (fun i => (f i).j1) g.j1 :=
  ((h.plot (X := ℝ)).j1 hm).center

end

end Echo

/-!
## Displacement fields and solver gauges
-/

section Spaces

open SmoothBranching.Ultra Stabilization.Branching.Ultra
open scoped SmoothBranching.FastInstances.Normed
open SmoothBranching.Stab.MR Stabilization.Branching.Stab.MR SmoothBranching.Micro Stabilization.Branching.Micro

@[expose] public section

def Vanishes (v : D) : Prop := ∀ t, ∀ x ∈ ballE 0.130, v t x = 0

/-- Fields vanishing on the open complementary region and its
boundary (for continuous fields). -/
def space (P : ℝ) : Submodule ℝ D where
  carrier := {v | Echo P v ∧ Vanishes v}
  zero_mem' := ⟨.zero, fun _ _ _ => rfl⟩
  add_mem' := fun {u v} hu hv =>
    ⟨fun _ hw => (hu.1 hw).add (hv.1 hw), fun t x hx => by
      simp only [Pi.add_apply, hu.2 t x hx, hv.2 t x hx, add_zero]⟩
  smul_mem' := fun c _ hv =>
    ⟨hv.1.smul _, fun t x hx => by simp only [Pi.smul_apply, hv.2 t x hx, smul_zero]⟩

variable {v : D} {P : ℝ}

theorem mem_space : v ∈ space P ↔ Echo P v ∧ Vanishes v := Iff.rfl

theorem closed_space (P : ℝ) : IsClosed {v | v ∈ space P} := by
  simp only [mem_space, Echo, Function.Periodic, Ground.uncurry,
    Vanishes, ofPred_and, ofPred_forall]
  exact (isClosed_iInter fun w => isClosed_iInter fun _ =>
    isClosed_iInter fun z => isClosed_eq (by fun_prop) (by fun_prop)).inter
    (isClosed_iInter fun t => isClosed_iInter fun x =>
      isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const)

variable [RegAPI] {s : ℝ} {j : ℕ}

theorem closed_tri (hs : j + 2 ≤ s) (r : ℝ) :
    IsClosed {v : D | Tri s j univ v r} := by
  simp only [Tri_iff, ofPred_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun hi => WS_closed ?_ _ _ _
  have : (i : ℝ) ≤ j := by exact_mod_cast hi
  linarith

private theorem sep_tri (hs : 2 ≤ s) :
    (Tri s j univ : Gauge D).Separated := by
  intro v hv
  obtain ⟨C, -, h⟩ := Tri_iso (E := V 4) 0
  have hi := h (Tri_of_le hv (by simpa) (Nat.zero_le j))
  rw [mul_zero] at hi
  funext t x
  exact norm_le_zero_iff.mp (Iso_eval hi (mem_univ t) x)

theorem space_cage (hs : j + 2 ≤ s) (r : ℝ) (hr : 0 < r) :
    Gauge.Cage (Tri s j univ) {v | v ∈ space P ∧ Tri s j univ v r} where
  valid := Tri_valid
  sep := sep_tri (by linarith)
  zero := ⟨(space P).zero_mem, Tri_valid.zero_of_nonneg hr.le⟩
  mem := fun _ h => ⟨_, h.2⟩
  complete u hu hc := by
    let l := Ultrafilter.of (atTop : Filter ℕ)
    obtain ⟨v, -, hv⟩ := (WS_compact (show 2 ≤ s by linarith) 0 r).ultrafilter_le_nhds
      (l.map u) (le_principal_iff.mpr
        (Eventually.of_forall (f := (l : Filter ℕ)) (fun i => Tri_ws_zero (hu i).2)))
    change Tendsto u l (𝓝 v) at hv
    refine ⟨v, ((closed_space P).inter (closed_tri hs r)).mem_of_tendsto hv (.of_forall hu),
      fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := hc ε hε
    filter_upwards [eventually_ge_atTop N] with i hi
    exact (closed_tri hs ε).mem_of_tendsto (tendsto_const_nhds.sub hv)
      (Ultrafilter.of_le _ ((eventually_ge_atTop N).mono fun j hj => hN i hi j hj))

/-- Solution operator for a family of linear equations on the
supported periodic fields, with the gain of one derivative. -/
def Invertible (P s : ℝ) (j : ℕ) (L : Hy (D → D)) : Prop :=
  ∃ H : Hy (D →ₗ[ℝ] D), ∀ (r : Hy ℝ) (f : Hy D),
    Ev (f ∈ space P) → f ≺₀g[Tri (s-1) (j+1) univ] r →
    Ev (H f ∈ space P) ∧ H f ≺₀g[Tri s (j+2) univ] r ∧ Ev (L (H f) = f)

local notation "Speed" => Ground (Mat 4 4)

def principal (a : Speed) (v : D) : D :=
  fun t x => -WJ.boxJet (a t x) (v.j2 t x).2

def wave (a : Speed) (B : D →ₗ[ℝ] D) (v : D) : D :=
  principal a v + B v

structure Valid (P : ℝ) (a : Speed) : Prop where
  periodic : Function.Periodic a P
  good : ∀ t x, WJ.GoodA (a t x)
  past : Shop.Past (fun z => (a.uncurry z)⁻¹) univ (fun _ => ballE 0.130)

/-- Robust invertibility with fixed lower order part and varying speed. -/
def Stable (P s : ℝ) (j : ℕ) (a₀ : Speed) (B : D →ₗ[ℝ] D) : Prop :=
  ∀ a : Hy Speed, a - a₀ ≺₀g[Tri s (j+2) univ] 1 → Ev (Valid P a) →
    Invertible P s j (wave a B)

end

end Spaces

/-!
## Base-wave input

An interface for the part of the regauging proof that uses the
high-level linear stability theory.
-/

section Mechanism

@[expose] public section

def coeff (q : U) : Ground (Mat 4 4) :=
  fun t x => Reduced.psym (q t x)

/-- Derivative counts. Displacement is solved in `Tri k (j+2)`. -/
def Counts (m k j : ℕ) : Prop :=
  500000 ≤ m ∧ m = k + 500 ∧ k = j + 60

class Mechanism : Prop where
  valid {m γ k j : ℕ} {P r : ℝ} {e : Setup} {u : U}
    (n : Counts m k j) (hP : 1 ≤ P) (h : Station m γ P r e u) :
    Valid P (coeff u)
  stable {m γ k j : ℕ} {P r : ℝ} {e : Setup} {u : U} {θ : Turf}
    (n : Counts m k j) (hi : m ≤ θ.S)
    (h : Station m γ P r e u) (ha : Armor θ P r e u) :
    1 ≤ P ∧ ∃ B, Stable P k j (coeff u) B ∧
      ∀ v : D, v.Class 2 univ → wave (coeff u) B v = (e.expand 0).aux .x u v

end

end Mechanism

/-!
## Passing from the base speed to that of a perturbed metric

The causal condition required of the speed, for linear inversion
on fields with the support condition, lives entirely in the closed
inner region. Thus among competitors it transfers by equality on
that region.
-/

section Perturb

open SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Stab.MR Stabilization.Branching.Stab.MR
open scoped SmoothBranching.FastInstances.Normed Stabilization.Branching.FastGround

@[expose] public section

set_option synthInstance.maxSize 2048 in
structure Perturb (m γ : ℕ) (P r : ℝ) (e₀ : Setup) (u₀ : U)
    (e : Hy Setup) (u q : Hy U) : Prop where
  period : 1 ≤ P
  base : Station m γ P r e₀ u₀
  station : Ev (Station m γ P r e u)
  candidate : Ev (Candidate m P u q)
  keys : Ev (e₀.Keys e)
  sheet : (e.expand 0).sheet - (e₀.expand 0).sheet ≺₀g[Score m] 1
  field : u - u₀ ≺₀g[Iso m univ] 1
  close : q - u₀ ≺₀g[Iso m univ] 1

variable {m γ k j : ℕ} {P r : ℝ}

section
variable {e : Setup} {u q : U}

theorem Station.cd (h : Station m γ P r e u) : ContDiff ℝ m u.uncurry := by
  simpa using h.hall.profile.cd

theorem Candidate.cd (h : Candidate m P u q) : ContDiff ℝ m q.uncurry := by
  simpa using h.profile.cd

theorem Station.echo (h : Station m γ P r e u) : Echo P u :=
  .mk (fun t _ => h.hall.profile.per t) h.hall.periodic

theorem Candidate.echo (h : Candidate m P u q) : Echo P q :=
  .mk (fun t _ => h.profile.per t) h.periodic

theorem Station.good [ClipAPI] (h : Station m γ P r e u) (z) :
    Reduced.Good (u.uncurry z) :=
  ClipAPI.safe_good (h.ready _ _ trivial)

theorem Station.candidate [ClipAPI] (h : Station m γ P r e u) :
    Candidate m P u u where
  profile := h.hall.profile
  periodic := h.hall.periodic
  good t x := ClipAPI.safe_good (h.ready t x trivial)
  inner _ _ _ := rfl
  vacuum := h.vacuum

private lemma continuous_slice (h : ContDiff ℝ m q.uncurry) (t) :
    Continuous (q t) := by
  simpa [Function.comp_def] using h.continuous.comp
    ((continuous_const (y := t)).tx continuous_id)

theorem Candidate.valid (h : Candidate m P u q) (hs : Station m γ P r e u)
    (hv : Valid P (coeff u)) :
    Valid P (coeff q) where
  periodic := fun t => by
    funext x
    simp only [coeff, h.periodic t]
  good t x := (h.good t x).goodA
  past := by
    refine ⟨hv.past.isClosed, fun z hz hz' => ?_⟩
    have he : q (z 0) (sp z) = u (z 0) (sp z) :=
      (EqOn.closure (fun _ hx => h.inner (z 0) _ hx)
        (continuous_slice h.cd _) (continuous_slice hs.cd _)) hz
    have hp := hv.past.step z hz hz'
    unfold PDE.PastStep at *
    simpa only [Ground.uncurry, coeff, he] using hp

end

theorem Echo.coeff {u : U} (h : Echo P u) : Echo P (coeff u) :=
  fun _ hw z => congrArg Reduced.psym (h hw z)

namespace Perturb

variable {e₀ : Setup} {u₀ : U} {e : Hy Setup} {u q : Hy U}
  (h : Perturb m γ P r e₀ u₀ e u q)
include h

theorem pos : 0 < P := zero_lt_one.trans_le h.period

variable [IsoAPI]

theorem conv_q (hk : k + 2 ≤ m) : Converges P k uf @q u₀ :=
  ⟨fun z => IsoAPI.small_approach hk
      (fun _ (_ : _ ∈ univ) => (h.base.cd.of_le (by exact_mod_cast
        (show k ≤ m by omega))).contDiffAt)
      h.close z trivial, h.candidate.mono fun h => h.echo⟩

theorem converging_coeff [ClipAPI] (hk : k + 2 ≤ m) :
    Converges P k uf (fun _ => coeff q) (coeff u₀) :=
  ⟨fun z => ((h.conv_q hk).tends z).post
    (Reduced.psym_cd contDiffAt_id (h.base.good z)),
    (h.conv_q hk).ev.mono fun _ h => h.coeff⟩

theorem invertible [Mechanism] [ClipAPI] [RegAPI]
    (n : Counts m k j) {B} (hs : Stable P k j (coeff u₀) B) :
    Invertible P k j (wave (coeff q) B) := by
  refine hs _ ?_ ((h.candidate.and h.station).mono
    fun p => p.1.valid p.2 (Mechanism.valid n h.period p.2))
  unfold Counts at n
  have hc := h.converging_coeff (k := k+1) (by omega)
  exact ((hc.small_iso h.pos).iso_tri
    (hc.ev.mono fun _ he => (he.sub hc.echo).per)).tri_of_le le_rfl (by omega)

end Perturb

theorem displacement [IsoAPI] [RegAPI] (n : Counts m k j) {v : Hy D}
    (hv : Ev (v ∈ space P)) (hb : v ≺₀g[Tri k (j+2) univ] 1) :
    Converges P j uf @v 0 := by
  refine ⟨fun z => IsoAPI.small_approach le_rfl (clean_zero («U» := univ)) ?_ z trivial,
    hv.mono fun h => h.1⟩
  simp only [sub_zero]
  unfold Counts at n
  exact (hb.tri_of_le (by exact_mod_cast (show j+2+2 ≤ k by omega)) le_rfl).tri_iso

theorem displacement_class [RegAPI] (n : Counts m k j) {v : D}
    (hv : (Tri k (j+2) univ).mem v) :
    v.Class 5 univ := by
  unfold Counts at n
  obtain ⟨_, hv⟩ := hv
  obtain ⟨w, hw, hc⟩ := Tri_class_rep (k := 5) hv
    (by exact_mod_cast (show 5+3 ≤ k by omega)) (by omega) .univ
  rwa [← show w = v from funext fun _ => hw trivial]
end

end Perturb

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge
