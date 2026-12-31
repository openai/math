module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegWaveUltra
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge.Force
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring.WiringAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.StabPhiCross
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Descent
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Nonlinear estimates and contraction principle

First prove the two-dimensional cube bound `force_bounds`. Then
turn to an abstract solver requiring two-dimensional cube bounds,
and specialize our estimate to the squares it requires.
-/

set_option autoImplicit false

noncomputable section

open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open _root_.Set _root_.Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Topology _root_.Matrix Matrix.Norms.Elementwise
  SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)
local notation "D" => Ground (V 4)

/-!
## Evaluation at displaced points

We compose a very regular field (environment/settings in the
application) with a change of coordinates of wave regularity,
on cubes. We use the Moser estimate `box_ws_comp_growth`, which has
the *same* outer function across the cube: to achieve this we
interpolate the outer field by a smooth plot and add plot parameters
among the arguments. Localize the inner argument in time, then
spread by periodicity.
-/

section Shift
open SmoothBranching.Ultra.Extensions

open SmoothBranching.Ultra Stabilization.Branching.Ultra
open scoped SmoothBranching.FastInstances.Normed Stabilization.Branching.FastGround

open SmoothBranching.Micro Stabilization.Branching.Micro SmoothBranching.Gauge SmoothBranching.Stab.MR Stabilization.Branching.Stab.MR

section Spread
variable {F : Type} [AddCommGroup F] {P : ℝ} {k : ℕ}

private def window (P : ℝ) (k : ℕ) : Set ℝ := Icc (-k : ℝ) (P + k)

private lemma spread {p : Gauge F} {f : ℝ → F} {r : ℝ} (hP : 0 < P)
    (hf : Function.Periodic f P)
    (h : p.cube k (window P k) f r) : p.cube k univ f r := by
  refine ⟨h.1, fun b hd t ht _ => ?_⟩
  obtain ⟨m, ⟨hl, hr⟩⟩ := (existsUnique_add_zsmul_mem_Ico hP (vertex ∅ t) 0).exists
  have hw : b.At (t + m • P ∈ window P k) := by
    rw [Box.At, onCube_iff]
    intro a ha
    have hb : |vertex a t - vertex ∅ t| ≤ k := calc
      _ ≤ b.mesh * b.osc t := Box.vertex_sub_le_mesh_osc ha t
      _ ≤ 1 * (b.dim * 1) := mul_le_mul b.mesh_le_one ht.osc_le (b.osc_nonneg _) zero_le_one
      _ ≤ _ := by simpa using hd
    rw [abs_le] at hb
    change vertex a t + m • P ∈ Icc (-k : ℝ) (P + k)
    constructor <;> linarith only [hb, hl, hr]
  simpa only [hf.zsmul m _] using h.2 b hd _ (ht.add_const _) hw

private lemma spread_box [Module ℝ F] {p : Gauge F} {b : Hy Box}
    {f : HC (ℝ → F)} (hP : 0 < P)
    (hf : Ev (b.At (Function.Periodic f P)))
    (h : f ≲g[(p.cube k (window P k)).box b] 1) :
    f ≲g[(p.cube k univ).box b] 1 := by
  refine h.map (hf.mono fun hp r hr a ha => spread hP ?_ (hr a ha))
  exact ha.coeff_mem (fun v => Function.Periodic v P)
    (fun h g => h.sub g) (fun h r => h.smul r) hp

end Spread

variable {b : Hy Box} {d : ℕ}

private lemma clock_cube (j : ℕ) {T : Set ℝ} (hT : IsCompact T) :
    (ofNorm.cube j T).mem (fun t => t) := by
  obtain ⟨c, hc⟩ := hT.isBounded.exists_norm_le
  refine ⟨max 1 c, ofNorm_valid.cube_coeff_iff.mpr
    ⟨zero_le_one.trans (le_max_left ..), fun a _ t ht h => ?_⟩⟩
  apply box_coeff _ (Subset.rfl)
  exact (ht.mono (le_max_left ..)).box (fun i hi => (hc _ (h hi)).trans (le_max_right ..))

private lemma clock_ws [RegAPI] (k j : ℕ) {T : Set ℝ} (hT : IsCompact T) :
    (fun t _ => t) ≲g[(WS k j T).box b] 1 := by
  refine GBound.box_rg_ws (GBound.const_box ?_ Rg_valid.evValid b)
    (.of_forall fun _ _ _ _ _ => rfl)
  obtain ⟨r, hr⟩ := clock_cube j hT
  exact Rg_valid.bound_const
    ⟨r, cube_flip ((ofNorm_valid.cube ..).cube_const hr)⟩

private lemma node_ws [RegAPI] (k j : ℕ) (T : Set ℝ)
    (hd : Ev (b.dim ≤ d)) :
    (fun _ _ => b.node d) ≲g[(WS k j T).box b] 1 := by
  refine GBound.box_rg_ws ?_ (.of_forall fun _ _ _ _ _ => rfl)
  refine (gbound_box_of_N (Budget.base.of_bound (nodeBound hd))).map (.of_forall fun _ h => ?_)
  exact box_cube_flip.mpr (((ofNorm_valid.cube ..).box _).cube_const
    (box_cube_flip.mpr ((ofNorm_valid.box _).cube_const h)))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

private lemma grid_shift (x : V 3) : ∃ k, grid k + x ∈ Icc 0 1 := by
  refine ⟨-fun i => ⌊x i⌋, ?_⟩
  rw [add_comm, grid_neg]
  exact ⟨fun _ => Int.fract_nonneg _, fun _ => (Int.fract_lt_one _).le⟩

private lemma growth
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Hy (V 3 × E → F)} {g : V 3 × E → F}
    (hp : Ev (∀ v, TPer (fun x => G (x, v))))
    (ht : ∀ z, TendsCAt n uf @G g z) :
    TorGrowth .base n G := by
  refine ⟨hp, fun x v hv => ?_⟩
  obtain ⟨k, hk⟩ := ev_exists.mp (.of_forall (grid_shift x))
  obtain ⟨a, -, ha⟩ := isCompact_Icc.exists_near hk
  obtain ⟨c, -, hc⟩ := Budget.bound_base.mp hv
  simp only [abs_norm, abs_one, mul_one] at hc
  obtain ⟨e, he⟩ := exists_near_of_norm_le hc
  have hj : JetAt .base n 1 G ((grid k, 0) + (x, v)) := by
    simp only [Prod.mk_add_mk, zero_add]
    exact (ht _).jetAt (ha.prodMk he)
  refine (hj.comp_add_left _).congr (hp.mono fun h => .of_forall ?_)
  rintro ⟨y, w⟩
  dsimp only
  rw [add_comm, Prod.mk_add_mk, add_zero]
  exact (h w y k).symm

private abbrev Input (d : ℕ) := ℝ × V d × V 4

private def readout (g : V d → Ground F) (z : V 3 × Input d) :=
  (g z.2.2.1).uncurry (tx z.2.1 z.1 + z.2.2.2)

variable {f : HC (Ground F)}

private lemma readout_growth {g : V d → Ground F} (ht : Plots b n f g)
    (hf : Ev (b.At (f.Per univ))) :
    TorGrowth .base n (readout (b.plot d f)) := by
  refine growth (g := readout g) ?_ (fun z => ?_)
  · refine hf.mono fun h => ?_
    rintro ⟨t, p, v⟩ x k
    simp only [readout, uncurry_plot]
    refine Box.plot_apply_eq d (fun _ hi => ?_) p
    simp only [Ground.uncurry, Pi.add_apply, sp_add, sp_tx, add_right_comm x (grid k)]
    exact h hi _ trivial _ k
  · exact ((contDiffAt_snd.snd.fst.prodMk
      ((contDiffAt_snd.fst.tx contDiffAt_fst).add contDiffAt_snd.snd.snd)).tendsCAt).andThen
      (ht _ _)

variable [FiniteDimensional ℝ F] [RegAPI] [MoserAPI] [IsoAPI]
  {P : ℝ} {v : HC (Ground (V 4))} {m k j : ℕ}

private lemma ws_shift (hP : 0 < P)
    (hd : Ev (b.dim ≤ d)) (hf : f ≲g[(Iso m univ).box b] 1)
    (hf₁ : Ev (b.At (f.Per univ))) (hf₂ : Ev (b.At (Function.Periodic f P)))
    (hv : v ≲g[(WS k j univ).box b] 1) (hv₂ : Ev (b.At (Function.Periodic v P)))
    (hk : 3 ≤ k) (hm : k + (d + j) + 2 ≤ m) :
    (fun t x => f.uncurry (tx t x + v t x)) ≲g[(WS k j univ).box b] 1 := by
  refine spread_box hP ?_ ?_
  · refine (hf₂.and hv₂).mono fun h _ ha t => ?_
    funext x
    dsimp only
    rw [h.2 ha t]
    simp only [Ground.uncurry, Pi.add_apply, tx_zero, sp_add, sp_tx,
      add_right_comm t P, h.1 ha _]
  obtain ⟨g, hg⟩ := plots_some hd hm hf
  have hc := clock_ws (b := b) k j (show IsCompact (window P j) from isCompact_Icc)
  have hi := hc.box_ws_prod ((node_ws k j _ hd).box_ws_prod
    (hv.box_ws_mono (.of_forall (fun _ => trivial))))
  have hr : 5/2 < (k : ℝ) := by exact lt_of_lt_of_le (by norm_num) (Nat.cast_le.mpr hk)
  have hgrow := readout_growth hg hf₁
  refine (hi.box_ws_comp_growth hi hr le_rfl (.const _) hd
    (by rwa [Nat.ceil_natCast])).box_congr ?_
  exact hd.mono fun h _ hi => by
    simp only [readout, Box.plot_node h f hi]

/-- Composition of high-isotropic field with a wave-regular
displacement, on cubes of bounded dimension. -/
theorem tri_shift (hP : 0 < P)
    (hd : Ev (b.dim ≤ d)) (hf : f ≲g[(Iso m univ).box b] 1)
    (hf₁ : Ev (b.At (f.Per univ))) (hf₂ : Ev (b.At (Function.Periodic f P)))
    (hv : v ≲g[(Tri k j univ).box b] 1) (hv₂ : Ev (b.At (Function.Periodic v P)))
    (hk : j + 3 ≤ k) (hm : k + d + 2 ≤ m) :
    (fun t x => f.uncurry (tx t x + v t x)) ≲g[(Tri k j univ).box b] 1 := by
  refine GBound.box_tri_of_ws fun i hi => ?_
  have hw := hv.box_tri_ws le_rfl hi
  rw [← Nat.cast_sub (show i ≤ k by omega)] at hw ⊢
  exact ws_shift hP hd hf hf₁ hf₂ hw hv₂ (by omega) (by omega)

end Shift

/-!
## Soft compactness of two-dimensional cubes

Being `Traced` means having a convergent plot through the
vertices with prescribed center limit. This bookkeeping device
suffices both for recovering cube bounds and for keeping track of
where we can use smooth composition.
-/

section Trace

open SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Stab.MR Stabilization.Branching.Stab.MR
open scoped SmoothBranching.FastInstances.Normed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : ℝ} {b : Hy Box} {n m : ℕ}
  {x : HC (Ground E)} {u : Ground E}

section

structure Mesh (P : ℝ) (b : Hy Box) : Prop where
  pos : 0 < P
  dim : Ev (b.dim ≤ 2)
  fine : b.mesh ≺ 1

def Traced (P : ℝ) (b : Hy Box) (n : ℕ)
    (x : HC (Ground E)) (u : Ground E) : Prop :=
  ∃ f : Hy (V 2 → Ground E), ∃ g : V 2 → Ground E,
    EchoPlot P n uf @f g ∧ g 0 = u ∧
    ∀ a : Hy (Finset ℕ), Ev (a ⊆ b.axes) →
      Ev (f (vertex a (b.node 2)) = vertex a x)

namespace Traced

theorem of_box [IsoAPI] [FiniteDimensional ℝ E]
    (mesh : Mesh P b) (hm : n+2 ≤ m)
    (hx : x ≲g[(Iso m univ).box b] 1)
    (he : Ev (b.At (Echo P x)))
    (hv : Ev (vertex ∅ x = u))
    (hu : ContDiff ℝ n u.uncurry) :
    Traced P b n x u := by
  have ht : Approach n univ uf (fun _ => vertex ∅ x) u := by
    intro z _
    exact (hu.contDiffAt.tendsCAt (l := uf) (x := z)).congr
      ((tendsto_fst.eventually hv).mono fun _ hi => by rw [← hi]) .rfl
  obtain ⟨g, hg, hp⟩ := plots mesh.dim hm hx ht
  exact ⟨_, g, hp.echoPlot he, hg, fun _ ha => recover mesh.dim ha _⟩

theorem j1 (hx : Traced P b n x u) (hm : m+1 ≤ n) :
    Traced P b m x.j1 u.j1 := by
  obtain ⟨f,g,h,rfl,hf⟩ := hx
  exact ⟨_, _, h.j1 hm, rfl, fun a ha => (hf a ha).mono fun he => congrArg Ground.j1 he⟩

private def pair {E F : Type} (u : Ground E) (v : Ground F) : Ground (E × F) :=
  fun t z => (u t z, v t z)

theorem prod {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {y : HC (Ground F)} {v}
    (hx : Traced P b n x u) (hy : Traced P b n y v) :
    Traced P b n (fun t z => (x t z, y t z)) (fun t z => (u t z, v t z)) := by
  obtain ⟨f,g,h,rfl,hf⟩ := hx
  obtain ⟨f',g',h',rfl,hf'⟩ := hy
  refine ⟨fun a => pair (f a) (f' a), fun a => pair (g a) (g' a), ?_, rfl,
    fun a ha => ((hf a ha).and (hf' a ha)).mono fun p => congrArg₂ pair p.1 p.2⟩
  exact ⟨fun z => (h.tends z).prodMk (h'.tends z),
    (h.ev.and h'.ev).mono (fun _ p _ hw z => Prod.ext (p.1 hw z) (p.2 hw z)),
    (h.ev_lim.and h'.ev_lim).mono (fun _ p _ hw z => Prod.ext (p.1 hw z) (p.2 hw z))⟩

theorem shove {q : HC U} {q₀} {v : HC D}
    (hq : Traced P b n q q₀) (hv : Traced P b n v 0)
    (hP : 0 < P) (hg : ∀ z, Reduced.Good (q₀.uncurry z)) (hm : m+1 ≤ n) :
    Traced P b m (shove q v) q₀ := by
  obtain ⟨f,g,h,rfl,hf⟩ := hq
  obtain ⟨f',g',h',hg',hf'⟩ := hv
  exact ⟨_, _, h.shove h' hg' hP hg hm, by rw [hg', shove_zero hg],
    fun a ha => ((hf a ha).and (hf' a ha)).mono fun p => congrArg₂ Regauge.shove p.1 p.2⟩

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma nodes (mesh : Mesh P b) {R : Ground E → Prop}
    {f : Hy (V 2 → Ground E)}
    (hx : ∀ a : Hy (Finset ℕ), Ev (a ⊆ b.axes) →
      Ev (f (vertex a (b.node 2)) = vertex a x))
    (hf : ∀ᶠ z in uf ×ˢ 𝓝 0, R (@f z.1 z.2)) :
    Ev (b.At (R x)) := by
  simp only [Box.At, onCube_iff, ev_forall, ev_imp]
  intro a ha
  have hr := (tendsto_id.prodMk (nodeNear mesh.dim mesh.fine a ha).tendsto).eventually hf
  exact ((hx a ha).and hr).mono fun p => (congrArg R p.1).mp p.2

variable (hx : Traced P b n x u) (mesh : Mesh P b)
include hx mesh

theorem echo : Ev (b.At (Echo P x)) := by
  obtain ⟨_,_,h,_,hf⟩ := hx
  exact nodes mesh hf h.ev

theorem cd : Ev (b.At (ContDiff ℝ n x.uncurry)) := by
  obtain ⟨_,_,h,_,hf⟩ := hx
  exact nodes mesh (R := fun y => ContDiff ℝ n y.uncurry) hf (h.trace.ev_cd mesh.pos)

theorem recoup (hn : 2 ≤ n) (z : Hy (V 4)) : b.N (x.uncurry z) ≲ 1 := by
  obtain ⟨_,_,h,_,hf⟩ := hx
  exact (h.of_le hn).recoup mesh.pos mesh.dim mesh.fine hf z

theorem compact [FiniteDimensional ℝ E] {A : Set E}
    (hA : ∀ z, A ∈ 𝓝 (u.uncurry z)) :
    ∃ K, IsCompact K ∧ K ⊆ A ∧ Ev (b.At (∀ z, x.uncurry z ∈ K)) := by
  obtain ⟨f,g,h,rfl,hf⟩ := hx
  obtain ⟨K,hK,hi,hs⟩ := exists_compact_between
    ((compact_strip P).image h.trace.cd.continuous) isOpen_interior
    (image_subset_iff.mpr (fun z _ => mem_interior_iff_mem_nhds.mpr (hA z)))
  refine ⟨K,hK, hs.trans interior_subset, nodes mesh (R := fun y => ∀ z, y.uncurry z ∈ K) hf
    (h.trace.ev_range mesh.pos (fun z => ?_))⟩
  obtain ⟨w,hw,hz⟩ := pack mesh.pos z
  exact mem_interior_iff_mem_nhds.mp (hi ⟨_, hz, h.trace.echo hw z⟩)

end Traced
end

end Trace

/-!
## Nonlinear cube estimate

Main estimate for contraction. In `force`:

* all local dependence (the payload) is only on first jets;
* the settings are computed from the shoved field. To estimate
  settings to high order we only need low control ("touch") of the
  shoved field; this uses that the local settings do not depend on
  the metric, and sensor feedback only asks for low derivatives.
  We get the needed control from plots.
* Consequently settings come with bounds at *higher* regularity,
  enough that evaluating them at displaced points costs nothing at
  the desired orders.
-/

section ForceBounds

open SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Stab.MR Stabilization.Branching.Stab.MR Stabilization.Branching.Ha.Wiring
open scoped SmoothBranching.FastInstances.Normed Stabilization.Branching.FastGround

variable {m k j : ℕ} {P : ℝ} {b : Hy Box}

private lemma touch {x : HC U} {u : U} (h : Traced P b 3 x u)
    (mesh : Mesh P b) :
    Touch .base b univ x 1 where
  cd := (h.cd mesh).mono fun h _ ha _ _ =>
    ((h ha).of_le (by decide)).contDiffAt
  jet z _ :=
    (gbound_box_ofNorm_iff (.of_le (.const 2) mesh.dim)).mpr
      (Budget.bound_base.mpr ((h.j1 (m := 2) le_rfl).recoup mesh le_rfl z))

private lemma env_bound [Wiring.API] {x : HC U} {u : U} (h : Traced P b 3 x u)
    (mesh : Mesh P b) (hg : ∀ z, Reduced.Good (u.uncurry z))
    {base : Hy Setup} {s} (hm : Mix .base b k base s) :
    s.env x ≲g[(Iso k univ).box b] 1 := by
  refine hm.env ?_ (touch h mesh) (.of_forall Time.univ)
  obtain ⟨K, hK, he⟩ := (hm.envBase_safe (R := univ)).compact
  obtain ⟨L, hL, hgood, hl⟩ :=
    (h.j1 (m := 2) le_rfl).compact (A := {p | Reduced.Good p.1}) mesh
      (fun z => (continuousAt_fst (p := u.j1.uncurry z)).preimage_mem_nhds
        (Reduced.isOpen_good.mem_nhds (hg z)))
  exact ⟨.of_forall (fun _ => subset_univ _),
    _, hK.prod hL, fun _ hp => Reduced.C_cd contDiffAt_id (hgood hp.2),
    (he.and hl).mono fun p _ ha z hz => ⟨p.1 ha z hz, p.2 ha z⟩⟩

private lemma compact_iso {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x : HC (Ground E)} (h : x ≲g[(Iso k univ).box b] 1) :
    ∃ K, IsCompact K ∧ Ev (b.At (∀ z ∈ univ, x.uncurry z ∈ K)) :=
  SafeValues.compact (fun _ ha z _ => Budget.bound_base.mp (gbound_ofNorm_iff.mp
    ((box_value h (z := z) (.of_forall trivial)).vertex ha)))

/-- Echoing, bounded cube in the lower (displacement) wave norm;
the vertex at empty agrees with the prescribed center. -/
structure Series {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ℝ) (b : Hy Box) (k j : ℕ) (x : HC (Ground E)) (u : Ground E) : Prop where
  cd : ContDiff ℝ 4 u.uncurry
  center : Ev (vertex ∅ x = u)
  echo : Ev (b.At (Echo P x))
  bound : x ≲g[(Tri k (j+2) univ).box b] 1

variable [RegAPI] [IsoAPI]
  (n : Counts m k j) (mesh : Mesh P b)
include n mesh

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {x : HC (Ground E)} {u} (h : Series P b k j x u)
include h

private lemma Series.traced : Traced P b 4 x u := by
  unfold Counts at n
  exact .of_box mesh le_rfl
    (h.bound.box_tri_of_le (by exact_mod_cast (show 4+2+2 ≤ k by omega))
      (by omega)).box_tri_iso h.echo h.center (by simpa using h.cd)

private lemma Series.jet :
    x.j1 ≲g[(Tri (k-1) (j+1) univ).box b] 1 :=
  h.bound.box_tri_j1 (((h.traced n mesh).cd mesh).mono fun h _ ha _ _ _ =>
    ((h ha).of_le (by decide)).contDiffAt) (.of_forall .univ)

end

variable {q : HC U} {v : HC D} {u}
  (hq : Series P b k j q u) (hv : Series P b k j v 0)
  (hg : ∀ z, Reduced.Good (u.uncurry z))
include hq hv hg

private lemma payload_compact :
    ∃ K, IsCompact K ∧ K ⊆ {x | Allowed x} ∧
      Ev (b.At (∀ z, (payload q v).uncurry z ∈ K)) := by
  have ht : Traced P b 3 (payload q v) (payload u 0) :=
    ((hq.traced n mesh).j1 le_rfl).prod ((hv.traced n mesh).j1 le_rfl)
  refine ht.compact mesh (fun z => Allowed.nhds ?_)
  change Framed (u.uncurry z) ((0 : D).j1.uncurry z)
  rw [j1_zero]
  exact .zero (hg z)

variable [Wiring.API] {e : HC Setup} {base : Hy Setup}
  (hm : Mix .base b (k+4) base (e.expand 0))
  (hw : Ev (b.At (Wired P e)))
include hm hw

private lemma settings_bounds :
    settings e q v ≲g[(Iso (k+4) univ).box b] 1 ∧ Ev (b.At (Echo P (settings e q v))) := by
  have hp := (hq.traced n mesh).shove (hv.traced n mesh) mesh.pos hg (m := 3) le_rfl
  exact ⟨env_bound hp mesh hg hm, (hw.and (hp.echo mesh)).mono
    fun p _ ha => (p.1 ha).settings_echo (p.2 ha)⟩

theorem force_bounds [Micro.MoserAPI] :
    force e q v ≲g[(Tri (k-1) (j+1) univ).box b] 1 := by
  obtain ⟨K,hK,ha,hp⟩ := payload_compact n mesh hq hv hg
  obtain ⟨hs,he⟩ := settings_bounds n mesh hq hv hg hm hw
  obtain ⟨L,hL,hl⟩ := compact_iso hs
  have hx : payload q v ≲g[(Tri (k-1) (j+1) univ).box b] 1 :=
    (hq.jet n mesh).box_tri_prod (hv.jet n mesh)
  unfold Counts at n
  have hy : shifted (settings e q v) v ≲g[(Tri k (j+2) univ).box b] 1 :=
    tri_shift mesh.pos mesh.dim hs (he.mono fun p _ ha => (p ha).per)
      (he.mono fun p _ ha => (p ha).periodic) hv.bound
      (hv.echo.mono fun p _ ha => (p ha).periodic) (by omega) le_rfl
  refine GBound.box_tri_of_ws (fun i hi => ?_)
  refine ((hx.box_tri_prod (hy.box_tri_of_le (by linarith) (by omega))).box_tri_ws le_rfl hi
    ).box_ws_comp (L := density) ?_ mesh.dim (hK.prod hL) ?_ (fun _ h => density_cd (ha h.1))
  · have : (i : ℝ) + 4 ≤ k := by exact_mod_cast (show i + 4 ≤ k by omega)
    linarith
  · exact (hp.and hl).mono fun p _ h t _ x =>
      ⟨by simpa using p.1 h (tx t x), p.2 h _ trivial⟩

end ForceBounds

/-!
## A solver using a frozen lower-order term

Abstract version of the tiny contraction argument. All bounds here
are in the base budget. We have a nonlinear map `N`; its derivative
at 0 and at base parameters is `B`. Cube bounds imply small
Lipschitz constant of `v ↦ B v - N v`, even with perturbed
parameters. Then we compose with a linear solution operator and
find a fixed point.

The domain and target are equipped with *different* gauges. We do
not need differentiability in spaces of fields: only directional
derivatives in an auxiliary topology in which target balls are
closed (pointwise convergence in the application).
-/

section Contraction

open SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ultra.Cross

public structure Tiny (r : Hy ℝ) : Prop where
  pos : Ev (0 < r)
  small : r ≺ 1

variable {r : Hy ℝ}

public lemma Tiny.step (h : Tiny r) : Step r := Step.of_tiny h.pos h.small

public lemma tiny_shrink : ∀ᶠ r in shrink .base, Tiny r :=
  (shrink_ty _).mono fun _ h => ⟨h.1.mono (fun h => h.1), h.2.strict⟩

variable {E : Type} [AddCommGroup E] [Module ℝ E]
  {p q : Gauge E} {S : Submodule ℝ E} {v w : Hy E}

private lemma tiny_radius (hp : p.Valid) (hv : v ≺₀g[p] 1) :
    ∃ r : Hy ℝ, Tiny r ∧ Ev (p v (r / 2)) := by
  obtain ⟨h, hs, ht, hb⟩ := hv.step
  simp only [mul_one] at hb
  obtain ⟨c, hc, hc'⟩ := hp.evValid.bound_iff.mp hb
  refine ⟨2*c*h, ⟨hs.mono (fun h => mul_pos (by positivity) h.1),
    (Bound.const_mul _ .rfl).trans_strict ht.strict⟩, ?_⟩
  filter_upwards [hc', hs] with i hi hs
  rw [abs_of_pos hs.1] at hi
  convert hi using 1
  ring

omit [AddCommGroup E] [Module ℝ E] in
private lemma Tiny.gsmall (hr : Tiny r) (hv : v ≲g[p] r) : v ≺₀g[p] 1 :=
  hv.trans_rel (Budget.little_base.mpr hr.small.little)

private lemma fixed (hp : p.Valid)
    (cage : ∀ r > 0, Gauge.Cage p {x | x ∈ S ∧ p x r}) {f : Hy (E → E)}
    (maps : ∀ v : Hy E, Ev (v ∈ S) → v ≺₀g[p] 1 → Ev (f v ∈ S) ∧ f v ≺₀g[p] 1)
    (lip : ∀ v w : Hy E, Ev (v ∈ S) → Ev (w ∈ S) → v ≺₀g[p] 1 → w ≺₀g[p] 1 →
      ∀ r : Hy ℝ, Tiny r → w - v ≲g[p] r → f w - f v ≺₀g[p] r) :
    ∃ v : Hy E, Ev (v ∈ S) ∧ v ≺₀g[p] 1 ∧ Ev (f v = v) := by
  obtain ⟨r, hr, hz⟩ := tiny_radius hp (maps 0 (.of_forall S.zero_mem) hp.evValid.zero).2
  let K : Hy (Set E) := {x | x ∈ S ∧ p x r}
  have hm : Ev (∀ v ∈ K, f v ∈ S) :=
    ev_forall.mpr fun v => ev_imp.mpr fun hv =>
      (maps v (hv.mono fun h => h.1)
        (hr.gsmall (.of_ball (hv.mono fun h => h.2)))).1
  have hl : Ev (∀ x ∈ K, ∀ y ∈ K, ∀ k ∈ Ioc (0 : ℝ) (2*r),
      p (x-y) k → p (f x - f y) (k/2)) := by
    simp only [ev_forall, ev_imp]
    intro x hx y hy k hk hxy
    have hkt : Tiny k :=
      ⟨hk.mono (fun h => h.1),
       (Bound.of_le (hk.mono fun h => h.1.le) (hk.mono fun h => h.2)).trans_strict
         ((Bound.const_mul _ .rfl).trans_strict hr.small)⟩
    have h := lip y x (hy.mono fun h => h.1) (hx.mono fun h => h.1)
      (hr.gsmall (.of_ball (hy.mono fun h => h.2)))
      (hr.gsmall (.of_ball (hx.mono fun h => h.2))) k hkt (.of_ball hxy)
    filter_upwards [hp.evValid.little_iff.mp h (1/2) (by norm_num), hkt.pos] with i hi hi'
    simpa only [abs_of_pos hi', one_div, inv_mul_eq_div] using hi
  have hx : Ev (∃ x ∈ K, f x = x) := by
    filter_upwards [hr.pos, hm, hl, hz] with i hr hm hl hz
    have hc : Gauge.Cage p K := cage r hr
    have hd : Gauge.Descent p K f := by
      refine hc.descent (fun x hx => ⟨hm x hx, ?_⟩) (fun _ h => h.2) hl
      have h := hl x hx 0 hc.zero r ⟨hr, by linarith⟩ (by simpa using hx.2)
      simpa using hp.add h hz
    obtain ⟨x, hx, he, -⟩ := hd.reach
    exact ⟨x, hx, he⟩
  obtain ⟨x, hx⟩ := ev_exists.mp hx
  exact ⟨x, hx.mono (fun h => h.1.1),
    hr.gsmall (.of_ball (hx.mono fun h => h.1.2)), hx.mono fun h => h.2⟩

/-- The only nonlinear estimates the solver needs: bounded images
of two-dimensional boxes based at zero. -/
@[expose] public def Boxed (p q : Gauge E) (S : Submodule ℝ E)
    (F : HC (E → E)) (h k : Hy ℝ) : Prop :=
  ∀ x : HC E, Ev (c00 x = 0) → Ev ((two h k).At (x ∈ S)) →
    x ≲g[p.box (two h k)] 1 → F x ≲g[q.box (two h k)] 1

variable [TopologicalSpace E]

public structure Estimates (p q : Gauge E) (S : Submodule ℝ E)
    (B : E →ₗ[ℝ] E) (N₀ : E → E) (N : Hy (E → E)) : Prop where
  source : p.Valid
  target : q.Valid
  closed (r : ℝ) : IsClosed {x | q x r}
  zero : N₀ 0 = 0
  slope : ∀ v ∈ S, p.mem v →
    Tendsto (fun t : ℝ => t⁻¹ • (N₀ (t • v) - N₀ ((0 : ℝ) • v))) (𝓝[>] 0) (𝓝 (B v))
  base (r : Hy ℝ) : Tiny r → Boxed p q S N₀ r r
  mixed : ∀ᶠ h in shrink .base, ∀ k : Hy ℝ, Tiny k →
    Boxed p q S (quad N₀ N N₀ N) h k

namespace Estimates

variable {B : E →ₗ[ℝ] E} {N₀ : E → E} {N : Hy (E → E)}
  (e : Estimates p q S B N₀ N)

include e

private lemma tiny_zero : N 0 ≺₀g[q] 1 := by
  obtain ⟨h, hm, ht⟩ := (e.mixed.and tiny_shrink).exists
  have hc := hm h ht 0 (.of_forall rfl) (.of_forall fun _ => S.zero_mem)
    ((e.source.evValid.box _).zero)
  have hd : h⁻¹ • (N 0 - N₀ 0) ≲g[q] 1 := hc.horizontal ht.step
  rw [e.target.evValid.unscale ht.step.ne] at hd
  simp only [mul_one, e.zero, sub_zero] at hd
  exact ht.gsmall hd

private lemma compare (hv : Ev (v ∈ S)) (hw : Ev (w ∈ S))
    (hv' : v ≺₀g[p] 1) (hr : Tiny r) (hd : w - v ≲g[p] r) :
    N w - N v - N₀ (w - v) ≺₀g[q] r := by
  obtain ⟨h, hm, ht, hvh⟩ :=
    (e.mixed.and (tiny_shrink.and (g_little_iff_shrink.mp hv'))).exists
  have hx : quad 0 v (w - v) w ≲g[p.box (two h r)] 1 := by
    refine e.source.evValid.from_quad ht.step hr.step e.source.evValid.zero ?_ ?_ ?_
    · simpa only [sub_zero] using (e.source.evValid.unscale ht.step.ne).mpr hvh
    · simpa only [sub_zero, e.source.evValid.unscale hr.step.ne, mul_one]
    · simp only [sub_zero, sub_self, smul_zero]
      exact e.source.evValid.zero
  have hs : Ev ((two h r).At (quad 0 v (w - v) w ∈ S)) := by
    filter_upwards [hv, hw] with i hv hw
    exact Cross.all S.zero_mem hv (S.sub_mem hw hv) hw
  have hy := (hm r hr _ (.of_forall rfl) hs hx).mixed ht.step hr.step
  change h⁻¹ • (r⁻¹ • (N w - N v) - r⁻¹ • (N₀ (w - v) - N₀ 0)) ≲g[q] 1 at hy
  simp only [e.zero, sub_zero, ← smul_sub, e.target.evValid.unscale ht.step.ne,
    e.target.evValid.unscale hr.step.ne, mul_one] at hy
  exact hy.trans_rel (Budget.little_base.mpr
    (by simpa using (Bound.refl r).mul_little ht.small.little))

variable [ContinuousSub E] [ContinuousConstSMul ℝ E]

private lemma taylor (hv : Ev (v ∈ S)) (hb : v ≲g[p] 1) (hr : Tiny r) :
    N₀ (r • v) - r • B v ≺₀g[q] r := by
  have hq : N₀ (r • v) - N₀ ((0 : ℝ) • v) - r • B v ≲g[q] r^2 * 1 := by
    refine e.target.evValid.taylor_box (f := fun t => N₀ (t • v)) (.of_forall e.closed)
      ((hv.and hb.mem).mono fun h => e.slope _ h.1 h.2) hr.step ?_
    intro t ht
    have tiny : Tiny t :=
      ⟨ht.mono (fun h => h.1),
       (Bound.of_le (ht.mono fun h => h.1.le) (ht.mono fun h => h.2)).trans_strict hr.small⟩
    refine e.base _ tiny (quad 0 t t (t+t) • v) (.of_forall (zero_smul ℝ v)) ?_ ?_
    · exact hv.mono fun hv _ _ => S.smul_mem _ hv
    · refine GBound.of_quad
        (e.source.evValid.double_step tiny.step e.source.evValid.zero hb)
        (.of_forall (zero_smul ℝ v).symm)
        (.of_forall (zero_add _))
        (.of_forall (zero_add _))
        (.of_forall (zero_add _))
  simp only [zero_smul, e.zero, sub_zero, sq, mul_one] at hq
  exact hq.trans_rel (Budget.little_base.mpr
    (by simpa using (Bound.refl r).mul_little hr.small.little))

private lemma lip (hv : Ev (v ∈ S)) (hw : Ev (w ∈ S))
    (hv' : v ≺₀g[p] 1) (hr : Tiny r) (hd : w - v ≲g[p] r) :
    B w - N w - (B v - N v) ≺₀g[q] r := by
  have hd' : r⁻¹ • (w - v) ≲g[p] 1 := by
    simpa only [e.source.evValid.unscale hr.step.ne, mul_one]
  have ht := e.taylor
    ((hw.and hv).mono fun h => S.smul_mem _ (S.sub_mem h.1 h.2)) hd' hr
  refine (e.target.evValid.neg
    (e.target.evValid.add ht (e.compare hv hw hv' hr hd))).congr ?_
  filter_upwards [hr.step.ne] with i hi
  rw [← B.map_smul, smul_inv_smul₀ hi, B.map_sub]
  abel

private lemma tiny (hv : Ev (v ∈ S)) (hv' : v ≺₀g[p] 1) :
    B v - N v ≺₀g[q] 1 := by
  obtain ⟨r, hrp, hrs, hd⟩ := hv'.step
  have hr : Tiny r := ⟨hrp.mono (fun h => h.1), hrs.strict⟩
  have h0 : B 0 - N 0 ≺₀g[q] 1 := by
    simpa using e.target.evValid.neg e.tiny_zero
  have hl := e.lip (.of_forall S.zero_mem) hv e.source.evValid.zero hr
    (by simpa using hd)
  simpa using e.target.evValid.add (hr.gsmall hl.bound) h0

public theorem solve
    (cage : ∀ r > 0, Gauge.Cage p {x | x ∈ S ∧ p x r})
    (support : ∀ v : Hy E, Ev (v ∈ S) → v ≺₀g[p] 1 → Ev (B v - N v ∈ S))
    (L : Hy (E → E)) (H : Hy (E →ₗ[ℝ] E))
    (solve : ∀ (r : Hy ℝ) (y : Hy E), Ev (y ∈ S) → y ≺₀g[q] r →
      Ev (H y ∈ S) ∧ H y ≺₀g[p] r ∧ Ev (L (H y) = y)) :
    ∃ v : Hy E, Ev (v ∈ S) ∧ v ≺₀g[p] 1 ∧ Ev (L v = B v - N v) := by
  have hsolve (v : Hy E) (hv : Ev (v ∈ S)) (hv' : v ≺₀g[p] 1) :=
    solve _ _ (support v hv hv') (e.tiny hv hv')
  obtain ⟨v, hv, hv', he⟩ :=
    fixed (f := fun v => H (B v - N v)) e.source cage
      (fun v hv hv' => ⟨(hsolve v hv hv').1, (hsolve v hv hv').2.1⟩)
      (fun v w hv hw hv' hw' _ hr hd =>
        (solve _ _ (((support w hw hw').and (support v hv hv')).mono
          fun h => S.sub_mem h.1 h.2) (e.lip hv hw hv' hr hd)).2.1.congr
          (.of_forall (H.map_sub ..)))
  refine ⟨v, hv, hv', ?_⟩
  filter_upwards [(hsolve v hv hv').2.2, he] with i h he
  rwa [he] at h

end Estimates

public lemma dim_two (h k : Hy ℝ) : Ev ((two h k).dim ≤ 2) :=
  .of_forall (by simp [Box.dim, two])

private lemma mesh_le {h k : ℝ} (hh : h ∈ Ioc (0 : ℝ) 1)
    (hk : k ∈ Ioc (0 : ℝ) 1) :
    (two h k).mesh ≤ h + k := by
  refine (Box.mesh_le_iff _).mpr ⟨add_nonneg hh.1.le hk.1.le, fun i _ => ?_⟩
  change Cross.unit (if i = 0 then h else k) ≤ _
  split
  · simpa [Cross.unit, hh.1, hh.2] using hk.1.le
  · simpa [Cross.unit, hk.1, hk.2] using hh.1.le

public lemma mesh_two {h k : Hy ℝ} (hh : Tiny h) (hk : Tiny k) :
    (two h k).mesh ≺ 1 :=
  (Bound.of_le (.of_forall (Box.mesh_nonneg _))
    ((hh.step.and hk.step).mono fun p => mesh_le p.1 p.2)).trans_strict
      (hh.small.add hk.small)

end Contraction

/-!
## Squares for contraction

Two-dimensional estimates with tiny side lengths. Only one axis
needs to vary the parameters (settings and competitor). We use
the filter `shrink` so the variations are bounded by that side
length. The other axis is for secants, and its length can be
arbitrarily small.
-/

section Square

open SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Stab.MR Stabilization.Branching.Stab.MR Stabilization.Branching.Ha.Wiring SmoothBranching.Ultra.Cross
open scoped SmoothBranching.FastInstances.Normed Stabilization.Branching.FastGround

variable {m k j γ : ℕ} {r P : ℝ}
  {e₀ : Setup} {u₀ : U}
  {e : Hy Setup} {u q : Hy U}
  {h l : Hy ℝ}

private lemma side {E : Type} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} {x : E} {y : Hy E}
    (hp : p.Valid) (hx : p.mem x) (hh : Tiny h) (hl : Tiny l)
    (hy : y - x ≲g[p] h) :
    quad x y x y ≲g[p.box (two h l)] 1 := by
  refine hp.evValid.from_quad hh.step hl.step (hp.bound_const hx) ?_ ?_ ?_
  · simpa only [hp.evValid.unscale hh.step.ne, mul_one]
  · simp only [sub_self, smul_zero]
    exact hp.evValid.zero
  · simp only [sub_self, smul_zero]
    exact hp.evValid.zero

set_option synthInstance.maxSize 2048

private lemma mix_square (h₀ : Station m γ P r e₀ u₀) (hm : k+4+1 ≤ m)
    (he : Ev (Station m γ P r e u)) (hk : Ev (e₀.Keys e))
    (hh : Tiny h) (hl : Tiny l)
    (hs : (e.expand 0).sheet - (e₀.expand 0).sheet ≲g[Score m] h) :
    Mix .base (two h l) (k+4) e₀ ((quad e₀ e e₀ e).expand 0) where
  dim := .of_le (.const _) (dim_two h l)
  keys := ev_all (.of_forall (.refl _)) hk (.of_forall (.refl _)) hk
  shape := by
    have hle : ((k+4 : ℕ) : ℕ∞) + 1 ≤ m := by exact_mod_cast hm
    have h₁ := (h₀.hall.studio.setup.shape 0).of_le hle
    have h₂ := he.mono fun h => (h.hall.studio.setup.shape 0).of_le hle
    exact ev_all (.of_forall h₁) h₂ (.of_forall h₁) h₂
  size := Budget.base.of_bound (.const _)
  score := score_box_of_le (GBound.of_quad
    (side Score_valid
      ((h₀.hall.studio.setup.shape 0).score (h₀.wired (by omega)).periodic)
      hh hl hs)
    (.of_forall rfl) (.of_forall rfl) (.of_forall rfl) (.of_forall rfl))
    (.of_forall hm)

variable [RegAPI] [IsoAPI] [Wiring.API] [Micro.MoserAPI] [ClipAPI]

private lemma square (n : Counts m k j) (hP : 0 < P)
    (h₀ : Station m γ P r e₀ u₀)
    (he : Ev (Station m γ P r e u)) (hk : Ev (e₀.Keys e))
    (hq : Ev (Echo P q))
    (hh : Tiny h) (hl : Tiny l)
    (hs : (e.expand 0).sheet - (e₀.expand 0).sheet ≲g[Score m] h)
    (hc : q - u₀ ≲g[Iso m univ] h)
    {F : HC (D → D)}
    (hf : Ev ((two h l).At (force (quad e₀ e e₀ e) (quad u₀ q u₀ q) = F))) :
    Boxed (Tri k (j+2) univ) (Tri (k-1) (j+1) univ) (space P) F h l := by
  intro v hv he' hb
  have mesh : Mesh P (two h l) := ⟨hP, dim_two h l, mesh_two hh hl⟩
  have cv : Series P (two h l) k j v 0 :=
    ⟨contDiff_const, hv, he'.mono (fun he _ ha => (he ha).1), hb⟩
  have cq : Series P (two h l) k j (quad u₀ q u₀ q) u₀ := by
    have hp : Ev ((two h l).At (Echo P (quad u₀ q u₀ q))) :=
      ev_all (.of_forall fun hw => h₀.echo hw) hq (.of_forall fun hw => h₀.echo hw) hq
    have hq' := side Iso_valid (h₀.hall.profile.iso h₀.hall.periodic hP) hh hl hc
    unfold Counts at n
    exact ⟨h₀.cd.of_le (by exact_mod_cast (show 4 ≤ m by omega)), .of_forall rfl, hp,
      ((hq'.box_iso_of_le (show k+1 ≤ m by omega)).box_iso_tri
        (hp.mono fun hp _ ha => (hp ha).per)).box_tri_of_le le_rfl (by omega)⟩
  refine (force_bounds n mesh cq cv h₀.good
    (mix_square h₀ ?_ he hk hh hl hs) ?_).box_congr
    (hf.mono fun hf _ ha => congrFun (hf ha) _)
  · unfold Counts at n; omega
  · have hm : 1 ≤ m := by unfold Counts at n; omega
    have hw := he.mono fun h => h.wired hm
    exact ev_all (.of_forall (h₀.wired hm)) hw (.of_forall (h₀.wired hm)) hw

public theorem Station.box_base (h₀ : Station m γ P r e₀ u₀)
    (n : Counts m k j) (hP : 0 < P) (hh : Tiny h) :
    Boxed (Tri k (j+2) univ) (Tri (k-1) (j+1) univ) (space P)
      (force e₀ u₀) h h := by
  refine square n hP h₀ (.of_forall h₀) (.of_forall (.refl _))
    (q := u₀) (.of_forall fun hw => h₀.echo hw) hh hh ?_ ?_ ?_
  · simp only [sub_self]
    exact score_ev.zero
  · simp only [sub_self]
    exact Iso_valid.evValid.zero
  · exact ev_all (.of_forall rfl) (.of_forall rfl) (.of_forall rfl) (.of_forall rfl)

public theorem Perturb.box_mixed (hp : Perturb m γ P r e₀ u₀ e u q)
    (n : Counts m k j) :
    ∀ᶠ h in shrink .base, ∀ l : Hy ℝ, Tiny l →
      Boxed (Tri k (j+2) univ) (Tri (k-1) (j+1) univ) (space P)
        (quad (force e₀ u₀) (force e q) (force e₀ u₀) (force e q)) h l := by
  filter_upwards [tiny_shrink, g_little_iff_shrink.mp hp.sheet,
    g_little_iff_shrink.mp hp.close] with h hh hs hc l hl
  simp only [mul_one] at hs hc
  exact square n hp.pos hp.base hp.station hp.keys (hp.candidate.mono fun h => h.echo)
    hh hl hs hc (ev_all (.of_forall rfl) (.of_forall rfl) (.of_forall rfl) (.of_forall rfl))

end Square

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Regauge
