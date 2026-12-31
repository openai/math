module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.MarkerAPI
public import OAI.MathematicalPhysics.VacuumCollapse.IVEastRebaseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Bank.SpaceAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.IVPairTemporal
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVMcRepairCyclic
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
import all OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.DefenseProof
import all OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East.Germ
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Smoothness of the marker

Factor through the loaded field in a cyclic gauge. The capture and rebase
maps on the loaded space are smooth, and the period matrix / square are
smooth as functions of this dial (square theory). Openness is easiest to
prove in the same topology since cyclic perturbations automatically yield
admissible fields with regularity and full `Close` estimates.

One then precomposes with the loading API in several ways; joint plot
estimates interpolate between regularity in the plot parameters and in
spacetime. In particular the regularity required of the conformal metric
is only ever required on the window.
-/

set_option autoImplicit false
noncomputable section
section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set Filter SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Micro Stabilization.Branching.Micro
open scoped Topology ContDiff ENat Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "U" => Ground (Ten ℝ)

local notation "k₀" => 600000
local notation "n₀" => (k₀+2)

local notation "Z" => Ground (Mat 4 4)
open SmoothBranching.Bichar Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor

namespace Spec

abbrev field (c : Spec) (z : Z) : U := fun t x => c.snap (z t x)

abbrev desk (c : Spec) (z : Z) := c.prototype.rebase (c.field z)

abbrev rig (c : Spec) (z : Z) := East.cell (c.desk z) (c.field z)

def SharpOn (c : Spec) (z : Z) : Prop := ∀ t x, x ∈ core → c.Sharp (z t x)

namespace Sound

variable {c : Spec} {P : ℝ} {z : Z} {k : ℕ} (h : c.Sound P)
include h

theorem pos : 0 < P := h.right.periodic.pos

theorem readyField : Ready c.γ univ (c.field z) := fun _ _ _ => h.valid.safe _

theorem shape : Shape (k+1 : ℕ∞) (c.prototype.plain 1) :=
  (h.right.of_le le_top).shape 0

theorem field_sm (hz : (Cyclic P k).mem z) (d : ℕ) :
    (Cyclic P k).SmoothNear (Cyclic P k) d c.field z :=
  smoothNear_cyclic h.valid.cd hz

theorem sharp_around (hk : 1 ≤ k) (hz : (Cyclic P k).mem z)
    (hc : c.SharpOn z) :
    ∀ᶠ z' in (Cyclic P k).around z, c.SharpOn z' := by
  let K := (txCLE 3) '' (Icc 0 (0 + P) ×ˢ core)
  have comp : IsCompact core := isCompact_ke _
  have compK : IsCompact K := (isCompact_Icc.prod comp).image (txCLE 3).continuous
  obtain ⟨ε,he,he'⟩ := (compK.image (cyclic_continuous hz hk)).exists_cthickening_subset_open
    c.isOpen_sharp (by rintro _ ⟨_,⟨⟨t,x⟩,h,rfl⟩,rfl⟩; rw [txCLE_apply, uncurry_tx]; exact hc _ _ h.2)
  filter_upwards [cyclic_valid.around_ball (x := z) he] with z' hz' t x hx
  obtain ⟨t₀,h₀,ht⟩ := ((cyclic_mem.mp hz).2.1.image_Icc h.pos 0).symm.subset (mem_range_self t)
  refine he' (Metric.mem_cthickening_of_dist_le _ (z t x) _ _ ?_ ?_)
  · exact ⟨_,⟨(t₀,x),⟨h₀,hx⟩,rfl⟩, by rw [txCLE_apply, uncurry_tx, ht]⟩
  · rw [dist_eq_norm]
    exact Iso_eval hz'.2 trivial x

variable [RebaseAPI]

theorem dial_sm (hk : 1 ≤ k) (hz : (Cyclic P (k+2)).mem z) (d : ℕ) :
    (Cyclic P (k+2)).SmoothNear (dialGauge P k) d (fun z => (c.rig z).dial) z := by
  have f := h.field_sm hz (d+1)
  have s := RebaseAPI.smooth_local hk h.shape h.right.periodic h.readyField f.apply_mem (d+1)
  exact ((f.lower_cyclic (Nat.le_add_right k 2)).pair (s.comp f (by omega))).of_le (Nat.le_succ d)

variable [ClipAPI]

set_option synthInstance.maxSize 2048 in
theorem closeField (hk : 1 ≤ k) (hz : (Cyclic P (k+2)).mem z)
    {z' : Hy Z} (ht : (Cyclic P (k+2)).Tendsto @z' uf z) :
    Close P k (c.desk z) (c.field z) (c.desk z') (c.field z') := by
  have f := h.field_sm hz 1
  have t := f.tendsto le_rfl ht
  have e : Ev ((Cyclic P (k+2)).mem (c.field z')) :=
    t.around.eventually (cyclic_valid.around_mem f.apply_mem)
  have p : Ev (Profile (k+1 : ℕ∞) (c.field z')) :=
    e.mono fun he => ⟨contDiff_iff_contDiffAt.mpr fun _ => by
      simpa using (cyclic_class he (j := k+1) (by omega)).at trivial,
      fun _ => (cyclic_mem.mp he).1 _ trivial⟩
  have b := e.mono fun he => (cyclic_mem.mp he).2.1
  refine ⟨.of_forall ⟨rfl,rfl,rfl,rfl⟩, ?_, ?_,
    p.mono (fun h => h.of_le le_self_add), b, ?_⟩
  · exact (p.and b).mono fun hp =>
      (h.right.of_le le_top).rebase h.readyField hp.1 hp.2
  · have s := RebaseAPI.smooth_wires hk h.shape h.right.periodic h.readyField f.apply_mem 1
    exact Setup.iso_valid.evValid.little_one.mpr (s.tendsto le_rfl t)
  · exact Iso_valid.evValid.little_one.mpr fun _ he =>
      (t _ he).mono fun _ hp => Iso_of_le hp.2 (Nat.le_add_right _ _)

end Sound
end Spec

section
variable [RebaseAPI]

namespace Config

variable {d : ℕ}
abbrev readMat (c : Config d) (P : ℝ) (z : Z) :=
  ((c.rig z).ret c.γ P c.β).action c.R
abbrev readSquare (c : Config d) (P : ℝ) (z : Z) :=
  (c.rig z).square c.γ P c.β c.R

namespace Live

variable [BaseAPI]
variable {c : Config d} {θ : Turf} {P : ℝ} {g : Met} (h : c.Live θ P g)
    (hz : (Cyclic P n₀).mem (Bank.load P g))
include h hz

theorem readings [Square.API] :
    (Cyclic P n₀).SmoothNear .ofNorm 9 (c.readMat P) (Bank.load P g) ∧
    (Cyclic P n₀).SmoothNear .ofNorm 9 (c.readSquare P) (Bank.load P g) := by
  have f := h.sound.dial_sm (k := k₀) (by decide) hz 9
  have t := h.frame.packet.facts.turn (by unfold HubLevel; decide) h.frame.strong
  exact ⟨t.smooth_action.comp (f := fun z => (c.rig z).dial) f (by decide),
    t.smooth_square.comp (f := fun z => (c.rig z).dial) f (by decide)⟩

theorem stays [ClipAPI] [Return.API] {ι : Type} {l : Filter ι} {gi : ι → Met}
    (ht : (Cyclic P n₀).Tendsto (fun i => Bank.load P (gi i)) l (Bank.load P g)) :
    ∀ᶠ i in l, c.Live θ P (gi i) := by
  have f : ∀ᶠ z in (Cyclic P n₀).around (Bank.load P g),
      Frame θ c.γ P k₀ (c.desk z) (c.field z) c.β c.R :=
    cyclic_valid.around_uf_iff.mpr fun _ e =>
      h.frame.persist (h.sound.closeField (by decide) hz (cyclic_valid.evValid.little_one.mp e))
  filter_upwards [ht.around.eventually f,
    ht.around.eventually (h.sound.sharp_around (by decide) hz h.clear)] with i hf hc
  exact ⟨h.sound,hc,hf,h.negative⟩
end Live
end Config

omit [RebaseAPI] in
private theorem converges {E F ι : Type} [AddCommGroup E] [Module ℝ E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {p : Gauge E} {f : E → F} {x : E} {l : Filter ι} {y : ι → E}
    (h : p.SmoothNear .ofNorm 9 f x) (ht : p.Tendsto y l x) :
    Tendsto (fun i => f (y i)) l (𝓝 (f x)) := by
  simpa only [Gauge.around_ofNorm] using (h.tendsto (by decide) ht).around

end

open SmoothBranching.Stab Stabilization.Branching.Stab

section

/-! Cylindrical gauge calculus. -/

variable [Bank.LoadAPI] [Bank.SpaceAPI]

theorem load_smooth {A : Type} [AddCommGroup A] [Module ℝ A]
    {P : ℝ} {j : ℕ} (hp : 0 < P) {p : Gauge A} (h : p.Valid)
    (L : A →ₗ[ℝ] Met)
    (ht : TendsCOn j (p.around 0) L 0 eastWindow)
    {x : A} (hx : p.mem x) (m : ℕ) :
    p.SmoothNear (Cyclic P j) m (fun x => Bank.load P (L x)) x :=
  Gauge.SmoothNear.linear h cyclic_valid hx
    { toFun := fun x => Bank.load P (L x)
      map_add' := fun _ _ => by rw [map_add, Bank.load_add]
      map_smul' := fun _ _ => by rw [map_smul, Bank.load_smul]; rfl }
    (Bank.load_bounded hp h L ht)

open SmoothBranching.Cyl
def geL : Fabric →ₗ[ℝ] Met where
  toFun := geP
  map_add' := back_add .f
  map_smul' := back_smul .f

theorem ge_smooth {p n : ℕ} {g : Fabric} (hp : 0 < Cyl.shift p)
    (hg : (Cyc.gauge p n).mem g) (j : ℕ) (hj : j ≤ n) (m : ℕ) :
    (Cyc.gauge p n).SmoothNear (Cyclic (Cyl.shift p) j) m
      (fun g => Bank.load (Cyl.shift p) (geP g)) g := by
  let l : Filter Fabric := (Cyc.gauge p n).around 0
  have t : TendsCOn n l id 0 X :=
    of_cdGauge_tendsto ⟨rfl,fun _ => contDiffAt_const⟩ fun _ he =>
      ((Cyc.valid p n).around_ball he).mono fun _ h => h.2
  have b : TendsCOn j l geL 0 eastWindow := by
    rw [← map_zero geL]
    exact fun _ _ =>
      (tendsCOn_back (WithTop.coe_le_coe.mpr le_top) t .f _ trivial).of_le (by exact_mod_cast hj)
  exact load_smooth hp (Cyc.valid p n) geL b hg m

end

/-! Lipschitz estimates on decoded inputs. -/

section

theorem plot_lip {X E F : Type} [PseudoMetricSpace X]
    [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {q : Gauge F}
    {v : X → E} {x : X} {p : Gauge E} {f : E → F}
    (h : p.SmoothNear q 9 f (v x))
    {S : Set X} (hs : S ∈ 𝓝 x) {C : ℝ}
    (hl : ∀ y ∈ S, ∀ z ∈ S, p (v y - v z) (C * dist y z)) :
    ∃ D ∈ 𝓝 x, ∃ K > 0, ∀ y ∈ D, ∀ z ∈ D, q (f (v y) - f (v z)) (K * dist y z) := by
  obtain ⟨δ, hd, B, hb, e⟩ := h.lip (by decide)
  have hd' : C * dist x x < δ := by simpa using hd
  refine ⟨S ∩ {y | C * dist y x < δ},
    inter_mem hs ((continuous_const.mul (continuous_id.dist continuous_const)).continuousAt.eventually
      (gt_mem_nhds hd')), max (B*C) 1, by positivity, fun y hy z hz => ?_⟩
  have near (y : X) (hy : y ∈ S ∩ {y | C * dist y x < δ}) : p (v y - v x) δ :=
    h.src.mono (hl _ hy.1 _ (mem_of_mem_nhds hs)) hy.2.le
  exact h.tgt.mono (e _ _ (near z hz) (near y hy) _ (hl _ hy.1 _ hz.1))
    (by rw [← mul_assoc]; gcongr; exact le_max_left ..)

variable {d : ℕ} {c : Config d} {θ : Turf} {P : ℝ} {v : U}

def uncurryMap : Ground (Mat 4 4) →ₗ[ℝ] Met where
  toFun := uncurry
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem smooth_load [Bank.LoadAPI] [Bank.SpaceAPI]
    {k j : ℕ} (hp : 0 < P) (hj : j < k) (hv : (Iso k univ).mem v) :
    (Iso k univ).SmoothNear (Cyclic P j) 9 (fun v => Bank.load P (met v)) v := by
  have f : (Iso k univ).SmoothNear (Iso k univ) 9 (fun w t x => Reduced.decode (w t x)) v :=
    smoothNear_iso_of_closure (fun _ _ => Reduced.decode_cd contDiffAt_id) hv
  have ht : TendsCOn j ((Iso k univ).around 0) uncurryMap 0 eastWindow := by
    intro z _
    have pv : ((Iso k univ) : Gauge Z).Valid := Iso_valid
    have : ((Iso k univ).around (0 : Z)).IsCountablyGenerated := by
      change ((Iso k univ).around (0 : pv.Space).val).IsCountablyGenerated
      rw [← pv.map_nhds_space]
      infer_instance
    refine TendsCAt.of_near contDiffAt_const fun u h => ?_
    have e : u - 0 ≺₀g[Iso k univ] 1 :=
      Iso_evValid.little_one.mpr (Gauge.tendsto_around_iff.mp h)
    exact e.iso_tendsCOn_sub hj Iso_valid.zero_mem z trivial
  have g := load_smooth hp Iso_valid uncurryMap ht f.apply_mem 9
  exact g.comp (f := fun (w : U) t x => Reduced.decode (w t x)) f (by decide)

theorem smooth_square [Bank.LoadAPI] [Bank.SpaceAPI] [RebaseAPI] [BaseAPI] [Square.API]
    (h : c.Live θ P (met v)) (hv : (Iso 600100 univ).mem v) :
    (Iso 600100 univ).SmoothNear .ofNorm 9 (fun v => c.square P (met v)) v := by
  have f := smooth_load (j := 600000+2) h.sound.pos (by decide) hv
  exact (h.readings f.apply_mem).2.comp (f := fun v => Bank.load P (met v)) f (by decide)

end

/-! Collect with radial protection. -/

variable [RebaseAPI] [BaseAPI] [ClipAPI] [Return.API] [Square.API] [LabelAPI]
  [RunAPI] [PanelAPI] [PDE.FinitePropagation] [Bank.LoadAPI] [Bank.SpaceAPI]

set_option synthInstance.maxSize 2048 in
public theorem makeMarkerAPI : MarkerAPI where
  regular {c P} h {k g} hg := by
    have u : Profile (k+1 : ℕ∞) (c.u P g) := by simpa using c.u_profile h.valid h.pos hg
    have per := c.u_periodic (g := g) h.pos
    exact ⟨h.readyField, u.of_le le_self_add, per,
      (h.right.of_le le_top).rebase h.readyField u per⟩
  close {c P} h {k} hk {g g'} hg :=
    have t : TendsCOn (k+2 : ℕ) uf @g' g eastWindow :=
      fun _ hx => (hg _ hx).of_le (by exact_mod_cast Nat.add_le_add_left (by decide) _)
    h.closeField hk (Bank.load_mem h.pos fun _ hx => (t _ hx).contDiffAt) (Bank.load_tendsto h.pos t)
  persists {d c θ P g} h {ι l gi} hg := by
    have low : TendsCOn (n₀ : ℕ) l gi g eastWindow :=
      fun _ hx => (hg _ hx).of_le (by exact_mod_cast (by decide : n₀ ≤ 600100))
    have z := Bank.load_mem h.sound.pos (fun _ hx => (low _ hx).contDiffAt)
    have ht := Bank.load_tendsto h.sound.pos low
    obtain ⟨r,s⟩ := h.readings z
    have tm := converges r ht
    have ts := converges (f := c.readSquare P) s ht
    exact ⟨h.stays z ht, tm, ts⟩
  plot {d c θ P ι X} _ _ {l g gi x} h hg := by
    have ht := Bank.load_sends (l := l) (f := gi) (f₀ := g) (x := x) (j := n₀) (m := 6)
      h.sound.pos (fun _ hx => (hg _ hx).of_le (by exact_mod_cast (by decide : n₀+6 ≤ 600100)))
    exact ht.through _ (h.readings ht.mem).1 (by decide)

  dial {p c} h {n k} lo hi {g} hg m := by
    have f := ge_smooth h.pos hg (k+2) (by omega) (m+1)
    exact ((h.dial_sm lo f.apply_mem (m+1)).comp
      (f := fun g => Bank.load _ (Cyl.geP g)) f (by omega)).of_le (Nat.le_succ m)
  clear_around {p c} h {n} lo {g} hg hc := by
    have f := ge_smooth h.pos hg 1 (by omega) 1
    exact (f.around le_rfl).eventually (h.sharp_around le_rfl f.apply_mem hc)

  lip_square {d c θ P X} _ {v x} h hv _ hs _ hl := by
    obtain ⟨S,hS,K,hK,h⟩ := plot_lip (v := v) (f := fun u => c.square P (met u))
      (smooth_square h hv) hs hl
    exact ⟨⟨K,hK.le⟩,S,hS,LipschitzOnWith.of_dist_le_mul fun y hy z hz => by
      rw [dist_eq_norm]
      exact h y hy z hz⟩
  disk_lip {c P X} _ {v x} h hv _ hs _ hl := by
    have f := smooth_load (j := 600000+2) h.pos (by decide) hv
    have u := (h.field_sm f.apply_mem 9).comp (f := fun v => Bank.load P (met v)) f (by decide)
    have w := (RebaseAPI.smooth_wires (by decide) h.shape h.right.periodic h.readyField u.apply_mem 9).comp
      (f := fun v => c.field (Bank.load P (met v))) u (by decide)
    obtain ⟨S,hS,K,hK,h⟩ := plot_lip (v := v) (w.pair u) hs hl
    refine ⟨S,hS,K,hK,fun y hy z hz => ?_⟩
    have h := h y hy z hz
    exact ⟨⟨rfl,rfl,rfl,rfl⟩, h.1, Iso_of_le h.2.2 (by decide)⟩

  radial {d c _ P g g'} h h' hp hp' he := by
    have hu : SameOn buffer (c.u P g) (c.u P g') := by
      apply SameOn.of_eqOn
      intro z (hz : 0.136 < radF (sp z))
      have hw : z ∈ Stab.eastWindow := le_trans (by norm_num : (0.123 : ℝ) ≤ 0.136) hz.le
      rw [c.u_eq hp hw, c.u_eq hp' hw]
      exact congrArg _ (he (le_of_lt hz))
    exact (matched_front h.frame.toBase h'.frame.toBase
      (fun hs => Germ.of_rebase buffer_open hs buffer_sub hu)).action h.frame

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.East.makeMarkerAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.East
