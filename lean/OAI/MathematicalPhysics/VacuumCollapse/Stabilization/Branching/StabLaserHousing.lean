module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Port
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Solar.High
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Optics.SirenAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Piano
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.ClosetAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.RetakeAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.StabLaserSolverDual
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Take.SeamLoom
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.PanelAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegUltra
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeDaisy
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Control.RenderBase
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Gold
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNear
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Wiring
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Param.CalTurfArith
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching

open scoped Names

open_stabilization_methods

/-!
# The canonical pre-correction station

Here we reach canonical representatives and show WP estimates ready for
correcting the station. We also make the first parameter restriction,
for detuning.

## Canonical representatives

See Hm. After producing the approximation on a zone covering the shrinking
chamber we canonically re-extend from that chamber. Thus we arrive at canonical
trial representatives (for the period estimates) without prescribing that
the high-frequency construction itself should produce canonical representatives.

The stencil induces a bounded operator with a few lost derivatives. The patch
it makes **is** very high order, even though the field may only be cuspidal:
the stencil fixes localized cusps. Likewise for the tangent playback fields.

## Admitting the trials

This file collects estimates of Takes at a single parameter or a pair (before
and after correction), recorded as a `Fare`. It suffices for working throughout
with uniform polynomial estimates for the seam, including difference estimates
comparing seams at two such nearby Takes. Along the way we get an edge with
infinitesimal width, enjoying all `Stack` estimates.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped SmoothBranching.Ultra.UPar

section
namespace Stab.Laser
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Set Branching.Ultra SmoothBranching.Ultra Cal
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

section Base

open Port.Control.RenderBaseAPI
open Port.Control.Base (show0)

variable [SiteCore] [SiteData] [Stage] [Cusp.Engine] [Tracks] [StoryAPI] [LatchAPI]
  [Port.Control.Base] [Requested] [Port.Control.RenderBaseAPI]

theorem base_deck {e : Env} (he : Requested.valid e) : Decking e false (show0 e) :=
  (rendered he).bare.deck

theorem makeSpot : Spot where
  on he := (base_deck he).duet.play
  off he := (base_deck he).cues.k
  built he := (rendered he).built

end Base

end Stab.Laser
end

/-! ## Tools on modulation paths

Reading a detuning instrument near the base Take: estimates and path jets.
-/

section
open SmoothBranching

open Set Filter Branching.Ultra SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances Topology

namespace Stab.MR
open SmoothBranching.Stab SmoothBranching.Stab.MR
open Branching.Ground SmoothBranching.Ground

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n k : ℕ} {U : Set (V 4)}

theorem Clean.of_iso {u : Ground E} [CompleteSpace E]
    (h : (Iso k univ).mem u) (le : n+1 ≤ k) : Clean n U u :=
  fun _ _ => (Iso_class (Iso_of_le h.choose_spec le) isOpen_univ).at trivial

variable {u : Ground E} {ui vi : Hy (Ground E)}

theorem Approach.of_iso [CompleteSpace E] (h : (Iso k univ).mem u)
    (h₁ : ui - u ≺₀g[Iso k univ] 1) (le : n+1 ≤ k) :
    Approach n U uf @ui u :=
  fun x _ => h₁.iso_tendsCOn_sub le h x trivial

theorem Approach.change_iso [CompleteSpace E] (h : Approach n U uf @ui u)
    (h₁ : vi - ui ≺₀g[Iso k univ] 1) (le : n+1 ≤ k) :
    Approach n U uf @vi u := by
  have e : Approach n U uf (fun _ => vi - ui) 0 := Approach.of_iso
    ⟨_, Iso_valid.zero⟩ (by simpa only [sub_zero] using h₁) le
  simpa only [sub_add_cancel, zero_add] using e.add h

theorem exists_approach_iso [FiniteDimensional ℝ E] (h : ui ≲g[Iso k univ] 1)
    (le : n+2 ≤ k) : ∃ v, Approach n U uf @ui v := by
  obtain ⟨C, _, bd⟩ := (EvValid.bound_one (.of_forall Iso_valid)).mp h
  have pt (z : V 4) : ∃ d, Near (𝓝 d) (ui.uncurry z) :=
    exists_near_of_norm_le (C := C) (bd.mono fun b => Gauge.cube_apply b trivial)
  choose f hf using pt
  let v : Ground E := fun t x => f (tx t x)
  have ev (z : V 4) : Tendsto (fun i => (@ui i).uncurry z) uf (𝓝 (v.uncurry z)) := by
    simpa [Ground.uncurry, v] using (hf z).tendsto
  exact ⟨v, fun x _ => h.iso_tendsCOn le ev x trivial⟩

end

variable {r : Gear.Rack} {k : ℕ}
variable {u : Ground (EAlg.Ten ℝ)} {ui : Hy (Ground (EAlg.Ten ℝ))}

theorem Licensed.diffD_op_iso (h : Licensed r u) (ha : Approach 100 r.keep uf @ui u)
    (le : 102 ≤ k) :
    diffD r ui ≲g[(Iso k univ).op Gauge.ofNorm] 1 := by
  apply EvValid.op_of_unit (.of_forall Iso_valid) (.of_forall Gauge.ofNorm_valid)
  · filter_upwards [h.persists ha] with i hi
    intro a v hv
    have clean : Clean 100 r.keep v := Clean.of_iso hv (by omega)
    simpa using hi.linear clean clean a 0
  · intro v hv
    obtain ⟨w, hw⟩ := exists_approach_iso (U := r.keep) (.of_ball hv) le
    have lim := (h.tendsto_diff ha hw).norm
    refine (EvValid.bound_one (.of_forall Gauge.ofNorm_valid)).mpr
      ⟨‖diffD r u w‖ + 1, by positivity, ?_⟩
    exact lim.eventually (ge_mem_nhds (by exact lt_add_one _))

end Stab.MR

namespace Stab.Laser
open SmoothBranching.Stab SmoothBranching.Stab.Laser

/-! ## Derivatives of linear images -/

namespace Jets
open SmoothBranching.Stab.Laser.Jets

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : Set P}

section
variable {E F : Type*} [AddCommGroup E] [AddCommGroup F] [Module ℝ E] [Module ℝ F]
  {q : Gauge E} {r : Gauge F} {u : P → E} {du : P → P → E}

theorem ray_lim (h : Jets q T u du) {p : P} (hp : p ∈ T) (v : P) :
    q.Tendsto (fun t : ℝ => t⁻¹ • (u (p + t • v) - u p)) (𝓝[≠] 0) (du p v) := by
  have ht : Tendsto (fun t : ℝ => (p, v, t)) (𝓝[≠] 0) (𝓝 (p, v, 0)) :=
    tendsto_const_nhds.prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds))
  intro ε he
  filter_upwards [ht.eventually (h.slope _ hp v ε he), self_mem_nhdsWithin] with t h ht
  simpa only [rise, tip, ite_eq_right (show t ≠ 0 from ht)] using h

/-- Linearity and estimates only on a submodule, e.g. it is bounded only
when applied to periodic data. -/
theorem map_on (h : Jets q T u du) (hT : IsOpen T) (S : Submodule ℝ E)
    (hu : ∀ p ∈ T, u p ∈ S) (hv : ∀ p ∈ T, ∀ v, du p v ∈ S)
    (L : E → F) {C : ℝ} (pos : 0 < C)
    (smul : ∀ (a : ℝ) {x}, x ∈ S → L (a • x) = a • L x)
    (sub : ∀ {x y}, x ∈ S → y ∈ S → L (x-y) = L x - L y)
    (bound : ∀ x ∈ S, ∀ c, q x c → r (L x) (C * c)) :
    Jets r T (fun p => L (u p)) (fun p v => L (du p v)) := by
  have mem {x} (hx : x ∈ S) (hm : q.mem x) : r.mem (L x) := by
    obtain ⟨_, hy⟩ := hm
    exact ⟨_, bound x hx _ hy⟩
  have dif {x y} (hx : x ∈ S) (hy : y ∈ S) {ε} (h : q (x-y) (ε/C)) :
      r (L x - L y) ε := by
    rw [← sub hx hy, ← mul_div_cancel₀ ε pos.ne']
    exact bound _ (S.sub_mem hx hy) _ h
  refine ⟨fun _ hp => mem (hu _ hp) (h.mem _ hp),
    fun _ hp v => mem (hv _ hp v) (h.mem' _ hp v), ?_, ?_⟩
  · intro p hp ε he
    filter_upwards [hT.mem_nhds hp, h.cont _ hp _ (div_pos he pos)] with p' hp' ht
    exact dif (hu _ hp') (hu _ hp) ht
  · intro p hp v ε he
    have hn := hT.mem_nhds hp
    filter_upwards [(tip_tendsto p v).eventually hn, continuous_fst.continuousAt.eventually hn,
      h.slope _ hp v _ (div_pos he pos)] with s ht hs h
    suffices hr : rise (fun p => L (u p)) (fun p v => L (du p v)) s = L (rise u du s) by
      rw [hr]
      apply dif _ (hv _ hp v) h
      unfold rise
      split
      · exact hv _ hs _
      · exact S.smul_mem _ (S.sub_mem (hu _ ht) (hu _ hs))
    unfold rise
    split
    · rfl
    · rw [smul _ (S.sub_mem (hu _ ht) (hu _ hs)), sub (hu _ ht) (hu _ hs)]

end
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pi_ofNorm {ι : Type*} [Fintype ι] {u : P → ι → E} {du : P → P → ι → E}
    (h : ∀ i, Jets .ofNorm T (fun p => u p i) (fun p v => du p v i)) :
    Jets .ofNorm T u du where
  mem _ _ := ⟨_, le_rfl⟩
  mem' _ _ _ := ⟨_, le_rfl⟩
  cont p hp := tendsto_ofNorm.mpr (tendsto_pi_nhds.mpr fun i => (h i).continuousAt p hp)
  slope p hp v := by
    refine tendsto_ofNorm.mpr (tendsto_pi_nhds.mpr fun i =>
      ((h i).rise_tendsto p hp v).congr fun s => ?_)
    unfold rise
    split <;> rfl

theorem ofNorm_affine [FiniteDimensional ℝ P] (a : E) (L : P →ₗ[ℝ] E) (T : Set P) :
    Jets .ofNorm T (fun p => a + L p) (fun _ v => L v) where
  mem _ _ := ⟨_, le_rfl⟩
  mem' _ _ _ := ⟨_, le_rfl⟩
  cont p _ := tendsto_ofNorm.mpr ((L.continuous_of_finiteDimensional.tendsto p).const_add a)
  slope p _ v := by
    refine tendsto_ofNorm.mpr ?_
    have snd : Continuous (fun s : Seg P => L s.2.1) :=
      L.continuous_of_finiteDimensional.comp continuous_snd.fst
    refine (snd.tendsto (p, v, 0)).congr fun s => ?_
    unfold rise tip
    split
    · rfl
    · rename_i nz
      rw [add_sub_add_left_eq_sub, map_add, map_smul, add_sub_cancel_left, inv_smul_smul₀ nz]

end Jets

end Stab.Laser

/-! ## Reading a rack on paths -/

namespace Stab.Laser.Jets
open SmoothBranching.Stab SmoothBranching.Stab.Laser SmoothBranching.Stab.Laser.Jets

open Branching.Stab.MR SmoothBranching.Stab.MR

variable {r : Gear.Rack} {k : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T : Set P} {p : P} {u : P → Ground (EAlg.Ten ℝ)} {du : P → P → Ground (EAlg.Ten ℝ)}

theorem approach_iso (j : Jets (Ground.Iso k univ) T u du) (hp : p ∈ T)
    {n : ℕ} {U : Set (V 4)} (le : n+1 ≤ k) {x : Hy P} (hx : Near (𝓝 p) x) :
    Approach n U uf (fun _ => u x) (u p) :=
  .of_iso (j.mem p hp) ((EvValid.little_one (.of_forall Ground.Iso_valid)).mpr
    (fun ε hε => hx.tendsto.eventually (j.cont p hp ε hε))) le

theorem diffD_zero (j : Jets (Ground.Iso k univ) T u du)
    (hp : p ∈ T) (h : Licensed r (u p)) (le : 101 ≤ k)
    (hz : ∀ᶠ x in 𝓝 p, readD r (u x) = 0) (v : P) :
    diffD r (u p) (du p v) = 0 := by
  obtain ⟨t, ht⟩ := exists_near (𝓝[≠] (0 : ℝ))
  have ht₀ := ht.tendsto.mono_right nhdsWithin_le_nhds
  have step : Near (𝓝 p) (p + t • v) := by
    simpa [Near] using (ht₀.smul_const v).const_add p
  have ud : Approach 100 r.keep uf (fun _ => t⁻¹ • (u (p + t • v) - u p)) (du p v) :=
    .of_iso (j.mem' p hp v) ((EvValid.little_one (.of_forall Ground.Iso_valid)).mpr
      fun ε e => ht.tendsto.eventually (j.ray_lim hp v ε e)) le
  have lim := h.secant (j.approach_iso hp le tendsto_const_nhds)
    (j.approach_iso hp le step) ud
  refine tendsto_nhds_unique lim (tendsto_const_nhds.congr' ?_)
  filter_upwards [step.tendsto.eventually hz] with _ hs
  rw [hs, hz.self_of_nhds, sub_zero, smul_zero]

end Stab.Laser.Jets

end

/-! ## Canonicalization -/

section
namespace Stab.Laser
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Set Filter Branching.Ultra SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg
open scoped Topology SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

namespace Housing

local notation "Field" => Ground (Ten ℝ)
open Branching.Ground SmoothBranching.Ground

def periodic : Submodule ℝ Field where
  carrier := {u | u.Per univ}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' ha hb t ht x k := congrArg₂ (· + ·) (ha t ht x k) (hb t ht x k)
  smul_mem' c _ h t ht x k := congrArg (c • ·) (h t ht x k)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : Set P}
  {u : P → Field} {du : P → P → Field} {k k' : ℕ}

/-- The stated hypotheses in a round directly give periodicity in velocity
channels for bounded tangent vectors. At arbitrary tangent vectors here we
can simply differentiate periodicity. -/
theorem periodic_vel (h : Jets (Iso k univ) T u du) (hT : IsOpen T)
    (hu : ∀ p ∈ T, u p ∈ periodic) {p : P} (hp : p ∈ T) (v : P) :
    du p v ∈ periodic := by
  let w (s : ℝ) := s⁻¹ • (u (p + s • v) - u p)
  have ht : Tendsto (fun s : ℝ => p + s • v) (𝓝[≠] 0) (𝓝 p) := by
    have h := (tendsto_const_nhds (x := p)).add
      ((tendsto_id (x := 𝓝 (0 : ℝ))).smul (tendsto_const_nhds (x := v)))
    simpa only [zero_smul, add_zero, id_eq] using h.mono_left nhdsWithin_le_nhds
  intro t ht' x j
  have lim y : Tendsto (fun s => w s t y) (𝓝[≠] 0) (𝓝 (du p v t y)) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [h.ray_lim hp v _ (half_pos he)] with s hs
    rw [dist_eq_norm]
    exact (Iso_eval hs ht' y).trans_lt (half_lt_self he)
  refine tendsto_nhds_unique (lim _) ((lim x).congr' ?_)
  filter_upwards [ht.eventually (hT.mem_nhds hp)] with s hs
  have hw : w s ∈ periodic := periodic.smul_mem _ (periodic.sub_mem (hu _ hs) (hu _ hp))
  exact (hw t ht' x j).symm

section
variable [Ha.PanelAPI] [RegAPI] [Micro.ParaPhysAPI]

theorem bound (le : k' + 6 ≤ k) :
    ∃ C, 0 < C ∧ ∀ u ∈ periodic, ∀ c,
      Iso k univ u c → Iso k' univ (Phi.canon u) (C * c) := by
  obtain ⟨C, pos, h⟩ := Iso_extendPhys (E := Ten ℝ) Ha.shopI.st k'
  have ho := Ha.PanelAPI.goodI.out.torOpen
  exact ⟨C, pos, fun _ hp _ hq => h ho.1 (Iso_of_le hq le) hp⟩

theorem jets (le : k' + 6 ≤ k) (h : Jets (Iso k univ) T u du) (hT : IsOpen T)
    (hu : ∀ p ∈ T, u p ∈ periodic) :
    Jets (Iso k' univ) T (fun p => Phi.canon (u p)) (fun p v => Phi.canon (du p v)) := by
  obtain ⟨_, pos, hb⟩ := bound le
  exact h.map_on hT periodic hu (fun _ => periodic_vel h hT hu) Phi.canon pos
    (fun a _ _ => map_smul Phi.canon _ _) (fun _ _ => map_sub Phi.canon _ _) hb
end

/-! ## Ordinary canonicalization identities -/

theorem mem_low {f : Field} (hf : (Iso k univ).mem f) (le : k' ≤ k) :
    (Iso k' univ).mem f :=
  hf.imp fun _ h => Iso_of_le h le

variable [Ha.PanelAPI] [RegAPI]

theorem fits {f : Field} (hp : f.Per univ) (hq : (Iso 8 univ).mem f)
    (he : ∀ t ∈ univ, Ha.shopI.cut (f t) = f t) :
    Ha.shopI.FitsOn univ f := by
  obtain ⟨_, _, hb⟩ := Iso_tri (E := Ten ℝ) 7
  obtain ⟨_, hq⟩ := hq
  have hg := hb hq hp
  have hc : f.Class 1 univ := Iso_class (Iso_of_le hq (by decide)) isOpen_univ
  have hd := Tri_dt (j := 6) hg hc .univ
  intro t ht
  refine ⟨⟨he t ht, fun _ hx => hx.elim⟩, ⟨?_, fun _ hx => hx.elim⟩⟩
  change Ha.shopI.st.extendPhys Ha.shopI.out (f.dt t) = f.dt t
  refine dt_extendPhys Ha.PanelAPI.goodI.out .univ hc ?_ he ht ?_ (fun _ _ => rfl)
  · intro t ht
    exact ⟨_, Tri_apply (Tri_of_le hg (by norm_num) le_rfl) ht⟩
  · exact ⟨_, Tri_apply (Tri_of_le hd (by norm_num) le_rfl) ht⟩

structure Cased (f : Field) : Prop where
  periodic : f.Per univ
  per : (Phi.canon f).Per univ
  class1 : f.Class 2 univ
  class2 : (Phi.canon f).Class 2 univ
  fits : Ha.shopI.FitsOn univ (Phi.canon f)
  agree : EqOn (Phi.canon f).uncurry f.uncurry (sp ⁻¹' Ha.ki)

theorem cased {f : Field} (hp : f.Per univ) (hq : (Iso 14 univ).mem f) : Cased f := by
  obtain ⟨hq', hp', he, hi⟩ := Ha.PanelAPI.projectsI.iso (k := 8) hq hp
  refine ⟨hp, hp', ?_, ?_, fits hp' hq' hi, ?_⟩
  · obtain ⟨_, h⟩ := hq
    exact Iso_class (Iso_of_le h (by decide)) isOpen_univ
  · obtain ⟨_, h⟩ := hq'
    exact Iso_class (Iso_of_le h (by decide)) isOpen_univ
  · exact fun z hz => he (z 0) trivial (show sp z ∈ Ha.ki from hz)

variable {θ : Turf}

omit [RegAPI] in
theorem canon_foot {f a : Field} {t : Take θ}
    (hq : (Iso 14 univ).mem f) (ha : (Iso 14 univ).mem (f - a))
    (ht : t.Foot univ) (h : t.tip.Foot t.cut univ a) :
    Phi.canon a = a := by
  have ha' : (Iso 8 univ).mem a := by
    obtain ⟨_, h1⟩ := hq
    obtain ⟨_, h2⟩ := ha
    simpa only [sub_sub_cancel] using
      mem_low (f := f - (f - a)) ⟨_, Iso_valid.sub h1 h2⟩ (by decide : 8 ≤ 14)
  have hc : a.Class 1 univ :=
    Iso_class (Iso_of_le ha'.choose_spec (by decide)) isOpen_univ
  have hx (s : ℝ) (_ : s ∈ univ) (x : V 3) (hx : x ∈ Ha.cube) (hr : 0.132 < rad x) :
      a s x = 0 :=
    h.small s trivial x ((Ha.mem_cube.mp hx).trans (by norm_num)) fun he =>
      not_lt_of_ge ((ht s trivial x he).1.le.trans (by norm_num)) hr
  have hi := Ha.PanelAPI.fitsOnI .univ ha' h.per hc hx
  exact funext fun s => (hi s trivial).1.1

variable [Micro.ParaPhysAPI]

theorem gap (lower : 14 ≤ k') (le : k' + 6 ≤ k)
    {f a : Hy Field} {t : Hy (Take θ)}
    (hp : Ev (f.Per univ)) (hq : Ev ((Iso 14 univ).mem f))
    (ha : f - a ≲g[pulse.poly, Iso k univ] 1)
    (ht : Ev (t.Foot univ)) (h : Ev (t.tip.Foot t.cut univ a)) :
    Phi.canon f - f ≲g[pulse.poly, Iso k' univ] 1 := by
  have hm : Phi.canon (f - a) ≲g[pulse.poly, Iso k' univ] 1 := by
    obtain ⟨C, _, hb⟩ := bound le
    obtain ⟨y, hy, hy'⟩ := ha
    refine ⟨C * y, ?_, (pulse.poly.of_bound (.const_mul C .rfl) |>.trans hy')⟩
    filter_upwards [hp, h, hy] with _ hp h hy
    exact hb _ (periodic.sub_mem hp h.per) _ hy
  have hk : k' ≤ k := by omega
  have hr : f - a ≲g[pulse.poly, Iso k' univ] 1 :=
    ha.map (.of_forall fun _ e => Iso_of_le e hk)
  refine (EvValid.sub ?_ hm hr).congr ?_
  · exact ev_const.mpr Iso_valid
  · filter_upwards [hq, hr.mem, ht, h] with _ hq ha ht h
    rw [map_sub, canon_foot hq (mem_low ha lower) ht h, sub_sub_sub_cancel_right]

end Housing

/-! ## The new band -/

namespace Band

variable {θ : Turf}
open Housing Branching.Ground SmoothBranching.Ground

/-- Adjust only the field, by recutting regularly from the chamber. -/
def rehouse : Band θ →ₗ[ℝ] Band θ :=
  source.prod (page.prod ((Phi.canon.comp u).prod slots))

theorem housed {b : Band θ} (h : Cased b.u) : Housed (rehouse b) b :=
  ⟨rfl, rfl, rfl, h.agree, fun _ => rfl⟩

theorem Time.rehouse {P : ℝ} {b : Band θ} (h : Time P b) : Time P (rehouse b) :=
  ⟨h.source, fun t => congrArg Ha.shopI.cut (h.u t), h.slots⟩

theorem Twist.rehouse {P : ℝ} {z : ℂ} {c : Cx (Band θ)} (h : Twist P z c) :
    Twist P z (Cx.map rehouse c) :=
  ⟨h.source, fun w t => congrArg Ha.shopI.cut (h.u w t), h.slots⟩

private theorem tip_inside {t : Take θ} (hr : t.tip.Reg t.cut univ) (ht : t.Foot univ)
    (y : ℝ) : sp ⁻¹' Ha.ki ∈ 𝓝 (t.tip.tip y) := by
  have hx : sp (t.tip.tip y) ∈ t.tip.footprint t.cut y := by
    rw [Cusp.Input.tip, Frame.Slot.pt, sp_tx]
    exact mem_image_of_mem _ (Metric.mem_closedBall_self hr.pos.le)
  have hm : rad (sp (t.tip.tip y)) < 0.133 := (ht y trivial _ hx).1.trans (by norm_num)
  exact (continuous_rad.comp continuous_sp).continuousAt.eventually (ge_mem_nhds hm)

theorem sound_large (h : θ.Valid) : 10000 ≤ θ.sound := by
  unfold Turf.sound
  upar at h.tower

variable {n n' : ℕ} {R : ℝ} {b : Hy (Band θ)}

theorem Ringing.low (hr : Ringing R n b) (h : θ.Valid) :
    Ev ((Iso 14 univ).mem b.u) := by
  have h14 := sound_large h
  exact hr.u.mem.mono fun hg => mem_low hg (by omega)

variable [Ha.PanelAPI] [RegAPI]

theorem Ringing.cased (hr : Ringing R n b) (h : θ.Valid) : Ev (Cased b.u) :=
  (hr.per.and (hr.low h)).mono fun ⟨hp, hq⟩ => Housing.cased hp hq

variable [Micro.ParaPhysAPI]

private theorem patch_of_foot {t : Hy (Take θ)} (hv : θ.Valid)
    (hr : Ringing R n b) (hg : Ev (t.tip.Reg t.cut univ)) (ht : Ev (t.Foot univ))
    {a : Hy (Ground (Ten ℝ))} (ha : b.u - a ≲g[pulse.poly, Iso n univ] 1)
    (hf : Ev (t.tip.Foot t.cut univ a)) (lower : 14 ≤ n') (le : n' + 6 ≤ n) :
    Patch t n' b (rehouse b) where
  page := .of_forall rfl
  slots := .of_forall rfl
  tip := by
    filter_upwards [hr.cased hv, hg, ht] with _ hc hg ht y k _
    have he := hc.agree.eventuallyEq_of_mem (tip_inside hg ht y)
    exact (he.iteratedFDeriv ℝ k).self_of_nhds
  diff := gap lower le hr.per (hr.low hv) ha ht hf
  source := hr.source.map (.of_forall fun _ h => Iso_of_le h (by omega))
  per := (hr.cased hv).mono fun h => h.per
  per_source := hr.per_source

variable [Cusp.Engine] [Cusp.EmitAPI] {τ : Take θ} {z : Hy (Set (V 4))}

theorem Chair.rehouse_patch (h : Chair τ R n b z) (hv : θ.Valid) (hp : 0 < τ.P)
    (lower : 14 ≤ n') (le : n' + 6 ≤ n) :
    Patch (b.take τ) n' b (rehouse b) := by
  refine patch_of_foot hv h.toRinging h.reg h.foot
    (a := (b.take τ).cusp) h.rem ?_ lower le
  exact h.reg.mono fun hr => (Cusp.EmitAPI.foot hv hp hr.toWell default _ 0).1

theorem Follow.rehouse_patch (h : Chair τ R n b z) (hv : θ.Valid) (hp : 0 < τ.P)
    (lower : 14 ≤ n') (le : n' + 6 ≤ n)
    {d : Hy (Band θ)} {pages : Hy (ℤ → Page)} (hd : Follow (b.take τ) R n d pages z) :
    Patch (b.take τ) n' d (rehouse d) := by
  refine patch_of_foot hv hd.toRinging h.reg h.foot
    (a := d.dcusp (b.take τ) pages) hd.rem ?_ lower le
  exact h.reg.mono fun hr => (Cusp.EmitAPI.foot hv hp hr.toWell _ _ _).2

end Band

/-! ## Locality and transportation -/

namespace Housing

open Band Branching.Ground SmoothBranching.Ground

private abbrev chamber : Set (V 4) := sp ⁻¹' Ha.ki

section
variable {θ : Turf}

/-- The input settings make the equation local to the shrinking chamber.
Here is precisely what is needed about those settings. -/
structure Local (τ : Take θ) : Prop where
  valid : θ.Valid
  pos : 0 < τ.P
  eqn {b : Band θ} (h : Cased b.u) :
    EqOn ((rehouse b).take τ).F.uncurry (b.take τ).F.uncurry (sp ⁻¹' Ha.ki)
  deqn {b d : Band θ} (h : Cased b.u) (hd : Cased d.u) :
    EqOn (((rehouse b).take τ).dF (rehouse d).u).uncurry
      ((b.take τ).dF d.u).uncurry (sp ⁻¹' Ha.ki)

variable [RegAPI] [Ha.PanelAPI] [Micro.ParaPhysAPI] [Cusp.Engine] [Cusp.EmitAPI] [ChangeAPI]
variable {n n' : ℕ} {R : ℝ} {b : Hy (Band θ)} {τ : Take θ}

private theorem Local.chair (h : Local τ) (hb : Chair τ R n b chamber)
    (lower : θ.sound ≤ n') (le : n' + 6 ≤ n) :
    Chair τ R n' (rehouse b) chamber := by
  have hs := sound_large h.valid
  have patch := hb.rehouse_patch h.valid h.pos (by omega) le
  apply chair_change hb h.valid h.pos lower (by omega) patch
  filter_upwards [hb.eqn, hb.toRinging.cased h.valid] with _ he hc
  exact (h.eqn hc).trans he

private theorem Local.follow (h : Local τ) (hb : Chair τ R n b chamber)
    (lower : θ.sound ≤ n') (le : n' + 6 ≤ n)
    {d : Hy (Band θ)} {pages : Hy (ℤ → Page)} (hd : Follow (b.take τ) R n d pages chamber) :
    Follow ((rehouse b).take τ) R n' (rehouse d) pages chamber := by
  have hs := sound_large h.valid
  have patch := hb.rehouse_patch h.valid h.pos (by omega) le
  have patchd := hd.rehouse_patch hb h.valid h.pos (by omega) le
  apply follow_change hb hd h.valid h.pos lower (by omega) patch patchd (.of_forall rfl)
  filter_upwards [hd.eqn, hb.toRinging.cased h.valid, hd.toRinging.cased h.valid]
    with _ he hc hc'
  exact (h.deqn hc hc').trans he

end

section
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : Set P}
  {u : P → Ground (Ten ℝ)} {du : P → P → Ground (Ten ℝ)}

theorem jets_lower {n n' : ℕ} (le : n' ≤ n) (h : Jets (Iso n univ) T u du) :
    Jets (Iso n' univ) T u du where
  mem _ hp := mem_low (h.mem _ hp) le
  mem' _ hp _ := mem_low (h.mem' _ hp _) le
  cont _ hp _ he := (h.cont _ hp _ he).mono fun _ h => Iso_of_le h le
  slope _ hp _ _ he := (h.slope _ hp _ _ he).mono fun _ h => Iso_of_le h le

end

variable [Keys] [RegAPI] [Ha.PanelAPI] [Micro.ParaPhysAPI] [Cusp.Engine]
  [Cusp.EmitAPI] [ChangeAPI]
variable {e : Cal.Env} {τ : Take e.θ} {R r : ℝ} {a : Arc e (Band e.θ)}

theorem Local.house (h : Local τ)
    (ha : Round τ R a r (e.θ.S + 8000 * e.θ.B) (fun _ => sp ⁻¹' Ha.ki)) :
    Round.House τ R (a.map rehouse) r := by
  have hs := sound_large h.valid
  have lo : e.θ.sound ≤ e.θ.S + 7000 * e.θ.B := by
    unfold Turf.sound
    omega
  have big : 1 ≤ e.θ.B := by upar at h.valid.tower
  have hi : e.θ.S + 7000 * e.θ.B + 6 ≤ e.θ.S + 8000 * e.θ.B := by omega
  refine {
    u_jets := ?_
    slots_jets := ha.slots_jets
    page_jets := ha.page_jets
    source_jets := ha.source_jets.mono fun g => jets_lower (by omega) g
    chair p hp := h.chair (ha.chair p hp) lo hi
    time p hp := (ha.time p hp).mono fun g => g.rehouse
    vel p hp v hv := h.follow (ha.chair p hp) lo hi (ha.vel p hp v hv)
    vel_time p hp v hv := (ha.vel_time p hp v hv).mono fun g => g.rehouse
    nil p hp z hz i w hw := h.follow (ha.chair p hp) lo hi (ha.nil p hp z hz i w hw)
    twist p hp z hz i := (ha.twist p hp z hz i).mono fun g => g.rehouse
    fits := ?_
    vel_fits := ?_
    nil_fits := ?_
  }
  · have hu : Ev (∀ p ∈ Metric.ball 0 r, (a.fn p).u ∈ periodic) :=
      ev_forall.mpr fun p => ev_imp.mpr fun hp =>
        (ha.chair p (hp.mono fun h => mem_ball_zero_iff.mp h)).per
    filter_upwards [ha.u_jets, hu] with _ hj hp
    exact jets (by omega) hj Metric.isOpen_ball hp
  · exact fun p hp => ((ha.chair p hp).toRinging.cased h.valid).mono fun g => g.fits
  · exact fun p hp v hv => ((ha.vel p hp v hv).toRinging.cased h.valid).mono fun g => g.fits
  · exact fun p hp z hz i w hw =>
      ((ha.nil p hp z hz i w hw).toRinging.cased h.valid).mono fun g => g.fits

end Housing

theorem Band.Copy.rehouse_eq [Cusp.Engine] [Ha.PanelAPI]
    {θ : Turf} {b b₀ : Band θ} (h : Copy b b₀ (sp ⁻¹' Ha.ki))
    {τ : Take θ} (hl : τ.Live ⊤) (hu : b₀.u = τ.u) (h₀ : b₀.source = 0)
    (hc : Housing.Cased b.u) :
    rehouse b = b₀ := by
  refine Band.ext (h.source.trans h₀.symm) h.page (Body.ext ?_ h.slots)
  change Phi.canon b.u = b₀.u
  rw [hu]
  funext t
  apply Eq.trans _ (hl.fits t trivial).1.1
  refine Ha.PanelAPI.projectsI.ext (hc.periodic t trivial) (hc.class1.space trivial).continuous
    (hl.per t trivial) (hl.smooth.space trivial).continuous ?_
  intro x hx
  change b.u t x = _
  simpa only [Ground.uncurry_tx, hu] using
    h.u (show tx t x ∈ sp ⁻¹' Ha.ki by rwa [mem_preimage, sp_tx])

/-! ## Installing the Piano -/

namespace Housing

open Band
open Port.Control.Base (show0)
open Album.Base

variable [Keys] [Next.West]

@[instance_reducible]
def makePiano : Piano where
  arc e := (Next.West.arc e).map rehouse

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Laser.Housing.makePiano

attribute [local instance] makePiano

theorem good [Ground.RegAPI] [Ha.PanelAPI] [Micro.ParaPhysAPI] [Cusp.Engine]
    [Cusp.EmitAPI] [ChangeAPI] [Port.Control.Base] [Album.Base] [Ray.Layout] [Tracks]
    {e : Cal.Env} (h : Local (show0 e).toTake) (hl : (show0 e).toTake.Live ⊤)
    (base : Album.Good e)
    (ha : Round (show0 e).toTake (venue e + 4) (Next.West.arc e) 5.4
      (e.θ.S + 8000 * e.θ.B) (fun _ => sp ⁻¹' Ha.ki))
    (hc : Ev (Copy ((Next.West.arc e).fn 0) (zero e).band (sp ⁻¹' Ha.ki))) :
    Piano.Good e where
  house := h.house ha
  origin := by
    have hu : (zero e).band.u = (show0 e).u := congrArg (fun s => s.u) base.base
    have he : Ev (‖(0 : Cue e)‖ < 5.4) := .of_forall (by rw [norm_zero]; norm_num)
    filter_upwards [hc, (ha.chair 0 he).toRinging.cased h.valid] with _ hc g
    exact hc.rehouse_eq hl hu base.source g
  fn p hp := ((ha.chair p hp).toRinging.cased h.valid).mono fun g => housed g
  vel p hp v hv := ((ha.vel p hp v hv).toRinging.cased h.valid).mono fun g => housed g
  nil p hp z hz i w hw :=
    ((ha.nil p hp z hz i w hw).toRinging.cased h.valid).mono fun g => housed g

end Housing

namespace Housing
open SmoothBranching.Extensions

variable {f : Ground (Ten ℝ)}

theorem Cased.j2 (h : Cased f) :
    EqOn (Phi.canon f).j2.uncurry f.j2.uncurry (sp ⁻¹' Ha.ki) := by
  rw [Ground.uncurry_j2, Ground.uncurry_j2]
  intro z hz
  have ud := Ha.uniqueDiffOn_sp Ha.uniqueDiffOn_ki
  have g (l : List (Fin 4)) (le : l.length ≤ 2) :
      pds l (Phi.canon f).uncurry z = pds l f.uncurry z :=
    calc
      _ = _ := (pdsWithin_eq_pds ud hz ((h.class2.of_le le).at trivial)).symm
      _ = _ := h.agree.pdsWithin l hz
      _ = _ := pdsWithin_eq_pds ud hz ((h.class1.of_le le).at trivial)
  exact Prod.ext (Prod.ext (h.agree hz) (funext fun i => g [i] (by simp)))
    (funext fun i => funext fun j => g [i, j] (by simp))

theorem Cased.j1 (h : Cased f) :
    EqOn (Phi.canon f).j1.uncurry f.j1.uncurry (sp ⁻¹' Ha.ki) :=
  fun _ hz => congrArg Prod.fst (h.j2 hz)

theorem Take_F_off {θ : Turf} {τ : Take θ} (h : τ.k = 0) :
    τ.F = τ.scene.F τ.u := by rw [Take.F, h, He.Damp.op_off, add_zero]

theorem Take_dF_off {θ : Turf} {τ : Take θ} (h : τ.k = 0) (v) :
    τ.dF v = τ.scene.dF τ.u v := by rw [Take.dF, h, He.Damp.op_off, add_zero]

private theorem local_aux [Cusp.Engine] {θ : Turf} {τ : Take θ}
    (h : τ.Live ⊤) (k : τ.k = 0)
    (he : ∀ {f}, Cased f → τ.scene.env (Phi.canon f) = τ.scene.env f)
    (hd : ∀ {f g}, Cased f → Cased g →
      τ.scene.denv (Phi.canon f) (Phi.canon g) = τ.scene.denv f g) :
    Local τ := by
  have state {f} (hf : Cased f) :
      EqOn (τ.scene.state (Phi.canon f)).uncurry (τ.scene.state f).uncurry
        (sp ⁻¹' Ha.ki) :=
    fun z hz => Prod.ext (congrArg (fun e => e.uncurry z) (he hf)) (hf.j2 hz)
  refine ⟨h.valid, h.pos,?_,?_⟩
  · intro b hb
    rw [Take_F_off (by exact k), Take_F_off (by exact k)]
    exact fun _ hz => congrArg Ha.orthodox.form.resid (state hb hz)
  · intro b d hb hg
    rw [Take_dF_off (by exact k), Take_dF_off (by exact k)]
    exact fun z hz =>
      congrArg₂ (fun x v => fderiv ℝ Ha.orthodox.form.resid x v)
        (state hb hz) (Prod.ext (congrArg (fun e => e.uncurry z) (hd hb hg)) (hg.j2 hz))

theorem local_of_live [Cusp.Engine] {θ : Turf} {τ : Take θ}
    (h : τ.Live ⊤) (k : τ.k = 0) : Local τ := by
  have shape : Ha.Shape ⊤ τ.scene := by rw [h.shrink]; exact h.studio.setup.shape
  have hs : τ.scene.region univ ⊆ sp ⁻¹' Ha.ki := by
    intro z hz
    have hz := hz.1
    rw [h.shrink, Ha.Setup.shrink_sensors] at hz
    have le : rad (sp z) < 0.120 := h.studio.setup.supp (Or.inl hz)
    exact le.le.trans (by norm_num)
  exact local_aux h k
    (fun hf => (eqOn_univ ..).mp (shape.env_congr .univ _ (hf.j1.mono hs)))
    (fun hf hg => (eqOn_univ ..).mp (shape.denvξ_congr .univ _
      (hf.j1.mono hs) (hg.j1.mono hs) fun _ _ => rfl))

end Housing
end Stab.Laser
end

/-! ## Paying for uniform WP estimates -/

section
namespace Stab.Laser.Band
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Branching.Ultra SmoothBranching.Ultra Set
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast FastGround

variable [Cusp.Engine] {θ : Turf}

local notation "pp" => pulse.poly

/-- Qualitative eligibility of one Take. -/
structure Ticket (τ : Take θ) (r : Gear.Rack) (b : Hy (Band θ)) : Prop where
  basic : Ev (b.take τ).Basic
  tune : Ev ((b.take τ).tune r = 0)
  like : Cusp.Like univ (b.take τ).tip τ.tip

/-- Estimates at the band `b`, near the credit center `c`. -/
structure Fare (τ : Take θ) (r : Gear.Rack) (R : ℝ) (p : Hy Props)
    (c b : Hy (Band θ)) : Prop extends Ticket τ r b where
  live : τ.Live ⊤
  silent : τ.k = 0
  pos : 0 < R
  credit : Solar.Credit pulse τ c.u r p
  tiny : b.u - c.u ≺₀g[pp, Ground.Iso θ.sound univ] 1
  u : b.u ≲g[pp, Ground.Iso θ.sound univ] 1
  slots : b.slots ≲g[pp, Gauge.ofNorm.cube θ.pitch univ] 1
  rem : (b.take τ).rem ≲g[pp, Ground.Wave θ.crown univ] 1
  tape : b.tape ≲g[pp, Page.ink (θ.S ^ 4) (R + 1)] 1

/-- A step, e.g. from the approximate solution to the corrected solution. -/
structure Swipe (τ : Take θ) (r : Gear.Rack) (R : ℝ) (b d : Hy (Band θ)) :
    Prop extends Ticket τ r d where
  diff : (d.take τ).image - (b.take τ).image ≺₀g[pp, Take.brightness θ] 1
  ink : d.tape - b.tape ≺₀g[pp, Page.ink (θ.S ^ 4) (R + 1)] 1

structure Parade (τ : Take θ) (p : Hy Props) (B : Hy Ultra.Box) (v : HC (Band θ)) : Prop where
  stack : Phi.Stack pp B p (v.take τ)
  dim : Ev (B.dim ≤ 10)
  u : v.u ≲g[pp, (Ground.Iso θ.sound univ).box B] 1
  slots : v.slots ≲g[pp, (Gauge.ofNorm.cube θ.pitch univ).box B] 1
  rem : (v.take τ).rem ≲g[pp, (Ground.Wave θ.crown univ).box B] 1

variable {τ : Take θ} {r : Gear.Rack} {R : ℝ} {p : Hy Props}
  {c b d : Hy (Band θ)} {B : Hy Ultra.Box}

theorem Swipe.high (s : Swipe τ r R b d) :
    d.u - b.u ≺₀g[pp, Ground.Iso (θ.S - 100) univ] 1 :=
  s.diff.map (Ev.of_forall (by intro _ _ h; exact h.1))

theorem Swipe.u (s : Swipe τ r R b d) :
    d.u - b.u ≺₀g[pp, Ground.Iso θ.sound univ] 1 :=
  have v : θ.Valid := ev_const.mp (s.basic.mono fun h => h.valid)
  s.high.iso_of_le (by unfold Turf.sound; upar at v.tower)

theorem Swipe.slots (s : Swipe τ r R b d) :
    d.slots - b.slots ≺₀g[pp, Gauge.ofNorm.cube θ.pitch univ] 1 :=
  s.diff.map (Ev.of_forall (by intro _ _ h; exact h.2.1))

theorem Swipe.rem (s : Swipe τ r R b d) :
    (d.take τ).rem - (b.take τ).rem ≺₀g[pp, Ground.Wave θ.crown univ] 1 :=
  s.diff.map (Ev.of_forall (by intro _ _ h; exact h.2.2))

theorem Fare.swipe (f : Fare τ r R p c b) : Swipe τ r R b b := by
  refine ⟨f.toTicket, ?_, ?_⟩
  · simp only [sub_self]
    exact EvValid.zero (Ev.of_forall (Take.brightness_valid θ))
  · simp only [sub_self]
    exact EvValid.zero (Ev.of_forall (Page.ink_valid ..))

omit [Cusp.Engine] in
private theorem relief {E : Type*} [AddCommGroup E] [Module ℝ E]
    {g : Gauge E} {x y : Hy E} (hg : g.Valid)
    (hx : x ≲g[pp, g] 1) (h : y - x ≺₀g[pp, g] 1) : y ≲g[pp, g] 1 := by
  simpa using EvValid.add (.of_forall hg) h.bound hx

theorem Fare.transfer (f : Fare τ r R p c b) (s : Swipe τ r R b d) :
    Fare τ r R p c d :=
  { f with
    toTicket := s.toTicket
    tiny := by simpa using Ground.Iso_evValid.add s.u f.tiny
    u := relief Ground.Iso_valid f.u s.u
    slots := relief (Gauge.ofNorm_valid.cube _ _) f.slots s.slots
    rem := relief Ground.Wave_valid f.rem s.rem
    tape := relief (Page.ink_valid ..) f.tape s.ink }

/-! ## The box estimates -/

omit [Cusp.Engine] in
private theorem like_congr {i j k : Hy (Cusp.Input θ)} (h : Cusp.Like univ i k)
    (e : Ev (i = j)) : Cusp.Like univ j k := by
  intro t ht m hm
  filter_upwards [h t ht hm, e] with _ h e
  rwa [← e]

theorem Ticket.congr (f : Ticket τ r b) (e : Ev (b = d)) : Ticket τ r d := by
  refine ⟨?_, ?_, like_congr f.like (e.mono (fun e => by rw [e]))⟩
  · filter_upwards [f.basic, e] with _ h e; rwa [← e]
  · filter_upwards [f.tune, e] with _ h e; rwa [← e]

theorem Fare.congr (f : Fare τ r R p c b) (e : Ev (b = d)) : Fare τ r R p c d :=
  { f with
    toTicket := f.toTicket.congr e
    tiny := f.tiny.congr (e.mono fun e => by rw [e])
    u := f.u.congr (e.mono fun e => by rw [e])
    slots := f.slots.congr (e.mono fun e => by rw [e])
    rem := f.rem.congr (e.mono fun e => by rw [e])
    tape := f.tape.congr (e.mono fun e => by rw [e]) }

section
variable [Ground.RegAPI]

private theorem parade {v : HC (Band θ)}
    (vertexFare : ∀ i : Hy (Finset ℕ), Ev (i ⊆ B.axes) → Fare τ r R p c (vertex i v))
    (dim : Ev (B.dim ≤ 10))
    (u : v.u ≲g[pp, (Ground.Iso θ.sound univ).box B] 1)
    (slots : v.slots ≲g[pp, (Gauge.ofNorm.cube θ.pitch univ).box B] 1)
    (rem : (v.take τ).rem ≲g[pp, (Ground.Wave θ.crown univ).box B] 1)
    (tape : v.tape ≲g[pp, (Page.ink (θ.S ^ 4) (R + 1)).box B] 1) :
    Parade τ p B v := by
  refine ⟨?_, dim, u, slots, rem⟩
  have f := vertexFare ∅ (.of_forall (by intro; exact Finset.empty_subset _))
  have l := f.live
  have basic : Ev (B.At (v.take τ).Basic) := ev_at.mpr fun i hi => (vertexFare i hi).basic
  have tower := l.valid.tower
  have nums : 500001 ≤ θ.sound ∧ 2 ≤ θ.pitch ∧ θ.xlo + θ.xt + 1 ≤ θ.sound := by
    unfold Turf.pitch Turf.sound Turf.cash Turf.xt Turf.xlo; upar at tower
  obtain ⟨h₁, h₂, h₃⟩ := nums
  refine ClosetAPI.stack l f.credit (dim.mono fun h => h.trans (by decide)) ?_
    basic (ev_at.mpr fun i hi => (vertexFare i hi).tune)
    (fun i hi => (vertexFare i hi).tiny.iso_of_le h₁) ?_ ?_ ?_ ?_
    ⟨_, add_pos f.pos zero_lt_one, tape⟩
  · exact .of_forall (by intro _ _ _; exact ⟨rfl, rfl, rfl, f.silent, rfl⟩)
  · have per : Ev (B.At (v.u.Per univ)) := basic.mono fun h _ hi => (h hi).per
    exact ((u.box_iso_of_le h₃).box_iso_tri per).box_tri_ws (by simp) (by omega)
  · have mem : Gauge.ofNorm.mem τ.rates := ⟨_, le_rfl⟩
    exact ((Gauge.ofNorm_valid.bound_const mem).const_box
      (.of_forall Gauge.ofNorm_valid) B).mono (Budget.base_le pp)
  · exact slots.map (.of_forall (by
      intro _ _ h f hf; exact Gauge.cube_of_le (h f hf) h₂))
  · have sleeve := l.reg.sleeve_univ (l.slots.of_le (Nat.zero_le _))
      (zero_lt_one.trans_le l.one) l.periodic B
    exact sleeve.of_like fun i hi => (vertexFare i hi).like

theorem Fare.single (f : Fare τ r R p c b) : Parade τ p (Ultra.Box.unit ∅) b :=
  parade (fun _ _ => f) (.of_forall (by intro; exact Nat.zero_le _))
    (f.u.const_box Ground.Iso_evValid _)
    (f.slots.const_box (.of_forall (Gauge.ofNorm_valid.cube ..)) _)
    (f.rem.const_box (.of_forall Ground.Wave_valid) _)
    (f.tape.const_box (.of_forall (Page.ink_valid ..)) _)

theorem Fare.pair (f : Fare τ r R p c b) (s : Swipe τ r R b d) :
    ∃ B, Bud pp B ∧ Parade τ p B (daisy b d) := by
  let v : HC (Band θ) := daisy b d
  have hu := Ground.Iso_evValid.vine (x := v.u) f.u s.u
  have hq := EvValid.vine (x := v.slots) (.of_forall (Gauge.ofNorm_valid.cube ..)) f.slots s.slots
  have hr := EvValid.vine (x := (v.take τ).rem) (.of_forall Ground.Wave_valid) f.rem s.rem
  have ht := EvValid.vine (x := v.tape) (.of_forall (Page.ink_valid ..)) f.tape s.ink
  obtain ⟨B, g, u, q, w, t⟩ := ((eventually_bud pp).and (hu.and (hq.and (hr.and ht)))).exists
  refine ⟨B, g, parade (c := c) (r := r) ?_ ?_ u q w t⟩
  · intro i hi
    rcases g.split hi with e | e
    · exact f.congr (e.mono fun e => by rw [e]; rfl)
    · exact (f.transfer s).congr (e.mono fun e => by rw [e]; rfl)
  · exact g.axes.mono fun e => by simp [Ultra.Box.dim, e]

theorem Fare.report (f : Fare τ r R p c b) : Report pp p (b.take τ) :=
  f.single.stack.report ∅ (.of_forall (by intro; exact Finset.empty_subset _))

end

theorem ticket_of_aim [RetakeAPI] (l : τ.Live ⊤) (basic : Ev (b.take τ).Basic)
    (tune : Ev ((b.take τ).tune r = 0))
    (aim : Frame.Aim pp τ.P (θ.xt / 11) τ.u τ.rates τ.frame
      b.u τ.rates (b.take τ).frame) :
    Ticket τ r b := by
  let t : Hy (Take θ) := b.take τ
  have live : Ev (t.Live ⊤) := basic.mono fun h => h.toLive
  have k : Take.Retake.K pp τ t t t.red t.norms := {
    period := .of_forall rfl
    damp := .of_forall rfl
    cut := .of_forall rfl
    shrink := live.mono fun h => h.shrink
    per := live.mono fun h => h.period
    canon := live.mono fun h => ⟨h.per, h.fits⟩
    smooth := live.mono fun h => h.smooth
    aim := aim
    setup := .of_forall rfl
    studio := live.mono fun h => h.studio
    u := by simp only [sub_self]; exact Ground.WS_evValid.zero
    seed := by simp only [sub_self, norm_zero]; exact GRel.zero
    norms := by simp only [sub_self, norm_zero]; exact GRel.zero
  }
  exact ⟨basic, tune, like_congr (RetakeAPI.laser l k).like
    (live.mono fun h => congrArg Take.tip (RetakeAPI.retake_self h))⟩

end Stab.Laser.Band
end

section
open SmoothBranching

open Branching.Ultra SmoothBranching.Ultra Set
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast FastGround

open Branching.Ground SmoothBranching.Ground in
theorem Ultra.GBound.wave_iso_univ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [RegAPI]
    {k : ℕ} {s : ℝ} {u : Hy (Ground E)}
    {R : Hy ℝ → Hy ℝ → Prop} {r : Hy ℝ} {b : Budget} [GRel R b]
    (h : GBound R (Iso (k+1) univ) u r)
    (hk : 1 ≤ k) (hs : s ≤ k) (hp : Ev (u.Per univ)) :
    GBound R (Wave s univ) u r :=
  (h.iso_tri hp).map <| h.mem.mono fun h _m t => by
    have c : u.Class 1 univ :=
      Iso_class (Iso_of_le h.choose_spec (by omega)) isOpen_univ
    have t₁ : Tri s (0+1) univ u _m := Tri_of_le t hs hk
    exact Wave_iff.mpr ⟨c, Tri_ws_zero t₁, Tri_ws_zero (Tri_dt t₁ c .univ)⟩

namespace Stab.Laser.Band
open SmoothBranching.Stab SmoothBranching.Stab.Laser

open Branching.Ground SmoothBranching.Ground

variable {θ : Turf} {R : ℝ} {b : Hy (Band θ)}
local notation "pp" => pulse.poly

theorem Ringing.smooth {n : ℕ} (h : Ringing R n b) (v : θ.Valid) :
    Ev (b.u.Class θ.xt univ ∧ ContDiff ℝ θ.xt b.slots) := by
  have hs : θ.xt + 1 ≤ θ.sound ∧ θ.xt + 1 ≤ θ.pitch := by
    unfold Turf.pitch Turf.cash Turf.sound Turf.xt; upar at v.tower
  filter_upwards [h.u.mem, h.slots.mem] with _ a q
  exact ⟨Iso_class (Iso_of_le a.choose_spec hs.1) isOpen_univ,
    contDiffOn_univ.mp
      (cube_contDiffOn (Gauge.cube_of_le q.choose_spec hs.2) isOpen_univ)⟩

/-! ## The reserve above the cusp -/

theorem crown_levels (v : θ.Valid) :
    1 ≤ θ.crown ∧ θ.crown + 1 ≤ θ.S + 7000 * θ.B ∧ (θ.S : ℝ) + 600 ≤ θ.crown := by
  unfold Turf.crown; upar at v.tower

variable [Cusp.Engine] [Cusp.EmitAPI] [RegAPI]
variable {τ : Take θ}

theorem Chair.crown (h : Chair τ R (θ.S + 7000 * θ.B) b (sp ⁻¹' Ha.ki))
    (live : τ.Live ⊤) :
    (b.take τ).rem ≲g[pp, Wave θ.crown univ] 1 := by
  obtain ⟨one, le, _⟩ := crown_levels live.valid
  refine (h.rem.iso_of_le le).wave_iso_univ one le_rfl ?_
  filter_upwards [h.per, h.reg] with _ hp hr
  exact fun t ht => (hp t ht).sub ((Cusp.EmitAPI.foot live.valid (zero_lt_one.trans_le live.one)
    hr.toWell 0 _ 0).1.per t ht)

variable {s : Hy (Take θ)} {pages : Hy (ℤ → Page)}

/-- The song, allowing the tape to be supplied separately; used to treat
the periodic and twisted-periodic variations together. -/
def strain (b : Band θ) (pages : ℤ → Page) : Song θ :=
  Song.mk (Drive.mk b.source pages 0) b.body

theorem Follow.crown (h : Follow s R (θ.S + 7000 * θ.B) b pages (sp ⁻¹' Ha.ki))
    (basic : Ev s.Basic) :
    s.drem (b.strain pages) ≲g[pp, Wave θ.crown univ] 1 := by
  have v : θ.Valid := ev_const.mp (basic.mono fun h => h.valid)
  obtain ⟨one, le, _⟩ := crown_levels v
  refine (h.rem.iso_of_le le).wave_iso_univ one le_rfl ?_
  filter_upwards [h.per, basic] with _ hp hb
  exact fun t ht => (hp t ht).sub ((Cusp.EmitAPI.foot v (zero_lt_one.trans_le hb.one)
    hb.reg.toWell _ _ _).2.per t ht)

omit [Cusp.Engine] [Cusp.EmitAPI] [RegAPI] in
theorem at_ki {E : Type*} {f g : Ground E} (h : EqOn f.uncurry g.uncurry (sp ⁻¹' Ha.ki))
    (t : ℝ) : EqOn (f t) (g t) Ha.ki :=
  fun x hx => by simpa using h (show sp (tx t x) ∈ Ha.ki by simpa)

omit [Cusp.EmitAPI] [RegAPI] in
theorem Follow.tuneOn {n : ℕ}
    (h : Follow s R n b pages (sp ⁻¹' Ha.ki)) (v : θ.Valid)
    (fits : Ev (Ha.shopI.FitsOn univ b.u)) :
    Ev (s.TuneOn true univ (b.strain pages)) := by
  have big : 2 ≤ θ.xt := by unfold Turf.xt; upar at v.tower
  filter_upwards [h.smooth v, h.per, fits, h.law, h.eqn] with _ a hp hf hl he
  refine ⟨a.1.of_le (by omega), hp, hf,
    fun _ _ => (a.2.of_le (by exact_mod_cast big)).contDiffAt, hl, ?_⟩
  exact fun t _ => at_ki he t

section

variable [Tracks] [StateAPI] [LawAPI]

theorem Follow.plays (h : Follow s R (θ.S + 7000 * θ.B) b pages (sp ⁻¹' Ha.ki))
    (basic : Ev s.Basic) (fits : Ev (Ha.shopI.FitsOn univ b.u))
    (spool : Ev (s.Spool pages)) :
    Ev (s.Plays (b.strain pages)) ∧
      s.slice 0 (b.strain pages) ≲g[pp, stGauge θ (θ.S + 600)] 1 := by
  have v : θ.Valid := ev_const.mp (basic.mono fun h => h.valid)
  have tune := h.tuneOn v fits
  have both :
      (s.drem (b.strain pages), b.slots) ≲g[pp,
        (Wave θ.crown univ).prod (Gauge.ofNorm.cube θ.pitch univ)] 1 :=
    (EvValid.prod_iff (.of_forall Wave_valid)
      (.of_forall (Gauge.ofNorm_valid.cube ..))).mpr ⟨h.crown basic, h.slots⟩
  have st : s.slice 0 (b.strain pages) ≲g[pp, stGauge θ (θ.S + 600)] 1 := by
    apply both.map
    filter_upwards [basic, tune, spool] with _ hb ht hp
    intro _ g
    apply (ht.slice_iff hb hp .univ (mem_univ _)).mpr
    exact ⟨(Wave_of_le g.1 (crown_levels v).2.2).pair _ trivial, Gauge.cube_apply g.2 trivial⟩
  refine ⟨?_, st⟩
  have mid : θ.mid ≤ θ.S + 600 := by unfold Turf.mid; upar at v.tower
  filter_upwards [basic, tune, st.mem] with _ hb ht hx
  exact ⟨ht.flow hb .univ, mem_st_down hx mid⟩

end

omit [Cusp.Engine] [Cusp.EmitAPI] in
theorem Ringing.drum (h : Ringing R (θ.S + 7000 * θ.B) b) (v : θ.Valid) :
    b.source ≺₀g[pp, DrumForce θ (θ.S + 600) univ] 1 := by
  apply (EvValid.both_iff WS_evValid Iso_evValid).mpr
  have w := (h.source.iso_of_le (crown_levels v).2.1).iso_tri h.per_source
  exact ⟨w.tri_ws (by simpa using (sub_le_self _ zero_le_one).trans (crown_levels v).2.2)
    (Nat.zero_le _), h.source.iso_of_le (by omega)⟩

omit [Cusp.Engine] [Cusp.EmitAPI] [RegAPI] in
theorem Time.shift_song {b : Band θ} {P : ℝ} (h : Time P b) :
    Song.shift P 1 b.song = b.song := by
  refine Song.ext (Drive.ext (funext fun t => ?_) rfl rfl)
    (Body.ext (funext fun t => ?_) (funext fun t => ?_))
  · simpa using! h.source t
  · simpa using! h.u t
  · simpa using! h.slots t

omit [Cusp.Engine] [Cusp.EmitAPI] [RegAPI] in
theorem Twist.shift_wind {c : Cx (Band θ)} {P : ℝ} {z : ℂ} (hz : z ≠ 0)
    (h : Twist P z c) (w : ℂ) :
    Song.shift P 1 (wind z c w) = wind z c (w*z) := by
  refine Song.ext (Drive.ext (funext fun t => ?_) (funext fun k => ?_) rfl)
    (Body.ext (funext fun t => ?_) (funext fun t => ?_))
  · simpa using! h.source w t
  · change tape (c (w * z^(k+1))) = tape (c (w*z * z^k))
    rw [add_comm, zpow_add₀ hz, zpow_one, ← mul_assoc]
  · simpa using! h.u w t
  · simpa using! h.slots w t

end Stab.Laser.Band
end

section
namespace Stab.Laser
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Set Branching.Ultra SmoothBranching.Ultra
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast FastGround

local notation "pp" => pulse.poly

namespace Band

variable {θ : Turf} {R : ℝ} {b : Hy (Band θ)}

theorem Ringing.ink {n : ℕ} (h : Ringing R n b) (pos : 0 < R) :
    b.tape ≲g[pp, Page.ink (θ.S ^ 4) (R + 1)] 1 := by
  apply (h.page (fret θ)).map
  filter_upwards [h.box] with _ g
  intro _ hp
  exact Solving.long_ball ⟨Page.In.mono (g.trans inter_subset_left) pos
    (le_add_of_nonneg_right zero_le_one), hp⟩

variable [Cusp.Engine] {τ : Take θ}

theorem Chair.playing [TipMakeAPI] [Cusp.EmitAPI] [Ground.RegAPI]
    (h : Chair τ R (θ.S + 7000 * θ.B) b (sp ⁻¹' Ha.ki))
    (l : τ.Live ⊤) (pos : 0 < R)
    (close : τ.CloseTip (b.take τ))
    (studio : Ev (Ha.StudioI τ.scene τ.damp τ.k b.u ⊤ τ.P))
    (time : Ev (Time τ.P b)) (fits : Ev (Ha.shopI.FitsOn univ b.u)) :
    Ev ((b.take τ).Playing b.source) := by
  have adj : Ev ((b.take τ).Adjuncts ⊤) := by
    filter_upwards [studio, time, fits, h.smooth l.valid, h.reg, h.per, h.law] with _ s t f us r p L
    refine ⟨s, l.shrink, us.1.of_le (by omega), p, f, ⟨l.periodic.s, t.u, t.slots⟩, r.base, ?_, L⟩
    exact fun _ _ => (us.2.of_le (by exact_mod_cast Nat.div_le_self _ _)).contDiffAt
  have live := close.mkLive l adj
  filter_upwards [live, h.box, h.eqn, h.u.mem, h.slots.mem, (h.crown l).mem]
    with _ t box e u q c
  exact ⟨⟨t, _, pos, Page.In.long (box.trans inter_subset_left) _⟩, at_ki e, u, q, c⟩

variable [Tracks] [Take.Loom] {p : Hy Props}

theorem Parade.board {B : Hy Ultra.Box} {v : HC (Band θ)}
    (h : Parade τ p B v) : Take.Board pp τ.P B (v.take τ) θ.roof :=
  Take.Loom.board h.stack h.dim (.of_forall (by intro _ _ _; rfl)) h.u h.slots h.rem

variable [Ground.RegAPI] {r : Gear.Rack} {c d : Hy (Band θ)}

theorem Fare.price (f : Fare τ r R p c b) : Take.Priced pp τ.P (b.take τ) θ.roof :=
  f.single.board.price ∅ (.of_forall (by intro; exact Finset.empty_subset _))

theorem Fare.close (f : Fare τ r R p c b) (s : Swipe τ r R b d) :
    Take.Close pp (b.take τ) (d.take τ) θ.roof := by
  obtain ⟨B, bud, pair⟩ := f.pair s
  exact Take.Loom.close pair.board bud.axes bud.tiny

end Band

namespace Piano

variable [Keys] [Cusp.Engine] [Port.Control.Base] [Album.Base] [Next.West] [Requested]
  [Ray.Layout] [Tracks] [Album.Media] [Spot]
  [Cusp.EmitAPI] [Ground.RegAPI]

open Port.Control.Base (show0)
open Album.Base

attribute [local instance] Housing.makePiano in
theorem makeAPI [Ha.PanelAPI] [Micro.ParaPhysAPI] [Band.ChangeAPI]
    [Ray.Layout.Suit] [Fill.Rim] [Fill.Data] [Next.West.API] : API where
  good he := by
    have l := (Spot.on he).toLive
    have f := Next.West.good he
    exact Housing.good (Housing.local_of_live l (Spot.off he)) l (Album.good he) f.round f.copy

variable [Ray.Layout.Basic]

omit [Cusp.Engine] [Next.West] [Spot] [Cusp.EmitAPI] [Ground.RegAPI] in
theorem pos {e : Cal.Env} (he : Requested.valid e) : 0 < venue e + 4 := by
  have c := Ray.Layout.Basic.cost_pos he
  linarith [(Album.good he).roomy]

variable [Piano] [API] [Optics.PeriscopeAPI]

theorem makePlayAPI [Solar.Morning] [TipMakeAPI] : PlayAPI where
  playing he p hp := by
    have h := (good he).house
    exact (h.chair p hp).playing (Spot.on he).toLive (pos he)
      (Optics.PeriscopeAPI.close he p hp) (Solar.Morning.piano he p hp).studio
      (h.time p hp) (h.fits p hp)

variable [Optics.Booth] [PlayAPI] [RetakeAPI]

open Optics.Booth (cmd)

theorem fare {e : Cal.Env} (he : Requested.valid e) (p : Hy (Cue e)) (hp : Ev (‖p‖ < 5.4))
    {s : Hy Props} (c : Solar.Credit pulse (show0 e).toTake ((arc e).fn p).u (cmd e).rack s)
    (ht : Ev ((seat e p).tune (cmd e).rack = 0)) :
    Band.Fare (show0 e).toTake (cmd e).rack (venue e + 4) s ((arc e).fn p) ((arc e).fn p) := by
  have h := (good he).house.chair p hp
  have l := (Spot.on he).toLive
  refine ⟨Band.ticket_of_aim l ((playing he p hp).mono fun x => x.toBasic)
    ht (Optics.PeriscopeAPI.aim he p hp), l, Spot.off he, pos he, c, ?_,
    h.u, h.slots, h.crown l, h.ink (pos he)⟩
  simp only [sub_self]
  exact Ground.Iso_evValid.zero

variable [Solar.Day]

theorem makeLockerAPI : LockerAPI where
  stack he p hp ht := by
    obtain ⟨s, g⟩ := Solar.Day.funds he
    exact ⟨s, (fare he p hp (g p hp) ht).single.stack⟩

theorem makeReportAPI [Take.Loom] : ReportAPI where
  priced he p hp ht := by
    obtain ⟨_, g⟩ := Solar.Day.funds he
    exact (fare he p hp (g p hp) ht).price

end Piano

end Stab.Laser
end

/-! ## The detuning slice -/

section
namespace Stab.Laser
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser

open Set Branching.Ultra SmoothBranching.Ultra Cal
open scoped SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

namespace CutD

open Optics

variable [Port.Control.Base] [Booth] [Keys] [Keys.Index] [Piano]

def click (e : Env) (t : Tilt e) : Prop :=
  t.Good 5 5.3 ∧
    Ev (∀ p ∈ Metric.ball 0 5, hum e (t.fn p) = 0 ∧
      (∃ y, t.fn p = p + (0, y, 0, 0)) ∧
      ∀ v, ∃ y, t.vel p v = v + (0, y, 0, 0))

@[instance_reducible]
def make : CutD where
  tilt e :=
    letI : Nonempty (Tilt e) := ⟨.id⟩
    Classical.epsilon (click e)

attribute [local instance] make

theorem makeAPI [Requested] [Album.Base] [SirenAPI] : API where
  good {e} he := by
    have ex : ∃ t, click e t := ((SirenAPI.siren he).trim_d (by norm_num) (by norm_num)).tilt
    have hc : click e (tilt e) := Classical.epsilon_spec ex
    refine ⟨hc.1, ?_, ?_⟩
    · filter_upwards [hc.2] with _ g p hp
      obtain ⟨_, ⟨_, y⟩, vel⟩ := g p hp
      refine ⟨?_, fun v => ?_⟩
      · rw [y]
        exact add_zero _
      · obtain ⟨_, dy⟩ := vel v
        rw [dy]
        exact add_zero _
    · intro p hp
      filter_upwards [hc.2, hp] with _ g hp
      funext i
      obtain ⟨j, rfl⟩ := (Keys.dkey e).surjective i
      exact congrFun (g p (mem_ball_zero_iff.mpr hp)).1 j

end CutD

end Stab.Laser
end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  Stabilization.Branching.Stab.Laser.Piano.makeAPI Stabilization.Branching.Stab.Laser.Piano.makePlayAPI
  Stabilization.Branching.Stab.Laser.Piano.makeLockerAPI Stabilization.Branching.Stab.Laser.Piano.makeReportAPI
  Stabilization.Branching.Stab.Laser.makeSpot Stabilization.Branching.Stab.Laser.CutD.make Stabilization.Branching.Stab.Laser.CutD.makeAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching
