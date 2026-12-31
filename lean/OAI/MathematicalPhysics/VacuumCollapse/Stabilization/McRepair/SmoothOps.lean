module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rings
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBWard
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVMcRepairCyclic
public import OAI.MathematicalPhysics.VacuumCollapse.IVTaylorAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Scene
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringAct
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.WiringGauge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.McRepair

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# Constraint propagation in the working chamber

A local-to-global identity for the cutoff constraint. Where the cutoff is
changing, we allow arbitrary boundary data compatible with the constraint.
Farther in we invoke the Ward identities: the constraint is driven by the
reduced residual, and these in turn give the physical vacuum residual.

We also spell out actuator localization in this entrance region. Sensors
and senders lie deep inside, but feedback makes locality worth tracking:
whenever a field is cut off under sensors, it is kept there.
-/

set_option autoImplicit false

noncomputable section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
section
open Stabilization.Branching

open Set Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Micro Stabilization.Branching.Micro SmoothBranching.Ground Stabilization.Branching.Ground Real SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.WJ Stabilization.Branching.WJ
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-!
## Three cutoffs in the expanding depth

* `χ`: focus on the working chamber.
* `η`: a little further in, to keep away from the cutoff derivatives. We also blend
  the physical trial from incident to fully decoded in this region.
* `μ`: both-sided; localizes an incident calculation to an entrance neighborhood.

-/

@[expose] public section

def χ (r : ℝ) : ℝ := smoothTransition (50000 * (r - 0.12755))
def η (r : ℝ) : ℝ := smoothTransition (50000 * (r - 0.1277))
def μ (r : ℝ) : ℝ := χ r * smoothTransition (50000 * (0.1305 - r))

variable {r : ℝ}

theorem χ_lo (hr : r ≤ 0.12755) : χ r = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem χ_hi (hr : 0.1276 ≤ r) : χ r = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem η_lo (hr : r ≤ 0.1277) : η r = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem η_hi (hr : 0.1278 ≤ r) : η r = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem μ_lo (hr : r ≤ 0.130) : μ r = χ r := by
  rw [μ, smoothTransition.one_of_one_le (by linarith), mul_one]

theorem μ_hi (hr : 0.1305 ≤ r) : μ r = 0 := by
  rw [μ, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

def depth (z : V 4) : ℝ := torRadF (sp z)

theorem depth_tx (t : ℝ) (x : V 3) : depth (tx t x) = torRadF x := by simp [depth]

theorem depth_cont : Continuous depth :=
  continuous_torRadF.comp continuous_sp

variable {z : V 4}

theorem depth_lt (hz : depth z < r) : ∀ᶠ y in 𝓝 z, depth y < r :=
  depth_cont.continuousAt.eventually (gt_mem_nhds hz)

theorem lt_depth (hz : r < depth z) : ∀ᶠ y in 𝓝 z, r < depth y :=
  depth_cont.continuousAt.eventually (lt_mem_nhds hz)

structure Mask (f : ℝ → ℝ) : Prop where
  cd : ContDiff ℝ ∞ f
  low : ∀ r < 0.1, f r = f 0

theorem χ_mask : Mask χ :=
  ⟨by unfold χ; fun_prop, fun _ h => by rw [χ_lo (by linarith), χ_lo (by norm_num)]⟩

theorem η_mask : Mask η :=
  ⟨by unfold η; fun_prop, fun _ h => by rw [η_lo (by linarith), η_lo (by norm_num)]⟩

theorem μ_mask : Mask μ :=
  ⟨χ_mask.cd.mul (by fun_prop),
    fun _ h => by rw [μ_lo (by linarith), μ_lo (by norm_num), χ_mask.low _ h]⟩

variable {f : ℝ → ℝ}

theorem Mask.compl (h : Mask f) : Mask (1 - f) :=
  ⟨contDiff_const.sub h.cd, fun _ hr => congrArg (fun a => 1 - a) (h.low _ hr)⟩

def plume (f : ℝ → ℝ) : Ground ℝ :=
  fun _ x => f (torRadF x)

theorem plume_time (f : ℝ → ℝ) (P : ℝ) : Function.Periodic (plume f) P :=
  fun _ => rfl

theorem Mask.profile (h : Mask f) : Profile ⊤ (plume f) := by
  refine ⟨contDiff_iff_contDiffAt.mpr fun z => ?_, fun t x k => congrArg f (torRadF_per x k)⟩
  rcases lt_or_ge (depth z) 0.1 with hz | hz
  · refine (contDiffAt_const (c := f 0)).congr_of_eventuallyEq ?_
    exact (depth_lt hz).mono fun y hy => h.low _ hy
  obtain ⟨k, _, e⟩ := torRadF_cube (sp z)
  let g y := sp y + grid k
  have hg : ContDiff ℝ ∞ g := contDiff_sp.add contDiff_const
  have hz' : g z ∈ interior cube := interior_cube_of_radF (e ▸ hz)
  refine (h.cd.comp (contDiff_radF.comp hg)).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hg.continuous.continuousAt.preimage_mem_nhds
    (mem_interior_iff_mem_nhds.mp hz')] with y hy
  exact congrArg f ((torRadF_per (sp y) k).symm.trans (torRadF_eq hy))

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def cut (f : ℝ → ℝ) (u : Ground E) : Ground E :=
  fun t x => plume f t x • u t x

theorem cut_uncurry (u : Ground E) :
    (cut f u).uncurry z = f (depth z) • u.uncurry z := rfl

@[simp] theorem cut_zero : cut f (0 : Ground E) = 0 :=
  funext fun _ => funext fun _ => smul_zero _

theorem cut_χ_here (hz : 0.1276 < depth z) (u : Ground E) :
    (cut χ u).uncurry =ᶠ[𝓝 z] u.uncurry := by
  filter_upwards [lt_depth hz] with y hy
  rw [cut_uncurry, χ_hi hy.le, one_smul]

end

/-! ## Constraint propagation in the working chamber -/

@[expose] public section

local notation "U" => Ground (Ten ℝ)
local notation "Z" => Ground (Vec ℝ)

/-- Scene of interest (no allocation signal). -/
abbrev scene (s : Setup) := s.expand 0

def joint (s : Setup) (u : U) : Z := cut χ ((scene s).C u)
def resid (s : Setup) (u : U) : U := cut χ ((scene s).F u)

def divStress (s : Setup) (u : U) (f : U) : Z :=
  Aux.c.invN u ((scene s).D u f)

/-- Equivalent form of the constraint propagation operator. -/
def prop (s : Setup) (u : U) (x : Z) : Z :=
  divStress s u ((scene s).B u x)

def drive (s : Setup) (u : U) (f : U) : Z :=
  divStress s u (NE u f)

def stress (s : Setup) (u : U) : U :=
  NE u (resid s u) - (scene s).B u (joint s u)

variable {P : ℝ} {s : Setup} {z : V 4}

private theorem mute {E : Type} [Zero E] (hs : s.RightE 4 P)
    {f : Ground E} (h : footprint f ⊆ s.senders) (hp : ∀ t, TPer (f t))
    (hz : depth z < 0.138) : f.uncurry z = 0 := by
  obtain ⟨k, hk, r⟩ := torRadF_cube (sp z)
  change f (z 0) (sp z) = 0
  rw [← hp (z 0) (sp z) k]
  by_contra hn
  have d := (hs.supp (.inr (h (tx_mem_footprint hk hn)))).1
  rw [sp_tx, ← r] at d
  exact (not_lt_of_ge d.le) hz

private theorem mute_act (hs : s.RightE 4 P)
    (m : Signals ℝ) (hz : depth z < 0.138) :
    ((scene s).act m).uncurry z = 0 :=
  mute hs (by simpa only [scene, s.expand_senders] using (scene s).footprint_act m)
    (Shape.act (k := 3) (hs.shape 0) m).per hz

theorem env_low (hs : s.RightE 4 P) (D : Doctrine) (u : U)
    (hz : depth z < 0.138) :
    (D.env (scene s) u).uncurry z = (scene s).envBase.uncurry z := by
  exact (congrArg ((scene s).envBase.uncurry z + ·)
    (mute_act hs (D.signals (scene s) u) hz)).trans (add_zero _)

theorem Cfull_low (hs : s.RightE 4 P) (D : Doctrine) (u : U)
    (hz : depth z < 0.138) :
    (D.Cfull (scene s) u).uncurry z = (D.localC (scene s) u).uncurry z :=
  congrArg (fun e => D.C (e, u.j1.uncurry z)) (env_low hs D u hz)

theorem Cfull_local (hs : s.RightE 4 P) (D : Doctrine) {u v : U}
    (hz : depth z < 0.138) (e : u.uncurry =ᶠ[𝓝 z] v.uncurry) :
    (D.Cfull (scene s) u).uncurry z = (D.Cfull (scene s) v).uncurry z := by
  rw [Cfull_low hs D _ hz, Cfull_low hs D _ hz]
  apply congrArg (fun a => D.C ((scene s).envBase.uncurry z, a))
  change u.j1.uncurry z = v.j1.uncurry z
  rw [uncurry_j1, uncurry_j1]
  exact j1_congr e

theorem dCfull_low (hs : s.RightE 4 P) (D : Doctrine) (u w : U)
    (hz : depth z < 0.138) :
    (D.dCfull (scene s) u w).uncurry z = (D.dlocalC (scene s) u w).uncurry z := by
  change fderiv ℝ D.C ((D.env (scene s) u).uncurry z, u.j1.uncurry z)
    (((scene s).act _).uncurry z, w.j1.uncurry z) = _
  rw [env_low hs D _ hz, mute_act hs _ hz]
  rfl

private theorem pushC_low (hs : s.RightE 4 P) (q : Z) (hz : depth z < 0.138) :
    ((scene s).pushC q).uncurry z = 0 := by
  unfold Ground.uncurry Scene.pushC push
  refine Finset.sum_eq_zero ?_
  intro i _
  have h := mute hs (s.sendC_subset i) (hs.smooth.sendC i).per hz
  exact (congrArg (_ • ·) h).trans (smul_zero _)

private theorem B_low (hs : s.RightE 4 P) (u : U) {x y : Z}
    (hz : depth z < 0.138) (e : x.uncurry =ᶠ[𝓝 z] y.uncurry) :
    ((scene s).B u x).uncurry z = ((scene s).B u y).uncurry z := by
  change ((scene s).localB u x).uncurry z +
      Reduced.sendRaise (u.uncurry z) (((scene s).pushC x).uncurry z) =
    ((scene s).localB u y).uncurry z +
      Reduced.sendRaise (u.uncurry z) (((scene s).pushC y).uncurry z)
  rw [pushC_low hs _ hz, pushC_low hs _ hz]
  refine congrArg (· + _) ?_
  have h : x.j1.uncurry z = y.j1.uncurry z := by
    rw [uncurry_j1, uncurry_j1]; exact j1_congr e
  exact congrArg (Reduced.B _) h

theorem B_high (hs : s.RightE 4 P) (u : U) (hz : 0.1276 < depth z) :
    ((scene s).B u (joint s u)).uncurry z =
      ((scene s).B u ((scene s).C u)).uncurry z := by
  refine Scene.B_congr ?_ ?_
  · change (joint s u).j1.uncurry z = ((scene s).C u).j1.uncurry z
    rw [uncurry_j1, uncurry_j1]
    exact j1_congr (cut_χ_here hz _)
  · intro y hy _
    have : 0.1276 < depth y :=
      lt_of_lt_of_le (lt_trans (by norm_num) (hs.supp (.inl hy)).1) (le_torRadF _)
    exact (cut_χ_here this _).self_of_nhds

private theorem div_congr (s : Setup) (u : U) {f g : U}
    (e : f.uncurry =ᶠ[𝓝 z] g.uncurry) :
    (divStress s u f).uncurry z = (divStress s u g).uncurry z := by
  have h : f.j1.uncurry z = g.j1.uncurry z := by
    rw [uncurry_j1, uncurry_j1]; exact j1_congr e
  unfold divStress Aux.invN Ground.uncurry Scene.D
  beta_reduce
  rw [show f.j1 _ _ = g.j1 _ _ from h]

private theorem div_smul (s : Setup) (u : U) (a : ℝ) (f : U) :
    divStress s u (a • f) = a • divStress s u f := by
  funext t x
  have e : (a • f).j1 t x = a • f.j1 t x := by
    refine Prod.ext rfl (funext fun i => ?_)
    change pd i (a • f.uncurry) (tx t x) = _
    rw [pd, fderiv_const_smul_field]
    rfl
  unfold divStress Aux.invN Scene.D
  rw [e, map_smul, Matrix.mulVec_smul]
  rfl

theorem prop_smul (s : Setup) (u : U) (a : ℝ) (x : Z) :
    prop s u (a • x) = a • prop s u x := by
  unfold prop
  rw [Scene.B_smul, div_smul]

theorem prop_zero (s : Setup) (u : U) : prop s u 0 = 0 := by
  simpa using prop_smul s u 0 0

theorem drive_zero (s : Setup) (u : U) : drive s u 0 = 0 := by
  rw [drive, NE_zero]
  simpa using div_smul s u 0 0

theorem ground_ext {E : Type} {f g : Ground E}
    (h : ∀ z, f.uncurry z = g.uncurry z) : f = g := by
  funext t x
  rw [← uncurry_tx f, ← uncurry_tx g, h]

variable [WardAPI] {u : U}

/-- Identity of propagation operator and stability operator. -/
theorem prop_eq {x : Z} (h : ∀ z, (scene s).Desk .e u z)
    (hx : x.Class 2 univ) :
    prop s u x = (scene s).aux .c u x := by
  have e : (scene s).D u ((scene s).B u x) = NC u ((scene s).aux .c u x) := by
    apply ground_ext
    intro z
    rw [(h z).aux_c (hx.at trivial), (h z).D_eq]
  rw [prop, divStress, e]
  apply ground_ext
  exact fun z => Aux.invN_N _ (h z).good _

private theorem full_prop (h : ∀ z, (scene s).Desk .e u z)
    (hc : ((scene s).C u).Class 2 univ) (hn : s.na = 0) :
    prop s u ((scene s).C u) = drive s u ((scene s).F u) := by
  have e : NC u ((scene s).aux .c u ((scene s).C u)) =
      (scene s).D u (NE u ((scene s).F u)) := by
    apply ground_ext
    exact fun z => (h z).tint.Cward_zero hn
  rw [prop_eq h hc, drive, divStress, ← e]
  symm
  apply ground_ext
  exact fun z => Aux.invN_N _ (h z).good _

omit [WardAPI] in
private theorem NE_high (s : Setup) (u : U) (hz : 0.1276 < depth z) :
    (NE u (resid s u)).uncurry z = (NE u ((scene s).F u)).uncurry z :=
  congrArg (Reduced.normE (u.uncurry z)).mulVec (cut_χ_here hz _).self_of_nhds

/-- On the covered part we can work with the cut fields in the physical identity. -/
theorem stress_eq (hs : s.RightE 4 P) (hn : s.na = 0)
    (h : (scene s).Desk .e u z) (hz : 0.1276 < depth z) :
    (stress s u).uncurry z = weft .e u z := by
  change (NE u (resid s u)).uncurry z - ((scene s).B u (joint s u)).uncurry z = _
  rw [NE_high s u hz, B_high hs u hz, h.ward,
    Scene.alloc_eq_zero (show (scene s).setup.na = 0 from hn)]
  rw [show (0 : U).uncurry z = 0 from rfl, sub_zero, add_sub_cancel_right]

/-- Global cutoff propagation formula. -/
theorem prop_joint (hs : s.RightE 4 P) (hn : s.na = 0)
    (h : ∀ z, (scene s).Desk .e u z) (hc : ((scene s).C u).Class 2 univ)
    {q : Z} (he : ∀ y, depth y < 0.130 → (joint s u).uncurry y = q.uncurry y) :
    prop s u (joint s u) =
      cut η (drive s u (resid s u)) + cut (1 - η) (prop s u q) := by
  apply ground_ext
  intro z
  have blend (x y w : Vec ℝ) (c : ℝ) (h₁ : c ≠ 0 → x = y)
      (h₂ : c ≠ 1 → x = w) : x = c • y + (1-c) • w := by
    rcases eq_or_ne c 0 with rfl | h0
    · simpa using h₂ zero_ne_one
    rcases eq_or_ne c 1 with rfl | h1
    · simpa using h₁ one_ne_zero
    rw [← h₁ h0, ← h₂ h1, ← add_smul, add_sub_cancel, one_smul]
  apply blend _ ((drive s u (resid s u)).uncurry z)
    ((prop s u q).uncurry z) (η (depth z))
  · intro hη
    have hz : 0.1276 < depth z :=
      lt_trans (by norm_num) (lt_of_not_ge (mt η_lo hη))
    trans (prop s u ((scene s).C u)).uncurry z
    · exact div_congr s u ((lt_depth hz).mono fun _ hy => B_high hs u hy)
    · rw [full_prop h hc hn]
      exact div_congr s u ((lt_depth hz).mono fun _ hy => (NE_high s u hy).symm)
  · intro hη
    have hz : depth z < 0.130 :=
      lt_trans (lt_of_not_ge (mt η_hi hη)) (by norm_num)
    apply div_congr s u
    filter_upwards [depth_lt hz] with y hy
    exact B_low hs u (lt_trans hy (by norm_num)) ((depth_lt hy).mono he)

end

end

/-!
## Smoothness of the cutoff Ward operators

We need no uniform bounds over backgrounds: the mixed error argument only
passes through fixed smooth mappings (known before the probe wavelength).
Here we verify smoothness over the cyclic scale, locally about a ready
background. Thus even though the operators are the unclipped ones we can
use clipped estimates for F, C and the environment.

We always work at d=5 in the cube-scale maps, enough for four actual
parameter derivatives.
-/

open Stabilization.Branching

open Set Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.WJ Stabilization.Branching.WJ
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

/-!
## Ambient chamber hypotheses at working regularity
-/

@[expose] public section

local notation "U" => Ground (Ten ℝ)
local notation "Z" => Ground (Vec ℝ)

/-- A level chosen with a few spare derivatives. These hypotheses are open in
the field variable. -/
structure Room (γ : ℕ) (P : ℝ) (k : ℕ) (s : Setup) (u : U) : Prop where
  pos : 0 < P
  setup : s.RightE ↑(k+4 : ℕ) P
  periodic : (scene s).Periodic P
  no_alloc : s.na = 0
  mem : (Cyclic P (k+4)).mem u
  ready : Ready γ univ u

variable {P : ℝ} {k : ℕ}

namespace Room

variable {γ : ℕ} {s : Setup} {u : U} (h : Room γ P k s u)
include h

theorem right : s.RightE 4 P :=
  h.setup.of_le (by exact_mod_cast show 4 ≤ k+4 by omega)

theorem shape {j : ℕ∞} (hj : j ≤ ↑(k+4 : ℕ)) : Shape j (scene s) :=
  (h.setup.of_le hj).shape 0

variable [ClipAPI]

theorem around : ∀ᶠ v in (Cyclic P (k+4)).around u, Room γ P k s v := by
  filter_upwards [cyclic_valid.around_mem h.mem,
    h.ready.around_cyclic h.mem h.pos (by omega)] with v hv hr
  exact ⟨h.pos, h.setup, h.periodic, h.no_alloc, hv, hr⟩

theorem good (t x) : Reduced.Good (u t x) :=
  ClipAPI.safe_good (h.ready _ _ trivial)

theorem desk (z) : (scene s).Desk .e u z :=
  ⟨h.right.shape 0, rfl,
   (cyclic_class h.mem (j := 3) (by omega)).at trivial, h.good _ _⟩

private theorem matchClip : MatchClip γ (scene s) u :=
  ClipAPI.match_ready h.ready (fun _ _ => trivial)

theorem eval : (clip γ).eval (scene s) u = (scene s).F u :=
  funext fun _ => funext fun _ => h.matchClip.eval (h.ready _ _ trivial)

theorem C : (clip γ).Cfull (scene s) u = (scene s).C u :=
  funext fun _ => funext fun _ => h.matchClip.C (h.ready _ _ trivial)

variable [Taylor.API]

omit [ClipAPI] in
private theorem system :
    Taylor.SmoothSystem (Cyclic P (k+4)) (Cyclic P (k+2)) (Cyclic P (k+2)) (Cyclic P (k+2))
      (clip γ) (scene s) :=
  Taylor.API.smooth_cyclic γ
    (h.shape (by exact_mod_cast show (k+2)+1 ≤ k+4 by omega)) h.periodic (by omega)

theorem smooth_F :
    (Cyclic P (k+4)).SmoothNear (Cyclic P k) 5 (scene s).F u :=
  ((h.system.wave 5 h.mem).congr (h.around.mono fun _ h => h.eval)).lower_cyclic (by omega)

theorem smooth_C :
    (Cyclic P (k+4)).SmoothNear (Cyclic P k) 5 (scene s).C u :=
  ((h.system.gauge 5 h.mem).congr (h.around.mono fun _ h => h.C)).lower_cyclic (by omega)

theorem smooth_env :
    (Cyclic P (k+4)).SmoothNear (Cyclic P (k+2)) 5 (scene s).env u :=
  (h.system.env 5 h.mem).congr (h.around.mono fun _ h => h.matchClip.env)

end Room

end

/-! ## Smoothness of the cutoff Ward operators -/

section

local notation "U" => Ground (Ten ℝ)
local notation "Z" => Ground (Vec ℝ)

variable {A E F : Type} [AddCommGroup A] [Module ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Smooth to a cyclic level. -/
private abbrev To (p : Gauge A) (x : A) (P : ℝ) (k : ℕ) (f : A → Ground E) :=
  p.SmoothNear (Cyclic P k) 5 f x

variable {p : Gauge A} {x : A} {P : ℝ} {k : ℕ}

namespace To

variable {f : A → Ground E}

private theorem lower (hf : To p x P k f) {j} (h : j ≤ k) :
    To p x P j f := hf.lower_cyclic h

private theorem pair (hf : To p x P k f) {g : A → Ground F} (hg : To p x P k g) :
    To p x P k (fun a t z => (f a t z, g a t z)) :=
  hf.pair_cyclic hg

private theorem through (hf : To p x P k f) {j : ℕ} {L : Ground E → Ground F}
    (hL : (Cyclic P k).SmoothNear (Cyclic P j) 5 L (f x)) :
    To p x P j (fun a => L (f a)) :=
  hL.comp hf (by decide)

private theorem point [FiniteDimensional ℝ E] (hf : To p x P (k+1) f)
    (L : E → F) (hp : 0 < P)
    (hL : ∀ t z, ContDiffAt ℝ (5 + (k+1) : ℕ) L (f x t z)) :
    To p x P (k+1) (fun a t z => L (f a t z)) :=
  hf.through (smoothNear_cyclic_of_range hp hL hf.apply_mem
    (cyclic_continuous hf.apply_mem (by omega)))

private theorem jet [CompleteSpace E] (hf : To p x P (k+2) f) :
    To p x P (k+1) (fun a => (f a).j1) :=
  hf.through (smoothNear_cyclic_j1 (by omega) hf.apply_mem)

end To

public theorem Mask.smooth [FiniteDimensional ℝ E] {f : ℝ → ℝ} (hf : Mask f)
    (hp : 0 < P) {u : Ground E} (hu : (Cyclic P k).mem u) :
    (Cyclic P k).SmoothNear (Cyclic P k) 5 (cut f) u := by
  let h : To (Cyclic P k) u P k id := .id cyclic_valid hu
  have q := hf.profile.of_le (show (k:ℕ∞) ≤ ⊤ from le_top)
  have c : To (Cyclic P k) u P k (fun _ => plume f) :=
    .const cyclic_valid cyclic_valid hu
      (cyclic_mem.mpr ⟨fun _ _ => q.per _, plume_time _ _, q.iso (plume_time _ _) hp⟩)
  exact (c.pair h).through (smoothNear_cyclic (f := fun z : ℝ × E => z.1 • z.2)
    (contDiff_fst.smul contDiff_snd) (c.pair h).apply_mem)

/-! ## Feedback in the stress correction -/

public theorem smoothNear_csend [Taylor.API] {s : Scene} {d : ℕ}
    (hs : Shape (k+1) s) (hp : s.Periodic P)
    {z : Z} (hz : (Cyclic P 1).mem z) :
    (Cyclic P 1).SmoothNear (Cyclic P k) d s.csend z := by
  apply Gauge.SmoothNear.linearOn cyclic_valid cyclic_valid hz _
    (fun _ _ h h' => hs.smooth.csend_add (cyclic_continuous h le_rfl)
      (cyclic_continuous h' le_rfl))
    (fun a _ _ => s.csend_smul _ a)
  obtain ⟨C, h⟩ := Taylor.API.csend_bound hs hp
  exact ⟨|C|, abs_nonneg _, fun _ _ hg =>
    cyclic_valid.mono (h _ _ hg)
      (mul_le_mul_of_nonneg_right (le_abs_self C) (cyclic_valid.nonneg hg))⟩

private theorem pushC (s : Scene) (z : Z) :
    s.pushC z = fun t x => -(s.csend z t x).2.2.1.2 := by
  funext t x
  rw [Scene.csend, Scene.act_stress, Scene.actStress]
  exact (neg_neg _).symm

namespace To
open SmoothBranching.Extensions

private theorem normE {u f : A → U} (hu : To p x P (k+1) u) (hf : To p x P (k+1) f)
    (hp : 0 < P) (hg : ∀ t z, Reduced.Good (u x t z)) :
    To p x P (k+1) (fun a => NE (u a) (f a)) :=
  (hu.pair hf).point (fun z => (Reduced.normE z.1).mulVec z.2) hp
    (fun t z => (Reduced.normE_cd contDiffAt_fst (hg t z)).matrix_mulVec contDiffAt_snd)

private theorem normalize {u : A → U} {f : A → Z} (hu : To p x P (k+1) u)
    (hf : To p x P (k+1) f) (hp : 0 < P) (hg : ∀ t z, Reduced.Good (u x t z)) :
    To p x P (k+1) (fun a => Aux.c.invN (u a) (f a)) := by
  unfold Aux.invN
  rw [Aux.normal]
  refine (hu.pair hf).point (fun z => ((Reduced.normC z.1)⁻¹).mulVec z.2) hp ?_
  intro t z
  apply ContDiffAt.matrix_mulVec _ contDiffAt_snd
  apply ContDiffAt.matrix_inv
  · exact Reduced.normC_cd contDiffAt_fst (hg t z)
  · exact (hg t z).normC_det

variable [Taylor.API] [ClipAPI] {u : A → U} {s : Setup} {γ : ℕ}

private theorem B {f : A → Z}
    (hu : To p x P (k+4) u) (hf : To p x P (k+4) f)
    (h : Room γ P k s (u x)) :
    To p x P (k+2) (fun a => (scene s).B (u a) (f a)) := by
  have loc : To p x P (k+2) (fun a => (scene s).localB (u a) (f a)) :=
    (((hu.through h.smooth_env).pair (hu.lower (by omega))).pair
      (hf.jet.lower (by omega))).point (fun z => Reduced.B z.1 z.2) h.pos
      (fun t z => (Reduced.B_cd contDiffAt_fst (h.good t z)).clm_apply contDiffAt_snd)
  have hf' := hf.lower (show 1 ≤ k+4 by omega)
  have send : To p x P (k+2) (fun a => (scene s).csend (f a)) :=
    hf'.through (smoothNear_csend
      (h.shape (by exact_mod_cast show (k+2)+1 ≤ k+4 by omega)) h.periodic hf'.apply_mem)
  simp only [Scene.B_eq, pushC]
  exact loc.add (((hu.lower (by omega)).pair send).point
    (fun z => Reduced.sendRaise z.1 (-z.2.2.2.1.2)) h.pos
    (fun t z => (Reduced.sendRaise_cd contDiffAt_fst (h.good t z)).clm_apply
      contDiffAt_snd.snd.snd.fst.snd.neg))

private theorem divergence {f : A → U}
    (hu : To p x P (k+4) u) (hf : To p x P (k+2) f)
    (h : Room γ P k s (u x)) :
    To p x P (k+1) (fun a => divStress s (u a) (f a)) := by
  have stress : To p x P (k+1) (fun a => (scene s).D (u a) (f a)) :=
    ((((hu.through h.smooth_env).pair (hu.jet.lower (by omega))).lower (by omega)).pair
      hf.jet).point (fun z => Reduced.D z.1 z.2) h.pos
      (fun t z => (Reduced.D_cd contDiffAt_fst (h.good t z)).clm_apply contDiffAt_snd)
  exact (hu.lower (by omega)).normalize stress h.pos h.good

end To

private theorem inputs {u : Ground E} (hu : (Cyclic P k).mem u) :
    let g := (Cyclic (E := E) P k).prod (Cyclic (E := F) P k)
    To g (u, 0) P k Prod.fst ∧ To g (u, 0) P k Prod.snd := by
  intro g
  obtain ⟨r, hu⟩ := hu
  have hi := Gauge.SmoothNear.id (p := g) (d := 5) (x := (u, 0)) (cyclic_valid.prod cyclic_valid)
    ⟨r, hu, cyclic_valid.zero_of_nonneg (cyclic_valid.nonneg hu)⟩
  exact ⟨hi.fst cyclic_valid, hi.snd cyclic_valid⟩

namespace Room

variable {u : U} {s : Setup} {γ : ℕ}

public theorem smooth_normE [ClipAPI] (h : Room γ P k s u) :
    ((Cyclic P (k+4)).prod (Cyclic P (k+4))).SmoothNear (Cyclic P k) 5
      (fun z => NE z.1 z.2) (u, 0) :=
  let ⟨a, b⟩ := inputs h.mem
  (a.normE b h.pos h.good).lower (by omega)

variable [ClipAPI] [Taylor.API]

public theorem smooth_B (h : Room γ P k s u) :
    ((Cyclic P (k+4)).prod (Cyclic P (k+4))).SmoothNear (Cyclic P k) 5
      (fun z => (scene s).B z.1 z.2) (u, 0) :=
  let ⟨a, b⟩ := inputs h.mem
  (a.B b h).lower (by omega)

public theorem smooth_prop (h : Room γ P k s u) :
    ((Cyclic P (k+4)).prod (Cyclic P (k+4))).SmoothNear (Cyclic P k) 5
      (fun z => prop s z.1 z.2) (u, 0) :=
  let ⟨a, b⟩ := inputs h.mem
  (a.divergence (a.B b h) h).lower (by omega)

public theorem smooth_drive (h : Room γ P k s u) :
    ((Cyclic P (k+4)).prod (Cyclic P (k+4))).SmoothNear (Cyclic P k) 5
      (fun z => drive s z.1 z.2) (u, 0) :=
  let ⟨a, b⟩ := inputs h.mem
  (a.divergence ((a.normE b h.pos h.good).lower (by omega)) h).lower (by omega)

end Room

end

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.McRepair
