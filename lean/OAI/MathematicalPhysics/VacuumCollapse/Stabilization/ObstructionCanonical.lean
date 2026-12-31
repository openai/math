module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Obstruction.Vacuum
public import OAI.MathematicalPhysics.VacuumCollapse.IVTaylorAPI
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Return.Build.Glue
import OAI.MathematicalPhysics.VacuumCollapse.IVEastAuxShiny
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# First order: canonical modes

We first link the Ward identities and stable auxiliaries near a
station. Then we deduce the canonical modes solve the linearized
vacuum equation. Moreover any other similarly twisting (high regularity)
vacuum packet can be expressed via the canonical one plus pure gauge.
Finally an injectivity argument gives an intertwiner when such modes
can be transported between two stations.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

/-!
## Spectral growth helpers

Growth of twists, vanishing for depleted systems, restriction of a
twist to invariant subspaces.
-/

namespace Return

open Set Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {S : Z ≃ₗ[ℝ] Z} {α β : ℝ}

theorem Grows.down (h : Grows S α) (hle : β ≤ α) : Grows S β := by
  obtain ⟨C,h⟩ := h
  refine ⟨max 0 C, fun i hi z => (h i hi z).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  exact mul_le_mul (le_max_right ..) (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hle (by exact_mod_cast hi))) (Real.exp_pos _).le (le_max_left ..)

theorem grows_one : Grows (1 : Z ≃ₗ[ℝ] Z) 0 :=
  ⟨1, fun i _ z => by rw [one_zpow, Green.weight, mul_zero, Real.exp_zero, one_mul, one_mul]; exact le_rfl⟩

theorem Grows.restrict (h : Grows S α) {K : Submodule ℝ Z}
    (hk : ∀ z, S z ∈ K ↔ z ∈ K) :
    ∃ T : K ≃ₗ[ℝ] K, Grows T α ∧ ∀ z, (T z : Z) = S z := by
  have e : K.map (S : Z →ₗ[ℝ] Z) = K := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (hk x).mpr hx
    · obtain ⟨x,rfl⟩ := S.surjective z
      exact fun hx => ⟨x, (hk x).mp hx, rfl⟩
  let T := S.ofSubmodules K K e
  have ht (z) : (T z : Z) = S z := by simp [T]
  have hinv (z) : (T⁻¹ z : Z) = S⁻¹ z := by
    apply S.injective
    rw [← ht]
    simp
  have hpow (z) (i : ℤ) : ((T ^ i) z : Z) = (S ^ i) z := by
    induction i using Int.induction_on with
    | zero => rw [zpow_zero, zpow_zero]; rfl
    | succ n ih =>
      rw [add_comm, zpow_add, zpow_add, zpow_one, zpow_one,
        LinearEquiv.mul_apply, LinearEquiv.mul_apply, ht, ih]
    | pred n ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
        LinearEquiv.mul_apply, LinearEquiv.mul_apply, hinv, ih]
  obtain ⟨C,h⟩ := h
  refine ⟨T, ⟨C, fun i hi z => ?_⟩, ht⟩
  change ‖((T ^ i) z : Z)‖ ≤ _
  rw [hpow]
  exact h _ hi _

variable {I : Type} [Fintype I] {x : Return I} {r : ℝ}

theorem Split.zero_of_empty [FiniteDimensional ℝ Z] [LabelAPI] [RunAPI]
    (h : x.Split r) (b : x.Base r) (he : x.past = ⊥)
    (hg : Grows S x.rate)
    {u : Z →ₗ[ℝ] Ground (I → ℝ)} (ht : x.twists S u)
    (hu : ∀ z, x.Global 32 0 (u z)) (z) :
    u z = 0 := by
  obtain ⟨n, R, hR⟩ := h.reads
  have emp (a : V n) : a = 0 := by
    rw [← hR.read_emb a]
    have e := hR.emb_mem a
    rw [he, Submodule.mem_bot] at e
    rw [e, map_zero]
  rw [(Build.frame b h hR).identify hg ht hu z, emp (R _), map_zero]

end Return

open Set Filter SmoothBranching.Ha Stabilization.Branching.Ha SmoothBranching.EAlg Stabilization.Branching.EAlg SmoothBranching.Ground Stabilization.Branching.Ground
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

local notation "G" => Ten ℝ
local notation "X" => V 4

open Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor Stabilization.East

variable {d : ℕ} {P β : ℝ}
local notation "U" => Ground G

/-!
## Variations of the feedback systems on supported fields

Throughout, including for the second variations, we use the clipped
variables. They agree here with the actual variations by global readiness.
The same rules apply to the wave and gauge residuals.
-/

namespace Obstruction.Station

variable (p : Station d P β)

abbrev sys := clip p.γ

abbrev dF := p.sys.deval p.scene p.u
abbrev dC := p.sys.dCfull p.scene p.u
abbrev sourceF (h) := (-1/2 : ℝ) • p.sys.d2eval p.scene p.u h h
abbrev sourceC (h) := (-1/2 : ℝ) • p.sys.d2Cfull p.scene p.u h h

def quadF (h k) := p.dF k - p.sourceF h
def quadC (h k) := p.dC k - p.sourceC h

theorem match_clip [ClipAPI] : MatchClip p.γ p.scene p.u :=
  ClipAPI.matchClip (fun _ _ => p.frame.ready _ _ trivial)

theorem dF_eq [ClipAPI] (h) : p.dF h = p.scene.dF p.u h :=
  funext fun _ => funext fun _ => p.match_clip.deval (p.frame.ready _ _ trivial)

theorem dC_eq [ClipAPI] (h) : p.dC h = p.scene.dC p.u h :=
  funext fun _ => funext fun _ => p.match_clip.dC (p.frame.ready _ _ trivial)

theorem sourceF_eq [Taylor.API] (h) : p.sourceF h = (-1/2 : ℝ) • p.scene.d2F p.u h h := by
  unfold sourceF
  refine congrArg _ (funext fun _ => funext fun _ => ?_)
  exact (Taylor.API.clip_eq (s := p.scene) (u := p.u)
    (fun _ _ => p.frame.ready _ _ trivial) h h (p.frame.ready _ _ trivial)).1

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Response (lin src : U → Ground E) : Prop where
  support {j h} (hj : j+2 ≤ p.k) (hh : Supported outside (j+2) h) :
    Supported outside j (lin h)
  source {j h} (hj : j+2 ≤ p.k) (hh : Cycle P outside (j+2) h) :
    Cycle P outside j (src h)
  shift (h) : advance P (lin h) = lin (advance P h)
  zero : lin 0 = 0
  add {h k : U} (hh : h.Class 2 univ) (hk : k.Class 2 univ) :
    lin (h + k) = lin h + lin k
  sub {h k : U} (hh : h.Class 2 univ) (hk : k.Class 2 univ) :
    lin (h - k) = lin h - lin k
  smul {h : U} (hh : h.Class 2 univ) (a : ℝ) :
    lin (a • h) = a • lin h
  src_zero : src 0 = 0

theorem Response.cycle {p : Station d P β} {lin src : U → Ground E}
    (r : p.Response lin src) {j h} (hj : j+2 ≤ p.k) (hh : Cycle P outside (j+2) h) :
    Cycle P outside j (lin h) :=
  ⟨r.support hj hh.toSupported,
    periodic_iff.mpr (by rw [r.shift, periodic_iff.mp hh.periodic])⟩

theorem Response.cycle_shift {p : Station d P β} {lin src : U → Ground E}
    (r : p.Response lin src) {j} {k g : U} (hj : j+2 ≤ p.k)
    (hk : Supported outside (j+2) k) (hg : g.Class 2 univ)
    (he : advance P k = k + g) (hz : lin g = 0) :
    Cycle P outside j (lin k) := by
  refine ⟨r.support hj hk, periodic_iff.mpr ?_⟩
  rw [r.shift, he, r.add (hk.regular.of_le (by omega)) hg, hz, add_zero]

variable [PanelAPI] [ClipAPI]

theorem scene_periodic : p.scene.Periodic P := p.frame.firm.hub.period.scene

theorem off {t x} (hx : x ∈ outside) : Taylor.Off p.scene t x :=
  p.frame.firm.off hx

theorem based : Taylor.Based univ univ p.scene p.u := p.frame.firm.based

include p in
private theorem blank {j} {h : U} (hh : Supported outside j h) {t x} (hx : x ∈ outside) :
    h.j2 t x = 0 :=
  torus.j2_zero p.frame.firm.hub.equipped.good hh.safe hx

omit [PanelAPI] [ClipAPI] in
open scoped ENat in
theorem shape_plus {j : ℕ} (hj : j+2 ≤ p.k) : Shape (j+1 : ℕ∞) p.scene := by
  rw [← Nat.cast_add_one]
  exact p.shape (by omega)

private theorem response {F lin quad}
    (r : Taylor.Rules (E := E) univ F lin quad)
    (hs : ∀ h t, lin p.scene p.u h (t + (1:ℤ)*P) =
      lin p.scene (advance ((1:ℤ)*P) p.u) (advance ((1:ℤ)*P) h) t) :
    p.Response (lin p.scene p.u) (fun h => (-1/2 : ℝ) • quad p.scene p.u h h) := by
  have a := r.atBase p.based
  constructor
  · intro j h hj hh
    exact ⟨r.class1 p.based (p.shape_plus hj) (p.frame.regular hj) hh.regular,
      r.per1 p.based p.frame.per (hh.regular.of_le (by omega)) hh.per,
      fun _ _ hx => r.off1 (p.off hx) _ (p.blank hh hx)⟩
  · intro j h hj hh
    have hc := hh.regular.of_le (by omega : 2 ≤ j + 2)
    exact Cycle.smul ⟨⟨r.class2 p.based (p.shape_plus hj) (p.frame.regular hj) hh.regular hh.regular,
      r.per2 p.based p.frame.per hc hc hh.per hh.per,
      fun _ _ hx => r.off2 (p.off hx) _ (.inl (p.blank hh.toSupported hx))⟩,
      r.periodic2 p.scene_periodic p.frame.periodic hh.periodic hh.periodic⟩ _
  · intro h
    simp only [Int.cast_one, one_mul, periodic_iff.mp p.frame.periodic] at hs
    exact funext (hs h)
  · exact (eqOn_univ _ _).mp a.d_zero
  · exact fun hh hk => (eqOn_univ _ _).mp (a.d_add hh hk)
  · exact fun hh hk => (eqOn_univ _ _).mp (a.d_sub hh hk)
  · exact fun hh b => (eqOn_univ _ _).mp (a.d_smul hh b)
  · rw [(eqOn_univ _ _).mp (a.d2_zero_right .zero), smul_zero]

theorem wave [Taylor.API] : p.Response p.dF p.sourceF :=
  p.response (Taylor.API.wave p.γ) fun _ => p.scene_periodic.deval_shift _ _ _ _

theorem gauge [Taylor.API] : p.Response p.dC p.sourceC :=
  p.response (Taylor.API.gauge p.γ) fun _ => p.scene_periodic.dCfull_shift _ _ _ _

theorem dF_eq_op [LabelAPI] [RunAPI] {h : U} (hh : h.Class 2 univ) :
    p.dF h = p.x.m.op h :=
  p.frame.firm.deval_eq_op hh

end Obstruction.Station

/-!
## First-order Ward identities for supported variations

For a variation h, write f and c for the linearized reduced wave and
constraint residuals. `Ward f c q` records the Ward and Bianchi identities
for the stress residual q. Among the key consequences:

* If the constraint residual vanishes, the linearized wave equation
  is equivalent to the linearized vacuum equation.
* On solving the wave equation, the constraint residual solves the
  homogeneous constraint propagation system.

The same reasoning will apply at quadratic order.
-/

namespace Obstruction.Station

variable (p : Station d P β)

structure Ward (f : U) (c : Ground X) (q : U) : Prop where
  eqn : NE p.u f = q + p.scene.B p.u c
  bianchi (z) : rip .e p.u q z = 0

variable {h f q : U} {c w : Ground X}

def stress (h : U) : U := Ground.curry (dWeft .e p.u h)

theorem uncurry_stress (h) : (p.stress h).uncurry = dWeft .e p.u h := uncurry_curry _

theorem stress_zero : p.stress h = 0 ↔ dWeft .e p.u h = 0 := by
  rw [← p.uncurry_stress]
  exact ⟨fun he => by rw [he]; rfl, fun he => ext_field he⟩

variable [ClipAPI]

theorem NE_injective : Function.Injective (NE p.u) :=
  fun _ _ e => ext_field (funext fun z => (NE_eq (p.good z)).mp (by rw [e]))

theorem N_injective (a : Aux) : Function.Injective (a.N p.u) :=
  fun _ _ e => ext_field (funext fun z => (a.N_eq (p.good z)).mp (by rw [e]))

theorem Ward.zero_iff {p : Station d P β} (w : p.Ward f c q) (hc : c = 0) :
    f = 0 ↔ q = 0 := by
  rw [← p.NE_injective.eq_iff, NE_zero, w.eqn, hc, Scene.B_zero, add_zero]

variable [WardAPI]

theorem Ward.propagate {p : Station d P β} (w : p.Ward f c q)
    (hc : c.Class 2 univ) (hf : f = 0) :
    p.scene.aux .c p.u c = 0 := by
  have e := w.eqn
  rw [hf, NE_zero] at e
  have hB : p.scene.B p.u c = (-1 : ℝ) • q := by
    rw [neg_one_smul]
    exact eq_neg_of_add_eq_zero_right e.symm
  apply p.N_injective .c
  rw [Aux.N_zero]
  refine ext_field (funext fun z => ((p.desk z).aux_c (hc.at trivial)).trans ?_)
  rw [hB, rip_smul, w.bianchi, smul_zero]
  rfl

omit [WardAPI] [ClipAPI] in
private theorem jblank (z) : WJ.j1 (0 : X → X) z = 0 :=
  Prod.ext rfl (funext fun _ => pd_zero)

omit [WardAPI] [ClipAPI] in
private theorem jconstraint (z) : (p.scene.C p.u).j1.uncurry z = 0 := by
  rw [p.constraint, uncurry_j1]
  exact jblank z

theorem residual_gauge (hw : w.Class 2 univ) :
    p.dC (pureGauge p.u w) = NX p.u (p.scene.aux .x p.u w) := by
  rw [p.dC_eq]
  exact ext_field (funext fun z =>
    ((p.desk z).aux_x' (hw.at trivial) (p.jconstraint z) (fun z _ => p.desk z)).symm)

variable [PanelAPI]

section
omit [WardAPI]

private theorem sendC_zero {t x} (hx : x ∈ outside) (i) :
    p.scene.setup.sendC i t x = 0 := by
  obtain ⟨n, hn⟩ := Micro.exists_norm_add_grid_le x
  rw [← ((p.shape (k := 1) p.lo).smooth.setup.sendC i).per t x n]
  by_contra f
  have eq := p.frame.firm.hub.equipped
  refine eq.quiet _ (Or.inl (p.scene.setup.sendC_subset i
    (tx_mem_footprint (mem_closedBall_zero_iff.mpr hn) f))) ?_
  rw [sp_tx]
  obtain ⟨_, hi⟩ := eq.good.inner 0
  exact (hi.torOpen.shift ..).mpr hx

private theorem B_zero {z} (hz : sp z ∈ outside) {j} (hc : Supported outside j c) :
    (p.scene.B p.u c).uncurry z = 0 := by
  rw [uncurry_apply, Scene.B_eq, Pi.add_apply, Pi.add_apply]
  refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero (0 : G))
  · unfold Scene.localB
    have : c.j1.uncurry z = 0 := by rw [uncurry_j1, WJ.j1_congr (hc.blank hz), jblank]
    rw [uncurry_apply] at this
    rw [this, map_zero]
  · suffices p.scene.pushC c (z 0) (sp z) = 0 by rw [this, map_zero]
    unfold Scene.pushC push
    exact Finset.sum_eq_zero fun i _ => by rw [p.sendC_zero hz, smul_zero]

end

variable [Taylor.API] [GeometryAPI]

theorem first (hh : Supported outside 3 h) :
    p.Ward (p.dF h) (p.dC h) (p.stress h) := by
  have h2 := hh.of_le (by decide : 2 ≤ 3)
  have blank {z} (hz : sp z ∈ outside) : (p.stress h).uncurry z = 0 := by
    rw [p.uncurry_stress]
    exact p.background.dWeft_exterior p.lo h2 (subset_closure hz)
  constructor
  · apply ext_field
    funext z
    change _ = (p.stress h).uncurry z + (p.scene.B p.u (p.dC h)).uncurry z
    by_cases hz : sp z ∈ outside
    · rw [blank hz, p.B_zero hz (p.gauge.support (j := 1) p.lo hh), zero_add]
      exact (NE_eq_zero (p.good z)).mpr ((p.wave.support (j := 1) p.lo hh).eqZero hz)
    rw [p.uncurry_stress, p.dF_eq, p.dC_eq]
    have e := (p.desk z).dward (h2.regular.at trivial) 0 (p.jconstraint z) (p.residual_zero hz)
      (fun _ _ => by rw [show p.scene.C p.u = 0 from p.constraint]; rfl)
    rw [Scene.alloc_eq_zero p.no_alloc] at e
    exact e.trans (sub_zero _)
  · intro z
    have h3 := cd p.background.regular 3 p.lo (z := z)
    have hd : ContDiffAt ℝ 1 (p.stress h).uncurry z := by
      rw [p.uncurry_stress]
      exact dWeft_cd .e h3 (hh.regular.at trivial) (p.good z)
    by_cases hz : sp z ∈ outside
    · have h1 := h3.of_le (by decide : (1 : ℕ∞ω) ≤ 3)
      exact (rip_congr .e (p.background.close (subset_closure hz)) h1 h1
        (fun _ _ => rfl) hd (g := 0) contDiffAt_const (fun _ hy => blank hy)).trans (rip_zero ..)
    exact dWeft_bianchi (s := univ) (by simp) h3 (hh.regular.at trivial) (p.good z) hd
      (p.vacuum hz) (by rw [p.uncurry_stress]; exact fun _ _ => rfl)

end Obstruction.Station

/-!
## Killing constraints and restoring gauges in twisted problems

Call the depleted spectral theory for the auxiliary systems.
With any finite-dimensional twist of requisite backward rate:

* solutions of the homogeneous constraint system vanish;
* a constraint variation can be prescribed using a pure gauge,
  uniquely.

Here everything is at comfortably high regularity. In B this is
also how we will treat low regularity, by approximation rather than
needing a low-regularity constraint theory.
-/

namespace Obstruction.Station
open SmoothBranching.Extensions

variable (p : Station d P β)

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {S : Z ≃ₗ[ℝ] Z}

/-- Supported twisted profiles (for a single period). -/
structure Twist (P : ℝ) (S : Z ≃ₗ[ℝ] Z) (k : ℕ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (u : Z → Ground E) : Prop where
  support (z) : Supported outside k (u z)
  shift (z) : advance P (u z) = u (S z)

variable {c : Ground X}

/-- Remove the wave normalizer for pure gauges. -/
def undo : Ground X →ₗ[ℝ] Ground X where
  toFun := Aux.x.invN p.u
  map_add' c v := funext fun t => funext fun x =>
    Matrix.mulVec_add (Aux.x.normal (p.u t x))⁻¹ (c t x) (v t x)
  map_smul' r c := funext fun t => funext fun x =>
    Matrix.mulVec_smul (Aux.x.normal (p.u t x))⁻¹ r (c t x)

theorem advance_undo : advance P (p.undo c) = p.undo (advance P c) := by
  funext t x
  change Matrix.mulVec (Aux.x.normal (p.u (t + P) x))⁻¹ _ = _
  rw [p.frame.periodic t]
  rfl

theorem hot : Machine.Hot (p.k-14) := by
  have := p.frame.low
  unfold Machine.Hot
  omega

variable [ClipAPI]

theorem supported_undo {k} (hk : k ≤ p.k) (hc : Supported outside k c) :
    Supported outside k (p.undo c) := by
  change Supported _ _ (Aux.x.invN p.u c)
  constructor
  · intro t _ x
    have h := Reduced.normX_cd ((p.frame.regular hk) t trivial x) (p.good _)
    have hi := h.matrix_inv (Aux.x.normal_det (p.good _))
    exact hi.matrix_mulVec (hc.regular t trivial x)
  · intro t ht x i
    unfold Aux.invN
    rw [p.frame.per t ht x i, hc.per t ht x i]
  · intro t x hx
    unfold Aux.invN
    rw [hc.vanish t hx, Pi.zero_apply, Matrix.mulVec_zero]

variable [PanelAPI] [RegAPI] [RunAPI] [LabelAPI]

theorem aux_op (a) (hc : c.Class 2 univ) :
    (p.y a).m.op c = p.scene.aux a p.u c := by
  have h := p.aux_base a
  have hr : (p.y a).m.Ready shop p.r univ := h.est.regular h.fit
  rw [(eqOn_univ _ _).mp (hr.op_eq hr.window_univ hc)]
  exact funext fun _ => funext fun _ => p.frame.ready.windRaw (fun _ _ => trivial) _ _ _ trivial

variable [WardAPI]

theorem dC_pure_iff {w : Ground X} (hw : w.Class 2 univ) :
    p.dC (pureGauge p.u w) = c ↔ (p.y .x).m.op w = p.undo c := by
  rw [p.residual_gauge hw, p.aux_op .x hw, ← (p.N_injective .x).eq_iff (b := p.undo c)]
  have e : Aux.x.N p.u (p.undo c) = c :=
    ext_field (funext fun _ => Aux.x.N_invN (p.good _) _)
  rw [e]

variable [Green.Dichotomy] [StateAPI] [FiniteDimensional ℝ Z]
variable {α : ℝ}
variable {W : Z →ₗ[ℝ] Ground X}

section
variable [Micro.ParaPhysAPI]

omit [WardAPI] in
theorem vanish (a) (hα : (p.y a).rate ≤ α) (hS : Return.Grows S α)
    (ht : Twist P S 40 W) (he : ∀ z, (p.y a).m.op (W z) = 0) (z) :
    W z = 0 :=
  (p.aux_split a).zero_of_empty (p.aux_base a)
    (p.empty a) (hS.down hα) (fun z => congrFun (ht.shift z))
    (fun z => (ht.support z).toGlobal rfl (by decide) (by norm_num) (he z)) z

theorem zero_gauge (hα : (p.y .x).rate ≤ α) (hS : Return.Grows S α)
    (ht : Twist P S 40 W) (he : ∀ z, p.dC (pureGauge p.u (W z)) = 0) (z) :
    W z = 0 :=
  p.vanish .x hα hS ht (fun y =>
    ((p.dC_pure_iff ((ht.support y).regular.of_le (by decide))).mp (he y)).trans (map_zero _)) z

end

variable [Machine.ThermalAPI]

theorem solve_gauge (hα : (p.y .x).rate ≤ α) (hS : Return.Grows S α)
    (ht : Twist P S 160 W) :
    ∃ Y : Z →ₗ[ℝ] Ground X, Twist P S 128 Y ∧
      ∀ z, p.dC (pureGauge p.u (Y z)) = W z := by
  let f := p.undo.comp W
  have hf (z) : Supported outside 160 (f z) :=
    p.supported_undo p.lo (ht.support z)
  have tw (z) : advance P (f z) = f (S z) := by
    simp only [f, LinearMap.comp_apply, p.advance_undo, ht.shift]
  have h := p.aux_base .x
  obtain ⟨Y, ty, hy⟩ := Return.Build.twisted h (p.aux_split _) (p.empty _)
    (show (32 : ℝ) ≤ 160 by norm_num) p.le_r1 hα hS
    (fun z => (hf z).force rfl (by decide) (by norm_num))
    (fun z => congrFun (tw z))
  have := p.frame.low
  have hs z : Supported outside 128 (Y z) :=
    supported_of_global rfl (p.frame.label.auxShiny p.γ .x (by omega)) p.hot h.fit
      (by omega) (by norm_num)
      ((hf z).of_le (by decide)) (hy z)
  exact ⟨Y, ⟨hs, fun z => funext (ty z)⟩, fun z =>
    (p.dC_pure_iff ((hs z).regular.of_le (by decide))).mpr (op_of_global rfl (hy z))⟩

end Obstruction.Station

/-!
## The canonical packets are geometric

For the finite-dimensional packet above the cut we already have
whole-line solutions of the reduced system, with shift given by
the spectral return and with linear independence already on the
initial data. Now:

* High classical regularity.
* Zero constraint, hence linearized vacuum.
* Completeness: any sufficiently regular packet in vacuum, also
  with zero constraint and with suitable twist, lifts uniquely
  to the canonical coordinates.
-/

namespace Obstruction.Station

variable (p : Station d P β)

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {T : Z ≃ₗ[ℝ] Z} {K : Z →ₗ[ℝ] U}

variable [ClipAPI] [PanelAPI]

theorem twist_gauge [Taylor.API] {j} (hj : j+2 ≤ p.k)
    (ht : Twist P T (j+2) K) :
    ∃ C : Z →ₗ[ℝ] Ground X, Twist P T j C ∧ ∀ z, C z = p.dC (K z) := by
  have hc z := (ht.support z).regular.of_le (by omega : 2 ≤ j+2)
  let C : Z →ₗ[ℝ] Ground X :=
    { toFun := fun z => p.dC (K z)
      map_add' := fun x y => by rw [map_add, p.gauge.add (hc x) (hc y)]
      map_smul' := fun r x => by rw [map_smul, p.gauge.smul (hc x)]; rfl }
  exact ⟨C, ⟨fun z => p.gauge.support hj (ht.support z),
    fun z => (p.gauge.shift _).trans (congrArg _ (ht.shift z))⟩, fun _ => rfl⟩

variable [LabelAPI] [RunAPI] [Green.Dichotomy] [StateAPI]
variable [Machine.ThermalAPI]

/-- Canonical profiles are high regularity. -/
theorem mode_support {j} (hj : j+100 ≤ p.k) (v) :
    Supported outside j (p.H v) :=
  supported_of_global rfl (p.frame.firm.hub.shiny p.frame.firm.level) p.hot p.base.fit
    (by omega) (by
      have : (j:ℝ) + 100 ≤ (p.k:ℝ) := by exact_mod_cast hj
      unfold r
      linarith only [this]) .zero (p.facts.mode_global _)

/-- Reduced equation. -/
theorem mode_wave (v) : p.dF (p.H v) = 0 :=
  (p.dF_eq_op (p.mode_support (j := 2) p.lo v).regular).trans
    (op_of_global rfl (p.facts.mode_global _))

variable [RegAPI] [Micro.ParaPhysAPI] [Taylor.API] [WardAPI] [GeometryAPI]

/-- Constraint. -/
theorem mode_constraint (v) : p.dC (p.H v) = 0 := by
  have h := p.mode_support (j := 42) p.lo
  obtain ⟨C, ht, hc⟩ := p.twist_gauge (j := 40) p.lo (K := p.H)
    (T := p.S) ⟨h, p.shifts⟩
  rw [← hc]
  apply p.vanish .c (p.rate_le _) p.grows ht
  intro z
  have w := p.first ((h z).of_le (by decide))
  rw [← hc] at w
  have h2 := (ht.support z).regular.of_le (by decide : 2 ≤ 40)
  exact (p.aux_op .c h2).trans (w.propagate h2 (p.mode_wave z))

theorem mode_vacuum (v) : dWeft .e p.u (p.H v) = 0 :=
  p.stress_zero.mp
    (((p.first (p.mode_support p.lo v)).zero_iff (p.mode_constraint v)).mp (p.mode_wave v))

theorem canonical : Packet outside P p.u p.S 256 p.H :=
  ⟨p.mode_support p.lo, p.shifts, p.mode_vacuum⟩

omit [Machine.ThermalAPI] in
theorem complete [FiniteDimensional ℝ Z] (hg : Return.Grows T (β * P))
    (ht : Twist P T 40 K) (hv : ∀ z, dWeft .e p.u (K z) = 0)
    (hc : ∀ z, p.dC (K z) = 0) :
    ∃ L : Z →ₗ[ℝ] V d, (∀ z, p.H (L z) = K z) ∧ ∀ z, L (T z) = p.S (L z) := by
  have hsol z : p.x.Global 32 0 (K z) := by
    have w := p.first ((ht.support z).of_le (by decide))
    exact (ht.support z).toGlobal rfl (by decide) (by norm_num)
      ((p.dF_eq_op ((ht.support z).regular.of_le (by decide))).symm.trans
        ((w.zero_iff (hc z)).mpr (p.stress_zero.mpr (hv z))))
  let L z := p.R ((K z).pair 0)
  have h z : p.H (L z) = K z :=
    (p.facts.identify hg (fun z => congrFun (ht.shift z)) hsol z).symm
  refine ⟨{ toFun := L, map_add' := ?_, map_smul' := ?_ }, h, fun z => ?_⟩
  · intro x y; apply p.injective; rw [map_add, h, h, h, map_add]
  · intro a x; apply p.injective; rw [map_smul, h, h, map_smul]; rfl
  · apply p.injective
    change p.H (L (T z)) = p.H (p.S (L z))
    rw [← p.shifts, h, h, ht.shift]

theorem restore [FiniteDimensional ℝ Z] (hg : Return.Grows T (β * P))
    (ht : Twist P T 162 K) (hv : ∀ z, dWeft .e p.u (K z) = 0) :
    ∃ (L : Z →ₗ[ℝ] V d) (Y : Z →ₗ[ℝ] Ground X), Twist P T 128 Y ∧
      (∀ z, L (T z) = p.S (L z)) ∧ (∀ z, K z = p.H (L z) + pureGauge p.u (Y z)) := by
  obtain ⟨C, tc, hc⟩ := p.twist_gauge (j := 160) p.lo ht
  obtain ⟨Y, ty, hy⟩ := p.solve_gauge (p.rate_le _) hg tc
  have cd1 z := (ty.support z).regular.of_le (by decide : 1 ≤ 128)
  let J : Z →ₗ[ℝ] U :=
    { toFun := fun z => pureGauge p.u (Y z)
      map_add' := fun x y => by rw [map_add, pureGauge_add _ (cd1 _) (cd1 _)]
      map_smul' := fun a x => by rw [map_smul, pureGauge_smul]; rfl }
  have hj z : Supported outside 40 (J z) :=
    p.background.supported p.lo ((ty.support z).of_le (by decide))
  have tj z : advance P (J z) = J (T z) :=
    (advance_pureGauge p.frame.periodic (Y z)).trans (congrArg _ (ty.shift z))
  have th : Twist P T 40 (K - J) := by
    refine ⟨fun z => ((ht.support z).of_le (by decide)).sub (hj z), fun z => ?_⟩
    change advance P (K z) - advance P (J z) = K (T z) - J (T z)
    rw [ht.shift, tj]
  have cdK z := (ht.support z).regular.of_le (by decide : 2 ≤ 162)
  have cdJ z := (hj z).regular.of_le (by decide : 2 ≤ 40)
  have cv z : dWeft .e p.u ((K-J) z) = 0 := by
    have e : dWeft .e p.u (J z) = 0 :=
      p.background.linVacuum p.lo ((ty.support z).of_le (by decide))
    funext a
    rw [LinearMap.sub_apply, dWeft_sub _ (cd p.background.regular 2 p.lo)
      ((cdK z).at trivial) ((cdJ z).at trivial), hv, e, sub_self]
    rfl
  have cc z : p.dC ((K-J) z) = 0 :=
    (p.gauge.sub (cdK z) (cdJ z)).trans (sub_eq_zero.mpr ((hy z).trans (hc z)).symm)
  obtain ⟨L, hl, e⟩ := p.complete hg th cv cc
  exact ⟨L, Y, ty, e, fun z => sub_eq_iff_eq_add.mp (hl z).symm⟩

end Obstruction.Station

/-!
## Intertwining of spectral actions

Transport the canonical packet, restore its constraint, express the
result in canonical coordinates at the second station. This gives a
morphism between the spectral actions.

To see it is injective, consider its kernel, an invariant subspace.
On this subspace the second canonical packet vanishes, so the transferred
metric variations are pure gauges. Thus, still on this subspace, the first
canonical packet is also pure gauge, with gauge generators forming a
packet with the same shift law. But that means they solve the homogeneous
auxiliary system, hence everything vanishes. This proves injectivity;
since the dimensions are equal we have the desired intertwiner.

All of the above also applies using multiple periods as the single period.
-/

namespace Obstruction

variable [PanelAPI] [Green.Dichotomy] [StateAPI] [Machine.ThermalAPI]
variable [ClipAPI] [LabelAPI] [RunAPI]
variable [RegAPI] [Micro.ParaPhysAPI] [Taylor.API] [WardAPI] [GeometryAPI]

namespace Station

variable (p : Station d P β)

section
variable {d' : ℕ} {β' : ℝ} (q : Station d' P β')

private theorem injective_transfer (hg : Return.Grows p.S (β' * P))
    {K} (hk : Packet outside P q.u p.S 256 K) (push : Ground X →ₗ[ℝ] Ground X)
    (hshift : ∀ w, advance P (push w) = push (advance P w))
    (hpush : ∀ x w, Supported outside 128 w → K x = pureGauge q.u w →
      Supported outside 64 (push w) ∧ p.H x = pureGauge p.u (push w)) :
    ∃ (L : V d →ₗ[ℝ] V d') (Y : V d →ₗ[ℝ] Ground X), Function.Injective L ∧ Twist P p.S 128 Y ∧
      (∀ v, L (p.S v) = q.S (L v)) ∧ (∀ v, K v = q.H (L v) + pureGauge q.u (Y v)) := by
  have tk : Twist P p.S 162 K :=
    ⟨fun v => (hk.supported v).of_le (by decide), hk.shifts⟩
  obtain ⟨L, Y, ty, e, repr⟩ := q.restore hg tk hk.vacuum
  let M := LinearMap.ker L
  have inv (v) : p.S v ∈ M ↔ v ∈ M := by
    change L (p.S v) = 0 ↔ L v = 0
    rw [e, EmbeddingLike.map_eq_zero_iff]
  obtain ⟨T, grows, incl⟩ := p.grows.restrict inv
  let W := (push.comp Y).comp M.subtype
  have kp (v : M) : K v = pureGauge q.u (Y v) := by
    rw [repr, show L v = 0 from v.2, map_zero, zero_add]
  have hd (v : M) := hpush v _ (ty.support v) (kp v)
  have hp (v : M) : p.H v = pureGauge p.u (W v) := (hd v).2
  have tw : Twist P T 40 W := by
    refine ⟨fun v => (hd v).1.of_le (by decide), fun v => ?_⟩
    change advance P (push (Y v)) = push (Y (T v))
    rw [incl, hshift, ty.shift]
  have cw v : p.dC (pureGauge p.u (W v)) = 0 := by rw [← hp, p.mode_constraint]
  have wz := p.zero_gauge (p.rate_le _) grows tw cw
  have ker (v : M) : (v : V d) = 0 := by
    apply p.injective
    rw [hp, wz, map_zero, ← zero_smul ℝ (0 : Ground X), pureGauge_smul, zero_smul]
  have inj : Function.Injective L :=
    (injective_iff_map_eq_zero L).mpr fun v hv => ker ⟨v, hv⟩
  exact ⟨L, Y, inj, ty, e, repr⟩

theorem change_reduction (hg : Return.Grows p.S (β' * P)) (hu : p.u = q.u) :
    ∃ (L : V d →ₗ[ℝ] V d') (Y : V d →ₗ[ℝ] Ground X), Function.Injective L ∧ Twist P p.S 128 Y ∧
      (∀ v, L (p.action v) = q.action (L v)) ∧
      (∀ v, p.H v = q.H (L v) + pureGauge q.u (Y v)) := by
  rw [← funext p.auto, ← funext q.auto]
  exact p.injective_transfer q hg (by rw [← hu]; exact p.canonical)
    LinearMap.id (fun _ => rfl)
    (fun _ _ hw e => ⟨hw.of_le (by decide), e.trans (by rw [hu]; rfl)⟩)

end

variable (q : Station d P β)

private theorem transfer (h : Transfers outside P p.u q.u p.S p.H) :
    ∃ L : V d ≃ₗ[ℝ] V d, ∀ v, L (p.S v) = q.S (L v) := by
  obtain ⟨_, hk, push, hshift, hpush⟩ := h
  obtain ⟨L, _, inj, _, e, _⟩ := p.injective_transfer q p.grows hk push hshift hpush
  exact ⟨LinearEquiv.ofInjectiveEndo L inj, e⟩

theorem transfer_rep {n : ℕ} (hn : 0 < n)
    (h : ∀ H, Packet outside (n * P) p.u (p.action ^ n) 256 H →
      Transfers outside (n * P) p.u q.u (p.action ^ n) H) :
    ∃ L : V d ≃ₗ[ℝ] V d, ∀ v, L ((p.action ^ n) v) = (q.action ^ n) (L v) := by
  rw [← p.rep_action hn, ← funext (p.rep hn).auto] at h
  rw [← p.rep_action hn, ← q.rep_action hn, ← funext (p.rep hn).auto, ← funext (q.rep hn).auto]
  exact (p.rep hn).transfer (q.rep hn) (h _ (p.rep hn).canonical)

end Station

end Obstruction

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization
