module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraCubeIFT
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Path
public import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.ProdL2
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Correction at a surjective linearization

Work with Banach spaces, correction variable in a Hilbert space up to
continuous linear equivalence. From approximate surjectivity with bounds
(in any budget), get the needed inverse estimate: the square system is on
the dual of the residual space and uses the adjoint to map into the correction
space. We use the same adjoint to select an exact solution of a nearby nonlinear
system. The solution varies regularly on cubes thanks to cube IFT.

Second, a small jets toolbox for reading out the result in various gauges.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Repair

set_option genSizeOf false
set_option genInjectivity false
set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Ultra.Grow

open Set Ultra Filter Topology
open scoped FastInstances FastInstances.Normed

open ContinuousLinearMap

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {b : Budget}

def Hilbert (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
    (_ : CompleteSpace H), Nonempty (H ≃L[ℝ] X)

lemma hilbert {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] :
    Hilbert X := ⟨X, inferInstance, inferInstance, inferInstance, ⟨.refl ..⟩⟩

lemma Hilbert.finite [FiniteDimensional ℝ X] : Hilbert X :=
  ⟨EuclideanSpace ℝ (Fin (Module.finrank ℝ X)), inferInstance, inferInstance, inferInstance,
    ⟨.ofFinrankEq finrank_euclideanSpace_fin⟩⟩

lemma Hilbert.prod (h : Hilbert X) (g : Hilbert Y) : Hilbert (X × Y) := by
  obtain ⟨H, _, _, _, ⟨e⟩⟩ := h
  obtain ⟨K, _, _, _, ⟨f⟩⟩ := g
  exact ⟨WithLp 2 (H × K), inferInstance, inferInstance, inferInstance,
    ⟨(WithLp.prodContinuousLinearEquiv 2 ℝ H K).trans (e.prodCongr f)⟩⟩

abbrev D (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] := Y →L[ℝ] ℝ

/-- An adjoint metric. -/
structure ResponsePair (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  map : D X →L[ℝ] X
  bound (ℓ : D X) : ‖ℓ‖ ^ 2 ≤ ℓ (map ℓ)

open InnerProductSpace in
lemma Hilbert.ear (h : Hilbert X) : Nonempty (ResponsePair X) := by
  obtain ⟨H, _, _, _, ⟨e⟩⟩ := h
  let R := toDual ℝ H
  let u : D H →L[ℝ] H := R.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let C := ‖(e.symm : X →L[ℝ] H)‖
  refine ⟨C^2 • (e.toContinuousLinearMap ∘L u ∘L (compL ℝ H X ℝ).flip e), ?_⟩
  intro ℓ
  let z := ℓ ∘L (e : H →L[ℝ] X)
  have a : ‖ℓ‖ ≤ ‖z‖ * C := by
    have k : z ∘L e.symm = ℓ := by
      ext
      simp [z]
    exact (congrArg norm k).symm.trans_le (opNorm_comp_le ..)
  change _ ≤ ℓ (C^2 • e (R.symm z))
  rw [map_smul, smul_eq_mul]
  change _ ≤ C^2 * z (R.symm z)
  rw [← toDual_symm_apply, real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map]
  rw [mul_comm, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) a _

def ResponsePair.back (m : ResponsePair X) : (X →L[ℝ] Y) →L[ℝ] (D Y →L[ℝ] X) :=
  compL _ _ _ _ m.map ∘L (compL _ _ _ _).flip

private lemma positive_inverse [CompleteSpace Y]
    (T : D Y →L[ℝ] Y) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ ℓ : D Y, ‖ℓ‖ ^ 2 ≤ C * ℓ (T ℓ)) :
    T.IsInvertible ∧ ‖T.inverse‖ ≤ C := by
  have small (ℓ : D Y) : ‖ℓ‖ ≤ C * ‖T ℓ‖ := by
    rcases (norm_nonneg ℓ).eq_or_lt with he|hl
    · rw [← he]
      exact mul_nonneg hc (norm_nonneg _)
    refine le_of_mul_le_mul_left ?_ hl
    rw [← sq, mul_left_comm]
    exact (h ℓ).trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (le_opNorm ℓ _)) hc)
  have k := T.antilipschitz_of_bound (K := ⟨C, hc⟩) small
  have : IsClosed (T.range : Set Y) := k.isClosed_range T.uniformContinuous
  have onto : T.range = ⊤ := by
    refine top_unique fun y _ => ?_
    apply (Submodule.Quotient.mk_eq_zero _).mp
    apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
    intro f
    let ℓ := f ∘L T.range.mkQL
    have he : ℓ (T ℓ) = 0 :=
      (congrArg f ((Submodule.Quotient.mk_eq_zero _).mpr
        (show T ℓ ∈ T.range from ⟨ℓ, rfl⟩))).trans (map_zero _)
    have hs := h ℓ
    rw [he, mul_zero] at hs
    have hz := sq_eq_zero_iff.mp (hs.antisymm (sq_nonneg _))
    exact DFunLike.congr_fun (norm_eq_zero.mp hz) y
  have v : T.IsInvertible :=
    ⟨.ofBijective T (LinearMap.ker_eq_bot.mpr k.injective) onto, rfl⟩
  refine ⟨v, opNorm_le_bound _ hc fun y => ?_⟩
  simpa only [v.self_apply_inverse] using small (T.inverse y)

private lemma detect (ℓ : D Y) : ∃ y : Y, ‖y‖ ≤ 1 ∧ ‖ℓ‖ * (3/4) ≤ ‖ℓ y‖ := by
  rcases (norm_nonneg ℓ).eq_or_lt with h|h
  · exact ⟨0, by simp, by simp [← h]⟩
  by_contra! he
  have : ‖ℓ‖ ≤ ‖ℓ‖ * (3/4) := opNorm_le_of_unit_norm (by positivity) fun x hx => (he x hx.le).le
  linarith

def Loaded (b : Budget) (A : Hy (X →L[ℝ] Y)) : Prop :=
  ∀ y : Hy Y, Ev (‖y‖ ≤ 1) → ∃ x : Hy X, ‖x‖ ≲[b] 1 ∧ Ev (‖A x - y‖ ≤ 1/2)

private lemma Loaded.fee {A : Hy (X →L[ℝ] Y)} (h : Loaded b A) (ℓ : Hy (D Y)) :
    ‖ℓ‖ ≲[b] ‖ℓ ∘L A‖ := by
  let y : Hy Y := (detect ℓ).choose
  obtain ⟨x, hx, he⟩ := h y (.of_forall (detect ℓ).choose_spec.1)
  refine Move.Est.major ?_ ((b.bound_one.mpr (b.const 4)).mul_left (hx.mul_left .rfl))
  refine he.mono fun e => ?_
  have hy := (detect ℓ).choose_spec.2
  have hb := le_opNorm (ℓ ∘L A) x
  have hc := (le_opNorm ℓ _).trans (mul_le_mul_of_nonneg_left e (norm_nonneg _))
  have hd := norm_sub_norm_le (ℓ y) (ℓ (A x))
  rw [norm_sub_rev, ← map_sub] at hd
  simp only [comp_apply] at hb
  linarith only [hy, hb, hc, hd]

lemma Loaded.unit [CompleteSpace Y] {A : Hy (X →L[ℝ] Y)} (h : Loaded b A) (m : ResponsePair X) :
    UnitOn b (A ∘L m.back A) := by
  obtain ⟨C, hc, hpos, hall⟩ := b.uniform (fun _ => True) (fun ℓ : D Y => ‖ℓ‖)
    (fun ℓ => ‖ℓ ∘L A‖) fun ℓ _ => h.fee ℓ
  let T : Hy (D Y →L[ℝ] Y) := A ∘L m.back A
  have big : Ev (T.IsInvertible ∧ ‖T.inverse‖ ≤ C^2) := by
    filter_upwards [hall] with i hi
    refine positive_inverse T (sq_nonneg _) fun ℓ => ?_
    specialize hi ℓ trivial
    rw [abs_norm, abs_norm] at hi
    refine (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (m.bound (ℓ ∘L A)) (sq_nonneg _)
  simp only [sq] at big
  exact ⟨big.mono fun h => h.1, Move.Est.major (big.mono fun h => h.2)
    (b.bound_one.mpr (b.mul hc hc))⟩

def adj (m : ResponsePair X) (f : X → Y) : D Y →L[ℝ] X :=
  m.back (fderiv ℝ f 0)

def system (m : ResponsePair X) (f : X → Y) : D Y → Y :=
  f ∘ adj m f

/-- Deterministic solver. -/
def solve (m : ResponsePair X) (f : X → Y) : X :=
  adj m f (nearestRoot (system m f))

lemma solve_zero (m : ResponsePair X) {f : X → Y} (h : f 0 = 0) : solve m f = 0 := by
  have h0 : system m f 0 = 0 := by simpa [system] using h
  rw [solve, nearestRoot_eq_zero h0, map_zero]

structure Small (b : Budget) (B : Hy Ultra.Box) (p : HC E) : Prop where
  tiny : TinyVertices b B p
  boxed : B.N p ≲[b] 1

/-- Centered at the approximate solution. -/
structure Ready (b : Budget) (f : Hy (E → X → Y)) : Prop where
  box {B : Hy Ultra.Box} {p : HC E} (hd : Ev (B.dim ≤ 3)) (hp : Small b B p) :
    CubeBound b B (f p)
  center : Ev (f 0 0 = 0)
  lift : Loaded b (fderiv ℝ (f 0) 0)

variable {B : Hy Ultra.Box}

omit [NormedSpace ℝ E] in
lemma Small.const {p : Hy E} (hp : ‖p‖ ≺[b] 1) : Small b B p := by
  refine ⟨fun _ _ => hp, ?_⟩
  simpa using hp.bound

omit [NormedSpace ℝ E] in
lemma tiny_zero : ‖(0 : E)‖ ≺[b] 1 := by
  rintro ⟨_, _, _, h⟩
  simp at h
  exact not_le.mpr zero_lt_one h.exists.choose_spec

omit [NormedSpace ℝ E] in
lemma Small.zero : Small (E := E) b B 0 := .const tiny_zero

namespace Ready

variable {f : Hy (E → X → Y)} (h : Ready b f) (m : ResponsePair X)
include h

omit [NormedSpace ℝ E]

lemma regular {p : Hy E} (hp : ‖p‖ ≺[b] 1) : C11 b (f p) :=
  fun _ hd _ => h.box (hd.mono fun h => h.trans (by decide)) (.const hp)

variable [CompleteSpace Y]

lemma jac {p : HC E} (hd : Ev (B.dim ≤ 2)) (hp : Small b B p) :
    B.N (fderiv ℝ (f p) 0) ≲[b] 1 := by
  refine cube_fderiv hd (ev_at.mpr fun _ ha =>
    (h.regular (hp.tiny _ ha)).diff tiny_zero) Small.zero.tiny Small.zero.boxed ?_
  intro δ hpos ht
  have g : Small b (B.raise δ) (B.join p p) := by
    refine ⟨hp.tiny.join hp.tiny, (bound_N_raise hpos ht).mpr ⟨hp.boxed, ?_⟩⟩
    simp; exact .zero
  simpa only [Ultra.Box.map_join] using h.box (hd.mono fun h => by
    rw [Ultra.Box.dim_raise]; exact Nat.succ_le_succ h) g

lemma back {p : HC E} (hd : Ev (B.dim ≤ 2)) (hp : Small b B p) :
    B.N (adj m (f p)) ≲[b] 1 :=
  (Budget.Bound.of_le (.of_forall (B.N_nonneg _))
    (.of_forall (B.N_clm_le ..))).trans
    ((b.bound_one.mpr (b.const _)).mul_left (h.jac hd hp))

lemma pull {p : Hy E} (hp : ‖p‖ ≺[b] 1) {ℓ : Hy (D Y)} (hl : ‖ℓ‖ ≺[b] 1) :
    ‖adj m (f p) ℓ‖ ≺[b] 1 := by
  let B : Ultra.Box := ⟨∅, fun _ => 1, by simp, by simp⟩
  have ha : ‖adj m (f p)‖ ≲[b] 1 := by
    simpa using h.back (B := B) m (.of_forall (Nat.zero_le 2)) (.const hp)
  exact Move.Est.strict_cut (Move.Est.app ha .rfl) hl

lemma pulls {p : HC E} (hd : Ev (B.dim ≤ 2)) (hp : Small b B p)
    {ℓ : HC (D Y)} (hl : Small b B ℓ) : Small b B (adj m (f p) ℓ) where
  tiny _ ha := h.pull m (hp.tiny _ ha) (hl.tiny _ ha)
  boxed := (Budget.Bound.of_le (.of_forall (B.N_nonneg _))
    (.of_forall (B.N_clm_apply_le ..))).trans ((h.back m hd hp).mul_left hl.boxed)

lemma square {p : HC E} (hd : Ev (B.dim ≤ 2)) (hp : Small b B p) :
    CubeBound b B (system m (f p)) := by
  intro ℓ ht hn
  have g := h.pulls m hd hp ⟨ht, hn⟩
  exact h.box (hd.mono fun h => h.trans (by decide)) hp _ g.tiny g.boxed

lemma root {p : Hy E} (hp : ‖p‖ ≺[b] 1) :
    Rootable b (system m (f p)) := by
  refine ⟨fun _ hd _ => h.square m hd (.const hp), ?_, ?_⟩
  · have g : C11 b (fun w : E => fderiv ℝ (f w) 0 ∘L adj m (f w)) := by
      intro B hd hm z ht hn
      exact (Budget.Bound.of_le (.of_forall (B.N_nonneg _))
        (.of_forall (B.N_clm_comp_le ..))).trans
          ((h.jac hd ⟨ht, hn⟩).mul_left (h.back m hd ⟨ht, hn⟩))
    have u : UnitOn b (fderiv ℝ (f p) 0 ∘L adj m (f p)) := by
      refine (h.lift.unit m).perturb (Move.Est.strict_cut (g.lip tiny_zero hp) ?_)
      simpa only [sub_zero] using hp
    refine u.congr (((h.regular hp).diff tiny_zero).mono fun hd => ?_)
    simp only [system]
    rw [fderiv_comp, map_zero, ContinuousLinearMap.fderiv]
    · simpa using hd
    · exact ContinuousLinearMap.differentiableAt _
  · have g : C11 b (fun w : E => f w 0) :=
      fun _ hd _ _ ht hn =>
        h.box (hd.mono fun h => h.trans (by decide)) ⟨ht, hn⟩ 0 Small.zero.tiny Small.zero.boxed
    refine Move.Est.strict_cut ((Budget.Bound.of_ev_eq ?_).trans (g.lip tiny_zero hp)) ?_
    · exact h.center.mono fun hz => by
        simp only [hz, sub_zero, system, Function.comp_apply, map_zero]
    · simpa using hp

lemma solved {p : Hy E} (hp : ‖p‖ ≺[b] 1) : Ev (f p (solve m (f p)) = 0) :=
  (h.root m hp).zero

lemma tiny {p : Hy E} (hp : ‖p‖ ≺[b] 1) : ‖solve m (f p)‖ ≺[b] 1 :=
  h.pull m hp (h.root m hp).tiny

lemma cube {p : HC E} (hd : Ev (B.dim ≤ 2)) (hp : Small b B p) :
    Small b B (solve m (f p)) :=
  h.pulls m hd hp <|
    ⟨fun _ ha => (h.root m (hp.tiny _ ha)).tiny,
      cube_roots hd (fun _ ha => h.root m (hp.tiny _ ha)) (h.square m hd hp)⟩

end Ready

/-! ## The normed space of a separated gauge -/

variable {F P : Type} [AddCommGroup F] [Module ℝ F]

structure Meter (q : Gauge F) : Prop where
  valid : q.Valid
  sep : q.Separated

namespace Meter

variable {q : Gauge F} (m : Meter q)

def Space : Type := m.valid.Space
instance : NormedAddCommGroup m.Space := m.valid.normed m.sep
instance : NormedSpace ℝ m.Space := inferInstanceAs (NormedSpace ℝ m.valid.Space)

lemma complete (hq : q.Complete) : CompleteSpace m.Space := m.valid.completeSpace hq

def v : m.Space →ₗ[ℝ] F where
  toFun x := x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma mem (x : m.Space) : q.mem (m.v x) := x.2
lemma ball {x : m.Space} {r : ℝ} : q (m.v x) r ↔ ‖x‖ ≤ r := Gauge.Valid.Space.ball_iff

open Classical in
def raw (x : F) : m.Space :=
  if h : q.mem x then ⟨x, h⟩ else 0

lemma v_raw {x : F} (hx : q.mem x) : m.v (m.raw x) = x := by
  erw [raw, dite_eq_left hx]; rfl

lemma tends {x : m.Space} {ι : Type} {f : ι → m.Space} {l : Filter ι} :
    q.Tendsto (fun i => m.v (f i)) l (m.v x) ↔ Tendsto f l (𝓝 x) :=
  m.valid.tendsto_iff.symm

lemma pull : q.pull m.v = Gauge.ofNorm := Gauge.ext fun _ _ => m.ball

lemma bound {x : Hy m.Space} {R} {r : Hy ℝ} [GRel R b] :
    GBound R q (m.v x) r ↔ R ‖x‖ r := by
  change GBound _ (q.pull m.v) x r ↔ _
  rw [m.pull, gbound_ofNorm_iff]

lemma box {x : HC m.Space} {R} {r : Hy ℝ} [GRel R b] {n : ℕ} (hd : Ev (B.dim ≤ n)) :
    GBound R (q.box B) (m.v x) r ↔ R (B.N x) r := by
  rw [← gbound_box_pull_iff m.v]
  simp only [m.pull]
  rw [gbound_box_ofNorm_iff (.of_le (.const n) hd)]

end Meter

/-! ## Some jets manipulations -/

section

variable {q : Gauge F} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {T : Set P} {u : P → F} {du : P → P → F}

/-- Jets respect agreement on an open set. -/
lemma agree {w : P → F} {dw : P → P → F} (h : Jets q T u du) (hT : IsOpen T)
    (he : EqOn u w T) (he' : EqOn du dw T) : Jets q T w dw := by
  refine ⟨fun _ hx => (he hx) ▸ h.mem _ hx, ?_, ?_, ?_⟩
  · intro x hx
    rw [← he' hx]
    exact h.mem' _ hx
  · intro x hx ε hε
    filter_upwards [hT.mem_nhds hx, h.cont x hx ε hε] with y hy
    rw [he hy, he hx]
    exact id
  · intro x hx v ε hε
    filter_upwards [(tip_tendsto x v).eventually (hT.mem_nhds hx),
      (continuous_fst.tendsto (x, v, (0:ℝ))).eventually (hT.mem_nhds hx),
      h.slope x hx v ε hε] with s hs hs'
    rw [rise, rise, he hs, he hs', he' hs', he' hx]
    exact id

lemma slope (h : Jets q T u du) {x} (hx : x ∈ T) (v : P) :
    q.Tendsto (fun t => t⁻¹ • (u (x + t • v) - u x)) (𝓝[≠] (0:ℝ)) (du x v) := by
  have ht : Tendsto (fun t : ℝ => (x, v, t)) (𝓝[≠] 0) (𝓝 (x, v, 0)) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds))
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, ht.eventually (h.slope x hx v ε hε)] with t ht
  exact fun h => by simpa only [rise, ite_eq_right (show t ≠ 0 from ht), tip] using h

lemma speed_unique (m : Meter q) {dw} (h : Jets q T u du) (h' : Jets q T u dw)
    {x} (hx : x ∈ T) (v : P) : du x v = dw x v :=
  sub_eq_zero.mp (m.sep (m.valid.tendsto_unique (slope h hx v) (slope h' hx v)))

lemma rise_map {G : Type} [AddCommGroup G] [Module ℝ G]
    (L : F →ₗ[ℝ] G) (u : P → F) du :
    rise (fun x => L (u x)) (fun x v => L (du x v)) = fun s => L (rise u du s) := by
  ext s; unfold rise
  split
  · rfl
  · rw [map_smul, map_sub]

lemma Meter.v_jets (m : Meter q) {w : P → m.Space} {dw} :
    Jets q T (fun x => m.v (w x)) (fun x v => m.v (dw x v)) ↔
    Jets .ofNorm T w dw := by
  constructor
  · intro h
    refine ⟨fun _ _ => ⟨_, le_rfl⟩, fun _ _ _ => ⟨_, le_rfl⟩,
      fun x hx => tendsto_ofNorm.mpr (m.tends.mp (h.cont x hx)), ?_⟩
    intro x hx v; have g := h.slope x hx v
    rw [rise_map] at g
    exact tendsto_ofNorm.mpr (m.tends.mp g)
  · intro h
    refine ⟨fun _ _ => m.mem _, fun _ _ _ => m.mem _,
      fun x hx => m.tends.mpr (h.continuousAt x hx), ?_⟩
    rw [rise_map]
    exact fun _ hx v => m.tends.mpr (h.rise_tendsto _ hx v)

lemma Meter.raw_jets (m : Meter q) (h : Jets q T u du) (hT : IsOpen T) :
    Jets .ofNorm T (fun x => m.raw (u x)) (fun x v => m.raw (du x v)) :=
  m.v_jets.mp (agree h hT (fun _ hx => (m.v_raw (h.mem _ hx)).symm)
    (fun _ hx => funext fun v => (m.v_raw (h.mem' _ hx v)).symm))

lemma Meter.du_smul (m : Meter q) (h : Jets q T u du) (hT : IsOpen T)
    {x} (hx : x ∈ T) (c : ℝ) (v : P) : du x (c • v) = c • du x v := by
  obtain ⟨f, hf⟩ := (m.raw_jets h hT).exists_clm x hx
  simpa only [hf, m.v_raw (h.mem' x hx _), map_smul m.v]
    using congrArg m.v (map_smul f c v)

end

/-! ## Cube estimates and postcomposition of jets -/

variable {q : Gauge F}

/-- Regular on a halo. -/
structure Reg (b : Budget) (q : Gauge F) (f : Hy (E → F)) (x : Hy E) : Prop where
  valid : q.Valid
  box {B : Hy Ultra.Box} {a : HC E} : Ev (B.dim ≤ 2) → Small b B a →
    f (x + a) ≲g[b, q.box B] 1

namespace Reg

variable {f : Hy (E → F)} {x y : Hy E} (h : Reg b q f x)
include h
omit [NormedSpace ℝ E]

lemma at_neighbor (hy : ‖y-x‖ ≺[b] 1) : Reg b q f y := by
  refine ⟨h.valid, ?_⟩
  intro B a hd ha
  have g : Small b B (y-x+a) := by
    constructor
    · intro s hs; change ‖y-x+vertex s a‖ ≺[b] 1
      vgrow [hy, ha.tiny s hs]
    · refine (Budget.Bound.of_le (.of_forall (B.N_nonneg _))
        (.of_forall (B.N_add_le ..))).trans ?_
      simpa using hy.bound.add ha.boxed
  simpa only [← add_assoc, add_sub_cancel] using h.box hd g

lemma mem : Ev (q.mem (f x)) := by
  have g := h.box (B := Ultra.Box.unit ∅) (.of_forall (Nat.zero_le _)) .zero
  simp only [add_zero] at g
  exact (g.vertex (s := ∅) (.of_forall (by intro; exact (Finset.empty_subset _)))).mem

lemma lip (hy : ‖y-x‖ ≺[b] 1) : f y - f x ≲g[b, q] ‖y-x‖ := by
  by_cases he : Ev (y=x)
  · exact h.valid.evValid.zero.congr (he.mono fun he => by rw [he, sub_self])
  let B := Ultra.Box.unit ∅
  have hd : Ev ((B.raise ‖y-x‖).dim ≤ 2) :=
    .of_forall (by intro; rw [Ultra.Box.dim_raise]; exact Nat.succ_le_succ (Nat.zero_le 1))
  have hp : Ev (0 < ‖y-x‖) :=
    (ev_not.mpr he).mono fun h => norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have hs : Small b (B.raise ‖y-x‖) (B.join 0 (y-x)) := by
    refine ⟨Small.zero.tiny.join ((Small.const hy).tiny),
      (bound_N_raise hp hy).mpr ⟨Small.zero.boxed, ?_⟩⟩
    simp; exact .rfl
  have hk := GBound.delta_of_box_raise_map (fun z => f (x+z)) (h.box hd hs)
    h.valid.evValid (hp.mono fun h => h.ne')
  simp only [add_sub_cancel, add_zero, one_mul] at hk
  exact hk.vertex (s := ∅) (.of_forall (by intro; exact (Finset.empty_subset _)))

lemma near (hy : ‖y-x‖ ≺[b] 1) : f y - f x ≺₀g[b, q] 1 :=
  (h.lip hy).trans_rel (.inr hy)

end Reg

/-- Local one-point Lipschitz bound. -/
def Calm (q : Gauge F) (f : E → F) (x : E) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, q (f y - f x) (C * ‖y-x‖)

omit [NormedSpace ℝ E] in
lemma Reg.calm {f : Hy (E → F)} {x : Hy E} (h : Reg b q f x) :
    Ev (Calm q f x) := by
  obtain ⟨r, ht, hpos⟩ := b.exists_eps
  obtain ⟨C, _, hc, hall⟩ := h.valid.evValid.uniform (R := b.Bound)
    (fun y => ‖y-x‖ ≤ r) (fun y => f y - f x) (fun y => ‖y-x‖)
    fun _ hy => h.lip (Move.Est.strict_cut (Move.Est.major hy .rfl) ht)
  simp only [abs_norm] at hall
  filter_upwards [hall, hc, hpos] with i hi hc hr
  refine ⟨C, hc.le, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds x hr] with y hy
  exact hi y (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy)

namespace Calm

variable {f : E → F} {x : E}

omit [NormedSpace ℝ E] in
lemma tends (h : Calm q f x) (v : q.Valid) : q.Tendsto f (𝓝 x) (f x) := by
  obtain ⟨C, _, h⟩ := h
  have hc : Continuous (fun y => C * ‖y-x‖) := by fun_prop
  intro ε hε
  filter_upwards [h, (hc.tendsto x).eventually
    (ge_mem_nhds (a := ε) (by simpa using hε))] with y hy
  exact v.mono hy

lemma comp {x : X} {u : X → E} (h : Calm q f (u x)) (v : q.Valid)
    (hu : DifferentiableAt ℝ u x) : Calm q (fun z => f (u z)) x := by
  obtain ⟨C, hc, h⟩ := h
  obtain ⟨D, hd, k⟩ := hu.isBigO_sub.exists_pos
  refine ⟨C * D, mul_nonneg hc hd.le, ?_⟩
  filter_upwards [hu.continuousAt.tendsto.eventually h, k.bound] with y hy hk
  rw [mul_assoc]
  exact v.mono hy (mul_le_mul_of_nonneg_left hk hc)

omit [Module ℝ F] in
lemma ray (h : Calm q f x) (v : E) : ∃ C : ℝ, ∀ᶠ t in 𝓝 (0:ℝ),
    q (f (x + t • v) - f x) (C * ‖t‖) := by
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun t : ℝ => x + t • v) from by fun_prop).tendsto 0
  obtain ⟨C, _, h⟩ := h
  refine ⟨C * ‖v‖, ?_⟩
  filter_upwards [ht.eventually h] with t ht
  simpa only [add_sub_cancel_left, norm_smul, ← mul_assoc, mul_right_comm C ‖t‖] using ht

end Calm

namespace Meter

def encode (m : Meter q) (f : E → F) (x : E) : m.Space := m.raw (f x)

/-- Velocity in the gauge. -/
def speed (m : Meter q) (f : E → F) (x v : E) : F :=
  m.v (fderiv ℝ (m.encode f) x v)

end Meter

namespace Reg

variable {f : Hy (E → F)} {x y : Hy E} (h : Reg b q f x)
include h

omit [NormedSpace ℝ E] in
lemma c11 (m : Meter q) :
    C11 b (fun z => m.encode f (x+z)) := by
  intro B hd hm a ht hn
  refine (m.box hd).mp ((h.box hd ⟨ht, hn⟩).box_congr (ev_at.mpr ?_))
  intro s hs
  have ht' : ‖x + vertex s a - x‖ ≺[b] 1 := by
    simpa only [add_sub_cancel_left] using ht s hs
  exact (h.at_neighbor ht').mem.mono fun hx => (m.v_raw hx).symm

lemma cd (m : Meter q) (hq : q.Complete) :
    Ev (ContDiffAt ℝ 1 (m.encode f) x) := by
  let := m.complete hq
  have g := (h.c11 m).jet tiny_zero
  filter_upwards [g.cd] with i hi
  have a : ContDiffAt ℝ 1 (fun z => m.encode f (x+z)) (x-x) := by simpa using hi
  simpa only [Function.comp_def, add_sub_cancel] using
    a.comp (f := fun z => z-x) x (by fun_prop)

lemma speed (m : Meter q) (hq : q.Complete) {v w : Hy E}
    (hy : ‖y-x‖ ≺[b] 1) (hv : ‖v‖ ≲[b] 1) (hw : ‖w-v‖ ≺[b] 1) :
    m.speed f y w - m.speed f x v ≺₀g[b, q] 1 := by
  let := m.complete hq
  simp only [Meter.speed, ← map_sub]
  refine m.bound.mpr (.inr ?_)
  have j := (h.c11 m).tiny_fderiv hy
  have k := (h.c11 m).bound_fderiv hy
  simp only [fderiv_comp_add_left, add_sub_cancel, add_zero] at j k
  have eq : ∀ [UIdx], fderiv ℝ (m.encode f) y w - fderiv ℝ (m.encode f) x v =
      fderiv ℝ (m.encode f) y (w-v) +
        (fderiv ℝ (m.encode f) y - fderiv ℝ (m.encode f) x) v := by
    intro; rw [map_sub, sub_apply, sub_add_sub_cancel]
  simp only [eq]
  vgrow [j, k, hv, hw]

end Reg

section
variable {T : Set X} [FiniteDimensional ℝ X]

lemma Meter.compose (m : Meter q) {f : E → F} {u : X → E} {du}
    (hT : IsOpen T) (hu : Jets .ofNorm T u du)
    (hf : ∀ x ∈ T, q.mem (f (u x)) ∧ ContDiffAt ℝ 1 (m.encode f) (u x)) :
    Jets q T (fun x => f (u x)) (fun x v => m.speed f (u x) (du x v)) := by
  have j : Jets .ofNorm T (m.encode f ∘ u)
      (fun x v => fderiv ℝ (m.encode f) (u x) (du x v)) := by
    refine .of_contDiffOn hT (fun x hx =>
      ((hf x hx).2.comp x ((hu.contDiffOn hT).contDiffAt (hT.mem_nhds hx))).contDiffWithinAt)
      (fun x hx => ?_)
    rw [fderiv_comp _ ((hf x hx).2.differentiableAt one_ne_zero) (hu.differentiableAt _ hx)]
    funext v; rw [comp_apply, hu.fderiv_eq _ hx]
  exact agree (m.v_jets.mpr j) hT (fun _ hx => m.v_raw (hf _ hx).1) (fun _ _ => rfl)

lemma Meter.path (m : Meter q) (hq : q.Complete)
    {f : Hy (E → F)} {u : Hy (X → E)} {du : Hy (X → X → E)}
    (hT : IsOpen T) (hu : Ev (Jets .ofNorm T u du))
    (h : ∀ x : Hy X, Ev (x ∈ T) → Reg b q f (u x)) :
    Ev (Jets q T (fun x => f (u x)) (fun x v => m.speed f (u x) (du x v))) := by
  have g : Ev (∀ x ∈ T, q.mem (f (u x)) ∧ ContDiffAt ℝ 1 (m.encode f) (u x)) :=
    ev_forall.mpr fun x => ev_imp.mpr fun hx =>
      ((h x hx).mem).and ((h x hx).cd m hq)
  exact (hu.and g).mono fun h => m.compose hT h.1 h.2

lemma path_calm {f : Hy (E → F)} {u : Hy (X → E)} {du : Hy (X → X → E)}
    (hu : Ev (Jets .ofNorm T u du)) (h : ∀ x : Hy X, Ev (x ∈ T) → Reg b q f (u x)) :
    Ev (∀ x ∈ T, Calm q (fun z => f (u z)) x) :=
  ev_forall.mpr fun x => ev_imp.mpr fun hx =>
    ((h x hx).calm.and (hu.and hx)).mono fun ⟨k, j, t⟩ =>
      k.comp (h x hx).valid (j.differentiableAt _ t)

end

/-! ## Gauges and level domains -/

variable {T : Set X} {u : X → F} {du : X → X → F}

lemma restrict_jets (m : Meter q) {p : Gauge F} (hp : p.Valid)
    (sub : ∀ z ε, p.mem z → q z ε → p z ε)
    (hT : IsOpen T) (j : Jets q T u du)
    (h : ∀ x ∈ T, p.mem (u x) ∧ ∀ v, ‖v‖ ≤ 1 → p.mem (du x v)) :
    Jets p T u du := by
  have hu {x} (hx : x ∈ T) := (h x hx).1
  have hv {x} (hx : x ∈ T) (v) : p.mem (du x v) := by
    let c := ‖v‖ + 1
    have hc : 0 < c := by unfold c; positivity
    have hs : ‖c⁻¹ • v‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le]
      exact (inv_mul_le_one₀ hc).mpr (le_add_of_nonneg_right zero_le_one)
    rw [← smul_inv_smul₀ hc.ne' v, m.du_smul j hT hx]
    exact hp.smul_mem _ ((h x hx).2 _ hs)
  refine ⟨fun _ => hu, fun _ => hv, ?_, ?_⟩
  · intro x hx ε hε
    filter_upwards [hT.mem_nhds hx, j.cont x hx ε hε] with y hy
    exact sub _ _ (hp.sub_mem (hu hy) (hu hx))
  · intro x hx v ε hε
    filter_upwards [(tip_tendsto x v).eventually (hT.mem_nhds hx),
      (continuous_fst.tendsto (x, v, (0:ℝ))).eventually (hT.mem_nhds hx),
      j.slope x hx v ε hε] with s hs hs'
    refine sub _ _ (hp.sub_mem ?_ (hv hx _))
    rw [rise]; split
    · exact hv hs' _
    · exact hp.smul_mem _ (hp.sub_mem (hu hs) (hu hs'))

lemma both_jets (hq : q.Valid) {p : Gauge F} (hp : p.Valid)
    (j : Jets q T u du) (i : Jets p T u du) : Jets (q.both p) T u du := by
  have a {z} (h : q.mem z) (g : p.mem z) : (q.both p).mem z := by
    obtain ⟨_, h⟩ := h; obtain ⟨_, g⟩ := g
    exact ⟨_, hq.mono h (le_max_left ..), hp.mono g (le_max_right ..)⟩
  exact ⟨fun x hx => a (j.mem x hx) (i.mem x hx),
    fun x hx v => a (j.mem' x hx v) (i.mem' x hx v),
    fun x hx ε h => (j.cont x hx ε h).and (i.cont x hx ε h),
    fun x hx v ε h => (j.slope x hx v ε h).and (i.slope x hx v ε h)⟩

lemma weaker_jets {p : Gauge F} (j : Jets q T u du)
    (sub : ∀ {x ε}, q x ε → p x ε) : Jets p T u du where
  mem x hx := (j.mem x hx).imp fun _ => sub
  mem' x hx v := (j.mem' x hx v).imp fun _ => sub
  cont x hx ε h := (j.cont x hx ε h).mono fun _ => sub
  slope x hx v ε h := (j.slope x hx v ε h).mono fun _ => sub

variable {G : Type} [AddCommGroup G] [Module ℝ G] {p : Gauge G}

lemma pull_jets_iff (L : F →ₗ[ℝ] G) :
    Jets (p.pull L) T u du ↔ Jets p T (fun x => L (u x)) (fun x v => L (du x v)) := by
  have a {ι : Type} (w : ι → F) l z :
      (p.pull L).Tendsto w l z ↔ p.Tendsto (fun i => L (w i)) l (L z) := by
    simp only [Gauge.Tendsto, Gauge.pull, map_sub]
  constructor
  · intro j
    refine ⟨j.mem, j.mem', fun x hx => (a ..).mp (j.cont x hx), ?_⟩
    rw [rise_map]
    exact fun x hx v => (a ..).mp (j.slope x hx v)
  · intro j
    refine ⟨j.mem, j.mem', fun x hx => (a ..).mpr (j.cont x hx), fun x hx v => (a ..).mpr ?_⟩
    rw [← rise_map]
    exact j.slope x hx v

lemma linear_jets (L : F →ₗ[ℝ] G) (hp : p.Valid)
    (j : Jets q T u du) (hl : (q.op p).mem L) :
    Jets p T (fun x => L (u x)) (fun x v => L (du x v)) := by
  obtain ⟨C, hc, k⟩ := hl
  have a {z} (h : q.mem z) : (p.pull L).mem z := by
    obtain ⟨_, h⟩ := h; exact ⟨_, k h⟩
  have b {ι : Type} {w : ι → F} {l z} (h : q.Tendsto w l z) : (p.pull L).Tendsto w l z := by
    intro ε hε
    have ht : 0 < ε / (C + 1) := by positivity
    refine (h _ ht).mono fun _ hw => hp.mono (k hw) ?_
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht.le).trans
      (mul_div_cancel₀ ε (by positivity)).le
  exact (pull_jets_iff L).mp ⟨fun x hx => a (j.mem x hx), fun x hx v => a (j.mem' x hx v),
    fun x hx => b (j.cont x hx), fun x hx v => b (j.slope x hx v)⟩

lemma add_jets {w dw} (hq : q.Valid) (j : Jets q T u du) (i : Jets q T w dw) :
    Jets q T (fun x => u x + w x) (fun x v => du x v + dw x v) := by
  have a {ι : Type} {f g : ι → F} {l x y} (h : q.Tendsto f l x) (k : q.Tendsto g l y) :
      q.Tendsto (fun t => f t + g t) l (x+y) := by
    intro ε hε
    filter_upwards [h _ (half_pos hε), k _ (half_pos hε)] with t hf hg
    simpa only [sub_add_sub_comm, add_halves] using hq.add hf hg
  refine ⟨fun x hx => hq.add_mem (j.mem x hx) (i.mem x hx),
    fun x hx v => hq.add_mem (j.mem' x hx v) (i.mem' x hx v),
    fun x hx => a (j.cont x hx) (i.cont x hx), ?_⟩
  have e : rise (fun x => u x + w x) (fun x v => du x v + dw x v) =
      (fun s => rise u du s + rise w dw s) := by
    ext; unfold rise; split
    · rfl
    · rw [← smul_add, sub_add_sub_comm]
  rw [e]
  exact fun x hx v => a (j.slope x hx v) (i.slope x hx v)

lemma zero_jets (hq : q.Valid) :
    Jets q T (fun _ => 0) (fun _ _ => 0) := by
  have hz {ι : Type} (l : Filter ι) : q.Tendsto (fun _ => 0) l 0 :=
    fun _ h => .of_forall fun _ => by simpa using hq.mono hq.zero h.le
  refine ⟨fun _ _ => hq.zero_mem, fun _ _ _ => hq.zero_mem, fun _ _ => hz _, ?_⟩
  have e : rise (fun _ : X => (0 : F)) (fun _ _ => 0) = (fun _ => 0) := by
    ext; simp [rise]
  rw [e]
  exact fun _ _ _ => hz _

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Repair
