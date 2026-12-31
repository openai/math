module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard.PreAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Launch phases and projected rays

For optical testers, given phases characteristic at launch, we need the
launched momentum graphs, projected after varying durations, to stay good
parametrizations of spacetime locally near the central ray. We formulate
this as invertibility of the event
projection differential. We include the requirement that the central
ray exits into a terminal region, and an open guard condition along it
(for transverse encounters with a source).

* When the phase comes from an optical function valid along the segment,
  projection is automatic: one comes back using the same optical function.
* At a vertex with all-direction exit and nonconjugacy, we choose a convex
  launch chart once for all. Then characteristic Fourier directions launch
  rays with the projection property. To see this, send curvature to infinity:
  away from duration zero the criterion reduces to nonconjugacy. At short
  duration the twist sign is favorable.

These are parts of the `Shard` proof that work just with the limiting
geometry; no high regularity is needed here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter Bichar Metric
open Geometry (Lens)
open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

variable {n : ℕ} {z : V 4} {g : Met}

@[expose] public section

/-- Pointed geometry, with terminal region `T` and guard `O`. -/
structure SweepBase where
  g : Met
  Ω : Set (V 4)
  T : Set (V 4)
  O : Set (V 4 × V 4)
  z : V 4
  open_Ω : IsOpen Ω
  open_T : IsOpen T
  open_O : IsOpen O
  here : z ∈ Ω
  regular : ∀ x ∈ Ω, Regular g x

def carried (g : Met) (s : ℝ) (e : Phase) (t : ℝ) : V 4 :=
  cov g t (ray g s e t)

/-- Project the ray of `q` to the event after a common duration in
the past direction. -/
def castBack (g : Met) (q : V 4 → V 3) (d : ℝ) (y : V 4) : V 4 :=
  event g (y 0) (sp y, q y) (y 0 - d)

/-- Momentum selector of a signed launch phase. -/
def aim (σ : ℝ) (φ : V 4 → ℝ) (y : V 4) : V 3 :=
  sp (σ • grad φ y)

/-- Label phase. -/
def tune (L : V 4 → V n) (ξ : V n) (y : V 4) : ℝ :=
  ξ ⬝ᵥ L y

namespace SweepBase

variable (b : SweepBase)

/-- Exit with guard condition met. -/
def Way (p : V 3) (t : ℝ) : Prop :=
  Exits b.g b.Ω b.T b.z p t ∧
    ∀ r ∈ Icc t (b.z 0),
      (event b.g (b.z 0) (sp b.z, p) r, carried b.g (b.z 0) (sp b.z, p) r) ∈ b.O

/-- No degeneracy on the backwards ray (after propagation for
any duration up to the specified time). -/
def Projects (q : V 4 → V 3) (t : ℝ) : Prop :=
  ∀ r ∈ Icc t (b.z 0),
    (fderiv ℝ (castBack b.g q (b.z 0 - r)) b.z).IsInvertible

/-- Characteristic here, with a good backward route. -/
def Runs (φ : V 4 → ℝ) : Prop :=
  ∃ σ t, σ^2 = 1 ∧ Wav (b.g b.z) (σ • grad φ b.z) ∧
    b.Way (aim σ φ b.z) t ∧ b.Projects (aim σ φ) t

/-- Each frequency direction is marked as elliptic or exiting
(with positive markers `m` or `u`, respectively). -/
def Painted (L : V 4 → V n) (m u : V n → ℝ) : Prop :=
  ∀ ξ : V n, ‖ξ‖ = 1 →
    (0 < m ξ ∧ bil (b.g b.z)⁻¹ (grad (tune L ξ) b.z) (grad (tune L ξ) b.z) ≠ 0) ∨
    (0 < u ξ ∧ b.Runs (tune L ξ))

lemma Painted.plain {b : SweepBase} {L : V 4 → V n} {m u : V n → ℝ}
    (h : b.Painted L m u) : b.Painted L (fun _ => 1) (fun _ => 1) :=
  fun ξ hx => (h ξ hx).imp (fun g => ⟨one_pos, g.2⟩) (fun g => ⟨one_pos, g.2⟩)

/-- Vertex hypothesis: guarded exit and nonconjugacy. -/
def Vertex : Prop :=
  ∀ p : V 3, p ≠ 0 → ∃ t, b.Way p t ∧
    ∀ r ∈ Ico t (b.z 0), Lens b.g (b.z 0) (sp b.z, p) r

end SweepBase
end

variable {b : SweepBase} {p : V 3} {s t : ℝ} {e : Phase}

lemma carried_cd (h : Lives g s e t) : ContDiffAt ℝ 1 (inputs (carried g)) (s, e, t) :=
  (cd_wav h.finish.1.sliced h.finish.2).comp (s, e, t)
    (f := fun x => (g (inputs (event g) x), (inputs (ray g) x).2))
    (((h.finish.1.cd.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).fun_comp (s, e, t)
      h.cd1_event).prodMk h.cd1.snd)

lemma SweepBase.Way.eventually (h : b.Way p t) : ∀ᶠ q in 𝓝 p, b.Way q t := by
  rcases h with ⟨⟨ht, th, endpt⟩, guard⟩
  have n : Tendsto (fun q => (b.z 0, (sp b.z, q), t)) (𝓝 p) (𝓝 (b.z 0, (sp b.z, p), t)) :=
    tendsto_const_nhds.prodMk_nhds ((tendsto_const_nhds.prodMk_nhds tendsto_id).prodMk_nhds
      tendsto_const_nhds)
  unfold Way
  rw [eventually_and]
  constructor
  · filter_upwards [n.eventually (th.eventually b.open_Ω),
      (th.lives.cd1_event.continuousAt.tendsto.comp n).eventually
        (b.open_T.eventually_mem endpt)] with q h e
    exact ⟨ht, h, e⟩
  · refine isCompact_Icc.eventually_all fun r hr => ?_
    have g := th.lives.sub (by rwa [uIcc_of_ge ht.le] : r ∈ _)
    exact ((g.cd1_event.prodMk (carried_cd g)).continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds
        ((tendsto_const_nhds.prodMk_nhds tendsto_fst).prodMk_nhds tendsto_snd))).eventually
        (b.open_O.eventually_mem (guard r hr))

/-! ## Projection using an optical graph -/

/-- Invariant graph of spatial momenta. -/
structure Graph (g : Met) (q : V 4 → V 3) (U : Set (V 4)) : Prop where
  open_set : IsOpen U
  reg : ∀ z ∈ U, Regular g z
  nz : ∀ z ∈ U, q z ≠ 0
  cd : ∀ z ∈ U, ContDiffAt ℝ 1 q z
  invt : ∀ z ∈ U, fderiv ℝ q z (tang (g z) (q z)) = force g z (q z)

namespace Graph

variable {q : V 4 → V 3} {U : Set (V 4)}

lemma optical {φ : V 4 → ℝ} (ho : IsOpen U) (hr : ∀ z ∈ U, Regular g z)
    (hc : ContDiffOn ℝ 2 φ U) (h : ∀ z ∈ U, Optical g φ z) :
    Graph g (fun z => sp (grad φ z)) U := by
  have cd z hz := hc.contDiffAt (ho.mem_nhds (x := z) hz)
  exact
   { open_set := ho
     reg := hr
     nz := fun z hz => ((optical_iff (hr z hz).sliced).mp (h z hz)).2
     cd := fun z hz => contDiff_sp.contDiffAt.fun_comp z ((cd z hz).grad (by decide))
     invt := fun z hz => optical_force (hr z hz) (cd z hz) ((ho.eventually_mem hz).mono h) }

def evolution (g : Met) (q : V 4 → V 3) (U : Set (V 4)) :=
  ode (txCLE 3 ⁻¹' U) (fun z => Bichar.vel (g (txCLE 3 z)) (q (txCLE 3 z)))

lemma good (h : Graph g q U) : (evolution g q U).Good := by
  refine ode_good_of_contDiffOn (h.open_set.preimage (txCLE 3).continuous) ?_
  intro x hx
  have m : txCLE 3 x ∈ U := hx
  have c := ((h.reg _ m).cd.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).prodMk (h.cd _ m)
  exact ((cd_vel (h.reg _ m).sliced (h.nz _ m)).comp x
    (f := fun z => (g (txCLE 3 z), q (txCLE 3 z)))
    (c.comp x (txCLE 3).contDiff.contDiffAt)).contDiffWithinAt

lemma sol (h : Graph g q U) {f : ℝ → V 3} {I : Set ℝ} (hf : (evolution g q U).Sol f I) :
    (rays g).Sol (fun t => (f t, q (tx t (f t)))) I := by
  intro t ht
  obtain ⟨m, d⟩ := hf t ht
  change tx t (f t) ∈ U at m
  have e : HasDerivWithinAt (fun t => q (tx t (f t)))
      (force g (tx t (f t)) (q (tx t (f t)))) I t := by
    rw [← h.invt _ m]
    exact ((h.cd _ m).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivWithinAt t
      ((hasDerivAt_id' t).hasDerivWithinAt.tx d)
  exact ⟨⟨h.reg _ m, h.nz _ m⟩, d.prodMk e⟩

lemma short (h : Graph g q U) (hm : tx s e.1 ∈ U) (hq : q (tx s e.1) = e.2) :
    ∀ᶠ t in 𝓝 s, q (event g s e t) = (ray g s e t).2 := by
  filter_upwards [(h.good.isOpen_life s e.1).eventually_mem (h.good.lives_refl hm)]
    with t ht
  obtain ⟨f, hf, eq⟩ := ht
  have a := follows (e := e) (h.sol hf) (by simp [eq, hq])
  rw [event, a.2]

lemma path (h : Graph g q U) (ht : Through g U s e t) (hq : q (tx s e.1) = e.2) :
    q (event g s e t) = (ray g s e t).2 := by
  let P r := q (event g s e r) = (ray g s e r).2
  refine (isPreconnected_uIcc.induction₂ (x := s) (y := t) (fun x y => P x ↔ P y) ?_
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    left_mem_uIcc right_mem_uIcc).mp (by simpa [P])
  intro r hr
  have m := ht.mem r hr
  have d := ht.lives.sub hr
  by_cases a : P r
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (h.short m a)] with u hu g
    rw [event, d.comp (ht.lives.sub hu)] at g
    exact iff_of_true a g
  · have c := (h.cd _ m).continuousAt.tendsto.comp d.base_deriv.continuousAt
    exact (((c.sub d.deriv.continuousAt.snd).eventually_ne (sub_ne_zero.mpr a)).filter_mono
      nhdsWithin_le_nhds).mono fun _ g => iff_of_false a (sub_ne_zero.mp g)

end Graph

lemma inv_of_ker {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : E →L[ℝ] E}
    (h : ∀ v, L v = 0 → v = 0) : L.IsInvertible :=
  ⟨(LinearEquiv.ofInjectiveEndo L.toLinearMap
    ((injective_iff_map_eq_zero L).mpr h)).toContinuousLinearEquiv, rfl⟩

variable {q : V 4 → V 3} {d : ℝ} {U : Set (V 4)}

lemma input_cd (d : ℝ) (hc : ContDiffAt ℝ 1 q z) :
    ContDiffAt ℝ 1 (fun y => (y 0, (sp y, q y), y 0 - d)) z := by
  have h := (contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt (n := 1) (x := z)
  exact h.prodMk ((contDiff_sp.contDiffAt.prodMk hc).prodMk (h.sub contDiffAt_const))

lemma castBack_cd (hc : ContDiffAt ℝ 1 q z)
    (h : Lives g (z 0) (sp z, q z) (z 0 - d)) :
    ContDiffAt ℝ 1 (castBack g q d) z :=
  h.cd1_event.fun_comp z (f := fun y => (y 0, (sp y, q y), y 0 - d)) (input_cd d hc)

namespace Graph

variable (h : Graph g q U) (ht : Through g U (z 0) (sp z, q z) (z 0 - d))
include h ht

lemma inverse :
    let x := castBack g q d z
    Through g U (x 0) (sp x, q x) (x 0 - -d) ∧ castBack g q (-d) x = z := by
  let x := castBack g q d z
  change Through g U (x 0) (sp x, q x) (x 0 - -d) ∧ castBack g q (-d) x = z
  have a : x 0 = z 0 - d := rfl
  have b : (sp x, q x) = ray g (z 0) (sp z, q z) (z 0-d) :=
    Prod.ext rfl (h.path ht (by simp))
  rw [castBack, a, b, sub_neg_eq_add, sub_add_cancel]
  exact ⟨ht.rev, by rw [event, ht.lives.back]; exact tx_sp z⟩

lemma cast_diff : DifferentiableAt ℝ (castBack g q d) z :=
  (castBack_cd (h.cd z (by simpa using ht.start)) ht.lives).differentiableAt one_ne_zero

lemma projection : (fderiv ℝ (castBack g q d) z).IsInvertible := by
  have c := input_cd d (h.cd z (by simpa using ht.start))
  have e : (castBack g q (-d)) ∘ (castBack g q d) =ᶠ[𝓝 z] id :=
    (c.continuousAt.eventually (ht.eventually h.open_set)).mono fun _ g => (h.inverse g).2
  have w := e.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z (h.cast_diff (h.inverse ht).1) (h.cast_diff ht), fderiv_id] at w
  refine inv_of_ker fun v hv => ?_
  simpa [hv] using DFunLike.congr_fun w.symm v

end Graph

namespace SweepBase

lemma Runs.congr {φ ψ : V 4 → ℝ} (h : b.Runs φ) (e : φ =ᶠ[𝓝 b.z] ψ) :
    b.Runs ψ := by
  obtain ⟨σ, t, hs, w, way, pr⟩ := h
  have a : aim σ φ =ᶠ[𝓝 b.z] aim σ ψ :=
    e.eventually_nhds.mono fun _ h => by rw [aim, aim, grad_congr h]
  refine ⟨σ, t, hs, by rwa [← grad_congr e], by rwa [← a.eq_of_nhds], fun r hr => ?_⟩
  have c : castBack b.g (aim σ φ) (b.z 0-r) =ᶠ[𝓝 b.z] castBack b.g (aim σ ψ) (b.z 0-r) :=
    a.mono fun _ h => by rw [castBack, castBack, h]
  rw [← c.fderiv_eq]
  exact pr r hr

public lemma Painted.congr {L L' : V 4 → V n} {m u : V n → ℝ}
    (h : b.Painted L m u) (e : L =ᶠ[𝓝 b.z] L') :
    b.Painted L' m u := by
  intro ξ hξ
  have eq : tune L ξ =ᶠ[𝓝 b.z] tune L' ξ :=
    e.mono fun _ g => by rw [tune, tune, g]
  rw [← grad_congr eq]
  exact (h ξ hξ).imp_right fun g => ⟨g.1, g.2.congr eq⟩

/-- Projection for the case of an optical launch. -/
public theorem optical_painted {L : V 4 → V 3}
    (gram : ∀ ξ : V 3, sp ξ ≠ 0 →
      0 < bil (b.g b.z)⁻¹ (grad (tune L ξ) b.z) (grad (tune L ξ) b.z))
    (ho : IsOpen U)
    (way :
      let φ := fun y => L y 0
      let p := sp (grad φ b.z)
      b.Way p t ∧
        (∀ r ∈ Icc t (b.z 0), event b.g (b.z 0) (sp b.z, p) r ∈ U) ∧
        ContDiffOn ℝ 2 φ U ∧ (∀ z ∈ U, Optical b.g φ z)) :
    b.Painted L (fun ξ => ‖sp ξ‖) (fun ξ => |ξ 0|) := by
  let φ := fun y => L y 0
  let q := fun y => sp (grad φ y)
  obtain ⟨way, mem, cd, opt⟩ := way
  have gr : Graph b.g q (b.Ω ∩ U) :=
    .optical (b.open_Ω.inter ho) (fun z h => b.regular z h.1)
      (cd.mono inter_subset_right) (fun z h => opt z h.2)
  have ht := way.1.2.1
  have th : Through b.g (b.Ω ∩ U) (b.z 0) (sp b.z, q b.z) t :=
    ⟨ht.lives, fun r hr => ⟨ht.mem r hr, mem r (uIcc_of_ge way.1.1.le ▸ hr)⟩⟩
  have hz : b.z ∈ b.Ω ∩ U := by simpa using th.start
  intro ξ hx
  by_cases h : sp ξ = 0
  · right
    have a := hx
    rw [← tx_sp ξ, norm_tx, h, norm_zero, max_eq_left (norm_nonneg _), Real.norm_eq_abs] at a
    have c : ξ 0 ^ 2 = 1 := by rw [← sq_abs, a, one_pow]
    have f : tune L ξ = (fun y => ξ 0 • φ y) := by
      funext y
      rw [tune, dotProduct_comm, ← tx_sp ξ, dot_tx, h, dotProduct_zero, add_zero, tx_zero,
        smul_eq_mul, mul_comm]
    have g y : ξ 0 • grad (tune L ξ) y = grad φ y := by
      rw [f, grad_const_smul, smul_smul, ← pow_two, c, one_smul]
    have eq : aim (ξ 0) (tune L ξ) = q := by
      funext y; rw [aim, g]
    refine ⟨one_pos.trans_le a.ge, ξ 0, t, c, ?_, by rw [eq]; exact way, ?_⟩
    · rw [g]
      exact ⟨(opt _ hz.2).1, (opt _ hz.2).2⟩
    · rw [eq]
      intro r hr
      apply gr.projection
      rw [sub_sub_cancel]
      exact th.sub (by rwa [uIcc_of_ge way.1.1.le])
  · exact .inl ⟨norm_pos_iff.mpr h, (gram ξ h).ne'⟩

end SweepBase

/-! ## Near-vertical variation

We now turn to vertex launch. The main non-conjugacy argument: as
curvature increases, variation from a launch surface is dominated
by the vertical variation. At short times use the sign of the vertical
twist. -/

namespace Steep

/-- Spatial output of phase-space variation. -/
def bend (g : Met) (s : ℝ) (e : Phase) (t : ℝ) (v : Phase) :=
  (phaseD (ray g) s e t v).1

/-- Exclude mixed kernel vectors of small positive slope `r`. -/
def Sharp (g : Met) (s : ℝ) (e : Phase) (t r : ℝ) (u : V 3) : Prop :=
  0 < r → t ≤ s → e.2 ⬝ᵥ u = 0 → bend g s e t (r • u, u) ≠ 0

/-- Vertical bend and its derivative, dotted with the variation. -/
def vert (g : Met) (s : ℝ) (e : Phase) (u : V 3) (t : ℝ) :=
  u ⬝ᵥ bend g s e t (0, u)

def speed (g : Met) (s : ℝ) (e : Phase) (u : V 3) (t : ℝ) :=
  u ⬝ᵥ (fderiv ℝ (field g) (t, ray g s e t) (0, phaseD (ray g) s e t (0, u))).1

variable {u : V 3}

lemma vert_deriv (h : Lives g s e t) : HasDerivAt (vert g s e u) (speed g s e u t) t := by
  rw [speed, prod_right ((cd1_field h.finish).differentiableAt one_ne_zero)]
  simpa using! (hasDerivAt_const t u).dotProduct
    (h.deriv_phaseD_ray.clm_apply (hasDerivAt_const t (0, u))).fst

lemma pos (hu : u ≠ 0) : 0 < u ⬝ᵥ u :=
  lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm
    (mt dotProduct_self_eq_zero.mp hu))

lemma speed_neg (he : (s, e) ∈ domain g) (hu : u ≠ 0) (orth : e.2 ⬝ᵥ u = 0) :
    speed g s e u s < 0 := by
  have df := ((cd1_field he).differentiableAt one_ne_zero).hasFDerivAt
  have dv := (df.comp (f := fun p => (s, e.1, p)) e.2 ((hasFDerivAt_const s _).prodMk
    ((hasFDerivAt_const e.1 _).prodMk (hasFDerivAt_id _)))).fst
  have neg := vert_twist he.1.sliced he.2 (u := u) (fun c h => by
    exact (pos hu).ne' (calc
      u ⬝ᵥ u = (c • e.2) ⬝ᵥ u := by rw [← h]
      _ = 0 := by rw [smul_dotProduct, orth, smul_zero]))
  change HasFDerivAt (Bichar.vel (g (tx s e.1))) _ _ at dv
  rw [dv.fderiv] at neg
  rw [speed, ray_self, phaseD_self]
  exact neg

variable {ι : Type} {l : Filter ι} {ei : ι → Phase} {ti : ι → ℝ} {ui : ι → V 3}

lemma clm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : ι → E →L[ℝ] F} {x : ι → E} {A : E →L[ℝ] F} {a : E}
    (h : Tendsto L l (𝓝 A)) (hx : Tendsto x l (𝓝 a)) :
    Tendsto (fun i => L i (x i)) l (𝓝 (A a)) :=
  (continuous_fst.clm_apply continuous_snd).continuousAt.tendsto.comp (h.prodMk_nhds hx)

lemma tends_d (h : Lives g s e t) (he : Tendsto ei l (𝓝 e))
    (ht : Tendsto ti l (𝓝 t)) {v : Phase} {vi} (hv : Tendsto vi l (𝓝 v)) :
    Tendsto (fun i => phaseD (ray g) s (ei i) (ti i) (vi i))
      l (𝓝 (phaseD (ray g) s e t v)) :=
  have hd := (continuous_phaseD h.cd1).tendsto.comp
    (tendsto_const_nhds.prodMk_nhds (he.prodMk_nhds ht))
  have a := clm hd hv
  a

lemma tends_speed (h : Lives g s e t) (he : Tendsto ei l (𝓝 e))
    (ht : Tendsto ti l (𝓝 t)) (hu : Tendsto ui l (𝓝 u)) :
    Tendsto (fun i => speed g s (ei i) (ui i) (ti i)) l (𝓝 (speed g s e u t)) :=
  have hf := ((cd1_field h.finish).continuousAt_fderiv one_ne_zero).tendsto.comp
    (ht.prodMk_nhds (h.cd1.continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (he.prodMk_nhds ht))))
  have hv := tends_d h he ht ((tendsto_const_nhds (x := 0)).prodMk_nhds hu)
  have a := hu.dotProduct (clm hf ((tendsto_const_nhds (x := 0)).prodMk_nhds hv)).fst_nhds
  a

lemma vert_short (h : Lives g s e s) (he : Tendsto ei l (𝓝 e)) (ht : Tendsto ti l (𝓝 s))
    (hu : Tendsto ui l (𝓝 u)) (nz : u ≠ 0) (orth : e.2 ⬝ᵥ u = 0) :
    ∀ᶠ i in l, ti i ≤ s → 0 ≤ vert g s (ei i) (ui i) (ti i) := by
  have b : ∀ᶠ p in l ×ˢ 𝓝 s,
      Lives g s (ei p.1) p.2 ∧ speed g s (ei p.1) (ui p.1) p.2 < 0 := by
    have n := (tendsto_const_nhds (x := s)).prodMk_nhds
      ((he.comp tendsto_fst).prodMk_nhds (tendsto_snd (g := 𝓝 s)))
    have v := tends_speed h (he.comp tendsto_fst) tendsto_snd (hu.comp tendsto_fst)
    exact (n.eventually h.eventually).and
      (v.eventually (gt_mem_nhds (speed_neg h.start nz orth)))
  obtain ⟨A, hA, B, hB, turn⟩ := eventually_prod_iff.mp b
  obtain ⟨r, hr, sub⟩ := Metric.mem_nhds_iff.mp hB
  filter_upwards [hA, ht.eventually (isOpen_ball.eventually_mem (mem_ball_self hr))]
    with i hi m
  intro le
  have d (t : ℝ) (ht : t ∈ ball s r) := vert_deriv (u := ui i) (turn hi (sub ht)).1
  have v := antitoneOn_of_hasDerivWithinAt_nonpos (convex_ball s r)
    (fun t ht => (d t ht).continuousAt.continuousWithinAt)
    (fun t ht => (d t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => (turn hi (sub (interior_subset ht))).2.le)
    m (mem_ball_self hr) le
  simpa [vert, bend, phaseD_self] using v

lemma sharp_of_vert (a : 0 ≤ vert g s e u t)
    (b : 0 < u ⬝ᵥ bend g s e t (u, 0)) (r : ℝ) : Sharp g s e t r u := by
  intro hr _ _ eq
  have m : 0 < r * (u ⬝ᵥ bend g s e t (u, 0)) + vert g s e u t :=
    add_pos_of_pos_of_nonneg (mul_pos hr b) a
  have v : ((r • u, u) : Phase) = r • (u, 0) + (0, u) := by simp
  rw [vert, ← smul_eq_mul, ← dotProduct_smul, ← dotProduct_add] at m
  rw [bend, v, map_add, map_smul] at eq
  change r • bend g s e t (u, 0) + bend g s e t (0, u) = 0 at eq
  rw [eq, dotProduct_zero] at m
  exact (lt_irrefl _ m)

variable {ri : ι → ℝ}

lemma sharp_near (h : Lives g s e t) (hl : t = s ∨ Lens g s e t)
    (he : Tendsto ei l (𝓝 e)) (ht : Tendsto ti l (𝓝 t))
    (hr : Tendsto ri l (𝓝 0)) (hu : Tendsto ui l (𝓝 u)) (nz : u ≠ 0) :
    ∀ᶠ i in l, Sharp g s (ei i) (ti i) (ri i) (ui i) := by
  by_cases orth : e.2 ⬝ᵥ u = 0
  · rcases hl with eq | lens
    · subst t
      have v := hu.dotProduct (tends_d h he ht
        (hu.prodMk_nhds (tendsto_const_nhds (x := 0)))).fst_nhds
      rw [phaseD_self] at v
      filter_upwards [vert_short h he ht hu nz orth, v.eventually (lt_mem_nhds (pos nz))]
        with i a b
      exact fun p le => sharp_of_vert (a le) b _ p le
    · have v := (tends_d h he ht ((hr.smul hu).prodMk_nhds hu)).fst_nhds
      rw [zero_smul] at v
      exact (v.eventually_ne (mt (lens u orth) nz)).mono fun _ n _ _ _ => n
  · exact ((he.snd_nhds.dotProduct hu).eventually_ne orth).mono
      fun _ n _ _ o => (n o).elim

/-- No mixed kernel over the whole past segment. -/
def Solid (g : Met) (s : ℝ) (e : Phase) (t r : ℝ) : Prop :=
  ∀ w ∈ Icc t s, ∀ u : V 3, u ≠ 0 → Sharp g s e w r u

lemma solid_near (ht : t ≤ s) (h : Lives g s e t) (hl : ∀ w ∈ Ico t s, Lens g s e w)
    (he : Tendsto ei l (𝓝 e)) (hr : Tendsto ri l (𝓝 0)) :
    ∀ᶠ i in l, Solid g s (ei i) t (ri i) := by
  have c : ∀ᶠ i in l, ∀ z ∈ Icc t s ×ˢ sphere 0 1, Sharp g s (ei i) z.1 (ri i) z.2 := by
    refine (isCompact_Icc.prod (isCompact_sphere ..)).eventually_all ?_
    rintro ⟨w, u⟩ ⟨⟨h1, h2⟩, hu⟩
    have n : Tendsto Prod.snd (l ×ˢ 𝓝 (w, u)) (𝓝 (w, u)) := tendsto_snd
    exact sharp_near (h.sub (by rw [uIcc_of_ge ht]; exact ⟨h1, h2⟩))
      (h2.eq_or_lt.imp_right fun a => hl w ⟨h1, a⟩)
      (he.comp tendsto_fst) n.fst_nhds (hr.comp tendsto_fst) n.snd_nhds
      (norm_pos_iff.mp (mem_sphere_zero_iff_norm.mp hu ▸ one_pos))
  filter_upwards [c] with i hi
  intro w hw u nz p le orth eq
  let a := ‖u‖⁻¹
  have hu : a • u ∈ sphere 0 1 := by simp [norm_smul, a, nz]
  apply hi (w, a • u) ⟨hw, hu⟩ p le
  · change (ei i).2 ⬝ᵥ (a • u) = 0
    rw [dotProduct_smul, orth, smul_zero]
  · change bend g s (ei i) w (ri i • a • u, a • u) = 0
    rw [bend, smul_comm, ← Prod.smul_mk, map_smul]
    change a • bend g s (ei i) w (ri i • u, u) = 0
    rw [eq, smul_zero]

lemma cast_kernel (h : Lives g (z 0) (sp z, q z) (z 0-d))
    (hc : DifferentiableAt ℝ q z)
    (v : V 4) (hv : fderiv ℝ (castBack g q d) z v = 0) :
    v 0 = 0 ∧ bend g (z 0) (sp z, q z) (z 0-d) (sp v, fderiv ℝ q z v) = 0 := by
  have dt := hasFDerivAt_apply (𝕜 := ℝ) 0 z
  have dr := (h.cd1.differentiableAt one_ne_zero).hasFDerivAt.comp z
    (f := fun y => (y 0, (sp y, q y), y 0 - d))
    (dt.prodMk (((spCLM 3).hasFDerivAt.prodMk hc.hasFDerivAt).prodMk (dt.sub_const d)))
  have df := (txCLE 3).hasFDerivAt.comp z ((dt.sub_const d).prodMk dr.fst)
  change HasFDerivAt (castBack g q d) _ z at df
  rw [df.fderiv] at hv
  change tx (v 0)
    (fderiv ℝ (inputs (ray g)) (z 0, (sp z, q z), z 0-d)
      (v 0, (sp v, fderiv ℝ q z v), v 0)).1 = 0 at hv
  have n : v 0 = 0 := congrFun hv 0
  rw [n, h.fderiv_ray, zero_smul, sub_zero, zero_smul, add_zero] at hv
  exact ⟨n, congrArg sp hv⟩

lemma sharp_projection (h : Lives g (z 0) (sp z, q z) (z 0-d)) (ht : z 0-d ≤ z 0)
    {κ : ℝ} (pos : 0 < κ) (hc : HasFDerivAt q (κ • spCLM 3) z)
    (hs : ∀ u, u ≠ 0 → Sharp g (z 0) (sp z, q z) (z 0-d) κ⁻¹ u) :
    (fderiv ℝ (castBack g q d) z).IsInvertible := by
  refine inv_of_ker fun v hv => ?_
  obtain ⟨n, b⟩ := cast_kernel h hc.differentiableAt v hv
  rw [hc.fderiv] at b
  change bend _ _ _ _ (sp v, κ • sp v) = 0 at b
  have ort : q z ⬝ᵥ sp v = 0 :=
    (h.taut_ray (sp v, κ • sp v)).symm.trans (by
      unfold taut
      unfold bend at b
      rw [b, dotProduct_zero])
  have e : κ • sp v = 0 := by
    by_contra nz
    apply hs _ nz (inv_pos.mpr pos) ht
    · change q z ⬝ᵥ (κ • sp v) = 0
      rw [dotProduct_smul, ort, smul_zero]
    · rwa [inv_smul_smul₀ pos.ne']
  rw [← tx_sp v, n, (smul_eq_zero.mp e).resolve_left pos.ne']
  exact tx_sp 0

end Steep

/-! ## Convex launch chart -/

namespace SweepBase

/-- Pairs positively with past-raising null covectors at the vertex. -/
def axis (b : SweepBase) : V 4 := -((b.g b.z)⁻¹ 0)

/-- Add a large convex term. -/
def chart (b : SweepBase) (k : ℝ) (y : V 4) :=
  y + (k/2 * ((y - b.z) ⬝ᵥ (y - b.z))) • b.axis

variable (b)

lemma chart_cd (k) : ContDiff ℝ ∞ (b.chart k) :=
  contDiff_id.add ((contDiff_const.mul ((contDiff_id.sub contDiff_const).dotProduct
    (contDiff_id.sub contDiff_const))).smul contDiff_const)

lemma chart_derivative (k) (y v : V 4) :
    fderiv ℝ (b.chart k) y v = v + (k * ((y-b.z) ⬝ᵥ v)) • b.axis := by
  obtain ⟨c, rfl, e⟩ := exists_curve y v
  have d := ((b.chart_cd k).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ e
  have dc := e.sub_const b.z
  have g := e.add (((dc.dotProduct dc).const_mul (k/2)).smul_const b.axis)
  rw [dotProduct_comm v, ← two_mul, ← mul_assoc, div_mul_cancel₀ k two_ne_zero] at g
  exact d.unique g

lemma chart_at (k) :
    fderiv ℝ (b.chart k) b.z = ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext fun v => by simp [chart_derivative]

lemma grad_chart (k) (ξ y : V 4) :
    grad (tune (b.chart k) ξ) y = ξ + (k * (ξ ⬝ᵥ b.axis)) • (y - b.z) := by
  rw [← sub_eq_zero, ← dotProduct_eq_zero_iff]
  intro v
  obtain ⟨c, rfl, e⟩ := exists_curve y v
  have d := ((b.chart_cd k).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ e
  rw [chart_derivative] at d
  have cd : ContDiff ℝ ∞ (tune (b.chart k) ξ) :=
    contDiff_const.dotProduct (b.chart_cd k)
  rw [sub_dotProduct, grad_dot, add_dotProduct, smul_dotProduct,
    (((cd.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _ e).unique
      ((hasDerivAt_const _ ξ).dotProduct d)),
    zero_dotProduct, zero_add, dotProduct_add, dotProduct_smul, add_sub_add_left_eq_sub,
    smul_eq_mul, smul_eq_mul, mul_right_comm, sub_self]

lemma at_chart (k) (ξ : V 4) : grad (tune (b.chart k) ξ) b.z = ξ := by simp [grad_chart]

lemma curvature (k σ) (ξ : V 4) :
    HasFDerivAt (aim σ (tune (b.chart k) ξ)) ((k * ((σ • ξ) ⬝ᵥ b.axis)) • spCLM 3) b.z := by
  have f : aim σ (tune (b.chart k) ξ) =
      fun y => sp (σ • ξ) + (k * ((σ • ξ) ⬝ᵥ b.axis)) • (sp y - sp b.z) := by
    funext y
    rw [aim, grad_chart, smul_add, smul_smul, sp_add, sp_smul, sp_smul, sp_sub, smul_dotProduct,
      smul_eq_mul, mul_left_comm σ k]
  rw [f]
  exact (((spCLM 3).hasFDerivAt.sub_const (sp b.z)).const_smul
    (k * ((σ • ξ) ⬝ᵥ b.axis))).const_add (sp (σ • ξ))

def coneTest (ξ : V 4) := bil (b.g b.z)⁻¹ ξ ξ

lemma axis_pair (ξ : V 4) : ξ ⬝ᵥ b.axis = -((b.g b.z)⁻¹ *ᵥ ξ) 0 := by
  rw [axis, dotProduct_neg, dotProduct_comm]
  rfl

variable {ξ : V 4} {b}

lemma wave_sign (n : b.coneTest ξ = 0) (nz : ξ ≠ 0) :
    ∃ σ : ℝ, σ^2 = 1 ∧ 0 < (σ • ξ) ⬝ᵥ b.axis := by
  rcases lt_trichotomy 0 (ξ ⬝ᵥ b.axis) with e | e | e
  · exact ⟨1, one_pow _, by rwa [one_smul]⟩
  · have h := (b.regular _ b.here).sliced
    let v := (b.g b.z)⁻¹ *ᵥ ξ
    have m : b.g b.z *ᵥ v = ξ := mulVec_inv_mulVec₀ h.det_ne ξ
    have l : bil (b.g b.z) v v = 0 := by rw [bil, m, dotProduct_comm]; exact n
    rw [axis_pair] at e
    rw [h.spacelikeTime v l.le (neg_eq_zero.mp e.symm), Matrix.mulVec_zero] at m
    exact (nz m.symm).elim
  · exact ⟨-1, by norm_num, by simpa⟩

lemma wave (n : b.coneTest ξ = 0) {σ : ℝ} (h : 0 < (σ • ξ) ⬝ᵥ b.axis) :
    Wav (b.g b.z) (σ • ξ) :=
  ⟨by unfold coneTest at n; rw [bil_smul_smul, n, mul_zero],
   by rwa [axis_pair, neg_pos] at h⟩

lemma chart_runs (n : b.coneTest ξ = 0) {σ : ℝ} (hs : σ^2 = 1)
    (hp : 0 < (σ • ξ) ⬝ᵥ b.axis) {k} (hk : 0 < k)
    (way : b.Way (sp (σ • ξ)) t)
    (h : Steep.Solid b.g (b.z 0) (sp b.z, sp (σ • ξ)) t (k * ((σ • ξ) ⬝ᵥ b.axis))⁻¹) :
    b.Runs (tune (b.chart k) ξ) := by
  have eq : aim σ (tune (b.chart k) ξ) b.z = sp (σ • ξ) := by rw [aim, at_chart]
  refine ⟨σ, t, hs, by rw [at_chart]; exact wave n hp, by rwa [eq], fun r hr => ?_⟩
  have ht := way.1.2.1.lives
  apply Steep.sharp_projection _ _ (mul_pos hk hp) (b.curvature k σ ξ)
  · rw [eq, sub_sub_cancel]
    exact h r hr
  · rw [eq, sub_sub_cancel]
    exact ht.sub (by rwa [uIcc_of_ge way.1.1.le])
  · rw [sub_sub_cancel]
    exact hr.2

lemma runs_near (h : b.Vertex) (nz : ξ ≠ 0) :
    ∀ᶠ p in atTop ×ˢ 𝓝 ξ, b.coneTest p.2 = 0 → b.Runs (tune (b.chart p.1) p.2) := by
  by_cases n : b.coneTest ξ = 0
  · obtain ⟨σ, hs, hp⟩ := wave_sign n nz
    obtain ⟨t, way, lens⟩ := h _ ((wave n hp).sp_ne (b.regular _ b.here).sliced)
    have u : Tendsto (fun p => σ • p.2) ((atTop : Filter ℝ) ×ˢ 𝓝 ξ) (𝓝 (σ • ξ)) :=
      tendsto_const_nhds.smul tendsto_snd
    have factor := u.dotProduct (tendsto_const_nhds (x := b.axis))
    have ray := continuous_sp.continuousAt.tendsto.comp u
    have solid := Steep.solid_near way.1.1.le way.1.2.1.lives lens
      (tendsto_const_nhds.prodMk_nhds ray)
      (tendsto_inv_atTop_zero.comp (tendsto_fst.atTop_mul_pos hp factor))
    filter_upwards [solid, ray.eventually way.eventually, factor.eventually (lt_mem_nhds hp),
      tendsto_fst.eventually (eventually_gt_atTop 0)]
      with p solid way pos hk
    exact fun n => chart_runs n hs pos hk way solid
  · have c : Continuous b.coneTest := continuous_const.bil continuous_id continuous_id
    exact (tendsto_snd.eventually (c.continuousAt.eventually_ne n)).mono
      fun _ g n => (g n).elim

/-- A common convex launch chart for the vertex case. -/
public theorem vertex_painted (h : b.Vertex) :
    ∃ L : V 4 → V 4, ContDiff ℝ ∞ L ∧
      fderiv ℝ L b.z = ContinuousLinearMap.id ℝ _ ∧
      b.Painted L (fun _ => 1) (fun _ => 1) := by
  have ev : ∀ᶠ k in atTop, ∀ ξ ∈ sphere (0 : V 4) 1,
      b.coneTest ξ = 0 → b.Runs (tune (b.chart k) ξ) :=
    (isCompact_sphere ..).eventually_all fun ξ hx =>
      runs_near h (norm_pos_iff.mp (mem_sphere_zero_iff_norm.mp hx ▸ one_pos))
  obtain ⟨k, hk⟩ := ev.exists
  refine ⟨_, b.chart_cd k, b.chart_at k, fun ξ hx => ?_⟩
  by_cases n : b.coneTest ξ = 0
  · exact .inr ⟨one_pos, hk ξ (mem_sphere_zero_iff_norm.mpr hx) n⟩
  · exact .inl ⟨one_pos, by rw [at_chart]; exact n⟩

end SweepBase

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Shard
