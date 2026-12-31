module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Future.Glue
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FutureJDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorConeFrame
import Mathlib.Analysis.Calculus.Deriv.Slope
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The rides through the horizon

Transport of frames and readings along a geodesic; transport through an
enlargement. Relating rides to local experiments, with matching of all the
measurements. This isolates the geodesic geometry for "Smooth futures".
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped ContDiff Matrix Matrix.Norms.Elementwise

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix
open Future
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt Lor.flow Lor.Lives Lor.haul

@[expose] public section

namespace Lor

/-! ## Launch point geometry -/

variable {M N : Mfd 4} {g : Lor M} {U : Set M} {p : Tangent M} {s t : ℝ}
  {h : Lor N} {W : Set N} {f : M → N}

lemma exists_tetrad (hg : (g.cone p.base).Good) (hp : g.UnitTime p) :
    ∃ b, Tetrad g p b :=
  hg.exists_eta_unit hp.2

lemma rest_in_tetrad {b} (hb : Tetrad g p b) (v) :
    Rest g p (b *ᵥ v) ↔ v 0 = 0 ∧ bil (eta 4) v v = 1 := by
  rw [Rest, ← hb.2, ← Matrix.mulVec_single_one, ← bil_pull, ← bil_pull, hb.1,
    bil_eta_single_zero, neg_eq_zero]

lemma exists_rest (hg : (g.cone p.base).Good) (hp : g.UnitTime p) :
    ∃ v, Rest g p v := by
  obtain ⟨b, hb⟩ := exists_tetrad hg hp
  refine ⟨_, (rest_in_tetrad hb (Pi.single 1 1)).mpr ?_⟩
  simp [bil_single, eta_apply]

lemma LocalIso.unitTime_map (hf : g.LocalIso h ∞ U W f) (hx : p.base ∈ U)
    (hp : g.UnitTime p) : h.UnitTime (tangentMap M N f p) :=
  ⟨(hf.time_iff hx).mpr hp.1, (hf.bil hx _ _).trans hp.2⟩

lemma LocalIso.map_tetrad (hf : g.LocalIso h ∞ U W f) (hx : p.base ∈ U)
    {b} (hb : Tetrad g p b) :
    Tetrad h (tangentMap M N f p) (jac M N f p.base * b) := by
  constructor
  · change pull (h.mat (f p.base)) _ = _
    rw [pull_mul, hf.mat hx]
    exact hb.1
  · change _ = _ *ᵥ p.vec
    rw [← hb.2]
    rfl

lemma LocalIso.rest_map (hf : g.LocalIso h ∞ U W f) (hx : p.base ∈ U) (v) :
    Rest h (tangentMap M N f p) (jac M N f p.base *ᵥ v) ↔ Rest g p v := by
  change (SmoothBranching.bil (h.mat (f p.base)) (_ *ᵥ p.vec) _ = 0 ∧
    SmoothBranching.bil (h.mat (f p.base)) _ _ = 1) ↔ _
  rw [hf.bil hx, hf.bil hx]; rfl

lemma Regular.inc (hg : g.Regular ∞ U) {h : Lor M} {D : Set M}
    (he : EqOn h.cone g.cone U) (hs : U ⊆ D) :
    g.IsoEmb h ∞ U D id :=
  (hg.isoEmb_id.congr_cone (fun _ _ => rfl) he).maps hs

lemma tangent_id (p : Tangent M) : tangentMap M M id p = p :=
  Tangent.ext rfl (by change jac _ _ id _ *ᵥ _ = _; rw [jac_id, Matrix.one_mulVec])

/-! ## Hauling -/

-- Use the full contracts throughout rides.

set_option linter.unusedSectionVars false
variable [GeoAPI] [ConnectAPI] [ParallelAPI]

private lemma path_cd (hg : g.Regular ∞ U) (p) :
    CdOn line M 1 (g.pos U p) (g.life U p) :=
  fun _ ht => (Lives.cdAt_path ht hg.two le_rfl (by decide)).cdWithinAt

private lemma path_met (hg : g.Regular ∞ U) (p) :
    ∀ t ∈ g.life U p, M.IsMetricAt 1 g.mat (g.pos U p t) :=
  fun _ ht => (hg.of_le (by decide)).isMetricAt (mapsTo_pos ht)

private lemma haul_spec (hg : g.Regular ∞ U) (hp : p.base ∈ U) :
    g.haul U p 0 = 1 ∧ ∀ a,
      M.ParallelOn g.mat (g.pos U p) (fun t => g.haul U p t *ᵥ a) (g.life U p) := by
  unfold haul
  refine Classical.epsilon_spec (p := fun b : ℝ → Mat 4 4 => b 0 = 1 ∧ ∀ a,
    M.ParallelOn g.mat (g.pos U p) (fun t => b t *ᵥ a) (g.life U p)) ?_
  choose v par init using fun i => ParallelAPI.exists_parallel hg.reg₂ (path_met hg p)
    (path_cd hg p) (g.life_ordConnected U p).isPreconnected
    (hg.two.lives_zero hp) (Pi.single i 1)
  let b t : Mat 4 4 := Matrix.of fun i j => v j t i
  refine ⟨b, ?_, fun a t ht => ?_⟩
  · ext i j
    simp [b, init, Pi.single_apply, Matrix.one_apply]
  have e : (fun s => b s *ᵥ a) = fun s => ∑ i, a i • v i s := by
    funext s j
    simp [b, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [e]
  have d (i) := (par i).hasCovAt ((hg.two.isOpen_life p).mem_nhds ht)
  let u := vel M (g.pos U p) t
  have all (I : Finset (Fin 4)) : M.HasCovAt g.mat (g.pos U p)
      (fun s => ∑ i ∈ I, a i • v i s) u 0 t := by
    induction I using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using Mfd.hasCov_zero g.mat (d 0).hasVel
    | insert i I hi ih =>
      simp only [Finset.sum_insert hi]
      simpa only [smul_zero, add_zero] using ((d i).const_smul (a i)).add ih
  exact ⟨u, (all _).within⟩

lemma Regular.haul_zero (hg : g.Regular ∞ U) (hp : p.base ∈ U) :
    g.haul U p 0 = 1 :=
  (haul_spec hg hp).1

lemma Regular.parallel_haul (hg : g.Regular ∞ U) (hp : p.base ∈ U) :
    ∀ a, M.ParallelOn g.mat (g.pos U p) (fun t => g.haul U p t *ᵥ a) (g.life U p) :=
  (haul_spec hg hp).2

lemma Regular.eq_haul (hg : g.Regular ∞ U) {I : Set ℝ} {v}
    (hc : IsPreconnected I) (hz : 0 ∈ I) (sub : I ⊆ g.life U p)
    (hv : M.ParallelOn g.mat (g.pos U p) v I) {a} (he : v 0 = a) :
    EqOn v (fun s => g.haul U p s *ᵥ a) I := by
  have hp := Lives.base_mem (sub hz)
  exact hv.unique ((hg.parallel_haul hp a).mono sub) hg.reg₂
    (fun _ hs => path_met hg p _ (sub hs)) ((path_cd hg p).mono sub)
    hc hz (by rw [he, hg.haul_zero hp, Matrix.one_mulVec])

lemma Lives.haul_vec (ht : g.Lives U p t) (hg : g.Regular ∞ U) :
    g.haul U p t *ᵥ p.vec = (g.flow U p t).vec :=
  (hg.eq_haul (v := fun s => (g.flow U p s).vec) (g.life_ordConnected U p).isPreconnected
    ht.zero subset_rfl (fun s hs => ⟨_, hg.two.geoOn_flow p s hs⟩)
    (by rw [flow_zero]) ht).symm

lemma Lives.bil_haul (ht : g.Lives U p t) (hg : g.Regular ∞ U) (a b) :
    bil (g.mat (g.pos U p t)) (g.haul U p t *ᵥ a) (g.haul U p t *ᵥ b) =
      bil (g.mat p.base) a b := by
  have par := hg.parallel_haul ht.base_mem
  rw [(par a).bil_eq (par b) (path_met hg p) (g.life_ordConnected U p).isPreconnected ht ht.zero,
    hg.haul_zero ht.base_mem, pos, flow_zero, Matrix.one_mulVec, Matrix.one_mulVec]

lemma Lives.pull_haul (ht : g.Lives U p t) (hg : g.Regular ∞ U) :
    pull (g.mat (g.pos U p t)) (g.haul U p t) = g.mat p.base :=
  bil_ext fun _ _ => (bil_pull ..).trans (ht.bil_haul hg _ _)

lemma Lives.rest_haul (ht : g.Lives U p t) (hg : g.Regular ∞ U) (a) :
    Rest g (g.flow U p t) (g.haul U p t *ᵥ a) ↔ Rest g p a := by
  unfold Rest
  rw [← ht.haul_vec hg, ← pos, ht.bil_haul hg, ht.bil_haul hg]

lemma Lives.tetrad (ht : g.Lives U p t) (hg : g.Regular ∞ U) {b}
    (hb : Tetrad g p b) : Tetrad g (g.flow U p t) (g.haul U p t * b) := by
  constructor
  · rw [pull_mul, ← pos, ht.pull_haul hg]
    exact hb.1
  · rw [← ht.haul_vec hg, ← hb.2]
    rfl

theorem Regular.carriage (hg : g.Regular ∞ U) (hp : p.base ∈ U) : Carriage g U p where
  init := hg.haul_zero hp
  parallel := hg.parallel_haul hp
  frame hb _ ht := Lives.tetrad ht hg hb
  rest hv := ⟨hg.parallel_haul hp _, fun _ ht => (Lives.rest_haul ht hg _).mpr hv⟩
  unique hv _ ht :=
    hg.eq_haul (g.life_ordConnected U p).isPreconnected
      (hg.two.lives_zero hp) subset_rfl hv rfl ht

lemma Regular.exists_axis (hg : g.Regular ∞ U) (hx : p.base ∈ U) (hp : g.UnitTime p) :
    ∃ e, Axis ⟨M, g, U⟩ p e :=
  let ⟨_, hv⟩ := exists_rest (hg.good _ hx) hp
  ⟨_, (hg.carriage hx).rest hv⟩

lemma Lives.exists_axis (ht : g.Lives U p t) (hg : g.Regular ∞ U)
    {v} (hv : Rest g (g.flow U p t) v) :
    ∃ e, Axis ⟨M, g, U⟩ p e ∧ e t = v := by
  have det : (g.haul U p t).det ≠ 0 :=
    (pull_det_ne_iff.mp (show (pull (g.mat (g.pos U p t)) _).det ≠ 0 by
      rw [ht.pull_haul hg]
      exact (hg.good _ ht.base_mem).det_ne)).2
  obtain ⟨a, rfl⟩ := mulVec_surjective_iff_det_ne.mpr det v
  exact ⟨_, (hg.carriage ht.base_mem).rest ((ht.rest_haul hg _).mp hv), rfl⟩

lemma Lives.haul_add (hs : g.Lives U p s) (hg : g.Regular ∞ U)
    (ht : g.Lives U (g.flow U p s) t) :
    g.haul U p (s + t) = g.haul U (g.flow U p s) t * g.haul U p s := by
  let q := g.flow U p s
  have shift : MapsTo (s + ·) (g.life U q) (g.life U p) := fun _ => hs.add hg.two
  have he : EqOn (g.pos U q) (g.pos U p ∘ (s + ·)) (g.life U q) :=
    fun _ hx => congrArg Tangent.base (hs.flow_add hg.two hx).symm
  apply Matrix.ext_of_mulVec_single
  intro i
  let v u := g.haul U p (s + u) *ᵥ Pi.single i 1
  have par : M.ParallelOn g.mat (g.pos U q) v (g.life U q) := by
    intro u hu
    obtain ⟨w, hw⟩ := hg.parallel_haul hs.base_mem (Pi.single i 1) _ (shift hu)
    have d := hw.comp (((hasDerivAt_id' u).const_add s).hasDerivWithinAt) shift
    rw [one_smul, one_smul] at d
    exact ⟨_, d.congr he (fun _ _ => rfl) hu⟩
  rw [← Matrix.mulVec_mulVec]
  exact hg.eq_haul (g.life_ordConnected U q).isPreconnected ht.zero subset_rfl par
    (by dsimp [v]; rw [add_zero]) ht

namespace LocalIso

variable (hf : g.LocalIso h ∞ U W f) (hg : g.Regular ∞ U) (hh : h.Regular ∞ W)
include hf hg hh

lemma lives_map (ht : g.Lives U p t) : h.Lives W (tangentMap M N f p) t :=
  (hf.of_le (by decide)).lives hg.two hh.two ht

lemma flow_map (ht : g.Lives U p t) :
    h.flow W (tangentMap M N f p) t = tangentMap M N f (g.flow U p t) :=
  ((hf.of_le (by decide)).map_flow hg.two hh.two ht).symm

lemma pos_map (ht : g.Lives U p t) :
    h.pos W (tangentMap M N f p) t = f (g.pos U p t) :=
  congrArg Tangent.base (hf.flow_map hg hh ht)

lemma haul_map (ht : g.Lives U p t) :
    h.haul W (tangentMap M N f p) t * jac M N f p.base =
      jac M N f (g.pos U p t) * g.haul U p t := by
  let q := tangentMap M N f p
  apply Matrix.ext_of_mulVec_single
  intro i
  let v u := jac M N f (g.pos U p u) *ᵥ g.haul U p u *ᵥ Pi.single i 1
  have he : EqOn (h.pos W q) (f ∘ g.pos U p) (g.life U p) :=
    fun _ => hf.pos_map hg hh
  have par : N.ParallelOn h.mat (h.pos W q) v (g.life U p) := by
    intro u hu
    have hx := mapsTo_pos hu
    obtain ⟨w, hw⟩ := hg.parallel_haul ht.base_mem (Pi.single i 1) u hu
    have d := hw.map ((hf.cdAt hx).of_le (by decide)) (hf.det _ hx)
      ((hh.of_le (by decide)).isMetricAt (hf.mapsTo hx)) (hf.eventuallyEq_mat hx).symm
    rw [Matrix.mulVec_zero] at d
    exact ⟨_, d.congr he (fun _ _ => rfl) hu⟩
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact (hh.eq_haul (g.life_ordConnected U p).isPreconnected ht.zero
    (fun _ => hf.lives_map hg hh) par (by
      dsimp [v, pos]; rw [hg.haul_zero ht.base_mem, Matrix.one_mulVec, flow_zero]) ht).symm

end LocalIso

lemma Lives.include (ht : g.Lives U p t) (hg : g.Regular ∞ U)
    {h : Lor M} {D} (hh : h.Regular ∞ D)
    (he : EqOn h.cone g.cone U) (hs : U ⊆ D) :
    h.Lives D p t ∧ h.flow D p t = g.flow U p t ∧ h.haul D p t = g.haul U p t := by
  have i := hg.inc he hs
  simpa only [tangent_id, jac_id, Matrix.mul_one, Matrix.one_mul] using
    And.intro (i.lives_map hg hh ht) (And.intro (i.flow_map hg hh ht) (i.haul_map hg hh ht))

lemma Lives.continuousAt_haul (ht : g.Lives U p t) (hg : g.Regular ∞ U) (a) :
    ContinuousAt (fun s => (⟨g.pos U p s, g.haul U p s *ᵥ a⟩ : Tangent M)) t := by
  have hpar := (hg.parallel_haul ht.base_mem a).hasCovAt
    ((hg.two.isOpen_life p).mem_nhds ht)
  exact ((Mfd.hasCov_iff_hasVel hg.reg₂).mp hpar).continuousWithinAt.continuousAt univ_mem

/-! ## Waveform jet -/

/-- Static tidal jet; all orders at once. -/
def fingerprint (g : Lor M) (x : M) (v e : V 4) (n : ℕ) : ℝ :=
  M.J n g.mat x v e (.last n)

def wave (g : Lor M) (U : Set M) (p : Tangent M) (a : V 4) (t : ℝ) : ℕ → ℝ :=
  g.fingerprint (g.pos U p t) (g.flow U p t).vec (g.haul U p t *ᵥ a)

section Static

omit [GeoAPI] [ConnectAPI] [ParallelAPI]

lemma wave_zero (a) (t : ℝ) :
    g.wave U p a t 0 = tide ⟨M, g, U⟩ p a t :=
  M.J_zero ..

lemma LocalIso.map_fingerprint [CurvatureAPI] (hf : g.LocalIso h ∞ U W f)
    (hh : h.Regular ∞ W) {x} (hx : x ∈ U) (v e) :
    h.fingerprint (f x) (jac M N f x *ᵥ v) (jac M N f x *ᵥ e) =
      g.fingerprint x v e := by
  funext n
  unfold fingerprint
  rw [← Mfd.J_pullback (hh.isMetricAt (hf.mapsTo hx))
    ((hf.cdAt hx).of_le (by decide)) (hf.det _ hx),
    Mfd.J_congr (hf.eventuallyEq_mat hx)]

end Static

lemma Lives.wave_add (hs : g.Lives U p s) (hg : g.Regular ∞ U)
    (ht : g.Lives U (g.flow U p s) t) (a) :
    g.wave U p a (s + t) =
      g.wave U (g.flow U p s) (g.haul U p s *ᵥ a) t := by
  unfold wave pos
  rw [hs.flow_add hg.two ht, hs.haul_add hg ht, Matrix.mulVec_mulVec]

lemma Lives.observe_add (hs : g.Lives U p s) (hg : g.Regular ∞ U)
    (ht : g.Lives U (g.flow U p s) t) (b) (m) :
    observe m ⟨M, g, U⟩ p b (s + t) =
      observe m ⟨M, g, U⟩ (g.flow U p s) (g.haul U p s * b) t := by
  simp only [observe, pos, hs.flow_add hg.two ht, hs.haul_add hg ht, Matrix.mul_assoc]

lemma LocalIso.observe_map [JetAPI] (hf : g.LocalIso h ∞ U W f)
    (hg : g.Regular ∞ U) (hh : h.Regular ∞ W) (ht : g.Lives U p t) (b) (m) :
    observe m ⟨N, h, W⟩ (tangentMap M N f p) (jac M N f p.base * b) t =
      observe m ⟨M, g, U⟩ p b t := by
  dsimp only [observe, curvatureJet]
  rw [hf.pos_map hg hh ht, ← Matrix.mul_assoc, hf.haul_map hg hh ht,
    Matrix.mul_assoc, JetAPI.faithful.natural hg hh hf ht.pos_mem]

variable [CurvatureAPI]

lemma LocalIso.wave_map (hf : g.LocalIso h ∞ U W f)
    (hg : g.Regular ∞ U) (hh : h.Regular ∞ W) (ht : g.Lives U p t) (a) :
    h.wave W (tangentMap M N f p) (jac M N f p.base *ᵥ a) t =
      g.wave U p a t := by
  unfold wave
  rw [hf.pos_map hg hh ht, hf.flow_map hg hh ht,
    Matrix.mulVec_mulVec, hf.haul_map hg hh ht, ← Matrix.mulVec_mulVec]
  exact hf.map_fingerprint hh ht.pos_mem _ _

lemma Lives.deriv_wave (ht : g.Lives U p t) (hg : g.Regular ∞ U) (a) (n : ℕ) :
    HasDerivAt (fun s => g.wave U p a s n) (g.wave U p a t (n + 1)) t := by
  obtain ⟨_, ha⟩ := hg.parallel_haul ht.base_mem a t ht
  exact (Mfd.J_read (n := n+1) ((hg.isOpen.eventually_mem ht.pos_mem).mono
      (fun _ hx => (hg.reg.cdAt (hg.isOpen.mem_nhds hx)).of_le (by decide)))
    ((hg.isOpen.eventually_mem ht.pos_mem).mono (fun _ hx => hg.isMetricAt hx))
    ((hg.two.isOpen_life p).mem_nhds ht) (hg.two.geoOn_flow p t ht)
    ha).2 (.last n)

lemma Lives.wave_eq (ht : g.Lives U p t) (hg : g.Regular ∞ U) (a) :
    (fun n => iteratedDeriv n (tide ⟨M, g, U⟩ p a) t) = g.wave U p a t := by
  funext n
  induction n generalizing t with
  | zero => rw [iteratedDeriv_zero, wave_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    exact ((ht.deriv_wave hg a n).congr_of_eventuallyEq
      (((hg.two.isOpen_life p).eventually_mem ht).mono (fun _ => ih))).deriv

lemma Regular.smooth_tide (hg : g.Regular ∞ U) (p a) :
    ContDiffOn ℝ ∞ (tide ⟨M, g, U⟩ p a) (g.life U p) := by
  have all (k n : ℕ) : ContDiffOn ℝ k (fun t => g.wave U p a t n) (g.life U p) := by
    have diff (j : ℕ) : DifferentiableOn ℝ (fun t => g.wave U p a t j) (g.life U p) :=
      fun _ ht => (Lives.deriv_wave ht hg a j).differentiableAt.differentiableWithinAt
    induction k generalizing n with
    | zero =>
      rw [Nat.cast_zero, contDiffOn_zero]
      exact (diff n).continuousOn
    | succ k ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_deriv_of_isOpen (hg.two.isOpen_life p)]
      exact ⟨diff n, by simp, (ih (n+1)).congr (fun _ ht => (Lives.deriv_wave ht hg a n).deriv)⟩
  exact contDiffOn_infty.mpr fun k => (all k 0).congr (fun _ _ => (wave_zero _ _).symm)

private lemma Lives.deriv_tide (ht : g.Lives U p t) (hg : g.Regular ∞ U) (a) (n : ℕ) :
    ∀ᶠ s in 𝓝 t, HasDerivAt (iteratedDeriv n (tide ⟨M, g, U⟩ p a))
      (iteratedDeriv (n+1) (tide ⟨M, g, U⟩ p a) s) s := by
  have ho := hg.two.isOpen_life p
  filter_upwards [ho.mem_nhds ht] with s hs
  have e (z) (hz : z ∈ g.life U p) (j) :
      iteratedDeriv j (tide ⟨M, g, U⟩ p a) z = g.wave U p a z j :=
    congrFun (Lives.wave_eq hz hg a) j
  rw [e s hs]
  exact (Lives.deriv_wave hs hg a n).congr_of_eventuallyEq
    ((ho.eventually_mem hs).mono (fun z hz => e z hz n))

lemma tide_diff {q : Tangent N} (hg : g.Regular ∞ U) (hh : h.Regular ∞ W)
    (ht : g.Lives U p t) (ht' : h.Lives W q t) {a b}
    (hne : g.wave U p a t ≠ h.wave W q b t) :
    ∀ᶠ s in 𝓝[≠] t, tide ⟨M, g, U⟩ p a s ≠ tide ⟨N, h, W⟩ q b s := by
  by_contra! hf
  exact hne (by rw [← ht.wave_eq hg, ← ht'.wave_eq hh]
                exact funext (jet_eq_of_frequently (ht.deriv_tide hg a) (ht'.deriv_tide hh b) hf))

/-! ## Enlargements -/

omit [GeoAPI] [ParallelAPI] [ConnectAPI] [CurvatureAPI] in
lemma IsoEmb.map_panels (hf : g.IsoEmb h ∞ U W f)
    {A H : Set M} (ha : A ⊆ U) (hh : H ⊆ U) (pan : g.Panels A H) :
    h.Panels (f '' A) (f '' H) := by
  rintro _ ⟨x, hx, rfl⟩
  have : Nonempty M := ⟨x⟩
  let e := Function.invFunOn f U
  have inv : h.LocalIso g ∞ (f '' U) U e := hf.invFunOn.toLocalIso
  have left := hf.injOn.leftInvOn_invFunOn
  obtain ⟨d, V, ho, hv, cd, k⟩ := pan _ hx
  refine ⟨d ∘ e, _, inv.continuousOn.isOpen_inter_preimage inv.isOpen ho,
    ⟨mem_image_of_mem f (hh hx), ?_⟩,
    cd.comp ((inv.cd.of_le (by decide)).mono inter_subset_left) (fun _ hy => hy.2),
    fun y hy => ?_⟩
  · exact show e (f x) ∈ V from by rwa [show e (f x) = x from left (hh hx)]
  have mem {B} (hb : B ⊆ U) : y ∈ f '' B ↔ e y ∈ B := by
    obtain ⟨z, hz, rfl⟩ := hy.1
    rw [hf.injOn.mem_image_iff hb hz, show e (f z) = z from left hz]
  obtain ⟨a, b, c⟩ := k (e y) hy.2
  refine ⟨(mem ha).trans a, (mem hh).trans b, fun h0 => ?_⟩
  obtain ⟨u, ne, hu, null, grad⟩ := c h0
  obtain ⟨v, rfl⟩ := mulVec_surjective_iff_det_ne.mpr (inv.det _ hy.1) u
  refine ⟨v, ?_, (inv.causal_iff hy.1).mp hu, (inv.bil hy.1 v v).symm.trans null, ?_⟩
  · rintro rfl; exact ne (Matrix.mulVec_zero _)
  rw [jac_comp _ ((cd.cdAt (ho.mem_nhds hy.2)).of_le (by decide)) (inv.cdAt_one hy.1)]
  change (jac M line d (e y) 0) ᵥ* _ = _
  rw [grad, Matrix.neg_vecMul, ← Matrix.mulVec_transpose,
    ← pull_mulVec, inv.mat hy.1]

omit [GeoAPI] [ParallelAPI] [ConnectAPI] [CurvatureAPI] in
lemma IsoEmb.not_mem_closure_image (hf : g.IsoEmb h ∞ U W f)
    {A} (ha : A ⊆ U) {x} (hx : x ∈ U) (hn : x ∉ closure A) :
    f x ∉ closure (f '' A) := by
  rw [mem_closure_iff_frequently, ← hf.map_nhds hx, frequently_map]
  intro h
  obtain ⟨_, hz, hu, hm⟩ := (h.and_eventually
    ((hf.isOpen.eventually_mem hx).and (isClosed_closure.isOpen_compl.eventually_mem hn))).exists
  exact hm (subset_closure ((hf.injOn.mem_image_iff ha hu).mp hz))
end Lor

namespace Future

open Lor

variable {S : Scene} {α : Type} {F : Family S α} {p : Tangent S.N} {T δ : ℝ}

lemma Scene.Cross.base_mem (hc : S.Cross p T) : p.base ∈ S.M := by
  have h := hc.before 0 ⟨le_rfl, hc.pos⟩
  rwa [Lor.pos, flow_zero] at h

namespace Family.Good

variable (hf : F.Good)
include hf

lemma pre (i) : EqOn (F.g i).cone S.g.cone S.M := (hf.agree i).mono subset_union_left

lemma regular (i) : (F.g i).Regular ∞ F.D := (hf.einstein i).toRegular

lemma inc (hs : S.Basic) (i) : S.g.IsoEmb (F.g i) ∞ S.M F.D id :=
  (hs.einstein.toRegular.mono hs.isOpen hs.subset).inc (hf.pre i) hf.proper.subset

variable [GeoAPI] [ParallelAPI] [ConnectAPI] [CurvatureAPI] [JetAPI]

theorem retains (hs : S.Basic) (hc : S.Cross p T) (hd : 0 < δ) {i}
    (cr : Crossing S.g S.M p T δ (F.region i) id p)
    {X : Region} (hr : X.Regular ∞) {f}
    (he : (F.g i).IsoEmb X.g ∞ F.D X.U f) :
    Retains F p T δ i X f := by
  unfold Family.region at cr
  have emb : S.g.IsoEmb X.g ∞ S.M X.U f := he.comp (hf.inc hs i)
  have unit := emb.unitTime_map hc.base_mem hc.unit
  have base := emb.mapsTo hc.base_mem
  have reg := hf.regular i
  have hT : T ≤ T + δ := le_add_of_nonneg_right hd.le
  have life {t} (ht : t ∈ Icc 0 (T + δ)) : (F.g i).Lives F.D p t := cr.lives ht
  have endT := life ⟨hc.pos.le, hT⟩
  refine ⟨emb, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_,
    fun _ => emb.map_tetrad hc.base_mem, fun _ => (emb.rest_map hc.base_mem _).mpr⟩
  · intro eq
    apply hf.proper.2
    intro y hy
    exact (he.injOn.mem_image_iff hf.proper.subset hy).mp (eq.symm ▸ he.mapsTo hy)
  · exact fun _ ht => he.lives_map reg hr (life ht)
  · exact fun _ ht => Lives.unitTime ht hr.two unit
  · intro t ht
    have h : (F.g i).flow F.D p t = tangentMap _ _ id (S.g.flow S.M p t) :=
      cr.before t ht
    rw [he.flow_map reg hr (life ⟨ht.1, ht.2.le.trans hT⟩), h, tangent_id]
  · rw [he.pos_map reg hr endT, he.injOn.mem_image_iff hf.proper.subset endT.pos_mem]
    simpa only [image_id] using cr.exit
  · obtain ⟨H, sub, pan, hx⟩ := cr.panel
    rw [image_id] at pan
    rw [he.pos_map reg hr endT]
    exact ⟨_, (image_mono sub).trans he.mapsTo.image_subset,
      he.map_panels hf.proper.subset sub pan, mem_image_of_mem _ hx⟩
  · intro t ht
    have lt := life ⟨(hc.pos.trans ht.1).le, ht.2⟩
    rw [he.pos_map reg hr lt]
    apply he.not_mem_closure_image hf.proper.subset lt.pos_mem
    simpa only [image_id] using cr.after t ht
  · exact hr.exists_axis base unit
  · exact fun _ ht _ hv => Lives.exists_axis ht hr hv
  · intro v t ht
    have k := congrFun (he.wave_map reg hr (life ht) v) 0
    rw [wave_zero, wave_zero] at k
    exact k
  · exact fun m b _ _ ht => he.observe_map reg hr (life ht) b m
end Family.Good

/-! ## The given crossing, and its stability -/

lemma Scene.Basic.not_mem (hs : S.Basic) {x} (hx : x ∈ S.H) : x ∉ S.M := by
  obtain ⟨_, _, _, h, _, k⟩ := hs.panels x hx
  exact fun hm => ((k x h).1.mp hm).ne ((k x h).2.1.mp hx)

variable [GeoAPI]

namespace Scene.Cross

variable (hc : S.Cross p T) (hs : S.Basic) {t : ℝ}
include hc hs

lemma life (ht : t ∈ Ico 0 T) : S.g.Lives S.M p t := by
  have hu : uIcc 0 t ⊆ Ico 0 T := by
    rw [uIcc_of_le ht.1]
    exact fun _ hz => ⟨hz.1, hz.2.trans_lt ht.2⟩
  have lt := hc.lives.of_mem (show t ∈ uIcc 0 T by
    rw [uIcc_of_le hc.pos.le]; exact ⟨ht.1, ht.2.le⟩)
  exact lt.restrict hs.einstein.two.toRegular (fun _ hz => hc.before _ (hu hz))

lemma exits : T ∉ S.g.life S.M p := by
  intro h
  apply hs.not_mem hc.atH
  rw [Lives.pos_mono h hs.einstein.two.toRegular hs.subset]
  exact mapsTo_pos h

lemma lt (ht : S.g.Lives S.M p t) : t < T :=
  lt_of_not_ge fun h => hc.exits hs (ht.of_mem (mem_uIcc_of_le hc.pos.le h))

lemma sup : sSup (S.g.life S.M p) = T :=
  csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, hc.life hs ⟨le_rfl, hc.pos⟩⟩
    (fun _ ht => (hc.lt hs ht).le) (by
      intro b hb
      obtain ⟨t, ht, h⟩ := exists_between (max_lt hb hc.pos)
      exact ⟨t, hc.life hs ⟨(max_lt_iff.mp ht).2.le, h⟩, (max_lt_iff.mp ht).1⟩)

end Scene.Cross

open Future.Zone

variable {R : TrialSet}

lemma Equipped.straddle (eqp : Equipped S R) (hs : S.Basic)
    (ht : S.g.Lives S.P p T) (hx : S.g.pos S.P p T ∈ S.H) (hu : S.g.UnitTime p) :
    (∀ᶠ t in 𝓝[<] T, S.g.pos S.P p t ∈ S.M) ∧
    (∀ᶠ t in 𝓝[>] T, S.g.pos S.P p t ∉ closure S.M) := by
  obtain ⟨s, ready, e⟩ := eqp _ hx
  have hf := e ▸ s.mem_foot
  have r := hs.einstein.two.toRegular
  have v := ht.hasVelAt_pos r
  have pos := ready.transverse hf (ht.unitTime r hu).1
  have d := hasVelAt_line_iff.mp (((s.cd_level hf).hasJacAt le_rfl).comp_hasVelAt T v)
  have ev := d.tendsto_slope.eventually (eventually_gt_nhds pos)
  have hood := s.open_foot.mem_nhds hf
  have zero := (s.panel hf).mp hx
  constructor
  · filter_upwards [ev.filter_mono (nhdsLT_le_nhdsNE _),
      v.continuousAt.continuousWithinAt hood, self_mem_nhdsWithin] with t ha hb hc
    apply (s.side hb).mpr
    rwa [slope_def_field, lt_div_iff_of_neg (sub_neg.mpr hc), zero_mul, sub_neg,
      Function.comp_apply, Function.comp_apply, zero] at ha
  · filter_upwards [ev.filter_mono (nhdsGT_le_nhdsNE _),
      v.continuousAt.continuousWithinAt hood, self_mem_nhdsWithin] with t ha hb hc
    rw [s.closure_side hb, not_le]
    rwa [slope_def_field, div_pos_iff_of_pos_right (sub_pos.mpr hc), sub_pos,
      Function.comp_apply, Function.comp_apply, zero] at ha

theorem Equipped.through (eqp : Equipped S R) (hs : S.Basic)
    (q : Tangent S.N) (hx : q.base ∈ S.H) (hu : S.g.UnitTime q) :
    ∃ p T, S.Cross p T ∧ S.g.flow S.P p T = q := by
  have r := hs.einstein.two.toRegular
  have lt : S.g.Lives S.P q 0 := r.lives_zero (hs.horizon hx)
  have ev := (eqp.straddle hs lt (by rwa [pos, flow_zero]) hu).1
  obtain ⟨a, ha, sub⟩ := mem_nhdsLT_iff_exists_Ico_subset.mp
    (ev.and (show ∀ᶠ t in 𝓝[<] 0, S.g.Lives S.P q t from
      nhdsWithin_le_nhds ((r.isOpen_life q).mem_nhds lt)))
  have l := (sub (left_mem_Ico.mpr ha)).2
  refine ⟨_, -a, ⟨l.unitTime r hu, neg_pos.mpr ha, l.back r, ?_, ?_⟩, l.flow_back r⟩
  · intro t ht
    obtain ⟨m, lives⟩ := sub (show t + a ∈ Ico a 0 from
      ⟨le_add_of_nonneg_left ht.1, (lt_neg_iff_add_neg.mp ht.2)⟩)
    rw [pos, show t = (t + a) - a by simp, l.flow_sub r lives]
    exact m
  · rwa [pos, l.flow_back r]

lemma Scene.Cross.continuous_exit (eqp : Equipped S R) (hs : S.Basic)
    {L : Type} [TopologicalSpace L] {A : Set L}
    {p : L → Tangent S.N} {T : L → ℝ} (hp : ContinuousOn p A)
    (hc : ∀ l ∈ A, S.Cross (p l) (T l)) :
    ContinuousOn (fun l => S.g.pos S.P (p l) (T l)) A := by
  intro l hl
  have r := hs.einstein.two.toRegular
  have h := hc l hl
  refine (h.lives.continuousAt_pos r).tendsto.comp
    ((hp l hl).tendsto.prodMk_nhds (tendsto_order.2 ⟨?_, ?_⟩))
  · intro b hb
    obtain ⟨t, ht, hlt⟩ := exists_between (max_lt hb h.pos)
    have lt := h.life hs ⟨(max_lt_iff.mp ht).2.le, hlt⟩
    filter_upwards [self_mem_nhdsWithin, (hp l hl).tendsto.eventually
      (lt.eventually_phase (r.mono hs.isOpen hs.subset))] with j hj lives
    exact (max_lt_iff.mp ht).1.trans ((hc j hj).lt hs lives)
  · intro b hb
    have ev := (eqp.straddle hs h.lives h.atH h.unit).2
    obtain ⟨t, ht, ht', hlt⟩ := (ev.and ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hb)).and
      (eventually_mem_set.mpr (nhdsWithin_le_nhds
        ((r.isOpen_life _).mem_nhds h.lives))))).exists
    have lim : Tendsto (fun j => S.g.pos S.P (p j) t) (𝓝[A] l)
        (𝓝 (S.g.pos S.P (p l) t)) :=
      (Lives.continuousAt_pos hlt r).tendsto.comp
        ((hp l hl).tendsto.prodMk_nhds tendsto_const_nhds)
    filter_upwards [self_mem_nhdsWithin, lim (isClosed_closure.isOpen_compl.mem_nhds ht)]
      with j hj hn
    exact lt_of_not_ge fun ge => hn (subset_closure ((hc j hj).before t
      ⟨(h.pos.trans ht'.1).le, ht'.2.trans_le ge⟩))

namespace Scene.Cross

variable [ParallelAPI] [ConnectAPI]
variable (hc : S.Cross p T) (hs : S.Basic)
  {g : Lor S.N} {D} (hr : g.Regular ∞ D) (inc : S.M ⊆ D) (he : EqOn g.cone S.g.cone S.M)
include hc hs hr inc he

lemma pre {t} (ht : t ∈ Ico 0 T) :
    g.Lives D p t ∧ g.flow D p t = S.g.flow S.M p t :=
  let h := (hc.life hs ht).include (hs.einstein.toRegular.mono hs.isOpen hs.subset) hr he inc
  ⟨h.1, h.2.1⟩

lemma arrive (hx : S.g.pos S.P p T ∈ D) :
    g.Lives D p T ∧ g.flow D p T = S.g.flow S.P p T ∧
      g.haul D p T = S.g.haul S.P p T := by
  have orig := hs.einstein.toRegular
  have eq : ∀ᶠ t in 𝓝[<] T, g.Lives D p t ∧ g.flow D p t = S.g.flow S.P p t ∧
      g.haul D p t = S.g.haul S.P p t := by
    have r := orig.mono hs.isOpen hs.subset
    filter_upwards [Ico_mem_nhdsLT hc.pos] with t ht
    have lt := hc.life hs ht
    obtain ⟨_, e, e'⟩ := lt.include r orig (fun _ _ => rfl) hs.subset
    rw [e, e']
    exact lt.include r hr he inc
  -- The limit phase is regular, so we can restart the flow
  -- from just before T and make it through T.
  have idlim : Tendsto id (𝓝[<] T) (𝓝 T) := tendsto_id.mono_left nhdsWithin_le_nhds
  have origLim : Tendsto (S.g.flow S.P p) (𝓝[<] T) (𝓝 (S.g.flow S.P p T)) :=
    (hc.lives.continuousAt_flow orig.two).tendsto.comp (tendsto_const_nhds.prodMk_nhds idlim)
  have lt : g.Lives D p T := by
    have ev := (show g.Lives D (S.g.flow S.P p T) 0 from hr.two.lives_zero hx).eventually hr.two
    have sub : Tendsto (T - ·) (𝓝[<] T) (𝓝 0) := by
      simpa only [sub_self, id_eq] using (tendsto_const_nhds (x := T)).sub idlim
    obtain ⟨t, ⟨l, e, _⟩, step⟩ := (eq.and ((origLim.prodMk_nhds sub).eventually ev)).exists
    rw [← e] at step
    simpa only [add_sub_cancel] using l.add hr.two step
  refine ⟨lt, tendsto_nhds_unique_of_eventuallyEq
    ((lt.continuousAt_flow hr.two).tendsto.comp (tendsto_const_nhds.prodMk_nhds idlim))
    origLim (eq.mono fun _ ht => ht.2.1), Matrix.ext_of_mulVec_single (fun i => ?_)⟩
  let a : V 4 := Pi.single i 1
  refine congrArg Tangent.vec (tendsto_nhds_unique_of_eventuallyEq
    ((lt.continuousAt_haul hr a).tendsto.mono_left nhdsWithin_le_nhds)
    ((hc.lives.continuousAt_haul orig a).tendsto.mono_left nhdsWithin_le_nhds)
    (eq.mono fun t ht => ?_))
  dsimp only [Lor.pos]
  rw [ht.2.1, ht.2.2]
end Scene.Cross

namespace Family.Good

variable [ConnectAPI] [ParallelAPI] [CurvatureAPI] [JetAPI]

lemma window (hf : F.Good) (hs : S.Basic) (hc : S.Cross p T)
    (hx : S.g.pos S.P p T ∈ F.face) (hd : 0 < δ)
    (lives : ∀ i, (F.g i).Lives F.D p (T + δ))
    (post : ∀ i, ∀ t ∈ Ioc T (T + δ), (F.g i).pos F.D p t ∉ closure S.M) :
    Window F p T δ := by
  have arr (i) := hc.arrive hs (hf.regular i) hf.proper.subset (hf.pre i) hx.1
  have cr (i) : Crossing S.g S.M p T δ (F.region i) id p := by
    have unit := (hf.inc hs i).unitTime_map hc.base_mem hc.unit
    rw [tangent_id] at unit
    have r := hf.regular i
    have x : (F.g i).pos F.D p T = S.g.pos S.P p T := congrArg _ (arr i).2.1
    unfold Family.region
    refine ⟨?_, fun _ ht => Lives.unitTime ht r.two unit, ?_, ?_, ?_, ?_,
      r.exists_axis (hf.proper.subset hc.base_mem) unit,
      fun _ ht _ => Lives.exists_axis ht r⟩
    · intro t ht
      exact (lives i).of_mem (Icc_subset_uIcc ht)
    · intro t ht
      rw [tangent_id]
      exact (hc.pre hs r hf.proper.subset (hf.pre i) ht).2
    · dsimp only
      rw [image_id, x]
      exact hs.not_mem hc.atH
    · dsimp only
      rw [image_id, x]
      exact ⟨_, inter_subset_left, hf.panels i, hx⟩
    · rw [image_id]; exact post i
  exact ⟨hd, hc, hx, hc.sup hs, fun _ => hc.life hs, hc.exits hs,
    cr, fun i => (arr i).2, fun i _ _ h => hf.retains hs hc hd (cr i) h⟩

end Family.Good

/-! ## Change to the tile coordinates

The endpoint of a given crossing in a tile gives a ticket. We can continue
the ride using local metric `t.s.localG v` on `chamber` (the tile in box
coordinates) with initial phase `port`, and initial frame transferred via
`stamp`. When this local experiment forms part of a larger spacetime
(`Pass`), this continuation also gives the ride in that spacetime.
-/

namespace Tile
variable (t : Tile R S)

/-- Chamber for measurements in box coordinates. -/
def chamber : Set (V 4) := t.s.e '' t.O

abbrev pilot (v : t.s.E) : Region := ⟨flat 4, t.s.localG v, t.chamber⟩

structure Ticket where
  p : Tangent S.N
  T : ℝ
  cross : S.Cross p T
  hit : S.g.pos S.P p T ∈ t.O

section
omit [GeoAPI]
include t

lemma scene : S.Basic := t.ready.scene

lemma source : t.O ⊆ t.s.e.source := fun _ hx => (t.sub hx).1

lemma chamber_sub : t.chamber ⊆ patch t.s.τ := by
  rintro _ ⟨x, hx, rfl⟩
  exact (t.sub hx).2

lemma chamber_open : IsOpen t.chamber :=
  t.s.e.isOpen_image_of_subset_source t.isOpen t.source

lemma back : MapsTo t.s.e.symm t.chamber t.O := by
  rintro _ ⟨x, hx, rfl⟩
  rwa [t.s.e.left_inv (t.source hx)]

lemma right : RightInvOn t.s.e.symm t.s.e t.chamber :=
  t.s.e.rightInvOn.mono (t.s.e.mapsTo.mono_left t.source).image_subset

lemma level_back {x} (hx : x ∈ t.chamber) :
    t.s.level (t.s.e.symm x) = depth x := by
  rw [BoxLab.level, t.right hx]

lemma iso (v : t.s.E) :
    (t.s.metric v).IsoEmb (t.s.localG v) ∞ t.O t.chamber t.s.e :=
  ((t.s.iso v).restrict t.isOpen t.source).maps (mapsTo_image ..)

lemma pilot_einstein {v} (hv : v ∈ t.s.U) :
    (t.s.localG v).Einstein S.Λ ∞ t.chamber :=
  (t.s.local_einstein hv).mono t.chamber_open (by
    rintro _ ⟨x, hx, rfl⟩
    exact t.s.zoom.maps (t.source hx))

lemma pilot_regular {v} (hv : v ∈ t.s.U) :
    (t.s.localG v).Regular ∞ t.chamber :=
  (t.pilot_einstein hv).toRegular

/-- This experiment is part of spacetime (g,D); e.g., a member of a quilt,
or (for zero control) the original P. -/
structure Pass (v : t.s.E) (g : Lor S.N) (D : Set S.N) : Prop where
  small : v ∈ t.s.U
  regular : g.Regular ∞ D
  inc : S.M ⊆ D
  sub : t.O ⊆ D
  pre : EqOn g.cone S.g.cone S.M
  tile : EqOn g.cone (t.s.metric v).cone t.O

lemma pass_zero : t.Pass 0 S.g S.P :=
  ⟨t.s.zero_mem, t.scene.einstein.toRegular, t.scene.subset, t.sub.trans t.s.sub,
    fun _ _ => rfl, (t.s.metric_base.mono t.source).symm⟩

end

namespace Ticket

variable {t} (k : t.Ticket)

/-- Initial phase in the pilot experiment. -/
def port := tangentMap S.N (flat 4) t.s.e (S.g.flow S.P k.p k.T)

/-- Transfer matrix from launch to port. -/
def stamp :=
  jac S.N (flat 4) t.s.e (S.g.pos S.P k.p k.T) * S.g.haul S.P k.p k.T

/-- We will arrange a duration δ such that we stay in the chamber for the
measurement window [0,δ] (launch-clock [T,T+δ]), with increasing depth. -/
structure Stay (v : t.s.E) (δ : ℝ) : Prop where
  lives : ∀ u ∈ Icc 0 δ, (t.s.localG v).Lives t.chamber k.port u
  mono : StrictMonoOn (depth ∘ (t.s.localG v).pos t.chamber k.port) (Icc 0 δ)

variable {v : t.s.E}

section
omit [GeoAPI]

lemma port_mem : k.port.base ∈ t.chamber := mem_image_of_mem _ k.hit

lemma depth_zero : depth k.port.base = 0 :=
  (t.s.panel (t.sub k.hit)).mp k.cross.atH

lemma at_cone (hv : v ∈ t.s.U) :
    (t.s.metric v).cone (S.g.pos S.P k.p k.T) = S.g.cone (S.g.pos S.P k.p k.T) :=
  t.s.agree hv (t.sub k.hit) (frontier_subset_closure ((t.front k.hit).mpr k.cross.atH))

end

lemma exit_unit : S.g.UnitTime (S.g.flow S.P k.p k.T) :=
  k.cross.lives.unitTime t.scene.einstein.two.toRegular k.cross.unit

lemma port_unit (hv : v ∈ t.s.U) : (t.s.localG v).UnitTime k.port :=
  (t.iso v).unitTime_map k.hit (by
    unfold UnitTime Time time normSq mat
    rw [← pos, k.at_cone hv]
    exact k.exit_unit)

lemma port_forward : 0 < depth k.port.vec :=
  t.ready.depth_pos (t.s.zoom.maps (t.source k.hit)) (k.port_unit t.s.zero_mem).1

variable [ParallelAPI] [ConnectAPI]

lemma tetrad (hv : v ∈ t.s.U) {b} (hb : Tetrad S.g k.p b) :
    Tetrad (t.s.localG v) k.port (k.stamp * b) := by
  unfold stamp
  rw [Matrix.mul_assoc]
  apply (t.iso v).map_tetrad k.hit
  unfold Tetrad mat
  rw [← pos, k.at_cone hv]
  exact k.cross.lives.tetrad t.scene.einstein.toRegular hb

lemma rest (hv : v ∈ t.s.U) {a} (ha : Rest S.g k.p a) :
    Rest (t.s.localG v) k.port (k.stamp *ᵥ a) := by
  unfold stamp
  rw [← Matrix.mulVec_mulVec]
  apply ((t.iso v).rest_map k.hit _).mpr
  unfold Rest mat
  rw [← pos, k.at_cone hv]
  exact (k.cross.lives.rest_haul t.scene.einstein.toRegular _).mpr ha
end Ticket

namespace Pass

variable {t} {v : t.s.E} {g : Lor S.N} {D : Set S.N}
variable (h : t.Pass v g D) (k : t.Ticket)
include h

section
omit [GeoAPI]

lemma iso : g.IsoEmb (t.s.localG v) ∞ t.O t.chamber t.s.e :=
  (t.iso v).congr_cone h.tile (fun _ _ => rfl)

lemma inverse : (t.s.localG v).IsoEmb g ∞ t.chamber D t.s.e.symm :=
  (h.iso.inverse (t.s.e.leftInvOn.mono t.source)).maps (t.back.mono_right h.sub)

end

variable [ParallelAPI] [ConnectAPI]

private lemma start :
    g.Lives D k.p k.T ∧
    g.flow D k.p k.T = tangentMap (flat 4) S.N t.s.e.symm k.port ∧
    g.haul D k.p k.T = jac (flat 4) S.N t.s.e.symm k.port.base * k.stamp := by
  obtain ⟨lives, e, e'⟩ := k.cross.arrive t.scene h.regular h.inc h.pre (h.sub k.hit)
  let x := S.g.pos S.P k.p k.T
  have germ : t.s.e.symm ∘ t.s.e =ᶠ[𝓝 x] id :=
    (t.s.e.open_source.eventually_mem (t.source k.hit)).mono fun _ hy => t.s.e.left_inv hy
  have prod : jac (flat 4) S.N t.s.e.symm k.port.base * jac S.N (flat 4) t.s.e x = 1 :=
    (jac_comp x (h.inverse.cdAt_one k.port_mem) (h.iso.cdAt_one k.hit)).symm.trans
      ((jac_congr germ).trans jac_id)
  rw [e, e']
  refine ⟨lives, Tangent.ext (germ.self_of_nhds.symm) ?_, ?_⟩
  · change _ = _ *ᵥ jac S.N (flat 4) t.s.e x *ᵥ _
    rw [Matrix.mulVec_mulVec, prod, Matrix.one_mulVec]
  · rw [Ticket.stamp, ← Matrix.mul_assoc, prod, Matrix.one_mul]

variable {k} {u : ℝ}

private lemma restart (hu : (t.s.localG v).Lives t.chamber k.port u) :
    g.Lives D (g.flow D k.p k.T) u := by
  rw [(h.start k).2.1]
  exact h.inverse.lives_map (t.pilot_regular h.small) h.regular hu

lemma lives (hu : (t.s.localG v).Lives t.chamber k.port u) :
    g.Lives D k.p (k.T + u) :=
  (h.start k).1.add h.regular.two (h.restart hu)

lemma pos_eq (hu : (t.s.localG v).Lives t.chamber k.port u) :
    g.pos D k.p (k.T + u) = t.s.e.symm ((t.s.localG v).pos t.chamber k.port u) := by
  rw [pos, (h.start k).1.flow_add h.regular.two (h.restart hu), (h.start k).2.1]
  exact h.inverse.pos_map (t.pilot_regular h.small) h.regular hu

lemma wave_eq [CurvatureAPI] (hu : (t.s.localG v).Lives t.chamber k.port u) (a) :
    g.wave D k.p a (k.T + u) =
      (t.s.localG v).wave t.chamber k.port (k.stamp *ᵥ a) u := by
  obtain ⟨l, e, e'⟩ := h.start k
  rw [l.wave_add h.regular (h.restart hu), e, e', ← Matrix.mulVec_mulVec]
  exact h.inverse.wave_map (t.pilot_regular h.small) h.regular hu _

lemma observe_eq [JetAPI] (hu : (t.s.localG v).Lives t.chamber k.port u) (b m) :
    observe m ⟨S.N, g, D⟩ k.p b (k.T + u) =
      observe m (t.pilot v) k.port (k.stamp * b) u := by
  obtain ⟨l, e, e'⟩ := h.start k
  rw [l.observe_add h.regular (h.restart hu), e, e', Matrix.mul_assoc]
  exact h.inverse.observe_map (t.pilot_regular h.small) h.regular hu _ _

lemma pos_mem (stay : k.Stay v δ) :
    MapsTo (g.pos D k.p) (Icc k.T (k.T + δ)) t.O := by
  intro a ha
  have hu := stay.lives (a - k.T) ⟨sub_nonneg.mpr ha.1, sub_le_iff_le_add'.mpr ha.2⟩
  rw [← add_sub_cancel k.T a, h.pos_eq hu]
  exact t.back hu.pos_mem

lemma post (stay : k.Stay v δ) {a} (ha : a ∈ Ioc k.T (k.T + δ)) :
    g.pos D k.p a ∉ closure S.M := by
  have hu : a - k.T ∈ Icc 0 δ :=
    ⟨sub_nonneg.mpr ha.1.le, sub_le_iff_le_add'.mpr ha.2⟩
  have lt := stay.lives _ hu
  have pos := stay.mono (left_mem_Icc.mpr (hu.1.trans hu.2)) hu (sub_pos.mpr ha.1)
  rw [Function.comp_apply, Lor.pos, flow_zero, k.depth_zero] at pos
  rw [t.s.closure_side (t.sub (h.pos_mem stay (Ioc_subset_Icc_self ha))),
    ← add_sub_cancel k.T a, h.pos_eq lt, t.level_back lt.pos_mem]
  exact pos.not_ge
end Pass
end Tile

variable {ι : Type}
variable [CurvatureAPI]

omit [GeoAPI] in
lemma Quilt.pass (q : Quilt R S ι) (v : q.Settings) (i) :
    (q.t i).Pass (v i).val (q.g v) q.D :=
  ⟨(v i).property, (q.einstein v).toRegular, q.inc, q.tile_sub i, q.pre v, q.tile v i⟩

variable [ConnectAPI] [ParallelAPI] [JetAPI]

lemma Quilt.window (q : Quilt R S ι) {a : α → q.Settings} {i} {k : (q.t i).Ticket}
    (h : (q.family a).Good) (hd : 0 < δ) (stay : ∀ z, k.Stay (a z i) δ) :
    Window (q.family a) k.p k.T δ :=
  h.window q.scene k.cross ((q.at_face k.hit).mpr k.cross.atH) hd
    (fun z => (q.pass _ i).lives ((stay z).lives δ ⟨hd.le, le_rfl⟩))
    (fun z _ ht => (q.pass _ i).post (stay z) ht)

end Future
end

/-!
# Pilot control

Smooth-metric dependence of the continued rides. We need not differentiate
the solution operator itself. In the pulse argument, secants of the metric
are small in C¹; here we show that under this condition, secants of the
measuring frame are small too. This lets us use the symbol of a fixed-event
observation when controlling readings on the actual continued ride.
-/

attribute [local irreducible] Evolution.flow Evolution.Lives

variable {ι : Type} {l : Filter ι} {b : ι → ℝ}

/-! ## Grönwall for secants of flows -/

namespace Evolution.Good
open Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {D : Set (ℝ × E)} {f : ℝ × E → E} {g h : ι → ℝ × E → E}
  {x : E} {s t : ℝ} {y z : ι → E}

variable (hf : (ode D f).Good) (hg : ∀ᶠ i in l, (ode D (g i)).Good)
  (hh : ∀ᶠ i in l, (ode D (h i)).Good)
  (cg : TendsCOn 1 l g f D) (ch : TendsCOn 1 l h f D)
  (lt : (ode D f).Lives s x t)
include hf hg cg lt

lemma limit (cy : Tendsto y l (𝓝 x)) :
    Tendsto (fun z => (ode D (g z.1)).flow s (y z.1) z.2) (l ×ˢ 𝓝 t)
      (𝓝 ((ode D f).flow s x t)) ∧
    (∀ᶠ z in l ×ˢ 𝓝 t, (ode D (g z.1)).Lives s (y z.1) z.2) := by
  have mem u hu := hf.finish (hf.uIcc_life lt (a := u) hu)
  obtain ⟨cv, ev⟩ := hf.tendsCAt_flowMap lt hg le_rfl (by decide)
    (fun u hu => tendsto_snd.eventually (hf.isOpen_domain.eventually_mem (mem u hu)))
    (fun u hu => cg _ (mem u hu))
  have push : Tendsto (fun z => (z.1, s, y z.1, z.2)) (l ×ˢ 𝓝 t) (l ×ˢ 𝓝 (s, x, t)) :=
    tendsto_fst.prodMk (tendsto_const_nhds.prodMk_nhds ((cy.comp tendsto_fst).prodMk_nhds tendsto_snd))
  have a := cv.tendsto.comp push
  exact ⟨a, push.eventually ev⟩

include hh ch

lemma secant (cy : Tendsto y l (𝓝 x)) (cz : Tendsto z l (𝓝 x))
    (init : Tendsto (fun i => b i • (y i - z i)) l (𝓝 0))
    (hsec : ∀ p ∈ D,
    Tendsto (fun z => b z.1 • (g z.1 z.2 - h z.1 z.2)) (l ×ˢ 𝓝 p) (𝓝 0)) :
    Tendsto (fun i => b i • ((ode D (g i)).flow s (y i) t - (ode D (h i)).flow s (z i) t)) l (𝓝 0) := by
  let A i u := (u, (ode D (g i)).flow s (y i) u)
  let B i u := (u, (ode D (h i)).flow s (z i) u)
  have limB {u} (hu : u ∈ uIcc s t) :=
    tendsto_snd.prodMk_nhds (hf.limit hh ch (hf.uIcc_life lt hu) cz).1
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ᶠ z in l ×ˢ 𝓝ˢ (uIcc s t),
      ‖g z.1 (A z.1 z.2) - g z.1 (B z.1 z.2)‖ ≤ K * ‖A z.1 z.2 - B z.1 z.2‖ := by
    refine isCompact_uIcc.exists_uniform_bound
      (fun _ _ le _ hz => hz.trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))) ?_
    intro u hu
    have lives := hf.uIcc_life lt hu
    obtain ⟨R, pos, ev⟩ := (cg _ (hf.finish lives)).approximatesLinear one_pos
    let L := fderiv ℝ f (u, (ode D f).flow s x u)
    have hood := closedBall_mem_nhds (u, (ode D f).flow s x u) pos
    refine ⟨1 + ‖L‖, ?_⟩
    filter_upwards [tendsto_fst.eventually ev, limB hu hood,
      tendsto_snd.prodMk_nhds (hf.limit hg cg lives cy).1 hood] with z hz hb ha
    rw [add_mul]
    exact (norm_le_norm_sub_add ..).trans (add_le_add (hz _ hb _ ha) (L.le_opNorm _))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_order.mpr ⟨fun _ hn =>
    Eventually.of_forall fun _ => hn.trans_le (norm_nonneg _), fun r hr => ?_⟩)
  have cont : Continuous fun ε => gronwallBound ε K ε |t - s| := by
    unfold gronwallBound; split <;> fun_prop
  obtain ⟨ε, hε, hlt⟩ := ((show ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε from self_mem_nhdsWithin).and
    (cont.continuousWithinAt.tendsto.eventually
      (eventually_lt_nhds (b := r) (by rwa [gronwallBound_ε0_δ0])))).exists
  have err : ∀ᶠ i in l, ∀ u ∈ uIcc s t, ‖b i • (g i (B i u) - h i (B i u))‖ ≤ ε :=
    isCompact_uIcc.eventually_all fun u hu => ((hsec _ (hf.finish (hf.uIcc_life lt hu))).comp
      (tendsto_fst.prodMk (limB hu))).norm.eventually (eventually_le_nhds (by rwa [norm_zero]))
  have k : Tendsto (fun i => (i, t)) l (l ×ˢ 𝓝 t) := tendsto_id.prodMk tendsto_const_nhds
  filter_upwards [hg, hh, k.eventually (hf.limit hg cg lt cy).2, k.eventually (hf.limit hh ch lt cz).2,
    hK.all_of_nhdsSet, err, init.norm.eventually (eventually_le_nhds (by rwa [norm_zero]))]
    with i good good' lives lives' lip err ini
  exact (norm_le_gronwall
    (f := fun u => b i • ((ode D (g i)).flow s (y i) u - (ode D (h i)).flow s (z i) u))
    (f' := fun u => b i • (g i (A i u) - h i (B i u)))
    (fun u hu => (((good.sol_segment lives u hu).2.sub
      (good'.sol_segment lives' u hu).2).const_smul _))
    (by simpa [flow_self] using ini) (fun u hu => by
      rw [← sub_add_sub_cancel (g i (A i u)) (g i (B i u)), smul_add]
      refine (norm_add_le ..).trans (add_le_add ?_ (err _ hu))
      rw [norm_smul, norm_smul, mul_left_comm K]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      simpa only [A, B, Prod.mk_sub_mk, Prod.norm_def, sub_self, norm_zero, max_eq_right (norm_nonneg _)]
        using lip _ hu)).trans_lt hlt

end Evolution.Good

/-! ## The spray, augmented with an axis -/
private lemma post
    {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E × F → G} {x y : ι → E} {a : E} {z : ι → F} {c : F}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 a)) (hz : Tendsto z l (𝓝 c))
    (hs : Tendsto (fun i => b i • (x i - y i)) l (𝓝 0))
    (hf : ContDiffAt ℝ 1 f (a, c)) :
    Tendsto (fun i => b i • (f (x i, z i) - f (y i, z i))) l (𝓝 0) := by
  rw [← map_zero (fderiv ℝ f (a, c))]
  refine hf.tendsCAt.tendsto_smul_sub (hy.prodMk_nhds hz) (hx.prodMk_nhds hz)
    (hs.prodMk_nhds ?_)
  change Tendsto (fun i => b i • (z i - z i)) l (𝓝 0)
  simp only [sub_self, smul_zero]
  exact tendsto_const_nhds

namespace Lor
open Coord

local notation "Vec" => V 4
local notation "Met" => Mat 4 4
local notation "First" => (Met × (Vec →L[ℝ] Met))
local notation "State" => Vec × Vec × Vec

def firstData (g : Vec → Met) (x : Vec) : First := (g x, fderiv ℝ g x)

def christFirst (p : First) :=
  christAlg (p.1, fun i => p.2 (Pi.single i 1))

def sprayFirst (z : First × Vec × Vec) : State :=
  (z.2.1, -applyAlg (christFirst z.1, z.2.1, z.2.1),
    -applyAlg (christFirst z.1, z.2.1, z.2.2))

lemma cd_sprayFirst {z} (hd : z.1.1.det ≠ 0) : ContDiffAt ℝ 1 sprayFirst z := by
  have a : ContDiffAt ℝ 1 (fun z => christFirst z.1) z :=
    (contDiffAt_christAlg hd).comp _ (contDiffAt_id.fst.fst.prodMk
      (contDiffAt_pi.mpr fun i => contDiffAt_id.fst.snd.clm_apply contDiffAt_const))
  have v := (contDiffAt_id (𝕜 := ℝ) (n := 1) (x := z)).snd
  exact v.fst.prodMk (((contDiff_applyAlg.contDiffAt.comp _ (a.prodMk (v.fst.prodMk v.fst))).neg).prodMk
    ((contDiff_applyAlg.contDiffAt.comp _ (a.prodMk v)).neg))

def axisSpray (g : Vec → Met) (z : ℝ × State) : State :=
  sprayFirst (firstData g z.2.1, z.2.2)

section

variable {f : Vec → Met} {g h : ι → Vec → Met} {x : Vec}

lemma tends_first (hg : TendsCAt ∞ l g f x) :
    TendsCAt 1 l (fun i => firstData (g i)) (firstData f) x :=
  (hg.of_le (by decide)).prodMk (hg.fderiv_right (by decide))

lemma secant_first (hg : TendsCAt ∞ l g f x) (hh : TendsCAt ∞ l h f x)
    (hs : TendsCAt 1 l (fun i => b i • (g i - h i)) 0 x) :
    Tendsto (fun z => b z.1 • (firstData (g z.1) z.2 - firstData (h z.1) z.2))
      (l ×ˢ 𝓝 x) (𝓝 0) := by
  refine hs.tendsto.prodMk_nhds ?_
  have d := (hs.fderiv_right (m := 0) (by simp)).tendsto
  rw [fderiv_zero] at d
  refine d.congr' ?_
  filter_upwards [hg.eventually_differentiableAt (by decide),
    hh.eventually_differentiableAt (by decide)] with z g' h'
  rw [fderiv_const_smul (g'.sub h'), fderiv_sub g' h']
  rfl

lemma tends_axisSpray {z : ℝ × State} (hg : TendsCAt ∞ l g f z.2.1) (hd : (f z.2.1).det ≠ 0) :
    TendsCAt 1 l (fun i => axisSpray (g i)) (axisSpray f) z :=
  ((tendsCAt_snd.fst.andThen (tends_first hg)).prodMk tendsCAt_snd.snd).post (cd_sprayFirst hd)

lemma secant_axisSpray {z : ℝ × State}
    (hg : TendsCAt ∞ l g f z.2.1) (hh : TendsCAt ∞ l h f z.2.1)
    (hd : (f z.2.1).det ≠ 0) (hs : TendsCAt 1 l (fun i => b i • (g i - h i)) 0 z.2.1) :
    Tendsto (fun p => b p.1 • (axisSpray (g p.1) p.2 - axisSpray (h p.1) p.2))
      (l ×ˢ 𝓝 z) (𝓝 0) := by
  have k : Tendsto (fun p => (p.1, p.2.2.1)) (l ×ˢ 𝓝 z) (l ×ˢ 𝓝 z.2.1) :=
    tendsto_fst.prodMk tendsto_snd.snd_nhds.fst_nhds
  have m : Tendsto (fun p => p.2.2.2) (l ×ˢ 𝓝 z) (𝓝 z.2.2) :=
    tendsto_snd.snd_nhds.snd_nhds
  have sec := (secant_first (b := b) hg hh hs).comp k
  have d := post (f := sprayFirst) (l := l ×ˢ 𝓝 z) (b := fun p => b p.1)
    ((tends_first hg).tendsto.comp k) ((tends_first hh).tendsto.comp k) m sec (cd_sprayFirst hd)
  exact d

end

variable {f : Lor (flat 4)} {U : Set Vec} {p : Tangent (flat 4)} {t : ℝ}

def axisOde (f : Lor (flat 4)) (U : Set Vec) : Evolution (State) :=
  ode {z | z.2.1 ∈ U} (axisSpray f.mat)

lemma Regular.axis_good (hf : f.Regular ∞ U) : (axisOde f U).Good := by
  refine ode_good_of_contDiffOn (hf.isOpen.preimage (continuous_snd.fst)) (fun z hz => ?_)
  have h := Mfd.isMetricAt_flat_iff.mp (hf.isMetricAt hz)
  exact (tends_axisSpray (l := (⊥ : Filter Unit)) h.contDiffAt.tendsCAt h.det_ne).contDiffAt.contDiffWithinAt

@[expose] public def axisState (f : Lor (flat 4)) (U : Set Vec) (p : Tangent (flat 4)) (a : Vec)
    (t : ℝ) : State :=
  (f.pos U p t, (f.flow U p t).vec, f.haul U p t *ᵥ a)

public abbrev stateTangent (x : State) : Tangent (flat 4) := ⟨x.1, x.2.1⟩

public abbrev stepAxis (f : Lor (flat 4)) (U : Set Vec) (x : State) (t : ℝ) : State :=
  f.axisState U (stateTangent x) x.2.2 t

variable [GeoAPI] [ConnectAPI] [ParallelAPI]
variable (hf : f.Regular ∞ U) (a : Vec)
include hf

lemma Lives.axis (ht : f.Lives U p t) :
    (axisOde f U).Lives 0 (p.base, p.vec, a) t ∧
    (axisOde f U).flow 0 (p.base, p.vec, a) t = axisState f U p a t := by
  rw [← show axisState f U p a 0 = (p.base, p.vec, a) by
    rw [axisState, pos, flow_zero, hf.haul_zero ht.base_mem, Matrix.one_mulVec]]
  have sol : (axisOde f U).Sol (axisState f U p a) (f.life U p) := by
    intro s hs
    have hood := (hf.two.isOpen_life p).mem_nhds hs
    obtain ⟨dx, dv⟩ := ConnectAPI.hasCov_flat_iff.mp (hf.two.geoOn_flow p s hs)
    obtain ⟨u, h⟩ := hf.parallel_haul ht.base_mem a s hs
    obtain ⟨du, da⟩ := ConnectAPI.hasCov_flat_iff.mp h
    obtain rfl := (du.hasDerivAt hood).unique (dx.hasDerivAt hood)
    rw [zero_sub] at dv da
    exact ⟨mapsTo_pos hs, dx.prodMk (dv.prodMk da)⟩
  have conn := (f.life_ordConnected U p).isPreconnected
  exact ⟨hf.axis_good.lives_of_sol conn sol ht.zero ht,
         hf.axis_good.eq_of_sol conn sol ht.zero ht⟩

omit [GeoAPI] [ParallelAPI] hf in
lemma of_axis (ht : (axisOde f U).Lives 0 (p.base, p.vec, a) t) : f.Lives U p t := by
  obtain ⟨γ, h, init, _⟩ := ht.exists_sol
  refine lives_iff.mpr ⟨fun s => ⟨(γ s).1, (γ s).2.1⟩, fun s hs => ?_,
    fun _ hs => (h _ hs).1, by dsimp; rw [init]⟩
  exact ConnectAPI.hasCov_flat_iff.mpr ⟨(h s hs).2.fst, by rw [zero_sub]; exact (h s hs).2.snd.fst⟩

variable {g h : ι → Lor (flat 4)}
  (hg : ∀ᶠ i in l, (g i).Regular ∞ U) (hh : ∀ᶠ i in l, (h i).Regular ∞ U)
  (cg : TendsCOn ∞ l (fun i => (g i).mat) f.mat U)
  (ch : TendsCOn ∞ l (fun i => (h i).mat) f.mat U)
include hg cg

variable {x : State} {y z : ι → State}

lemma Lives.tendsto_axis (ht : f.Lives U (stateTangent x) t) (cy : Tendsto y l (𝓝 x)) :
    Tendsto (fun z => (g z.1).stepAxis U (y z.1) z.2) (l ×ˢ 𝓝 t) (𝓝 (f.stepAxis U x t)) ∧
    (∀ᶠ z in l ×ˢ 𝓝 t, (g z.1).Lives U (stateTangent (y z.1)) z.2) := by
  unfold stepAxis
  obtain ⟨lt, e⟩ := ht.axis hf x.2.2
  obtain ⟨lim, ev⟩ := hf.axis_good.limit (hg.mono fun _ hi => hi.axis_good)
    (fun _ hz => tends_axisSpray (cg _ hz) (hf.good _ hz).det_ne) lt cy
  have lives := ev.mono fun z => of_axis (p := stateTangent (y z.1)) (y z.1).2.2
  rw [← e]
  exact ⟨lim.congr' (((tendsto_fst.eventually hg).and lives).mono
    fun z hz => (hz.2.axis hz.1 (y z.1).2.2).2), lives⟩

include hh ch

lemma Lives.secant_axis (ht : f.Lives U (stateTangent x) t)
    (cy : Tendsto y l (𝓝 x)) (cz : Tendsto z l (𝓝 x))
    (init : Tendsto (fun i => b i • (y i - z i)) l (𝓝 0))
    (hsec : TendsCOn 1 l (fun i => b i • ((g i).mat - (h i).mat)) 0 U) :
    Tendsto (fun i => b i • ((g i).stepAxis U (y i) t - (h i).stepAxis U (z i) t)) l (𝓝 0) := by
  refine (hf.axis_good.secant (b := b) (hg.mono fun _ hi => hi.axis_good)
    (hh.mono fun _ hi => hi.axis_good)
    (fun _ hz => tends_axisSpray (cg _ hz) (hf.good _ hz).det_ne)
    (fun _ hz => tends_axisSpray (ch _ hz) (hf.good _ hz).det_ne)
    (ht.axis hf x.2.2).1 cy cz init
    (fun z hz => secant_axisSpray (b := b) (z := z)
      (g := fun i => (g i).mat) (h := fun i => (h i).mat) (cg _ hz) (ch _ hz)
      (hf.good _ hz).det_ne (hsec _ hz))).congr' ?_
  have k : Tendsto (fun i => (i, t)) l (l ×ˢ 𝓝 t) := tendsto_id.prodMk tendsto_const_nhds
  filter_upwards [hg, hh, k.eventually (ht.tendsto_axis hf hg cg cy).2,
    k.eventually (ht.tendsto_axis hf hh ch cz).2] with i gi hi lt lt'
  rw [stepAxis, stepAxis, ← (lt.axis gi _).2, ← (lt'.axis hi _).2]; rfl
end Lor

/-! ## Piloting -/

@[expose] public section

namespace Future
open Lor Future.Zone

variable {S : Scene} {R : TrialSet}

lemma Tile.slab {t : Tile R S} : t.chamber ⊆ PDE.slab (window t.s.τ) :=
  t.chamber_sub.trans patch_subset_slab

lemma Tile.det {t : Tile R S} {v} (hv : v ∈ t.s.U) {x} (hx : x ∈ t.chamber) :
    (t.s.g v x).det ≠ 0 :=
  ((t.s.run hv).einstein.good _ (patch_subset_box (by norm_num) (t.chamber_sub hx))).det_ne

lemma Tile.tends {t : Tile R S} {v} (hv : v ∈ t.s.U) :
    TendsCOn ∞ (𝓝 v) (fun w => (t.s.localG w).mat) (t.s.localG v).mat t.chamber :=
  fun _ hx => tendsCAt_fixed.smul (t.s.tends hv _ (slab hx))

namespace Tile

abbrev RunsTo (t : Tile R S) (s : ℝ) (z : t.s.E × JPhase) : Prop :=
  (t.s.localG z.1).Lives t.chamber (stateTangent z.2) s

def step (t : Tile R S) (s : ℝ) (z : t.s.E × JPhase) : JPhase :=
  (t.s.localG z.1).stepAxis t.chamber z.2 s

variable [GeoAPI] [ConnectAPI] [ParallelAPI]
  {t : Tile R S} {s : ℝ} {z : t.s.E × JPhase} {u w : ι → t.s.E × JPhase}

lemma tends_step (hz : z.1 ∈ t.s.U) (hl : t.RunsTo s z) (cu : Tendsto u l (𝓝 z)) :
    Tendsto (fun x => t.step x.2 (u x.1)) (l ×ˢ 𝓝 s) (𝓝 (t.step s z)) ∧
    (∀ᶠ x in l ×ˢ 𝓝 s, t.RunsTo x.2 (u x.1)) :=
  Lives.tendsto_axis (t.pilot_regular hz)
    (cu.fst_nhds.eventually ((t.s.open_U.eventually_mem hz).mono fun _ => t.pilot_regular))
    ((tends hz).reindex cu.fst_nhds) hl cu.snd_nhds

lemma secant_step (hz : z.1 ∈ t.s.U) (hl : t.RunsTo s z)
    (cu : Tendsto u l (𝓝 z)) (cw : Tendsto w l (𝓝 z))
    (init : Tendsto (fun i => b i • ((u i).2 - (w i).2)) l (𝓝 0))
    (sec : TendsCOn 1 l (fun i => b i • (t.s.g (u i).1 - t.s.g (w i).1))
      0 (PDE.slab (window t.s.τ))) :
    Tendsto (fun i => b i • (t.step s (u i) - t.step s (w i))) l (𝓝 0) := by
  have ev := (t.s.open_U.eventually_mem hz).mono fun _ => t.pilot_regular
  refine Lives.secant_axis (t.pilot_regular hz) (cu.fst_nhds.eventually ev)
    (cw.fst_nhds.eventually ev) ((tends hz).reindex cu.fst_nhds) ((tends hz).reindex cw.fst_nhds)
    hl cu.snd_nhds cw.snd_nhds init (fun x hx => ?_)
  change TendsCAt 1 l (fun i => b i •
    ((t.s.r ^ 2) • t.s.g (u i).1 - (t.s.r ^ 2) • t.s.g (w i).1)) 0 x
  simp only [← smul_sub, smul_comm (b _) (t.s.r ^ 2)]
  simpa only [Pi.zero_apply, smul_zero] using!
    (tendsCAt_fixed (c := t.s.r ^ 2)).smul (sec x (slab hx))

end Tile

namespace Tile.Ticket

variable {t : Tile R S} (k : t.Ticket)

def event (s : ℝ) (v : t.s.E) : V 4 :=
  (t.s.localG v).pos t.chamber k.port s

def dep (s : ℝ) (v : t.s.E) := depth (k.event s v)

/-- Frame phase for prescription, viewed as a function of control v. -/
def atPhase (a : Mat 4 4) (s : ℝ) (v : t.s.E) : Jet.Phase :=
  (k.event s v, (t.s.localG v).haul t.chamber k.port s * (k.stamp * a))

def row (a : Mat 4 4) (s : ℝ) (m : ℕ) (v : t.s.E) :=
  coordJet m (t.s.r ^ 2) (t.s.g v) (k.atPhase a s v)

variable {v : t.s.E} {s δ : ℝ}

lemma Stay.dep_pos {k : t.Ticket} (st : k.Stay v δ) (hs : s ∈ Ioc 0 δ) : 0 < k.dep s v := by
  have e := st.mono (left_mem_Icc.mpr (hs.1.le.trans hs.2)) (Ioc_subset_Icc_self hs) hs.1
  rw [Function.comp_apply, pos, flow_zero, k.depth_zero] at e
  exact e

/-- A successful post-side pilot reading. -/
structure Hit (s : ℝ) (v : t.s.E) : Prop where
  small : v ∈ t.s.U
  lives : (t.s.localG v).Lives t.chamber k.port s
  pos : 0 < k.dep s v

lemma Stay.hit {k : t.Ticket} (st : k.Stay v δ) (hv : v ∈ t.s.U)
    (hs : s ∈ Ioc 0 δ) : k.Hit s v :=
  ⟨hv, st.lives s (Ioc_subset_Icc_self hs), st.dep_pos hs⟩

variable [GeoAPI] [ConnectAPI] [ParallelAPI]

lemma tends {v} (hv : v ∈ t.s.U) (hl : (t.s.localG v).Lives t.chamber k.port s) (a) :
    Tendsto (fun z => (t.s.localG z.1).axisState t.chamber k.port a z.2)
      (𝓝 v ×ˢ 𝓝 s) (𝓝 ((t.s.localG v).axisState t.chamber k.port a s)) ∧
    (∀ᶠ z in 𝓝 v ×ˢ 𝓝 s, (t.s.localG z.1).Lives t.chamber k.port z.2) := by
  have h := tends_step (z := (v, k.port.base, k.port.vec, a)) hv hl
    (tendsto_id.prodMk_nhds tendsto_const_nhds)
  exact h

private lemma stay_eventually (hv : v ∈ t.s.U) :
    ∀ᶠ z in 𝓝 (0 : ℝ) ×ˢ 𝓝 v, k.Stay z.2 z.1 := by
  obtain ⟨lim, lives⟩ := k.tends hv ((t.pilot_regular hv).two.lives_zero k.port_mem) 0
  have fw := (continuous_depth.tendsto _).comp lim.snd_nhds.fst_nhds
  rw [axisState, flow_zero] at fw
  obtain ⟨_, hw, _, hi, lift⟩ := eventually_prod_iff.mp
    (lives.and (fw.eventually (eventually_gt_nhds k.port_forward)))
  obtain ⟨l, r, ⟨l0, r0⟩, sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hi
  filter_upwards [tendsto_snd.eventually hw, tendsto_snd.eventually (t.s.open_U.eventually_mem hv),
    tendsto_fst.eventually (eventually_lt_nhds r0)] with z hz hu hr
  have all s (hs : s ∈ Icc 0 z.1) := lift hz (sub ⟨l0.trans_le hs.1, hs.2.trans_lt hr⟩)
  let f := t.s.localG z.2
  have d s (hs : s ∈ Icc 0 z.1) : HasDerivAt (depth ∘ f.pos t.chamber k.port)
      (depth (f.flow t.chamber k.port s).vec) s := by
    have e := hasDerivAt_pi.mp (hasVelAt_flat_iff.mp
      ((all s hs).1.hasVelAt_pos (t.pilot_regular hu).two))
    exact (e 0).add (e 1)
  exact ⟨fun s hs => (all s hs).1, strictMonoOn_of_deriv_pos (convex_Icc ..)
    (fun s hs => (d s hs).continuousAt.continuousWithinAt) (fun s hs => by
      rw [(d s (interior_subset hs)).deriv]
      exact (all s (interior_subset hs)).2)⟩

theorem stay (hv : v ∈ t.s.U) :
    ∃ δ > 0, ∀ᶠ w in 𝓝 v, w ∈ t.s.U ∧ k.Stay w δ := by
  obtain ⟨δ, pos, d⟩ := ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and
    ((k.stay_eventually hv).curry.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨δ, pos, (t.s.open_U.eventually_mem hv).and d⟩

theorem stay_compact {K : Set t.s.E} (hc : IsCompact K) (sub : K ⊆ t.s.U) :
    ∃ δ > 0, ∀ v ∈ K, k.Stay v δ :=
  ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and
    ((hc.eventually_all (p := fun δ v => k.Stay v δ) (fun _ hv => k.stay_eventually (sub hv))).filter_mono
      nhdsWithin_le_nhds)).exists

namespace Hit
variable {k} (h : k.Hit s v)
include h

omit [GeoAPI] [ConnectAPI] [ParallelAPI] in
lemma event_mem : k.event s v ∈ t.chamber := h.lives.pos_mem

lemma tetrad {a} (ha : Tetrad S.g k.p a) :
    Tetrad (t.s.localG v) ((t.s.localG v).flow t.chamber k.port s) (k.atPhase a s v).2 :=
  h.lives.tetrad (t.pilot_regular h.small) (k.tetrad h.small ha)

lemma limit (a) :
    ContinuousAt (fun w => (t.s.localG w).axisState t.chamber k.port a s) v :=
  let g := (k.tends h.small h.lives a).1.comp (tendsto_id.prodMk tendsto_const_nhds)
  g

lemma continuous_dep : ContinuousAt (k.dep s) v :=
  continuous_depth.continuousAt.comp (h.limit 0).fst

lemma continuous_wave (a) :
    ContinuousAt (fun w => (t.s.localG w).wave t.chamber k.port a s) v := by
  refine tendsto_pi_nhds.mpr fun n => ?_
  simp only [wave, fingerprint, Mfd.J_flat]
  have hj := tendsCAt_J (n := n) (p := (t.s.localG v).axisState t.chamber k.port a s)
    (Tile.tends h.small _ h.event_mem) ((t.pilot_regular h.small).good _ h.event_mem).det_ne
  exact tendsto_pi_nhds.mp (hj.tendsto_apply (h.limit a)) _

lemma continuous_phase (a) : ContinuousAt (k.atPhase a s) v :=
  (h.limit 0).fst.prodMk (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    tendsto_pi_nhds.mp (h.limit ((k.stamp * a).col j)).snd.snd i)

lemma continuous_row [JetAPI] (a m) : ContinuousAt (k.row a s m) v :=
  (JetAPI.smooth t.s.square_pos (q := k.atPhase a s v) (Tile.det h.small h.event_mem)
    (t.s.tends h.small _ (Tile.slab h.event_mem))).tendsto_apply (h.continuous_phase a)

variable {u w : ι → t.s.E}
  (cu : Tendsto u l (𝓝 v)) (cw : Tendsto w l (𝓝 v))
  (sec : TendsCOn 1 l (fun i => b i • (t.s.g (u i) - t.s.g (w i))) 0 (PDE.slab (window t.s.τ)))
include cu cw sec

lemma secant_phase (a) :
    Tendsto (fun i => b i • (k.atPhase a s (u i) - k.atPhase a s (w i))) l (𝓝 0) := by
  have axis (z) := secant_step (b := b) (z := (v, k.port.base, k.port.vec, z)) h.small h.lives
    (cu.prodMk_nhds tendsto_const_nhds) (cw.prodMk_nhds tendsto_const_nhds)
    (by simp only [sub_self, smul_zero]; exact tendsto_const_nhds) sec
  exact (axis 0).fst_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    tendsto_pi_nhds.mp (axis ((k.stamp * a).col j)).snd_nhds.snd_nhds i)

end Hit

/-! ## Triangular dependence

Times with smaller depth than b are not affected by a control change
raised to b (near the original metric).
-/

variable [JetAPI]

private lemma agree_observe {M : Mfd 4} {f g : Lor M} {U W : Set M}
    (hf : f.Regular ∞ U) (hg : g.Regular ∞ U)
    (ho : IsOpen W) (sub : W ⊆ U) (he : EqOn g.cone f.cone W)
    {p : Tangent M} (hl : f.Lives U p s)
    (st : MapsTo (f.pos U p) (uIcc 0 s) W) (a m) :
    observe m ⟨M, g, U⟩ p a s = observe m ⟨M, f, U⟩ p a s := by
  have r := hf.mono ho sub
  have lt := hl.restrict hf.two st
  have eg := (r.inc he sub).observe_map r hg lt a m
  have ef := (r.inc (fun _ _ => rfl) sub).observe_map r hf lt a m
  simpa only [tangent_id, jac_id, Matrix.one_mul] using eg.trans ef.symm

/-- A duration where nearby pilots have the required stay (in particular
the pilot of the original spacetime). -/
def RangeOk (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ᶠ v in 𝓝 (0 : t.s.E), v ∈ t.s.U ∧ k.Stay v δ

omit [JetAPI] in
lemma exists_range : ∃ δ, k.RangeOk δ := k.stay t.s.zero_mem

omit [GeoAPI] [ConnectAPI] [ParallelAPI] [JetAPI] in
lemma RangeOk.center {k : t.Ticket} (r : k.RangeOk δ) (hs : s ∈ Ioc 0 δ) : k.Hit s 0 :=
  r.2.self_of_nhds.2.hit t.s.zero_mem hs

lemma triangular (r : k.RangeOk δ) (hs : s ∈ Ioc 0 δ)
    {c : ℝ} (hc : k.dep s 0 < c) (hc' : c ≤ 1 / 8) :
    ∀ᶠ z : t.s.E × t.s.E in 𝓝 (0, 0),
      z.2.val - z.1.val ∈ raised c → ∀ u ∈ Icc 0 s, ∀ a m,
        k.row a u m z.2 = k.row a u m z.1 := by
  obtain ⟨d, hd, hdc⟩ := exists_between hc
  have hit := r.center hs
  have tilt := t.ready.tilted hdc ⟨(hit.pos.trans hc).le, hc'⟩
  filter_upwards [tilt, continuousAt_snd.tendsto.eventually r.2,
    continuousAt_fst.tendsto.eventually (r.2.and
      (hit.continuous_dep.tendsto.eventually (eventually_lt_nhds hd)))]
    with z eq hz hy changeOk u hu a m
  have openW := t.chamber_open.inter (isOpen_lt continuous_depth (continuous_const (y := d)))
  have st := hy.1.2
  refine agree_observe (t.pilot_regular hy.1.1) (t.pilot_regular hz.1)
    openW inter_subset_left ?_ (st.lives _ ⟨hu.1, hu.2.trans hs.2⟩) ?_ (k.stamp * a) m
  · intro x hx
    have e := eq (by simpa only [neg_sub] using (raised c).neg_mem changeOk) x (t.chamber_sub hx.1) hx.2.le
    exact congrArg (fun g => (Cone.ofSlice g).scale (t.s.r ^ 2)) e.symm
  intro x hx
  rw [uIcc_of_le hu.1] at hx
  have le := hx.2.trans hu.2
  have h : x ∈ Icc 0 δ := ⟨hx.1, le.trans hs.2⟩
  exact ⟨(st.lives x h).pos_mem, (st.mono.monotoneOn h (Ioc_subset_Icc_self hs) le).trans_lt hy.2⟩
end Tile.Ticket
end Future
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
