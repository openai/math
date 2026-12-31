module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.ChargingGeometry.Dynamics
public import OAI.Analysis.AsymptoticField.Flow.Regularity
import Mathlib.Analysis.Calculus.Deriv.Prod
import OAI.Analysis.AsymptoticField.Flow.Chart
import OAI.Analysis.AsymptoticField.Implicit
import OAI.Analysis.AsymptoticField.Proper


open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

public noncomputable section
namespace HarmonicTransfer.ChargingGeometry

open Analysis.AsymptoticField MovingLoop Function Set Filter
open scoped Topology

variable [Scale]

abbrev State := 𝓡 × 𝓡

section
variable [MovingLoop]

/-- Geodesic vector field. -/
@[expose] def field (t : 𝓡) (z : State) : State :=
  (z.2 / g (t, z.1), -m (t, z.1) * z.2)

/-- Geodesic shooting (y, V) ↦ (x, P), starting at time one. -/
class Pilot where
  shoot : 𝓡 → State → State
  bounded : ∃ G, Ceiling G
  seed (z) : shoot 1 z = z
  traj (z) : CTraj field (fun t => shoot t z) span
  reg : RegularOn (uncurry shoot) (span ×ˢ univ)
  shift (z) {t} : t ∈ span → shoot t (z + (1, 0)) = shoot t z + (1, 0)

export Pilot (shoot)

variable {s t : 𝓡} {I : Set 𝓡} {z δ : 𝓡 → State}

private lemma path_of_traj (p : CTraj field z I) :
    Path I (fun t => (z t).1) (fun t => (z t).2) where
  x_ni := p.ni.fst
  P_ni := p.ni.snd
  vel t ht := (p.deriv t ht).fst
  acc t ht := (p.deriv t ht).snd

/-! ## Jacobi fields -/

structure Variation (I : Set 𝓡) (x X Y : 𝓡 → 𝓡) : Prop where
  Xni : NearlyInternalOn X I
  Yni : NearlyInternalOn Y I
  deriv : ∀ t ∈ I, HasDerivWithinAt X (Y t) I t ∧ HasDerivWithinAt Y (jacobi (t, x t) * X t) I t

namespace Variation

variable {x X Y : 𝓡 → 𝓡}

lemma near (v : Variation I x X Y) : NearVariation I x X Y where
  X_ni := v.Xni
  Y_ni := v.Yni
  deriv t ht := ⟨_, _, (v.deriv t ht).1, (v.deriv t ht).2, Or.inr ⟨rfl, rfl⟩⟩

lemma det (v : Variation I x X Y) {U V} (w : Variation I x U V) (h : uIcc s t ⊆ I) :
    X t * V t - Y t * U t = X s * V s - Y s * U s := by
  apply (((v.Xni.mul w.Yni).sub (v.Yni.mul w.Xni)).mono h).eq_of_deriv_zero
  intro r hr
  obtain ⟨dx, dy⟩ := v.deriv r (h hr)
  obtain ⟨du, dv⟩ := w.deriv r (h hr)
  refine (((dx.mul dv).sub (dy.mul du)).mono h).congr_deriv ?_
  ring

end Variation

/-- Separation variables `jacX` (signed length), `jacY` (its rate of
change) for a linearized solution δ along trajectory z. -/
abbrev jacX (z δ : 𝓡 → State) (t) := g (t, (z t).1) * (δ t).1
abbrev jacY (z δ : 𝓡 → State) (t) := (δ t).2 + m (t, (z t).1) * jacX z δ t

private lemma field_smooth : RegularOn (uncurry field) (I ×ˢ univ) := by
  have points : RegularOn (fun q : 𝓡 × State => (q.1, q.2.1)) (I ×ˢ univ) := by fun_prop
  exact (RegularOn.id.snd.snd.div (regular_g.after points) (fun _ _ => (g_pos _).ne')).prod
    ((regular_m.after points).neg.mul RegularOn.id.snd.snd)

private lemma d_field (t : 𝓡) (z d : State) :
    fderiv 𝓡 (field t) z d =
      ((d.2 * g (t, z.1) - z.2 * (d.1 * dx g (t, z.1))) / g (t, z.1) ^ 2,
        -(d.1 * dx m (t, z.1)) * z.2 + -m (t, z.1) * d.2) := by
  rw [← dirDerivWithin_univ]
  change dirDerivWithin _ _ (fun z : State => (z.2 / cdVia g (t, z.1), -cdVia m (t, z.1) * z.2)) _ = _
  chain_cd
  · exact regular_g.atPoint
  · exact (g_pos _).ne'
  · exact regular_m.atPoint
  · simp only [dirDerivWithin_plane _ _ 0 d.1, zero_mul, zero_add, smul_eq_mul, cdVia]

/-- Key cancellation in the Jacobi equation for the variation:
no large-speed term on the RHS. -/
private lemma variation (p : CTraj field z I) (q : CTraj (clin field z) δ I) :
    Variation I (fun t => (z t).1) (jacX z δ) (jacY z δ) := by
  have len := (regular_g.ni.after (NearlyInternalOn.id.prod p.ni.fst)).mul q.ni.fst
  refine ⟨len, q.ni.snd.add ((regular_m.ni.after (NearlyInternalOn.id.prod p.ni.fst)).mul len), ?_⟩
  intro t ht
  have dx := (path_of_traj p).vel t ht
  have d := q.deriv t ht
  rw [clin, d_field] at d
  have hn := (g_pos (t, (z t).1)).ne'
  have dl : HasDerivWithinAt (jacX z δ) (jacY z δ t) I t := by
    refine ((deriv_metric dx).mul d.fst).congr_deriv ?_
    dsimp [jacY, jacX, strain, metric]
    field_simp
    ring
  refine ⟨dl, (HasDerivWithinAt.add d.snd ((deriv_path regular_m.atPoint dx).mul dl)).congr_deriv ?_⟩
  dsimp [jacY, jacX, jacobi, dt, smul_eq_mul]
  field_simp
  ring

/-! ## Constructing the pilot -/

section

private lemma cost {G : ℝ} (h : Ceiling G) (t) :
    ‖δ t‖ ≤ ‖(jacX z δ t, jacY z δ t)‖ ∧
    ‖(jacX z δ t, jacY z δ t)‖ ≤ G * ‖δ t‖ := by
  unfold jacY jacX
  rw [Prod.norm_def (δ t)]
  constructor <;> trop [one_le_g (t, (z t).1), (jet_m (t, (z t).1)).norm, h (t, (z t).1)]

/-- Convert variation stability in separation variables back
into stability of the linearized ODE in state variables. -/
private lemma linearized [Stability] {a b : 𝓡}
    (ha : a ∈ span) (hb : b ∈ span)
    (q : CTraj field z (uIcc a b)) {G} (h : Ceiling G) :
    LinStable (clin field z) a b (G ^ 5) where
  nonneg := pow_nonneg h.nonneg _
  ni := (RegOn.toNIDiff field_smooth isOpen_univ).clin_ni q.ni
  linear _ _ := ⟨_, rfl⟩
  bound s hs t ht δ w := by
    have sub := span_sub ha hb
    have ht' := uIcc_subset_uIcc_right hs ht
    have p := q.mono (uIcc_subset_uIcc hs ht')
    have e := jacobi_bound h (sub hs) (sub ht') (path_of_traj p).near (variation p w).near
    trop [e, (cost (z := z) (δ := δ) h t).1, (cost (z := z) (δ := δ) h s).2, h.one]

variable [Selected] [Timed] [Stability]

private lemma stable {G} (h : Ceiling G)
    (hs : s ∈ span) (ht : t ∈ span) (z) : StableFlow field s t z := by
  have b (u) (hu : u ∈ uIcc s t) y
      (p : CTraj field y (uIcc s u)) (e : y s = z) :
      ‖y u‖ ≤ G * max 1 ‖z‖ := by
    rw [← e]
    obtain ⟨a, b⟩ := (path_of_traj p).bound hs (span_sub hs ht hu) h
    rw [Prod.norm_def (y u)]
    trop [a, b, h.one]
  obtain ⟨y, p, e⟩ := NearlyInternalOn.exists_traj_of_bound field_smooth.ni b
  exact ⟨y, p, e, _, linearized hs ht p h⟩

lemma hasPilot {G} (c : Ceiling G) : Nonempty Pilot := by
  let F := cflow field 1
  have good (z) := (stable c span_end (show start ∈ span from ⟨le_rfl, span_end.1⟩) z).good
    field_smooth
  have sp : uIcc 1 start = span := uIcc_of_ge span_end.1
  have seed (z) : F 1 z = z := cflow_self
  refine ⟨⟨F, ⟨G, c⟩, seed, fun z => sp ▸ (good z).traj, ?_, ?_⟩⟩
  · exact (RegOn.cflow_of_stable field_smooth ordConnected_Icc
      (fun _ h _ k => stable c h k)).holdLeft span_end
  · -- Periodicity by ODE uniqueness.
    intro z t ht
    let d : State := (1, 0)
    have e (s) (w : State) : field s (w + d) = field s w := by
      have m : (s, (w + d).1) = (s, w.1) + (0, 1) := by simp [d]
      rw [field, field, m, period_g, period_m]
      simp [d]
    have p : CTraj field (fun s => F s z + d) (uIcc 1 start) :=
      ⟨(good z).traj.ni.add (NearlyInternalOn.const d),
        fun s h => by rw [e]; exact ((good z).traj.deriv s h).add_const d⟩
    exact ((good (z + d)).eq p (by rw [seed]) (show t ∈ _ from sp.symm ▸ ht)).symm

end

/-! ## The angular field of shooting -/

namespace Pilot
variable [Pilot]

@[expose] def track (z : State) (t : 𝓡) := (shoot t z).1
@[expose] def motion (z : State) (t : 𝓡) := (shoot t z).2

@[expose] def response (z d : State) (t : 𝓡) : State := dirDerivWithin univ d (shoot t) z

/-- Jacobi field for variation of the shooting data. -/
@[expose] def width (z d : State) := jacX (fun t => shoot t z) (response z d)
@[expose] def spread (z d : State) := jacY (fun t => shoot t z) (response z d)

abbrev angular : State := (1, 0)
abbrev faster : State := (0, 1)

lemma track_start (z) : track z 1 = z.1 := by rw [track, seed]
lemma motion_start (z) : motion z 1 = z.2 := by rw [motion, seed]

lemma response_start (z d) : response z d 1 = d := by
  rw [response, show shoot 1 = _ from funext seed, dirDerivWithin_id_univ]

lemma width_start (z d) : width z d 1 = g (1, z.1) * d.1 := by
  rw [width, jacX, response_start, seed]

lemma path (z) : Path span (track z) (motion z) := path_of_traj (traj z)

lemma regular_slice (ht : t ∈ span) : Regular (shoot t) :=
  reg.holdLeft ht

lemma jacobi_field (z d) :
    Variation span (track z) (width z d) (spread z d) := by
  have chart : CFlowChart field shoot span univ :=
    RegOn.chart field_smooth reg isOpen_univ (fun w _ => (traj w).deriv)
  have jac : CTraj (clin field (fun t => shoot t z)) (response z d) span := by
    unfold response
    simp_rw [dirDerivWithin_univ]
    exact chart.jacobian ordConnected_Icc (mem_univ z) d
  exact variation (traj z) jac

variable [Selected] [Timed]

lemma motion_calm (ht : t ∈ span) (hc : calm ≤ t) (z) : motion z t = z.2 := by
  rw [← motion_start]
  have p := (path z).mono (span_sub span_end ht)
  refine p.P_ni.eq_of_deriv_zero ?_
  intro u hu
  have e := p.acc u hu
  rw [uIcc_of_ge ht.2] at hu
  rwa [(paused_calm (hc.trans hu.1)).zero, neg_zero, zero_mul] at e

lemma spread_calm (ht : t ∈ span) (hc : calm ≤ t) (z d) : spread z d t = d.2 := by
  have e : (fun w => (shoot t w).2) = Prod.snd := funext (motion_calm ht hc)
  rw [spread, jacY, (paused_calm hc).zero, zero_mul, add_zero,
    response, ← (regular_slice ht).atPoint.cdr.dirDerivWithin_snd, e]
  rw [dirDerivWithin_univ, fderiv_snd]
  rfl

/-- The variation matrix in separation variables has constant determinant. -/
lemma area (ht : t ∈ span) (z) :
    width z angular t * spread z faster t - spread z angular t * width z faster t = g (1, z.1) := by
  rw [(jacobi_field z angular).det (jacobi_field z faster) (span_sub span_end ht)]
  simp [width_start, spread_calm span_end calm_lt_one.le]

lemma width_calm (ht : t ∈ span) (hc : calm ≤ t) (z) : width z angular t = g (1, z.1) := by
  simpa [spread_calm ht hc] using area ht z

omit [Timed] in
lemma active (z) (h : grid.Safe z.2) : Active z.2 (track z) (motion z) :=
  ⟨h, path z, motion_start z⟩

/-- The sharp variation estimate for the direction varying
position alone; also holds in the calm interval at any speed. -/
lemma angular_rule (ht : t ∈ span) (z) (h : grid.Safe z.2 ∨ calm ≤ t) :
    0 < width z angular t ∧ ‖spread z angular t‖ ≤ ‖width z angular t‖ ∧
    ‖width z angular t‖ * ‖motion z t‖ = ‖g (1, z.1)‖ * ‖z.2‖ := by
  rcases h with h | h
  · have e : width z angular 1 = g (1, z.1) := by rw [width_start]; exact mul_one _
    rw [← e]
    exact (active z h).angular (jacobi_field z angular).near
      (e.symm ▸ g_pos _) (spread_calm span_end calm_lt_one.le _ _) ht
  · rw [width_calm ht h, spread_calm ht h, motion_calm ht h]
    exact ⟨g_pos _, by trop [], rfl⟩

end Pilot
end

/-! ## Domain of the inverse chart -/

lemma still_window : still ⊆ window :=
  Ioo_subset_Ioo calm_mem.1 le_rfl

section
variable [Selected] {t : 𝓡}

/-- Work on this open domain in the three variables (t, x, V). -/
@[expose] def Usable (t V : 𝓡) : Prop :=
  t ∈ window ∧ (grid.Safe V ∨ calm < t)

abbrev scope : Set (State × 𝓡) := {q | Usable q.1.1 q.2}

lemma open_scope : IsOpen scope :=
  (isOpen_Ioo.preimage (continuous_fst.comp continuous_fst)).inter
    (((safe_open grid).preimage continuous_snd).union
      (isOpen_Ioi.preimage (continuous_fst.comp continuous_fst)))

variable {V : 𝓡}

lemma Usable.time (h : Usable t V) : t ∈ span := Ioo_subset_Icc_self h.1

lemma Usable.ok (h : Usable t V) : grid.Safe V ∨ calm ≤ t :=
  h.2.imp_right le_of_lt

lemma TimeBand.usable {I} (b : TimeBand I) (v : SafeOn I V) (ht : t ∈ I) :
    Usable t V :=
  ⟨b.subset ht, v.imp_right (fun k => (k ht).1)⟩

lemma still_usable (h : t ∈ still) (V) : Usable t V :=
  ⟨still_window h, .inr h.1⟩

lemma Grid.Safe.usable (h : grid.Safe V) (ht : t ∈ window) : Usable t V :=
  ⟨ht, .inl h⟩

lemma rays_sub : rays ⊆ scope :=
  fun _ h => ⟨h.1.1, .inl h.2⟩

lemma Usable.nhds (h : Usable t V) : span ∈ 𝓝 t :=
  mem_of_superset (isOpen_Ioo.mem_nhds h.1) Ioo_subset_Icc_self

lemma Usable.around (h : Usable t V) : ∀ᶠ r in 𝓝 t, Usable r V :=
  (((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousAt
    (open_scope.mem_nhds (show ((t, 0), V) ∈ scope from h)))

lemma Usable.near (h : Usable t V) : ∀ᶠ W in 𝓝 V, Usable t W :=
  ((continuous_const.prodMk continuous_id).continuousAt
    (open_scope.mem_nhds (show ((t, 0), V) ∈ scope from h)))

lemma Usable.locality {p : State} (h : Usable p.1 V) : scope ∈ 𝓝 (p, V) :=
  open_scope.mem_nhds h

end

/-! ## Inverting the chart -/

namespace Pilot
variable [MovingLoop] [Pilot] {t s V : 𝓡} {z p : State}

/-- Fixed speed, fixed time label map. -/
@[expose] def slide (V t y : 𝓡) := track (y, V) t

/-- Eulerian point at time t on the geodesic from z. -/
abbrev dot (z : State) (t) := (t, track z t)

/-- Shooting datum to reach p. -/
abbrev root (V : 𝓡) (p : State) := (invFun (slide V p.1) p.2, V)

lemma dot_period (ht : t ∈ span) (z) : dot (z + (1, 0)) t = dot z t + (0, 1) := by
  simp [dot, track, shift _ ht]

lemma reg_dot : RegularOn (fun x : 𝓡 × State => dot x.2 x.1) (span ×ˢ univ) :=
  RegularOn.id.fst.prod reg.fst

lemma reg_track (z) : RegularOn (dot z) span :=
  reg_dot.holdRight trivial

lemma regular_slide (ht : t ∈ span) (V) : Regular (slide V t) :=
  ((regular_slice ht).after (RegularOn.id.prod (RegularOn.const V))).fst

lemma slide_deriv (ht : t ∈ span) (V y) :
    HasDerivAt (slide V t) (response (y, V) angular t).1 y :=
  (hasDerivAt_dirDerivWithin_left ((regular_slice ht).atPoint (x := (y, V))).diff).fst

variable [Selected] [Timed]

lemma wide (h : Usable t z.2) : 0 < width z angular t :=
  (angular_rule h.time z h.ok).1

lemma narrower (h : Usable t z.2) (hs : s ∈ span) (k : t ≤ s) :
    ‖width z angular s‖ ≤ ‖width z angular t‖ := by
  rcases h.ok with v | c
  · trop [(angular_rule h.time z h.ok).2.2, (angular_rule hs z (.inl v)).2.2,
      (active z v).norm_le h.time hs k, v.norm_lower, norm_pos_iff.mpr (g_pos (1, z.1)).ne']
  · rw [width_calm h.time c, width_calm hs (c.trans k)]

lemma width_ge (h : Usable t z.2) : ‖g (1, z.1)‖ ≤ ‖width z angular t‖ := by
  rw [← width_calm span_end calm_lt_one.le]
  exact narrower h span_end h.time.2

/-- The width estimate yields a lower bound in norm for the label
derivative; this suffices for inversion. -/
private lemma nonsingular (h : Usable t V) :
    Bijective (slide V t) ∧ ∀ y, Bijective (fderiv 𝓡 (slide V t) y) := by
  obtain ⟨G, c⟩ := bounded
  refine (regular_slide h.time V).invertible_of_deriv
    (inv_pos.mpr (zero_lt_one.trans_le c.one)) fun y => ?_
  rw [(slide_deriv h.time V y).deriv]
  have a := width_ge (z := (y, V)) h
  unfold width jacX at a
  trop [a, one_le_g (1, y), c (t, (shoot t (y, V)).1), c.one]

lemma dot_root (h : Usable p.1 V) : dot (root V p) p.1 = p :=
  Prod.ext rfl (rightInverse_invFun (nonsingular h).1.surjective _)

lemma root_dot (h : Usable t z.2) : root z.2 (dot z t) = z :=
  Prod.ext (leftInverse_invFun (nonsingular h).1.injective _) rfl

lemma root_period (h : Usable p.1 V) : root V (p + (0, 1)) = root V p + (1, 0) := by
  have ee : (root V p + (1, 0)).2 = V := add_zero _
  have e := root_dot (z := root V p + (1, 0)) (t := p.1) (by rwa [ee])
  rwa [ee, dot_period h.time, dot_root h] at e

lemma locate (h : Usable p.1 V) : ∃ z t, Usable t z.2 ∧ p = dot z t ∧ V = z.2 :=
  ⟨root V p, p.1, h, (dot_root h).symm, rfl⟩

private lemma slip (ht : t ∈ span) {G} (c : Ceiling G) (V y) :
    ‖slide V t y - y‖ ≤ G * max 1 ‖V‖ := by
  have b := ((path (y, V)).mono (span_sub span_end ht)).bound span_end ht c
  rw [track_start, motion_start] at b
  exact b.2

private abbrev F (q : State × 𝓡) := slide q.2 q.1.1

omit [Timed] in
private lemma regF : RegularOn (uncurry F) (scope ×ˢ univ) :=
  (reg.comp (RegularOn.id.fst.fst.fst.prod (RegularOn.id.snd.prod RegularOn.id.fst.snd))
    (fun _ h => ⟨Usable.time h.1, trivial⟩)).fst

/-- Near-internality by bounded displacement on speed balls. -/
private lemma ni_origin : NearlyInternalOn (fun q => (root q.2 q.1).1) scope := by
  obtain ⟨G, c⟩ := bounded
  refine niOn_of_pull_cover NearlyInternalOn.id.snd (fun n : ℕ => OpenRep.ball 0 n)
    (fun q _ => exists_nat_gt (dist q.2 0)) (fun n => ?_)
  have h := regF.ni.mono (prod_mono_left (inter_subset_left
    (t := Prod.snd ⁻¹' Metric.ball 0 (n : ℝ))))
  refine (h.invFun_bounded (fun _ h => (nonsingular h.1).1)
    (A := G * max 1 (n : ℝ)) ?_).comp
      (NearlyInternalOn.id.prod NearlyInternalOn.id.fst.snd) (fun _ h => ⟨h, trivial⟩)
  intro q h y
  exact (slip (Usable.time h.1) c _ _).trans (mul_le_mul_of_nonneg_left
    (max_le_max_left _ (mem_ball_zero_iff.mp h.2).le) c.nonneg)

/-- Bootstrap regularity of the label at time one via its implicit equation. -/
lemma reg_root : RegularOn (fun x => root x.2 x.1) scope := by
  refine RegularOn.prod ?_ RegularOn.id.snd
  have op := open_scope.prod (isOpen_univ (X := 𝓡))
  refine regF.implicit RegularOn.id ni_origin open_scope.uniqueDiffOn op.uniqueDiffOn
    (RegularOn.id.fst.snd.congr (fun _ h => congr_arg Prod.snd (dot_root h))) ?_
  intro q (h : Usable _ _)
  exact ⟨Eventually.of_forall fun _ => ⟨h, trivial⟩, (nonsingular h).2 _⟩

/-! ## Eulerian fields -/

/-- Eulerian geodesic speed; parameter `V` is the terminal speed. -/
@[expose] def P (V) (p : State) := motion (root V p) p.1

/-- Use a joint function in strip location and speed. -/
abbrev joint (f : 𝓡 → State → 𝓡) (x : State × 𝓡) := f x.2 x.1

/-- Sensitivity at a given location: also the density transported by `P`. -/
@[expose] def J (V) (p : State) := dirDerivWithin univ (0, 1) (joint P) (p, V)

/-- Expansion rate, obeying a Riccati equation. -/
@[expose] def Q (V) (p : State) :=
  m p + dirDerivWithin univ ((0, 1), 0) (joint P) (p, V) / g p

lemma regP : RegularOn (joint P) scope :=
  (reg.comp (RegularOn.id.fst.fst.prod reg_root) (fun _ h => ⟨Usable.time h, trivial⟩)).snd

lemma regJ : RegularOn (joint J) scope := regP.cds_univ open_scope [(0, 1)]

lemma regQ : RegularOn (joint Q) scope :=
  (regular_m.after RegularOn.id.fst).add ((regP.cds_univ open_scope [((0, 1), 0)]).div
    (regular_g.after RegularOn.id.fst) (fun _ _ => (g_pos _).ne'))

lemma atP (h : Usable p.1 V) : RegularAt (P V) p :=
  (regP.regAt h.locality).holdRight

lemma atJ (h : Usable p.1 V) : RegularAt (J V) p :=
  (regJ.regAt h.locality).holdRight

lemma atQ (h : Usable p.1 V) : RegularAt (Q V) p :=
  (regQ.regAt h.locality).holdRight

lemma Q_eq (h : Usable p.1 V) : Q V p = m p + dx (P V) p / g p := by
  rw [Q, ← (regP.regAt h.locality).dirDerivWithin_left]

lemma P_V (h : Usable p.1 V) : HasDerivAt (fun W => P W p) (J V p) V :=
  hasDerivAt_dirDerivWithin_right (regP.regAt h.locality).diff

lemma P_period (h : Usable p.1 V) : P V (p + (0, 1)) = P V p := by
  rw [P, P, motion, motion, root_period h, Prod.fst_add, add_zero,
    shift _ h.time, Prod.snd_add, add_zero]

lemma J_period (h : Usable p.1 V) : J V (p + (0, 1)) = J V p := by
  have k : Usable (p + (0, 1)).1 V := by simpa
  exact (P_V k).unique ((P_V h).congr_of_eventuallyEq (h.near.mono fun _ hv => P_period hv))

lemma P_still (V) (h : p.1 ∈ still) : P V p = V :=
  motion_calm (still_usable h V).time h.1.le (root V p)

lemma J_still (V) (h : p.1 ∈ still) : J V p = 1 :=
  (P_V (still_usable h V)).unique
    ((hasDerivAt_id V).congr_of_eventuallyEq (.of_forall fun W => P_still W h))

/-! ## Along the geodesics -/

lemma P_dot (h : Usable t z.2) : P z.2 (dot z t) = motion z t := by rw [P, root_dot h]

/-- Vary P in the two shooting coordinates. -/
lemma spread_rule (h : Usable t z.2) (d : State) :
    spread z d t = Q z.2 (dot z t) * width z d t + J z.2 (dot z t) * d.2 := by
  have rz := (regular_slice h.time).regAt (x := z) univ_mem
  have eq : (fun w => cdVia (joint P) ((t, (shoot t w).1), w.2))
      =ᶠ[𝓝 z] fun w => (shoot t w).2 := by
    filter_upwards [continuous_snd.continuousAt h.near] with w k
    exact P_dot k
  -- Differentiate the equality in the shooting data …
  have a : (response z d t).2 =
      dirDerivWithin univ ((0, (response z d t).1), d.2) (joint P) (dot z t, z.2) := by
    rw [response, ← rz.cdr.dirDerivWithin_snd, ← dirDerivWithin_congr_near eq]
    chain_cd [rz]
    · exact regP.regAt (Usable.locality (p := dot z t) h)
    · rfl
  -- … and collect into `Q` times the arclength variation, plus the `J` term.
  set x := (response z d t).1
  rw [spread, jacY, a, show ((0, x), d.2) =
    x • (((0, 1), 0) : State × 𝓡) + d.2 • ((0, 1) : State × 𝓡) by simp,
    dirDerivWithin_add_dir, dirDerivWithin_smul_dir,
      dirDerivWithin_smul_dir, smul_eq_mul, smul_eq_mul]
  rw [Q, add_mul, width, jacX, show (t, (shoot t z).1) = dot z t from rfl,
    ← mul_assoc (_ / _), div_mul_cancel₀ _ (g_pos (dot z t)).ne',
    add_comm _ (m _ * _), mul_comm x, mul_comm d.2, ← add_assoc]
  rfl

lemma Q_dot (h : Usable t z.2) : Q z.2 (dot z t) = spread z angular t / width z angular t := by
  rw [eq_div_iff (wide h).ne', spread_rule h, mul_zero, add_zero]

/-- Jacobian identity from the conserved area; cf. the transported density formula. -/
lemma J_dot (h : Usable t z.2) : J z.2 (dot z t) = g (1, z.1) / width z angular t := by
  rw [eq_div_iff (wide h).ne', ← area h.time z, spread_rule h, spread_rule h, mul_zero, mul_one]
  ring

lemma J_pos (h : Usable p.1 V) : 0 < J V p := by
  obtain ⟨z, t, k, rfl, rfl⟩ := locate h
  rw [J_dot k]
  exact div_pos (g_pos _) (wide k)

lemma Q_norm (h : Usable p.1 V) : ‖Q V p‖ ≤ 1 := by
  obtain ⟨z, t, k, rfl, rfl⟩ := locate h
  rw [Q_dot k]
  trop [(angular_rule k.time z k.ok).2.1]

lemma Q_still (V) (h : p.1 ∈ still) : Q V p = 0 := by
  obtain ⟨z, t, k, rfl, rfl⟩ := locate (still_usable h V)
  rw [Q_dot k, spread_calm k.time h.1.le _, zero_div]

lemma P_norm (h : Usable p.1 V) : ‖P V p‖ = ‖V‖ * ‖J V p‖ := by
  obtain ⟨z, t, k, rfl, rfl⟩ := locate h
  rw [P_dot k, J_dot k]
  trop [(angular_rule k.time z k.ok).2.2, norm_ne_zero_iff.mpr (wide k).ne']

lemma profile (h : grid.Safe V) (t : p.1 ∈ window) : Profile V p.1 p.2 (P V p) := by
  obtain ⟨z, t, k, rfl, rfl⟩ := locate (h.usable t)
  rw [P_dot k]
  exact (active z h).seen k.time

lemma dilute (h : grid.Safe V) (t : p.1 ∈ window) (k : p.1 ≤ join) :
    ‖g p‖ * ‖J V p‖ ≤ diskCost := by
  have d : ‖g p‖ * (‖P V p‖ / ‖V‖) ≤ diskCost :=
    (profile h t).diluted k
  rwa [P_norm (h.usable t), mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr h.pos.ne')] at d

lemma J_le (h : Usable p.1 V) : ‖J V p‖ ≤ 1 := by
  obtain ⟨z, t, k, rfl, rfl⟩ := locate h
  rw [J_dot k]
  trop [width_ge k]

lemma J_order (ht : Usable t z.2) (hs : Usable s z.2) (k : t ≤ s) :
    ‖J z.2 (dot z t)‖ ≤ ‖J z.2 (dot z s)‖ := by
  rw [J_dot ht, J_dot hs]
  trop [narrower ht hs.time k, norm_pos_iff.mpr (wide hs).ne']

/-! ## Transport equations -/

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- Geodesic derivative in the strip coordinates. -/
@[expose] def D (V) (u : State → Y) (p) :=
  dt u p + (P V p / g p) • dx u p

variable {Y₀ : ℕ → Type} [Model Y Y₀]

lemma along (h : Usable t z.2) {u : State → Y} (hu : RegularAt u (dot z t)) :
    HasDerivAt (fun r => u (dot z r)) (D z.2 u (dot z t)) t := by
  rw [D, P_dot h]
  exact (deriv_path hu ((path z).vel t h.time)).hasDerivAt h.nhds

/-- Two forms of the transport operator on densities. -/
lemma conservation {u : State → Y} (h : Usable p.1 V) (r : RegularAt u p) :
    dt u p + m p • u p + (g p)⁻¹ • dx (fun q => P V q • u q) p =
      D V u p + Q V p • u p := by
  rw [D, Q_eq h]
  unfold dx
  rw [(atP h).cdr.dirDerivWithin_smul r.cdr]
  simp only [div_eq_inv_mul, mul_smul, add_smul, smul_add]
  abel

end

private lemma via_dot (k : Usable t z.2) {u : State → 𝓡} (r : RegularAt u (dot z t))
    {w} (eq : ∀ {s}, Usable s z.2 → u (dot z s) = w s)
    {a} (d : HasDerivWithinAt w a span t) : D z.2 u (dot z t) = a :=
  (along k r).unique ((d.hasDerivAt k.nhds).congr_of_eventuallyEq (k.around.mono fun _ h => eq h))

lemma DP (h : Usable p.1 V) : D V (P V) p = -m p * P V p := by
  obtain ⟨z, t, k, rfl, rfl⟩ := locate h
  rw [P_dot k]
  exact via_dot k (atP h) P_dot ((path z).acc t k.time)

lemma DJ (h : Usable p.1 V) : D V (J V) p = -Q V p * J V p := by
  obtain ⟨z, t, k, rfl, rfl⟩ := locate h
  rw [Q_dot k, J_dot k]
  refine via_dot k (atJ h) J_dot ?_
  have n := (wide k).ne'
  refine ((hasDerivWithinAt_const t span (g (1, z.1))).div
    ((jacobi_field z angular).deriv t k.time).1 n).congr_deriv ?_
  ring

lemma DQ (h : Usable p.1 V) : D V (Q V) p = jacobi p - Q V p ^ 2 := by
  obtain ⟨z, t, k, rfl, rfl⟩ := locate h
  rw [Q_dot k]
  refine via_dot k (atQ h) Q_dot ?_
  have n := (wide k).ne'
  have v := (jacobi_field z angular).deriv t k.time
  refine (v.2.div v.1 n).congr_deriv ?_
  unfold dot
  field_simp

lemma J_eq (h : Usable p.1 V) :
    dt (J V) p + m p * J V p + (g p)⁻¹ * dx (fun q => P V q * J V q) p = 0 := by
  refine (conservation h (atJ h)).trans ?_
  rw [DJ h, smul_eq_mul, neg_mul, neg_add_cancel]

lemma P_eq (h : Usable p.1 V) :
    dt (P V) p + m p * P V p + (g p)⁻¹ * dx (fun q => (P V q) ^ 2 / 2) p = 0 := by
  have flux : dx (fun q => (P V q) ^ 2 / 2) p = P V p * dx (P V) p := by
    unfold dx
    chain_cd [atP h]
    ring
  rw [flux, ← mul_assoc, ← div_eq_inv_mul, add_right_comm]
  change D V (P V) p + _ = _
  rw [DP h, neg_mul, neg_add_cancel]

lemma comparison {I} (b : TimeBand I) (v : SafeOn I V)
    {u : State → 𝓡} {a} (r : RegularOn u (strip I)) (ht : t ∈ I)
    (d : ∀ p ∈ strip I, p.1 ≤ t → D V u p ≤ 0) (endpt : ∀ x, a ≤ u (t, x))
    (hp : p ∈ strip I) (k : p.1 ≤ t) : a ≤ u p := by
  obtain ⟨z, s, _, rfl, rfl⟩ := locate (p := p) (b.usable v hp.1)
  refine (show a ≤ u (dot z t) from endpt _).trans ?_
  have sub : Icc s t ⊆ I := b.connected.out hp.1 ht
  have dom : Icc s t ⊆ span := fun _ h => (b.usable v (sub h)).time
  have n := r.ni.comp ((reg_track z).ni.mono dom) (fun _ h => ⟨sub h, trivial⟩)
  refine n.le_of_deriv_nonpos k fun y hy => ?_
  have i := sub (Ioo_subset_Icc_self hy)
  exact ⟨_, along (b.usable v i)
    (r.regAt ((b.isOpen.prod isOpen_univ).mem_nhds ⟨i, trivial⟩)),
    d (dot z y) ⟨i, trivial⟩ hy.2.le⟩

end Pilot
end HarmonicTransfer.ChargingGeometry

end

end OAI.MathematicalPhysics.NavierStokes
