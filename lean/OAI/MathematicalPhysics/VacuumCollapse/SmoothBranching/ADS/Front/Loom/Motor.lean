module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearFProp
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom.Packets
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Harness.APIHarness
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsSpatAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Soft.Geo.Pump
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.PrismDoubleAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Ray.ShortAPI

/-!
# The model Hamiltonian

A scalar spatial generator. Symmetric frequency truncation
and smoothing at the square-root scale give good commutators
to all orders (the smoothing itself is in `Loom.Weft`).
We use the positive sign. The other sign will be
treated by conjugation.

* `motor`: the generator. `Tailwind`: bundles its estimates with
  the short-range geometric conditions.
* `aligned_motor`: the first-order commutation terms used in the
  evolution of moments match the ray derivative. The moments
  correspond to left momenta, while the ray specification is in
  right coordinates.
* `sheet`: packet synthesis for one sign; tight (`Coil.tight`),
  profile estimates `sheet_packet` by `move_packet`, bounded
  intertwining error `sheet_err`.
  `exterior` treats edge effects by duality: launching a packet
  outside the ray frequency range gives a negligible result,
  since testing at the endpoint the non-negligible packets
  must have interior frequency (`belt_loc`) and can be
  propagated backwards.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped Ultra.Auction Ultra.Grow

section

open RM Micro Ultra Action WGeo
open scoped Matrix ComplexConjugate Real ContDiff

/-! ## The finite block -/

/-- Frame cutoff. -/
abbrev hem (p : ℝ) : Op := veil 20 p

/-- Wider cutoff. -/
abbrev brim (p : ℝ) : Op := veil 32 p

/-- The model will be supported in this block. -/
abbrev chassis (p : ℝ) := notes (belt p 34)

/-- Good finite generator for a given block. -/
structure Engine (s : Set Note) (X : ℝ → Op) : Prop where
  finite : s.Finite
  deck (t) : Deck s (X t)
  self (t) : (X t)† = X t
  cont (q r) : Continuous (fun t => (X t).get q r)

abbrev pilot : WaveIx := (.pos, default)

section
variable [KitPt]

abbrev block (t : ℝ) (j i : WaveIx) : Op := (sliceH t).cell j i
abbrev starboard (t : ℝ) : Op := block t pilot pilot

/-- Truncated generator. -/
def wheelhouse (p t : ℝ) : Op :=
  (2 : ℂ)⁻¹ • (brim p ⊚ starboard t + starboard t ⊚ brim p)

/-- Model generator. -/
def motor (p t : ℝ) : Op := mist p (wheelhouse p t)

variable {p t : ℝ}

theorem wheelhouse_get (p t q r) :
    (wheelhouse p t).get q r =
      ((shadeVal 32 p q + shadeVal 32 p r) / 2) * (starboard t).get q r := by
  rw [wheelhouse, brim, veil_eq, MatOp.smul_get, MatOp.add_get,
      MatOp.diag_mul_get, MatOp.mul_diag_get, smul_eq_mul]
  ring

theorem block_get (t j i q r) :
    (block t j i).get q r = (sliceH t).get (q.1, j) (r.1, i) := rfl

theorem block_link (h : Harness.SliceNarrow (sliceH t)) {j i q r}
    (hv : (block t j i).get q r ≠ 0) :
    slam q.1 ∈ Set.Icc (slam r.1 / 2) (2 * slam r.1) ∧
    slam r.1 ∈ Set.Icc (slam q.1 / 2) (2 * slam q.1) := by
  rw [block_get] at hv
  have e : |slam q.1 - slam r.1| ≤ 0.0000001 * slam r.1 := (h hv).2
  constructor <;> constructor <;> linarith only [abs_le.mp e]

theorem wheelhouse_deck (hp : 0 < p) (h : Harness.SliceNarrow (sliceH t)) :
    Deck (chassis p) (wheelhouse p t) := by
  intro q r hv
  rw [wheelhouse_get] at hv
  obtain ⟨a,b⟩ := block_link h (right_ne_zero_of_mul hv)
  by_cases e : shadeVal 32 p q = 0
  · rw [e, zero_add] at hv
    have g := shadeVal_supp hp (show shadeVal 32 p r ≠ 0 by
      intro e; rw [e, zero_div, zero_mul] at hv; contradiction)
    exact ⟨belt_step g a, belt_mono hp (by decide) g⟩
  · have g := shadeVal_supp hp e
    exact ⟨belt_mono hp (by decide) g, belt_step g b⟩

theorem wheelhouse_hem (hp : 0 < p) (h : Harness.SliceNarrow (sliceH t)) :
    wheelhouse p t ⊚ hem p = starboard t ⊚ hem p := by
  refine MatOp.ext fun q r => ?_
  rw [hem, veil_eq, MatOp.mul_diag_get, MatOp.mul_diag_get, wheelhouse_get]
  by_cases e : shadeVal 20 p r = 0
  · rw [e, mul_zero, mul_zero]
  by_cases f : (starboard t).get q r = 0
  · rw [f, mul_zero]
  have g := shadeVal_supp hp e
  have b := belt_step g (block_link h f).1
  rw [shadeVal_one hp (belt_mono hp (by decide) b),
      shadeVal_one hp (belt_mono hp (by decide) g)]
  norm_num

attribute [irreducible] wheelhouse

variable [Period]

theorem block_self (h : Harness.Exact opH sliceH) (t j i) :
    (block t j i)† = block t i j := by
  refine MatOp.ext fun q r => ?_
  rw [MatOp.dag_get, block_get, block_get, ← MatOp.dag_get, h.sdag]

theorem wheelhouse_engine [BaseAPI] (hp : 0 < p) (h : Harness.Exact opH sliceH) :
    Engine (chassis p) (wheelhouse p) where
  finite := finite_notes bddAbove_Icc
  deck t := wheelhouse_deck hp (h.snarrow t)
  self t := by
    rw [wheelhouse, starboard, brim, MatOp.dag_smul, MatOp.dag_add, MatOp.dag_mul,
        MatOp.dag_mul, block_self h, dag_veil, add_comm, map_inv₀, map_ofNat]
  cont q r := by
    simp only [wheelhouse_get, starboard, block_get]
    exact continuous_const.mul (h.localTime.cont ..)

theorem motor_engine [BaseAPI] [TranslateAPI]
    (hp : 0 < p) (h : Harness.Exact opH sliceH) :
    Engine (chassis p) (motor p) := by
  have g := wheelhouse_engine hp h
  refine ⟨g.finite, fun t => (g.deck t).swab_op _, fun t => ?_,
    swab_cont g.deck g.finite g.cont _⟩
  rw [motor, mist, dag_swab (continuous_dye _) ((g.deck t).cab g.finite), g.self]

attribute [irreducible] motor

end

/-! ## Pictures of the cells -/

def stamp (g : Ray.Metric) (n : ℕ) (p t : ℝ) : Silk := fun x η =>
  visor n (rad η) * Ray.Ham g .pos t (x, p • η)

section
variable [StagePt] {g : Ray.Metric}

theorem stamp_eq {j : WaveIx} (hj : j.1 = .pos) (i : WaveIx)
    (h : ∀ z, bothMetric z = g z) (n p t x η) :
    ringSym (visor n) p (fun x => Harness.ham (t,x)) x η j i =
    if j = i then stamp g n p t x η else 0 := by
  rw [ringSym, Matrix.smul_apply, Harness.ham, h, senseDiag]
  by_cases e : j = i
  · subst i
    rw [Matrix.diagonal_apply_eq, hj, ite_eq_left rfl, stamp, Ray.Ham]
    simp [Complex.real_smul, Sense.val]
  · rw [Matrix.diagonal_apply_ne _ e, smul_zero, ite_eq_right e]

end

namespace Pic
variable [HPeriod] [SnapAPI] {p : Hy ℝ} {a : Hy Silk} {X Y : Hy Op}

theorem midpoint (hx : Pic p p X a) (hy : Pic p p Y a) (hp : Ev (1 ≤ p)) :
    Pic p p ((2 : ℂ)⁻¹ • (X + Y)) a := by
  intro n
  have e := ((hx (n+5)).add (hy _) (by omega)).smul (c := (2 : ℂ)⁻¹) (.const _)
  simp only [one_mul] at e
  refine (e.congr (.of_forall rfl) ?_).lower hp (Nat.le_add_right n 5)
  refine .of_forall ?_
  intro _
  rw [← two_smul ℂ, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

variable [KernelAPI]

theorem compare (hx : Pic p p X a) (hy : Pic p p Y a) (hp : Ev (1 ≤ p)) :
    OMB .base 1 1 (X - Y) 1 := by
  have e := (hx (5+16)).sub (hy _) (by decide)
  simp only [sub_self] at e
  exact ((e.gain (.one hp)).omb (hp.mono (lt_of_lt_of_le zero_lt_one)) le_rfl).trans
    (by aprice [hp])

theorem gain (hx : Pic p p X (fun _ _ => 0)) (hp : Ev (1 ≤ p)) :
    OMB .base 1 1 X 1 := by
  have e : Pic p p 0 (fun _ _ => 0) := fun _ => Snap.zero
  simpa only [sub_zero] using hx.compare e hp

end Pic

section Model

variable [Request] [Design] [Scene] [Stage] [Kit] [Harness.Path] {p : Hy ℝ}

theorem engine_wheelhouse [BaseAPI] (hp : Ev (1 ≤ p)) :
    Ev (Engine (chassis p) (wheelhouse p)) := by
  filter_upwards [hp, Harness.Path.tension.regular] with _ hp h
  exact wheelhouse_engine (zero_lt_one.trans_le hp) h

theorem engine_motor [BaseAPI] [TranslateAPI] (hp : Ev (1 ≤ p)) :
    Ev (Engine (chassis p) (motor p)) := by
  filter_upwards [hp, Harness.Path.tension.regular] with _ hp h
  exact motor_engine (zero_lt_one.trans_le hp) h

variable [Yard] [Soft.Geo.Match] [SnapAPI]

omit [Kit] [Harness.Path] in
theorem pic_stamp (hp : Ev (1 ≤ p)) (t : Hy ℝ) {j : WaveIx} (hj : j.1 = .pos)
    (i : WaveIx) (n : ℕ) {U : Hy (SOp WaveIx WaveIx)} {X : Hy Op}
    (hx : Ev (U.cell j i = X))
    (hu : ∀ k, Snap .space .base p p 1 k 2 U
      (ringSym (visor n) p (fun x => Harness.ham (t,x)))) :
    Pic p p X (if j = i then stamp Yard.dome n p t else 0) := by
  intro m
  have e := (Snap.cell_iff (by omega)).mp (hu (m + 5)) j i
  refine (e.congr hx ?_).lower hp (Nat.le_add_right m 5)
  refine Soft.Geo.Match.both.mono fun h => funext₂ fun x η => ?_
  rw [stamp_eq hj i h]
  split <;> rfl

theorem block_left (hp : Ev (1 ≤ p)) (t : Hy ℝ) {j : WaveIx} (hj : j.1 = .pos)
    (i : WaveIx) (n : ℕ) :
    Pic p p (veil n p ⊚ block t j i) (if j = i then stamp Yard.dome n p t else 0) := by
  have h := (Harness.Path.tension.roll t).left (visor_ring n) hp
  simp only [one_mul, Real.rpow_one] at h
  refine pic_stamp hp t hj i n (.of_forall (MatOp.ext fun q r => ?_)) h
  change (veil n p ⊚ sliceH t).get (q.1,j) (r.1,i) = _
  rw [veil_eq, veil_eq, MatOp.diag_mul_get, MatOp.diag_mul_get, block_get]

theorem diag_left (hp : Ev (1 ≤ p)) (t : Hy ℝ) {j : WaveIx} (hj : j.1 = .pos) (n : ℕ) :
    Pic p p (veil n p ⊚ block t j j) (stamp Yard.dome n p t) := by
  simpa only [ite_eq_left] using block_left hp t hj j n

variable [SpatAPI]

theorem block_right (hp : Ev (1 ≤ p)) (t : Hy ℝ) {j : WaveIx} (hj : j.1 = .pos)
    (i : WaveIx) (n : ℕ) :
    Pic p p (block t j i ⊚ veil n p) (if j = i then stamp Yard.dome n p t else 0) := by
  have h := (Harness.Path.tension.roll t).right (visor_ring n) hp
  simp only [one_mul, Real.rpow_one] at h
  refine pic_stamp hp t hj i n (.of_forall (MatOp.ext fun q r => ?_)) h
  change (sliceH t ⊚ veil n p).get (q.1,j) (r.1,i) = _
  rw [veil_eq, veil_eq, MatOp.mul_diag_get, MatOp.mul_diag_get, block_get]

theorem diag_right (hp : Ev (1 ≤ p)) (t : Hy ℝ) {j : WaveIx} (hj : j.1 = .pos) (n : ℕ) :
    Pic p p (block t j j ⊚ veil n p) (stamp Yard.dome n p t) := by
  simpa only [ite_eq_left] using block_right hp t hj j n

theorem pic_wheelhouse (hp : Ev (1 ≤ p)) (t : Hy ℝ) :
    Pic p p (wheelhouse p t) (stamp Yard.dome 32 p t) := by
  unfold wheelhouse
  exact (diag_left hp t (j := pilot) rfl 32).midpoint (diag_right hp t rfl _) hp

variable [KernelAPI]

omit [SpatAPI] in
theorem hem_off (hp : Ev (1 ≤ p)) (t : Hy ℝ) {j i : WaveIx} (hj : j.1 = .pos)
    (hne : j ≠ i) :
    OMB .base 1 1 (hem p ⊚ block t j i) 1 := by
  have h := block_left hp t hj i 20
  simp only [ite_eq_right hne] at h
  exact h.gain hp

variable [BaseAPI] [TranslateAPI]

theorem shaped_motor (hp : Ev (1 ≤ p)) (t : Hy ℝ) :
    Shaped p (motor p t) (stamp Yard.dome 32 p t) := by
  unfold motor
  exact (pic_wheelhouse hp t).shape hp
    ((engine_wheelhouse hp).mono (·.deck t)) (.of_forall bddAbove_Icc)

theorem tweaks (hp : Ev (1 ≤ p)) (t : Hy ℝ) :
    OMB .base 1 1 (motor p t - wheelhouse p t) 1 :=
  (shaped_motor hp t).tweak (pic_wheelhouse hp t)
    ((engine_wheelhouse hp).mono (fun h => (h.deck t).cab h.finite)) hp

/-- Intertwining with each positive component of the generator. -/
theorem hem_err (hp : Ev (1 ≤ p)) (t : Hy ℝ) {j : WaveIx} (hj : j.1 = .pos) :
    OMB .base 1 1 (hem p ⊚ block t j j - motor p t ⊚ hem p) 1 := by
  have g : OMB .base 1 1 (hem p ⊚ block t j j - starboard t ⊚ hem p) 1 :=
    (diag_left hp t hj 20).compare (diag_right hp t (j := pilot) rfl _) hp
  have h := (tweaks hp t).mul (show OMB .base 1 1 (hem p) 1 from
    ⟨1, .of_forall (veil_mbd ..), by ugrow []⟩)
  simp only [one_mul] at h
  refine (g.sub h).congr ?_
  filter_upwards [hp, Harness.Path.tension.regular] with _ hp h
  rw [MatOp.sub_mul, wheelhouse_hem (zero_lt_one.trans_le hp) (h.snarrow t)]
  abel

end Model

/-! ## Ray coordinates and the stamp -/

section
open WGeo.Ray Set Filter
open scoped Topology FastInstances

variable {g : Ray.Metric} {p t : ℝ}

theorem left_right (x ξ) : leftMomentum (x, rightAt x ξ) = ξ := by
  change S3.rotate x⁻¹ *ᵥ (S3.rotate x *ᵥ ξ) = _
  rw [Matrix.mulVec_mulVec, ← S3.rotate_mul, inv_mul_cancel, S3.rotate_one, Matrix.one_mulVec]

theorem right_left (v : Point) : rightAt v.1 (leftMomentum v) = v.2 := by
  rw [rightAt, leftMomentum, Matrix.mulVec_mulVec, ← S3.rotate_mul, mul_inv_cancel,
    S3.rotate_one, Matrix.one_mulVec]

theorem turn_derive (x : S3) (i) :
    HasDerivAt (fun s => (turn x i s).1) (frame x.1 (rightAt x (axis i))) 0 := by
  let v := rightAt x (axis i)
  have e (s : ℝ) : turn x i s = S3.exp (s • v) * x := by
    rw [show v = _ from (rfl : v = S3.rotate x *ᵥ axis i), ← Matrix.mulVec_smul,
      S3.exp_rotate, inv_mul_cancel_right]
  simp only [e]
  exact (mulQL.flip x.1).hasFDerivAt.comp_hasDerivAt 0 (exp_zero_der v)

theorem stamp_loc {n : ℕ} (hp : 0 < p) {ζ : V 3}
    (hz : rad ζ ∈ belt p n) (x : S3) :
    stamp g n p t x (p⁻¹ • ζ) = symbol g .pos t (pack (x, ζ)) := by
  rw [stamp, smul_inv_smul₀ hp.ne', visor_one, symbol, Function.comp_apply, unpack_pack]
  · simp
  · simpa [rad_smul, abs_of_pos hp, div_eq_mul_inv, mul_comm] using (belt_ratio hp).mp hz

theorem momentum_ne {n : ℕ} (hp : 0 < p) {ζ : V 3} (hz : rad ζ ∈ belt p n) :
    ζ ≠ 0 := rad_pos_iff.mp ((div_pos hp (by positivity)).trans_le hz.1)

theorem stamp_ink (hg : Good g) (hp : 0 < p) {v : Point} {n : ℕ}
    (hv : rad v.2 ∈ belt p n) (i : Fin 3) :
    ink i (fun x => stamp g n p t x (p⁻¹ • v.2)) v.1 =
      (S3.rotate v.1⁻¹ *ᵥ gradQ (symbol g .pos t) (pack v)) i := by
  let q (s : ℝ) := pack (turn v.1 i s, v.2)
  have e : q 0 = pack v := by simp [q, turn, S3.exp_zero]
  have eq : HasDerivAt q (frame (pack v).1 (rightAt v.1 (axis i)), 0) 0 :=
    (turn_derive ..).prodMk (hasDerivAt_const ..)
  have hd := hg.diff_symbol .pos t (pack_valid (p := v) (momentum_ne hp hv))
  rw [← e] at hd
  have h := (hd.hasFDerivAt.comp_hasDerivAt 0 eq).ofReal_comp
  rw [e, ← dot_gradQ, rightAt, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      ← S3.rotate_inv, dotProduct_single, mul_one] at h
  rw [ink]
  simp only [stamp_loc hp hv]
  exact h.deriv

theorem stamp_pd (hg : Good g) (hp : 0 < p) {v : Point}
    (hv : rad v.2 ∈ belt p 31) (i : Fin 3) :
    pd i (stamp g 32 p t v.1) (p⁻¹ • v.2) =
      p * (gradP (symbol g .pos t) (pack v) i : ℂ) := by
  let q (z : V 3) := pack (v.1, p • z)
  let z := p⁻¹ • v.2
  have e : q z = pack v := by simp [q, z, hp.ne']
  let Q : V 3 →L[ℝ] Ray.Space :=
    ContinuousLinearMap.prod 0 (p • ContinuousLinearMap.id ℝ _)
  have eq : HasFDerivAt q Q z :=
    (hasFDerivAt_const (𝕜 := ℝ) v.1.1 z).prodMk ((hasFDerivAt_id z).const_smul p)
  have hd := hg.diff_symbol .pos t (pack_valid (p := v) (momentum_ne hp hv))
  have hn : belt p 32 ∈ 𝓝 (rad (p • z)) := by
    rw [smul_inv_smul₀ hp.ne']
    exact Icc_mem_nhds (by linarith only [hv.1, hp]) (by linarith only [hv.2, hp])
  rw [← e] at hd
  have h := Complex.ofRealCLM.hasFDerivAt.comp z (hd.hasFDerivAt.comp z eq)
  rw [pd, (h.congr_of_eventuallyEq ?_).fderiv, e]
  · change ((fderiv ℝ _ _ (0, p • axis i) : ℝ) : ℂ) = _
    rw [show ((0 : V 4), p • axis i) = p • (0, axis i) by simp, map_smul,
        smul_eq_mul, Complex.ofReal_mul]
    rfl
  · filter_upwards [(continuous_rad.comp (continuous_id.const_smul p)).continuousAt hn]
      with z' hz'
    nth_rw 1 [← inv_smul_smul₀ hp.ne' z']
    exact stamp_loc hp hz' _

theorem vel_sum (x : S3) (u : V 3) (k) :
    (∑ i, S3.basisAt x (axis i) k * u i) = frame x.1 u k := by
  let L := (mulQL.flip x.1).comp pureQL
  change _ = L u k
  conv_rhs => rw [← axis_sum u, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

variable {R : ℝ}

theorem note_vel (hg : Good g) (hp : 0 < p) {v : Point}
    (hv : rad v.2 ∈ belt p 31) (k) :
    note p R (stamp g 32 p t) v.1 (leftMomentum v) (.inl k) =
      ↑R * Complex.I * ((rakeWidth p R : ℂ)⁻¹ * (field g .pos t (pack v)).1 k) := by
  let u := gradP (symbol g .pos t) (pack v)
  rw [note, chord, right_left, anvil]
  have e : (field g .pos t (pack v)).1 k = frame v.1.1 u k := rfl
  rw [e, ← vel_sum]
  push_cast
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [stamp_pd hg hp hv]
  dsimp only [u]
  have : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  rw [mul_inv]
  field_simp

/-- True ray, positive sign. -/
abbrev shoot (g : Ray.Metric) (v : Point) (s t : ℝ) := flow g .pos s t v

theorem shoot_match [FlowTheory] (hg : Good g) (hp : 0 < p) {s : ℝ} {v : Point}
    (hn : v.2 ≠ 0) (hv : rad (shoot g v s t).2 ∈ belt p 31) :
    Matched p R (stamp g 32 p t) (fun z => (shoot g v s z).1)
      (fun z => leftMomentum (shoot g v s z)) t := by
  rintro (k|i)
  · have h := hasDerivAt_pi.mp (hg.flow_fst_deriv .pos s t hn) k
    exact ⟨_, h.ofReal_comp.const_mul _, (note_vel hg hp hv k).symm⟩
  · have h := hasDerivAt_pi.mp (hg.leftMomentum_deriv .pos s t hn) i
    refine ⟨_, h.ofReal_comp.const_mul _, ?_⟩
    rw [note, chord, right_left, anvil, stamp_ink hg hp (belt_mono hp (by decide) hv),
      Pi.neg_apply, Complex.ofReal_neg]
    unfold shoot
    ring

end

/-! ## Frequency ranges for short trajectories -/

open WGeo.Ray

structure Weather (g : Ray.Metric) : Prop where
  good : Good g
  unit {s t : ℝ} (d : Sense) (hne : |t - s| ≤ 1) {v : Point} (hv : rad v.2 = 1) :
    rad (flow g d s t v).2 ∈ Set.Icc (1/2) 2
  occupancy {s t : ℝ} (d : Sense) (hne : |t - s| ≤ 1) {v v' : Point}
    (hv : rad v.2 = 1) (hv' : rad v'.2 = 1) :
    Occupancy v v' (flow g d s t v) (flow g d s t v') (t - s)

theorem radial (x : V 3) : rad x ≤ 2 * ‖x‖ :=
  (rad_le x).trans (mul_le_mul_of_nonneg_right (by
    rw [Real.sqrt_le_iff]; norm_num) (norm_nonneg _))

theorem weather [FlowTheory] [ShortTheory] {g : Hy Ray.Metric}
    (hg : Close g) : Ev (Weather g) := by
  obtain ⟨_, _, h⟩ := hg.short 1 1 1 zero_lt_one
  filter_upwards [hg.good, hg.occupancy, h (1/10) (by norm_num)] with _ hv ho he
  refine ⟨hv, ?_, fun d h => ho d _ _ (h.trans (by norm_num)) _ _⟩
  intro s t d h v e
  have hn : v.2 ≠ 0 := rad_pos_iff.mp (e.symm ▸ zero_lt_one)
  have r := (he.flow_err d).norm (x := (s,t,pack v)) ⟨h, band_pack e⟩
  rw [Pi.sub_apply, joint, joint, liftFlow_pack, liftFlow_pack, flow_empty d s t hn,
      Prod.norm_def, max_le_iff] at r
  let x := (flow g d s t v).2
  have r2 : ‖x - v.2‖ ≤ 1/10 := r.2
  have r3 := radial (x - v.2)
  change rad x ∈ _
  constructor
  · have e' := rad_sub_le x (x - v.2)
    rw [sub_sub_cancel, e] at e'
    linarith only [e', r3, r2]
  · have e' := rad_add_le (x - v.2) v.2
    rw [sub_add_cancel, e] at e'
    linarith only [e', r3, r2]

section
variable {g : Ray.Metric} {p s t : ℝ} {n : ℕ} {ζ : V 3} {v : Point}

theorem radial_in (h : ‖ζ‖ ∈ belt p n) : rad ζ ∈ belt p (n + 1) :=
  belt_step h ⟨by linarith only [norm_le_rad ζ, norm_nonneg ζ], radial ζ⟩

theorem norm_in (h : rad ζ ∈ belt p n) : ‖ζ‖ ∈ belt p (n + 1) :=
  belt_step h
    ⟨by linarith only [radial ζ], by linarith only [norm_le_rad ζ, norm_nonneg ζ]⟩

theorem left_rad (v : Point) : rad (leftMomentum v) = rad v.2 := S3.rotate_rad ..

theorem right_rad (x ξ) : rad (rightAt x ξ) = rad ξ := S3.rotate_rad ..

abbrev aim (v : Point) : Point := (v.1, dir v.2)

variable [FlowTheory]

theorem Weather.aim_eq (hg : Weather g) (d s t) (hv : v.2 ≠ 0) :
    flow g d s t v =
      ((flow g d s t (aim v)).1, rad v.2 • (flow g d s t (aim v)).2) := by
  have hn : (aim v).2 ≠ 0 := rad_pos_iff.mp (show 0 < rad (dir v.2) by
    rw [rad_dir hv]; exact zero_lt_one)
  rw [← hg.good.flow_smul d s t hn (rad_pos_iff.mpr hv)]
  simp only [rad_smul_dir]

theorem Weather.freq (hg : Weather g) (d) (ht : |t - s| ≤ 1) (hp : 0 < p)
    (hv : rad v.2 ∈ belt p n) :
    rad (flow g d s t v).2 ∈ belt p (n + 1) := by
  have hn := momentum_ne hp hv
  rw [hg.aim_eq d s t hn]
  change rad (_ • _) ∈ _
  rw [rad_smul, abs_of_nonneg (rad_nonneg _)]
  obtain ⟨hl, hr⟩ := hg.unit (v := aim v) d ht (rad_dir hn)
  refine belt_step hv ⟨?_, ?_⟩
  · simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hl (rad_nonneg v.2)
  · exact (mul_le_mul_of_nonneg_left hr (rad_nonneg _)).trans_eq (mul_comm _ _)

theorem shoot_cont (hg : Good g) (s) (hv : v.2 ≠ 0) :
    Continuous (shoot g v s) := by
  have h : Continuous (fun t => pack (shoot g v s t)) := continuous_iff_continuousAt.mpr
    (fun t => (hg.flow_deriv _ s t hv).continuousAt)
  have h' : Continuous (fun t => (shoot g v s t).1) := continuous_induced_rng.mpr h.fst
  exact h'.prodMk h.snd

end

/-! ## Bundle -/

variable [Request] [Design] [Scene] [Yard] [Kit]

/-- Properties of the model generator used for the Frame. -/
class Tailwind : Prop where
  calm : Ev (Weather Yard.dome)
  exactness : Ev (Harness.Exact opH sliceH)
  shape {p : Hy ℝ} (hp : Ev (1 ≤ p)) (t : Hy ℝ) :
    Shaped p (motor p t) (stamp Yard.dome 32 p t)
  err {p : Hy ℝ} (hp : Ev (1 ≤ p)) (t : Hy ℝ) {j : WaveIx} (hj : j.1 = .pos) :
    OMB .base 1 1 (hem p ⊚ block t j j - motor p t ⊚ hem p) 1
  off {p : Hy ℝ} (hp : Ev (1 ≤ p)) (t : Hy ℝ) {j i : WaveIx} (hj : j.1 = .pos)
      (hne : j ≠ i) :
    OMB .base 1 1 (hem p ⊚ block t j i) 1

theorem provideTailwind [BaseAPI] [TranslateAPI] [SnapAPI] [KernelAPI] [SpatAPI]
    [DoubleTheory] [Sparse] [YardOK] [FlowTheory] [ShortTheory]
    [Stage] [Harness.Path] [Soft.Geo.Match] :
    Tailwind where
  calm := weather YardOK.ray_dome
  exactness := Harness.Path.tension.regular
  shape := shaped_motor
  err := hem_err
  off := hem_off

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Front.Loom.provideTailwind

variable [Tailwind] [BaseAPI] [TranslateAPI] {p R s t : Hy ℝ}

theorem engine (hp : Ev (0 < p)) :
    Ev (Engine (chassis p) (motor p)) :=
  (hp.and Tailwind.exactness).mono fun h => motor_engine h.1 h.2

theorem aligned_motor [FlowTheory] (hp : Ev (1 ≤ p)) (R : Hy ℝ)
    {v : Hy Point} (hv : Ev (rad v.2 ∈ belt p 30)) (ht : Ev (|t-s| ≤ 1)) :
    Aligned p R (fun z => (shoot Yard.dome v s z).1)
      (fun z => leftMomentum (shoot Yard.dome v s z)) t (motor p t) := by
  have hp0 := hp.mono (lt_of_lt_of_le zero_lt_one)
  have h : Ev (rad (shoot Yard.dome v s t).2 ∈ belt p 31) := by
    filter_upwards [Tailwind.calm, hp0, hv, ht] with _ hw hp hv ht
    exact hw.freq _ ht hp hv
  refine ⟨(engine hp0).mono (·.self t), ⟨_, Tailwind.shape hp t, ?_⟩, ?_⟩
  · filter_upwards [Tailwind.calm, hp0, hv, h] with _ hw hp hv h
    exact shoot_match hw.good hp (momentum_ne hp hv) h
  · exact belt_bound hp0 32 (h.mono fun h => norm_in ((left_rad _).symm ▸ h))

end

section

open RM Micro Ultra Action WGeo
open scoped ComplexConjugate

/-! ## Model evolution

The propagator is unitary, exact identity off the finite spectral block.
To solve we use the general finite linear propagator `Micro.prop`.
-/

/-- Generator, with factor -i. -/
abbrev spunGen (H : ℝ → Op) (t : ℝ) : Micro.Op Note Note :=
  (-Complex.I) • (H t).run

/-- Evolve from s to t. -/
def fly (H : ℝ → Op) (t s : ℝ) : Op := MatOp.pack (prop (spunGen H) t s)

variable {S : Set Note} {H : ℝ → Op}

namespace Engine

attribute [irreducible] fly

theorem out (h : Engine S H) (t) : OutSupp S (H t).run := by
  refine .of_write fun u i hi => ?_
  have z : (H t).col i = 0 := funext fun _ => by
    by_contra hn
    exact hi (h.deck _ hn).2
  rw [MatOp.ap_eq, h.self, z]
  simp

theorem generates (h : Engine S H) : FGenOn Set.univ S (spunGen H) where
  interval := isPreconnected_univ
  finite := h.finite
  box {t} _ := by
    refine Micro.Box.smul ⟨?_, h.out _⟩ _
    simpa only [← MatOp.run_dag, h.self] using (h.out t).adjoint
  cont i j := by
    simp only [spunGen, mat_smul, MatOp.mat_run]
    exact (continuous_const.mul (h.cont ..)).continuousOn

variable (h : Engine S H)
include h

theorem run (t s) : (fly H t s).run = prop (spunGen H) t s := by
  have b := (h.generates.prop_sub_box (s := s) (t := t) trivial trivial).boxed h.finite h.finite
  have e := MatOp.run_pack (prop (spunGen H) t s - LinearMap.id)
  rw [b.adj_adj, map_sub, ← MatOp.run_one, MatOp.pack_run] at e
  rw [MatOp.run_sub] at e
  rw [fly]; exact sub_left_inj.mp e

theorem delta (t s u) : Supported S (fly H t s u - u) := by
  rw [h.run]
  exact (h.generates.prop_sub_box (s := s) (t := t) trivial trivial).out.write u

theorem start (s u) : fly H s s u = u := by rw [h.run, prop_self, LinearMap.id_apply]

theorem comp (t z s u) : fly H t z (fly H z s u) = fly H t s u := by
  rw [h.run, h.run, h.run, ← LinearMap.comp_apply, h.generates.comp trivial trivial trivial]

theorem path (s u) : PathDerivOn Set.univ (fun t => fly H t s u)
    (fun t => (-Complex.I) • H t (fly H t s u)) := by
  simp only [h.run]
  exact h.generates.prop_deriv trivial _

theorem der (t s u i) :
    HasDerivAt (fun r => fly H r s u i) (-Complex.I * H t (fly H t s u) i) t :=
  hasDerivWithinAt_univ.mp (h.path s u i t trivial)

theorem cd (s u i) : ContDiff ℝ 1 (fun r => fly H r s u i) :=
  contDiff_one_iff_deriv.mpr
    ⟨fun _ => (h.der ..).differentiableAt, by
      rw [show deriv _ = _ from funext fun t => (h.der t s u i).deriv]
      exact (continuous_apply i).comp (continuousOn_univ.mp
        (h.generates.cont_apply (h.path s u).continuousOn))⟩

variable {u v : Line}

theorem finite_fly (hu : FinSupp u) (t s) : FinSupp (fly H t s u) := by
  simpa using ((h.delta t s u).finSupp h.finite).add hu

theorem colFin (t s) : (fly H t s).ColFin := fun i => by
  rw [← MatOp.ap_unit]; exact h.finite_fly (FinSupp.unit i) t s

theorem trail (hu : FinSupp u) (t s) :
    Trail t (fun z => fly H z s u) ((-Complex.I) • H t (fly H t s u)) := by
  let v z := fly H z s u - u
  have a : Trail t v ((-Complex.I) • H t (fly H t s u)) := by
    have := h.finite.fintype
    rw [← (((h.out t).write _).smul (-Complex.I)).sum_unit]
    have e : v = fun z => ∑ i : S, v z i • unit i.1 :=
      funext fun z => (h.delta z s u).sum_unit.symm
    rw [e]
    refine Trail.sum _ (fun i _ => ?_)
    simpa only [smul_zero, add_zero] using!
      (Trail.const (FinSupp.unit i.1)).smul ((h.der t s u i.1).sub_const (u i.1))
  simpa [v] using a.add (.const hu)

theorem isometry (hu : FinSupp u) (hv : FinSupp v) (t s) :
    pair (fly H t s u) (fly H t s v) = pair u v := by
  let f z := pair (fly H z s u) (fly H z s v)
  have hf (z) : HasDerivAt f 0 z := by
    have g := (h.trail hu z s).pair_der (h.trail hv z s)
    rw [pair_smul_left, pair_smul_right, pair_move _ (h.finite_fly hu z s), h.self, map_neg,
        Complex.conj_I, neg_neg, neg_mul, add_neg_cancel] at g
    exact g
  change f t = _
  rw [is_const_of_deriv_eq_zero (fun z => (hf z).differentiableAt) (fun z => (hf z).deriv) t s]
  simp [f, h.start]

theorem move (hu : FinSupp u) (hv : FinSupp v) (t s) :
    pair u (fly H t s v) = pair (fly H s t u) v := by
  rw [← h.isometry hu (h.finite_fly hv t s) s t, h.comp, h.start]

theorem dag (t s) : (fly H t s)† = fly H s t := by
  refine MatOp.ext fun i j => ?_
  have e := h.move (FinSupp.unit i) (FinSupp.unit j) s t
  rw [pair_unit_left, pair_unit_right, MatOp.ap_unit, MatOp.ap_unit] at e
  exact e.symm

theorem rowFin (t s) : (fly H t s).RowFin := by
  rw [← h.dag]; exact (h.colFin s t).dag

theorem cost (hu : FinSupp u) (t s) :
    wnorm 1 (fly H t s u) = wnorm 1 u := by
  refine (sq_eq_sq₀ (wnorm_nonneg ..) (wnorm_nonneg ..)).mp (Complex.ofReal_injective ?_)
  rw [← ((h.finite_fly hu t s).fits 1).pair_self, ← (hu.fits 1).pair_self,
      h.isometry hu hu]

theorem mbd (t s) : MBd 1 1 (fly H t s) 1 := by
  refine .of_test fun u hu g => (((h.finite_fly hu t s).fits 1).ball_iff).mpr ?_
  rw [h.cost hu]
  exact g.wnorm_le

theorem mul (t z s) : fly H t z ⊚ fly H z s = fly H t s := by
  rw [MatOp.mul_eq, h.run, h.run, h.generates.comp trivial trivial trivial, fly]

theorem ident (s) : fly H s s = 1 :=
  MatOp.run_inj (by rw [h.run, prop_self, MatOp.run_one])

theorem tone {B : Set ℝ} (hB : S ⊆ notes B) (hu : Tone B u) (t s) :
    Tone B (fly H t s u) := by
  intro i hi
  by_cases e : i ∈ S
  · exact hB e
  · have z : fly H t s u i = u i := sub_eq_zero.mp (h.delta t s u i e)
    exact hu (z ▸ hi)

end Engine

/-! ## Positive packets -/

abbrev sail [KitPt] (p t s) := fly (motor p) t s

open WGeo.Ray

namespace Coil
variable [KitPt]

def reel (c : Coil) (p s t : ℝ) := sail p t s ⊚ c.mat

/-- Synthesis columns: evolve then apply a final spectral cutoff. -/
def sheet (c : Coil) (p s t : ℝ) := hem p ⊚ c.reel p s t

variable (c : Coil) (p s t : ℝ)

theorem reel_col (j) : (c.reel p s t).col j = sail p t s (c.mat.col j) :=
  MatOp.mul_col ..

theorem sheet_col (j) :
    (c.sheet p s t).col j = hem p (sail p t s (c.mat.col j)) := by
  rw [sheet, MatOp.mul_col, reel_col]

theorem sheet_get (i j) :
    (c.sheet p s t).get i j = shadeVal 20 p i * sail p t s (c.mat.col j) i := by
  change (c.sheet p s t).col j i = _
  rw [sheet_col, hem, veil_ap]

attribute [irreducible] reel sheet

variable {p}

theorem sheet_tone (hp : 0 < p) (j) :
    Tone (belt p 21) ((c.sheet p s t).col j) := by
  rw [sheet_col]
  exact veil_tone hp 20 _

variable (h : Engine (chassis p) (motor p))
include h

theorem sheet_cd (i j) : ContDiff ℝ 1 (fun r => (c.sheet p s r).get i j) := by
  simp only [sheet_get]
  exact contDiff_const.mul (h.cd ..)

/-- i times the derivative. -/
def sheetSlope (p s t : ℝ) := (hem p ⊚ motor p t) ⊚ c.reel p s t

theorem sheet_der (i j) :
    HasDerivAt (fun r => (c.sheet p s r).get i j)
      (-Complex.I * (c.sheetSlope p s t).get i j) t := by
  simp only [sheet_get, sheetSlope, MatOp.mul_get, hem, veil_eq, MatOp.diag_mul_ap,
    MatOp.diag_ap, reel_col]
  rw [mul_left_comm]
  exact (h.der ..).const_mul _

variable (hc : c.Spans p)
include hc

theorem reel_mbd : MBd 1 1 (c.reel p s t) 1 := by
  rw [reel]
  simpa using (h.mbd t s).mul hc.norm

theorem sheet_mbd : MBd 1 1 (c.sheet p s t) 1 := by
  rw [sheet]
  simpa using (veil_mbd 20 p).mul (c.reel_mbd s t h hc)

variable [BaseAPI]

theorem cross (hp : 0 < p) (z) :
    c.sheet p s t ⊚ (c.sheet p s z)† = hem p ⊚ (sail p t z ⊚ hem p) := by
  rw [sheet, sheet, reel, reel, sail, sail, sail, hem, MatOp.dag_mul, dag_veil,
    MatOp.dag_mul, h.dag]
  refine MatOp.ext_col fun q => ?_
  have band : Tone (belt p 34) ((veil 20 p : Op).col q) := by
    rw [← MatOp.ap_unit]
    exact (veil_tone hp 20 _).mono (belt_mono hp (by decide))
  simp only [MatOp.mul_col]
  rw [MatOp.mul_ap_finSupp (Set.toFinite _), MatOp.mul_ap_finSupp (Set.toFinite _),
      MatOp.mul_ap_finSupp (band.fin bddAbove_Icc),
      hc.resolves (h.tone Set.Subset.rfl band _ _), h.comp]

theorem tight (hp : 0 < p) :
    c.sheet p s t ⊚ (c.sheet p s t)† = MatOp.diag (fun i => rakeDiag p i.1) := by
  rw [c.cross _ _ h hc hp, sail, h.ident, MatOp.one_mul, hem, veil_eq, MatOp.diag_mul_diag]
  congr 1
  funext i
  rw [Pi.mul_apply, rakeDiag, shadeVal, visor20, sq, Complex.ofReal_mul]

end Coil

namespace Coil

/-- Reference phase point at launch. -/
def prow (c : Coil) (p : ℝ) (j : Fin c.n) : Point :=
  (c.y j, rightAt (c.y j) (c.launch p j))

/-- Positive ray labels. -/
abbrev track (c : Coil) (g : Ray.Metric) (p s t : ℝ) (j : Fin c.n) :=
  shoot g (c.prow p j) s t

variable {p : ℝ} (c : Coil)

theorem prow_left (p j) : leftMomentum (c.prow p j) = c.launch p j := left_right ..

theorem prow_freq (hp : 0 < p) (j) : rad (c.prow p j).2 ∈ belt p 40 := by
  rw [← left_rad, prow_left]
  exact radial_in (c.launch_mem hp j)

theorem prow_ne (hp : 0 < p) (j) : (c.prow p j).2 ≠ 0 :=
  momentum_ne hp (c.prow_freq hp j)

theorem track_freq [FlowTheory] {g : Ray.Metric} (hg : Weather g)
    (hp : 0 < p) {s t} (ht : |t-s| ≤ 1) (j) :
    rad (c.track g p s t j).2 ∈ belt p 41 :=
  hg.freq _ ht hp (c.prow_freq hp j)

end Coil

/-! ## Packet propagation -/

variable [Request] [Design] [Scene] {p R s t : Hy ℝ} {u : Hy Line}

/-- Packet moment estimates; right-frame labels. -/
abbrev Packet (p R : Hy ℝ) (v : Hy Point) (u : Hy Line) :=
  Spool p R v.1 (leftMomentum v) u

variable {v : Hy Point}

theorem Packet.eq {v' : Hy Point} {u' : Hy Line} (h : Packet p R v u)
    (hv : Ev (v = v')) (hu : Ev (u = u')) :
    Packet p R v' u' :=
  (h.congr hu).shift_by (fun _ => .of_le (.of_forall (norm_nonneg _))
    (hv.mono (fun e => by beta_reduce; rw [e, sub_self, norm_zero]; exact zero_le_one)))

variable {c : Hy Coil}

theorem belt_far (hs : RakeScale p R) (hv : Ev (rad v.2 ∈ belt p 24))
    {w : Hy Point} (hw : ¬ Ev (rad w.2 ∈ belt p 30)) :
    1 ≺[faint] rakeWidth p R * ‖leftMomentum w - leftMomentum v‖ := by
  have e : Ev (p / 2^26 ≤ ‖leftMomentum w - leftMomentum v‖) := by
    filter_upwards [hs.p_pos, hv, ev_not.mpr hw] with _ hp hv hw
    by_contra! g
    rw [← left_rad] at hv hw
    have h1 := radial (leftMomentum w - leftMomentum v)
    have h2 := rad_add_le (leftMomentum w - leftMomentum v) (leftMomentum v)
    rw [sub_add_cancel] at h2
    have h3 := rad_sub_le (leftMomentum w) (leftMomentum w - leftMomentum v)
    rw [sub_sub_cancel] at h3
    apply hw
    constructor <;> linarith only [g,h1,h2,h3,hp,hv.1,hv.2]
  aprice [hs.p_pos,hs.R_pos,hs.high,e]

theorem prow_packet [BaseAPI] [TranslateAPI] (hc : Charged p R c) (hs : RakeScale p R)
    (j : [UIdx] → Fin c.n) : Packet p R (c.prow p j) (c.mat.col j) := by
  unfold Packet
  simp only [Coil.prow_left]
  exact hc.launch hs j

theorem Packet.hem_ap [BaseAPI] [KernelAPI] [TranslateAPI] [SnapAPI] [SpatAPI]
    (hu : Packet p R v u) (hs : RakeScale p R) :
    Packet p R v (hem p u) :=
  Wrapped.veil_ap (g := id) hu (taut hs) 20
variable [Kit] [Yard] [Tailwind] [BaseAPI] [KernelAPI] [TranslateAPI] [SnapAPI] [FlowTheory]

theorem move_packet (hs : RakeScale p R) (ht : Ev (|t-s| ≤ R))
    (hv : Ev (rad v.2 ∈ belt p 30)) (hu : Packet p R v u) :
    Packet p R (shoot Yard.dome v s t) (sail p t s u) := by
  have he := engine hs.p_pos
  refine propagate (s := s) (t := t) (f := fun z => sail p z s u)
    (y := fun z => (shoot Yard.dome v s z).1)
    (ξ := fun z => leftMomentum (shoot Yard.dome v s z))
    (taut hs) (by aprice [ht]) ?_ ?_
  · intro z hz
    have e : Ev (|z-s| ≤ 1) := by
      filter_upwards [ht, hs.R_le, hz] with _ h h' e
      exact (Set.abs_sub_left_of_mem_uIcc e).trans (h.trans h')
    refine ⟨_, _, aligned_motor (taut hs).1 R hv e,
      (he.and hu.fin).mono (fun h => h.1.trail h.2 z s), ?_⟩
    exact .of_forall (by intro _; rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul])
  · exact Packet.eq (v' := shoot Yard.dome v s s) hu
      (by
        filter_upwards [Tailwind.calm, hs.p_pos, hv] with _ h hp hv
        exact (h.good.flow_self _ s (momentum_ne hp hv)).symm)
      (he.mono (fun h => (h.start s u).symm))

variable [SpatAPI]

theorem exterior (hc : Charged p R c) (hs : RakeScale p R)
    (ht : Ev (|t-s| ≤ R)) (j : [UIdx] → Fin c.n)
    (hj : ¬ Ev (rad (c.prow p j).2 ∈ belt p 30)) :
    Ash ((c.sheet p s t).col j) := by
  refine hc.ash_test (hs.p_pos.mono (fun hp =>
    (c.sheet_tone s t hp j).mono (belt_mono hp (by decide)))) ?_
  intro k
  let f : Hy Line := hem p (c.mat.col k)
  have band : Ev (Tone (belt p 21) f) := hs.p_pos.mono (fun hp => veil_tone hp 20 _)
  have pf := Packet.hem_ap (prow_packet hc hs k) hs
  have he := engine hs.p_pos
  have e : Ev (pair (c.mat.col k) ((c.sheet p s t).col j) =
      pair (sail p s t f) (c.mat.col j)) := by
    filter_upwards [hc.spans, he, band] with _ h g b
    rw [Coil.sheet_col, ← g.move (b.fin bddAbove_Icc) ((h.tone j).fin bddAbove_Icc)]
    rw [pair_move _ ((h.tone k).fin bddAbove_Icc), hem, dag_veil]
  by_cases hf : Ash f
  · have low : Ev (‖pair (c.mat.col k) ((c.sheet p s t).col j)‖ ≤ wnorm 1 f) := by
      filter_upwards [hc.spans, he, hf.1, e] with _ h g hf e
      rw [e]
      have a := ((g.mbd s t).bd.ap (hf.fits 1).self).pair_le_one (h.ball j)
      rwa [one_mul, mul_one] at a
    aprice [low, hf.2]
  · have hz : Ev (rad (c.prow p k).2 ∈ belt p 23) := by
      filter_upwards [belt_loc hs pf 21 band hf] with _ h
      rw [← left_rad]
      exact radial_in h
    have ht' : Ev (|s-t| ≤ R) := ht.mono fun h => (abs_sub_comm _ _).trans_le h
    have hz' : Ev (rad (c.track Yard.dome p t s k).2 ∈ belt p 24) := by
      filter_upwards [Tailwind.calm, ht', hs.R_le, hs.p_pos, hz] with _ h ht hr hp hz
      exact h.freq _ (ht.trans hr) hp hz
    have low := (move_packet hs ht'
      ((hs.p_pos.and hz).mono fun h => belt_mono h.1 (by decide) h.2) pf).sep
      (prow_packet hc hs j) (belt_far hs hz' hj)
    have en := e.mono fun h => congrArg norm h
    aprice [en, low]

/-- Moment estimates on propagated packets. -/
theorem sheet_packet (hc : Charged p R c) (hs : RakeScale p R)
    (ht : Ev (|t-s| ≤ R)) (j : [UIdx] → Fin c.n) :
    Packet p R (c.track Yard.dome p s t j) ((c.sheet p s t).col j) := by
  by_cases hz : Ev (rad (c.prow p j).2 ∈ belt p 30)
  · simp only [Coil.sheet_col]
    exact Packet.hem_ap (move_packet hs ht hz (prow_packet hc hs j)) hs
  · have band := hs.p_pos.mono (fun hp => c.sheet_tone s t hp j)
    refine (exterior hc hs ht j hz).spool (belt_tuned (taut hs).1 21 band) hs ?_
    have g : Ev (‖leftMomentum (c.track Yard.dome p s t j)‖ ∈ belt p 42) := by
      filter_upwards [Tailwind.calm, hs.p_pos, ht, hs.R_le] with _ h hp ht hr
      apply norm_in
      rw [left_rad]
      exact c.track_freq h hp (ht.trans hr) j
    aprice [belt_bound hs.p_pos 42 g, hs.p_poly]

end

open RM Micro Ultra Action WGeo

variable [Request] [Design] [Scene] [Kit] [Yard] [Tailwind] [BaseAPI] [TranslateAPI]

/-- Half-wave error of the model synthesis matrix, one cell. -/
theorem sheet_err {p : Hy ℝ} (hp : Ev (1 ≤ p)) {c : Hy Coil}
    (hc : Ev (c.Spans p)) (s t : Hy ℝ) (i : WaveIx) {j : WaveIx} (hj : j.1 = .pos) :
    OMB .base 1 1 (block t i j ⊚ c.sheet p s t -
      if i = j then c.sheetSlope p s t else 0) 1 := by
  have he := engine (hp.mono (lt_of_lt_of_le zero_lt_one))
  have hr : OMB .base 1 1 (c.reel p s t) 1 :=
    ⟨1, (he.and hc).mono (fun h => c.reel_mbd s t h.1 h.2), by ugrow []⟩
  by_cases eq : i = j
  · subst i
    have h := (Tailwind.err hp t hj).dag_one.mul hr
    simp only [one_mul] at h
    refine h.congr ?_
    filter_upwards [Tailwind.exactness, he] with _ h e
    rw [MatOp.dag_sub, MatOp.dag_mul, MatOp.dag_mul, block_self h, e.self, MatOp.sub_mul,
        ite_eq_left rfl, Coil.sheetSlope, Coil.sheet, hem, dag_veil, veil_eq, MatOp.mul_diag_assoc]
  · have h := (Tailwind.off hp t hj (Ne.symm eq)).dag_one.mul hr
    simp only [one_mul] at h
    refine h.congr (Tailwind.exactness.mono fun h => ?_)
    rw [MatOp.dag_mul, block_self h, ite_eq_right eq, sub_zero, Coil.sheet, hem, dag_veil, veil_eq,
        MatOp.mul_diag_assoc]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom
