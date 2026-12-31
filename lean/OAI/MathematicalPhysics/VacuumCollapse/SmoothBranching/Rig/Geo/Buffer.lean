module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Flight.Cross.Both

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky.Flight
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.SatBound
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Geo.Buffer

open Stabilization

/-!
# Quantitative clearance of sight rays

Around an interior sight, neighboring launches give full flights with
uniform growth bounds. Not only do they avoid the closed interior of
the opposite sheet, but the distance is controlled below on the same
exponential budget. Use quantitative openness of the queried position
as a function of launch phase. Inverse costs follow directly by
symplecticity — no modulus of continuity of derivatives is needed.
-/

noncomputable section
set_option autoImplicit false

open SmoothBranching.Extensions
open scoped Ultra.Grow
open Stabilization.Branching Stabilization.Branching.Rig

open _root_.Set _root_.Filter Ultra
open Stabilization.Branching.Cal PRS Geometry SmoothBranching.Rig.Flight PRS.Flight Stabilization.Branching.Rig.Flight Bichar
open SmoothBranching.Cyl hiding face
open Stab.Port
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise FastInstances

/-! ## Small lift -/

section
open Metric
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma penalty {f : E → F} {x z v : E} {L : E →L[ℝ] F} {y : F} {a : ℝ}
    (hd : HasFDerivAt f L x) (hv : L v = -(f x - y)) (ha : 0 < a)
    (hm : IsLocalMin (fun x => ‖f x - y‖ + a * dist x z) x) :
    ‖f x - y‖ ≤ a * ‖v‖ := by
  let g (t : ℝ) := x + t • v
  have gz : g 0 = x := by simp [g]
  have gd : HasDerivAt g v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have gc := gz ▸ gd.continuousAt.tendsto
  have err := (hd.comp_hasDerivAt_of_eq 0 gd gz.symm).isLittleO
  by_contra! bad
  obtain ⟨c, hc, hlt⟩ := exists_between (sub_pos.mpr bad)
  have h := ((eventually_lt_nhds zero_lt_one).and
    ((gc.eventually hm).and (err.bound hc))).filter_mono
    (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨t, ht, t1, hm, he⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from
    self_mem_nhdsWithin).and h).exists
  rw [sub_zero, Function.comp_apply, Function.comp_apply, gz, hv, smul_neg, sub_neg_eq_add,
    Real.norm_of_nonneg ht.le] at he
  have h₁ : ‖f (g t) - y‖ ≤ c * t + (1-t) * ‖f x - y‖ := by
    rw [show f (g t) - y = f (g t) - f x + t • (f x - y) + (1-t) • (f x - y) by
      rw [sub_smul, one_smul]; abel]
    refine (norm_add_le ..).trans (add_le_add he ?_)
    rw [norm_smul, Real.norm_of_nonneg (sub_pos.mpr t1).le]
  have h₂ : dist (g t) z ≤ t * ‖v‖ + dist x z := by
    simpa [g, norm_smul, abs_of_pos ht] using dist_triangle (g t) x z
  linarith only [hm, h₁, mul_lt_mul_of_pos_left hlt ht, mul_le_mul_of_nonneg_left h₂ ha.le]

/-- Submersion lift with derivative right-inverse bound only.
Minimize missed distance plus a small multiple of displacement,
forcing zero miss by a directional test. -/
lemma nudge [ProperSpace E] {f : Hy (E → F)} {y : Hy F} {K : Hy ℝ} {z : Hy E}
    (hk : Ev (0 < K)) (hs : K * ‖f z - y‖ ≺ 1)
    (hd : ∀ x : Hy E, dist x z ≺ 1 → ∀ r : Hy F, ∃ v : Hy E,
      (‖v‖ ≲ K * ‖r‖) ∧ Ev (∃ L : E →L[ℝ] F, HasFDerivAt f L x ∧ L v = r)) :
    ∃ x : Hy E, dist x z ≺ 1 ∧ Ev (f x = y) := by
  by_cases h : Ev (f z = y)
  · exact ⟨z, by simp only [dist_self]; ugrow [], h⟩
  have hn := (ev_not.mpr h).mono fun h => norm_pos_iff.mpr (sub_ne_zero.mpr h)
  obtain ⟨e, hp, he, hv⟩ : ∃ e : Hy ℝ, Ev (0 < e) ∧ e ≺ 1 ∧
      Ev (‖f z - y‖ < e / K * e) := by
    exact ⟨Real.sqrt (Real.sqrt (K * ‖f z - y‖)), by ugrow [hs, hk, hn]⟩
  have hc : Ev (ContinuousOn f (closedBall z e)) := by
    refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
    obtain ⟨_, -, h⟩ := hd x
      (by ugrow [hx.mono mem_closedBall.mp, he, Ev.of_forall (dist_nonneg (x := x) (y := z))]) y
    exact h.mono fun ⟨_, hd, _⟩ => hd.continuousAt.continuousWithinAt
  have hm : Ev (∃ x, dist x z < e ∧
      IsLocalMin (fun x => ‖f x - y‖ + (e / K) * dist x z) x) := by
    filter_upwards [hp, hk, hc, hv] with i hp hk hc hv
    have hz : z ∈ closedBall z e := mem_closedBall_self hp.le
    obtain ⟨x, -, hm⟩ := (isCompact_closedBall z e).exists_isMinOn ⟨_, hz⟩
      (f := fun x => ‖f x - y‖ + (e / K) * dist x z)
      ((hc.sub continuousOn_const).norm.add
        (continuousOn_const.mul ((continuous_id.dist continuous_const).continuousOn)))
    have hh := hm hz
    simp only [mem_ofPred_eq, dist_self, mul_zero, add_zero] at hh
    have hi := (((le_add_of_nonneg_left (norm_nonneg _)).trans hh).trans_lt hv)
    have hi := lt_of_mul_lt_mul_left hi (div_pos hp hk).le
    exact ⟨x, hi, hm.isLocalMin (closedBall_mem_nhds_of_mem hi)⟩
  obtain ⟨x, hx⟩ := ev_exists.mp hm
  have hn' : dist x z ≺ 1 := by ugrow [hx.left, he, Ev.of_forall (dist_nonneg (x := x) (y := z))]
  refine ⟨x, hn', ?_⟩
  obtain ⟨v, hv, hl⟩ := hd x hn' (-(f x - y))
  simp only [norm_neg] at hv
  have hq : Ev (‖f x - y‖ ≤ (e/K) * ‖v‖) := by
    filter_upwards [hp, hk, hl, hx.right] with i hp hk hl hm
    obtain ⟨_, hd, hl⟩ := hl
    exact penalty hd hl (div_pos hp hk) hm
  have : Ev (‖f x - y‖ = 0) := by ugrow [hq, he, hv]
  exact this.mono fun h => sub_eq_zero.mp (norm_eq_zero.mp h)

end

/-! ## Costs for a fan of rays -/

structure Fan (g : Fabric) (v₀ : Sky) (B ν : ℝ) : Prop where
  bp : 0 < B
  nonneg : 0 ≤ ν
  rays : ∀ᶠ v in 𝓝 v₀, ∀ q, through g v q ∧ Bounds B ν (met g) v.1 v.2 q

/-- Radius and cost orders, now as functions of absolute slice. -/
abbrev R (q : ℝ) := 1 + |q|
def D (ν q : ℝ) := R q ^ ν

lemma R_pos (q) : 0 < R q := add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)
lemma D_pos (ν q) : 0 < D ν q := Real.rpow_pos_of_pos (R_pos q) _

variable {g : Fabric} {v₀ : Sky} {B ν : ℝ} {v : Hy Sky} {q : Hy ℝ}

namespace Fan

lemma pow_same {x y : Hy ℝ} (hn : 0 ≤ ν)
    (hx : Ev (0 ≤ x)) (hy : Ev (0 ≤ y)) (h : x ≐ y) :
    x ^ ν ≐ y ^ ν := by
  have mono {x y : Hy ℝ} (hx : Ev (0 ≤ x)) (hy : Ev (0 ≤ y)) (h : x ≲ y) :
      x ^ ν ≲ y ^ ν := by
    obtain ⟨C, hc, h⟩ := h
    refine ⟨_, Real.rpow_pos_of_pos hc ν, ?_⟩
    filter_upwards [hx, hy, h] with i hx hy h
    rw [abs_of_nonneg hx, abs_of_nonneg hy] at h
    rw [abs_of_nonneg (Real.rpow_nonneg hx _), abs_of_nonneg (Real.rpow_nonneg hy _),
      ← Real.mul_rpow hc.le hy]
    exact Real.rpow_le_rpow hx h hn
  exact ⟨mono hx hy h.1, mono hy hx h.2⟩

variable (F : Fan g v₀ B ν) (hv : Near (𝓝 v₀) v)
include F hv

lemma launch : Ev (0 < rad v.1) ∧ rad v.1 ≐ 1 := by
  have hp : 0 < rad v₀.1 := rad_pos_iff.mpr (by
    simpa [Sky.phase, Sky.t] using (F.rays.self_of_nhds 0).1.start)
  have h := hv.fst.map_nhds continuous_rad.continuousAt
  have h' := near_nhds_iff.mp h
  simp only [Real.dist_eq] at h'
  ugrow [h', hp]

lemma elapsed (q : Hy ℝ) : rad v.1 + |q - v.1 0| ≐ R q := by
  unfold R
  have ht : Ev (|v.1 0| ≤ rad v.1) :=
    .of_forall ((norm_le_pi_norm v.1 0).trans (norm_le_rad _))
  ugrow [F.launch hv, ht]

lemma pass (q : Hy ℝ) : Ev (through g v q ∧ Bounds B ν (met g) v.1 v.2 q) :=
  (hv.ev F.rays).mono fun h => h _

lemma radius (q : Hy ℝ) : Ev (0 < rad (atQ g v q).1) ∧ rad (atQ g v q).1 ≐ R q := by
  have h := F.pass hv q
  change Ev (0 < rad (pos (met g) v.1 v.2 q)) ∧ rad (pos (met g) v.1 v.2 q) ≐ R q
  ugrow [F.elapsed hv q, F.bp, h.mono (fun h => h.2.upper), h.mono (fun h => h.2.lower),
    (F.launch hv).1]

lemma exponential (q : Hy ℝ) : Real.exp (ν * age v.1 q) ≐ D ν q := by
  have hn : Ev (0 < 1 + |q - v.1 0| / rad v.1) :=
    (F.launch hv).1.mono fun h => by positivity
  have he : Ev (Real.exp (ν * age v.1 q) = (1 + |q - v.1 0| / rad v.1)^ν) :=
    hn.mono fun h => by rw [age, mul_comm, Real.rpow_def_of_pos h]
  have hw : (1 + |q - v.1 0| / rad v.1)^ν ≐ D ν q :=
    pow_same F.nonneg (hn.mono le_of_lt) (.of_forall (R_pos q).le)
      (by ugrow [F.launch hv, F.elapsed hv q])
  ugrow [he, hw]

/-! ## Lifting a small positional change -/

abbrev A (g : Fabric) (v : Sky) (q : ℝ) := phaseD (ray (met g)) v.t v.phase q

lemma momentum (q : Hy ℝ) (w : Hy Phase) :
    ‖(A g v q w).2‖ ≲ (D ν q / R q) * ‖w‖ := by
  have hf : Ev (‖(A g v q w).2‖ * rad (atQ g v q).1 ≤
      cost B ν v.1 q * phaseNorm v.1 w) :=
    (F.pass hv q).mono fun h => (le_add_of_nonneg_left
      (div_nonneg (norm_nonneg _) (rad_nonneg _))).trans (h.2.flow w)
  have hn : phaseNorm v.1 w ≲ ‖w‖ := by
    unfold phaseNorm
    ugrow [F.launch hv, Ev.of_forall (norm_fst_le w), Ev.of_forall (norm_snd_le w)]
  unfold cost at hf
  ugrow [hf, hn, F.radius hv q, F.exponential hv q]

section
omit F hv

lemma onto {w : Sky} {t : ℝ} (h : through g w t) : Function.Surjective (A g w t) := by
  refine LinearMap.surjective_of_injective (f := (A g w t).toLinearMap) ?_
  have e := h.lives.comp_phaseD (lives_refl h.lives.start)
  rw [phaseD_self] at e
  exact Function.LeftInverse.injective (fun u => DFunLike.congr_fun e u)

def J (w : Phase) : Phase := (-w.2, w.1)

lemma norm_J (w : Phase) : ‖J w‖ = ‖w‖ := by simp [J, Prod.norm_def, max_comm]

lemma lower_J (w : Phase) : ‖w‖^2 ≤ dtaut (J w) w := by
  change _ ≤ w.1 ⬝ᵥ w.1 - w.2 ⬝ᵥ (-w.2)
  rw [dotProduct_neg, sub_neg_eq_add, ← rad_sq, ← rad_sq, Prod.norm_def]
  rcases max_choice ‖w.1‖ ‖w.2‖ with h|h <;> rw [h] <;>
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_le_rad _) _).trans ?_
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

/-- Costing the change w in launch phase needed for a prescribed change
in position only at the query time. Just the momentum response to a
change of launch data suffices, by symplecticity. -/
lemma price {v : Sky} {w : Phase} {r : V 3} {q : ℝ} (h : through g v q)
    (he : A g v q w = (r, 0)) :
    ‖w‖^2 ≤ ‖dotProductB (n := Fin 3)‖ * ‖(A g v q (J w)).2‖ * ‖r‖ := by
  refine (lower_J w).trans ?_
  rw [← h.lives.symplectic, he]
  simp only [dtaut, taut, zero_dotProduct, sub_zero]
  have p := dotProductB.le_opNorm₂ (A g v q (J w)).2 r
  rw [dotProductB_apply, Real.norm_eq_abs] at p
  exact (le_abs_self _).trans p

end

lemma preimage (q : Hy ℝ) (r : Hy (V 3)) : ∃ w : Hy Phase,
    ‖w‖ ≲ D ν q / R q * ‖r‖ ∧ Ev (A g v q w = (r, 0)) := by
  have ht := (F.pass hv q).left
  obtain ⟨w, hw⟩ := ev_exists.mp (ht.mono fun h => onto h (r, 0))
  refine ⟨w, ?_, hw⟩
  have hp := F.momentum hv q (J w)
  simp only [norm_J] at hp
  ugrow [hp, (ht.and hw).mono (fun h => price h.1 h.2)]

lemma reach {y : Hy (V 3)}
    (hy : (D ν q / R q) * ‖(ray (met g) v.t v.phase q).1 - y‖ ≺ 1) :
    ∃ w : Hy Sky, Near (𝓝 v₀) w ∧ Ev ((atQ g w q).1 = tx q y) := by
  have near {x : Hy Phase} (hx : dist x v.phase ≺ 1) :
      Near (𝓝 v₀) (Sky.ofPhase v.t x) := by
    have ht := hv.map_nhds Sky.continuous_t.continuousAt
    have hp := hv.map_nhds Sky.continuous_phase.continuousAt
    have hx' : Near (𝓝 v₀.phase) x :=
      hp.trans_dist ((near_zero_iff.mpr hx).congr (.of_forall (dist_comm ..)))
    have h := (ht.prodMk hx').map_nhds Sky.phaseCLE.symm.continuous.continuousAt
    rwa [Sky.phaseCLE_symm, Sky.ofPhase_phase] at h
  suffices hex : ∃ x : Hy Phase, dist x v.phase ≺ 1 ∧ Ev ((ray (met g) v.t x q).1 = y) by
    obtain ⟨x, hx, he⟩ := hex
    refine ⟨_, near hx, he.mono fun h => ?_⟩
    change tx q (ray _ _ _ _).1 = _
    rw [Sky.t_ofPhase, Sky.phase_ofPhase, h]
  refine nudge (f := fun x => (ray (met g) v.t x q).1)
    (.of_forall (div_pos (D_pos ν q) (R_pos q))) hy ?_
  intro x hx r
  obtain ⟨w, hw, hl⟩ := F.preimage (near hx) q r
  refine ⟨w, hw, ?_⟩
  filter_upwards [hl, (F.pass (near hx) q).left] with i hl ht
  simp only [A, through, Sky.t_ofPhase, Sky.phase_ofPhase] at hl ht
  exact ⟨_, (phaseD_deriv ht.lives.cd1).fst, congrArg Prod.fst hl⟩

/-! ## Changing the query time -/

def Speed (g : Fabric) (C : ℝ) : Prop :=
  ∀ v, (∀ q, through g v q) → ∀ q q',
    dist (atQ g v q').1 (atQ g v q).1 ≤ C * |q'-q|

omit F hv in
lemma speed {p : ℕ} (hl : Live g) (he : Echo p g) (hp : 0 < p) :
    ∃ C, Speed g C := by
  let U : Set (V 4) := band 0 (0 + Cyl.shift p)
  have reg : ∀ x ∈ U, Regular (met g) x :=
    fun x hx => hl x (band_subset_X _ _ hx)
  have hc : ContinuousOn (met g) U :=
    fun x hx => (reg x hx).cd.continuousAt.continuousWithinAt
  obtain ⟨C, -, h⟩ := exists_uniform_speed ((isCompact_band ..).image_of_continuousOn hc)
    (forall_mem_image.mpr fun x hx => (reg x hx).sliced)
  have hb {x} (hx : x ∈ X) {k : V 3} (hk : k ≠ 0) : ‖tang (met g x) k‖ ≤ C := by
    obtain ⟨m, hm⟩ := exists_dy_mem_band hx 0 (Int.natCast_pos.mpr hp)
    have hm : met g x ∈ met g '' U :=
      ⟨_, hm, congrArg EAlg.mat (he.int_mul m x)⟩
    simpa [tang] using subset_of_mem_nhdsSet h hm _ (tang_null (hl _ hx).sliced hk).le
  refine ⟨C, fun v ht q q' => ?_⟩
  have hd (t : ℝ) : HasDerivAt (fun q => (atQ g v q).1)
      (tang (met g (atQ g v t).1) (atQ g v t).2) t := by
    rw [← Sky.tx_phase (atQ g v t)]
    exact (Sky.LivesTo.deriv (ht t).lives).fst
  rw [dist_eq_norm_sub]
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun q => (atQ g v q).1)
    (f' := fun t => tang (met g (atQ g v t).1) (atQ g v t).2)
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t _ => hb (ht t).finish (ht t).lives.finish.2) (mem_univ _) (mem_univ _)

lemma reach_event {C : ℝ} (hs : Speed g C) (y : Hy (V 4))
    (hy : D ν q * dist (atQ g v q).1 y ≺ R q) :
    ∃ w : Hy Sky, Near (𝓝 v₀) w ∧ Ev ((atQ g w (y 0)).1 = y) := by
  let q' : Hy ℝ := y 0
  have ht : Ev (|q'-q| ≤ dist (atQ g v q).1 y) :=
    .of_forall (by
      intro; rw [dist_comm, dist_eq_norm_sub]; exact norm_le_pi_norm (y - (atQ g v q).1) 0)
  have hm : Ev (1 ≤ D ν q) :=
    .of_forall (Real.one_le_rpow (le_add_of_nonneg_right (abs_nonneg q)) F.nonneg)
  have hd : q'-q ≺ R q := by ugrow [ht, hy, hm]
  have hr : R q' ≐ R q := by unfold R at hd ⊢; ugrow [hd]
  have hk : D ν q' ≐ D ν q :=
    pow_same F.nonneg (.of_forall (R_pos _).le) (.of_forall (R_pos _).le) hr
  have he : Ev (‖(ray (met g) v.t v.phase q').1 - sp y‖ ≤
      C * |q'-q| + dist (atQ g v q).1 y) := by
    refine (hv.ev F.rays).mono fun h => ?_
    calc
      _ ≤ dist (atQ g v q').1 y := by
        have := norm_sp_le ((atQ g v q').1 - y)
        simpa only [dist_eq_norm_sub, sp_sub, atQ, Sky.atTime, Sky.ofPhase, sp_tx] using this
      _ ≤ _ := (dist_triangle _ (atQ g v q).1 _).trans
        (add_le_add (hs _ (fun q => (h q).1) _ _) le_rfl)
  obtain ⟨w, hw, he⟩ := F.reach (q := q') (y := sp y) hv (by ugrow [hy, ht, he, hr, hk])
  exact ⟨w, hw, he.mono fun h => h.trans (tx_sp _)⟩

/-- Quantitative avoidance, assuming qualitative avoidance on all neighbors. -/
lemma avoids {C : ℝ} (hs : Speed g C) (y : Hy (V 4))
    {K : Hy ℝ} (hk : Near atTop K)
    (hy : ∀ w : Hy Sky, Near (𝓝 v₀) w → Ev ((atQ g w (y 0)).1 ≠ y)) :
    Ev (rad (atQ g v q).1 ≤ cost K ν v.1 q * dist (atQ g v q).1 y) := by
  by_contra h
  have h := (ev_not.mpr h).mono lt_of_not_ge
  have he : D ν q * dist (atQ g v q).1 y ≺ R q := by
    unfold cost at h
    have hi := near_zero_iff.mp (hk.map tendsto_inv_atTop_zero)
    ugrow [F.radius hv q, F.exponential hv q, h, hi,
      hk.ev (eventually_gt_atTop 0), Ev.of_forall (Real.exp_pos (ν * age v.1 q)),
      Ev.of_forall (dist_nonneg (x := (atQ g v q).1) (y := y))]
  obtain ⟨w, hw, he⟩ := F.reach_event hv hs y he
  exact ev_not.mp (hy w hw) he

end Fan

/-! ## Applying clearance to ahead-of-sheet rays -/

variable {u : Sky} {b : Bool}

lemma lift_launch [ChangeAPI] (hl : Live g) (hb : Live (face b g)) (hi : u.1 ∈ inside)
    (hn : u.2 ≠ 0) {P : Sky → Prop} (hp : ∀ᶠ w in 𝓝 u, P w) :
    ∀ᶠ v in 𝓝 (toCart g b u), ∃ w, P w ∧ toCart g b w = v := by
  let v := toCart g b u
  let f (w : Sky) := toI (turn b w.1)
  have ha := at_inside hl hb hi
  have ht : Tendsto (fun w : Sky => turn b w.1) (𝓝 v) (𝓝 (ofI u.1)) := by
    rw [← turn_turn b (ofI u.1)]
    exact (contDiffAt_turn b (into_ne b u.1)).continuousAt.tendsto.comp
      (continuous_fst.tendsto v)
  have hf : Tendsto f (𝓝 v) (𝓝 u.1) := by
    have h := (contDiffAt_toI (ofI_mem _)).continuousAt.tendsto.comp ht
    rw [toI_ofI] at h
    exact h
  have hq : Tendsto (fun w => (send b).back (met g) (f w) w.2) (𝓝 v) (𝓝 u.2) := by
    have hv : v.2 ≠ 0 := ha.push_ne hn
    have hc := (ha.cd_back (k := 1) ha.cd (ha.target.cd.of_le (by decide)) hv).continuousAt
    have he : (send b).back (met g) u.1 v.2 = u.2 := ha.back_push u.2
    have h := hc.tendsto.comp (hf.prodMk_nhds (continuous_snd.tendsto v))
    exact he ▸ h
  filter_upwards [(hf.prodMk_nhds hq).eventually hp, hf.eventually ha.eventually,
    ht.eventually (isOpen_domI.eventually_mem (ofI_mem _))] with w hp ha ht
  refine ⟨_, hp, Prod.ext ?_ (ha.push_back _)⟩
  change turn b (ofI (toI _)) = _
  rw [ofI_toI ht, turn_turn]

structure Joins (s : Shell) (b : Bool) (w : Sky) : Prop where
  through (q : ℝ) : Geo.through s.g w q
  clean (q : ℝ) : s.g =ᶠ[𝓝 (atQ s.g w q).1] s.f
  same (q : ℝ) : atQ s.g w q = atQ s.f w q
  avoids (q : ℝ) (z : V 4) : (side s (!b)).sheet.gap z ≤ 0 → (atQ s.f w q).1 ≠ into (!b) z

def Price (g : Fabric) (w : Sky) (B ν : ℝ) : Prop :=
  ∀ q, through g w q ∧ Bounds B ν (met g) w.1 w.2 q ∧ Flight.Lens B ν (met g) w.1 w.2 q

variable {s : Shell}

lemma clear_of (hj : ∀ᶠ w in 𝓝 u, Joins s b w) (hp : Price s.f u B ν)
    (ha : ∀ q z, (side s (!b)).sheet.gap z ≤ 0 → rad (atQ s.f u q).1 ≤
      cost B ν u.1 q * dist (atQ s.f u q).1 (into (!b) z)) :
    Clear s b u B ν := by
  have j := hj.self_of_nhds
  have d (q) : phaseD (ray (met s.g)) (u.1 0) (sp u.1, u.2) q =
      phaseD (ray (met s.f)) (u.1 0) (sp u.1, u.2) q := by
    have ht : Tendsto (Sky.ofPhase u.t) (𝓝 u.phase) (𝓝 u) := by
      have h := Sky.phaseCLE.symm.continuous.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := u.t)).prodMk_nhds (tendsto_id (x := 𝓝 u.phase)))
      rw [Sky.phaseCLE_symm, Sky.ofPhase_phase] at h
      exact h
    refine EventuallyEq.fderiv_eq ((ht.eventually hj).mono fun p hp => ?_)
    have h := congrArg Sky.phase (hp.same q)
    simp only [atQ, Sky.phase_atTime, Sky.t_ofPhase, Sky.phase_ofPhase] at h
    exact h
  have e (q) : pos (met s.g) u.1 u.2 q = pos (met s.f) u.1 u.2 q :=
    congrArg Prod.fst (j.same q)
  refine ⟨j.through, j.clean, j.same, fun q => ?_, fun q => ?_, fun q => ?_⟩
  · have f := (hp q).2.1
    exact ⟨by rw [e]; exact f.lower,
      by rw [e]; exact f.upper, fun w => by rw [e, d]; exact f.flow w⟩
  · unfold Flight.Lens
    rw [e, d]
    exact (hp q).2.2
  · rw [j.same]
    exact ha q

lemma price_clear (hn : 0 ≤ ν) {C : ℝ} (hs : Fan.Speed s.f C)
    (hj : ∀ᶠ w in 𝓝 u, Joins s b w)
    (hp : ∀ᶠ w in atTop ×ˢ 𝓝 u, Price s.f w.2 w.1 ν) :
    ∃ K ≥ 1, ∀ᶠ w in 𝓝 u, Clear s b w K ν := by
  obtain ⟨B, hb, hh⟩ := ((eventually_gt_atTop 0).and hp.curry).exists
  have F : Fan s.f u B ν :=
    ⟨hb, hn, hh.mono fun _ h q => ⟨(h q).1, (h q).2.1⟩⟩
  suffices h : ∀ᶠ w in atTop ×ˢ 𝓝 u, Clear s b w.2 w.1 ν by
    exact ((eventually_ge_atTop 1).and h.curry).exists
  refine eventually_iff_near.mpr fun w hw => ?_
  have hv : Near (𝓝 u) w.2 := hw.tendsto.snd
  have ha : Ev (∀ q z, (side s (!b)).sheet.gap z ≤ 0 → rad (atQ s.f w.2 q).1 ≤
      cost w.1 ν w.2.1 q * dist (atQ s.f w.2 q).1 (into (!b) z)) := by
    refine ev_forall.mpr fun q => ev_forall.mpr fun z => ev_imp.mpr fun hz =>
      F.avoids hv hs _ hw.tendsto.fst fun x hx =>
      ((hx.ev hj).and hz).mono fun h => h.1.avoids _ _ h.2
  exact ((hv.ev (eventually_eventually_nhds.mpr hj)).and ((hw.ev hp).and ha)).mono
    fun ⟨hj, hp, ha⟩ => clear_of hj hp ha

open Stabilization.Branching.Rig.Flight.Cross

public theorem makeSightAPI [SiteCore] [HeaderWorld] [HeaderFace] [HeaderStrong]
    [BeamAPI] [ChangeAPI] [LensAPI] [Sheet.GentleHighAPI] [API] : SightAPI where
  complete H hs := complete_sight H hs
  clear {φ r s b u} H hs hr := by
    have ha := (side_header H b).beams.sight_nhds hs
    have hn : ∀ᶠ x in 𝓝 u, Sight φ (side s b) x.1 x.2 := by
      have hc : ContinuousAt (fun x : Sky => rad (sp x.1)) u :=
        continuous_rad.continuousAt.comp continuous_fst.continuousAt.sp
      filter_upwards [ha, hc.eventually (eventually_lt_nhds hr)] with x hx h
      exact hx h.le
    have hi := inside_117 (hr.le.trans (H.farm.rho_lt.le.trans (by norm_num)))
    obtain ⟨C, hc⟩ := Fan.speed H.live_f H.echo_f H.p_pos
    refine price_clear (by unfold rate; positivity) hc ?_ ?_
    · filter_upwards [lift_launch H.live (side_actual H b).side hi hs.ne hn] with w hw
      obtain ⟨x, hx, rfl⟩ := hw
      have h := complete_sight H hx
      exact ⟨fun q => (h q).1, fun q => (h q).2.1, fun q => (h q).2.2,
        fun _ _ hz he => (picture_avoids H (picture_sight H hx) he).not_ge hz⟩
    · refine eventually_iff_near.mpr fun w hw => ?_
      have h := duet_bill H H.coated.strong_const hw.tendsto.fst
        (picture_sight H hs) hw.tendsto.snd
      exact h

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Rig.Geo.Buffer.makeSightAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Geo.Buffer
