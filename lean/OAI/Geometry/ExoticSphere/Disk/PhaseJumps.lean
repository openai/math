import OAI.Geometry.ExoticSphere.Disk.LocalPhases

/-!
Local lifts of a linear phase compute the signed jump at a transverse crossing.
-/

/-!
## A single transverse pole

Vertical phase transport in a family with a meridian singularity.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Writhe
open Set Function Filter _root_.Topology Skein.FramedCurve
open Manifold.Gluing Skein Skein.TangleCategory Skein.FramedFamily
open Manifold.Cutting
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc Diagram Barrel
open Skein.SeparatingCut.Phases PageFibration

/-- Existence of real limits with left minus right equal to d. -/
def JumpSize (s : ℝ) (f : ℝ → ℝ) (d : ℝ) : Prop :=
  ∃ a b, Tendsto f (𝓝[<] s) (𝓝 a) ∧ Tendsto f (𝓝[>] s) (𝓝 b) ∧ a - b = d

section
variable {s : ℝ} {f g : ℝ → ℝ} {d e : ℝ}

lemma jumpSize_zero_of_continuousAt (c : ContinuousAt f s) : JumpSize s f 0 :=
  ⟨_, _, c.tendsto.mono_left nhdsWithin_le_nhds,
    c.tendsto.mono_left nhdsWithin_le_nhds, sub_self _⟩

lemma JumpSize.congr (h : JumpSize s f d) (eq : f =ᶠ[𝓝[≠] s] g) : JumpSize s g d :=
  let ⟨_, _, l, r, w⟩ := h
  ⟨_, _, l.congr' (eq.filter_mono (nhdsLT_le_nhdsNE _)),
    r.congr' (eq.filter_mono (nhdsGT_le_nhdsNE _)), w⟩

lemma JumpSize.sub (h : JumpSize s f d) (k : JumpSize s g e) :
    JumpSize s (fun x => f x - g x) (d-e) := by
  obtain ⟨_, _, l, r, rfl⟩ := h
  obtain ⟨_, _, m, n, rfl⟩ := k
  exact ⟨_, _, l.sub m, r.sub n, by ring⟩

lemma JumpSize.add (h : JumpSize s f d) (k : JumpSize s g e) :
    JumpSize s (fun x => f x + g x) (d+e) := by
  obtain ⟨_, _, l, r, rfl⟩ := h
  obtain ⟨_, _, m, n, rfl⟩ := k
  exact ⟨_, _, l.add m, r.add n, by ring⟩

lemma JumpSize.scale (h : JumpSize s f d) (k : ℝ) :
    JumpSize s (fun x => k * f x) (k*d) := by
  obtain ⟨_, _, l, r, rfl⟩ := h
  exact ⟨_, _, l.const_mul k, r.const_mul k, by ring⟩

end

open scoped Real

lemma turn_scale {r : ℝ} (p : 0 < r) (x) : unitDirection (r • x) = unitDirection x := by
  by_cases n : x = 0
  · simp [n]
  apply Subtype.ext
  rw [coe_unitDirection (smul_ne_zero p.ne' n), coe_unitDirection n, map_smul, norm_smul,
      Real.norm_of_nonneg p.le,
    smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ p.ne', mul_one]

lemma turn_minus {x} (n : x ≠ 0) : (unitDirection (-x) : ℂ) = -(unitDirection x : ℂ) := by
  rw [coe_unitDirection (neg_ne_zero.mpr n), coe_unitDirection n, map_neg, norm_neg, smul_neg]

lemma turn_re {x} (n : x ≠ 0) :
    (unitDirection x : ℂ).re = ‖x‖⁻¹ * x 0 := by
  rw [coe_unitDirection n]
  simp [inPlane]

lemma turn_im {x} (n : x ≠ 0) :
    (unitDirection x : ℂ).im = ‖x‖⁻¹ * x 1 := by
  rw [coe_unitDirection n]
  simp [inPlane]

/-- Argument branch on a closed semicircle. -/
private def angle (a : ℝ) (z : Circle) :=
  (a * Real.arccos (z : ℂ).re)/(2*π)

private lemma angle_continuousOn (a) : Continuous (Writhe.angle a) := by
  unfold Writhe.angle; fun_prop

private lemma angle_spin {a : ℝ} (one : a = 1 ∨ a = -1) {z : Circle}
    (sign : 0 ≤ a * (z : ℂ).im) :
    spin (Writhe.angle a z) = z := by
  apply Subtype.ext
  rw [spin, Writhe.angle, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.coe_exp]
  have r : |(z : ℂ).re| ≤ 1 := by simpa using Complex.abs_re_le_norm (z : ℂ)
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re]
    rcases one with rfl | rfl <;>
      simp [Real.cos_arccos (abs_le.mp r).1 (abs_le.mp r).2]
  · rw [Complex.exp_ofReal_mul_I_im]
    have e : 1 - (z : ℂ).re ^ 2 = (z : ℂ).im ^ 2 := by
      have n := Complex.sq_norm (z : ℂ)
      rw [Circle.norm_coe, Complex.normSq_apply] at n
      linarith
    rcases one with rfl | rfl
    · rw [one_mul, Real.sin_arccos, e, Real.sqrt_sq (by linarith)]
    · rw [neg_one_mul, Real.sin_neg, Real.sin_arccos, e,
        Real.sqrt_sq_eq_abs,abs_of_nonpos (by linarith),neg_neg]

abbrev Slope := (ℝ × ℝ) →L[ℝ] Skein.Euclidean 2

def determinant (L : Slope) :=
  wedge (L (1, 0)) (L (0, 1))

variable {L : Slope}

lemma wedge_shear (A B : Skein.Euclidean 2) (u v w : ℝ) :
    wedge (u • A + v • B) (w • B) = u * w * wedge A B := by
  simp only [wedge, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma wedge_det (L : Slope) (p : ℝ × ℝ) :
    wedge (L p) (L (0, 1)) = p.1 * determinant L := by
  rw [show L p = p.1 • L (1, 0) + p.2 • L (0, 1) by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg L (by ext <;> simp)]
  simpa [determinant] using wedge_shear (L (1, 0)) (L (0, 1)) p.1 p.2 1

lemma sky_ne (h : determinant L ≠ 0) : L (0, 1) ≠ 0 :=
  fun e => h (by simp [determinant, wedge, e])

lemma slope_inj (h : determinant L ≠ 0) : Injective L := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨s, t⟩ e
  have k := Writhe.wedge_det L (s, t)
  rw [e, show wedge 0 _ = 0 by simp [wedge]] at k
  obtain rfl : s = 0 := (mul_eq_zero.mp k.symm).resolve_right h
  rw [show ((0 : ℝ), t) = t • ((0, 1) : ℝ × ℝ) by ext <;> simp, map_smul] at e
  obtain rfl := (smul_eq_zero.mp e).resolve_right (sky_ne h)
  rfl

def linearPhase (L : Slope) (s t : ℝ) (p : ℝ × ℝ) :=
  unitDirection (L (p - (s, t)))

variable {s t : ℝ}

lemma linearPhase_continuousOn (h : determinant L ≠ 0) {p} (n : p ≠ (s, t)) :
    ContinuousAt (linearPhase L s t) p :=
  (contAt_unitDirection ((map_ne_zero_iff _ (slope_inj h)).mpr (sub_ne_zero.mpr n))).comp
    (f := fun q => L (q-(s, t)))
    (L.continuous.comp (continuous_id.sub continuous_const)).continuousAt

lemma linearPhase_path (h : determinant L ≠ 0) (t) {x} (n : x ≠ s) :
    Continuous (fun y => linearPhase L s t (x, y)) :=
  continuous_iff_continuousAt.mpr fun _ =>
    (linearPhase_continuousOn h (fun e => n (congrArg Prod.fst e))).comp
      (continuous_const.prodMk continuous_id).continuousAt

lemma wedge_im {A B} (x : A ≠ 0) (y : B ≠ 0) :
    ((unitDirection A / unitDirection B : Circle) : ℂ).im =
      ‖A‖⁻¹ * ‖B‖⁻¹ * (-wedge A B) := by
  rw [Circle.coe_div, Complex.div_im, ← Complex.sq_norm, Circle.norm_coe,
    turn_re x, turn_re y, turn_im x, turn_im y, wedge]
  ring

private lemma path_limit (h : determinant L ≠ 0) (m : t ∈ Ioo 0 1)
    {a : ℝ} (one : a = 1 ∨ a = -1)
    {l : Filter ℝ} (bound : l ≤ 𝓝[≠] s)
    (sign : ∀ᶠ x in l, 0 ≤ a * (-((x-s) * determinant L))) :
    Tendsto (fun x => phaseChange (fun y => linearPhase L s t (x, y))) l (𝓝 (-a/2)) := by
  let B := unitDirection (L (0, 1))
  let f x y := Writhe.angle a (linearPhase L s t (x, y) / B)
  have ct (y) (n : y ≠ t) : ContinuousAt (fun x => f x y) s :=
    (angle_continuousOn a).continuousAt.comp
      (((linearPhase_continuousOn h (fun e => n (congrArg Prod.snd e))).comp
        (continuous_id.prodMk continuous_const).continuousAt).div' continuousAt_const)

  have top : linearPhase L s t (s, 1) = B := by
    rw [linearPhase,show (s,(1:ℝ)) - (s,t) = (1-t) • ((0,1) : ℝ × ℝ) by ext <;> simp,
      map_smul, turn_scale (sub_pos.mpr m.2)]
  have bot : (linearPhase L s t (s, 0) : ℂ) = -(B : ℂ) := by
    rw [linearPhase,show (s,(0:ℝ)) - (s,t) = t • (-((0,1) : ℝ × ℝ)) by ext <;> simp,
      map_smul, turn_scale m.1, map_neg, turn_minus (sky_ne h)]
  have d : f s 1 - f s 0 = -a/2 := by
    simp [f, top, Writhe.angle, Circle.coe_div, bot]
    field_simp
  rw [← d]
  refine (((ct 1 m.2.ne').sub (ct 0 m.1.ne)).tendsto.mono_left
    (bound.trans nhdsWithin_le_nhds)).congr' ?_

  have ns : ∀ᶠ x in l, x ≠ s := bound self_mem_nhdsWithin
  filter_upwards [sign, ns] with x hp n
  have c : Continuous (f x) :=
    (angle_continuousOn a).comp ((linearPhase_path h t n).div' continuous_const)
  symm
  apply phaseChange_eq
  refine ((AngleChange.mk c.continuousOn).mul_const B).congr ?_
  intro y _
  change spin (Writhe.angle a (_ / B)) * B = _
  rw [angle_spin one, div_mul_cancel]
  have nz := (map_ne_zero_iff _ (slope_inj h)).mpr
    (sub_ne_zero.mpr (show (x, y) ≠ (s, t) from fun e => n (congrArg Prod.fst e)))
  rw [linearPhase, wedge_im nz (sky_ne h), Writhe.wedge_det, mul_left_comm]
  exact mul_nonneg (by positivity) hp

def orientationSign (L : Slope) : ℤ :=
  if 0 < determinant L then 1 else -1

lemma linearPhase_jumpSize (h : determinant L ≠ 0) (m : t ∈ Ioo 0 1) (s) :
    JumpSize s (fun x => phaseChange (fun y => linearPhase L s t (x, y)))
      (-(orientationSign L : ℝ)) := by
  let a : ℝ := orientationSign L
  have one : a = 1 ∨ a = -1 := by unfold a orientationSign; split <;> simp
  have ok : 0 ≤ a * determinant L := by
    unfold a orientationSign; split <;> push_cast <;> linarith
  refine ⟨_, _, path_limit h m one (nhdsLT_le_nhdsNE _) ?_,
    path_limit h m (a:=-a) (by rcases one with e|e <;> simp [e])
      (nhdsGT_le_nhdsNE _) ?_,by unfold a; ring⟩
  · exact mem_of_superset self_mem_nhdsWithin fun x hx => by
      change 0 ≤ a * (-((x-s) * determinant L))
      linarith [mul_nonneg (sub_nonneg.mpr (show x < s from hx).le) ok]
  · exact mem_of_superset self_mem_nhdsWithin fun x hx => by
      change 0 ≤ -a * (-((x-s) * determinant L))
      linarith [mul_nonneg (sub_nonneg.mpr (show s < x from hx).le) ok]

/-- Nonlinear meridian is the model times a continuous phase. -/
lemma linearPhase_cancel (h : determinant L ≠ 0)
    {G : ℝ × ℝ → Skein.Euclidean 2} (z : G (s, t) = 0) (d : HasFDerivAt G L (s, t)) :
    ContinuousAt (fun p => unitDirection (G p) / linearPhase L s t p) (s, t) := by
  obtain ⟨K, pos, a⟩ := L.toLinearMap.injective_iff_antilipschitz.mp (slope_inj h)
  have pos' : (0 : ℝ) < K := pos
  rw [Metric.continuousAt_iff']
  intro ε e
  have δ : 0 < ε/4 := by positivity
  filter_upwards [d.isLittleO.bound (div_pos δ pos')] with p hp
  rw [z, sub_zero] at hp
  simp only [z, linearPhase, sub_self, map_zero, unitDirection_zero, div_one]
  apply lt_of_le_of_lt (unitDirection_near δ _) (by linarith)
  refine hp.trans ?_
  have b : ‖p - (s, t)‖ ≤ (K : ℝ) * ‖L (p-(s, t))‖ := by
    simpa using a.le_mul_dist (p-(s, t)) 0
  refine (mul_le_mul_of_nonneg_left b (div_pos δ pos').le).trans ?_
  rw [← mul_assoc, div_mul_cancel₀ _ pos'.ne']

lemma linearPhase_phaseChange (h : determinant L ≠ 0) (m : t ∈ Ioo 0 1)
    (g : ℤ) {U} (here : U ∈ 𝓝 s) (F : ℝ × ℝ → Circle)
    (factor : ContinuousOn (fun p => F p / linearPhase L s t p ^ g) (U ×ˢ seg)) :
    JumpSize s (fun x => phaseChange (fun y => F (x, y))) (g * (-(orientationSign L : ℝ))) := by
  have c := phaseChange_continuousOn factor
  have a := jumpSize_zero_of_continuousAt (c.continuousAt here)
  have b := a.add ((linearPhase_jumpSize h m s).scale g)
  rw [zero_add] at b
  apply b.congr
  have ns : ∀ᶠ x in 𝓝[≠] s, x ≠ s := self_mem_nhdsWithin
  filter_upwards [mem_nhdsWithin_of_mem_nhds here, ns] with x hx n
  symm
  apply phaseChange_eq
  have q := factor.comp ((continuous_const (y := x)).prodMk continuous_id).continuousOn
    (show MapsTo _ seg _ from fun y hy => ⟨hx, hy⟩)
  exact ((sweep_phaseChange q).mul
    ((sweep_phaseChange (linearPhase_path h t n).continuousOn).zpow g)).congr
      (fun _ _ => div_mul_cancel ..)

end Disk.Writhe

end

end OAI.Geometry.ExoticSphere

/-! ## Lifting vertically -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Writhe
open Set Function Filter _root_.Topology Skein.FramedCurve
open Manifold.Gluing Skein Skein.TangleCategory Skein.FramedFamily
open Manifold.Cutting
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc Diagram Barrel

open Skein.SeparatingCut.Phases PageFibration

section
variable {k : ℕ}
open _root_.Manifold

def verticalDerivative (A : OpenManifold k) (F : A.X × ℝ → Skein.Euclidean 2) (p : A.X × ℝ) :
    Skein.Euclidean 2 :=
  if p.2 = 0 then derivAt (A.prod R) (TangleCategory.Euclidean 2) F p (0, (1 : ℝ))
  else p.2⁻¹ • (F p - F (p.1, 0))

variable {A : OpenManifold k} {F : A.X × ℝ → Skein.Euclidean 2} {x : A.X}

lemma verticalDerivative_lim (h : SmoothAt (A.prod R) (TangleCategory.Euclidean 2) F (x, 0)) :
    ContinuousWithinAt (verticalDerivative A F) (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) (x, 0) := by
  rw [Metric.continuousWithinAt_iff']
  intro ε e
  have pair : Tendsto (fun p : A.X × ℝ => (p, (p.1, (0 : ℝ)))) (𝓝 (x, 0))
      (𝓝 ((x, (0 : ℝ)), (x, (0 : ℝ)))) :=
    (continuous_id.prodMk (continuous_fst.prodMk continuous_const)).continuousAt
  let c := extChartAt (M := (A.prod R).X) (A.prod R).atlas.I (x, (0 : ℝ))
  filter_upwards [nhdsWithin_le_nhds
    (pair.eventually (strict_bound h.cOneAt (half_pos e))), self_mem_nhdsWithin] with p hp n
  have eq : c p - c (p.1, 0) = p.2 • ((0, (1 : ℝ)) : ModelSpace (A.prod R)) := by
    apply Prod.ext
    · exact (sub_self _).trans (smul_zero ..).symm
    · exact (sub_zero p.2).trans (mul_one p.2).symm
  have nz : p.2 ≠ 0 := n
  have val : ‖((0 : ModelSpace A),(1:ℝ))‖ = (1:ℝ) := by simp [Prod.norm_def]
  dsimp only at hp
  erw [eq, map_smul, norm_smul, val, mul_one] at hp
  rw [dist_eq_norm, verticalDerivative, ite_eq_right nz, verticalDerivative, ite_eq_left rfl]
  apply lt_of_le_of_lt _ (half_lt_self e)
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr nz)
  rw [← norm_smul, smul_sub, smul_inv_smul₀ nz, mul_comm ‖p.2‖]
  exact hp

lemma verticalDerivative_continuousOn (h : SmoothAt (A.prod R) (TangleCategory.Euclidean 2) F
      (x, 0)) :
    ContinuousAt (verticalDerivative A F) (x, 0) := by
  intro U m
  obtain ⟨K, mk, k, sub⟩ := exists_mem_nhds_isClosed_subset m
  have e : ∀ᶠ p in 𝓝 (x, (0 : ℝ)), p.2 ≠ 0 → verticalDerivative A F p ∈ K :=
    eventually_nhdsWithin_iff.mp (verticalDerivative_lim h mk)
  change ∀ᶠ p in 𝓝 (x, (0 : ℝ)), verticalDerivative A F p ∈ U
  filter_upwards [eventually_eventually_nhds.mpr e, h.near] with ⟨y, t⟩ f hy
  apply sub
  by_cases n : t = 0
  · subst t
    have i : Tendsto (Prod.mk y) (𝓝[≠] (0 : ℝ))
        (𝓝[Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)] (y, 0)) :=
      (continuous_const.prodMk continuous_id).continuousAt.continuousWithinAt.tendsto_nhdsWithin (fun _ a => a)
    apply k.mem_of_tendsto ((verticalDerivative_lim hy).tendsto.comp i)
    exact i (eventually_nhdsWithin_iff.mpr f)
  · exact f.self_of_nhds n

end

variable {X : Manifold.Collars.OrientedManifold 3} {m : ColoredLink X.toOpenManifold}
  {u : X.X → Circle}
  {U : Set X.X} {Y : X.X × ℝ → X.X} {L B : X.X → ℝ}

def vector (m : ColoredLink X.toOpenManifold) (Y : X.X × ℝ → X.X) (x : X.X) : Skein.Euclidean 2 :=
  combinedFrame m x (derivAt (X.toOpenManifold.prod R) X.toOpenManifold Y (x, 0) (0, (1 : ℝ)))

def pathPhase (m : ColoredLink X.toOpenManifold) (u : X.X → Circle)
    (Y : X.X × ℝ → X.X) (p : X.X × ℝ) : Circle :=
  if p.2 = 0 then u p.1 * unitDirection (vector m Y p.1) ^ weight m p.1
  else u (Y p)

/-- Vertical phases. -/
structure LocalLift (m : ColoredLink X.toOpenManifold) (u : X.X → Circle)
    (U : Set X.X) (Y : X.X × ℝ → X.X) (L : X.X → ℝ) : Prop where
  phase : Phase m u
  area : U ⊆ m.s
  nhd (x) : x ∈ U → U ∈ 𝓝[m.s] x
  smoothAt (x) : x ∈ U → ∀ t ∈ seg, SmoothAt (X.toOpenManifold.prod R) X.toOpenManifold Y (x, t)
  start (x) : x ∈ U → Y (x, 0) = x
  nonzero (x) : x ∈ U → vector m Y x ≠ 0
  continuousTop : ContinuousOn L U
  agreesAtTop (x) : x ∈ U → spin (L x) = u (Y (x, 1))

namespace LocalLift
variable (h : LocalLift m u U Y L)
include h

lemma bottom {x} (mx : x ∈ U) :
    ContinuousWithinAt (pathPhase m u Y) (U ×ˢ seg) (x, 0) ∧
    ContinuousWithinAt (vector m Y) U x := by
  obtain ⟨F, s, e⟩ := (flag_tidy m).frameRegularity x
  rw [flag_s] at e
  let G := F ∘ Y
  let H := verticalDerivative X.toOpenManifold G
  have y := h.smoothAt x mx _ seg_zero
  have gc := (show SmoothAt _ _ F (Y (x, 0)) from (h.start x mx).symm ▸ s).comp y
  have dc : ContinuousAt H (x, 0) := verticalDerivative_continuousOn gc
  have mx' := h.area mx
  have nor : EnhancedSewing.NormalEquation (combinedFrame m) x F := by
    refine ⟨s.cOneAt, ?_, (e.self_of_nhds.2 mx').2⟩
    rw [flag_s]
    exact e.mono fun _ a => a.1.mpr
  have data : ∀ᶠ z in 𝓝 x, z ∈ U →
      F z = 0 ∧ G (z, 0) = 0 ∧ H (z, 0) = vector m Y z := by
    filter_upwards [e, s.near] with z ez f mz
    have st := h.start z mz
    have z0 := ez.1.mpr (h.area mz)
    refine ⟨z0, by simpa only [G, comp_apply, st], ?_⟩
    have chain := (show SmoothAt _ _ F (Y (z, 0)) from st.symm ▸ f).d_comp
      (h.smoothAt z mz _ seg_zero)
    unfold H G
    rw [verticalDerivative, ite_eq_left rfl, chain, st, (ez.2 (h.area mz)).2]
    rfl
  have self := (data.self_of_nhds mx).2.2
  constructor
  · let N := u / ((unitDirection ∘ F) ^ weight m x)
    have nc := h.phase.normal mx' nor
    have nc' : ContinuousAt N (Y (x,0)) := by rw [h.start x mx]; exact nc
    have tc := (contAt_unitDirection (self.symm ▸ h.nonzero x mx)).comp (f := H) dc
    have c := (nc'.comp y.continuous).mul (tc.zpow (weight m x))
    have eq : pathPhase m u Y =ᶠ[𝓝[U ×ˢ seg] (x, 0)]
        (fun p => N (Y p) * unitDirection (H p) ^ weight m x) := by
      have tf : Tendsto Prod.fst (𝓝[U ×ˢ seg] (x, 0)) (𝓝[m.s] x) :=
        continuous_fst.continuousAt.continuousWithinAt.tendsto_nhdsWithin
          (fun _ k => h.area k.1)
      filter_upwards [(tf.mono_right nhdsWithin_le_nhds).eventually data,
        tf.eventually (weight_local mx'), self_mem_nhdsWithin] with ⟨z, t⟩ dz gz mp
      dsimp only at dz gz ⊢
      rw [pathPhase]
      by_cases b : t = 0
      · subst t
        simp [h.start z mp.1, N, (dz mp.1).1, (dz mp.1).2.2, gz]
      · have a : 0 < t := mp.2.1.lt_of_ne (Ne.symm b)
        simp only [b,↓reduceIte, H, verticalDerivative, (dz mp.1).2.1, sub_zero,
          turn_scale (inv_pos.mpr a)]
        exact (div_mul_cancel ..).symm
    exact c.continuousWithinAt.congr_of_eventuallyEq eq
      (eq.self_of_nhdsWithin ⟨mx, seg_zero⟩)
  · have c : ContinuousAt (fun z => H (z, 0)) x :=
      dc.comp (f := fun z => (z, 0)) (continuous_id.prodMk continuous_const).continuousAt
    exact c.continuousWithinAt.congr_of_eventuallyEq
      ((eventually_nhdsWithin_iff.mpr data).mono fun _ a => a.2.2.symm) self.symm

lemma vector_continuousOn : ContinuousOn (vector m Y) U :=
  fun _ mx => (h.bottom mx).2

lemma pathPhase_continuousOn {x t} (mx : x ∈ U) (mt : t ∈ seg)
    (off : 0 < t → Y (x, t) ∉ m.s) :
    ContinuousWithinAt (pathPhase m u Y) (U ×ˢ seg) (x, t) := by
  rcases mt.1.eq_or_lt with e|p
  · subst t; exact (h.bottom mx).1
  have c := (h.phase.off (off p)).comp (h.smoothAt x mx t mt).continuous
  apply ContinuousAt.continuousWithinAt
  refine c.congr ?_
  filter_upwards [continuous_snd.continuousAt.eventually (eventually_ne_nhds p.ne')] with z n
  rw [pathPhase, ite_eq_right n]
  rfl

end LocalLift

open scoped Real

def argumentOffset (z : Circle) :=
  Complex.arg ((z : ℂ) * Complex.I)/(2*π) - Complex.arg Complex.I/(2*π)

lemma spin_argumentOffset (z) : spin (argumentOffset z) = z := by
  have aux (w : ℂ) (n : ‖w‖ = 1) :
      (spin (Complex.arg w/(2*π)) : ℂ) = w := by
    rw [spin, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.coe_exp]
    simpa [n] using Complex.norm_mul_exp_arg_mul_I w
  apply Subtype.ext
  rw [argumentOffset, spin_sub, Circle.coe_div, aux _ (by simp), aux _ (by simp),
    mul_div_cancel_right₀ _ Complex.I_ne_zero]

lemma argumentOffset_continuousOn {z : Circle} (n : (z : ℂ).re ≠ 0) :
    ContinuousAt argumentOffset z := by
  have h : (z : ℂ) * Complex.I ∈ Complex.slitPlane :=
    Or.inr (by simpa)
  exact (((Complex.continuousAt_arg h).comp
    (f:=fun w : Circle => (w:ℂ) * Complex.I) (by fun_prop)).div_const _).sub
      continuousAt_const

lemma argumentOffset_spin : argumentOffset ∘ spin =ᶠ[𝓝 0] id := by
  obtain ⟨V, m, i⟩ := (spin_here 0).inj
  have c : Tendsto (argumentOffset ∘ spin) (𝓝 0) (𝓝 0) := by
    convert (argumentOffset_continuousOn (z := spin 0) (by simp [spin])).tendsto.comp
      (spin_cont.continuousAt (x := 0)) using 1
    simp [argumentOffset, spin]
  filter_upwards [m, c m] with t ht pt
  exact i pt ht (spin_argumentOffset _)

def frameAngle (m : ColoredLink X.toOpenManifold) (Y : X.X × ℝ → X.X) (x) :=
  argumentOffset (unitDirection (vector m Y x))

structure AlignedLift (m : ColoredLink X.toOpenManifold) (u : X.X → Circle)
    (U : Set X.X) (Y : X.X × ℝ → X.X) (L B : X.X → ℝ) : Prop
    extends LocalLift m u U Y L where
  heading (x) : x ∈ U → spin (B x) = unitDirection (vector m Y x)

lemma LocalLift.alignedLift (h : LocalLift m u U Y L) : AlignedLift m u U Y L (frameAngle m Y) :=
  ⟨h, fun _ _ => spin_argumentOffset _⟩

lemma LocalLift.frameAngle_continuousOn (h : LocalLift m u U Y L) (ne : ∀ x ∈ U, vector m Y x 0 ≠
      0) :
    ContinuousOn (frameAngle m Y) U := by
  intro x mx
  have n := h.nonzero _ mx
  have p : ((unitDirection (vector m Y x)) : ℂ).re ≠ 0 := by
    rw [turn_re n]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr n)) (ne x mx)
  exact ((argumentOffset_continuousOn p).comp (contAt_unitDirection n)).comp_continuousWithinAt
    (h.vector_continuousOn x mx)

def pathLift (m : ColoredLink X.toOpenManifold) (u : X.X → Circle)
    (Y : X.X × ℝ → X.X) (x) :=
  phaseChange (fun t => pathPhase m u Y (x, t))

def field (m : ColoredLink X.toOpenManifold) (u : X.X → Circle)
    (Y : X.X × ℝ → X.X) (L B : X.X → ℝ) (x) :=
  (weight m x : ℝ) * (L x - pathLift m u Y x - weight m x * B x)

def AvoidsSupport (m : ColoredLink X.toOpenManifold) (Y : X.X × ℝ → X.X) (x) :=
  ∀ t ∈ seg, 0 < t → Y (x, t) ∉ m.s

lemma spin_mul_int (k : ℤ) (t : ℝ) : spin (k*t) = spin t ^ k := by
  induction k using Int.induction_on with
  | zero => simp [spin_zero]
  | succ k ih => rw [Int.cast_add,Int.cast_one,add_mul,one_mul,spin_add,ih,zpow_add,zpow_one]
  | pred k ih => rw [Int.cast_sub,Int.cast_one,sub_mul,one_mul,spin_sub,ih,zpow_sub,zpow_one,
      div_eq_mul_inv]

namespace AlignedLift

variable (h : AlignedLift m u U Y L B)
include h

lemma field_spin {x} (mx : x ∈ U) (c : AvoidsSupport m Y x) :
    spin (field m u Y L B x) = weightedPhase m u x := by
  have ct : ContinuousOn (fun t => pathPhase m u Y (x, t)) seg :=
    fun t mt => (h.pathPhase_continuousOn mx mt (c t mt)).comp
      (continuous_const.prodMk continuous_id).continuousAt.continuousWithinAt
      (fun _ n => ⟨mx, n⟩)
  rw [field, pathLift, spin_mul_int, spin_sub, spin_sub, spin_mul_int, phaseChange_spin ct,
    h.agreesAtTop x mx, h.heading x mx]
  simp [pathPhase, weightedPhase]

lemma pathLift_continuousOn : ContinuousOn (pathLift m u Y) {x | x ∈ U ∧ AvoidsSupport m Y x} :=
  phaseChange_continuousOn (F := pathPhase m u Y) fun p mp =>
    (h.pathPhase_continuousOn mp.1.1 mp.2 (mp.1.2 p.2 mp.2)).mono
      (fun _ a => ⟨a.1.1, a.2⟩)

lemma field_continuousOn (b : ContinuousOn B U) (c : ∀ x ∈ U, AvoidsSupport m Y x) :
    ContinuousOn (field m u Y L B) U := by
  have g : ContinuousOn (fun x => (weight m x : ℝ)) U := by
    intro x mx
    refine (continuousWithinAt_const (b := (weight m x : ℝ))).congr_of_eventuallyEq ?_ rfl
    filter_upwards [nhdsWithin_mono x h.area (weight_local (h.area mx))] with y e
    exact congrArg _ e
  have r := h.pathLift_continuousOn.mono (show U ⊆ _ from fun x mx => ⟨mx, c x mx⟩)
  exact g.mul ((h.continuousTop.sub r).sub (g.mul b))

end AlignedLift

end Disk.Writhe

end

end OAI.Geometry.ExoticSphere

/-! Vertical graph vanishing. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Disk.Writhe
open Set Function Filter _root_.Topology Skein.FramedCurve
open Manifold.Gluing Skein Skein.TangleCategory Skein.FramedFamily
open Manifold.Cutting
open OAI.Topology.HermitianLine OAI.Topology.HermitianLine.Hc Diagram Barrel

lemma LocalLift.writhe_zero (S : RedCorrectionInvariant)
    {X : Manifold.Collars.OrientedManifold 3} {m : ColoredLink X.toOpenManifold} {u Y L}
    (h : LocalLift m u m.s Y L) (ne : ∀ x ∈ m.s, vector m Y x 0 ≠ 0)
    (c : ∀ x ∈ m.s, AvoidsSupport m Y x) :
    writhe X m = 0 := by
  rw [writhe_eq S h.phase, weightedWinding_weightedPhase h.phase.continuousOn]
  exact winding_lift X.orientation (flag_tidy m)
    ((flag_s m).symm ▸ h.alignedLift.field_continuousOn (h.frameAngle_continuousOn ne) c)
    (fun x a =>
      have b : x ∈ m.s := flag_s m ▸ a
      h.alignedLift.field_spin b (c x b))

namespace VerticalGraph
variable (P : Manifold.Collars.OrientedManifold 2)
local notation "M" => (P.toOpenManifold.prod openBand)

def z (r : Band) (p : (M).X × ℝ) : ℝ :=
  p.1.2.val + p.2 * (r.val - p.1.2.val)

def sweptHeight (r : Band) (p : (M).X × ℝ) : Band :=
  open Classical in if h : z P r p ∈ Band then ⟨z P r p, h⟩ else r

def sweptPoint (r : Band) (p : (M).X × ℝ) : (M).X :=
  (p.1.1, sweptHeight P r p)

private lemma valSmoothAt (x) : SmoothAt openBand R Subtype.val x :=
  smoothAt_of_global Manifold.Orientation.positive_band_val.regular.contMDiff _

lemma z_band (r) (x : (M).X) {t} (mt : t ∈ seg) :
    z P r (x, t) ∈ Band := by
  rw [show z P r (x, t) = (1-t) • x.2.val + t • r.val by
    simp only [z, smul_eq_mul]; ring]
  exact convex_Ioo (-1) 1 x.2.property r.property
    (sub_nonneg.mpr mt.2) mt.1 (sub_add_cancel ..)

lemma z_smoothAt (r p) : SmoothAt ((M).prod R) R (z P r) p := by
  have w : SmoothAt ((M).prod R) R (fun p => p.1.2.val) p :=
    (valSmoothAt _).comp smoothAt_fst.snd
  exact w.add (smoothAt_snd.mul ((smoothAt_const _).sub w))

lemma z_eq (r) (x : (M).X) {t} (mt : t ∈ seg) :
    Subtype.val ∘ sweptHeight P r =ᶠ[𝓝 (x, t)] z P r := by
  filter_upwards [(z_smoothAt P r _).continuous.eventually
    ((show IsOpen Band from isOpen_Ioo).mem_nhds (z_band P r x mt))] with p mp
  rw [comp_apply, sweptHeight, dite_eq_left (show z P r p ∈ Band from mp)]

lemma floor_smoothAt (r) (x : (M).X) {t} (mt : t ∈ seg) :
    SmoothAt ((M).prod R) openBand (sweptHeight P r) (x, t) := by
  have h := (z_smoothAt P r _).congr (z_eq P r x mt).symm
  exact Filter.Eventually.mono h (fun _ =>
    SmoothStructure.contMDiffAt_cancel_left (Manifold.Orientation.positive_band_val.regular _) Subtype.val_injective)

lemma smoothAt (r) (x : (M).X) {t} (mt : t ∈ seg) :
    SmoothAt ((M).prod R) M (sweptPoint P r) (x, t) :=
  smoothAt_fst.fst.pair (floor_smoothAt P r x mt)

lemma jet (r) (x : (M).X) :
    derivAt ((M).prod R) M (sweptPoint P r) (x, 0) (0, (1 : ℝ)) =
      (r.val - x.2.val) • ((0, (1 : ℝ)) : ModelSpace M) := by
  unfold sweptPoint
  erw [smoothAt_fst.fst.d_pair (floor_smoothAt P r x seg_zero),
    ContinuousLinearMap.prod_apply]
  apply Prod.ext
  · dsimp only
    change derivAt ((M).prod R) P.toOpenManifold (Prod.fst ∘ Prod.fst) _ _ = _
    rw [smoothAt_fst.d_comp smoothAt_fst, d_fst, d_fst]
    exact (smul_zero ..).symm
  · dsimp only
    let G := Subtype.val ∘ sweptHeight P r
    have eq : derivAt ((M).prod R) openBand (sweptHeight P r) (x, 0) =
        derivAt ((M).prod R) R G (x, 0) := by
      rw [show derivAt ((M).prod R) R G _ =
        _ from (valSmoothAt _).d_comp (floor_smoothAt P r x seg_zero)]
      rw [show derivAt openBand R Subtype.val _ = _ from Orientation.mfderiv_band _]
      rfl
    rw [eq, d_congr (z_eq P r x seg_zero)]
    have k := (z_smoothAt P r _).d_comp
      (show SmoothAt R ((M).prod R) (Prod.mk x) (0 : ℝ) from smoothAt_slice)
    have a : HasDerivAt (z P r ∘ Prod.mk x) (r.val - x.2.val) 0 := by
      simpa only [one_mul] using! (((hasDerivAt_id' (0 : ℝ)).mul_const (r.val - x.2.val)).const_add
          x.2.val)
    rw [d_self, a.hasFDerivAt.fderiv] at k
    have d := DFunLike.congr_fun k (1 : ℝ)
    erw [ContinuousLinearMap.comp_apply, d_slice_apply] at d
    exact d.symm.trans (mul_comm 1 (r.val - x.2.val))

end VerticalGraph

open VerticalGraph

lemma writhe_graph (S : RedCorrectionInvariant) (P : Manifold.Collars.OrientedManifold 2)
    (m : ColoredLink P.cylinder.inside.toOpenManifold)
    (wt : m.charge = 0) (inj : InjOn Prod.fst m.s)
    (nz : ∀ x ∈ m.s, combinedFrame m x (0, (1 : ℝ)) 0 ≠ 0) :
    writhe P.cylinder.inside m = 0 := by
  obtain ⟨u, h⟩ := (phase_iff m).mp wt
  obtain ⟨K, k, off⟩ := mem_cocompact.mp h.2
  have c : IsCompact m.s := flag_s m ▸ (flag_tidy m).compact
  have snd : Continuous (fun p : P.cylinder.inside.X => (p.2 : Band)) := continuous_snd
  obtain ⟨t, top⟩ := ((k.union c).image snd).bddAbove
  obtain ⟨r, lt⟩ := exists_gt t
  have pos (x) (mx : x ∈ m.s) : 0 < r.val - x.2.val :=
    sub_pos.mpr (show (x.2 : Band) < r from
      (top ⟨_, Or.inr mx, rfl⟩).trans_lt lt)
  have ne (x) (mx : x ∈ m.s) : vector m (sweptPoint P r) x 0 ≠ 0 := by
    rw [vector]
    erw [jet, map_smul]
    exact mul_ne_zero (pos x mx).ne' (nz x mx)
  have val (x : P.cylinder.inside.X) {a} (ma : a ∈ seg) :
      (sweptPoint P r (x, a)).2.val = x.2.val + a * (r.val - x.2.val) :=
    (z_eq P r x ma).eq_of_nhds
  have lamp : LocalLift m u m.s (sweptPoint P r) 0 := by
    refine ⟨h, Subset.rfl, fun _ _ => self_mem_nhdsWithin,
      fun _ _ _ a => smoothAt P r _ a,
      fun x _ => Prod.ext rfl (Subtype.ext (by rw [val x seg_zero, zero_mul, add_zero])),
      ?_, continuousOn_const, ?_⟩
    · intro x mx e
      exact ne x mx (by rw [e]; rfl)
    · intro x _
      rw [Pi.zero_apply, PageFibration.spin_zero]
      refine (off (fun my => lt.not_ge ?_)).symm
      exact top ⟨_, Or.inl my, Subtype.ext (by rw [val x seg_one]; ring)⟩
  apply LocalLift.writhe_zero S lamp ne
  intro x mx a ma ap my
  have eq := val x ma
  rw [inj my mx rfl] at eq
  linarith [mul_pos ap (pos x mx)]

end Disk.Writhe

end

end OAI.Geometry.ExoticSphere
