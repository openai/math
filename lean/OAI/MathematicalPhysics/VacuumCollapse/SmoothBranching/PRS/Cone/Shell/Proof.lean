module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell.FormAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.PressPillar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.DilationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroMoser
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Blend
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell.Fade

/-!
# Inside solve

Assembly of the hatch theorem. For sound data we build an offset by
the two-cutoff argument, run Picard iteration (the shift and all
secant estimates are handled by the same machinery as in the periodic
problem), and keep the matching end using the invariant.

Cf. PRS I.I.4 (matching inner solution) and V.D (closing vacuum,
where V is the *Visible singularities* reference).

* `second_trim`: the internal second cutoff estimate. For both
  cutoffs we use `cut_yG` from `Fade`.
* `Setup.Sound.crossing`: the two cutoffs and justification of
  starting point and offset.
* `Setup.Crossing.step`: preservation of matching through one step.
  See `Keeps` for the invariant, `split_right` for controlling the
  splitting correction.
* The fixed point matches. It solves the equation of the interior
  problem and gives the `Prospect` in the hatch theorem.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell

set_option autoImplicit false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Cyl Stat Stat.D Render
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Render.ModuleShortcut

/-! ## Comparing norms -/

section

variable {N β α : ℝ} {i j k : ℕ} {d : Core} {C : Calendar}

variable {y : Y} {u : Tensor} {f : Force}

theorem bound_low :
    BoundOp (vG N β d i) (yG N C β d i) Y.low :=
  .of_ball vG_valid yG_valid Y.low fun _ _ => yG_low.mpr

theorem force_zero (hf : (forceG N 2 i).mem f) : f.2 = 0 :=
  let ⟨_, _, hc, hm⟩ := hf; hc.eq_zero_two hm.1.at_zero

theorem force_pair {r : ℝ} (hu : plusG N i u r) : forceG N α i (u, 0) r :=
  ⟨hu, Cap.zero, twoG_valid.zero_of_nonneg (twoG_valid.nonneg hu)⟩

theorem a_cd (hle : k ≤ C.l) : BoundOp (yG N C β d i) (cdGauge k) Y.a :=
  .of_ball yG_valid (cdGauge_valid _) _ fun _ _ h => CdBall.lower h.2.2.2.1 hle

theorem H_cd (hle : k ≤ C.l) : BoundOp (yG N C β d i) (Gas.phaseGauge 1 k) Y.H :=
  .of_ball yG_valid Gas.phaseGauge_valid _ fun _ _ h =>
    Gas.PhaseBall.of_le h.2.2.2.2 hle

variable [SpaceHAPI]

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {s t : ℝ}

theorem drop_two_cd (hN : 0 < N) (hle : k + 4 ≤ t) :
    Drop (twoG (n := 4) (E := E) N s t) (cdGauge k) :=
  Drop.trans ⟨twoG_valid, loc_valid _, N^(t-s), by positivity,
    fun _ _ h => ((twoG_ball hN).mp h).2⟩ (drop_hLoc_cd hle)

theorem drop_cd_two (hN : 1 ≤ N) (hst : s ≤ t) (ht : 4 ≤ t) (hle : t ≤ k) :
    Drop (cdGauge (n := 4) (E := E) k) (twoG N s t) := by
  refine (drop_cd_hLoc ht hle).trans (.of_ball (loc_valid _) twoG_valid fun _ _ h => ?_)
  refine (twoG_ball (one_pos.trans_le hN)).mpr ⟨LocBall.of_le h hst, LocBall.mono h ?_⟩
  exact le_mul_of_one_le_left h.nonneg (Real.one_le_rpow hN (sub_nonneg.mpr hst))

end

theorem drop_cd_plus (hN : 1 ≤ N) (hi : 4 ≤ i) :
    Drop (cdGauge i) (plusG (E := EAlg.Ten ℝ) N i) :=
  drop_cd_two hN (sExp_le (by omega)) (by exact_mod_cast hi) le_rfl

theorem force_cd (hN : 0 < N) (hle : k + 4 ≤ i) :
    BoundOp (forceG N α i) (cdGauge k) Prod.fst :=
  (BoundOp.fst twoG_valid (capG_valid twoG_valid)).post
    (drop_two_cd hN (by exact_mod_cast hle))

theorem vG_cd (hN : 0 < N) (hle : k ≤ i) : Drop (vG N β d i) (cdGauge k) := by
  have hd : Drop (vG N β d i) (metricG N (4+i)) :=
    ⟨vG_valid, twoG_valid, N^(5*β), by positivity, fun _ _ h => ((vG_ball hN).mp h).2.2⟩
  exact hd.trans (drop_two_cd hN (by exact_mod_cast (by omega : k + 4 ≤ 4+i+1)))

theorem wG_cd (hN : 0 < N) (hle : k + 4 ≤ i) : Drop (wG N β i) (cdGauge k) := by
  have hd : Drop (wG N β i) (scH N i) :=
    ⟨wG_valid, twoG_valid, N^(-1 - sExp - β), by positivity,
      fun _ _ h => ((wG_ball hN).mp h).2.1⟩
  exact hd.trans (drop_two_cd hN (by exact_mod_cast hle))

theorem v_cd (hN : 0 < N) (hle : k ≤ i) :
    BoundOp (yG N C β d i) (cdGauge k) Y.v :=
  (BoundOp.of_ball yG_valid vG_valid Y.v fun _ _ h => h.1).post (vG_cd hN hle)

theorem w_cd (hN : 0 < N) (hle : k + 4 ≤ i) :
    BoundOp (yG N C β d i) (cdGauge k) Y.w :=
  (BoundOp.of_ball yG_valid wG_valid Y.w fun _ _ h => h.2.1).post (wG_cd hN hle)

theorem regularY (hN : 0 < N) (hle : k + 4 ≤ i) (hl : k ≤ C.l)
    (hC : C.α = 2) (hy : (yG N C β d i).mem y) : RegularY k y := by
  obtain ⟨hcap, hc⟩ := (yG_ball.mp hy.choose_spec).2.2.1
  rw [hC] at hcap
  exact ⟨(v_cd hN (by omega)).mem hy, (w_cd hN hle).mem hy,
    hcap.eq_zero_two hc.1.at_zero, (a_cd hl).mem hy, (H_cd hl).mem hy⟩

/-- A weak topology in which `v` can be approximated by cutoffs at
the right end. We go through a somewhat higher jet level.
For the slot costs the needed input will be supplied by `YSpaceAPI`. -/
theorem drop_cd_vG (hN : 1 ≤ N) (hi : 200 ≤ i) (hle : i + 6 ≤ k)
    (hs : ∃ A : ℝ, ∀ v : Tensor, ∀ r, cdGauge 100 v r →
      slotsG N d (fun j => clip (cropFreq N β) j v) (A*r)) :
    Drop (cdGauge k) (vG N β d i) := by
  have hp := one_pos.trans_le hN
  have hd : Drop (cdGauge k) (metricG (E := EAlg.Ten ℝ) N (4+i)) := by
    apply drop_cd_two hN
    · exact add_le_add (sExp_le (by omega)) le_rfl
    · exact_mod_cast (by omega : 4 ≤ 4+i+1)
    · exact_mod_cast (by omega : 4+i+1 ≤ k)
  obtain ⟨A, hs⟩ := hs
  obtain ⟨B, _, hb⟩ := hd.bound
  let D := max (max 1 A) (B/N^(5*β))
  have hd : 1 ≤ D := (le_max_left ..).trans (le_max_left ..)
  refine ⟨cdGauge_valid _, vG_valid, D, one_pos.trans_le hd, fun u r hu => ?_⟩
  rw [vG_ball hp, scC_ball hp]
  refine ⟨fun j hj => ?_, ?_, twoG_valid.mono (hb _ _ hu) ?_⟩
  · unfold midLevel at hj
    rw [← mul_assoc]
    exact CdBall.mono (CdBall.lower hu (by omega)) (le_mul_of_one_le_left hu.nonneg
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hN) hd))
  · exact slotsG_valid.mono (hs _ _ (CdBall.lower hu (by omega)))
      (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_left ..)) hu.nonneg)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      ((div_le_iff₀' (by positivity)).mp (le_max_right ..)) hu.nonneg

/-! ## The second cutoff -/

variable [DilationAPI] [Micro.TorBoxAPI]

/-- Cut off `y` (the input *including* the splitting correction),
which solves the model equation up to a decaying remainder and an
error of controlled cost. The cutoff can reduce the cost of the
decaying remainder to arbitrarily little. -/
theorem second_trim (hN : 1 ≤ N) (hC : C.α = 2) (hc : Crossover d d)
    {p q ε : ℝ} (hy : yG N C β d k y p) {M : Y → Force} (hM : TailOp j M)
    (hf : Fade0 f.1) (he : forceG N 2 k (f - M y) q)
    (hi : 4 ≤ i) (hij : i + 5 ≤ j) (hjk : j + 4 ≤ k) (hl : j ≤ C.l)
    (hε : 0 < ε) :
    ∃ m, yG N C β d k (trimY m y) (p+ε) ∧ forceG N 2 i (M (trimY m y)) (q+ε) := by
  have hn := one_pos.trans_le hN
  have hp := regularY hn hjk hl hC ⟨_, hy⟩
  have hf' : (cdGauge (j-4)).mem f.1 := by
    have ht := (force_cd hn (by omega : j-4 + 4 ≤ k)).mem ⟨_, he⟩
    have h := (cdGauge_valid _).add_mem ht (hM.mem y hp)
    simpa only [Prod.fst_sub, sub_add_cancel] using h
  have h₁ := hf.tiny_trim hf' (by omega : i < j-4)
  have h₂ := (cdGauge_drop (by omega : i ≤ j-4)).gbound (hM.comm y hp)
  have hv := drop_cd_plus hN hi
  have hs := hv.tgt.evValid.little_one.mp
    (hv.gbound ((cdGauge_evValid i).add h₂ h₁)) _ (half_pos hε)
  have he := forceG_mono hn (by omega) (by omega : i ≤ k) he
  have hb := cut_twoG hn he.1 (lt_add_of_pos_right q (half_pos hε))
  have ha := cut_yG hn hc hy (lt_add_of_pos_right p hε)
  apply ev_const.mp
  filter_upwards [ha, hp.cut, hs, hb] with _ ha hp hs hb
  refine ⟨_, ha, ?_⟩
  let z := trimY far y
  have hm : M z = ((M z).1, 0) := Prod.ext rfl (hM.zero z hp)
  rw [hm]
  apply force_pair
  have hm := hv.tgt.sub hs hb
  rw [Prod.fst_sub] at hm
  have ht : trim far (f.1 - (M y).1) = trim far f.1 - trim far (M y).1 :=
    smul_sub _ _ _
  rw [ht, sub_sub_eq_add_sub, add_assoc, add_comm (trim far f.1),
    ← add_assoc, sub_add_cancel, add_sub_cancel_right,
    add_left_comm, add_halves] at hm
  exact hm

end

open Filter

/-! ## Closure for gauges -/

section

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
  {p : Gauge E} {q : Gauge F} {s : E → Prop} {x y : E}

/-- Approximation, with no finiteness requirement. -/
def Approx (p : Gauge E) (s : E → Prop) (x : E) :=
  ∀ ε : ℝ, 0 < ε → ∃ y, s y ∧ p (x - y) ε

namespace Approx

theorem self (hp : p.Valid) (hx : s x) : Approx p s x :=
  fun _ he => ⟨x, hx, by rw [sub_self]; exact hp.zero_of_nonneg he.le⟩

theorem sub (hp : p.Valid) (hs : ∀ ⦃x y⦄, s x → s y → s (x-y))
    (hx : Approx p s x) (hy : Approx p s y) : Approx p s (x-y) := by
  intro ε he
  obtain ⟨_, hx, ha⟩ := hx _ (half_pos he)
  obtain ⟨_, hy, hb⟩ := hy _ (half_pos he)
  exact ⟨_, hs hx hy, by rw [sub_sub_sub_comm]; simpa only [add_halves] using hp.sub ha hb⟩

theorem collapse (hp : p.Valid) (hx : Approx p (Approx p s) x) : Approx p s x := by
  intro ε he
  obtain ⟨_, hy, ha⟩ := hx _ (half_pos he)
  obtain ⟨_, hz, hb⟩ := hy _ (half_pos he)
  exact ⟨_, hz, by simpa only [sub_add_sub_cancel, add_halves] using hp.add ha hb⟩

theorem map {t : F → Prop} (hx : Approx p s x) (f : E →ₗ[ℝ] F)
    (hf : BoundOp p q f) (ht : ∀ y, s y → t (f y)) : Approx q t (f x) := by
  obtain ⟨C, hp, hb⟩ := hf.bound
  intro ε he
  obtain ⟨y, hy, hd⟩ := hx _ (div_pos he hp)
  refine ⟨_, ht y hy, ?_⟩
  simpa only [map_sub, mul_div_cancel₀ _ hp.ne'] using hb hd

end Approx

end

/-- A descent with invariant, starting at any point satisfying the
invariant, approaches the fixed point. -/
theorem fixed_approx {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : Gauge E} {S : Set E} {f : E → E} {s : E → Prop} {x y : E}
    (h : Gauge.Descent p S f) (hs : ∀ x ∈ S, s x → s (f x))
    (hx : x ∈ S) (hx' : s x) (hy : y ∈ S) (hf : f y = y) : Approx p s y := by
  obtain ⟨r, hr⟩ := h.valid.sub_mem (h.mem hy) (h.mem hx)
  have he (n : ℕ) : ∃ z ∈ S, s z ∧ p (y-z) (r*(2⁻¹)^n) := by
    induction n with
    | zero => exact ⟨x, hx, hx', by simpa⟩
    | succ n ih =>
      obtain ⟨z, hz, hz', hr⟩ := ih
      have hr := h.lip hy hz hr
      rw [hf] at hr
      exact ⟨_, h.mapsTo hz, hs z hz hz', by rwa [pow_succ, ← mul_assoc, ← div_eq_mul_inv]⟩
  intro ε hp
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num : (2:ℝ)⁻¹ < 1)).const_mul r
  rw [mul_zero] at ht
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hp)).exists
  obtain ⟨_, _, hz, hr⟩ := he n
  exact ⟨_, hz, h.valid.mono hr hn.le⟩

/-! ## Right-silent approximation -/

section

variable {n i j k l : ℕ}

theorem silent_iff {E : Type*} [Zero E] {f : V n → E} :
    Silent f ↔ f =ᶠ[Right] 0 := by
  constructor
  · rintro ⟨R, h⟩
    exact (rad_right.eventually (eventually_ge_atTop R)).mono h
  · intro h
    obtain ⟨R, h⟩ := eventually_atTop.mp (eventually_comap.mp h)
    exact ⟨R, fun x hx => h _ hx x rfl⟩

section

variable {E : Type*} [AddCommGroup E] {f g : V n → E}

theorem silent_sub : Silent (f - g) ↔ f =ᶠ[Right] g := by
  rw [silent_iff]
  exact ⟨fun h => h.mono fun _ => sub_eq_zero.mp, fun h => h.mono fun _ => sub_eq_zero.mpr⟩

end

section

variable {E : Type*} [NormedAddCommGroup E] {f : V n → E}

theorem silent_fade (h : Silent f) : Fade0 f :=
  Fade0.zero.congr (silent_iff.mp h).symm

variable [NormedSpace ℝ E]

theorem Approx.fade (h : Approx (cdGauge i) Fade0 f) : Fade0 f := by
  refine .of_approx fun ε he => ?_
  obtain ⟨_, hg, he⟩ := h _ he
  exact ⟨_, hg, CdBall.eval he⟩

theorem Fade0.approx [FiniteDimensional ℝ E] (h : Fade0 f) (hf : (cdGauge i).mem f)
    (hle : j < i) : Approx (cdGauge j) Silent f := by
  intro ε he
  obtain ⟨m, he⟩ := h.trim_exists hf hle he
  exact ⟨_, silent_sub.mpr (trim_right m f).symm, by rwa [sub_sub_cancel]⟩

end

section

variable {y z : Y}

theorem silent_zero : SilentY 0 := ⟨.zero, .zero, .zero, .zero, .zero⟩

theorem silent_diff (hy : SilentY y) (hz : SilentY z) : SilentY (y - z) :=
  ⟨hy.v.sub hz.v, hy.w.sub hz.w, hy.c.sub hz.c, hy.a.sub hz.a, hy.H.sub hz.H⟩

theorem silent_low {v : Tensor} (hv : Silent v) : SilentY (Y.low v) :=
  ⟨hv, .zero, .zero, .zero, .zero⟩

theorem silent_trim (m : ℕ) (y : Y) : SilentY (y - trimY m y) := by
  constructor <;> exact silent_sub.mpr (trim_right m _).symm

end

theorem silent_phase {F : Gas.Phase n} (h : Silent F) (p : V 3) :
    Fade0 (fun x => F x p) :=
  silent_fade (h.of_zero fun _ h => congrFun h p)

theorem Approx.phase {F : Gas.Phase n} (h : Approx (Gas.phaseGauge l k) Silent F) (p : V 3) :
    Fade0 (fun x => F x p) := by
  refine .of_approx fun ε he => ?_
  obtain ⟨_, hg, he⟩ := h _ he
  exact ⟨_, silent_phase hg p, fun _ => he.abs_le⟩

theorem Approx.fadeY [SpaceHAPI] {N β : ℝ} {C : Calendar} {d : Core} {y : Y}
    (h : Approx (yG N C β d i) SilentY y) (hN : 0 < N) (hi : 4 ≤ i) : FadeY y :=
  ⟨(h.map Y.v (v_cd hN (Nat.zero_le i)) (fun _ h => silent_fade h.v)).fade,
   (h.map Y.w (w_cd hN hi) (fun _ h => silent_fade h.w)).fade,
   (h.map Y.a (a_cd le_rfl) (fun _ h => silent_fade h.a)).fade,
   (h.map Y.H (H_cd le_rfl) (fun _ h => h.H)).phase⟩

/-! ## Behavior of the splitting piece -/

theorem band_right {P : V n → Prop} (h : ∀ᶠ y in Right, P y) (A : ℝ) :
    ∀ᶠ x : V n in Right, ∀ y, y ≠ 0 → |ell y - ell x| ≤ A → P y := by
  obtain ⟨r, h⟩ := eventually_atTop.mp (eventually_comap.mp h)
  let s := max 1 r
  have hs : 0 < s := one_pos.trans_le (le_max_left ..)
  filter_upwards [ell_right.eventually (eventually_ge_atTop (Real.log s + A))]
    with x hx y hy ha
  refine h _ ((le_max_right ..).trans ((Real.log_le_log_iff hs
    (rad_pos_iff.mpr hy)).mp ?_)) y rfl
  change Real.log s ≤ ell y
  linarith only [hx, (abs_le.mp ha).1]

section

variable {P : Tensor →ₗ[ℝ] Tensor} {u v : Tensor}

/-- An operator by spots, with finite cost as a map into bounded
fields. Then it respects matching whenever inputs have enough
regularity: approximate their difference by silent fields. -/
structure Spots (i : ℕ) (P : Tensor →ₗ[ℝ] Tensor) : Prop where
  repr : ∃ Q : ℤ → Tensor →ₗ[ℝ] Tensor, ∀ f, P f = putSpots fun j => Q j (spot j f)
  cost : ∃ A : ℝ, ∀ f r, cdGauge i f r → cdGauge 0 (P f) (A*r)

namespace Spots

variable (h : Spots i P)
include h

theorem bound : BoundOp (cdGauge i) (cdGauge 0) P := by
  obtain ⟨A, ha⟩ := h.cost
  have hp := (ha 0 1 ((cdGauge_valid i).zero_of_nonneg zero_le_one)).nonneg
  rw [mul_one] at hp
  exact .linear (cdGauge_valid _) (cdGauge_valid _) _ ⟨A, hp, ha⟩

theorem agrees (he : u =ᶠ[Right] v) : P u =ᶠ[Right] P v := by
  obtain ⟨Q, h⟩ := h.repr
  rw [h u, h v]
  filter_upwards [punctured_right, band_right he (beltWidth + beltWidth)] with _ hx he
  exact spots_congr hx he _

theorem fade (hf : Fade0 u) (hu : (cdGauge k).mem u) (hle : i < k) :
    Fade0 (P u) := by
  refine ((hf.approx hu hle).map P h.bound fun _ hg => silent_fade ?_).fade
  apply silent_iff.mpr
  simpa only [map_zero] using h.agrees (silent_iff.mp hg)

end Spots

theorem clip_sum_right (he : u =ᶠ[Right] v) (s : Finset ℕ) (b : ℝ) :
    ∑ i ∈ s, clip b i u =ᶠ[Right] ∑ i ∈ s, clip b i v := by
  filter_upwards [punctured_right, band_right he (beltWidth + beltWidth)] with _ hx he
  rw [Finset.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => clip_congr hx he _ _

open Render.Gas

variable {d : Core} {y z : Y}

abbrev hint (N a : ℝ) (p : Parts) : Seed := (Parts.lo N a p, p.2)

theorem hint_mem [SpaceHAPI] [DilationAPI] {N β : ℝ} {C : Calendar}
    (hN : 0 < N) (hy : (yG N C β d i).mem y) (hl : l ≤ C.l) (a b : ℝ) :
    (srcG 1 l).mem (hint N a (crop b y)) := by
  have hv : (cdGauge l).mem (Parts.lo N a (crop b y)) := by
    have hv := (v_cd hN le_rfl).mem hy
    rw [Parts.lo, Parts.through_apply, crop_apply]
    exact (cdGauge_valid l).dom.sum_mem fun _ _ => clip_mem hv _ _ _
  obtain ⟨r, hv⟩ := hv
  obtain ⟨s, hH⟩ := (H_cd hl).mem hy
  exact ⟨max r s, CdBall.mono hv (le_max_left ..),
    phaseGauge_valid.mono hH (le_max_right ..)⟩

theorem residue_right {p q : Parts} {N a : ℝ}
    (hv : Parts.v N p =ᶠ[Right] Parts.v N q) (hu : u =ᶠ[Right] v) :
    residue N a d p u - residue N a d q v =ᶠ[Right]
      dStressSeed d.1 (hint N a p) - dStressSeed d.1 (hint N a q) := by
  filter_upwards [neighborhood_right hu, neighborhood_right (hv.add hu)]
    with _ hx he
  simp only [residue, Pi.add_apply, Pi.sub_apply, lhs_apply, quadOp_apply, cubicOp_apply,
    jPhys_congr hx, jPhys_congr he, add_sub_add_right_eq_sub]
  rw [fog, fog, mist, mist, Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub]

/-- Input changed by a right-silent field. Then so do the
frequency-localized parts (finite range on the cylinder), and we
assume the same for the statistical wave. Hence in the residue
difference, only a mist difference can survive down the right end,
and that decays by gas locality. Now apply the splitting operator to
the mist difference. The actual output difference agrees down the
right end. -/
theorem split_right {N a b : ℝ}
    (hd : Calendar.Solo l d) (hloc : Carve.GasLocal d.1) (hl : 12 ≤ l)
    (hP : Spots k P) (hk : k + 4 ≤ l)
    (hy : (srcG 1 l).mem (hint N a (crop b y)))
    (hz : (srcG 1 l).mem (hint N a (crop b z)))
    (ho : SilentY (y-z)) (he : u =ᶠ[Right] v) :
    Fade0 (P (residue N a d (crop b y) u) - P (residue N a d (crop b z) v)) := by
  let e := hint N a (crop b y) - hint N a (crop b z)
  have hm : (srcG 1 l).mem e := srcG_valid.sub_mem hy hz
  have hclip := clip_sum_right (silent_sub.mp ho.v)
  have hlo : Silent e.1 := by
    apply silent_sub.mpr
    simp only [Parts.lo, Parts.through_apply]
    exact hclip _ _
  have hh : Silent e.2 := ho.H
  have hf := mist_fade hd (by omega) hloc (lower_src hm hl) (silent_fade hlo) (silent_phase hh)
  have hk : k < k+1 := Nat.lt_succ_self _
  have hf := hP.fade hf (mist_mem hd hm (by omega) (by omega) (by omega)) hk
  rw [← map_sub]
  refine hf.congr (hP.agrees (EventuallyEq.symm ?_))
  rw [mist_sub hd (lower_src hy (by omega)) (lower_src hz (by omega))]
  exact residue_right (by rw [Parts.v_apply, Parts.v_apply]; exact hclip _ _) he

end

end

/-! ## Setup and regularity -/

local notation "Tune" => Stat.D.Tune
local notation "N" => Freq.N

/-- Parameters after selection of the split, including the station
(`s`, `ys`, `Xs`). -/
structure Setup where
  d : Core
  l : ℕ
  Ω : Weight
  r : ℝ
  op : Op
  X : Y → Tensor
  V : Y → Tensor
  p : Proposal
  pipe : VField →ₗ[ℝ] Tensor
  s : Core
  ys : Y
  Xs : Tensor

open Stat.D.Page (stipend)

namespace Setup

abbrev C (w : Setup) := Calendar.one w.l w.d

abbrev normY (w : Setup) (n : ℝ) (t : Tune) :=
  yG n w.C t.beta w.d

/-- Normalized metric perturbation. -/
abbrev x (w : Setup) (y : Y) := pert (w.X y) y

/-- Station counterpart (trivial weight). The statistical wave
here and in `x` is capital `X` (station value `Xs`). -/
abbrev xs (w : Setup) := pert w.Xs w.ys

abbrev reg (w : Setup) (k : ℕ) (y : Y) := Regular k w.d w.Ω (w.X y) y

/-- Model operator. -/
abbrev M (w : Setup) (y : Y) :=
  modelWith w.op w.d (w.X y) (w.Ω.val • y.u)

abbrev lift (w : Setup) (y : Y) := y + Y.low (w.V y)

/-- Normalized reduced operator: we want to solve for this to vanish. -/
abbrev vac (w : Setup) (y : Y) : Force :=
  white w.Ω w.d (w.X y) y

theorem vac_apply (w : Setup) (y : Y) :
    w.vac y = (w.Ω.val⁻¹ • reduced w.d (w.Ω.val • w.x y) (w.Ω.val • y.a), 0) := by
  rw [vac, white]
  rfl

abbrev plan (w : Setup) (y : Y) :=
  w.p w.d (w.X y) (w.Ω.val • y.u)

/-- Pointwise hypotheses, for each index. They will allow matching. -/
structure Charted (t : Tune) (w : Setup) : Prop where
  depth : t.k + 40 ≤ w.l
  solo : Calendar.Solo w.l w.d
  hatch : HatchOp w.d w.Ω w.r w.op
  mist : Carve.GasLocal w.d.1
  target : Target w.d w.s w.xs w.ys.a
  cross : Crossover w.d w.s
  wave (y : Y) : y.v =ᶠ[Right] w.ys.v → y.H =ᶠ[Right] w.ys.H → w.X y =ᶠ[Right] w.Xs

/-- Level of the primary solve. -/
def level (t : Tune) := t.k - 40

theorem levels {t : Tune} (h : t.Good) :
    auxLevel + 60 ≤ level t ∧ level t + 40 = t.k ∧ 10^9 ≤ bottomLevel ∧
      bottomLevel + 3 = auxLevel ∧ densityLevel + 8 = bottomLevel := by
  have := h.k
  exact ⟨by unfold level; omega, by unfold level; omega,
    bottomLevel_lb, by rw [auxLevel_eq, add_comm], add_comm ..⟩

variable [Freq] {t : Tune} {w : Hy Setup} {i k : ℕ} {y : Hy Y}

abbrev budget (t : Tune) (w : Hy Setup) (i : ℕ) (y : Hy Y) :=
  BudgetY w.C t w.d i y

abbrev budget0 (t : Tune) (w : Hy Setup) (y : Hy Y) :=
  budget t w bottomLevel y

/-- Hypotheses in the statistical problem. In particular, the
station solution has already been fixed. -/
structure Sound (t : Tune) (w : Hy Setup) : Prop where
  tune : t.Good
  cal : Calendar.Good w.C
  chart : Ev (Charted t w)
  station : w.ys ≲g[subpow, yG N w.C t.beta w.s t.k] stipend N t
  old : Std 1 w.Ω
  quiet : Ev (∀ y x, rad x ≤ 2*w.r → w.X y x = 0)
  proposal : GoodProposalWith w.op w.C t w.p w.pipe
  ready : Ready w.C t w.d w.X w.V
  spots : ∃ P : Hy (Tensor →ₗ[ℝ] Tensor), Ev (Spots (t.k+4) P) ∧
    ∀ y : Hy Y, budget0 t w y →
      Ev (w.V y = P (residue N t.ag w.d (crop (cropFreq N t.beta) y) (w.X y)))
  silence : Ev (∀ y u, Silent u → SilentY (w.plan y (u, 0)))

theorem wave_price {r : Hy ℝ} {g : Hy Tensor} (hg : CNice subpow N r g) (k : ℕ) :
    g ≲g[subpow, cdGauge k] N^k * r :=
  scC_at Freq.huge.pos (hg.scC (Freq.huge.one_lt.mono fun h => h.le) k) (.of_forall le_rfl)

theorem stipend_pos (t : Tune) : Ev (0 < stipend N t) := by
  filter_upwards [Freq.huge.pos, radius_pos t.δ] with _ hn hr
  exact mul_pos hr (by positivity)

/-- Cost below a strictly larger rate can be absorbed into an exact bound. -/
theorem afford {E : Type} [AddCommGroup E] [Module ℝ E] {g : Hy (Gauge E)}
    {p q : Hy ℝ} {a : Hy E} (hg : EvValid g) (ha : a ≲g[subpow, g] p)
    (h : p ≺ₛ q) (hq : Ev (0 < q)) : Ev (g a q) := by
  have ht := hg.little_iff.mp ((ha.trans_rel h.little).little_mono subpow.base_le) 1 one_pos
  filter_upwards [ht, hq] with _ ht hq
  rwa [one_mul, abs_of_pos hq] at ht

namespace Sound

variable (h : Sound t w)
include h

theorem peak (hy : budget t w bottomLevel y) (hi : i ≤ 100) :
    w.x y ≲g[subpow, cdGauge i] N^i * N⁻¹ := by
  refine (cdGauge_evValid i).add ?_ (wave_price (h.ready.wave hy).nice i)
  have hi := hi.trans (Nat.le_add_right 100 (bottomLevel/2))
  exact (scC_at Freq.huge.pos (peak_of_y (BudgetY.soft hy)) (.of_forall hi)).trans
    (by dgrow [h.tune.powers])

theorem secure [Later] {g : Hy Tensor} (hg : g ≲g[subpow, cdGauge 0] N⁻¹) :
    Ev (Secure (w.d.g + g)) := by
  have hs : Std 2 w.d := ((h.cal.old.mono (by decide : 1 ≤ 2)).map
    Calendar.K).of_mem_finite (.of_forall (Set.finite_singleton _)) (.of_forall rfl)
  let p (d : Core) (ε : ℝ) := 0 < ε ∧ ∀ g, cdGauge 0 g ε → Secure (d.g + g)
  obtain ⟨ε, he, hb⟩ := (hs.map p).ev_exists.mp (h.chart.mono fun h => solo_buffer h.solo)
  have hp := hb.mono And.left
  have hr : N⁻¹ ≺ₛ ε := by
    dgrow [freq_hints, hp, (he.map Inv.inv).level_bound.mono sharp_le]
  filter_upwards [hb, afford (cdGauge_evValid _) hg hr hp] with _ hb hg
  exact hb.2 g hg

theorem reg [Later] [SpaceHAPI] (hy : budget t w i y)
    (hi : RunLevel t i) (hk : k + 4 ≤ i) : Ev (w.reg k y) := by
  have hb := BudgetY.bot hy hi
  have hx := wave_price (h.ready.wave hb).nice
  have hs : w.X y ≲g[subpow, cdGauge 0] N⁻¹ := by simpa using hx 0
  have hm : w.x y ≲g[subpow, cdGauge 0] N⁻¹ := by simpa using h.peak hb (Nat.zero_le _)
  have hm : w.Ω.val • w.x y ≲g[subpow, cdGauge 0] N⁻¹ :=
    hm.map (h.chart.mono fun h _ => h.hatch.cost0)
  filter_upwards [h.chart, h.quiet, Freq.huge.pos, (hx k).mem, hy.mem,
    h.secure hs, h.secure hm] with _ hc hq hn hx hy hs hm
  have hl := hi.2.trans ((Nat.le_add_right ..).trans hc.depth)
  refine ⟨hx, regularY hn hk (by change k ≤ w.l; omega) rfl hy, ?_, hm, hs⟩
  funext x
  rw [Pi.smul_apply']
  rcases le_total w.r (rad x) with h | h
  · rw [hc.hatch.near x h, one_smul]
  · rw [hq _ _ (h.trans (by linarith only [hc.hatch.pos])), smul_zero]

theorem seat_price {z : Hy Y} (hz : z ≲g[subpow, w.normY N t i] stipend N t) :
    Ev (w.normY N t i z (radius N t.δ)) :=
  afford yG_evValid hz (by unfold stipend; dgrow [h.tune.powers]) (radius_pos t.δ)

theorem basepoint [DilationAPI] [Micro.TorBoxAPI] :
    ∃ m : Hy ℕ, trimY m w.ys ≲g[subpow, w.normY N t t.k] stipend N t := by
  obtain ⟨r, hr, hstipend⟩ := h.station
  have he : Ev (∃ m, w.normY N t t.k (trimY m w.ys) (r + stipend N t)) := by
    filter_upwards [h.chart, Freq.huge.pos, hr, stipend_pos t] with _ hc hn hr hp
    -- Inside, trim as far out as needed.
    exact ev_const.mp ((cut_yG hn hc.cross hr (lt_add_of_pos_right _ hp)).mono
      fun hb => ⟨_, hb⟩)
  obtain ⟨m, hm⟩ := ev_exists.mp he
  exact ⟨m, _, hm, hstipend.add (.refl _)⟩

theorem hoist (hy : y ≲g[subpow, w.normY N t t.k] stipend N t) :
    w.lift y ≲g[subpow, w.normY N t t.k] stipend N t := by
  have hb : budget t w t.k y := .of_ball (h.seat_price hy)
  have hv := (h.ready.paid (BudgetY.bot hb ⟨h.tune.bot_le, le_rfl⟩)).cost
  refine yG_evValid.add hy ((hv.map (.of_forall fun _ => yG_low.mpr)).trans ?_)
  unfold splitRate stipend
  dgrow [h.tune.powers]

end Sound

/-! ## Matching at the right end -/

omit [Freq] in section

variable {w : Setup} {y : Y}

/-- Qualitative agreements needed for the differential expression
and the final matching conclusion. -/
structure Match (w : Setup) (y : Y) : Prop where
  metric : Fade0 (w.x y - w.xs)
  command : Fade0 (y.a - w.ys.a)

theorem Charted.fits (h : Charted t w) (hr : w.reg i y) (hi : 4 ≤ i)
    (hm : Match w y) :
    Fade0 (w.d.g + w.Ω.val • w.x y - (w.s.g + w.xs)) ∧ Fade0 (w.vac y).1 := by
  rw [vac_apply]
  exact hr.fits h.solo h.hatch hi h.target hm.metric hm.command

theorem Charted.tailOp (h : Charted t w) (hr : w.reg i y) (hi : 12 ≤ i) (hle : i ≤ w.l) :
    TailOp i (w.M y) :=
  hr.tailOp h.solo h.hatch h.mist hi hle

theorem first_wave (h : Charted t w) (m : ℕ) :
    w.X (trimY m w.ys) =ᶠ[Right] w.Xs :=
  h.wave _ (trim_right _ _) (trim_right _ _)

theorem fade_of_eq {n : ℕ} {E : Type*} [NormedAddCommGroup E] {f g : SmoothBranching.V n → E}
    (h : f =ᶠ[Right] g) : Fade0 (f - g) :=
  Fade0.zero.congr (by simpa only [sub_self] using h.symm.sub (EventuallyEq.refl _ g))

theorem first_match (h : Charted t w) (m : ℕ) : Match w (trimY m w.ys) := by
  refine ⟨fade_of_eq ?_, fade_of_eq (trim_right _ _)⟩
  rw [x, xs, pert, pert, trim_metric]
  exact (trim_right _ _).add (first_wave h m)

end

omit [Freq] in
/-- The offset has the prescribed tail based on an already trimmed iterate. -/
def Nested (w : Setup) (y b : Y) : Prop :=
  (∃ m, y = trimY m w.ys) ∧ ∃ m, b = trimY m (w.lift y)

/-- Start `y` and offset `b` for Picard iteration. -/
structure Crossing (t : Tune) (w : Hy Setup) (y b : Hy Y) : Prop extends Sound t w where
  nested : Ev (Nested w y b)
  start : Ev (w.normY N t t.k y (radius N t.δ))
  cost : b ≲g[subpow, w.normY N t t.k] stipend N t
  toll : w.M y b ≲g[subpow, forceG N 2 (level t)] stipend N t

/-- The two cutoffs. We use the estimate on the unshifted defect
at top regularity; by going down a number of derivatives we can
then build a suitable offset for a shifted solve. -/
theorem Sound.crossing [Later] [SpaceHAPI] [DilationAPI] [Micro.TorBoxAPI]
    (h : Sound t w)
    (hd : ∀ y : Hy Y, budget t w t.k y →
      w.vac y - w.M y (w.lift y) ≲g[subpow, forceG N 2 t.k] stipend N t) :
    ∃ y b : Hy Y, Crossing t w y b := by
  obtain ⟨m, hm⟩ := h.basepoint
  let y : Hy Y := trimY m w.ys
  have hp := h.seat_price hm
  have hy : budget t w t.k y := .of_ball hp
  obtain ⟨q, hq, hq'⟩ := hd y hy
  obtain ⟨r, hr, hr'⟩ := h.hoist hm
  have hl := levels h.tune
  have he : Ev (∃ b, Nested w y b ∧
      w.normY N t t.k b (r + stipend N t) ∧
      forceG N 2 (level t) (w.M y b) (q + stipend N t)) := by
    have hs := h.reg hy ⟨h.tune.bot_le, le_rfl⟩ (k := level t + 5) (by omega)
    filter_upwards [h.chart, Freq.huge.one_lt, hs, hq, hr, stipend_pos t]
      with _ hc hn hs hq hr he
    have hle : level t + 5 ≤ w.l := by have := hc.depth; omega
    obtain ⟨n, hb⟩ := second_trim hn.le rfl hc.cross.refl hr
      (hc.tailOp hs (by omega) hle)
      (hc.fits hs (by omega) (first_match hc m)).2 hq
      (i := level t) (by omega) le_rfl (by omega) hle he
    exact ⟨_, ⟨⟨m, rfl⟩, n, rfl⟩, hb⟩
  obtain ⟨b, hb⟩ := ev_exists.mp he
  simp only [ev_and] at hb
  exact ⟨y, b, h, hb.1, hp, ⟨_, hb.2.1, hr'.add (.refl _)⟩, ⟨_, hb.2.2, hq'.add (.refl _)⟩⟩

end Setup

/-!
## Keeping the matching end

There is a suitable invariant to keep during Picard iteration. In
the `Y` component use, relative to the chosen start, **closure**
of right-silent fields. In particular qualitative decay follows.
We can track both the statistical wave and the splitting piece under
such changes, by continuity and partial locality. In the force
component we use decay directly.

In going from force to `Y`, we will have regularity to spare: we
can use right-silent approximation from decay in a weaker norm.
-/

namespace Setup

abbrev hull (w : Setup) (n : ℝ) (t : Tune) :=
  Approx (w.normY n t bottomLevel) SilentY

/-- The invariant on pairs `(y, f)`, computed relative to starting point `z`. -/
def Keeps (n : ℝ) (t : Tune) (w : Setup) (z : Y) (a : Y × Force) : Prop :=
  w.hull n t (a.1-z) ∧ Fade0 a.2.1

section

variable {w : Setup} {n : ℝ} {t : Tune} {y z : Y}

theorem hull_self : SilentY y → w.hull n t y := Approx.self yG_valid

theorem hull_sub : w.hull n t y → w.hull n t z → w.hull n t (y-z) :=
  Approx.sub yG_valid (fun _ _ => silent_diff)

theorem keeps_self : Keeps n t w z (z, 0) := by
  constructor
  · rw [sub_self]
    exact hull_self silent_zero
  · exact .zero

end

/-- Hull membership survives the iteration limit. -/
theorem fixed_hull {p : Gauge (Y × Force)} {S : Set (Y × Force)}
    {f : Y × Force → Y × Force}
    {w : Setup} {n : ℝ} {t : Tune} {z : Y} {a : Y × Force} {r : ℝ}
    (h : Gauge.Descent p S f)
    (hr : 0 < r)
    (hp : ∀ c ε, p c ε → w.normY n t bottomLevel c.1 (r * ε))
    (hz : (z, 0) ∈ S) (ha : a ∈ S) (hf : f a = a)
    (hs : ∀ c ∈ S, Keeps n t w z c → Keeps n t w z (f c)) :
    w.hull n t (a.1-z) := by
  refine Approx.collapse yG_valid (fun ε he => ?_)
  obtain ⟨_, hk, he⟩ := fixed_approx h hs hz keeps_self ha hf _ (div_pos he hr)
  refine ⟨_, hk.1, ?_⟩
  rw [sub_sub_sub_cancel_right]
  simpa only [mul_div_cancel₀ _ hr.ne', Prod.fst_sub] using hp _ _ he

variable [Freq]
variable {t : Tune} {w : Hy Setup} {b z y y' : Hy Y}

theorem hull_approx (hy : Ev (w.hull N t (y-z))) {τ : Hy ℝ} (hp : Ev (0 < τ)) :
    ∃ d : Hy Y, budget0 t w d ∧ Ev (SilentY (y + τ • d - z)) := by
  have he : Ev (∃ d : Y, w.normY N t bottomLevel d (radius N t.δ) ∧ SilentY (y + τ • d - z)) := by
    filter_upwards [hy, hp, radius_pos t.δ] with _ h hp hr
    obtain ⟨a, ha, hb⟩ := h _ (mul_pos hp hr)
    have hd := yG_valid.smul τ⁻¹ (yG_valid.neg hb)
    rw [abs_of_pos (inv_pos.mpr hp), inv_mul_cancel_left₀ hp.ne'] at hd
    refine ⟨_, hd, ?_⟩
    rwa [smul_inv_smul₀ hp.ne', add_sub_right_comm, neg_sub, add_sub_cancel]
  obtain ⟨d, hd⟩ := ev_exists.mp he
  exact ⟨d, .of_ball (ev_and.mp hd).1, (ev_and.mp hd).2⟩

namespace Crossing

variable (h : Crossing t w z b)
include h

theorem start_budget : budget0 t w z :=
  BudgetY.bot (.of_ball h.start) ⟨h.tune.bot_le, le_rfl⟩

variable [SpaceHAPI] [DilationAPI]

/-- Behavior on silent differences. -/
theorem of_silent (hy : budget0 t w y) (ho : Ev (SilentY (y-z))) :
    Ev (Fade0 (w.X y - w.X z) ∧ Fade0 (w.V y - w.V z)) := by
  obtain ⟨P, hp, hp'⟩ := h.spots
  have hz := h.start_budget
  filter_upwards [hp, hp' y hy, hp' z hz, h.chart, ho, h.nested,
    Freq.huge.pos, hy.mem, hz.mem] with _ hp hy' hz' hc ho hs hn hy hz
  have he : w.X y =ᶠ[Right] w.X z := by
    obtain ⟨m, hm⟩ := hs.1
    rw [hm] at ho ⊢
    exact (hc.wave y ((silent_sub.mp ho.v).trans (trim_right _ _))
      ((silent_sub.mp ho.H).trans (trim_right _ _))).trans (first_wave hc m).symm
  have := hc.depth
  rw [hy', hz']
  exact ⟨fade_of_eq he,
    split_right hc.solo hc.mist (by omega) hp (by omega)
      (hint_mem hn hy le_rfl _ _) (hint_mem hn hz le_rfl _ _) ho he⟩

/-- Extend to closure. Both the wave and the splitting correction
come with Lipschitz estimates; thus both have decaying change. -/
theorem approximate (hy : budget0 t w y) (hh : Ev (w.hull N t (y-z))) :
    Ev (Fade0 (w.X y - w.X z) ∧ Fade0 (w.V y - w.V z)) := by
  have he : Ev (∀ ε : ℝ, 0 < ε →
      (∃ u, Fade0 u ∧ cdGauge 0 (w.X y - w.X z - u) ε) ∧
      (∃ u, Fade0 u ∧ cdGauge 0 (w.V y - w.V z - u) ε)) := by
    refine ev_forall.mpr fun ε => ev_imp.mpr fun he => ?_
    let τ : Hy ℝ := min 1 ε
    have hp : Ev (0 < τ) := he.mono fun he => lt_min one_pos he
    have ht : τ ≲ 1 := .of_le (hp.mono le_of_lt) (.of_forall (min_le_left ..))
    obtain ⟨d, hd, ho⟩ := hull_approx hh hp
    have hb : budget0 t w (y + τ • d) := by
      refine yG_evValid.add hy ?_
      simpa only [one_mul] using yG_evValid.smul (Budget.bound_base.mpr ht) hd
    have hx := wave_price (h.ready.nice_diff hy hd ht) 0
    have hv := h.ready.paid_diff hy hd ht
    have hx := afford (cdGauge_evValid _) hx (by dgrow [h.tune.powers, hp]) hp
    have hv := afford vG_evValid hv (by unfold splitRate; dgrow [h.tune.powers, hp]) hp
    filter_upwards [h.of_silent hb ho, Freq.huge.pos, hx, hv] with _ hf hn hx hv
    have hv := (scC_ball hn).mp ((vG_ball hn).mp hv).1 0 (Nat.zero_le _)
    rw [pow_zero, one_mul] at hv
    refine ⟨⟨_, hf.1, ?_⟩, _, hf.2, ?_⟩
    · rw [sub_sub_sub_cancel_right, ← neg_sub]
      exact CdBall.mono ((cdGauge_valid _).neg hx) (min_le_right ..)
    · rw [sub_sub_sub_cancel_right, ← neg_sub]
      exact CdBall.mono ((cdGauge_valid _).neg hv) (min_le_right ..)
  exact he.mono fun he =>
    ⟨Approx.fade (fun ε h => (he ε h).1), Approx.fade (fun ε h => (he ε h).2)⟩

theorem matched (hy : budget0 t w y) (hh : Ev (w.hull N t (y-z))) :
    Ev (w.Match y) := by
  have hl := levels h.tune
  filter_upwards [h.approximate hy hh, h.chart, h.nested, Freq.huge.pos, hh]
    with _ hf hc hs hn hh
  have hm : w.Match z := by
    obtain ⟨m, hm⟩ := hs.1
    rw [hm]
    exact first_match hc m
  have hh := Approx.fadeY hh hn (by omega)
  have hxy : Fade0 (w.x y - w.x z) := by
    rw [x, x, pert, pert, add_sub_add_comm, ← map_sub]
    exact hh.metric.add hf.1
  exact ⟨by simpa only [sub_add_sub_cancel] using hxy.add hm.metric,
    by simpa only [map_sub, sub_add_sub_cancel] using hh.a.add hm.command⟩

variable [Later]

/-- From decay for the splitting correction to preservation of
the hull contribution. This is possible since the correction is
very regular. -/
theorem split [YSpaceAPI] (hy : budget0 t w y) (hh : Ev (w.hull N t (y-z))) :
    Ev (w.hull N t (Y.low (w.V y - w.V z))) := by
  have hl := levels h.tune
  have hc := YSpaceAPI.control h.cal h.tune (.of_forall rfl)
  filter_upwards [h.approximate hy hh, Freq.huge.one_lt, hc,
    (h.ready.paid hy).cost.mem, (h.ready.paid h.start_budget).cost.mem]
    with _ ha hn hc hy hz
  have hm := (vG_cd (one_pos.trans hn) le_rfl).mem (vG_valid.sub_mem hy hz)
  exact (ha.2.approx hm (by omega : bottomLevel + 6 < t.k)).map Y.low
    (bound_low.pre (drop_cd_vG hn.le (by omega) le_rfl hc)) (fun _ => silent_low)

variable {f g : Hy Force}

omit [Later] [DilationAPI] in
/-- Forces in the iteration also have extra regularity. A decaying
force therefore admits right-silent approximation at lower order.
Our proposal respects right-silence, and by continuity maps the
force itself into the hull. -/
theorem response (ha : Ansatz t bottomLevel (w.X y) (w.Ω.val • y.u))
    (hf : Ev ((forceG N 2 (level t)).mem f)) (hd : Ev (Fade0 f.1)) :
    Ev (w.hull N t (w.plan y f)) := by
  have hl := levels h.tune
  refine ev_forall.mpr fun ε => ev_imp.mpr fun he => ?_
  have hg : Ev (∃ u, Silent u ∧ forceG N 2 bottomLevel (f - (u, 0)) (N⁻¹ * ε)) := by
    filter_upwards [Freq.huge.one_lt, he, hf, hd] with _ hn he hf hd
    have hp := one_pos.trans hn
    obtain ⟨A, hA, hb⟩ := (drop_cd_plus hn.le (by omega : 4 ≤ bottomLevel)).bound
    have hm := (force_cd hp (by omega : bottomLevel + 1 + 4 ≤ level t)).mem hf
    obtain ⟨u, hu, he⟩ := hd.approx hm (Nat.lt_succ_self _) _
      (div_pos (mul_pos (inv_pos.mpr hp) he) hA)
    refine ⟨_, hu, ?_⟩
    have he := hb _ _ he
    rw [mul_div_cancel₀ _ hA.ne'] at he
    have hf : f - (u, 0) = (f.1-u, 0) :=
      Prod.ext rfl (by rw [Prod.snd_sub, force_zero hf]; exact sub_zero _)
    rw [hf]
    exact force_pair he
  obtain ⟨u, hu⟩ := ev_exists.mp hg
  have hb := h.proposal.bound (.of_forall rfl) ⟨le_rfl, h.tune.bot_le⟩ ha (ev_and.mp hu).2
  have hb := afford yG_evValid hb.1 (by dgrow [freq_hints, he]) he
  filter_upwards [hu, hb, h.silence] with _ hu hb hs
  rw [map_sub] at hb
  exact ⟨_, hs y u hu.1, hb⟩

/-- The step of Picard iteration preserves matching. We work here
just with the two update equations; in particular, only the
model operator at the *old* point is needed. -/
theorem step [YSpaceAPI]
    (hy : budget0 t w y) (hy' : budget0 t w y')
    (ha : Ansatz t bottomLevel (w.X y) (w.Ω.val • y.u))
    (hf : Ev ((forceG N 2 (level t)).mem f))
    (hs : Ev (y' = w.plan y f - (Y.low (w.V y) - b)))
    (hg : Ev (f - g = w.vac y - 0 - w.M y (y-y')))
    (hk : Ev (Keeps N t w z (y, f))) :
    Ev (Keeps N t w z (y', g)) := by
  have hh : Ev (w.hull N t (y-z)) := hk.mono And.left
  have hd : Ev (Fade0 f.1) := hk.mono And.right
  have hp := h.response ha hf hd
  have hv := h.split hy hh
  have hm := h.matched hy hh
  have hl := levels h.tune
  have hi : RunLevel t bottomLevel := ⟨le_rfl, h.tune.bot_le⟩
  have hle : 12 + 4 ≤ bottomLevel := by omega
  filter_upwards [hp, hv, hm, hh, hd, hs, hg, h.reg hy hi hle, h.reg hy' hi hle,
    h.nested, h.chart, Freq.huge.pos]
    with _ hp hv hm hh hd hs hg hy hy' hb hc hn
  have hh' : w.hull N t (y'-z) := by
    have he : y'-z = w.plan y f - Y.low (w.V y - w.V z) - (w.lift z - b) := by
      rw [hs, lift, map_sub]; abel
    rw [he]
    refine hull_sub (hull_sub hp hv) (hull_self ?_)
    obtain ⟨_, hm⟩ := hb.2
    rw [hm]
    exact silent_trim _ _
  have he := hull_sub hh hh'
  rw [sub_sub_sub_cancel_right] at he
  have hl : 12 ≤ w.l := by have := hc.depth; omega
  have hm' := (hc.tailOp hy le_rfl hl).fade _ (hy.regularY.sub hy'.regularY)
    (Approx.fadeY he hn (by omega))
  refine ⟨hh', show Fade0 g.1 from ?_⟩
  have hv := (hc.fits hy (by decide) hm).2
  rw [sub_zero] at hg
  rw [← sub_sub_cancel f g, hg]
  exact hd.sub (hv.sub hm')

end Crossing

end Setup

open Vacuum
local notation "J" => densityLevel

namespace Setup

/-! ## Secants -/

abbrev signal (w : Setup) (f : Tensor) :=
  w.Ω.val⁻¹ • gaugeC w.d.block (w.Ω.val • f)

/-- Longitudinal correction accompanying the metric. -/
abbrev gauge (w : Setup) (y : Y) :=
  w.signal (w.x y) - y.a

section

variable {t : Tune} {w : Setup} {y : Y} {f : Tensor} {k : ℕ}

def Hit (w : Setup) (f : Tensor) (y : Y) : Prop :=
  w.vac y = (f, 0) ∧ (cdGauge (J+1)).mem (w.x y) ∧ (cdGauge J).mem y.a

theorem signal_conic (ht : t.Good) (h : Charted t w) :
    Conic (J+1) J w.signal :=
  (gaugeC_conic (solo_block h.solo
    (by have := levels ht; have := h.depth; omega))).conjugate h.hatch.proper

theorem Hit.snapshot (hy : Hit w f y) (hs : Conic (J+1) J w.signal) :
    Snapshot w.d w.Ω f (w.x y) (w.gauge y) where
  metric := lower_cd hy.2.1 (Nat.le_succ _)
  gauge := (cdGauge_valid J).sub_mem (hs.mem hy.2.1) hy.2.2
  equation := by
    have hu : w.Ω.val * w.Ω.val⁻¹ = 1 :=
      funext fun _ => mul_inv_cancel₀ (w.Ω.pos _).ne'
    rw [gauge, smul_sub, signal, smul_smul, hu, one_smul]
    have he := congrArg Prod.fst hy.1
    rw [vac_apply] at he
    dsimp only at he
    rw [← he, smul_smul, hu, one_smul]
    rfl

theorem prospect (hs : Conic (J+1) J w.signal)
    (hh : (cdGauge k).mem (w.x y)) (hy : Hit w 0 y)
    (hp : ∀ f : Tensor, (cdGauge auxLevel).mem f →
      ∃ e > 0, ∃ H > 0, ∀ s : ℝ, 0 < s → s ≤ e →
        ∃ z : Y, Hit w (s • f) z ∧
          cdGauge (J+2) (w.x z - w.x y) (H*s) ∧
          cdGauge (J+2) (z.a - y.a) (H*s)) :
    Prospect k w.d w.Ω (w.x y) (w.gauge y) := by
  refine ⟨hh, hy.snapshot hs, fun f hf => ?_⟩
  obtain ⟨C, hc, h⟩ := hs.cost_sub
  obtain ⟨e, he, H, hH, hp⟩ := hp f hf
  refine ⟨e, he, C*H+H, by positivity, fun s he => ?_⟩
  obtain ⟨z, hz, hx, ha⟩ := hp s he.1 he.2
  refine ⟨_, _, hz.snapshot hs, ?_, ?_⟩
  · exact CdBall.mono (CdBall.lower hx (by omega))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) he.1.le)
  · rw [gauge, gauge, sub_sub_sub_comm, add_mul, mul_assoc]
    exact (cdGauge_valid _).sub (h hz.2.1 hy.2.1 (CdBall.lower hx (by omega)))
      (CdBall.lower ha (by omega))

theorem regular (hy : w.reg k y) : (cdGauge k).mem (w.x y) :=
  (cdGauge_valid _).add_mem hy.regularY.metric hy.wave

theorem hit (hy : w.reg k y) (hk : J+1 ≤ k) (he : w.vac y = (f, 0)) :
    w.Hit f y :=
  ⟨he, lower_cd (regular hy) hk, lower_cd hy.regularY.a (by omega)⟩

end

/-! ## Preparing the data -/

theorem clear_station {s : Hy Core} (hs : Background s) (hz : Ev (s.stress = 0)) :
    Ev (ClearCore s) := by
  have hg := scC_at (.of_forall one_pos) (hs.g.scC (.of_forall le_rfl) 4) (.of_forall le_rfl)
  have hb := scC_at (.of_forall one_pos) (hs.block.scC (.of_forall le_rfl) 4) (.of_forall le_rfl)
  filter_upwards [hg.mem, hb.mem, hs.good, hz] with _ hg hb hs hz using ⟨hg, hb, hs, hz⟩

theorem target_eq [Gravity.StressAPI] {w : Setup}
    (hs : ClearCore w.s) (hy : RegularY 4 w.ys) (hv : vacuum w.s w.Xs w.ys = 0) :
    reduced w.s w.xs w.ys.a = 0 := by
  have h : newCap w.s w.Xs w.ys = 0 := by
    rw [newCap, hs.stress, hy.cap, add_zero, zero_add]
    funext x
    rw [impost]
    simp [puncture, hs.stress, (Gravity.StressAPI.stressJ_linear _).map_zero]
  have he := congrArg Prod.fst hv
  rw [vacuum, h] at he
  simpa only [sub_zero] using! he

theorem charted [Gravity.StressAPI] [Gravity.API] [SpaceHAPI]
    {t : Tune} {w : Setup} {n : ℝ}
    (hn : 0 < n) (ht : t.Good) (hl : t.k + 40 ≤ w.l)
    (hd : Calendar.Solo w.l w.d) (hh : HatchOp w.d w.Ω w.r w.op)
    (hm : Carve.GasLocal w.d.1)
    (hs : ClearCore w.s) (hf : Fade0 (w.d.g - w.s.g) ∧ Fade0 (w.d.block - w.s.block))
    (hv : vacuum w.s w.Xs w.ys = 0)
    (hy : (yG n w.C t.beta w.s t.k).mem w.ys)
    (hx : (cdGauge (t.k+10)).mem w.Xs)
    (he : ∀ y : Y, y.v =ᶠ[Right] w.ys.v → y.H =ᶠ[Right] w.ys.H → w.X y =ᶠ[Right] w.Xs) :
    Charted t w := by
  have := levels ht
  have hp := regularY (k := 4) hn (by omega) (show 4 ≤ w.l by omega) rfl hy
  exact ⟨hl, hd, hh, hm,
    ⟨hs, hf.1, hf.2, (cdGauge_valid _).add_mem hp.metric (lower_cd hx (by omega)),
      hp.a, target_eq hs hp hv⟩,
    crossover (solo_clear hd) hs (solo_secure hd) hf.1 hf.2, he⟩

theorem ready [Freq] {t : Tune} {l : Hy ℕ} {d : Hy Core} {r : Hy ℝ}
    {X : Hy (Y → Tensor)} {L : Hy Splitter}
    (h : Surface l t d X r) (hs : GoodSplitter (Calendar.one l d) t L) :
    Ready (Calendar.one l d) t d X (L d X) where
  polynomial := by
    obtain ⟨n, hx⟩ := h.polynomial
    exact ⟨_, (hx.mono fun h => h.mono (by omega : n ≤ 3*(n+1))).and
      (hs.polynomial n d X (.of_forall rfl) hx)⟩
  wave _ hy := let ⟨_, _, a⟩ := h.yields hy; ⟨_, a.packet, a.amplitude, a.eqn, a.rest⟩
  fade _ hy := h.fade hy
  paid _ hy := let ⟨_, _, a⟩ := h.yields hy; hs.split (.of_forall rfl) hy a

def Goal [Freq] (t : Tune) (w : Hy Setup) : Prop :=
  ∃ (h : Hy Tensor) (v : Hy VField),
    (h ≲g[subpow, cdGauge 0] N⁻¹) ∧ (h ≲g[subpow, cdGauge 1] 1) ∧
    Ev (Prospect (t.k-100) w.d w.Ω h v ∧ Fade0 (w.d.g + w.Ω.val • h - (w.s.g + w.xs)))

theorem hatch [Gravity.StressAPI] [Gravity.API] [SpaceHAPI] [ProjectionAPI]
    (h : ∀ [Freq] [Later] t w, Sound t w → Goal t w) : HatchAPI := by
  constructor
  intro _ _ l t d Ω r op p pipe X s P XS ys hc ht hh hold hm hprop hsil hx hs hz hf hv hw he
  obtain ⟨L, hL⟩ := ProjectionAPI.plan hc ht
  let w : Hy Setup := ⟨d, l, Ω, r, op, X, L d X, p, pipe, s, ys, XS ys⟩
  have hy : Ev (yG N w.C t.beta s t.k ys (salary N t)) :=
    hv.mono fun h => ((Press.printed rfl).mp h).2.2
  refine h t w ⟨ht, hc, ?_, ?_, hold, hx.quiet, hprop, ready hx hL, ?_, ?_⟩
  · have hl : Ev (t.k + 40 ≤ w.l) :=
      (hc.huge.const_lt (t.k + 40 : ℕ)).mono fun h => Nat.cast_le.mp h.le
    filter_upwards [Freq.huge.pos, hl, one_solo hc, hh, hm, clear_station hs hz,
      hf, hv, hy, hw, he] with _ hn hl hd hh hm hs hf hv hy hw he
    exact charted hn ht hl hd hh hm hs hf hv.1 ⟨_, hy⟩ hw
      (fun y a b => silent_sub.mp (he y (silent_sub.mpr a) (silent_sub.mpr b)))
  · exact ⟨_, hy, by unfold salary stipend; dgrow [ht.powers]⟩
  · obtain ⟨_, hs, he⟩ := hL.localize d (.of_forall rfl)
    exact ⟨_, hs.mono (fun h => ⟨h.1, h.2⟩), he X⟩
  · exact hsil.mono fun h _ u hu => h d rfl _ _ u hu

/-! ## Running the iteration -/

open Stat.D.Page

abbrev form (w : Setup) := imprinting w.Ω w.op

abbrev page (w : Setup) : Page := ⟨w.d, w.X, w.V⟩

theorem defect_zero (w : Setup) (y : Y) :
    (w.form 0).defect w.page y = w.vac y - w.M y (w.lift y) := by
  have he : (w.form 0).split w.page y = Y.low (w.V y) := sub_zero _
  rw [Form.defect, he]
  rfl

variable [Freq]

abbrev good (t : Tune) (w : Hy Setup) (b : Hy Y) :=
  Page.Good w.C t w.p w.pipe w.page (w.form b)

variable {t : Tune} {w : Hy Setup} {z b : Hy Y}

theorem Crossing.initial (h : Crossing t w z b) :
    In w.C t w.page (level t) (z, 0) := by
  have := levels h.tune
  filter_upwards [h.start, Freq.huge.pos, demand_pos (t := t)] with _ hs hn hd
  exact ⟨yG_mono hn (by omega) (by omega) hs, forceG_valid.zero_of_nonneg hd.le⟩

variable [Later] [SpaceHAPI] [DilationAPI]

/-- We can start with our matching tail and good estimates
for the *shifted* problem. -/
theorem Sound.begin [Micro.TorBoxAPI] [FormAPI] [PillarAPI] (h : Sound t w) :
    ∃ z b : Hy Y, Crossing t w z b ∧ good t w b (level t) := by
  have h0 : good t w 0 t.k :=
    FormAPI.start (D := w.page) (l := w.l) (op := w.op) (r := w.r)
      h.cal h.tune (h.chart.mono fun h => h.hatch) h.old h.proposal h.ready h.quiet
  obtain ⟨z, b, hc⟩ := h.crossing fun y hy => by
    simp only [← defect_zero]
    exact h0.small h0.level le_rfl hy
  have := levels h.tune
  have hl : RunLevel t (level t) := ⟨by omega, by omega⟩
  refine ⟨z, b, hc, PillarAPI.seat (f := w.form 0)
    (h0.weaken hl hl.2) hc.initial.y (by omega) ?_ hc.toll⟩
  exact hc.cost.map (Freq.huge.pos.mono fun hn _ => yG_mono hn (by omega) (by omega))

theorem Crossing.invariant [YSpaceAPI] (h : Crossing t w z b) (hg : good t w b (level t)) :
    Ev (∀ c ∈ w.page.region N w.C t (level t),
      Keeps N t w z c → Keeps N t w z (w.page.step w.p (w.form b) 0 c)) := by
  simp only [ev_forall, ev_imp]
  intro c hc hk
  let d : Hy Pair := w.page.step w.p (w.form b) 0 c
  change In w.C t w.page (level t) c at hc
  have hd : In w.C t w.page (level t) d := (hg.inward .zero hc).mono fun h => h.1
  have hy := hc.y.bot hg.level
  exact h.step hy (hd.y.bot hg.level)
    (hg.ansatz h.tune.bot_run hg.level.1 hy)
    (hc.f.mono fun h => ⟨_, h⟩)
    (.of_forall (by intro; unfold Page.step; rfl))
    (hg.force_gap hc) hk

abbrev solved (t : Tune) (w : Hy Setup) (b : Hy Y) :=
  Solved w.C t w.p w.pipe w.page (w.form b)

variable [CageAPI] {c : Hy Pair}

theorem Crossing.solution_match [YSpaceAPI] (h : Crossing t w z b)
    (hc : solved t w b (level t) 0 c) : Ev (w.Match c.1) := by
  have := levels h.tune
  refine h.matched (hc.inside.y.bot hc.level) ?_
  have hd := hc.descent_pred (by omega) hc.req
  filter_upwards [hd, radius_pos t.δ, Freq.huge.pos, h.initial, hc.inside,
    hc.fixed, h.invariant hc.toGood] with _ hd hr hn hz hc hf hi
  exact fixed_hull hd hr
    (fun _ _ he => yG_mono hn (by omega) (by omega) ((pairG_ball hn).mp he).1)
    hz hc hf hi

variable [YSpaceAPI] [CrudeAPI]

/-- Read the secant and matching conclusions from this solution. -/
theorem Crossing.finish (h : Crossing t w z b)
    (hc : solved t w b (level t) 0 c) : Goal t w := by
  have := levels h.tune
  have hp := hc.prox (P := w.Hit) (by omega) (fun f d hd => by
    have hr := h.reg hd.inside.y hd.level (k := J+1) (by omega)
    exact (hr.and hd.equation).mono fun ⟨hr, he⟩ => hit hr le_rfl he)
  have hy := hc.inside.y.bot hc.level
  refine ⟨w.x c.1, w.gauge c.1, ?_, ?_, ?_⟩
  · simpa using h.peak hy (Nat.zero_le _)
  · exact (h.peak hy (by decide)).trans (by dgrow [freq_hints])
  · have hr := h.reg hc.inside.y hc.level (k := t.k-100) (by omega)
    filter_upwards [hp, hr, hc.equation, h.solution_match hc, h.chart]
      with _ hp hr he hm hw
    exact ⟨prospect (signal_conic h.tune hw) (regular hr) (hit hr (by omega) he) hp,
      (hw.fits hr (by omega) hm).1⟩

theorem Sound.goal [Micro.TorBoxAPI] [FormAPI] [PillarAPI] (h : Sound t w) : Goal t w :=
  let ⟨_, _, hc, hg⟩ := h.begin
  hc.finish (hg.solved (by have := levels h.tune; omega) .zero)

end Setup

/-- Interior vacuum solve with matching end (gauged equation). -/
public theorem mkHatch [Gravity.StressAPI] [Gravity.API] [SpaceHAPI] [ProjectionAPI]
    [DilationAPI] [Page.CageAPI] [Page.CrudeAPI] [YSpaceAPI] [Micro.TorBoxAPI]
    [FormAPI] [PillarAPI] : HatchAPI :=
  Setup.hatch fun _ _ => Setup.Sound.goal

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Cone.Shell.mkHatch

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Cone.Shell
