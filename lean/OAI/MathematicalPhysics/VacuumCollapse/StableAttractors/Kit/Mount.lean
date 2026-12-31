module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Mount.SeatLimits
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzFrames
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthFarLabels
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Entries
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Extensions.Filter.Tendsto
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Mounting gate coframes by a positive null frame with slip

`Ready` is frame data F headed by velocity at p. `chair` produces the desired
coframe mounting a distinguished label on p, with slip parameter controlling
the other labels' directions (`slip_read`). `boost` chooses F so as to aim
them toward a target.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Mount

set_option autoImplicit false
open Filter Topology
open scoped Accelerate FastAdditive

open Extensions
open scoped Entries Price

open Set Mat

/-! ## Ordinary data

`p`: spatial momentum in actual coordinates. `L`: port label of a distinguished
ray (possibly “ghost” compared with the actual circuit). Choose a positive
null frame F headed by the corresponding velocity. This determines a
mounting of the label diagram, with an extra 2D slip freedom:
the little-group null translations fixing that column.
-/

abbrev vel (g : Mat 4) (p : X 3) := Ray.vel g 0 p

def mom (g : Mat 4) (v : X 4) := X.tail (g.mv v)

def unit (p : X 3) := (len p)⁻¹ • p

structure Ready (g : Mat 4) (p : X 3) (F : Mat 4) : Prop where
  temporal : Temporal g
  ne : p ≠ 0
  frame : NullFrame g F
  first : F.col 0 = vel g p
  det_pos : 0 < F.det

variable {p q : X 3} {g F : Mat 4}

lemma mom_vel (hg : Temporal g) (p) : mom g (vel g p) = p := by
  rw [mom, vel, Ray.mv_vel hg]
  exact X.tail_cons ..

lemma vel_scale (g) (p) {a : ℝ} (ha : 0 ≤ a) : vel g (a • p) = a • vel g p := by
  simpa only [vel, mul_zero] using Ray.vel_dil g 0 ha p

lemma unit_eq (h : len p = 1) : unit p = p := by simp [unit, h]

lemma unit_scale (p) {a : ℝ} (ha : 0 < a) : unit (a • p) = unit p := by
  rw [unit, len_smul, abs_of_pos ha, mul_inv_rev, smul_smul, inv_mul_cancel_right₀ ha.ne']
  rfl

lemma len_unit (hp : p ≠ 0) : len (unit p) = 1 := by
  rw [unit, len_smul, abs_inv, abs_len, inv_mul_cancel₀ (len_ne_zero.mpr hp)]

lemma unit_cont (hp : p ≠ 0) : ContinuousAt unit p :=
  (continuous_len.continuousAt.inv₀ (len_ne_zero.mpr hp)).smul continuousAt_id

lemma vel_smooth (hg : Temporal g) (hp : p ≠ 0) :
    CAt ⊤ (fun x : Mat 4 × X 3 => vel x.1 x.2) (g, p) :=
  ContDiffAt.comp (g, p) (Ray.vel_reg hg ((Ray.radicand_zero_pos hg).mpr hp))
    (contDiffAt_fst.prodMk (contDiffAt_const.prodMk contDiffAt_snd))

lemma unit_ne (h : len p = 1) : p ≠ 0 := len_ne_zero.mp (h.symm ▸ one_ne_zero)

lemma mom_scale (g v) (a : ℝ) : mom g (a • v) = a • mom g v := by simp [mom]

lemma skew (hg : Temporal g) (hp : len p = 1) (hq : len q = 1) (hne : p ≠ q) :
    g.bil (vel g p) (vel g q) < 0 := by
  have hpv := Ray.lightlike_vel hg (unit_ne hp)
  have hqv := Ray.lightlike_vel hg (unit_ne hq)
  refine lt_of_le_of_ne (hg.bil_nonpos hpv.future hqv.future) ?_
  intro he
  obtain ⟨a, ha, haq⟩ := hg.bil_eq_zero hpv.future hqv.future hpv.ne he
  have he' := congrArg (mom g) haq
  rw [mom_vel hg, mom_scale, mom_vel hg] at he'
  rw [he', len_smul, hp, mul_one, abs_of_nonneg ha] at hq
  exact hne (by rw [he', hq, one_smul])

def slip (s : X 2) : Mat 4 := ![
  ![1, -s 0, -s 1, -(s ⬝ᵥ s) / 2],
  ![0, 1, 0, s 0],
  ![0, 0, 1, s 1],
  ![0, 0, 0, 1]
]

lemma pull_slip (s) : nullMink.pull (slip s) = nullMink := by
  entries (defs := [slip, nullMink])

lemma slip_inverse (s) : (slip s).inv = slip (-s) :=
  inv_eq_right_inv (by entries (defs := [slip]))

lemma det_slip (s) : (slip s).det = 1 := by entries (defs := [slip])

def chair (x : X 4) (L : Label) (F : Mat 4) (s : X 2) : Seat :=
  ⟨x, L.frame.mm ((slip s).mm F.inv)⟩

variable {L M : Label}

lemma chair_inv (h : Ready g p F) (x L s) :
    (chair x L F s).A.inv = F.mm ((slip (-s)).mm L.frame.inv) := by
  unfold chair
  simp [inv_mm, slip_inverse, inv_inv h.frame.det, mm_assoc]

lemma samples (h : Ready g p F) (hl : L.Ok) (x s) :
    (chair x L F s).frame L = F.mm (slip (-s)) := by
  rw [Seat.frame, chair_inv h, mm_assoc, mm_assoc,
    inv_mm_self hl.nullFrame.det, mm_one]

private lemma seat_col (c : Seat) (L) : (c.frame L).col 0 = c.A.inv.mv L.ray :=
  c.first L

lemma chair_col (h : Ready g p F) (hl : L.Ok) (x s) :
    ((chair x L F s).frame L).col 0 = vel g p := by
  rw [samples h hl, ← h.first]
  entries (defs := [slip, Mat.col])

lemma chair_proj (hl : L.Ok) (x F s) (i) :
    (chair x L F s).proj L i = ((slip s).mm F.inv) i.succ := by
  let c := chair x L F s
  calc
    _ = (L.frame.inv.mm c.A) i.succ := by
      change (L.proj.mm c.A) i = _
      funext j
      unfold mm
      rw [hl.proj_eq]
    _ = _ := by unfold c chair; simp [← mm_assoc, inv_mm_self hl.nullFrame.det]

lemma chair_row (hl : L.Ok) (x F s) :
    (chair x L F s).proj L 0 = (chair x L F 0).proj L 0 + s 0 • (chair x L F 0).proj L 2 := by
  rw [chair_proj hl, chair_proj hl, chair_proj hl]
  entries (defs := [slip])

lemma chair_coframe (h : Ready g p F) (hl : L.Ok) (x s) :
    Coframe g (chair x L F s).A := by
  let A := (chair x L F s).A
  have hd : 0 < A.det := by
    simpa only [A, chair, det_mm, hl.det_frame, det_slip, one_mul, det_inv, inv_pos] using h.det_pos
  have hp : (mink 3).pull A = g := by
    change (mink 3).pull (Mat.mm _ _) = _
    rw [pull_mm, show (mink 3).pull L.frame = nullMink from hl.nullFrame,
      pull_mm, pull_slip, h.frame.pull_inv]
  have hep : A.mv (vel g p) = L.ray := by
    rw [← chair_col h hl x s, seat_col]
    exact mv_inv_mv hd.ne' _
  apply Coframe.of_witness h.temporal hp hd (Ray.future_vel h.temporal le_rfl p)
  rw [hep, L.ray_zero]
  exact hl.freq_pos

lemma launch (h : Ready g p F) (hl : L.Ok) (x s) :
    (chair x L F s).center L = (X.tail x, p) := by
  refine Prod.ext rfl ?_
  change X.tail ((chair x L F s).cov L) = p
  rw [← Seat.frame_cov _ (chair_coframe h hl x s) hl,
      show ((chair x L F s).frame L).tp 0 = vel g p from chair_col h hl x s]
  exact mom_vel h.temporal p

/-! ## Reading directions and slips -/

def dir (c : Seat) (L : Label) := unit (c.center L).2

lemma dir_unit {c : Seat} (hc : Coframe g c.A) (hl : L.Ok) : len (dir c L) = 1 :=
  len_unit (Ray.freq_pos.mp (c.freq_pos hc hl))

lemma dir_vel {c : Seat} (hc : Coframe g c.A) (hl : L.Ok) :
    vel g (dir c L) = (Ray.freq (c.center L))⁻¹ • c.A.inv.mv L.ray := by
  rw [dir, unit, vel_scale _ _ (inv_nonneg.mpr (len_nonneg _)), vel, c.vel hc hl, ← seat_col]
  rfl

/-- Read abstract direction of a slot, given its mounted launch direction. -/
def read (g A : Mat 4) (z : X 3) :=
  let y := A.mv (vel g z)
  (y 0)⁻¹ • X.tail y

lemma get_dir {c : Seat} (hc : Coframe g c.A) (hl : L.Ok) :
    read g c.A (dir c L) = L.dir := by
  have hp := (c.freq_pos hc hl).ne'
  simp only [read, dir_vel hc hl, mv_smul, mv_inv_mv hc.det_ne, X.tail_smul,
    Pi.smul_apply, smul_eq_mul, L.ray_zero, L.ray_tail, smul_smul]
  rw [inv_mul_cancel₀ (mul_ne_zero (inv_ne_zero hp) hl.freq_ne), one_smul]

lemma mvVel_reg (hg : Temporal g) (hp : p ≠ 0) (A : Mat 4) :
    CAt ⊤ (fun z : Mat 4 × Mat 4 × X 3 => z.2.1.mv (vel z.1 z.2.2)) (g, A, p) :=
  CAt.mv (by unfold CAt; fun_prop)
    (ContDiffAt.comp (f := fun z : Mat 4 × Mat 4 × X 3 => (z.1, z.2.2)) (g, A, p)
      (vel_smooth hg hp) (contDiffAt_fst.prodMk contDiffAt_snd.snd))

lemma read_reg {c : Seat} (hc : Coframe g c.A) (hl : L.Ok) :
    CAt ⊤ (fun z : Mat 4 × Mat 4 × X 3 => read z.1 z.2.1 z.2.2) (g, c.A, dir c L) := by
  have hp : c.A.mv (vel g (dir c L)) 0 ≠ 0 := by
    rw [dir_vel hc hl, mv_smul, mv_inv_mv hc.det_ne, Pi.smul_apply, smul_eq_mul, L.ray_zero]
    exact mul_ne_zero (inv_ne_zero (c.freq_pos hc hl).ne') hl.freq_ne
  have hy := mvVel_reg hc.temporal (unit_ne (dir_unit hc hl)) c.A
  exact ContDiffAt.comp (g, c.A, dir c L) (g := fun y : X 4 => (y 0)⁻¹ • X.tail y)
    (by fun_prop (disch := exact hp)) hy

def side (v : X 4) : X 2 := (v 3)⁻¹ • ![v 1, v 2]
def off (L M : Label) := L.frame.inv.mv M.ray

/-- Recover slip affinely from a regular slot's launch direction, taking `B = F.inv`.
This computes the screen-to-last ratio in frame coordinates. -/
def look (g B : Mat 4) (d : X 3) := side (B.mv (vel g d))

lemma off_neg (hl : L.Ok) (hm : M.Ok) (hne : L.dir ≠ M.dir) :
    off L M 3 < 0 := by
  unfold off
  have he := hl.proj_eq 2
  rw [L.proj_last] at he
  change L.cov = L.frame.inv 3 at he
  unfold mv
  rw [← he]
  change dotProduct _ _ < 0
  rw [hl.cov_dot_ray hm]
  exact mul_neg_of_neg_of_pos
    (neg_lt_zero.mpr (div_pos (mul_pos hl.freq_pos hm.freq_pos) (by norm_num)))
    (sq_pos_of_ne_zero (len_ne_zero.mpr (sub_ne_zero.mpr hne)))

lemma tilted (h : Ready g p F) (hl : L.Ok) (hm : M.Ok) (x s) :
    F.inv.mv (vel g (dir (chair x L F s) M)) =
      (Ray.freq ((chair x L F s).center M))⁻¹ • (slip (-s)).mv (off L M) := by
  rw [dir_vel (chair_coframe h hl x s) hm, mv_smul, chair_inv h, mm_mv,
      inv_mv_mv h.frame.det, mm_mv, off]

lemma side_slip (s : X 2) {a : ℝ} (ha : a ≠ 0) {v : X 4} (hv : v 3 ≠ 0) :
    side (a • (slip s).mv v) = side v + s := by
  entries (defs := [side, slip]) [ha, hv]

lemma slip_read (h : Ready g p F) (hl : L.Ok) (hm : M.Ok) (hne : L.dir ≠ M.dir) (x s) :
    look g F.inv (dir (chair x L F s) M) = side (off L M) - s := by
  rw [look, tilted h hl hm, side_slip _ (inv_ne_zero
    ((chair x L F s).freq_pos (chair_coframe h hl x s) hm).ne')
    (off_neg hl hm hne).ne, sub_eq_add_neg]

lemma slip_last (s v) : (slip s).mv v 3 = v 3 := by entries (defs := [slip])

lemma side_reg (v : X 4) (hv : v 3 ≠ 0) : CAt ⊤ side v := by
  unfold side CAt
  rw [contDiffAt_pi]
  intro i
  have ct (j) := contDiffAt_apply (n := (⊤ : ℕ∞)) ℝ ℝ j v
  fin_cases i
  · exact ((ct 3).inv hv).mul (ct 1)
  · exact ((ct 3).inv hv).mul (ct 2)

lemma look_reg (h : Ready g p F) (hl : L.Ok) (hm : M.Ok) (hne : L.dir ≠ M.dir) (x s) :
    CAt ⊤ (fun z : Mat 4 × Mat 4 × X 3 => look z.1 z.2.1 z.2.2)
      (g, F.inv, dir (chair x L F s) M) := by
  have hc := chair_coframe h hl x s
  have hp : F.inv.mv (vel g (dir (chair x L F s) M)) 3 ≠ 0 := by
    rw [tilted h hl hm, Pi.smul_apply, slip_last, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero ((chair ..).freq_pos hc hm).ne') (off_neg hl hm hne).ne
  exact ContDiffAt.comp _ (g := side)
    (f := fun z : Mat 4 × Mat 4 × X 3 => z.2.1.mv (vel z.1 z.2.2))
    (side_reg _ hp) (mvVel_reg h.temporal (unit_ne (dir_unit hc hm)) F.inv)

/-! ## Limits -/

lemma slip_cont : Continuous slip := by
  rw [continuous_iff_continuousAt]
  intro s
  unfold slip dotProduct
  apply continuousAt_four <;> apply continuousAt_four <;> apply Continuous.continuousAt <;> fun_prop

section
variable {ι : Type*} {l : Filter ι}

lemma ready_limit [l.NeBot] (hg : Temporal g) (hp : p ≠ 0) {g' p' F'}
    (hg' : Tendsto g' l (𝓝 g)) (hp' : Tendsto p' l (𝓝 p)) (hF' : Tendsto F' l (𝓝 F))
    (h : ∀ᶠ i in l, Ready (g' i) (p' i) (F' i)) :
    Ready g p F := by
  have hf : NullFrame g F := tendsto_nhds_unique_of_eventuallyEq
    (hg'.pull_vc hF')
    tendsto_const_nhds (h.mono fun _ hi => hi.frame)
  refine ⟨hg, hp, hf, ?_, ?_⟩
  · have hc : Continuous (fun A : Mat 4 => A.col 0) := by unfold col; fun_prop
    exact tendsto_nhds_unique_of_eventuallyEq (hc.continuousAt.tendsto.comp hF')
      ((vel_smooth hg hp).continuousAt.tendsto.comp (hg'.prodMk_nhds hp'))
      (h.mono fun _ hi => hi.first)
  · exact lt_of_le_of_ne (ge_of_tendsto (Mat.continuous_det.continuousAt.tendsto.comp hF')
      (h.mono fun _ hi => hi.det_pos.le)) (Ne.symm hf.det)

lemma chair_limit {L' F' s' s} (hl : L.Ok) (hd : F.det ≠ 0)
    (hl' : Tendsto L' l (𝓝 L)) (hf : Tendsto F' l (𝓝 F)) (hs : Tendsto s' l (𝓝 s))
    (x) (x' : ι → X 4) :
    Tendsto (fun i => (chair (x' i) (L' i) (F' i) (s' i)).A) l (𝓝 (chair x L F s).A) :=
  ((frame_cont hl).tendsto.comp hl').mm
    ((slip_cont.continuousAt.tendsto.comp hs).mm (hf.mat_inv hd))

lemma dir_limit {c : Seat} {c' : ι → Seat} {L'}
    (hc : Coframe g c.A) (hl : L.Ok)
    (hc' : Tendsto (fun i => (c' i).A) l (𝓝 c.A)) (hl' : Tendsto L' l (𝓝 L)) :
    Tendsto (fun i => dir (c' i) (L' i)) l (𝓝 (dir c L)) :=
  (unit_cont (Ray.freq_pos.mp (c.freq_pos hc hl))).tendsto.comp (center_limit hc' hl')

end

/-! ## Availability of abstract directions -/

lemma has_label (hp : len p = 1) :
    ∃ L : Label, L.Ok ∧ L.freq = 1 ∧ L.dir = p := by
  have h := len_sq_dot p
  rw [hp, one_pow, dotProduct, Fin.sum_univ_three] at h
  -- Complete by reflection with normal p + s e_z.
  obtain ⟨s, hs, hn⟩ : ∃ s : ℝ, s^2 = 1 ∧ 1+s*p 2 ≠ 0 := by
    by_cases he : 1+1*p 2 = 0
    · exact ⟨-1, by norm_num, by price only [he]⟩
    · exact ⟨1, one_pow _, he⟩
  let z : X 3 := p + ![0, 0, s]
  refine ⟨⟨p, 1, ![1, 0, 0] - (p 0 / (1+s*p 2)) • z,
    s • (![0, 1, 0] - (p 1 / (1+s*p 2)) • z)⟩,
    ⟨zero_lt_one, ?_, ?_⟩, rfl, rfl⟩ <;>
      simp only [Label.rows, z] <;> entries (gb := 2) [h, hs, hn]

lemma sagitta {x a : ℝ} (hx : 0 ≤ x) (hi : x ≤ 2*a) (ha : a ≤ 1/2) :
    let t := Real.sqrt (1-x^2)
    x^2 + t^2 = 1^2 ∧ x^2 + (t-1)^2 ≤ (4*a)^2 := by
  have h := Real.sq_sqrt (show 0 ≤ 1-x^2 by price)
  price [Real.sqrt_nonneg (1-x^2)]

lemma len_le_twice {n : ℕ} (h : n ≤ 4) (u : X n) : len u ≤ 2 * ‖u‖ := by
  refine (len_le u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rw [Fintype.card_fin, Real.sqrt_le_iff]
  exact ⟨by norm_num, by norm_cast⟩

lemma len3 (p : X 3) : len p ≤ 2 * ‖p‖ :=
  len_le_twice (by decide) p

/-- Uniformly lower Lipschitz after scaling. -/
lemma wiggle (hp : len p = 1) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2) :
    ∃ f : X 2 → X 3, (∀ u, ‖u‖ ≤ 1 → len (f u) = 1 ∧ dist (f u) p ≤ 4*a) ∧
      ∀ u v, a * dist u v ≤ 2 * dist (f u) (f v) := by
  obtain ⟨L, h, _, rfl⟩ := has_label hp
  let sw (u : X 2) (t : ℝ) := u 0 • L.e₁ + u 1 • L.e₂ + t • L.dir
  have sq u t : len (sw u t)^2 = len u^2 + t^2 := by
    rw [len_sq_dot, len_sq_dot]
    unfold sw
    entries (defs := [Label.rows]) [h.2.1]
  have diff u t v s : sw u t - sw v s = sw (u-v) (t-s) := by
    simp only [sw, Pi.sub_apply, sub_smul]; abel
  refine ⟨fun u => sw (a • u) (Real.sqrt (1 - len (a • u)^2)), fun u hu => ?_, fun u v => ?_⟩
  · have hi : len (a • u) ≤ 2*a := by
      apply (len_le_twice (by decide) _).trans
      rw [norm_smul_of_nonneg ha.le]
      gcongr
      exact mul_le_of_le_one_right ha.le hu
    obtain ⟨size, close⟩ := sagitta (len_nonneg _) hi ha'
    constructor
    · apply (sq_eq_sq₀ (len_nonneg _) zero_le_one).mp
      rw [sq, size]
    · rw [dist_eq_norm, show L.dir = sw 0 1 by simp [sw], diff, sub_zero]
      refine (norm_le_len _).trans ?_
      exact le_of_sq_le_sq (by rw [sq]; exact close) (by positivity)
  · rw [dist_eq_norm, dist_eq_norm, diff, ← smul_sub, ← norm_smul_of_nonneg ha.le]
    refine (norm_le_len _).trans (le_trans ?_ (len3 _))
    suffices ∀ z t, len z ≤ len (sw z t) from this _ _
    intro z t
    apply le_of_sq_le_sq _ (len_nonneg _)
    rw [sq]; exact le_add_of_nonneg_right (sq_nonneg _)

lemma another (hp : len p = 1) {a : ℝ} (ha : 0 < a) (q) :
    ∃ r, len r = 1 ∧ q ≠ r ∧ dist r p < a := by
  let b := min (a/8) (1/2)
  have hb : 0 < b := by unfold b; positivity
  obtain ⟨f, close, far⟩ := wiggle hp hb (min_le_right _ _)
  have near : 4*b < a := by price [show b ≤ a/8 from min_le_left _ _]
  obtain ⟨u, hu, hq⟩ : ∃ u, ‖u‖ ≤ 1 ∧ q ≠ f u := by
    by_cases h : q = f 0
    · exact ⟨1, by simp, by
        rw [h]
        have hi := far 0 1
        simp only [dist_zero_left, norm_one, mul_one] at hi
        exact dist_pos.mp (by price only [hi, hb])⟩
    · exact ⟨0, by simp, h⟩
  exact ⟨f u, (close u hu).1, hq, (close u hu).2.trans_lt near⟩

/-! ## Boost lemma -/

/-- `ramp r` divided by `r` amplifies the last column of a frame,
attenuates the first. `ramp` itself stays continuous through zero. -/
def ramp (r : ℝ) : Mat 4 :=
  ![![r^2, 0, 0, 0], ![0, r, 0, 0], ![0, 0, r, 0], ![0, 0, 0, 1]]

def liftBy (r : ℝ) (F : Mat 4) := F.mm (r⁻¹ • ramp r)

lemma ramp_cont : Continuous ramp := by
  rw [continuous_iff_continuousAt]
  intro r
  unfold ramp
  apply continuousAt_four <;> apply continuousAt_four <;> fun_prop

lemma Ready.lift (h : Ready g p F) {r : ℝ} (hr : 0 < r) :
    Ready g (r • p) (liftBy r F) := by
  refine ⟨h.temporal, smul_ne_zero hr.ne' h.ne, ?_, ?_, ?_⟩
  · rw [liftBy, NullFrame, pull_mm, show g.pull F = _ from h.frame]
    entries (defs := [ramp, nullMink]) [hr.ne']
  · rw [vel_scale _ _ hr.le, ← h.first]
    entries (defs := [liftBy, ramp, Mat.col]) [hr.ne']
  · rw [liftBy, det_mm, show (r⁻¹ • ramp r).det = 1 from
      by entries (defs := [ramp]) [hr.ne'], mul_one]
    exact h.det_pos

-- Momentum proxy using amplified frames renormalized by multiplying by `r`.

def pass (g B : Mat 4) (L M : Label) (s : X 2) :=
  mom g (B.mv ((slip (-s)).mv (off L M)))

lemma pass_scaled (h : Ready g p F) (hl : L.Ok) (hm : M.Ok) (x s) {r : ℝ} (hr : 0 < r) :
    dir (chair x L F s) M = unit (pass g (r • F) L M s) := by
  unfold dir
  change unit (X.tail ((chair x L F s).cov M)) = _
  rw [← Seat.frame_cov _ (chair_coframe h hl x s) hm]
  change unit (mom g (((chair x L F s).frame M).col 0)) = _
  rw [seat_col, chair_inv h, mm_mv, mm_mv, pass, smul_mv, mom_scale, unit_scale _ hr, off]

lemma pass_zero (hg : Temporal g) (hq : len q = 1) {a : ℝ} (ha : a < 0)
    (hend : F.col 3 = a • vel g q)
    (hl : L.Ok) (hm : M.Ok) (hne : L.dir ≠ M.dir) (s) :
    pass g (F.mm (ramp 0)) L M s ≠ 0 ∧ unit (pass g (F.mm (ramp 0)) L M s) = q := by
  have he (v : X 4) : (F.mm (ramp 0)).mv v = v 3 • F.col 3 := by
    entries (defs := [ramp, Mat.col])
  have hp := mul_pos_of_neg_of_neg (off_neg hl hm hne) ha
  rw [pass, he, slip_last, hend, smul_smul, mom_scale, mom_vel hg, unit_scale _ hp, unit_eq hq]
  exact ⟨smul_ne_zero hp.ne' (unit_ne hq), rfl⟩

lemma pass_lim {ι : Type*} {l : Filter ι}
    (hl : L.Ok) {B : Mat 4} {s} {g' B' L' M' s'}
    (hg : Tendsto g' l (𝓝 g)) (hb : Tendsto B' l (𝓝 B))
    (hl' : Tendsto L' l (𝓝 L)) (hm : Tendsto M' l (𝓝 M)) (hs : Tendsto s' l (𝓝 s)) :
    Tendsto (fun i => pass (g' i) (B' i) (L' i) (M' i) (s' i)) l (𝓝 (pass g B L M s)) := by
  have hu := (((frame_cont hl).tendsto.comp hl').mat_inv hl.nullFrame.det).mv
    (Label.continuous_ray.continuousAt.tendsto.comp hm)
  exact X.continuous_tail.continuousAt.tendsto.comp
    (hg.mv (hb.mv ((slip_cont.continuousAt.tendsto.comp hs.neg).mv hu)))

def Aims (F : Mat 4) (d : X 3) (R C : ℝ) : Prop :=
  ∀ {L M}, Slot C L → Slot C M → C⁻¹ ≤ dist L.dir M.dir →
    ∀ x s, ‖s‖ ≤ 1 → dist (dir (chair x L F s) M) d ≤ R

lemma tube {α β : Type*} [TopologicalSpace β] {l : Filter α} {K : Set β} {P : α → β → Prop}
    (hK : IsCompact K) (hP : ∀ y ∈ K, ∀ᶠ z in l ×ˢ 𝓝 y, P z.1 z.2) :
    ∀ᶠ x in l, ∀ y ∈ K, P x y := by
  obtain ⟨_, hs, _, ht, h⟩ := mem_prod_iff.mp (hK.mem_prod_nhdsSet_of_forall hP)
  exact mem_of_superset hs fun x hx y hy =>
    h (a := (x, y)) ⟨hx, subset_of_mem_nhdsSet ht hy⟩

lemma aims_near (hg : Temporal g) (hq : len q = 1) {a : ℝ} (ha : a < 0)
    (hend : F.col 3 = a • vel g q)
    {d R C} (hd : dist q d < R) (hc : 0 < C) :
    ∀ᶠ z in 𝓝 (g, F.mm (ramp 0)), ∀ p F' (r : ℝ), Ready z.1 p F' → 0 < r →
      r • F' = z.2 → Aims F' d R C := by
  let K := {w : Label × Label × X 2 | (Slot C w.1 ∧ Slot C w.2.1 ∧ ‖w.2.2‖ ≤ 1) ∧
    C⁻¹ ≤ dist w.1.dir w.2.1.dir}
  have hK : IsCompact K :=
    ((slot_compact hc).prod ((slot_compact hc).prod
      (by simpa [Metric.closedBall] using isCompact_closedBall (0:X 2) 1 :
        IsCompact {x : X 2 | ‖x‖ ≤ 1}))).inter_right
      (isClosed_le continuous_const ((Label.continuous_dir.comp continuous_fst).dist
        (Label.continuous_dir.comp continuous_snd.fst)))
  suffices ∀ᶠ z in 𝓝 (g, F.mm (ramp 0)), ∀ w ∈ K,
      dist (unit (pass z.1 z.2 w.1 w.2.1 w.2.2)) d ≤ R by
    filter_upwards [this] with z hz p F' r h hr he L M hl hm hsep x s hs
    rw [pass_scaled h hl.1 hm.1 _ _ hr, he]
    exact hz (L, M, s) ⟨⟨hl, hm, hs⟩, hsep⟩
  apply tube hK
  rintro ⟨L, M, s⟩ ⟨⟨hl, hm, -⟩, hsep⟩
  obtain ⟨hp, he⟩ := pass_zero hg hq ha hend hl.1 hm.1
    (dist_pos.mp ((inv_pos.mpr hc).trans_le hsep)) s
  simp only [nhds_prod_eq]
  exact ((((unit_cont hp).tendsto.comp (pass_lim hl.1 tendsto_fst.fst tendsto_fst.snd
    tendsto_snd.fst tendsto_snd.snd.fst tendsto_snd.snd.snd)).dist tendsto_const_nhds).eventually
    (ge_mem_nhds (he.symm ▸ hd)))

lemma towards (hg : Temporal g) (hp : len p = 1) (hq : len q = 1) (hne : p ≠ q) :
    ∃ F, Ready g p F ∧ ∃ a < (0:ℝ), F.col 3 = a • vel g q := by
  have hpv : Lightlike g dtCov (vel g p) := Ray.lightlike_vel hg (unit_ne hp)
  have hqv : Lightlike g dtCov (vel g q) := Ray.lightlike_vel hg (unit_ne hq)
  let a := (g.bil (vel g p) (vel g q))⁻¹
  have ha : a < 0 := inv_neg''.mpr (skew hg hp hq hne)
  have he : g.bil (vel g p) (a • vel g q) = 1 := by
    rw [bil_smul_right, smul_eq_mul, inv_mul_cancel₀ (skew hg hp hq hne).ne]
  obtain ⟨F, hf, h0, h3, hd⟩ := hg.lorentz.exists_nullFrame_pair hpv.1
    (by rw [bil_smul_right, bil_smul_left, hqv.1, smul_zero, smul_zero]) he
  exact ⟨F, ⟨hg, unit_ne hp, hf, h0, hd⟩, a, ha, h3⟩

lemma Ready.extend (h : Ready g p F) :
    ∃ b : Mat 4 × X 3 → Mat 4, Tendsto b (𝓝 (g, p)) (𝓝 F) ∧
      ∀ᶠ z in 𝓝 (g, p), Temporal z.1 → Ready z.1 z.2 (b z) := by
  obtain ⟨B, hB, hc, he⟩ := h.frame.local_family
  rw [h.first] at hB hc he
  let v (z : Mat 4 × X 3) := (z.1, vel z.1 z.2)
  have ht : Tendsto v (𝓝 (g, p)) (𝓝 (g, vel g p)) :=
    continuous_fst.continuousAt.tendsto.prodMk_nhds
      (vel_smooth h.temporal h.ne).continuousAt.tendsto
  have hb : Tendsto (Function.uncurry B ∘ v) (𝓝 (g, p)) (𝓝 F) := by
    rw [← hB]; exact hc.continuousAt.tendsto.comp ht
  have hd := Mat.continuous_det.continuousAt.tendsto.comp hb
  refine ⟨_, hb, ?_⟩
  filter_upwards [ht.eventually he, hd.eventually (lt_mem_nhds h.det_pos),
    continuous_snd.continuousAt.eventually (eventually_ne_nhds h.ne)] with z hz hz' hn hg
  obtain ⟨hf, h0⟩ := hz hg.lorentz.symm (Ray.lightlike_vel hg hn).1
  exact ⟨hg, hn, hf, h0, hz'⟩

/-- Can mount at r times a momentum near p while aiming regular slots toward d,
with quantitative control on frame size, for any sufficiently small positive r. -/
lemma boost (hg : Temporal g) (hp : len p = 1) {d} (hd : len d = 1)
    {R C : ℝ} (hr : 0 < R) (hc : 0 < C) :
    ∃ ε > 0, ∃ B : ℝ, ∀ g' p', Temporal g' → dist g' g ≤ ε → dist p' p ≤ ε →
      ∀ r : ℝ, 0 < r → r ≤ ε → ∃ F', Ready g' (r • p') F' ∧
        r * ‖F'‖ ≤ B ∧ Aims F' d R C := by
  obtain ⟨q, hq, hne, hdq⟩ := another hd hr p
  obtain ⟨F, h, a, ha, hend⟩ := towards hg hp hq hne
  obtain ⟨b, hb, he⟩ := h.extend
  let B := ‖F.mm (ramp 0)‖ + 1
  have hb₁ : Tendsto Prod.fst (𝓝 ((g, p), (0:ℝ))) (𝓝 (g, p)) := continuous_fst.continuousAt
  have ht := (hb.comp hb₁).mm
    (ramp_cont.continuousAt.tendsto.comp continuous_snd.continuousAt)
  have he' : ∀ᶠ z in 𝓝 ((g, p), (0:ℝ)), Temporal z.1.1 → 0 < z.2 →
      ∃ F', Ready z.1.1 (z.2 • z.1.2) F' ∧ z.2 * ‖F'‖ ≤ B ∧ Aims F' d R C := by
    filter_upwards [((continuous_fst.continuousAt.tendsto.comp hb₁).prodMk_nhds ht).eventually
      (aims_near hg hq ha hend hdq hc), hb₁.eventually he,
      ht.norm.eventually (ge_mem_nhds (lt_add_one _))] with z hz hb' hbd hg' hr'
    have hramp : z.2 • liftBy z.2 (b z.1) = (b z.1).mm (ramp z.2) :=
      by rw [liftBy, mm_smul, smul_smul, mul_inv_cancel₀ hr'.ne', one_smul]
    have hf := (hb' hg').lift hr'
    refine ⟨_, hf, ?_, hz _ _ _ hf hr' hramp⟩
    rwa [← norm_smul_of_nonneg hr'.le, hramp]
  obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he'
  refine ⟨ε, hε, B, fun g' p' hg' h₁ h₂ r hr' h₃ => hball (a := ((g', p'), r)) ?_ hg' hr'⟩
  simpa [Prod.dist_eq, abs_of_pos hr', h₁, h₂]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Mount
