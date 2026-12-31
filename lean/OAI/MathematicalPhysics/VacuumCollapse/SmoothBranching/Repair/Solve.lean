module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RepairResult
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Cone
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair.BarrierAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz
import OAI.MathematicalPhysics.VacuumCollapse.Extensions.Matrix

/-!
# Passage with deck control

Here we construct the passage-choice mechanism (`Bench`), giving on each
good launch a nonempty set of allowable pairs (spacetime metric, fold data).
This mechanism is made to work uniformly under the indicated perturbations.
It yields a version of the whole-face result (manuscript Al2) with a
lower semicontinuity assertion on the set of fold data (cf. density/control
via post freedoms). In detail:

* At the final seam, run a fixed finite number of continuous resets to reach
  a fixed depth of validity, preserving data through at least a short margin.
  The reset maps are the same for a whole class of fronts.
* A pair is allowable when the fold data are obtained by these resets from
  some trial data, meeting a (strict) closeness tolerance relative to the
  reference trace; the trial has to match the spacetime through some margin.
* Facing a perturbation, approximate the old trial data as follows.
  Their displacement from the reference trace was supported post.
  Approximate that displacement by one supported away from the protected
  region (thus still supported post under small perturbation).
  Start afresh with **any** passage from `IterationAPI` for the perturbed
  problem, using sufficiently small tolerance. Take its trace and add the
  new displacement. This yields a trial for the perturbed problem. Finish
  with the continuous resets.

In particular we don't need any continuity of the spacetime passage, nor
uniformity of the initial post width as tolerance → 0.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair

set_option autoImplicit false

noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Set Filter
open scoped Topology Matrix.Norms.Elementwise
open World PDE

sb_fix_matrix

namespace Reset

@[expose] public section
open Constraint
open scoped NNReal

/-! ## Cone geometry and mask -/

variable {lo : ℝ} {L : ℝ≥0} {b : V 3 → ℝ} {w : ℝ}

lemma rad_lip (u z : V 3) : |rad u - rad z| ≤ 2 * dist u z := by
  rw [dist_eq_norm]
  refine (abs_rad_sub_rad_le _ _).trans ((rad_le _).trans ?_)
  exact mul_le_mul_of_nonneg_right (by norm_num [Real.sqrt_le_iff]) (norm_nonneg _)

lemma norm_angle (x : V 3) : ‖angle x‖ ≤ 1 :=
  (norm_le_rad _).trans_eq (rad_angle x)

lemma angle_lip {u : V 3} (hu : rim ≤ rad u) (z : V 3) :
    dist (angle u) (angle z) ≤ 24 * dist u z := by
  have h : dist z (rad u • angle z) ≤ 2 * dist u z :=
    calc
      _ = ‖(rad z - rad u) • angle z‖ := by rw [dist_eq_norm, sub_smul, rad_smul_angle]
      _ ≤ |rad u - rad z| := by
        rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
        exact mul_le_of_le_one_right (abs_nonneg _) (norm_angle _)
      _ ≤ _ := rad_lip _ _
  have h' : 1 / 8 * dist (angle u) (angle z) ≤ dist u z + 2 * dist u z :=
    calc
      _ ≤ rad u * dist (angle u) (angle z) := mul_le_mul_of_nonneg_right hu dist_nonneg
      _ = dist u (rad u • angle z) := by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (rad_nonneg u), rad_smul_angle] using
          (dist_smul₀ (rad u) (angle u) (angle z)).symm
      _ ≤ _ := (dist_triangle _ z _).trans (by gcongr)
  linarith only [h']

lemma depth_lip (hb : Front lo L b) {u : V 3} (hu : rim ≤ rad u) (z : V 3) :
    depth b u - depth b z ≤ (2 + 24 * (L : ℝ)) * dist u z := by
  have h := (hb.lip.dist_le_mul _ (rad_angle u) _ (rad_angle z)).trans
    (mul_le_mul_of_nonneg_left (angle_lip hu z) L.coe_nonneg)
  rw [Real.dist_eq] at h
  unfold depth
  linarith only [(abs_le.mp h).1, (abs_le.mp (rad_lip u z)).2]

lemma rad_outside (hb : Front lo L b) (hw : 0 ≤ w) {y : V 3} (hy : y ∉ zone b w) :
    lo ≤ rad y :=
  (hb.lower (rad_angle y)).trans (sub_nonneg.mp (hw.trans (not_lt.mp hy)))

/-- On the universal cover, moving in the fixed direction
`(1 / 4) • x` from any nearby exterior point `y` remains in
the exterior, allowing an error proportional to the elapsed time. -/
lemma cone_local (hb : Front lo L b) (hw : 0 ≤ w) {r : ℝ}
    (hr : (2 + 24 * (L : ℝ)) * r ≤ 1 / 64)
    {x y z : V 3} (hy : y ∉ zone b w) (hxy : dist x y < r) {t : ℝ} (ht : 0 < t)
    (hz : dist (y + t • (1 / 4 : ℝ) • x) z < t * r) : z ∉ zone b w := by
  have hry : 1 / 8 ≤ rad y := hb.rim_lt.le.trans (rad_outside hb hw hy)
  let u := (1 + t * (1 / 4)) • y
  have hp : 0 < 1 + t * (1 / 4) := by positivity
  have hru : rad y + t * (1 / 32) ≤ rad u := by
    rw [rad_smul, abs_of_pos hp]
    linarith only [mul_le_mul_of_nonneg_left hry ht.le]
  have hdu : depth b y + t * (1 / 32) ≤ depth b u := by
    unfold depth
    rw [angle_smul hp]
    linarith only [hru]
  have hnear : dist u (y + t • (1 / 4 : ℝ) • x) ≤ t * r := by
    unfold u
    rw [add_smul, one_smul, smul_smul, dist_add_left, dist_smul₀,
      Real.norm_eq_abs, abs_of_pos (by positivity), dist_comm, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ht.le
    exact (mul_le_of_le_one_left dist_nonneg (by norm_num)).trans hxy.le
  have huz : dist u z ≤ t * r + t * r := (dist_triangle _ _ _).trans (add_le_add hnear hz.le)
  have hu : rim ≤ rad u := hry.trans ((le_add_of_nonneg_right (by positivity)).trans hru)
  have h := (depth_lip hb hu z).trans (mul_le_mul_of_nonneg_left huz (by positivity))
  change ¬ depth b z < w
  have hy' : w ≤ depth b y := not_lt.mp hy
  linarith only [hy', hdu, h, mul_le_mul_of_nonneg_left hr ht.le]

/-- Permitted support for a reset. -/
def exterior (b : V 3 → ℝ) (w : ℝ) : Set (V 3) := (copies (zone b w))ᶜ

lemma notMem_exterior {x : V 3} (hx : x ∈ zone b w) : x ∉ exterior b w :=
  not_not.mpr (subset_copies _ hx)

def family (lo : ℝ) (L : ℝ≥0) : Set (Set (V 3)) :=
  {D | ∃ b w, Front lo L b ∧ w ∈ Icc (0 : ℝ) (1 / 16) ∧ D = exterior b w}

lemma exterior_mem (hb : Front lo L b) (hw : w ∈ Icc 0 (1 / 16)) :
    exterior b w ∈ family lo L :=
  ⟨b, w, hb, hw, rfl⟩

lemma rad_inside (hb : Front lo L b) (hw : w ≤ 1 / 16)
    {z : V 3} (hz : z ∈ zone b w) : rad z ≤ 1 / 4 := by
  have h : b (angle z) ≤ 3 / 16 := hb.upper (rad_angle z)
  have hz' : rad z - b (angle z) < w := hz
  linarith only [hw, hz', h]

lemma unique_copy {x : V 3} {n m : Freq}
    (hn : ‖x + latt n‖ < 1 / 2) (hm : ‖x + latt m‖ < 1 / 2) :
    x + latt n = x + latt m := by
  rw [← reduce_eq hn, ← reduce_eq hm, reduce_add_latt, reduce_add_latt]

lemma coneFamily : ConeFamily (family lo L) where
  closed := by
    rintro _ ⟨b, w, hb, hw, rfl⟩
    apply IsOpen.isClosed_compl
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro x ⟨n, hn⟩
    have h := ((hb.zone_isOpen hw.1).preimage
      (continuous_id.add (continuous_const (y := latt n)))).mem_nhds (x := x) hn
    exact mem_of_superset h (fun _ hy => ⟨n, hy⟩)
  periodic := by
    rintro _ ⟨b, w, _, _, rfl⟩ x n
    exact (isPeriodicSet_copies (zone b w) x n).not
  cone x := by
    have hc : 0 < 2 + 24 * (L : ℝ) := by positivity
    let r := min (1 / 16) ((1 / 64) / (2 + 24 * (L : ℝ)))
    have hr : 0 < r := by unfold r; positivity
    have hr' : (2 + 24 * (L : ℝ)) * r ≤ 1 / 64 :=
      (le_div_iff₀' hc).mp (min_le_right ..)
    let v := (1 / 4 : ℝ) • reduce x
    have hv : ‖v‖ ≤ 1 / 8 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      linarith only [norm_reduce_le x]
    refine ⟨r, hr, v, ?_⟩
    rintro _ ⟨b, w, hb, hw, rfl⟩ y hy hxy t ht z hz ⟨n, hzn⟩
    -- If z hits a copy of the protected region then we're using
    -- the radial direction for this particular copy.
    have hz' : dist (y + t • v) z < t * r := by rw [dist_comm]; exact hz
    have hxz : dist x z < 1 / 4 := by
      have h : dist y (y + t • v) ≤ 1 / 8 := by
        rw [dist_comm, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hv
      have hr'' : r ≤ 1 / 16 := min_le_left ..
      linarith only [hxy, h, hz', mul_le_of_le_one_left hr.le ht.2, hr'',
        dist_triangle x y z, dist_triangle y (y + t • v) z]
    have hxn : ‖x + latt n‖ < 1 / 2 := by
      have hnorm := (norm_le_rad _).trans (rad_inside hb hw.2 hzn)
      have h := norm_sub_norm_le (x + latt n) (z + latt n)
      rw [← dist_eq_norm, dist_add_right] at h
      linarith only [h, hxz, hnorm]
    have hyn : y + latt n ∉ zone b w := fun hm => hy ⟨n, hm⟩
    refine cone_local hb hw.1 hr' (x := x + latt n) hyn
      (by rw [dist_add_right]; exact hxy) ht.1 ?_ hzn
    rw [← reduce_eq hxn, reduce_add_latt, add_right_comm, dist_add_right]
    exact hz'

/-- A narrow post region is uniformly within equation-control range. -/
lemma zone_front (hb : Front lo L b) (hw : 0 ≤ w)
    {d a : ℝ} (hd : d ∈ Icc (0 : ℝ) (1 / 16)) (ha : d < a) :
    zone b d ⊆ front (exterior b w) a := by
  intro x hx hsub
  by_cases hwx : x ∈ zone b w
  · exact notMem_exterior hwx (hsub (Metric.mem_ball_self (hd.1.trans_lt ha)))
  have hr : d < rad x := hd.2.trans_lt
    (((show (1 : ℝ) / 16 < 1 / 8 by norm_num).trans hb.rim_lt).trans_le (rad_outside hb hw hwx))
  let y := (rad x - d) • angle x
  have hry : rad y = rad x - d := by
    rw [rad_smul, abs_of_pos (sub_pos.mpr hr), rad_angle, mul_one]
  have hay : angle y = angle x := (angle_smul (sub_pos.mpr hr) _).trans (angle_angle x)
  have hy : depth b y < w := by
    change depth b x < d at hx
    unfold depth at hx ⊢
    rw [hry, hay]
    linarith only [hx, hw]
  have hxy : dist y x ≤ d := by
    unfold y
    rw [sub_smul, rad_smul_angle, dist_eq_norm, sub_right_comm, sub_self, zero_sub,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hd.1]
    exact mul_le_of_le_one_right hd.1 (norm_angle _)
  exact notMem_exterior hy (hsub (hxy.trans_lt ha))

lemma support_exterior {E : Type} [Zero E] {f : V 3 → E}
    (hf : IsPeriodic f) (hz : EqOn f 0 (zone b w)) :
    Function.support f ⊆ exterior b w := by
  rintro x hx ⟨n, hn⟩
  have hp : f (x + latt n) = f x := hf x n
  exact hx (hp.symm.trans (hz hn))

end
end Reset

namespace Deck

/-! ## Reaching target depth -/

variable {d : Deck} {s : Setup} {x y : Data} {a b c : ℝ} {Λ : ℝ}

def Valid (s : Setup) (a : ℝ) (y : Data) :=
  ∃ w > a, s.valid 0 w y

def Short (s : Setup) (x y : Data) :=
  ∃ w > 0, Match (s.b 0) w x y

lemma Short.trans {z : Data} (h : Short s x y) (k : Short s y z) : Short s x z := by
  obtain ⟨_, hw, hm⟩ := h
  obtain ⟨_, hv, hn⟩ := k
  exact ⟨_, lt_min hw hv, (hm.mono (min_le_left ..)).trans (hn.mono (min_le_right ..))⟩

def Inside (d : Deck) (r Λ : ℝ) (x : Data) :=
  |Λ - 0| ≤ r ∧ DataBall d.m (x - d.y) r ∧ DataSymm x

lemma Inside.mono (h : d.Inside a Λ x) (hab : a ≤ b) : d.Inside b Λ x :=
  ⟨h.1.trans hab, h.2.1.mono hab, h.2.2⟩

lemma center (hd : d.Stable) (ha : 0 ≤ a) : d.Inside a 0 d.y :=
  ⟨by simpa, by rw [sub_self]; exact DataBall.zero ha, hd.symm⟩

/-- A terminal-seam procedure that takes us from depth a to depth b. -/
structure Move (d : Deck) (a b r : ℝ) (f : ℝ → Data → Data) : Prop where
  pos : 0 < r
  fix : f 0 d.y = d.y
  cont : ∀ ε > 0, ∃ δ > 0, ∀ {L x L' x'}, d.Inside r L x → d.Inside r L' x' →
    |L - L'| ≤ δ → DataBall d.m (x - x') δ → DataBall d.m (f L x - f L' x') ε
  maps {L : ℝ} {x : Data} : d.Inside r L x → DataSymm (f L x) ∧ DataTemporal (f L x)
  progress {s : Setup} {x : Data} : d.Fits s → d.Inside r s.lam x → Valid s a x →
    Valid s b (f s.lam x) ∧ Short s (f s.lam x) x

def Reach (d : Deck) (a b : ℝ) :=
  ∃ r f, d.Move a b r f

lemma compose (hd : d.Stable) (h : d.Reach a b) (k : d.Reach b c) : d.Reach a c := by
  obtain ⟨r, f, hf⟩ := h
  obtain ⟨t, g, hg⟩ := k
  obtain ⟨δ, hδ, hc⟩ := hf.cont t hg.pos
  let ρ := min (min r t) δ
  have hρ : ρ ≤ r := min_le_of_left_le (min_le_left ..)
  have next {L x} (h : d.Inside ρ L x) : d.Inside t L (f L x) := by
    have hr := h.mono hρ
    have hd' := h.mono (min_le_right ..)
    exact ⟨le_trans h.1 (min_le_of_left_le (min_le_right ..)),
      hf.fix ▸ hc hr (center hd hf.pos.le) hd'.1 hd'.2.1,
      (hf.maps hr).1⟩
  refine ⟨ρ, fun L x => g L (f L x), lt_min (lt_min hf.pos hg.pos) hδ,
    by rw [hf.fix, hg.fix], ?_, fun hx => hg.maps (next hx), ?_⟩
  · intro ε hε
    obtain ⟨α, hα, hu⟩ := hg.cont ε hε
    obtain ⟨β, hβ, hv⟩ := hf.cont α hα
    refine ⟨_, lt_min hα hβ, fun hx hy hL hxy =>
      hu (next hx) (next hy) (hL.trans (min_le_left ..))
        (hv (hx.mono hρ) (hy.mono hρ) (hL.trans (min_le_right ..))
          (hxy.mono (min_le_right ..)))⟩
  · intro s x hs hx hv
    obtain ⟨Hv, Hm⟩ := hf.progress hs (hx.mono hρ) hv
    obtain ⟨hv', hm'⟩ := hg.progress hs (next hx) Hv
    exact ⟨hv', hm'.trans Hm⟩

def offset (s : Setup) (a : ℝ) : V 3 → ℝ := fun x => s.b 0 x + a

lemma zone_offset (s : Setup) (a w : ℝ) : zone (offset s a) w = zone (s.b 0) (a + w) := by
  ext x
  change rad x - (s.b 0 (angle x) + a) < w ↔ rad x - s.b 0 (angle x) < a + w
  rw [← sub_sub, sub_lt_iff_lt_add']

lemma Fits.front (hs : d.Fits s) : Front d.lo d.L (s.b 0) := by
  rw [← hs.lo, ← hs.L]
  exact hs.protected_part.toBasic.front hs.protected_part.o_pos

lemma offset_ready (hd : d.Stable) (hs : d.Fits s) (ha : a ∈ Icc 0 d.D) :
    Front d.lo d.L (offset s a) ∧ DataValid 0 d.S (offset s a) d.D d.y := by
  constructor
  · exact { hs.front with
      lower hx := (hs.front.lower hx).trans (le_add_of_nonneg_right ha.1)
      upper hx := (add_le_add (hs.ceiling _ hx) ha.2).trans (hd.room _ hx)
      lip := by
        intro x hx y hy
        rw [offset, offset, edist_add_right]
        exact hs.front.lip hx hy }
  · rw [DataValid, zone_offset]
    intro p hp
    apply hd.constrained
    have hpc : depth d.cap p ≤ depth (s.b 0) p :=
      sub_le_sub_left (hs.ceiling _ (rad_angle p)) _
    rw [two_mul]
    exact (hpc.trans_lt hp).trans_le (add_le_add_left ha.2 _)

lemma strides [ResetAPI] (hd : d.Stable) :
    ∃ u > 0, ∀ a ∈ Icc 0 d.D, ∀ b, b < a + u → d.Reach a b := by
  obtain ⟨_, hS⟩ := hd.settings
  obtain ⟨_, hy⟩ := hd.regular
  obtain ⟨u, hu, r, hr, f, hf, h⟩ :=
    ResetAPI.uniform 0 hd.order hS hy hd.symm hd.temporal d.lo d.L hd.pos
  refine ⟨u, hu, fun a ha b hb => ⟨r, f, hr, hf.fix, ?_,
    (fun hx => hf.maps hx.1 hx.2.1 hx.2.2), ?_⟩⟩
  · obtain ⟨K, hK, hlip⟩ := hf.lip
    intro ε hε
    refine ⟨_, div_pos hε hK, fun hx hy hL hxy => ?_⟩
    have h' := hlip hx.1 hx.2.1 hx.2.2 hy.1 hy.2.1 hy.2.2 hL hxy
    rwa [mul_div_cancel₀ _ hK.ne'] at h'
  · intro s x hs hx hv
    obtain ⟨hb', hdeck⟩ := offset_ready hd hs ha
    obtain ⟨w, haw, hv⟩ := hv
    let v := min (w - a) u
    have hv0 : 0 < v := lt_min (sub_pos.mpr haw) hu
    have hv' : DataValid s.lam d.S (offset s a) v x := by
      rw [DataValid, zone_offset, ← hs.settings]
      exact DataValid.mono hv (le_sub_iff_add_le'.mp (min_le_left ..))
    obtain ⟨H, M⟩ := h hb' hdeck ⟨hv0.le, min_le_right ..⟩ hx.1 hx.2.1 hx.2.2 hv'
    rw [DataValid, zone_offset, ← hs.settings] at H
    rw [Match, zone_offset] at M
    exact ⟨⟨_, hb, H⟩, _, add_pos_of_nonneg_of_pos ha.1 hv0, M⟩

lemma hop {D : ℝ} (R : ℝ → Prop) (start : R 0) (hD : 0 < D)
    {d : ℝ} (hd : 0 < d) (step : ∀ a ∈ Icc 0 D, R a → ∀ b, b < a + d → R b) :
    R D := by
  let f (n : ℕ) := min (n * (d / 2)) D
  have all (n : ℕ) : R (f n) := by
    induction n with
    | zero =>
      simpa [f, min_eq_left hD.le] using start
    | succ n ih =>
      refine step _ ⟨le_min (by positivity) hD.le, min_le_right ..⟩ ih _ ?_
      unfold f
      rw [Nat.cast_succ, add_mul, one_mul, ← min_add_add_right]
      exact lt_min
        ((min_le_left ..).trans_lt (add_lt_add_right (half_lt_self hd) _))
        ((min_le_right ..).trans_lt (lt_add_of_pos_right _ hd))
  obtain ⟨n, hn⟩ := exists_nat_gt (D / (d/2))
  have : f n = D := min_eq_right ((div_lt_iff₀ (half_pos hd)).mp hn).le
  exact this ▸ all n

lemma reach [ResetAPI] (hd : d.Stable) : d.Reach 0 d.D := by
  obtain ⟨u, hu, h⟩ := strides hd
  exact hop _ (h 0 ⟨le_rfl, hd.pos.le⟩ 0 (lt_add_of_pos_right _ hu))
    hd.pos hu (fun a ha p b hb => compose hd p (h a ha b hb))

/-! ## Trials -/

def ref (s : Setup) := traceData s.g 0

/-- A passage with trial fold data at distance ≤ `a` from reference;
yet to be reset, so validity just through some width. -/
structure Trial (d : Deck) (s : Setup) (g : V 4 → Mat 4 4) (a : ℝ) (x : Data) : Prop where
  solved : s.Solved g
  symm : DataSymm x
  valid : Valid s 0 x
  joint : Short s x (traceData g 0)
  agrees : Match (s.b 0) 0 x (ref s)
  close : DataBall d.m (x - ref s) a

variable {g : V 4 → Mat 4 4}

public lemma solved [Ein.Reduction] (hs : s.Basic) (hr : s.Result g) : s.Solved g where
  toResult := hr
  ricci {p} ht hx hdepth := by
    filter_upwards [(hr.vacuum ht hx hdepth).eventually_nhds,
      ((continuous_apply 0).tendsto p).eventually
        (eventually_lt_nhds (ht.trans hs.topTime_lt))] with q hv hq
    obtain ⟨ht, hcd, hF, -⟩ := hv.self_of_nhds
    have h2 : 2 ≤ s.k := le_trans (by decide) hs.k_bound
    have hg : Coord.IsMetricAt 2 g q :=
      ⟨hcd.of_le (by exact_mod_cast h2), hv.mono (fun _ h => h.1.isSymm), ht.det_ne⟩
    exact (Ein.ricci_iff _ ((hs.smooth hq).of_le (by simp)) hg
      (hv.mono fun _ h => h.2.2.2)).mpr hF

lemma Fits.trial [IterationAPI] [Ein.Reduction] (hs : d.Fits s) (ha : 0 < a) :
    ∃ g x, d.Trial s g a x := by
  obtain ⟨g, hr, hg, w, hw, hv⟩ := IterationAPI.iterate hs.protected_part ha
  refine ⟨g, traceData g 0, solved hs.protected_part.toBasic hr, hg.symm, ⟨w, hw, hv⟩,
    ⟨w, hw, Match.refl _ _ _⟩, hg.agrees, ?_⟩
  rw [← hs.order]
  exact hg.close

/-- We may change a trial by adding any displacement supported away
from the protected region. -/
lemma Trial.add [Ein.CauchyAPI] (hx : d.Trial s g a x) (hs : d.Fits s)
    (hy : DataSymm y) (hm : Short s y 0) (hb : DataBall d.m y b) :
    d.Trial s g (a + b) (x + y) := by
  obtain ⟨v, hv, he⟩ := hm
  have he' : Match (s.b 0) v (x + y) x := by
    intro p hp
    obtain ⟨h₁ : y.1 p = 0, h₂ : y.2 p = 0⟩ := he p hp
    exact ⟨add_eq_left.mpr h₁, add_eq_left.mpr h₂⟩
  refine ⟨hx.solved, ?_, ?_, Short.trans ⟨v, hv, he'⟩ hx.joint,
    (he'.mono hv.le).trans hx.agrees, ?_⟩
  · exact fun p => ⟨(hx.symm p).1.add (hy p).1, (hx.symm p).2.add (hy p).2⟩
  · obtain ⟨w, hw, hw'⟩ := hx.valid
    refine ⟨min v w, lt_min hv hw, fun p hp hrad => ?_⟩
    obtain ⟨hv', hw''⟩ := lt_min_iff.mp (show depth (s.b 0) p < min v w from hp)
    have hn := (hs.front.zone_isOpen hv.le).eventually_mem hv'
    exact (Ein.CauchyAPI.constrainedAtΛ_congr rfl
      (hn.mono fun q hq => (he' q hq).1)
      (hn.mono fun q hq => (he' q hq).2)).mpr (hw' p hw'' hrad)
  · rw [add_sub_right_comm]
    exact hx.close.add hb

/-! ## Moving trials under perturbations -/

/-- Weak comparison on the fronts at the final seam. -/
def HeightClose (s s₀ : Setup) (w : ℝ) :=
  ∀ p, rad p = 1 → s.b 0 p ≤ s₀.b 0 p + w

lemma short_persists (hx : Short s x y) :
    ∃ δ > 0, ∀ s', HeightClose s' s δ → Short s' x y := by
  obtain ⟨w, hw, hm⟩ := hx
  refine ⟨_, half_pos hw, fun s' h => ⟨_, half_pos hw, fun p hp => hm p ?_⟩⟩
  have ha := h _ (rad_angle p)
  change rad p - s'.b 0 (angle p) < _ at hp
  change rad p - s.b 0 (angle p) < _
  linarith only [ha, hp]

/-- Density on the post side. -/
def Density (d : Deck) :=
  ∀ {s x a}, d.Fits s → DataBall d.m x a → DataSymm x → Match (s.b 0) 0 x 0 →
    ∀ ε > 0, ∃ y, DataBall d.m (y - x) ε ∧ DataSymm y ∧ Short s y 0

lemma Fits.symm (hs : d.Fits s) : DataSymm (ref s) := by
  refine DataSymm.trace fun p => ?_
  have hp : tx 0 p 0 < s.o := hs.protected_part.o_pos
  exact (((continuous_apply 0).tendsto _).eventually (eventually_lt_nhds hp)).mono fun _ hq =>
    hs.protected_part.temporal hq

lemma Trial.perturb [IterationAPI] [Ein.Reduction] [Ein.CauchyAPI]
    (hx : d.Trial s g a x) (hd : d.Density) (hs : d.Fits s) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s', d.Fits s' → HeightClose s' s δ →
      DataBall d.m (ref s' - ref s) (ε/3) →
      ∃ g' x' a', d.Trial s' g' a' x' ∧ a' < a + ε ∧ DataBall d.m (x' - x) ε := by
  have ht : 0 < ε / 3 := by positivity
  let z := x - ref s
  have hm : Match (s.b 0) 0 z 0 :=
    fun p hp => ⟨sub_eq_zero.mpr (hx.agrees p hp).1, sub_eq_zero.mpr (hx.agrees p hp).2⟩
  have hz : DataSymm z :=
    fun p => ⟨(hx.symm p).1.sub (hs.symm p).1, (hx.symm p).2.sub (hs.symm p).2⟩
  obtain ⟨y, hyc, hy, hym⟩ := hd hs hx.close hz hm _ ht
  obtain ⟨δ, hδ, h⟩ := short_persists hym
  refine ⟨δ, hδ, fun s' hs' hht hr => ?_⟩
  obtain ⟨g', p, hp⟩ := hs'.trial ht
  have hyb := hyc.add hx.close
  rw [sub_add_cancel] at hyb
  refine ⟨_, _, _, hp.add hs' hy (h s' hht) hyb, by linarith only [hε], ?_⟩
  have hb := (hp.close.add hr).add hyc
  rw [sub_add_sub_cancel, sub_add_sub_comm, add_sub_cancel] at hb
  exact hb.mono (by linarith only)

/-! ## The bench -/

variable {r : ℝ} {n : ℕ} {f : ℝ → Data → Data}

def tol (r : ℝ) (n : ℕ) := min (r / 2) (1 / (n + (1:ℝ)))

def Good (d : Deck) (r : ℝ) (s : Setup) :=
  d.Fits s ∧ |s.lam - 0| ≤ r ∧ DataBall d.m (ref s - d.y) (r / 2)

def Allows (d : Deck) (r : ℝ) (f : ℝ → Data → Data)
    (n : ℕ) (s : Setup) (p : FoldValue) :=
  ∃ x, ∃ a < tol r n, d.Trial s p.repaired a x ∧ p.fold = f s.lam x

def bench (d : Deck) (r : ℝ) (f : ℝ → Data → Data) : Bench :=
  ⟨d.Good r, d.Allows r f⟩

lemma Trial.bound (hx : d.Trial s g a x)
    (h : DataBall d.m (ref s - d.y) b) (ha : a ≤ b) :
    DataBall d.m (x - d.y) (b + b) := by
  simpa only [sub_add_sub_cancel] using (hx.close.mono ha).add h

lemma Trial.inside (hx : d.Trial s g a x) (ha : a < tol r n) (hs : d.Good r s) :
    d.Inside r s.lam x :=
  ⟨hs.2.1, (hx.bound hs.2.2 (ha.le.trans (min_le_left ..))).mono (add_halves r).le, hx.symm⟩

lemma abs_le {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 a)) (hb : 0 < b) :
    ∀ᶠ n in atTop, |u n - a| ≤ b :=
  (Metric.tendsto_nhds.mp hu b hb).mono fun _ hn => (Real.dist_eq ..) ▸ hn.le

lemma ready {series : ℕ → Setup} (hs : d.Tends series) (hr : 0 < r) :
    ∀ᶠ n in atTop, d.Good r (series n) :=
  hs.fits.and ((abs_le hs.lam hr).and (hs.trace _ (half_pos hr)))

lemma allows_nonempty [IterationAPI] [Ein.Reduction] (hr : 0 < r)
    (hs : d.Good r s) (n : ℕ) : ∃ p, d.Allows r f n s p := by
  have ht : 0 < tol r n := lt_min (half_pos hr) (by positivity)
  obtain ⟨g, x, hx⟩ := hs.1.trial (half_pos ht)
  exact ⟨⟨g, f s.lam x⟩, x, _, half_lt_self ht, hx, rfl⟩

lemma works (hd : d.Stable) (hf : d.Move 0 d.D r f) {series} (hs : d.Tends series)
    {p : ℕ → FoldValue} (hp : ∀ᶠ n in atTop, d.Allows r f n (series n) (p n)) :
    Output d.m d.D d.y series (fun n => (p n).repaired) (fun n => (p n).fold) := by
  have hg := ready hs hf.pos
  refine ⟨hd.regular, hd.temporal, ?_, hd.pos, ?_, ?_⟩
  · filter_upwards [hp] with n hn
    obtain ⟨_, _, _, hx, _⟩ := hn
    exact hx.solved
  · filter_upwards [hp, hg] with n hn hgn
    obtain ⟨_, _, ha, hx, eq⟩ := hn
    rw [eq]
    have hi := hx.inside ha hgn
    obtain ⟨⟨_, hw, hv⟩, hm⟩ := hf.progress hgn.1 hi hx.valid
    exact ⟨(hf.maps hi).1, (hf.maps hi).2, DataValid.mono hv hw.le, hm.trans hx.joint⟩
  · intro ε hε
    obtain ⟨δ, hδ, hc⟩ := hf.cont ε hε
    have hev : ∀ᶠ n in atTop, tol r n ≤ δ / 2 :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds (half_pos hδ))).mono
        fun _ hn => (min_le_right ..).trans hn
    filter_upwards [hp, hg, hev, abs_le hs.lam hδ, hs.trace _ (half_pos hδ)]
      with n hn hgn ht hl htrace
    obtain ⟨_, _, ha, hx, eq⟩ := hn
    rw [eq, ← hf.fix]
    exact hc (hx.inside ha hgn) (center hd hf.pos.le) hl
      ((hx.bound htrace (ha.le.trans ht)).mono (add_halves δ).le)

/-- Choose varying solutions, improving precision diagonally on a tail. -/
lemma diagonal {X : Type*} (G : ℕ → X → Prop) (P : ℝ → X → Prop)
    (mono : ∀ {a b x}, a ≤ b → P a x → P b x)
    (hne : ∀ n, ∃ x, G n x)
    (h : ∀ ε > 0, ∀ᶠ n in atTop, ∃ x, G n x ∧ P ε x) :
    ∃ x : ℕ → X, (∀ n, G n (x n)) ∧ ∀ ε > 0, ∀ᶠ n in atTop, P ε (x n) := by
  classical
  let e (k : ℕ) := 1 / ((k:ℝ)+1)
  let Q n k := ∃ x, G n x ∧ P (e k) x
  let index n := Nat.findGreatest (Q n) n
  have hex (n) : ∃ x, G n x ∧ (Q n (index n) → P (e (index n)) x) := by
    by_cases hn : Q n (index n)
    · obtain ⟨x, hx, hpx⟩ := hn
      exact ⟨x, hx, fun _ => hpx⟩
    · obtain ⟨x, hx⟩ := hne n
      exact ⟨x, hx, fun h' => (hn h').elim⟩
  choose x hx hpx using hex
  refine ⟨x, hx, fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [eventually_ge_atTop k, h (e k) (by unfold e; positivity)] with n hkn hn
  have hi : k ≤ index n := Nat.le_findGreatest hkn hn
  refine mono (le_trans ?_ hk.le) (hpx n (Nat.findGreatest_spec hkn hn))
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hi)

lemma valid [IterationAPI] [Ein.Reduction] [Ein.CauchyAPI]
    (hd : d.Stable) (hd' : d.Density) (hf : d.Move 0 d.D r f) :
    (bench d r f).Valid d where
  ready h := ready h hf.pos
  nonempty := allows_nonempty hf.pos
  works h := works hd hf h
  lower {series s} hs hg hlam hheight htrace {n p} hp := by
    obtain ⟨x, a, ha, hx, eq⟩ := hp
    refine diagonal (fun j => d.Allows r f n (series j))
      (fun a p' => DataBall d.m (p'.fold - p.fold) a) (fun h hball => DataBall.mono hball h)
      (fun j => allows_nonempty hf.pos (hg j) n) ?_
    intro ε hε
    obtain ⟨δ, hδ, hc⟩ := hf.cont ε hε
    have ht : 0 < min δ (tol r n - a) := lt_min hδ (sub_pos.mpr ha)
    obtain ⟨η, hη, move⟩ := hx.perturb hd' hs.1 ht
    filter_upwards [abs_le hlam hδ, hheight η hη, htrace _ (div_pos ht (by norm_num : (0:ℝ)<3))]
      with j hl hh htr
    obtain ⟨g, y, b, hy, hb, hc'⟩ := move _ (hg j).1 hh htr
    have hb' : b < tol r n := hb.trans_le (le_sub_iff_add_le'.mp (min_le_right ..))
    refine ⟨⟨g, f (series j).lam y⟩, ⟨y, b, hb', hy, rfl⟩, ?_⟩
    rw [eq]
    exact hc (hy.inside hb' (hg j)) (hx.inside ha hs) hl (hc'.mono (min_le_left ..))

/-! ## Density -/

open Constraint

lemma push [Advance.API] {b : V 3 → ℝ} {lo L} (hb : Front lo L b) {m : ℕ}
    (hm : 6 ≤ m) {g : V 3 → Mat 4 4} (hg : HBall m g a)
    (hs : ∀ p, (g p).IsSymm) (hz : EqOn g 0 (zone b 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ f, HBall m (f - g) ε ∧ (∀ p, (f p).IsSymm) ∧ ∃ w > 0, EqOn f 0 (zone b w) := by
  let D := Reset.exterior b 0
  have hD : Function.support g ⊆ D := Reset.support_exterior hg.periodic hz
  have hd : D ∈ Reset.family lo L := Reset.exterior_mem hb ⟨le_rfl, by norm_num⟩
  let K := ‖symmMat (ι := Fin 4)‖
  obtain ⟨K', hK'⟩ := exists_gt K
  have hk : 0 < K' := (norm_nonneg _).trans_lt hK'
  obtain ⟨δ, hδ, f, hf, he⟩ := Advance.API.advance Reset.coneFamily hd hm hg hD (div_pos hε hk)
  obtain ⟨w, hw, hsub⟩ : ∃ w > 0, zone b w ⊆ front D δ := by
    obtain ⟨w, hw, hw'⟩ := exists_between (lt_min hδ (by norm_num : (0:ℝ)<1/16))
    exact ⟨w, hw, Reset.zone_front hb le_rfl ⟨hw.le, (lt_min_iff.mp hw').2.le⟩
      (lt_min_iff.mp hw').1⟩
  refine ⟨fun p => symmMat (f p), ?_, fun _ => isSymm_symmMat _, w, hw, fun p hp => ?_⟩
  · have eq : (fun p => symmMat (f p)) - g = fun p => symmMat ((f-g) p) := by
      funext p
      rw [Pi.sub_apply, Pi.sub_apply, map_sub, symmMat_of_isSymm (hs p)]
    rw [eq]
    refine (hf.clm symmMat).mono ((mul_le_mul_of_nonneg_right hK'.le hf.nonneg).trans ?_)
    rw [mul_div_cancel₀ _ hk.ne']
  · change symmMat (f p) = 0
    rw [he (hsub hp), Pi.zero_apply, map_zero]

lemma density [Advance.API] (hd : d.Stable) : d.Density := by
  intro s x a hs hx hsymm hm ε hε
  have ho := hd.order
  obtain ⟨f, hf, hf', u, hu, he⟩ := push hs.front (by omega) hx.1
    (fun p => (hsymm p).1) (fun p hp => (hm p hp).1) hε
  obtain ⟨g, hg, hg', v, hv, he'⟩ := push hs.front (by omega) hx.2
    (fun p => (hsymm p).2) (fun p hp => (hm p hp).2) hε
  refine ⟨(f, g), ⟨hf, hg⟩, (fun p => ⟨hf' p, hg' p⟩), _, lt_min hu hv, ?_⟩
  intro p hp
  change depth _ _ < min u v at hp
  exact ⟨he (lt_of_lt_of_le hp (min_le_left ..)),
    he' (lt_of_lt_of_le hp (min_le_right ..))⟩

end Deck

public theorem makeAPI [ResetAPI] [IterationAPI] [Ein.Reduction] [Ein.CauchyAPI]
    [Constraint.Advance.API] : API where
  repair hd := by
    obtain ⟨_, _, hf⟩ := Deck.reach hd
    exact ⟨_, Deck.valid hd (Deck.density hd) hf⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Repair.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Repair
