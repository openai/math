module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Lanes
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Warranty
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Uniform.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Zoom.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathCourseReverse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.PathFlightAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Lens
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way.Station
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRSOutwardPlaceFacts

/-!
# Rays near a station, issuing the warranty

* We get the exact lane geometry and the prices at a fixed station,
  using the convergence of frames and of flights. We need some quantitative
  information here even at infinite ages: first-order flow bounds on initial
  segments, and a direct lower bound on angular spreading. Higher derivatives
  at such ages aren't needed to *issue* the warranty.
* We combine this with the part special to local diamond geometry, via
  `Zoom.API`.
* This completes also the reading of estimates (in particular then to
  higher derivatives) and we obtain `WarrantyAPI`.
* Finally we register this and `Way.API`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

noncomputable section

section
open Ultra.Extensions
open scoped VacuumCollapse.Extensions.Matrix Ultra.Grow

open Set Filter Stab.Port Stab.Laser.Ray Ultra Shooting.Toll Bichar
open Cyl (Fabric)
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-! ## Single packet crossing tests -/

lemma sleeve_inner : sleeve ⊆ Ioo Flight.enter Flight.radius := fun _ h =>
  ⟨lt_of_lt_of_le (Flight.enter_range.2.trans sleeve_lo.1) h.1,
    lt_of_le_of_lt h.2 (by norm_num [Flight.radius])⟩

lemma sleeve_ring : sleeve ⊆ Flight.ringSet := sleeve_inner.trans Ioo_subset_Icc_self

lemma start_ring : (0.138 : ℝ) ∈ Flight.ringSet := sleeve_ring sleeve_top

lemma kick_in : 0.137 ∈ sleeve := sleeve_mem (by norm_num) (by norm_num)

variable {j n m k p : ℕ} {g : Fabric} {a : UnitID → Node} {d δ : ℝ} {W : Hy Way} {C : Hy ℝ}

namespace Bay
variable {i : UnitID} (b : Bay j n m k p g a d δ W C i)
include b

variable {l : Hy Label}

lemma tiny (hl : Ev (W.size i l ≤ 20)) : Near (𝓝 0) l := by
  have hm : Near (𝓝 0) (5 * tw * W.ζ i + 5 * W.w i) := by
    simpa using (Near.const (5 * tw) |>.mul b.ζ).add (Near.const 5 |>.mul b.w)
  refine squeeze_zero_norm' ?_ hm
  filter_upwards [hl, b.sound, b.has] with _ hl h hi
  obtain ⟨r, s⟩ := h.small_twenty hi hl
  rw [abs_div, abs_of_pos (h.ζ_pos hi), div_lt_iff₀ (h.ζ_pos hi), ← Real.norm_eq_abs] at r
  exact (le_of_eq (Prod.norm_def _)).trans (max_le
    (r.le.trans (le_add_of_nonneg_right ((norm_nonneg _).trans ((norm_le_rad _).trans s.le))))
    (((norm_le_rad _).trans s.le).trans (le_add_of_nonneg_left ((norm_nonneg _).trans r.le))))

lemma close_dart (hl : Ev (W.size i l ≤ 20)) : Ev (dist (W.spot i l) (dart g a i) < δ) :=
  (b.dart_near (b.tiny hl)).mem (Metric.ball_mem_nhds _ b.pos)

lemma reach (d) (hl : Ev (W.size i l ≤ 20)) {r} (hr : r ∈ Flight.ringSet)
    {r' : Hy ℝ} (hr' : Near (𝓝 r) r') :
    Near (𝓝 (Flight.cross g i.origin d (dart g a i) r)) (W.reach d i l r') := by
  have h := (b.steady.crossC b.dart_ok d _ hr).near ((b.dart_near (b.tiny hl)).prodMk hr')
  exact h

lemma uncrossed {l' : Hy Label} (hl : Ev (W.size i l ≤ 20)) (hl' : Ev (W.size i l' ≤ 20))
    (ho : Ev (l.1 < l'.1)) :
    Ev (∀ b t, ¬Flight.Meet W.g i.origin i.origin b (W.spot i l) (W.spot i l') t) := by
  let r : Hy ℝ := l'.1 - l.1
  have rp : Ev (0 < r) := ho.mono sub_pos.mpr
  have rz : Near (𝓝 0) r := by simpa using (b.tiny hl').fst.sub (b.tiny hl).fst
  have c := near_difference (b.sit.center.of_le b.one') (b.tiny hl).fst rz rp (Near.const 1)
  rw [fderiv_apply_one_eq_deriv, b.sit.velocity.deriv, Node.center_zero] at c
  have ha : (Cone.ofSlice (gout i.origin g (dart g a i).1)).time (sliceNormal (desk g a i)) := by
    rw [dart, Flight.launch_event]
    exact b.desk_slice.sliceNormal_time
  refine (b.steady.short b.dart_ok (b.dart_near (b.tiny hl)) (b.dart_near (b.tiny hl'))
    ha c ?_).mono And.right
  filter_upwards [rp] with _ rp
  refine ⟨_, rp, ?_⟩
  rw [smul_inv_smul₀ rp.ne', smul_eq_mul, mul_one, add_sub_cancel]
  rfl

end Bay

lemma mid_in : 0.136 ∈ sleeve := sleeve_mem (by norm_num) (by norm_num)

lemma small_zero (W : Way) (i) : W.size i 0 ≤ 20 := size_twenty (W.zero_label i)

/-- A few tests we can do one packet at a time.
In particular distinct vertex labels (distinct proper times) in the same
packet can't give meeting rays; this uses closeness of both directions and
that the vertices lie along a short timelike axis. -/
def Pilot (g : Fabric) (a : UnitID → Node) (δ : ℝ) (W : Way) (i : UnitID) : Prop :=
  ∀ l, W.size i l ≤ 20 →
    dist (W.spot i l) (dart g a i) < δ ∧
    (∀ r ∈ sleeve, W.reach i.origin i l r < W.blowTime i (-2)) ∧
    (∀ d, W.start d i l < W.kick d i - W.span i ∧
      W.kick d i + W.span i < W.reach d i l 0.136) ∧
    ∀ l', W.size i l' ≤ 20 → l.1 < l'.1 →
      ∀ d t, ¬ Flight.Meet W.g i.origin i.origin d (W.spot i l) (W.spot i l') t

lemma Bay.pilot {i} (b : Bay j n m k p g a d δ W C i) : Ev (W.Pilot g a δ i) := by
  unfold Pilot
  refine ev_forall.mpr fun l => ev_imp.mpr fun hl =>
    (b.close_dart hl).and (ev_and.mpr ⟨?_, ev_and.mpr ⟨?_, ?_⟩⟩)
  · refine ev_forall.mpr fun r => ev_imp.mpr fun hr => ?_
    obtain ⟨r, h, h'⟩ := isCompact_Icc.exists_near hr
    have hh := sleeve_ring h
    refine (b.reach _ hl hh h').ev_lt (b.blowTime (.const _)) ?_
    simpa [dart] using b.profile.before hh
  · refine ev_bool.mpr fun d => ?_
    have hz : Ev (W.size i 0 ≤ 20) := Eventually.of_forall fun _ => small_zero ..
    have ks := sleeve_ring kick_in
    have ms := sleeve_ring mid_in
    have hk := b.reach d hz ks (.const _)
    refine ((b.reach d hl start_ring (.const _)).ev_lt (hk.sub b.span) ?_).and
      ((hk.add b.span).ev_lt (b.reach d hl ms (.const _)) ?_)
    · rw [sub_zero]; exact b.profile.anti d ks start_ring (by norm_num)
    · rw [add_zero]; exact b.profile.anti d ms ks (by norm_num)
  · exact ev_forall.mpr fun l' => ev_imp.mpr fun hl' =>
      ev_imp.mpr fun ho => b.uncrossed hl hl' ho

/-- Properties of the flight for one label. -/
structure Route (W : Way) (i : UnitID) (l : Label) : Prop
    extends Flight.OK W.g i.origin (W.spot i l), Flight.Profile W.g i.origin (W.spot i l)

structure Slip (W : Way) (z : ℤ) : Prop extends W.Tock z where
  law : Flight.EchoLaw W.g (Cyl.shift z)

section
variable {W : Way} {z : ℤ} {i : UnitID} {l : Label} {b : Bool} {t : ℝ}

lemma Route.before_start (r : W.Route i l) (b) :
    W.reach b i l Flight.radius < W.start b i l :=
  r.anti b start_ring radius_ring (by norm_num [Flight.radius])

lemma Route.at_place (r : W.Route i l) (ht : W.start b i l ≤ t) :
    Flight.At W.g i.origin b (W.spot i l) t :=
  r.point b ((r.before_start b).le.trans ht)

namespace Slip

variable (e : W.Slip z) (hi : W.has i) (r : W.Route i l)
include e hi r

lemma reach (b) {x} (hx : x ∈ Flight.ringSet) :
    W.reach b (i.shift z) l x = W.reach b i l x + Cyl.shift z := by
  rw [Way.reach, e.spot hi]
  exact e.law.cross r.toOK b x hx

lemma sky (ht : W.reach b i l Flight.radius ≤ t) :
    W.sky b (i.shift z) l (t + Cyl.shift z) = (W.sky b i l t).shift (Cyl.shift z) := by
  rw [Way.sky, e.spot hi]
  exact e.law.sky r.toOK b _ ht

lemma place (ht : W.reach b i l Flight.radius ≤ t) :
    W.place b (i.shift z) l (t + Cyl.shift z) = W.place b i l t + tx (Cyl.shift z) 0 := by
  rw [← sky_place, e.sky hi r ht, ← sky_place]; rfl

lemma meeting {l'} (r' : W.Route i l')
    (m : Flight.Meet W.g i.origin i.origin b (W.spot (i.shift z) l) (W.spot (i.shift z) l')
      (t + Cyl.shift z)) :
    Flight.Meet W.g i.origin i.origin b (W.spot i l) (W.spot i l') t := by
  have h : W.reach b i l Flight.radius ≤ t := (add_le_add_iff_right (Cyl.shift z)).mp
    (le_trans (e.reach hi r b radius_ring).symm.le m.left)
  have h' : W.reach b i l' Flight.radius ≤ t := (add_le_add_iff_right (Cyl.shift z)).mp
    (le_trans (e.reach hi r' b radius_ring).symm.le m.right)
  have u : (W.sky b (i.shift z) l _).1 = (W.sky b (i.shift z) l' _).1 := m.eq
  rw [e.sky hi r h, e.sky hi r' h'] at u
  exact ⟨h, h', add_right_cancel u⟩

end Slip

namespace Kitbag
variable (h : Kitbag p n g a δ W)
include h

lemma slip (z : ℤ) : W.Slip (z * p) := ⟨h.tickback z, h.laws.echo z⟩

variable (hi : W.has i) (u : W.Pilot g a δ i)
include hi u

lemma route (hl : W.size i l ≤ 20) : W.Route i l :=
  let o := (h.safe (h.roster hi) (u l hl).1).toOK
  ⟨o, h.laws.profile o⟩

lemma shift_pilot (z : ℤ) : W.Pilot g a δ (i.shift (z * p)) := by
  have e := h.slip z
  intro l hl
  rw [e.size hi] at hl
  obtain ⟨near, early, kick', uc⟩ := u l hl
  have r := h.route hi u hl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e.spot hi, dart, UnitID.shift_origin, h.launch_echo hi z]
    simpa [Sky.shift, Prod.dist_eq, dart] using near
  · intro r' hr
    rw [e.reach hi r _ (sleeve_ring hr), e.blowTime hi, add_lt_add_iff_right]
    exact early _ hr
  · intro d
    have rz := h.route hi u (small_zero W i)
    rw [start, kick, e.span hi, e.reach hi r d start_ring, e.reach hi r d (sleeve_ring mid_in),
      e.reach hi rz d (sleeve_ring kick_in)]
    unfold start kick at kick'
    constructor <;> linarith only [(kick' d).1, (kick' d).2]
  · intro l' hl' ho d t m
    rw [e.size hi] at hl'
    obtain ⟨t, rfl⟩ := real_unshift (Cyl.shift (z * p)) t
    exact uc _ hl' ho _ _ (e.meeting hi r (h.route hi u hl') m)

end Kitbag
end

/-! ## Single routes -/

def track (g : Fabric) (c b : Bool) (p : Sky × ℝ) := Flight.sky g c b p.1 p.2
def endpt (g : Fabric) (c b : Bool) (p : Sky × ℝ) := (track g c b p).1

lemma endpt_D {c b u t} (h : Flight.At g c b u t) (v) :
    fderiv ℝ (endpt g c b) (u, t) v = (fderiv ℝ (track g c b) (u, t) v).1 :=
  congrArg (· v) (h.cd.differentiableAt (by decide)).hasFDerivAt.fst.fderiv

lemma beam_eq (W : Way) (b i) :
    W.map b i =
      Shooting.beam (endpt W.g i.origin b) (W.met i.origin) (W.node i) := by
  funext x
  rw [map, ← sky_place]; rfl

section
variable {W : Way} {b : Bool} {i : UnitID} {l : Label} {t : ℝ}

namespace Route
variable (r : W.Route i l)
include r

lemma after (ht : W.start b i l ≤ t) : W.reach b i l Flight.radius ≤ t :=
  (r.before_start b).le.trans ht

lemma shot (ht : W.start b i l ≤ t) :
    Shooting.Shot (endpt W.g i.origin b) (W.met i.origin) ((W.node i).spot (W.met i.origin) l) t
      (orientation b i • Sky.cov (W.met b) (W.sky b i l t)) := by
  have h := r.at_place ht
  have d : DifferentiableAt ℝ (endpt W.g i.origin b) (W.spot i l, t) :=
    (h.cd.differentiableAt (by decide)).fst
  refine ⟨d, ?_, ?_⟩
  · intro v
    have e : (fun y : V 4 => y 0) ∘ endpt W.g i.origin b = Prod.snd :=
      funext fun _ => Flight.sky_t ..
    have c := (hasFDerivAt_apply 0 _).comp _ d.hasFDerivAt
    rw [e] at c
    exact congrArg (· v) (c.unique (hasFDerivAt_snd))
  · intro v
    rw [← spot, endpt_D h, smul_dotProduct, smul_eq_mul]
    unfold track sky met
    rw [h.contact]
    unfold orientation
    split <;> simp

lemma vertical (ht : W.start b i l ≤ t) (ho : b = i.origin → t ≠ W.clock i l.1) :
    Shooting.VerticalOK (endpt W.g i.origin b) (W.spot i l) t := fun w e =>
  (r.at_place ht).lens ho w ((endpt_D (r.at_place ht) _).symm.trans e)

lemma rad_le (ht : W.start b i l ≤ t) : rad (sp (W.place b i l t)) ≤ 0.138 := by
  rw [← sky_place]
  exact ((r.at_place ht).rad_le_iff start_ring).mpr ht

lemma in_field (ht : W.start b i l < t) : W.place b i l t ∈ field := by
  rw [← sky_place]
  exact ((r.at_place ht.le).rad_lt_iff start_ring).mpr ht

lemma follows (ht : W.start b i l ≤ t) {u} (hu : W.start b i l ≤ u) :
    (W.sky b i l t).atTime (W.met b) u = W.sky b i l u :=
  (r.at_place ht).atTime (r.after hu)

lemma field_run (ht : W.start b i l < t) {u} (hu : W.start b i l < u) :
    Through (W.met b) field t (W.sky b i l t).phase u := by
  refine ⟨((r.at_place ht.le).through (r.after hu.le)).lives, fun v hv => ?_⟩
  have hv := (lt_min ht hu).trans_le hv.1
  have h := r.in_field hv
  rw [← sky_place, ← r.follows ht.le hv.le, Sky.atTime, W.sky_t] at h
  exact h

lemma swap (b) {s} (hs : s ∈ sleeve) :
    putAt b (W.place b i l (W.reach b i l s)) =
      putAt (!b) (W.place (!b) i l (W.reach (!b) i l (Flight.invR s))) := by
  rw [← sky_place, ← sky_place]
  exact (r.crosses b (sleeve_ring hs)).put_eq

lemma rad_reach (b) {s} (hs : s ∈ sleeve) :
    rad (sp (W.place b i l (W.reach b i l s))) = s := by
  rw [← sky_place]; exact (r.crosses b (sleeve_ring hs)).rad_eq

end Route

lemma other {b' : Bool} {x} (h : putAt b x ∈ zone b' 0.138) (ne : b' ≠ b) :
    Flight.invR 0.138 ≤ rad (sp x) := by
  have e : b' = !b := by cases b <;> cases b' <;> simp_all
  exact (zone_other (show (0.138 : ℝ) ∈ Icc _ _ from ⟨by norm_num, by norm_num⟩)).mp (e ▸ h)

lemma sleeve_inv {s} (hs : s ∈ sleeve) : Flight.invR s ∈ sleeve :=
  have hp : 0 < Flight.invR 0.138 := lt_trans (by norm_num) sleeve_lo.1
  ⟨div_le_div_of_nonneg_left (sq_nonneg _) (hp.trans_le hs.1) hs.2,
   (div_le_div_of_nonneg_left (sq_nonneg _) hp hs.1).trans (Flight.invR_invR _).le⟩

lemma Route.overlap (r : W.Route i l) (ht : W.start b i l ≤ t) {b' : Bool}
    (h : putAt b (W.place b i l t) ∈ zone b' 0.138) :
    ∃ u, W.start b' i l ≤ u ∧ putAt b (W.place b i l t) = putAt b' (W.place b' i l u) := by
  by_cases e : b' = b
  · subst b'; exact ⟨_, ht, rfl⟩
  let s := rad (sp (W.place b i l t))
  have hs : s ∈ sleeve := ⟨other h e, r.rad_le ht⟩
  have hc : W.reach b i l s = t :=
    ((r.at_place ht).rad_eq_iff (sleeve_ring hs)).mp (congrArg (rad <| sp ·) (W.sky_place ..))
  have eb : b' = !b := by cases b <;> cases b' <;> simp_all
  rw [eb, ← hc]
  exact ⟨_, (r.anti _).antitoneOn (sleeve_ring (sleeve_inv hs)) start_ring (sleeve_inv hs).2,
    r.swap b hs⟩

end

/-! ## Rays at a smooth berth -/

/-- Completed the tile frames and crossing tests. -/
structure Charted (p n : ℕ) (g : Fabric) (a : UnitID → Node) (d δ : ℝ)
    (W : Way) : Prop extends Berth p n g a d δ W where
  foot : W.Foot
  pilot {i} : W.has i → W.Pilot g a δ i

lemma Station.charted [Uniform.API] (s : Station j n m k p g a d δ W C)
    (sm : Ev (Cyl.IsCd ∞ W.g)) : Ev (Charted p n g a d δ W) := by
  have u : Ev (∀ i, W.has i → W.Pilot g a δ i) :=
    s.packets (s.kitbag.mono fun h _ => h.shift_pilot) (fun _ b => b.pilot)
  filter_upwards [s.berth, s.foot sm, u] with _ h f u
  exact ⟨h, f, u _⟩

section
variable {W : Way} {b : Bool} {i j : UnitID} {l : Label} {t : ℝ}

lemma loosen (hl : W.size i l ≤ 16) : W.size i l ≤ 20 := hl.trans (by norm_num)

namespace Charted

variable (h : Charted p n g a d δ W)
include h

lemma route (hi : W.has i) (hl : W.size i l ≤ 20) : W.Route i l :=
  h.toKitbag.route hi (h.pilot hi) hl

lemma ray (hi : W.has i) (hl : l ∈ W.labels i) : W.Route i l :=
  h.route hi (size_twenty hl)

lemma keep_out (hi : W.has i) (hj : W.has j) (ne : i ≠ j)
    {x} (hx : ‖W.zoom i x‖ ≤ 2) (hl : W.size j l ≤ 20) (ht : W.start b j l ≤ t) :
    putAt i.origin x ≠ putAt b (W.place b j l t) := by
  intro e
  obtain ⟨hr, _, hd⟩ := h.tile_near hi hx
  have r := h.route hj hl
  obtain ⟨u, hu, he⟩ := r.overlap ht (e ▸ putAt_mem_zone.mpr (hr.le.trans (by norm_num)))
  rw [← sky_place W i.origin] at he
  have hx := putAt_injective _ (e.trans he)
  rw [hx] at hd
  exact (h.misses (h.roster hj) (h.roster hi) ne.symm (h.pilot hj _ hl).1 u
    (r.after hu)).not_ge (hd.le.trans (half_le_self h.pos.le))

lemma tile_diff (hi : W.has i) (hj : W.has j) (ne : i ≠ j)
    {x y} (hx : ‖W.zoom i x‖ ≤ 2) (hy : ‖W.zoom j y‖ ≤ 2) :
    putAt i.origin x ≠ putAt j.origin y := by
  obtain ⟨hr, _, hd⟩ := h.tile_near hi hx
  obtain ⟨hr', _, hd'⟩ := h.tile_near hj hy
  intro e
  have hz : putAt j.origin y ∈ zone i.origin 0.138 :=
    e ▸ putAt_mem_zone.mpr (hr.le.trans (by norm_num))
  have he : i.origin = j.origin := by
    by_contra hn
    linarith only [other hz hn, sleeve_lo.1, hr']
  rw [he] at e
  obtain rfl := putAt_injective _ e
  rw [dist_comm] at hd
  exact (h.apart (h.roster hi) (h.roster hj) ne he).not_ge
    ((dist_le_pi_dist (a i).event (a j).event 0).trans (dist_triangle _ x _)
      |>.trans ((add_le_add hd.le hd'.le).trans (add_halves _).le))

lemma clearance (hi : W.has i) (hj : W.has j) (ne : i ≠ j) :
    Disjoint (W.footprint i) (W.footprint j) := by
  rw [Set.disjoint_left]
  rintro _ (⟨x, hx, rfl⟩ | ⟨b, l, t, hl, ht, rfl⟩) (⟨y, hy, e⟩ | ⟨c, m, s, hm, hs, e⟩)
  · exact h.tile_diff hi hj ne hx hy e.symm
  · exact h.keep_out hi hj ne hx hm hs e.symm
  · exact h.keep_out hj hi ne.symm hy hl ht e
  have r := h.route hi hl
  have r' := h.route hj hm
  obtain ⟨u, hu, he⟩ := r.overlap ht (e ▸ putAt_mem_zone.mpr (r'.rad_le hs))
  have ep := putAt_injective _ (e.trans he)
  have eu : s = u := congrArg (· 0) ep
  subst u
  rw [← sky_place, ← sky_place] at ep
  exact h.separated (h.roster hi) (h.roster hj) ne (h.pilot hi _ hl).1
    (h.pilot hj _ hm).1 _ _ ⟨r.after hu, r'.after hs, ep.symm⟩

lemma cd_all (j : ℕ) : Cyl.IsCd j W.g :=
  ⟨h.foot.cd.at_zero, fun hx => contDiffAt_infty.mp (h.foot.cd.contDiffAt hx) j⟩

section
variable (hi : W.has i) (hl : W.size i l ≤ 20)
include hi hl

lemma axis : (W.node i).Axis (W.met i.origin) l.1 := by
  have a := h.foot.axis hi (h.foot.narrow hi hl).1
  rwa [mul_div_cancel₀ _ (h.foot.ζ_pos hi).ne'] at a

lemma live : Shooting.Live (W.met i.origin) (W.node i) l :=
  Shooting.live_of_axis (h.foot.narrow hi hl).2 (h.axis hi hl)

lemma spot_cd : ContDiffAt ℝ ∞ (W.spot i) l :=
  ContDiffAt.comp (f := fun l => (W.node i, l)) l
    ((h.axis hi hl).cd_spot (h.foot.narrow hi hl).2) (contDiffAt_const.prodMk contDiffAt_id)

lemma pair_cd (t : ℝ) :
    ContDiffAt ℝ ∞ (fun p : Label × ℝ => (W.spot i p.1, p.2)) (l, t) :=
  ((h.spot_cd hi hl).comp (l, t) contDiffAt_fst).prodMk contDiffAt_snd

lemma reach_cd (b) {r} (hr : r ∈ Flight.ringSet) :
    ContDiffAt ℝ ∞ (Function.uncurry (W.reach b i)) (l, r) :=
  have c := contDiffAt_infty.mpr fun j => (h.laws.high j (h.cd_all _)
    (h.route hi hl).toOK b).2 _ hr
  ContDiffAt.comp (f := fun p => (W.spot i p.1, p.2)) (l, r) c (h.pair_cd hi hl r)

lemma cross_cd (b) {r} (hr : r ∈ Flight.ringSet) :
    ContDiffAt ℝ ∞ (fun l => W.reach b i l r) l :=
  ContDiffAt.comp (f := fun l => (l, r)) l (h.reach_cd hi hl b hr)
    (contDiffAt_id.prodMk contDiffAt_const)

lemma start_cd (b) : ContDiffAt ℝ ∞ (W.start b i) l := h.cross_cd hi hl b start_ring

lemma sky_cd (ht : W.start b i l ≤ t) :
    ContDiffAt ℝ ∞ (Function.uncurry (W.sky b i)) (l, t) :=
  have r := h.route hi hl
  have c := contDiffAt_infty.mpr fun j =>
    (h.laws.high j (h.cd_all _) r.toOK b).1 _ (r.after ht)
  ContDiffAt.comp (f := fun p => (W.spot i p.1, p.2)) (l, t) c (h.pair_cd hi hl t)

lemma det (ht : W.start b i l ≤ t) (ho : b = i.origin → t ≠ W.clock i l.1) :
    (jacmat (W.map b i) (l.pack t)).det ≠ 0 := by
  have r := h.route hi hl
  rw [beam_eq]; exact (r.shot ht).beam_det (h.live hi hl) (r.vertical ht ho)
end

lemma injective (hi : W.has i) {l'} (hl : W.size i l ≤ 20) (hl' : W.size i l' ≤ 20)
    (m : Flight.Meet W.g i.origin i.origin b (W.spot i l) (W.spot i l') t)
    (ho : b = i.origin → t ≠ W.clock i l.1) : l = l' := by
  have e : l.1 = l'.1 := le_antisymm
    (le_of_not_gt fun hlt => (h.pilot hi _ hl').2.2.2 _ hl hlt _ _ m.symm)
    (le_of_not_gt fun hlt => (h.pilot hi _ hl).2.2.2 _ hl' hlt _ _ m)
  obtain ⟨r, hr, p⟩ := h.laws.unique (h.route hi hl).toOK (h.route hi hl').toOK
    (congrArg (W.center i) e) m ho
  have a := h.axis hi hl
  change (W.node i).momentum (W.met i.origin) l'.1 (skyDir l'.2) =
    r • (W.node i).momentum (W.met i.origin) l.1 (skyDir l.2) at p
  rw [← e] at p
  have u := a.frame_wav (rad_skyDir (h.foot.narrow hi hl').2.le)
  rw [p, wav_smul _ _ hr.le, Matrix.mulVec_smul,
    a.frame_wav (rad_skyDir (h.foot.narrow hi hl).2.le)] at u
  have er : r = 1 := by simpa using congrArg (· 0) u
  rw [er, one_smul] at u
  exact Prod.ext e (by simpa using congrArg (fun x => skyDrop (-sp x)) u)

omit h in
lemma footprint_mem {x} (hx : W.On b i l x) : putAt b x ∈ W.footprint i :=
  Or.inr ⟨_, _, _, size_twenty hx.small, hx.after.le, congrArg (putAt b) hx.eq⟩

lemma unique {x l'} (hx : W.On b i l x) (hx' : W.On b j l' x) : i = j ∧ l = l' := by
  have e : i = j := by
    by_contra ne
    exact Set.disjoint_left.mp (h.clearance hx.has hx'.has ne)
      (footprint_mem hx) (footprint_mem hx')
  subst j
  have u := hx.eq.trans hx'.eq.symm
  rw [← sky_place, ← sky_place] at u
  exact ⟨rfl, h.injective hx.has (size_twenty hx.small) (size_twenty hx'.small)
    ⟨(h.ray hx.has hx.small).after hx.after.le, (h.ray hx.has hx'.small).after hx'.after.le, u⟩
    hx.off⟩

lemma pass_open (b i) : IsOpen {p : Label × ℝ | W.Pass b i p.1 p.2} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro ⟨l, t⟩ (hp : W.Pass b i l t)
  have L := (continuousAt_fst (p := (l, t))).eventually ((W.labels_open i).eventually_mem hp.small)
  have c := (h.start_cd hp.has (size_twenty hp.small) b).continuousAt
  have c' := c.comp (f := Prod.fst) (x := (l, t)) continuousAt_fst
  have T := c'.eventually_lt continuousAt_snd hp.after
  have u : ∀ᶠ p : Label × ℝ in 𝓝 (l, t), b = i.origin → p.2 ≠ W.clock i p.1.1 := by
    by_cases e : b = i.origin
    · have d := (h.foot.clock_cd hp.has hp.small).continuousAt
      have d' := d.comp (f := fun p => p.1.1) (x := (l, t)) continuousAt_fst.fst
      exact ((continuousAt_snd.sub d').eventually_ne (sub_ne_zero.mpr (hp.off e))).mono
        fun _ ne _ => sub_ne_zero.mp ne
    · exact Eventually.of_forall fun _ he => False.elim (e he)
  filter_upwards [L, T, u] with _ L T u
  exact ⟨hp.has, L, T, u⟩

lemma rays : W.Rays where
  toFoot := h.foot
  ok hi _ hl := (h.route hi hl).toOK
  clearance := h.clearance
  start_cd b _ hi _ hl := h.start_cd hi (loosen hl) b
  sky_cd hi _ _ hl ht := h.sky_cd hi (loosen hl) ht
  place_cd hi _ _ hl ht := by
    have c := (h.sky_cd hi (size_twenty hl) ht).fst
    simp only [Function.uncurry, sky_place] at c
    exact c
  home hi _ _ hl ht := (h.ray hi hl).home ((h.ray hi hl).after ht)
  vertex hi _ hl := by
    rw [← sky_place]; exact congrArg Prod.fst (h.ray hi hl).vertex
  through hi _ _ _ hl ht hu := (h.ray hi hl).field_run ht hu
  follows hi _ _ _ hl ht hu := ((h.ray hi hl).follows ht.le hu.le).symm
  place_mem hi _ _ hl := (h.ray hi hl).in_field
  out_rad hi _ _ hl ht := by rw [← sky_place]; exact (h.ray hi hl).outgoing ht
  start_rad b _ hi _ hl := (h.ray hi hl).rad_reach b sleeve_top
  reach_cd b _ hi _ _ hl hr := h.reach_cd hi (size_twenty hl) b (sleeve_ring hr)
  reach_anti b _ hi _ hl := ((h.ray hi hl).anti b).mono sleeve_ring
  reach_lt hi _ _ _ hl hr ht := by
    rw [← sky_place]
    exact (((h.ray hi hl).at_place ht).rad_lt_iff (sleeve_ring hr)).symm
  lt_reach hi _ _ _ hl hr ht := by
    rw [← sky_place, ← not_le, ← not_le]
    exact not_congr (((h.ray hi hl).at_place ht).rad_le_iff (sleeve_ring hr)).symm
  reach_rad b _ hi _ _ hl := (h.ray hi hl).rad_reach b
  reach_swap b _ hi _ _ hl := (h.ray hi hl).swap b
  reach_early hi _ _ hl := (h.pilot hi _ (size_twenty hl)).2.1 _
  kick_window b _ hi _ _ hl ht := by
    rw [abs_le] at ht
    obtain ⟨u, v⟩ := (h.pilot hi _ (size_twenty hl)).2.2.1 b
    constructor <;> linarith
  jac_ne hi _ _ hl ht := h.det hi (loosen hl) ht.le
  unique := h.unique
  pass_open := h.pass_open

lemma contact : W.Contact := by
  intro b i l t hi hl ht v
  rw [beam_eq]
  exact ((h.ray hi hl).shot ht).beam_contact (h.live hi (size_twenty hl)) v

lemma optics [LanesAPI] : W.Optics := LanesAPI.optics h.rays h.contact

end Charted
end

/-! ## Carrying estimates by echo -/

open Weather

lemma enter_ring : Flight.enter ∈ Flight.ringSet := ⟨le_rfl, radius_ring.1⟩

/-- Weather data sufficient in each packet. Leaves out e.g. germ and
contact properties, which we don't need to carry here by echo. -/
def Forecast (j : ℕ) (C ξ : ℝ) (W : Way) (i : UnitID) : Prop :=
  (W.w i)⁻¹ ≤ C ∧ W.Covers i C ∧
  (∀ b l r, l ∈ W.labels i → r ∈ sleeve →
    Billed j C (fun p : Label × ℝ => i.age (W.reach b i p.1 p.2)) (l, r)) ∧
  ∀ b l t, l ∈ W.labels i → W.start b i l ≤ t →
    let D := Weather.charge W C ξ b i l t
    Ticket j D (W.met b) (Cyl.shift i.slot) (entry W b i) l t ∧
    (W.Far b i t → vertical D (W.map b i) (l.pack t))

section
variable {W : Way} {b : Bool} {i : UnitID} {l : Label} {t : ℝ} {C ξ : ℝ}

lemma fee_shift {g : Met} {T s : ℝ} {e : Phase} (hg : shift T g = g)
    (f : Fee C g s e t) : Fee C g (s + T) e (t + T) := by
  constructor
  · rw [← ray_shift, hg]; exact f.freq
  · rw [← ray_shift, hg]; exact f.inverse
  · rw [← phaseD_shift, hg]; exact f.jac

lemma kit_shift {g : Met} {T} {x} (hg : shift T g = g)
    (h : Kit j C g x) : Kit j C g (x + tx T 0) := by
  have k : Kit j C (shift (-T) (shift T g)) (x + tx T 0) := by
    refine Kit.shift _ ?_
    rw [hg, add_assoc, ← tx_add]
    simpa using h
  simpa [shift_shift] using k

lemma ticket_shift {g : Met} {T v} (hg : shift T g = g)
    {r r' : Label → ℝ × Phase} (h : Ticket j C g v r l t)
    (e : r' =ᶠ[𝓝 l] (fun l => ((r l).1 + T, (r l).2))) :
    Ticket j C g (v + T) r' l (t + T) := by
  have a := e.eq_of_nhds
  have seg (u) (hu : u + T ∈ uIcc (r' l).1 (t + T)) : u ∈ uIcc (r l).1 t := by
    simpa [a, mem_uIcc] using hu
  constructor
  · exact h.entry.congr (e.mono fun l e => by simp [dropTime, e])
  · simpa using h.age
  · rw [a]; exact (lives_shift T).mp (by rw [hg]; exact h.lives)
  · rintro s hs
    obtain ⟨u, rfl⟩ := real_unshift T s
    rw [a]
    exact fee_shift hg (h.fee u (seg _ hs))
  · rintro s hs
    obtain ⟨u, rfl⟩ := real_unshift T s
    simp only [a, Bichar.event, ← ray_shift, hg, ← tx_shift]
    exact kit_shift hg (h.kit u (seg _ hs))

lemma unpack_add_time (x : V 4) (T : ℝ) :
    Label.unpack (x + tx T 0) = Label.unpack x := by
  simp [Label.unpack, sp_add]

lemma pack_add_time (l : Label) (t T : ℝ) :
    l.pack (t + T) = l.pack t + tx T 0 := (tx_shift t T _).symm

namespace Charted
variable (h : Charted p n g a d δ W) (hi : W.has i)
include h hi

/-- Through both ends, even at a lane endpoint. -/
lemma lane_germ (hl : l ∈ W.labels i) (ht : W.start b i l ≤ t) :
    ∀ᶠ x : Label × ℝ in 𝓝 (l, t),
      W.Route i x.1 ∧ W.reach b i x.1 Flight.radius ≤ x.2 := by
  have c := (h.cross_cd hi (size_twenty hl) b radius_ring).continuousAt
  have c' := c.comp (f := Prod.fst) (x := (l, t)) continuousAt_fst
  have u := c'.eventually_lt continuousAt_snd (((h.ray hi hl).before_start b).trans_le ht)
  filter_upwards [u, continuousAt_fst.eventually ((labels_open W i).eventually_mem hl)]
    with _ u hl using ⟨h.ray hi hl, u.le⟩

lemma germ (hl : l ∈ W.labels i) (ht : W.start b i l ≤ t) :
    (fun z : Label × ℝ => W.sky b i z.1 z.2) =ᶠ[𝓝 (l, t)]
      arrive (W.met b) (entry W b i) := by
  filter_upwards [h.lane_germ hi hl ht] with z hz
  have r := hz.1.at_place (b := b) le_rfl
  have e : W.sky b i z.1 z.2 =
      (W.sky b i z.1 (W.start b i z.1)).atTime (W.met b) z.2 := (r.atTime hz.2).symm
  rw [Sky.atTime, W.sky_t] at e
  exact e

variable {z : ℤ} (e : W.Slip z)
include e

lemma entry_echo (b) (hl : l ∈ W.labels i) :
    entry W b (i.shift z) l =
      ((entry W b i l).1 + Cyl.shift z, (entry W b i l).2) := by
  have r := h.ray hi hl
  have c : W.start b (i.shift z) l = W.start b i l + Cyl.shift z := e.reach hi r b start_ring
  unfold entry
  rw [c, e.sky hi r (r.after le_rfl)]
  simp [Sky.shift, Sky.phase, sp_add]

lemma differential_echo (hl : l ∈ W.labels i) (ht : W.start b i l ≤ t) :
    fderiv ℝ (W.map b (i.shift z)) (l.pack (t + Cyl.shift z)) =
      fderiv ℝ (W.map b i) (l.pack t) := by
  let v : V 4 := tx (Cyl.shift z) 0
  rw [pack_add_time, ← fderiv_comp_add_right, ← fderiv_add_const (f := W.map b i) v]
  have c : Tendsto (fun x => (Label.unpack x, x 0)) (𝓝 (l.pack t)) (𝓝 (l, t)) := by
    have w : Continuous Label.unpack := Shooting.unpackL.continuous
    simpa using (w.prodMk (continuous_apply 0)).tendsto (l.pack t)
  apply EventuallyEq.fderiv_eq
  filter_upwards [c.eventually (h.lane_germ hi hl ht)] with x hx
  simp only [map, unpack_add_time]
  exact e.place hi hx.1 hx.2

lemma echo_forecast (f : W.Forecast j C ξ i) : W.Forecast j C ξ (i.shift z) := by
  obtain ⟨width, cov, bill, pay⟩ := f
  refine ⟨by rwa [e.w hi], ⟨cov.one_le, ?_, ?_⟩, ?_, ?_⟩
  · intro b l hl r hr
    rw [e.size hi] at hl
    rw [e.reach hi (h.route hi (loosen hl)) b (sleeve_ring hr), slot_age]
    exact cov.sleeve_age b l hl r hr
  · intro b l hl
    rw [e.size hi] at hl
    rw [e.reach hi (h.route hi (loosen hl)) b enter_ring, slot_age]
    exact cov.reached b l hl
  · intro b l r hl hr
    rw [e.labels hi] at hl
    apply (bill b l r hl hr).congr
    filter_upwards [continuousAt_fst.eventually ((labels_open W i).eventually_mem hl),
      continuousAt_snd.eventually (isOpen_Ioo.eventually_mem (sleeve_inner hr))]
      with q hl hr
    rw [e.reach hi (h.ray hi hl) b (Ioo_subset_Icc_self hr), slot_age]
  · intro b l u hl hu
    rw [e.labels hi] at hl
    obtain ⟨t, rfl⟩ := real_unshift (Cyl.shift z) u
    have es : W.start b (i.shift z) l = W.start b i l + Cyl.shift z :=
      e.reach hi (h.ray hi hl) b start_ring
    rw [es, add_le_add_iff_right] at hu
    have q := pay b l t hl hu
    dsimp only [Weather.charge]
    rw [es, slot_age, slot_age]
    constructor
    · have ea : Cyl.shift (i.shift z).slot = Cyl.shift i.slot + Cyl.shift z := by
        simp [Cyl.shift_add]
      rw [ea]
      exact ticket_shift (funext (e.met b)) q.1
        (((labels_open W i).eventually_mem hl).mono fun l hl => h.entry_echo hi e b hl)
    · intro hf v hv hv'
      rw [h.differential_echo hi e hl hu]
      exact q.2 (fun he => by simpa [e.zoomTime hi] using hf he) v hv hv'

end Charted
end

/-! ## Paying costs at a standard packet -/

lemma cost_age {C : ℝ} (hc : 0 < C) (ξ s t) : |t| ≤ cost C ξ s t :=
  le_add_of_nonneg_left (mul_nonneg hc.le (Real.exp_pos _).le)

lemma cost_ge {C ξ : ℝ} (hc : 0 < C) (hp : 0 < ξ) (s t) : C ≤ cost C ξ s t :=
  le_trans (le_mul_of_one_le_right hc.le (Real.one_le_exp (by positivity)))
    (le_add_of_nonneg_right (abs_nonneg _))

lemma cost_pay (hc : Huge 0 C) {ξ : ℝ} (hp : 0 < ξ) (i : UnitID) (s t : Hy ℝ) :
    Real.exp (3 * ξ * (t - s)) ≺ cost C ξ (i.age s) (i.age t) := by
  have h : Ev (C * Real.exp (3 * ξ * (t - s)) ≤ cost C ξ (i.age s) (i.age t)) := by
    filter_upwards [hc.pos] with _ hc
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc.le)
      (le_add_of_nonneg_right (abs_nonneg _))
    have a : t - s ≤ |i.age s| + |i.age t| := by
      unfold UnitID.age
      linarith only [neg_le_abs (s - Cyl.shift i.slot), le_abs_self (t - Cyl.shift i.slot)]
    calc
      _ ≤ 3 * ξ * (|i.age s|+|i.age t|) := by gcongr
      _ ≤ _ := by gcongr; norm_num
  have pp : Ev (0 < Real.exp (3 * ξ * (t - s))) := .of_forall (Real.exp_pos _)
  ugrow [hc.one_strict.strict, h, pp, hc.pos]

lemma cost_long (hc : Huge 0 C) {ξ : ℝ} (hp : 0 < ξ) (i : UnitID) (s : Hy ℝ)
    {t : Hy ℝ} (ht : Near atTop t) :
    Ev (Real.exp (ξ * t) ≤ cost C ξ (i.age s) (i.age t)) := by
  filter_upwards [hc _ (.const 1), near_atTop.mp ht (2 * Cyl.shift i.slot)] with _ hc ht
  have a : t ≤ 100 * (|i.age s|+|i.age t|) := by
    unfold UnitID.age
    linarith only [ht, le_abs_self (t - Cyl.shift i.slot), abs_nonneg (t - Cyl.shift i.slot),
      abs_nonneg (s - Cyl.shift i.slot)]
  have b := mul_le_mul_of_nonneg_left a hp.le
  rw [← mul_assoc, mul_comm ξ 100] at b
  exact (Real.exp_le_exp.mpr b).trans
    ((le_mul_of_one_le_left (Real.exp_pos _).le hc.le).trans
      (le_add_of_nonneg_right (abs_nonneg _)))

lemma Station.lt (s : Station j n m k p g a d δ W C) : j < m := by
  have := s.order; omega

lemma Station.sub_order (s : Station j n m k p g a d δ W C) :
    (j : ℕ∞ω) ≤ ((m - 1 : ℕ) : ℕ∞ω) := by
  exact_mod_cast Nat.le_sub_one_of_lt s.lt

def launch (g : Fabric) (a : UnitID → Node) (i : UnitID) :=
  (a i).spot (gout i.origin g)

def arriveBy (g : Fabric) (a : UnitID → Node) (i : UnitID) (c) (x : Label × ℝ) :=
  Flight.cross g i.origin c (launch g a i x.1) x.2

def mark (g : Fabric) (a : UnitID → Node) (i : UnitID) (c) (l : Label) :=
  let t := arriveBy g a i c (l, 0.138)
  (t, (Flight.sky g i.origin c (launch g a i l) t).phase)

namespace Bay
open SmoothBranching.Extensions
variable {i : UnitID} (b : Bay j n m k p g a d δ W C i)
include b

lemma launchC : TendsCAt m uf (fun _ => W.spot i) (launch g a i) 0 :=
  b.spot b.safeNode b.node

lemma reachC (c) {r} (hr : r ∈ Flight.ringSet) :
    TendsCAt j uf (fun _ => Function.uncurry (W.reach c i)) (arriveBy g a i c) (0, r) := by
  have v := b.launchC.of_le b.price_order'
  have q := ((tendsCAt_fst (p := ((0 : Label), r))).andThen v).prodMk tendsCAt_snd
  have u := q.andThen ((b.steady.crossC b.dart_ok c _ hr).of_le b.sub_order)
  exact u

lemma startC (c) :
    TendsCAt j uf (fun _ => W.start c i) (fun l => arriveBy g a i c (l, 0.138)) 0 :=
  ((contDiffAt_id.prodMk (contDiffAt_const (c := (0.138 : ℝ)))).tendsCAt (x := (0 : Label))).andThen
    (b.reachC c start_ring)

lemma arrives (c) : Flight.cross g i.origin c (dart g a i) Flight.radius ≤ (mark g a i c 0).1 :=
  (b.profile.crosses c start_ring).ge

lemma entryC (c) : TendsCAt j uf (fun _ => entry W c i) (mark g a i c) 0 := by
  have v := b.launchC.of_le b.price_order'
  have u := (v.prodMk (b.startC c)).andThen
    ((b.steady.skyC b.dart_ok c _ (b.arrives c)).of_le b.sub_order)
  have ph : ContDiff ℝ j Sky.phase := pair_cd.snd
  have q := (b.startC c).prodMk (u.post ph.contDiffAt)
  exact q

variable {l : Hy Label}

lemma covers : Ev (W.Covers i C) := by
  have u : Ev (∀ c l r, W.size i l ≤ 16 → r ∈ Flight.ringSet → i.age (W.reach c i l r) < C) := by
    refine ev_bool.mpr fun c => ev_forall.mpr fun l => ev_forall.mpr fun r =>
      ev_imp.mpr fun hl => ev_imp.mpr fun hr => ?_
    obtain ⟨r, h, h'⟩ := isCompact_Icc.exists_near hr
    let x := Flight.cross g i.origin c (dart g a i) r
    have a : Near (𝓝 (i.age x)) (i.age (W.reach c i l _)) :=
      (b.reach c (hl.mono loosen) h h').sub (.const _)
    exact (a.mem (gt_mem_nhds (lt_add_one _)) |>.and (b.huge _ (.const (i.age x + 1)))).mono
      fun h => lt_trans h.1 h.2
  filter_upwards [u, b.huge _ (.const 1)] with _ u h
  exact ⟨h.le, fun c l hl r hr => u _ _ _ hl (sleeve_ring hr), fun c l hl => u _ _ _ hl enter_ring⟩

lemma tiny' (hl : Ev (l ∈ W.labels i)) : Near (𝓝 0) l := b.tiny (hl.mono size_twenty)

lemma billed (c : Bool) {r : Hy ℝ} (hl : Ev (l ∈ W.labels i)) (hr : Ev (r ∈ sleeve)) :
    Ev (Billed j C (fun p : Label × ℝ => i.age (W.reach c i p.1 p.2)) (l, r)) := by
  obtain ⟨r, h, h'⟩ := isCompact_Icc.exists_near hr
  exact bill_near b.huge
    (((b.reachC c (sleeve_ring h)).nearJet ((b.tiny' hl).prodMk h')).post
      (g := i.age) (contDiffAt_id.sub contDiffAt_const))

lemma width_paid : Ev ((W.w i)⁻¹ ≤ C) := by
  filter_upwards [b.positive, b.funded _ (.const 1), b.w.mem (ge_mem_nhds zero_lt_one), b.huge.pos]
    with _ hw hm h hc
  rw [inv_eq_one_div, div_le_iff₀ hw]
  exact hm.le.trans (mul_le_mul_of_nonneg_left
    (by rw [Way.ζ, sq]; exact mul_le_of_le_one_right hw.le h) hc.le)
end Bay

/-- One stop in a standard packet. -/
structure Run (j n m k p : ℕ) (g : Fabric) (a : UnitID → Node) (d δ : ℝ)
    (W : Hy Way) (C : Hy ℝ) (c : Bool) (i : UnitID) (l : Hy Label) (t : Hy ℝ) : Prop
    extends Bay j n m k p g a d δ W C i where
  charted : Ev (Charted p n g a d δ W)
  labeled : Ev (l ∈ W.labels i)
  after : Ev (W.start c i l ≤ t)

def due (W : Way) (C : ℝ) (k : ℕ) := Weather.charge W C (Flight.cap k)

namespace Run
variable {i : UnitID} {c : Bool} {l : Hy Label} {t : Hy ℝ}
  (r : Run j n m k p g a d δ W C c i l t)
include r

lemma major : Ev (C ≤ due W C k c i l t) :=
  r.huge.pos.mono fun h => cost_ge h (cap_pos _) _ _

lemma rich : Huge 0 (due W C k c i l t) := r.huge.mono r.major

lemma route : Ev (W.Route i l) := by
  filter_upwards [r.charted, r.has, r.labeled] with _ h hi hl using h.ray hi hl

lemma ticket :
    Ev (Ticket j (due W C k c i l t) (W.met c) (Cyl.shift i.slot) (entry W c i) l t) := by
  refine r.toCurrent.ticket r.lt ((r.entryC c).nearJet (r.tiny' r.labeled)) ?_ ?_ r.after
    (r.huge.pos.mono fun h => cost_age h _ _ _) r.rich (cost_pay r.huge (cap_pos _) i _ _)
  · exact fun u hu => (r.profile.point c (r.arrives c)).through ((r.arrives c).trans hu)
  · filter_upwards [r.route, r.after] with _ h ht
    exact (h.at_place (b := c) le_rfl).through (h.after ht)

lemma spot_near : Near (𝓝 (dart g a i)) (W.spot i l) := r.dart_near (r.tiny' r.labeled)
end Run

/-! ## Angular spreading, through all ages

The last estimate needed on a run is a vertical lower bound on the
differential of the ray map, when away from the vertex in zoom time.

This amounts to an estimate on `osc`, the effect on through-ray position
of changing the launch momentum. For momenta varying in a nonradial
direction:

* At infinite age the exponential lower bound suffices.
* At finite age with limit not at the vertex parameter, we use
  nonconjugacy in the limit.
* If limiting to the vertex parameter, `sec` (derivative of the
  spatial displacement from the launch position, per unit time, with respect to launch
  momentum) is useful. We show the spatial part of `osc` reflects `sec`
  times the signed elapsed time. `sec` has a nonvanishing limit; we can
  pay for the elapsed time since this is no smaller than a fixed fraction
  of the tile time span. -/

/-- Effect on the event of varying the launch momentum. -/
def osc (g : Fabric) (b c : Bool) (u : Sky) (t : ℝ) (w : V 3) : V 4 :=
  (fderiv ℝ (track g b c) (u, t) ((0, w), 0)).1

def sec (g : Fabric) (b : Bool) (u : Sky) (t : ℝ) (w : V 3) : V 3 :=
  fderiv ℝ (fun q => secVel (gout b g) u.t (sp u.1, q) t) u.2 w

lemma sec_osc {b} {u : Sky} {t} (h : Flight.Laws g p) (hu : Flight.OK g b u)
    (ht : Flight.cross g b b u Flight.radius < t) (hne : t - u.t ≠ 0) (w) :
    sec g b u t w = (t - u.t)⁻¹ • sp (osc g b b u t w) := by
  have r := h.profile hu
  have d := ((r.point b ht.le).cd.differentiableAt (by decide)).hasFDerivAt
  have k := (((spCLM 3).hasFDerivAt.comp _ ((d.comp (f := fun q => ((u.1, q), t)) u.2
    (((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)).prodMk
      (hasFDerivAt_const _ _))).fst)).sub_const (sp u.1)).const_smul (t - u.t)⁻¹
  refine congrArg (· w) (k.congr_of_eventuallyEq ?_).fderiv
  have cont : ContinuousAt (fun q => Flight.cross g b b (u.1, q) Flight.radius) u.2 :=
    ContinuousAt.comp (f := fun q => ((u.1, q), Flight.radius))
      (r.crosses b radius_ring).cd.continuousAt
      ((continuousAt_const.prodMk continuousAt_id).prodMk continuousAt_const)
  filter_upwards [cont.eventually (ge_mem_nhds ht), eventually_ne_nhds hu.ne] with q ht hn
  have e := (h.profile (show Flight.OK g b (u.1, q) from ⟨hu.track, hn⟩)).home ht
  change secVel _ _ _ _ = (t - u.t)⁻¹ • (sp (Flight.sky ..).1 - _)
  rw [e, Sky.atTime, Sky.ofPhase, sp_tx, secVel, ite_eq_right (sub_ne_zero.mp hne).symm]
  rfl

lemma Foot.far_gap {W : Way} (h : W.Foot) {i l} {t : ℝ}
    (hi : W.has i) (hl : l ∈ W.labels i) (hf : W.Far i.origin i t) :
    W.span i * 0.0000001 ≤ |t - (W.spot i l).t| := by
  have hz : 0.0000001 ≤ |W.zoomTime i t - W.zoomTime i (W.clock i l.1)| := by
    have a := h.clock_zoom hi hl
    have b := hf rfl
    have c := abs_sub_abs_le_abs_sub (W.zoomTime i t) (W.zoomTime i (W.clock i l.1))
    unfold tw L at a; unfold L at b
    linarith only [a, b, c]
  unfold zoomTime at hz
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos (h.span_pos hi),
    le_div_iff₀ (h.span_pos hi)] at hz
  rw [mul_comm]
  exact hz

lemma huge_near_pos {x : Hy ℝ} {a : ℝ} (hc : Huge 0 C) (hx : Near (𝓝 a) x)
    (ha : 0 < a) : Huge 0 (C * x) := by
  have ht : Near atTop C := near_atTop.mpr fun r => (hc r (.const r)).mono le_of_lt
  exact top_huge (ht.tendsto.atTop_mul_pos ha hx.tendsto)

lemma pay_sec_osc {s t D : ℝ} (hp : 0 < D) {x : V 4} (hne : t - s ≠ 0)
    (h : 1 < D * |t - s| * ‖(t - s)⁻¹ • sp x‖) : 1 ≤ D * ‖x‖ := by
  rw [norm_smul, norm_inv, Real.norm_eq_abs, ← mul_assoc,
    mul_inv_cancel_right₀ (abs_ne_zero.mpr hne)] at h
  exact h.le.trans (mul_le_mul_of_nonneg_left (norm_sp_le _) hp.le)

namespace Run
section
variable {i : UnitID} {l : Hy Label} {t : Hy ℝ}
  (r : Run j n m k p g a d δ W C i.origin i l t)
include r

lemma gap (hf : Ev (W.Far i.origin i t)) :
    Huge 0 (due W C k i.origin i l t * |t - (W.spot i l).t|) := by
  have a := huge_near_pos r.funded r.lapse r.lapse_pos
  simp only [mul_assoc] at a
  have b : Huge 0 (C * W.span i) := a
  refine (huge_near_pos b (.const 0.0000001) (by norm_num)).mono ?_
  filter_upwards [r.charted, r.has, r.labeled, hf, r.major, r.huge.pos] with _ h hi hl hf hm hp
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (h.foot.far_gap hi hl hf) hp.le).trans
    (mul_le_mul_of_nonneg_right hm (abs_nonneg _))

lemma vertex [LensAPI] (hf : Ev (W.Far i.origin i t)) (ht : Near (𝓝 (dart g a i).t) t)
    {w : V 3} {w' : Hy (V 3)} (hw : Near (𝓝 w) w') (hn : ∀ c : ℝ, w ≠ c • (dart g a i).2) :
    Ev (1 ≤ due W C k i.origin i l t * ‖osc W.g i.origin i.origin (W.spot i l) t w'‖) := by
  have h : (dart g a i).1 ∈ envelope := by
    rw [dart, Flight.launch_event]; exact r.event r.safeNode
  have hs := (r.limit.regular i.origin h)
  have u := r.secant i.origin h r.dart_ok.ne r.spot_near ht
  have v := (((u.of_le (show ((1 : ℕ) : ℕ∞ω) ≤ 1 by simp)).nearJet r.spot_near.snd).near_fderiv
    le_rfl).clm_apply hw
  have b := huge_near_pos (r.gap hf) v.norm (norm_pos_iff.mpr (fun e => by
    have o := vert_twist hs.sliced r.dart_ok.ne hn
    rw [e, dotProduct_zero] at o
    exact lt_irrefl _ o))
  filter_upwards [b _ (.const 1), (r.gap hf).pos, r.rich.pos, r.charted, r.route, r.after]
    with _ h hz hp g r ht
  have hne := abs_ne_zero.mp (right_ne_zero_of_mul hz.ne')
  apply pay_sec_osc hp hne
  rw [← sec_osc g.laws r.toOK ((r.before_start _).trans_le ht) hne]
  exact h

end

variable {i : UnitID} {c : Bool} {l : Hy Label} {t : Hy ℝ}
  (r : Run j n m k p g a d δ W C c i l t)
include r

lemma osc_paid [LensAPI] (hf : Ev (W.Far c i t)) {w : V 3} {w' : Hy (V 3)}
    (hw : Near (𝓝 w) w') (hn : ∀ q : ℝ, w ≠ q • (dart g a i).2) :
    Ev (1 ≤ due W C k c i l t * ‖osc W.g i.origin c (W.spot i l) t w'‖) := by
  rcases near_future ((r.startC c).near (r.tiny' r.labeled)) r.after with ⟨t, ht, h⟩ | ht
  · by_cases e : c = i.origin → t ≠ (dart g a i).t
    · have h := (r.arrives c).trans h
      have o := (r.steady.skyC r.dart_ok c t h).nearJet (r.spot_near.prodMk ht)
      have on := (o.near_fderiv (by have := r.high; omega)).clm_apply
        (((Near.const 0).prodMk hw).prodMk (.const 0))
      have u := huge_near_pos r.rich on.fst.norm (norm_pos_iff.mpr (fun he => by
        obtain ⟨q, he⟩ := (r.profile.point c h).lens e _ he
        exact hn _ he))
      exact (u _ (.const 1)).mono le_of_lt
    · push Not at e
      obtain ⟨rfl, rfl⟩ := e
      exact r.vertex hf ht hw hn
  · have s := r.steady.slow r.dart_ok r.spot_near hn hw c _ ht
    filter_upwards [near_atTop.mp s 1,
      cost_long r.huge (cap_pos k) i (W.start c i l) ht] with _ u v
    exact u.trans (mul_le_mul_of_nonneg_right v (norm_nonneg _))

end Run

lemma vertical_unit {C : ℝ} {f : V 4 → V 4} {y}
    (h : ∀ v : V 4, v 0 = 0 → (Label.unpack v).1 = 0 → ‖v‖ = 1 →
      1 ≤ C * ‖fderiv ℝ f y v‖) : vertical C f y := by
  intro v hv hv'
  by_cases hz : v = 0
  · simp [hz]
  have p := norm_pos_iff.mpr hz
  have hv0 : (Shooting.unpackL (‖v‖⁻¹ • v)).1 = 0 := by
    rw [map_smul, Prod.smul_fst, show (Shooting.unpackL v).1 = 0 from hv', smul_zero]
  have q := h (‖v‖⁻¹ • v) (by simp [hv]) hv0 (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne'])
  rwa [map_smul, norm_smul, norm_inv, norm_norm, mul_left_comm, le_inv_mul_iff₀ p, mul_one] at q

namespace Run
variable {i : UnitID} {c : Bool} {l : Hy Label} {t : Hy ℝ}
  (r : Run j n m k p g a d δ W C c i l t)
include r

lemma wide [LensAPI] (hf : Ev (W.Far c i t)) :
    Ev (vertical (due W C k c i l t) (W.map c i) (l.pack t)) := by
  suffices u : Ev (∀ v : V 4, v 0 = 0 → (Label.unpack v).1 = 0 → ‖v‖ = 1 →
      1 ≤ due W C k c i l t * ‖fderiv ℝ (W.map c i) (l.pack t) v‖) from u.mono vertical_unit
  refine ev_forall.mpr fun v' => ev_imp.mpr fun zero => ev_imp.mpr fun zero' =>
    ev_imp.mpr fun one => ?_
  obtain ⟨v, hv, hv'⟩ := compact_near_norm (one.mono le_of_eq)
  have x : Near (𝓝 (Label.unpack v)) (Label.unpack v') :=
    hv'.map Shooting.unpackL.continuous.continuousAt
  have tv := ((hv'.apply 0).congr zero).unique (.const _)
  have zv := (x.fst.congr zero').unique (.const _)
  have vv := (hv'.norm.congr one).unique (.const _)
  have d := ((r.launchC.nearJet (r.tiny' r.labeled)).near_fderiv r.toStation.one).clm_apply x
  have lv := Shooting.Walk.live (l := 0) r.sit.toWalk (by simp)
  have u := r.osc_paid hf d.snd fun q e => by
    have vz : v = 0 := by
      rw [← Label.pack_unpack v, tv, lv.vertical _ zv q e]
      exact Label.pack_unpack 0
    simp [vz] at vv
  filter_upwards [u, zero, zero', r.charted, r.route, r.labeled, r.has, r.after]
    with _ u zero zero' h r hl hi ht
  have lv := h.live hi (size_twenty hl)
  rw [beam_eq, (r.shot ht).beam_D lv, zero,
    ← Prod.eta (fderiv ℝ _ _ _), lv.center, zero', zero_smul,
    ← spot, endpt_D (r.at_place ht)]
  exact u

end Run

/-! ## All packets -/

lemma Bay.forecast [LensAPI] {i} (b : Bay j n m k p g a d δ W C i)
    (hc : Ev (Charted p n g a d δ W)) : Ev (W.Forecast j C (Flight.cap k) i) := by
  unfold Forecast
  refine b.width_paid.and (b.covers.and (ev_and.mpr ⟨?_, ?_⟩))
  · exact ev_bool.mpr fun c => ev_forall.mpr fun l => ev_forall.mpr fun r =>
      ev_imp.mpr fun hl => ev_imp.mpr (b.billed c hl)
  · refine ev_bool.mpr fun c => ev_forall.mpr fun l => ev_forall.mpr fun t =>
      ev_imp.mpr fun hl => ev_imp.mpr fun ht => ?_
    have r : Run j n m k p g a d δ W C c i l t := ⟨b, hc, hl, ht⟩
    exact r.ticket.and (ev_imp.mpr r.wide)

namespace Station
variable (s : Station j n m k p g a d δ W C)
include s

lemma weather [LensAPI]
    (hc : Ev (Charted p n g a d δ W))
    (clear : Ev (∀ i, W.has i → Weather.Clear W j i)) :
    Ev (Weather.Map W j C (Flight.cap k)) := by
  have f : Ev (∀ i, W.has i → W.Forecast j C (Flight.cap k) i) :=
    s.packets (hc.mono fun h i hi f z => h.echo_forecast hi (h.slip z) f)
      (fun _ b => b.forecast hc)
  have k : Ev (∀ b x, rad (sp x) ≤ 0.14 → Stock j C (W.met b) x) :=
    ev_bool.mpr (fun b => s.stock b s.lt s.huge)
  let S : Set UnitID := UnitID.roster n p
  filter_upwards [hc, f, k, clear, s.huge _ (.const 2), s.huge _ (.const (p : ℝ)),
    s.huge _ (.const (S.ncard : ℝ))] with _ h f k cl h2 hp hn
  refine {
    rate := cap_pos _
    two := h2.le
    ticks := by rw [h.ticks]; exact hp.le
    count := le_trans (Nat.cast_le.mpr
      (Set.ncard_le_ncard h.roster_set (Finset.finite_toSet _))) hn.le
    width hi := (f _ hi).1
    clear := cl _
    covers hi := (f _ hi).2.1
    stock b := k b _
    reach b _ _ _ hi := (f _ hi).2.2.1 b _ _
    wind := ?_
  }
  intro b i l t hi hl ht
  obtain ⟨u, v⟩ := (f i hi).2.2.2 b l t hl ht
  exact ⟨u, h.germ hi hl ht, h.contact b i l t hi hl ht, v⟩

end Station

/-! ## Warranty -/

lemma Station.zoom_chalk (s : Station j n m k p g a d δ W C)
    {i : Hy UnitID} (hi : Ev (W.has i)) {t : ℕ} (ht : t ≤ m) :
    Zoom.Chalk W i t :=
  ⟨near_zero_iff.mp (s.thin hi), fun _ hx => (s.chalkC hi hx).of_le (by exact_mod_cast ht)⟩

lemma Station.warranty [Uniform.API] [LensAPI] [Zoom.API] [LanesAPI]
    (s : Station j n m k p g a d δ W C) :
    Ev (Contract.Form Weather.rider d C (Flight.cap k) j W) := by
  have order := s.order
  have v : Ev (Cyl.IsCd ∞ W.g → W.Good ∧ Weather.Map W j C (Flight.cap k)) := by
    refine ev_imp.mpr fun sm => ?_
    have h := s.charted sm
    have p := Zoom.API.patches (h.mono fun h => h.optics)
      (fun _ hi => s.zoom_chalk hi (by omega))
    have clear (i : Hy UnitID) (hi : Ev (W.has i)) : Ev (Weather.Clear W j i) :=
      s.cleanTile sm hi (Zoom.API.flat (s.foot sm) hi (s.zoom_chalk hi (by omega)))
    exact (p.mono LanesAPI.finish).and
      (s.weather h (ev_forall.mpr (fun i => ev_imp.mpr (clear i))))
  filter_upwards [s.safeBox, s.centered, v] with _ h hc v
  exact ⟨h, hc, fun sm => (v sm).1, fun sm => ⟨_, le_rfl, (v sm).2⟩⟩

namespace Weather

lemma Post.fare [Zoom.API] {j : Hy ℕ} {ξ : Hy ℝ} {i : Hy UnitID} (p : Post W j C ξ i) :
    Fare W i := by
  have h := Zoom.API.charges (p.good.mono fun h => h.toOptics) p.has
    (fun m => ⟨p.narrow, p.flat m⟩)
  exact {
    basis := p.basis
    basis_inv := p.basis_inv
    basis_det := p.basis_det
    w := p.w
    ζ := p.ζ
    span := p.span
    narrow := p.narrow
    turn := p.turn
    zoomG := p.zoomG
    zoomBase := p.zoomBase
    blow := p.blow
    zoom := p.zoom
    zoomTime := p.zoomTime
    chart := p.chart
    loc := p.loc
    stamp := p.stamp
    size := p.size
    label := p.label
    relabel := p.relabel
    zoomLabel := p.zoomLabel
    clock := p.clock
    reach := p.reach
    start := p.start
    reach_age := p.reach_age
    start_age := p.start_age
    kick_age := p.kick_age
    covers := p.covers
    harbor := h.harbor
    density := h.density
  }

theorem spec [Course.API] [Flight.ReverseAPI] [Flight.API] [Node.Theory]
    [LensAPI] [Uniform.API] [Zoom.API] [LanesAPI] : Contract.Spec Weather.rider where
  mono h le := ⟨h.safe, h.centered, h.good, fun sm =>
    let ⟨D, d, v⟩ := h.rider sm
    ⟨D, d.trans le, v⟩⟩
  issue {j n m k p g f d b W} s v := by
    have c := current_of_drift ((show 5 ≤ j + 1000 by omega).trans s.order) s.course s.cd v.drift
    exact issue_of_station s v c (fun C => Contract.Form Weather.rider d C (Flight.cap k) j W)
      Station.warranty
  readRig {d C ξ K j W H} hw sm hc hξ hj hk hp := by
    have hg := (hw.and sm).mono fun h => h.1.good h.2
    obtain ⟨D, h⟩ := ev_exists.mp ((hw.and sm).mono fun h => h.1.rider h.2)
    have hd : D ≲[tier] 1 := by
      have z := h.mono fun h => le_trans (show (0 : ℝ) ≤ 2 by norm_num) h.2.two
      ugrow [hc, z, h.left]
    exact Deck.rig ⟨hj, hg, hd, h.right⟩ hξ hk hp fun _ => Post.fare

end Weather

public theorem makeAPI [LanesAPI] : API where
  basisMatrix_cd := Mesh.basisMatrix_cd
  basisMatrix_col := Mesh.basisMatrix_col
  basisMatrix_pos := Mesh.basisMatrix_pos
  basisMatrix_ortho := Mesh.basisMatrix_ortho
  basisMatrix_det := Mesh.basisMatrix_det
  patches := LanesAPI.patches
  protect := LanesAPI.protect

public theorem makeWarrantyAPI [Course.API] [Flight.ReverseAPI] [Flight.API] [Node.Theory]
    [LensAPI] [Uniform.API] [Zoom.API] [LanesAPI] : WarrantyAPI :=
  ⟨Classical.epsilon_spec ⟨_, Weather.spec⟩⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.PRS] attribute [instance] SmoothBranching.PRS.Way.makeAPI SmoothBranching.PRS.Way.makeWarrantyAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Way
