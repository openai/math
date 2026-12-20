module

public import OAI.NumberTheory.HeckeWeil.AR.TraLongitude
public import OAI.NumberTheory.HeckeWeil.AR.Launch

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.HeckeWeil.AR

open Filter
open scoped Topology unitInterval
namespace Tra
namespace Spot

attribute [local instance] longitudeTheory

variable {X Y : Type*} [Cone X] [Cat Y] {R : X → Y}
    (hR : IsSolar R) {d x : X}

/-- Point in the transverse space reached by launch (for lit x). -/
def spot (d x : X) : Tra (hR.dir d) :=
  point _ (fun t => hR.launch (hR.dir d t) x)

include hR

lemma gain (d x : X) (y : Y) {s : ℝ} (hs : 0 ≤ s) :
    s * pair x d ≤ charge R x (flow (hR.dir d) y s) - charge R x y := by
  linarith [hR.charge_flow_ge x d y hs]

lemma fee_pos (d x : X) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ fee R d x s := by
  rw [fee, ← pair_dil_right hs]
  exact sub_nonneg.mpr (hR.pair_le_charge ..)

lemma fee_dir (d x : X) (t : ℝ) :
    fee R d x t = charge R x (hR.dir d t) - t * pair x d := rfl

lemma fee_inc (d x : X) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    fee R d x s ≤ fee R d x t := by
  have k := gain hR d x (hR.dir d s) (sub_nonneg.mpr hst)
  rw [flow_apply _ hs (sub_nonneg.mpr hst), add_sub_cancel] at k
  rw [fee_dir hR, fee_dir hR]
  linarith

lemma fee_dil (d x : X) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    fee R d (dil r x) t = r * fee R d x t := by
  rw [fee, fee, hR.charge_dil hr, pair_dil_left hr]
  ring

lemma lit_origin (d : X) : Lit R d 0 :=
  ⟨0, by simp [fee, hR.charge_zero_left]⟩

lemma lit_d (d : X) : Lit R d d := by
  refine ⟨0, fun t ht => ?_⟩
  rw [fee_dir hR, ← hR.rayPair_dir, rayPair_self _ ht, hR.speed, pair_self, sub_self]

lemma lit_scale (hx : Lit R d x) (r : ℝ) : Lit R d (dil r x) := by
  rcases le_total r 0 with h | h
  · rw [dil_nonpos h]; exact lit_origin hR _
  obtain ⟨C, hC⟩ := hx
  exact ⟨r * C, fun t ht => (fee_dil hR d x h t).le.trans (by gcongr; exact hC t ht)⟩

lemma limit_fee (hx : Lit R d x) :
    Tendsto (fee R d x) atTop (𝓝 (corr R d x)) := by
  obtain ⟨C, hC⟩ := hx
  let f t := fee R d x (max 0 t)
  have h : Tendsto (fee R d x) atTop (𝓝 (⨆ t, f t)) := by
    have b : BddAbove (Set.range f) :=
      ⟨C, Set.forall_mem_range.mpr fun _ => hC _ (le_max_left ..)⟩
    refine (tendsto_atTop_ciSup (fun _ _ h =>
      fee_inc hR d x (le_max_left ..) (max_le_max le_rfl h)) b).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [ht]
  rwa [corr, h.limUnder_eq]

lemma le_corr (hx : Lit R d x) {t : ℝ} (ht : 0 ≤ t) :
    fee R d x t ≤ corr R d x :=
  ge_of_tendsto (limit_fee hR hx) ((eventually_ge_atTop t).mono fun _ => fee_inc hR d x ht)

lemma corr_pos (hx : Lit R d x) : 0 ≤ corr R d x :=
  (fee_pos hR d x le_rfl).trans (le_corr hR hx le_rfl)

/-- Launch gives a good path. By flow variational inequality,
squared compatibility error between times s and t is bounded
by twice the fee increment. -/
lemma lim_spot (hx : Lit R d x) :
    Lim (fun t => hR.launch (hR.dir d t) x) (spot hR d x) := by
  apply Good.lim_point
  intro ε hε
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    (limit_fee hR hx).eventually_const_lt
      (sub_lt_self _ (show 0 < ε ^ 2 / 2 by positivity))] with s hs he
  intro t ht
  let y := hR.launch (hR.dir d s) x
  have k := dist_flow_le (hR.dir d) y (hR.dir d s) (t - s)
  rw [flow_apply _ hs (sub_nonneg.mpr ht), add_sub_cancel, dist_comm,
    show dist y _ = _ from hR.dist_launch_self ..] at k
  have g := gain hR d x y (sub_nonneg.mpr ht)
  rw [show charge R x y = _ from hR.charge_launch ..] at g
  rw [dist_comm, ← sq_lt_sq₀ dist_nonneg hε.le]
  apply (hR.launch_evi ..).trans_lt
  have h := le_corr hR hx (hs.trans ht)
  rw [fee_dir hR] at he h
  linarith [pow_le_pow_left₀ dist_nonneg k 2]

lemma size_spot (hx : Lit R d x) : size (spot hR d x) = size x :=
  tendsto_nhds_unique (lim_spot hR hx).size (by
    simp only [hR.dist_launch_self]
    exact tendsto_const_nhds)

/-- Longitude of the spot: test the launch inequality against the slid
origin. In the limit the charge difference is determined by the pairing,
since fees converge. -/
lemma longitude_spot (hx : Lit R d x) : longitude (spot hR d x) = pair x d := by
  have aux (s : ℝ) : s * pair x d ≤ s * longitude (spot hR d x) := by
    have h := limit_fee hR hx
    have g := le_of_tendsto_of_tendsto'
      (((lim_zero.slide s).dist (lim_spot hR hx)).pow 2)
      (((((lim_zero (D := hR.dir d)).dist (lim_zero.slide s)).pow 2).add
        (((h.sub (h.comp (tendsto_atTop_add_const_right _ s tendsto_id))).sub_const
          (s * pair x d)).const_mul 2)).add_const (size x ^ 2))
      (fun t => by
        rw [dist_comm]
        simp only [Function.comp_apply, id_eq, fee_dir hR]
        exact (hR.launch_evi ..).trans_eq (by ring))
    rw [dist_comm 0 (slide 0 s), dist_sq_slide, dist_sq_slide, longitude_origin, dist_self,
      dist_origin_left, size_spot hR hx] at g
    linarith
  linarith [aux (-1), aux 1]

lemma lim_spot_dil (hx : Lit R d x) (s : ℝ) :
    Lim (fun t => flow (hR.dir x) (hR.dir d t) s) (spot hR d (dil s x)) := by
  simpa only [hR.launch_dil] using lim_spot hR (lit_scale hR hx s)

def spotRay (hx : Lit R d x) : Tits (Tra (hR.dir d)) where
  path s := spot hR d (dil s x)
  isRay := isRay_of_dist (v := size (hR.dir x 1)) fun {s t} hs ht =>
    tendsto_nhds_unique ((lim_spot_dil hR hx s).dist (lim_spot_dil hR hx t)) (by
      simp only [dist_flow_time _ _ hs ht]
      exact tendsto_const_nhds)
  nonpos _ hs := size_eq_zero.mp ((size_spot hR (lit_scale hR hx _)).trans (by
    rw [dil_nonpos hs, size_zero]))

lemma chord_spot (hx : Lit R d x) {k : ℝ} (hk : 1 ≤ k) :
    chord 0 (spot hR d (dil k x)) (fraction 1 k) = spot hR d x := by
  simpa only [spotRay, dil_one] using (spotRay hR hx).chord_fraction zero_le_one hk

lemma speed_error (hx : Lit R d x) {u t : ℝ} (hu : 0 ≤ u) (ht : 0 ≤ t) :
    dist (hR.launch (hR.dir d t) (dil (u ^ 2) x))
      (R (flow (rad d) (dil (u ^ 2) x) t)) ≤ u * Real.sqrt (2 * corr R d x) := by
  rw [flow_eq_cadd, rad_apply, hR.dir_apply,
    ← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt (by
      have := corr_pos hR hx
      positivity)]
  apply (hR.launch_approx ..).trans
  rw [pair_dil_right ht, ← fee, fee_dil hR _ _ (sq_nonneg _), mul_left_comm]
  gcongr
  exact le_corr hR hx ht

lemma dil_distance {y : X} (hx : Lit R d x) (hy : Lit R d y) {u : ℝ} (hu : 0 ≤ u) :
    dist (spot hR d (dil (u ^ 2) x)) (spot hR d (dil (u ^ 2) y)) ≤
      u * Real.sqrt (2 * corr R d x) +
        u ^ 2 * dist (proj (rad d) x) (proj (rad d) y) +
        u * Real.sqrt (2 * corr R d y) := by
  rw [← dist_dil (sq_nonneg _), dil_proj (sq_nonneg _), dil_proj (sq_nonneg _)]
  apply le_of_tendsto_of_tendsto
    ((lim_spot hR (lit_scale hR hx _)).dist (lim_spot hR (lit_scale hR hy _)))
    ((((lim_proj ..).dist (lim_proj ..)).const_add _).add_const _)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (dist_triangle4 ..).trans
    (add_le_add (add_le_add (speed_error hR hx hu ht) (hR.dist_le ..))
      ((dist_comm ..).le.trans (speed_error hR hy hu ht)))

lemma distance {y : X} (hx : Lit R d x) (hy : Lit R d y) :
    dist (spot hR d x) (spot hR d y) ≤ dist (proj (rad d) x) (proj (rad d) y) := by
  have k := tendsto_const_nhds (x := Real.sqrt (2 * corr R d x) +
    Real.sqrt (2 * corr R d y)) |>.div_atTop tendsto_id
  rw [← add_zero (dist (proj ..) _)]
  apply ge_of_tendsto (k.const_add _)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  have h : 1 ≤ u ^ 2 := one_le_pow₀ hu
  have h0 : 0 < u := by positivity
  rw [← chord_spot hR hx h, ← chord_spot hR hy h]
  apply (dist_chord_tip ..).trans
  apply (mul_le_mul_of_nonneg_left (dil_distance hR hx hy h0.le)
    (fraction _ _).property.1).trans_eq
  rw [fraction_eq zero_le_one h, id_eq]
  field_simp
  ring

end OAI.NumberTheory.HeckeWeil.AR.Tra.Spot
