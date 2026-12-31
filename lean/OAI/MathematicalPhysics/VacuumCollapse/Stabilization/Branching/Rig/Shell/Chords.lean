module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.ArrayPairAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shell

open scoped Names

open_stabilization_methods

open scoped Extensions.Matrix

/-!
# Intersections of two thin shells

Ml3.3, Xj2 (finite stop).

* Null algebra in the physical coordinates. An `Arrow` is a null
  covector, size one at subpower cost; small inverse-metric pairing
  forces two such spatial momentum directions close
  (`Arrow.cross`). Use compactness macroscopically for coercivity
  in the spatial hyperplane.
* Fix a `Scene` (prepared kit). At a chart-seat `Seat i x` on the
  half-sector of sign h (`Strike i h x`), we have the incoming
  or outgoing ray. Its arrival covector is parallel to `κ`, gradient
  of the emission label (scaled locally at x). We can compare labels
  by chords (`Strike.chord`), without assuming a common global cone foliation.
* Close momentum directions allow turning one of the reversed rays toward
  the other (`Strike.follow`); we keep the whole path below the mid
  latitude for the clearance tests. Thus for nonadjacent distinct pairs
  we get transversality (`Strike.transverse`).
* For an adjacent pair (`Link`), the aiming ray sees the neighboring
  site with a controlled chart (`mark`). Choose one of the sites F
  (the one with greater time distance) for the aiming-sector conclusion.
  At some scales this follows just by the chart control. At smaller
  thickness, use a variant of Ml3.3: F label has a one-sided bound whenever
  N label stays small (`Link.order`, from `Ribbon.order`). At the
  natural displacement scale, Taylor expansion tests F covector
  on hyperplane tangent to N sheet (`FarPair.tangent`).
  Then complete the aiming estimate by turning the reversed ray.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
sb_fix_matrix

@[expose] public section
noncomputable section
section
open scoped SmoothBranching.Ultra.Grow
open SmoothBranching SmoothBranching.Rig

open Set Filter SmoothBranching.Ultra SmoothBranching.Rig.Zoom Bench Dome Matrix
open SmoothBranching.Cyl hiding back
open SmoothBranching.Rig.Flight hiding age Cone
open Branching.Rig.Flight hiding age Cone
open SmoothBranching.Bichar hiding mom
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

/-! ## Norm estimates -/

variable {n : ℕ}

lemma tri {E : Type} [SeminormedAddGroup E] (x y z : Hy E) :
    ‖x-z‖ ≲ ‖x-y‖ + ‖y-z‖ ∧
    (‖x-y‖ ≐ ‖y-x‖) ∧ (‖y-z‖ ≐ ‖z-y‖) := by
  have e : Ev (‖x-z‖ ≤ ‖x-y‖ + ‖y-z‖ ∧ ‖x-y‖ = ‖y-x‖ ∧ ‖y-z‖ = ‖z-y‖) :=
    .of_forall ⟨norm_sub_le_norm_sub_add_norm_sub .., norm_sub_rev .., norm_sub_rev ..⟩
  ugrow [e]

lemma swapn {E : Type} [SeminormedAddGroup E] (x y : Hy E) :
    Ev (‖x-y‖ = ‖y-x‖) :=
  .of_forall (norm_sub_rev ..)

lemma c0 (x y : Hy (V 4)) :
    x 0 - y 0 ≲ ‖x-y‖ := by
  ugrow [show Ev (|x 0-y 0| ≤ ‖x-y‖) from .of_forall (norm_le_pi_norm (x-y) 0)]

lemma rev (x y : Hy ℝ) :
    Ev (x-y = -(y-x)) :=
  .of_forall (neg_sub ..).symm

lemma dp (x y : Hy (V n)) :
    x ⬝ᵥ y ≲ ‖x‖ * ‖y‖ := by
  ugrow [show Ev (‖x ⬝ᵥ y‖ ≤ n * ‖x‖ * ‖y‖) from .of_forall (norm_dotProduct_le ..)]

lemma mv (A : Hy (Mat n n)) (x : Hy (V n)) :
    ‖A *ᵥ x‖ ≲ ‖A‖ * ‖x‖ := by
  ugrow [show Ev (‖A *ᵥ x‖ ≤ n * ‖A‖ * ‖x‖) from .of_forall (norm_mulVec_le ..)]

lemma bl (A : Hy (Mat n n)) (x y : Hy (V n)) :
    bil A x y ≲ ‖A‖ * ‖x‖ * ‖y‖ := by
  unfold bil
  ugrow [dp x (A *ᵥ y), mv A y]

lemma ds (x y : Hy (V 4)) :
    ‖sp x - sp y‖ ≲ ‖x-y‖ := by
  ugrow [show Ev (‖sp x - sp y‖ ≤ ‖x-y‖) from
    .of_forall (by intro; rw [← sp_sub]; apply norm_sp_le)]

lemma dd {x y : Hy (V n)} (hy : Ev (y ≠ 0)) :
    ‖x‖ * ‖dir x - dir y‖ ≲ ‖x-y‖ := by
  have e : Ev (rad x • (dir x - dir y) = (x-y) + (rad y-rad x) • dir y) :=
    .of_forall (by intro; rw [smul_sub, sub_smul, rad_smul_dir, rad_smul_dir]; abel)
  vgrow [e, radius_tick x, radius_tick (dir y), hy.mono rad_dir, radius_diff x y, swapn y x]

lemma cpt {α E : Type} [TopologicalSpace α] [SeminormedAddGroup E]
    (f : α → E) {x : Hy α} {S : Hy (Set α)} (s : Std 2 S)
    (hx : Ev (x ∈ S ∧ IsCompact S ∧ ContinuousOn f S)) :
    ‖f x‖ ≲[mac] 1 := by
  let k := fun S : Set α => Classical.epsilon (fun C => ∀ x ∈ S, ‖f x‖ ≤ C)
  have e : Ev (‖f x‖ ≤ k S) :=
    hx.mono fun h => Classical.epsilon_spec (p := fun C => ∀ x ∈ S, ‖f x‖ ≤ C)
      (h.2.1.exists_bound_of_continuousOn h.2.2) x h.1
  ugrow [e, (s.map k).level_bound]

section Arrows

/-- Sliced and macro-compact. -/
def Temper (m : Hy (Mat 4 4)) :=
  ∃ S : Hy (Set (Mat 4 4)), Std 2 S ∧ Ev (m ∈ S ∧ IsCompact S ∧ ∀ g ∈ S, Sliced g)

variable {m : Hy (Mat 4 4)}

namespace Temper

lemma sliced (h : Temper m) : Ev (Sliced m) :=
  let ⟨_, _, e⟩ := h; e.mono fun h => h.2.2 _ h.1

lemma sizes (h : Temper m) : ‖m‖ ≲[mac] 1 ∧ ‖m⁻¹‖ ≲[mac] 1 :=
  let ⟨_, s, e⟩ := h
  ⟨cpt id s (e.mono fun h => ⟨h.1,h.2.1,continuousOn_id⟩),
    cpt (·⁻¹) s (e.mono fun h => ⟨h.1,h.2.1,fun a ha =>
      (contDiffAt_matrix_inv (k := 0) (h.2.2 a ha).det_ne).continuousAt.continuousWithinAt⟩)⟩

lemma raise (h : Temper m) (k : Hy (V 4)) :
    ‖m⁻¹ *ᵥ k‖ ≐[mac] ‖k‖ := by
  vgrow [mv m⁻¹ k, mv m (m⁻¹ *ᵥ k), h.sizes,
    h.sliced.mono (fun h => mulVec_inv_mulVec₀ h.det_ne k)]

lemma coercive (h : Temper m) (v : Hy (V 4)) :
    ‖v‖^2 ≲[mac] (v 0)^2 + |bil m v v| := by
  let F := fun z : Mat 4 4 × V 4 => (z.2 0)^2 + |bil z.1 z.2 z.2|
  let w : Hy (V 4) := ‖v‖⁻¹ • v
  by_cases hv : Ev (‖v‖ = 0)
  · ugrow [hv]
  have wn : Ev (w ∈ Metric.sphere 0 1) := (ev_not.mpr hv).mono fun hv => by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv]
  have pos (z : Mat 4 4 × V 4) (h : Sliced z.1) (k : z.2 ∈ Metric.sphere 0 1) : F z ≠ 0 := by
    intro e
    have a : z.2 0 = 0 ∧ bil z.1 z.2 z.2 = 0 := by
      simpa [sq_eq_zero_iff] using
        (add_eq_zero_iff_of_nonneg (sq_nonneg _) (abs_nonneg _)).mp e
    simp [h.spacelikeTime _ a.2.le a.1] at k
  have nz : Ev (F (m,w) ≠ 0) := (h.sliced.and wn).mono fun h => pos _ h.1 h.2
  obtain ⟨_,s,e⟩ := h
  have inv : ‖(F (m,w))⁻¹‖ ≲[mac] 1 := by
    apply cpt (fun z => (F z)⁻¹) (s.map (· ×ˢ Metric.sphere 0 1))
    filter_upwards [e,wn] with _ h hw
    exact ⟨⟨h.1,hw⟩, h.2.1.prod (isCompact_sphere ..),
      (show Continuous F by unfold F bil; fun_prop).continuousOn.inv₀
        fun z hz => pos z (h.2.2 _ hz.1) hz.2⟩
  unfold F w at inv nz
  simp only [bil_smul_left, bil_smul_right, Pi.smul_apply, smul_eq_mul] at inv nz
  ugrow [inv,nz]

lemma wav_est (h : Temper m) {p : Hy (V 3)} (hp : Ev (p ≠ 0)) :
    ‖wav m p‖ ≐[mac] ‖p‖ := by
  let q : Hy (V 3) := ‖p‖⁻¹ • p
  obtain ⟨_,s,e⟩ := h
  have b : ‖wav m q‖ ≲[mac] 1 := by
    apply cpt (fun z : Mat 4 4 × V 3 => wav z.1 z.2) (x := (m,q))
      (s.map (· ×ˢ Metric.sphere 0 1))
    filter_upwards [e,hp] with _ h hp
    have hn : q ∈ Metric.sphere 0 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)]
    refine ⟨⟨h.1,hn⟩, h.2.1.prod (isCompact_sphere ..), fun z hz =>
      (cd_wav (n := 0) (h.2.2 _ hz.1) ?_).continuousAt.continuousWithinAt⟩
    intro hh
    have := hz.2
    simp [hh] at this
  vgrow [b, hp,
    show Ev (wav m q = ‖p‖⁻¹ • wav m p) from .of_forall (wav_smul _ _ (by positivity)),
    show Ev (‖p‖ ≤ ‖wav m p‖) from .of_forall (norm_sp_le (wav m p))]

end Temper

def rate (m : Mat 4 4) (k : V 4) : ℝ := -(m⁻¹ *ᵥ k) 0

/-- An emission-time type null covector in a controlled metric. -/
structure Arrow [Zoom] (m : Hy (Mat 4 4)) (k : Hy (V 4)) : Prop where
  field_ok : Temper m
  good : Ev (Wav m k)
  size : ‖k‖ ≐[subp] 1

variable [Zoom] [Early] {k k' : Hy (V 4)}
namespace Arrow

lemma of_wav (h : Temper m) {p : Hy (V 3)} (hp : ‖p‖ ≐[subp] 1) : Arrow m (wav m p) :=
  let nz : Ev (p ≠ 0) := (show Ev (‖p‖ ≠ 0) by ugrow [hp]).mono norm_ne_zero_iff.mp
  ⟨h, (h.sliced.and nz).mono fun h => wav_spec h.1 h.2, by
    ugrow [hp,h.wav_est nz,mac_subp]⟩

variable (a : Arrow m k) (b' : Arrow m k')
include a

omit [Early] in
lemma sp_ne : Ev (sp k ≠ 0) :=
  (a.good.and a.field_ok.sliced).mono fun h => h.1.sp_ne h.2

lemma sp_size : ‖sp k‖ ≐[subp] 1 := by
  vgrow [a.field_ok.wav_est a.sp_ne, mac_subp, a.size,
    (a.good.and a.field_ok.sliced).mono fun h => h.1.eq h.2]

lemma positive : Ev (0 < rate m k) ∧ rate m k ≐[subp] 1 := by
  have e : Ev (bil m (m⁻¹ *ᵥ k) (m⁻¹ *ᵥ k) = 0) := by
    filter_upwards [a.good, a.field_ok.sliced] with _ h g
    rw [g.bil_raise_left]
    exact h.null
  unfold rate
  vgrow [a.good.mono Wav.neg, e, a.size, a.field_ok.coercive (m⁻¹ *ᵥ k),
    a.field_ok.raise k, mac_subp]

include b'

lemma direction {c : Hy ℝ} (hc : Ev (0 < c)) :
    ‖dir (sp k) - dir (sp k')‖ ≲[subp] ‖k - c • k'‖ := by
  have e : Ev (sp (c • k') ≠ 0 ∧ dir (sp (c • k')) = dir (sp k')) := by
    filter_upwards [hc,b'.sp_ne] with _ h k
    rw [sp_smul]
    exact ⟨smul_ne_zero h.ne' k, dir_smul h _⟩
  refine Budget.Bound.trans (Budget.Bound.of_ev_eq (e.mono fun h =>
    congrArg (fun y => ‖dir (sp k)-y‖) h.2.symm)) ?_
  ugrow [ds k (c • k'), dd (x := sp k) e.left, a.sp_size]

lemma cross :
    ‖dir (sp k) - dir (sp k')‖^2 ≲[subp] bil m⁻¹ k k' := by
  let c : Hy ℝ := rate m k / rate m k'
  have cp : Ev (0 < c) ∧ c ≐[subp] 1 := by unfold c; ugrow [a.positive, b'.positive]
  let l : Hy (V 4) := k - c • k'
  have e : Ev ((m⁻¹ *ᵥ l) 0 = 0 ∧
      bil m (m⁻¹ *ᵥ l) (m⁻¹ *ᵥ l) = -(2*c) * bil m⁻¹ k k') := by
    filter_upwards [a.good,b'.good,a.field_ok.sliced] with _ h g s
    constructor
    · rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [show c = (m⁻¹ *ᵥ k) 0 / (m⁻¹ *ᵥ k') 0 by unfold c rate; rw [neg_div_neg_eq]]
      rw [div_mul_cancel₀ _ g.neg.ne, sub_self]
    · rw [s.bil_raise_left]
      change bil m⁻¹ _ _ = _
      rw [bil_sub_left, bil_sub_right, bil_smul_right, h.null, bil_smul_left, bil_sub_right,
        bil_smul_right, g.null, bil_comm s.isSymm.inv k' k]
      ring
  ugrow [cp,e,a.field_ok.coercive (m⁻¹ *ᵥ l),a.field_ok.raise l,a.direction b' cp.1,mac_subp]

lemma by_test {A : Hy ℝ}
    (h : ∀ v : Hy (V 4), ‖v‖ ≲[poly] 1 → Ev (k' ⬝ᵥ v = 0) →
      k ⬝ᵥ v ≲[poly] A) :
    ∃ c : Hy ℝ, Ev (0 < c) ∧ c ≐[poly] 1 ∧ ‖k - c • k'‖ ≲[poly] A := by
  let c : Hy ℝ := rate m k / rate m k'
  refine ⟨c, by unfold c; ugrow [a.positive,b'.positive],
    by unfold c; ugrow [a.positive,b'.positive,subp_poly], ?_⟩
  let l : Hy (V 4) := k - c • k'
  let w : Hy (V 4) := (m⁻¹) 0
  have wj : ‖w‖ ≲[mac] 1 := by
    ugrow [a.field_ok.sizes, show Ev (‖w‖ ≤ ‖m⁻¹‖) from
      .of_forall (norm_le_pi_norm (show Fin 4 → V 4 from (m⁻¹ : Mat 4 4)) 0)]
  let v : Hy (V 4) :=
    dir l + ((k' ⬝ᵥ dir l)/rate m k') • w
  by_cases hl : Ev (l = 0)
  · vgrow [hl]
  have e : Ev (k' ⬝ᵥ v = 0 ∧ k ⬝ᵥ v = rad l) := by
    filter_upwards [b'.positive.1] with _ hp
    have d (k : V 4) : k ⬝ᵥ w = -rate m k := by rw [dotProduct_comm]; simp only [rate, neg_neg]; rfl
    constructor
    · rw [dotProduct_add, dotProduct_smul, d, smul_eq_mul, mul_neg, div_mul_cancel₀ _ hp.ne',
        add_neg_cancel]
    · calc
        _ = l ⬝ᵥ dir l := by
          rw [dotProduct_add, dotProduct_smul, d, sub_dotProduct, smul_dotProduct,
            smul_eq_mul, smul_eq_mul]
          unfold c; ring
        _ = _ := by
          by_cases hh : l = 0
          · simp [hh]
          rw (occs := .pos [1]) [←rad_smul_dir l]
          rw [smul_dotProduct, rad_eq_one.mp (rad_dir hh), smul_eq_mul, mul_one]
  have hv : ‖v‖ ≲[poly] 1 := by
    unfold v
    vgrow [(ev_not.mpr hl).mono rad_dir, radius_tick (dir l), dp k' (dir l),
      b'.positive,b'.size,wj,mac_subp,subp_poly]
  ugrow [radius_tick l, e, h v hv e.left]

end Arrow
end Arrows

/-! ## Scene and seats -/

variable [Zoom] [Depth] [Bench]

class Scene where
  kit : Hy Kit
  good : Spot kit

export Scene (kit good)

variable [Scene]

abbrev site : Hy (Lift → V 4) := fun i => (kit.vertex i).x
abbrev gph : Hy Met := met kit.g
abbrev fph : Hy Met := met kit.f
abbrev R : Hy (Lift → V 4 → ℝ) := age kit
abbrev d : Hy (Lift → V 4 → ℝ) := thin kit
abbrev σ : Hy (Lift → Half → V 4 → ℝ) := label kit
abbrev ν : Hy (Lift → Half → V 4 → V 3) := sky kit
abbrev κ : Hy (Lift → Half → V 4 → V 4) := reed kit
abbrev birth : Hy (Lift → Half → V 4 → V 4) := fun i h x =>
  (chart kit i).birth (σ i h x)
abbrev launch : Hy (Lift → Half → V 4 → V 3) := fun i h x =>
  (chart kit i).aim (σ i h x) (ν i h x)
abbrev arrived : Hy (Lift → Half → V 4 → V 3) := fun i h x =>
  Flight.mom fph (birth i h x) (launch i h x) (x 0)

/-- Seat in the chart with room to spare. -/
structure Seat (i : Hy Lift) (x : Hy (V 4)) : Prop extends Sight kit i x where
  room : ∃ t : ℝ, 1 ≤ t ∧ t < 4 ∧ Ev (Screen t kit i x)

structure Strike (i : Hy Lift) (h : Hy Half) (x : Hy (V 4)) : Prop extends Seat i x where
  cone : Ev (Dome.Cone kit i h x)

-- Most Seat lemmas use the same context; keep the full set of hypotheses.

set_option linter.unusedSectionVars false

variable [Early] [Slow] [Brief] [Deep]
variable {i j : Hy Lift} {x y : Hy (V 4)} {h k : Hy Half}

lemma venue : Venue kit := good.venue

lemma window (h : Ev (Window kit i x)) : Seat i x :=
  ⟨venue.sight h,_,by norm_num,by norm_num,h⟩

lemma temp (hx : Ev (x ≠ 0)) : Temper (gph x) :=
  let ⟨_,s,e⟩ := good.fair.range
  ⟨_,s, (e.and hx).mono fun ⟨⟨hc,hs,h⟩,hx⟩ => ⟨h _ hx,hc,hs⟩⟩

lemma seat_of {t : ℝ} (ht : 1 ≤ t) (ht' : t < 4) (h : Ev (Screen t kit i x)) : Seat i x :=
  ⟨venue.sight h,_,ht,ht',h⟩

namespace Seat

variable (s : Seat i x)
include s

lemma loc :
    ‖x - site i‖ ≲[subp] R i x * rad x := by
  ugrow [s.ticks,s.displacement_age]

lemma Lpos : Ev (0 < (kit.vertex i).L) := venue.lift_length s.has
lemma spos : Ev (0 < rad (site i)) := (good.length_tick s.has).1.right

lemma strike (thin : d i x ≺ R i x) : ∃ h, Strike i h x :=
  let ⟨_,e⟩ := cone_exists r_pos thin
  ⟨_,s,e⟩

lemma agree : Ev (fph x = gph x) := by
  filter_upwards [s.here.agree,s.right] with _ h e
  rw [e] at h
  unfold fph gph met
  rw [h]

variable (hy : ‖y-x‖ ≺[subp] rad x)
include hy

lemma shift : Seat i y := by
  obtain ⟨a,ha,ha',v⟩ := s.room
  obtain ⟨b,ab,b4⟩ := exists_between ha'
  exact seat_of (ha.trans ab.le) b4 (s.margin ha ab b4.le v hy)

lemma sizes :
    R i y - R i x ≲[subp] ‖y-x‖/rad x ∧ d i y - d i x ≲[subp] ‖y-x‖/rad x :=
  let ⟨_,ha,ha',v⟩ := s.room
  s.size_diff ha ha' v hy

lemma z_diff : ‖back kit i y - back kit i x‖ ≲[subp] ‖y-x‖/rad x :=
  let ⟨_,ha,ha',v⟩ := s.room
  s.lip ha ha' v hy

lemma label_diff (h : Hy Half) : σ i h y - σ i h x ≲[subp] ‖y-x‖/rad x := by
  ugrow [s_diff h (back kit i x) (back kit i y), s.z_diff hy]

end Seat

namespace Strike

variable (s : Strike i h x)
include s

lemma label_size : σ i h x ≲ d i x := by ugrow [Pulse.cone_sizes r_pos s.cone]
lemma sky_size : Ev (rad (ν i h x) = 1) := s.cone.mono Pulse.OnCone.unit

lemma sees : Ev (Bench.sees kit i h (back kit i x) x) :=
  s.has.and (s.mem.and (s.cone.and s.right))

lemma path : Ribbon.Ray kit i h (back kit i x) x (birth i h x) (launch i h x) :=
  good.ribbon.ray s.sees

lemma sky_diff (hy : ‖y-x‖ ≺[subp] rad x) (t : Strike i h y) :
    ‖ν i h y - ν i h x‖ ≲[subp] ‖y-x‖ / (R i x * rad x) := by
  ugrow [cone_bearing r_pos s.cone t.cone,s.z_diff hy]

lemma local_strike (thin : d i x ≺ R i x) (hy : ‖y-x‖ ≺[subp] R i x * rad x) :
    Strike i h y := by
  have hy' : ‖y-x‖ ≺[subp] rad x := by ugrow [hy,s.ticks]
  exact ⟨s.shift hy', cone_near r_pos thin s.cone (by ugrow [s.z_diff hy',hy,s.ticks])⟩

lemma reach : Ev (Reach fph (birth i h x) (launch i h x) (x 0)) :=
  s.path.arc.reach

lemma hit : Ev (pos fph (birth i h x) (launch i h x) (x 0) = x) :=
  s.path.hit

lemma arrived_ne : Ev (arrived i h x ≠ 0) :=
  s.reach.mono fun e => e.reverse.nonzero

lemma reverse : Arc fph x (arrived i h x) (birth i h x 0) :=
  s.path.arc.reverse.congr s.hit (.of_forall rfl) (.of_forall rfl)

lemma reverse_hit : Ev (pos fph x (arrived i h x) (birth i h x 0) = birth i h x) := by
  filter_upwards [s.reach,s.hit] with _ t e
  simpa only [e] using t.pos_back

lemma aligns : Ev (∃ c : ℝ, 0 < c ∧ κ i h x = c • wav (gph x) (arrived i h x)) := by
  let J : Hy (Mat 4 4) := jacmat (chart kit i).ψ (back kit i x)
  have pull : Ev (∃ c : ℝ, 0 < c ∧ Jᵀ *ᵥ wav (gph x) (arrived i h x) =
      c • tx 1 (-ν i h x)) := by
    filter_upwards [s.path.pull,s.hit,s.agree] with _ e p g
    unfold terminal at e
    unfold fph at g
    rw [p,g] at e
    exact e
  filter_upwards [s.rad_pos,pull,s.here.jdet,s.reed_eq s.cone] with _ h ⟨c,hc,e⟩ hj r
  have jd : Jᵀ.det ≠ 0 := by rwa [det_transpose]
  refine ⟨rad x * c⁻¹, mul_pos h (inv_pos.mpr hc), ?_⟩
  unfold κ
  rw [r, transpose_nonsing_inv, mul_smul, ← inv_mulVec_mulVec₀ jd
    (wav (gph x) _), e, mulVec_smul, inv_smul_smul₀ hc.ne']

lemma arrow : Arrow (gph x) (κ i h x) where
  field_ok := temp s.ne
  good := by
    filter_upwards [s.aligns,(temp s.ne).sliced,s.arrived_ne] with _ ⟨c,hc,e⟩ g h
    rw [e]
    exact (wav_spec g h).smul hc
  size := s.reed_unit s.Lpos s.cone

lemma direction : Ev (dir (arrived i h x) = dir (sp (κ i h x))) := by
  filter_upwards [s.aligns] with _ ⟨c,hc,e⟩
  rw [e, sp_smul, sp_wav,dir_smul hc]

lemma duration :
    x 0 - birth i h x 0 ≐[subp] R i x * rad x := by
  let w : Hy ℝ := Pulse.ρ (back kit i x)
  ugrow [s.path.size,Pulse.cone_sizes r_pos s.cone,s.ticks,mac_subp,
    show Ev (min 1 w = 1 ∧ 1 ≤ w ∨ min 1 w = w) from
      .of_forall (Or.imp (fun h => ⟨min_eq_left h,h⟩) min_eq_right (le_total ..))]

lemma time_sign : Ev (0 < h.sign * (x 0 - birth i h x 0)) := s.path.gap

lemma emit (tiny : d i x ≺[mac] 1) :
    rad (birth i h x) ≐[mac] rad (site i) ∧
    ‖birth i h x-site i‖ ≲[mac] d i x * rad (site i) := by
  have b := (good.ribbon.site s.has).birth (t := σ i h x)
    (by ugrow [s.label_size,tiny,δ_tick])
  refine ⟨b.1,?_⟩
  ugrow [b.2.1,s.label_size]

lemma reverse_radius : Ev (radius fph x (arrived i h x) (birth i h x 0) =
    rad (birth i h x)) := s.reverse_hit.mono (congrArg rad)

end Strike

/-! ## Quantitative chords -/

section
omit [Zoom] [Depth] [Bench] [Scene] [Early] [Slow] [Brief] [Deep]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {β : Budget} {A s : Hy ℝ}
  {f : Hy (V 4 → E)}

lemma solo_der (h : Solo β A s f x) (hs : Ev (s ≠ 0)) :
    Solo β (A / s) s (fderiv ℝ f) x := by
  have g := (AllJetAt.fderiv h).const_smul (.refl s⁻¹)
  apply (g.mono (by ugrow [])).congr
  exact hs.mono fun hs => .of_forall fun _ => by
    dsimp only
    rw [fderiv_comp_smul (f := fun p => f (x+p)), fderiv_comp_add_left, inv_smul_smul₀ hs]

structure HaloJet (β : Budget) (A s : Hy ℝ) (f : Hy (V 4 → E)) (x : Hy (V 4)) : Prop where
  pos : Ev (s ≠ 0)
  solo {y : Hy (V 4)} : ‖y-x‖ ≺[β] s → Solo β A s f y

namespace HaloJet

variable (hj : HaloJet β A s f x)
include hj

lemma diff (hy : ‖y-x‖ ≺[β] s) :
    Ev (DifferentiableAt ℝ f y) :=
  ((hj.solo hy).cd hj.pos 1).mono fun hj => hj.differentiableAt (by simp)

lemma der : HaloJet β (A / s) s (fderiv ℝ f) x :=
  ⟨hj.pos, fun hy => solo_der (hj.solo hy) hj.pos⟩

lemma lip (hy : ‖y-x‖ ≺[β] s) : ‖f y-f x‖ ≲[β] (A/s)*‖y-x‖ := by
  apply ball_bound
  intro z hz
  have hz : ‖z-x‖ ≺[β] s := by ugrow [hz,hy]
  exact ⟨hj.diff hz, (hj.der.solo hz).val⟩

lemma chord {z : Hy (V 4)} (hy : ‖y-x‖ ≺[β] s) (hz : ‖z-x‖ ≺[β] s) :
    ‖f z-f y-fderiv ℝ f x (z-y)‖ ≲[β]
      ((A/s/s)*(‖y-x‖+‖z-x‖))*‖z-y‖ := by
  have eq : Ev (‖f z-f y-fderiv ℝ f x (z-y)‖ =
      ‖(f z-fderiv ℝ f x z)-(f y-fderiv ℝ f x y)‖) :=
    .of_forall (by intro; rw [map_sub]; congr 1; abel)
  refine Budget.Bound.trans (.of_ev_eq eq)
    (ball_bound (f := fun w => f w - fderiv ℝ f x w) ?_)
  intro w hw
  have e : ‖w-x‖ ≺[β] s := by ugrow [hw,hy,hz,tri w y x,tri z x y]
  have d := hj.diff e
  refine ⟨d.mono fun df => df.sub (fderiv ℝ f x).differentiableAt, ?_⟩
  refine Budget.Bound.trans (.of_ev_eq ?_)
    ((hj.der.lip e).trans (by ugrow [hw,tri z x y,tri w y x]))
  exact d.mono fun df => by rw [fderiv_fun_sub df (fderiv ℝ f x).differentiableAt,
    ContinuousLinearMap.fderiv]

end HaloJet
end

lemma Seat.reloc (s : Seat i x) (hy : ‖y-x‖ ≺[subp] R i x * rad x) :
    rad y ≐[subp] rad x ∧ R i y ≐[subp] R i x := by
  have hy' : ‖y-x‖ ≺[subp] rad x := by ugrow [hy,s.ticks]
  ugrow [radius_near hy',s.sizes hy',hy,s.ticks]

namespace Strike

variable (s : Strike i h x)
include s

lemma dot (v : Hy (V 4)) :
    Ev (fderiv ℝ (σ i h) x v = κ i h x ⬝ᵥ v / rad x) := by
  filter_upwards [s.rad_pos] with _ e
  rw [fderiv_apply_eq_sum_pd, eq_div_iff e.ne', Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro _ _
  unfold σ κ reed
  rw [rpd, smul_eq_mul, smul_eq_mul]
  ring

variable (th : d i x ≺ R i x)
include th

lemma halo : HaloJet subp (R i x) (R i x * rad x) (σ i h) x where
  pos := by ugrow [s.ticks]
  solo hy :=
    let t := s.local_strike th hy
    solo_mono ((t.solo_label t.cone).narrow (by ugrow [t.ticks])
      (by ugrow [s.reloc hy])) (by ugrow [s.reloc hy])

lemma reed_change (hy : ‖y-x‖ ≺[subp] R i x * rad x) :
    ‖κ i h y-κ i h x‖ ≲[subp] (1/(R i x * rad x))*‖y-x‖ := by
  refine HaloJet.lip (A := 1) (s := R i x * rad x) ?_ hy
  refine ⟨by ugrow [s.ticks], ?_⟩
  intro z hz
  have t := s.local_strike th hz
  exact (t.solo_reed t.cone).narrow (by ugrow [t.ticks]) (by ugrow [s.reloc hz])

lemma chord {z : Hy (V 4)} (hy : ‖y-x‖ ≺[subp] R i x * rad x)
    (hz : ‖z-x‖ ≺[subp] R i x * rad x) :
    σ i h z-σ i h y-κ i h x ⬝ᵥ (z-y) / rad x ≲[subp]
      (‖y-x‖+‖z-x‖)*‖z-y‖ / (R i x * rad x^2) := by
  refine Budget.Bound.trans (.of_ev_eq
    ((s.dot (z-y)).mono fun e => congrArg (_ - ·) e.symm)) ?_
  ugrow [(s.halo th).chord hy hz]

lemma step (v : Hy (V 4)) (e : Hy ℝ) (hv : e * ‖v‖ ≺[subp] R i x) :
    σ i h (x + (rad x * e) • v)-σ i h x-e*(κ i h x ⬝ᵥ v)
      ≲[subp] (e*‖v‖)^2/R i x := by
  have h := s.chord th (y := x) (z := x + (rad x * e) • v)
    (by simp only [sub_self,norm_zero]; ugrow [s.ticks])
    (by simp only [add_sub_cancel_left]; vgrow [hv,s.ticks])
  simp only [add_sub_cancel_left, sub_self, norm_zero, dotProduct_smul, smul_eq_mul, norm_smul] at h
  refine Budget.Bound.trans (.of_ev_eq ?_) (h.trans (by ugrow [s.ticks]))
  filter_upwards [s.rad_pos] with _ g
  rw [mul_assoc, mul_div_cancel_left₀ _ g.ne']

end Strike

/-! ## Turning at a cone intersection

Reverse one ray from the shared endpoint to its emission event, and turn it
to use the arrival momentum direction of the other ray, when the angle is
small. We get an actual ray from the other emission event passing near the
first emission event. This ray stays below the ceiling needed for the weak
clearance tests. -/

abbrev foot : Hy (Lift → Half → V 4 → ℝ → V 4) :=
  fun i h x => pos fph (birth i h x) (launch i h x)

lemma ceiling : Ev (roof < kit.mid) ∧ kit.mid - roof ≐[mac] 1 := by
  have e : Ev (kit.mid - roof = (cap0-cap)/12) := by
    filter_upwards [good.cap_eq,good.cap0_eq] with _ h k
    unfold Kit.mid roof
    rw [h,k]; ring
  ugrow [gap_tick,e]

lemma under {u v : Hy (V 4)} (hu : Ev (u ∈ work roof))
    (hv : ‖v-u‖ ≺[poly] rad u) :
    Ev (v ∈ work kit.mid) := by
  have hr : Ev (0 < rad u) := hu.mono fun h => rad_pos_iff.mpr h.1
  have vp : Ev (0 < rad v) := by ugrow [radius_diff u v,hv,hr]
  have e : Ev (lat v-lat u ≤ kit.mid-roof) := by
    ugrow [lat_diff (y := v) hr,hr,ceiling,hv,mac_subp,subp_poly]
  filter_upwards [hu,vp,e] with _ hu vp e
  refine ⟨rad_pos_iff.mp vp,?_⟩
  change lat v ≤ kit.mid
  linarith only [e,show lat u ≤ roof from hu.2]

namespace Strike

variable (s : Strike i h x)
include s

lemma under_forward :
    Ev (Through fph (work kit.mid) (birth i h x 0) (sp (birth i h x), launch i h x) (x 0)) := by
  filter_upwards [s.path.roof,ceiling.1] with _ r h
  exact r.2.mono fun _ u => ⟨u.1,u.2.trans h.le⟩

lemma under_reverse :
    Ev (Through fph (work roof) (x 0) (sp x, arrived i h x) (birth i h x 0)) := by
  filter_upwards [s.path.roof,s.hit] with _ r e
  have := r.2.rev
  rw [← phase_eq,e] at this
  exact this

lemma turns_under {p : Hy (V 3)} {e : Hy ℝ}
    (he : e ≺[poly] 1) (hp : Ev (p ≠ 0)) (ha : ‖dir p-dir (arrived i h x)‖ ≲[poly] e) :
    Ev (Through fph (work kit.mid) (x 0) (sp x,p) (birth i h x 0)) := by
  have arc := s.reverse.mono subp_poly
  have seg : Ev (∀ q ∈ uIcc (x 0) (birth i h x 0), pos fph x p q ∈ work kit.mid) := by
    refine ev_forall.mpr fun q => ev_imp.mpr fun hq => ?_
    have u := arc.sub hq
    apply under (u := pos fph x (arrived i h x) q)
    · exact (s.under_reverse.and hq).mono fun ⟨h,k⟩ => h.mem _ k
    · have b := (u.turn he hp ha).2.1
      have p := u.end_pos
      unfold radius at b p
      ugrow [b,he,p]
  exact (seg.and (arc.turn he hp ha).1).mono fun ⟨h,k⟩ => ⟨k.lives,h⟩

lemma follow (t : Strike j k x) {e : Hy ℝ} (he : e ≺[poly] 1)
    (ha : ‖dir (sp (κ i h x))-dir (sp (κ j k x))‖ ≲[poly] e) :
    Ev (Through fph (work kit.mid) (birth i h x 0) (sp (birth i h x), launch i h x)
      (birth j k x 0)) ∧
    ‖foot i h x (birth j k x 0)-birth j k x‖ ≲[poly]
      e * R j x * rad (birth j k x) := by
  let q : Hy ℝ := birth j k x 0
  let p : Hy (V 3) := arrived i h x
  have ha' : ‖dir p-dir (arrived j k x)‖ ≲[poly] e :=
    Budget.Bound.trans (.of_ev_eq ((s.direction.and t.direction).mono fun ⟨e,f⟩ =>
      congrArg₂ (fun x y => ‖x-y‖) e f)) ha
  have cp := t.turns_under he s.arrived_ne ha'
  constructor
  · filter_upwards [cp,s.under_forward,s.hit] with _ cp fw hit
    apply fw.trans
    rw [← phase_eq,hit]
    exact cp
  have turn := (t.reverse.mono subp_poly).turn he s.arrived_ne ha'
  have eq : Ev (foot i h x q = pos fph x p q) := by
    filter_upwards [s.reach,s.hit,turn.1] with _ fw hit rv
    have e2 := fw.trans (by rw [hit]; exact rv)
    have e3 := fw.pos_go e2
    rw [hit] at e3
    exact e3.symm
  refine Budget.Bound.trans (.of_ev_eq ((eq.and t.reverse_hit).mono fun ⟨e,f⟩ =>
    congrArg₂ (fun x y => ‖x-y‖) e f.symm)) ?_
  by_cases u : 1 ≲[poly] R j x
  · ugrow [turn.2.1,t.reverse_radius,u]
  · have tiny : R j x ≺[poly] 1 := u
    have br := (t.emit (by ugrow [t.ticks,tiny,mac_subp,subp_poly])).1
    have sx : rad (site j) ≐[poly] rad x := by
      apply Hop.change_rad
      ugrow [t.loc,subp_poly,t.ticks,swapn x (site j),tiny]
    ugrow [turn.2.2, t.duration, rev (x 0) (birth j k x 0), br,sx,mac_subp,subp_poly]

end Strike

/-! ## Non-adjacent pairs -/

lemma adj_swap (h : Ev (Adj kit i j)) : Ev (Adj kit j i) := by
  filter_upwards [h] with _ h
  obtain ⟨e,a,c,n,x,hx,p,q,r,k⟩ := h
  have r : Reach gph x p q := r
  refine ⟨e,c,a,n.symm,_,k,_,_,r.reverse,?_⟩
  simpa only [show met kit.g = gph from rfl,r.pos_back] using hx

lemma off_swap (h : Ev (Off kit i j)) : Ev (Off kit j i) := by
  unfold Off at *
  exact (h.mono fun h => h.1.symm).and (ev_not.mpr (mt adj_swap (ev_not.mp h.right)))

lemma too_close (s : Strike i h x) (t : Seat j x) (ts : d i x ≺[poly] 1)
    (no : Ev (Off kit i j)) {q : Hy ℝ}
    (seg : Ev (Segment kit.mid fph h (birth i h x) (launch i h x) q))
    (hit : ‖foot i h x q-site j‖ ≺[poly] rad (site j)) : False := by
  have n : Ev (i ≠ j) := no.mono And.left
  cases wk : weak
  · have e := s.emit (by ugrow [ts,mac_subp,subp_poly])
    have a : Ev (Around (Kit.clearance b) (site i) (birth i h x)) := by
      unfold Around
      ugrow [e,s.spos,ts,mac_subp,subp_poly,clear_tick]
    have c : Ev (Around (Kit.clearance b) (site j) (foot i h x q)) := by
      unfold Around
      ugrow [hit,t.spos,clear_tick]
    refine ev_not.mp (no.mono And.right) ?_
    filter_upwards [s.has,t.has,n,seg,a,c,good.fake_eq wk] with _ hi hj n seg a c eq
    refine ⟨wk,hi,hj,n,_,a,launch i h x,q,?_⟩
    rw [←eq]
    exact ⟨seg.2.mono fun _ y => y.1,c⟩
  · have c : Ev (Around budget⁻¹ (site j) (foot i h x q)) := by
      unfold Around
      ugrow [hit,t.spos,budget_tick,mac_subp,subp_poly]
    refine ev_not.mp ?_ c
    filter_upwards [good.ribbon.shared wk,good.weakTests wk,n,s.sees,t.has,t.mem,t.right,seg]
      with _ share weak n see tj tm tr seg
    exact (weak.clear _ _ _ _ (share _ _ _ _ see j n tj ⟨_,tm,tr⟩) q seg).2 j tj n

lemma off_radius (s : Seat i x) (t : Seat j x)
    (ts : d i x ≺[poly] 1) (no : Ev (Off kit i j)) :
    R j x ≐[poly] 1 := by
  refine ⟨by ugrow [t.ticks,subp_poly], ?_⟩
  by_contra u
  have u : R j x ≺[poly] 1 := u
  have g := venue.repel_age s.screen t.screen (no.mono And.left)
  obtain ⟨h,w⟩ := s.strike (by ugrow [g,ts,u])
  apply too_close w t ts no (q := x 0) ((w.time_sign.mono le_of_lt).and w.under_forward)
  have e : Ev (‖foot i h x (x 0)-site j‖ = ‖x-site j‖) :=
    w.hit.mono (congrArg (‖·-site j‖))
  ugrow [e,t.loc,radius_diff (site j) x,t.ticks,u,subp_poly]

lemma sign_order {h k : Half} {x y z : ℝ}
    (a : 0 < h.sign * (z-x)) (b : 0 < k.sign * (z-y)) :
    0 ≤ h.sign * (y-x) ∨ 0 ≤ k.sign * (x-y) := by
  by_cases c : 0 ≤ h.sign * (y-x)
  · exact .inl c
  right
  cases h <;> cases k <;> unfold Half.sign at * <;> linarith only [a,b,c]

namespace Strike

variable (s : Strike i h x) (t : Strike j k x)
    (ts : d i x ≺[poly] 1) (tt : d j x ≺[poly] 1)
    (no : Ev (Off kit i j))
include s t ts tt no

lemma no_follow
    (hd : ‖dir (sp (κ i h x))-dir (sp (κ j k x))‖ ≺[poly] 1)
    (ht : Ev (0 ≤ h.sign * (birth j k x 0 - birth i h x 0))) :
    False := by
  have g := s.follow t hd (.refl _)
  apply too_close s t.toSeat ts no (ht.and g.left)
  have e := t.emit (by ugrow [tt,mac_subp,subp_poly])
  ugrow [tri (foot i h x (birth j k x 0)) (birth j k x) (site j),
    g.right,e,t.spos,t.ticks,hd,tt,mac_subp,subp_poly]

lemma transverse :
    bil (gph x)⁻¹ (κ i h x) (κ j k x) ≐[poly] 1 := by
  have g := bl (gph x)⁻¹ (κ i h x) (κ j k x)
  refine ⟨by ugrow [g,s.arrow.size,t.arrow.size,(temp s.ne).sizes,mac_subp,subp_poly], ?_⟩
  by_contra u
  have u : bil (gph x)⁻¹ (κ i h x) (κ j k x) ≺[poly] 1 := u
  have hd : ‖dir (sp (κ i h x))-dir (sp (κ j k x))‖ ≺[poly] 1 := by
    ugrow [s.arrow.cross t.arrow,u,subp_poly]
  rcases ev_or.mp ((s.time_sign.and t.time_sign).mono fun ⟨a,b⟩ => sign_order a b) with h|h'
  · exact s.no_follow t ts tt no hd h
  · exact t.no_follow s tt ts (off_swap no)
      (by ugrow [hd,swapn (dir (sp (κ i h x))) (dir (sp (κ j k x)))]) h'
end Strike

/-! ## Adjacent pairs: aiming chart -/

structure Link (i j : Hy Lift) : Prop where
  adj : Ev (Adj kit i j)

abbrev H : Hy (Lift → Lift → Half) := fun i j => (aim kit i j).half
abbrev N : Hy (Lift → Lift → V 3) := fun i j => (aim kit i j).sky

lemma sign_unit (h : Hy Half) : h.sign ≐ 1 := by
  ugrow [show Ev (|h.sign| = 1) from .of_forall (by intro; cases h <;> simp)]

lemma mac_poly : mac ≤ poly := mac_subp.trans subp_poly
lemma r_tiny : r ≺[poly] 1 := by tempo []

namespace Link

variable (l : Link i j)
include l

lemma strong : weak = false := (ev_const.mp (l.adj.mono fun h => h.1))

lemma has : Ev (kit.has i) := l.adj.mono fun h => h.2.1

lemma pos : Ev (0 < rad (site i)) := (good.length_tick l.has).1.right

lemma revlink : Link j i := ⟨adj_swap l.adj⟩

lemma shot : Ev (Hit kit i j (aim kit i j)) := by
  apply aim_hit
  filter_upwards [good.strongTests l.strong,l.adj] with _ h t using h.aim i j t.2

lemma close : ‖site j-site i‖ ≺[subp] rad (site i) := by
  have h : Ev (‖site j-site i‖ ≤ (budget*b) * rad (site i)) := l.shot.mono fun h => h.1
  ugrow [h,l.pos,budget_tick,b_tick,mac_subp]

lemma rad_eq : rad (site j) ≐ rad (site i) := (radius_near l.close).2

lemma time :
    Ev (0 < (H i j).sign * (site j 0 - site i 0)) ∧
    rad (site i) ≲[poly] site j 0 - site i 0 := by
  have h := l.shot.mono fun h => h.2.1
  ugrow [h,l.pos,clear_tick,sign_unit (H i j)]

lemma distant (s : Seat i x) (t : rad (site i) ≲[poly] x 0-site i 0) :
    R i x ≐[poly] 1 := by
  have k : rad x ≲[poly] ‖x-site i‖ := by
    ugrow [radius_diff (site i) x,t,c0 x (site i)]
  ugrow [k,s.loc,s.ticks,subp_poly]

/-- Reaching arbitrary times near the neighbor by short flights. -/
lemma launch_near {q a : Hy ℝ} {w : Hy (V 3)} (hw : Ev (rad w = 1))
    (hq : q-site j 0 ≺[poly] rad (site j)) (ha : a ≺[poly] 1) :
    ∃ y : Hy (V 4), Strike i (H i j) y ∧
      Ev (σ i (H i j) y = a ∧ ν i (H i j) y = w ∧ y 0 = q) := by
  have e : Ev (q-site i 0 = (q-site j 0)+(site j 0-site i 0)) :=
    .of_forall (sub_add_sub_cancel ..).symm
  have lag : rad (site i) ≲[poly] q-site i 0 := by
    ugrow [hq,e,l.rad_eq,l.time]
  obtain ⟨z,hz⟩ := ev_exists.mp ((good.ribbon.site l.has).localHit
    (h := H i j) (t := a) (q := q) hw
    (by ugrow [l.time,hq,e,l.rad_eq])
    (by tempoB [l.close,hq,l.rad_eq,e,c0 (site j) (site i)])
    (by ugrow [lag,ha,mac_poly,l.pos])
    (by ugrow [lag,r_tiny,mac_poly,l.pos]))
  have p := good.prism l.has
  have four : Ev ((1:ℝ) ≤ 4) := .of_forall (by intro; norm_num)
  have view := screen_ψ p l.has four hz.left
  have ez : Ev (back kit i ((chart kit i).ψ z) = z) := by
    filter_upwards [back_chart p,hz,in_Ω,four] with _ e hz o t using e (o _ _ _ t hz.1)
  refine ⟨_, ⟨seat_of le_rfl (by norm_num) view, ?_⟩, ?_⟩
  · filter_upwards [ez,hz] with _ e hz
    rw [Dome.Cone,e]
    exact hz.2.1
  · filter_upwards [ez,hz] with _ e hz
    rw [σ,ν,label,sky,e]
    exact hz.2.2

lemma mark :
    ∃ y : Hy (V 4), Strike i (H i j) y ∧
      R i y ≐[poly] 1 ∧ Ev (σ i (H i j) y = 0 ∧ ν i (H i j) y = N i j) ∧
      ‖y-site j‖ ≲[poly] r * rad (site j) := by
  obtain ⟨y,s,e⟩ := l.launch_near (q := site j 0) (a := 0) (w := N i j)
    (l.shot.mono fun h => h.2.2.1) (by ugrow [l.revlink.pos]) (by ugrow [])
  refine ⟨y,s,l.distant s.toSeat ?_,e.left.and e.right.left,?_⟩
  · have t : Ev (y 0-site i 0 = site j 0-site i 0) := e.mono fun e => by rw [e.2.2]
    ugrow [t,l.time]
  have si := good.ribbon.site l.has
  have near : Ev (‖y-site j‖ ≤ (r/Kit.clearance b)*rad (site j)) := by
    filter_upwards [s.hit,l.shot,si.start,si.aim,e,good.fake_eq l.strong]
      with _ hit t b0 a ⟨u,v,q⟩ st
    obtain ⟨c,hc,m⟩ := a _ t.2.2.1
    rw [q,birth,launch,u,v,b0,m,pos_smul hc,fph,st] at hit
    rw [←hit]
    exact t.2.2.2.2.2.2
  ugrow [near,clear_tick]

lemma near {A : Hy ℝ} (ra : r ≲[poly] A) (ta : A ≺[poly] 1)
    (hx : ‖x-site j‖ ≲[poly] A * rad (site j)) :
    Strike i (H i j) x ∧ d i x ≲[poly] A ∧
    ‖ν i (H i j) x - N i j‖ ≲[poly] A := by
  obtain ⟨y,s,ord,e,t⟩ := l.mark
  have d0 : d i y ≲ r := by
    ugrow [cone_d_any r_pos (H i j) (back kit i y), e.left]
  have thin : d i y ≺ R i y := by ugrow [ord,d0,r_tiny]
  have yj : rad (site j) ≐[poly] rad y := by
    ugrow [t,r_tiny,radius_diff (site j) y,l.revlink.pos]
  have xy : ‖x-y‖ ≲[poly] A * rad y := by ugrow [tri x (site j) y,yj,hx,t,ra]
  have tiny : ‖x-y‖ ≺[subp] rad y := by ugrow [xy,ta,s.ticks,subp_poly]
  have p := s.local_strike thin (y := x) (by ugrow [xy,ta,s.ticks,ord,subp_poly])
  refine ⟨p,by ugrow [s.sizes tiny,xy,d0,ra,subp_poly],?_⟩
  refine Budget.Bound.trans (.of_ev_eq (e.mono fun e =>
    congrArg (‖ν i (H i j) x - ·‖) e.2.symm)) ?_
  ugrow [s.sky_diff tiny p,xy,subp_poly,ord]

/-- At a common strike point the F time is bounded on one side by
the F time at the N emission, which is small. -/
lemma order (s : Strike i (H i j) x) (t : Strike j k x)
    (ts : d i x ≺[poly] 1) (tt : d j x ≺[poly] 1) :
    ∃ w : Hy ℝ, w ≲[poly] d j x ∧
      Ev (0 ≤ k.sign * (σ i (H i j) x-w)) := by
  let a : Hy (V 4) := birth i (H i j) x
  let y : Hy (V 4) := birth j k x
  have ya := s.emit (by ugrow [ts,mac_poly])
  have yy := t.emit (by ugrow [tt,mac_poly])
  obtain ⟨p,v,_⟩ := l.near (x := y) (by ugrow [t.ticks]) tt (by ugrow [yy,mac_poly])
  have dy : ‖y-site j‖ ≺[subp] rad (site j) := by
    ugrow [yy,t.spos,tt,mac_subp,subp_poly]
  have gap : ‖y-a‖ ≺[subp] rad a := by
    tempoB [tri y (site j) (site i),tri y (site i) a,ya,dy,ts,l.rad_eq,l.close]
  have ar : Ev (Around δ a y) := by
    unfold Around
    ugrow [gap,radius_tick a,δ_tick,mac_subp]
  refine ⟨σ i (H i j) y,by ugrow [v,p.label_size],?_⟩
  filter_upwards [good.ribbon.order,s.sees,t.sees,p.sees,ar] with _ o s t p ar
  exact o _ _ _ _ s _ _ _ t ar _ p

/-- If F and N directions at the intersection are close at scale e,
turning the reverse N flight puts the F ray near the N site again.
Retain the factor of R_N even for very short flights. -/
lemma sky (s : Strike i (H i j) x) (t : Strike j k x)
    (ts : d i x ≺[poly] 1)
    {e : Hy ℝ} (he : e ≺[poly] 1)
    (ha : ‖dir (sp (κ i (H i j) x))-dir (sp (κ j k x))‖ ≲[poly] e)
    (tt : d j x ≲[poly] e*R j x) :
    ‖ν i (H i j) x - N i j‖ ≲[poly] e*R j x := by
  let a : Hy (V 4) := birth j k x
  have u : ‖foot i (H i j) x (a 0)-a‖ ≲[poly] e*R j x*rad a :=
    (s.follow t he ha).2
  have ect : e*R j x ≺[poly] 1 := by ugrow [he,t.ticks,subp_poly]
  have ar := t.emit (by ugrow [ect,tt,mac_poly])
  obtain ⟨y,jump,lab⟩ := l.launch_near (q := a 0) (a := σ i (H i j) x) s.sky_size
    (by ugrow [c0 a (site j),ar,tt,ect,t.spos,mac_poly])
    (by ugrow [ts,s.label_size])
  have exact_ray : Ev (foot i (H i j) x (a 0) = y) := by
    filter_upwards [jump.hit,lab] with _ z ⟨c,b,q⟩
    rw [q,birth,launch,c,b] at z
    exact z
  have hy : ‖y-a‖ ≲[poly] e*R j x*rad a :=
    Budget.Bound.trans (.of_ev_eq (exact_ray.mono fun e =>
      congrArg (‖·-a‖) e.symm)) u
  have near := l.near (x := y) (by ugrow [tt,t.ticks]) ect
    (by ugrow [tri y a (site j),ar,hy,tt,mac_poly])
  exact Budget.Bound.trans (.of_ev_eq (lab.right.left.mono fun e =>
    congrArg (‖·-N i j‖) e.symm)) near.2.2

end Link

/-! ## Choosing the far vertex -/

structure FarPair (i j : Hy Lift) (x : Hy (V 4)) : Prop extends Link i j where
  far : Strike i (H i j) x
  nxt : Seat j x
  far_small : d i x ≺[poly] 1
  nxt_small : d j x ≺[poly] 1
  ordinary : R i x ≐[poly] 1

omit [Zoom] [Depth] [Bench] [Scene] [Early] [Slow] [Brief] [Deep] in
lemma half_time {h : Half} {x y z : ℝ} (a : 0 < h.sign * (y-x)) (b : |z-y| ≤ |z-x|) :
    0 < h.sign * (z-x) := by
  rw [abs_le] at b
  cases h
  · simp only [Half.sign_past] at a ⊢
    by_contra! t
    rw [abs_of_nonneg (by linarith only [t])] at b
    linarith only [a,b.2]
  · simp only [Half.sign_future] at a ⊢
    by_contra! t
    rw [abs_of_nonpos (by linarith only [t])] at b
    linarith only [a,b.1]

lemma Link.orientation (l : Link i j) (s : Seat i x) (t : Seat j x)
    (ts : d i x ≺[poly] 1) (tt : d j x ≺[poly] 1)
    (later : Ev (|x 0-site j 0| ≤ |x 0-site i 0|)) :
    FarPair i j x := by
  have gap : rad (site i) ≲[poly] x 0 - site i 0 := by
    have a : Ev (site j 0-site i 0 = (x 0-site i 0) - (x 0-site j 0)) :=
      .of_forall (by intro; ring)
    ugrow [l.time,later,a]
  have ord := l.distant s gap
  obtain ⟨h,p⟩ := s.strike (by ugrow [ts,ord])
  refine ⟨l,⟨s,?_⟩,t,ts,tt,ord⟩
  have g := (l.time.1.and later).mono fun e => half_time e.1 e.2
  have g' : Ev (0 < h.sign * (x 0-site i 0)) := by
    have a := p.emit (by ugrow [ts,mac_poly])
    have eq : Ev (x 0-site i 0 = x 0-birth i h x 0+(birth i h x 0-site i 0)) :=
      .of_forall (sub_add_sub_cancel ..).symm
    ugrow [a,p.time_sign,eq,c0 (birth i h x) (site i),gap,s.spos,mac_poly,ts]
  filter_upwards [g,g',p.cone] with _ a b c
  rwa [Pulse.time_unique (z := x-site i) a b.le]

lemma oriented (l : Link i j) (s : Seat i x) (t : Seat j x)
    (ts : d i x ≺[poly] 1) (tt : d j x ≺[poly] 1) :
    FarPair i j x ∨ FarPair j i x := by
  have w : Ev (|x 0-site j 0| ≤ |x 0-site i 0| ∨ |x 0-site i 0| ≤ |x 0-site j 0|) :=
    .of_forall (le_total ..)
  exact (ev_or.mp w).imp (l.orientation s t ts tt) (l.revlink.orientation t s tt ts)

/-! ## Angle estimate by two-sided displacement -/

abbrev D : Hy (Lift → Lift → V 4 → ℝ) := fun i j x => d i x + d j x
abbrev eveGap : Hy (Lift → Lift → V 4 → ℝ) := fun i j x => √(D i j x / R j x)

namespace FarPair

variable (p : FarPair i j x)
include p

lemma narrow_case (hr : R j x ≺[poly] 1) :
    d i x ≲[poly] R j x ∧ ‖ν i (H i j) x - N i j‖ ≲[poly] R j x := by
  refine (p.near (x := x) (by ugrow [p.nxt.ticks]) hr ?_).2
  ugrow [p.nxt.loc,radius_diff (site j) x,hr,subp_poly]

lemma compare : d i x ≲[poly] R j x := by
  by_cases hr : 1 ≲[poly] R j x
  · ugrow [p.far_small,hr]
  · exact (p.narrow_case hr).1

lemma cost :
    Ev (0 < eveGap i j x ∧ 0 < D i j x ∧ d i x ≤ D i j x ∧ d j x ≤ D i j x) ∧
    D i j x ≺[poly] 1 ∧ eveGap i j x ≲[poly] 1 ∧
    (eveGap i j x)^2 * R j x ≐ D i j x := by
  unfold eveGap D
  ugrow [p.far_small,p.nxt_small,p.compare,p.far.ticks,p.nxt.ticks]

lemma in_cone (he : eveGap i j x ≺[poly] 1) :
    ∃ k, Strike j k x :=
  p.nxt.strike (by ugrow [p.cost,he,p.nxt.ticks])

/-- Step tangentially to N at distance comparable to √(R_N D). Its own
label stays small O(D). Thus the F label has a one-sided bound; use sign
of the step to bound F's linear response. -/
lemma tangent (t : Strike j k x) (he : eveGap i j x ≺[poly] 1)
    (v : Hy (V 4)) (hv : ‖v‖ ≲[poly] 1) (zero : Ev (κ j k x ⬝ᵥ v = 0)) :
    κ i (H i j) x ⬝ᵥ v ≲[poly] eveGap i j x := by
  obtain ⟨s,ss,hs⟩ :
      ∃ s : Hy ℝ, s ≐ eveGap i j x * R j x ∧
        Ev (k.sign * (s * (κ i (H i j) x ⬝ᵥ v)) ≤ 0) := by
    let s : Hy ℝ := eveGap i j x * R j x
    by_cases h : Ev (k.sign * (s * (κ i (H i j) x ⬝ᵥ v)) ≤ 0)
    · exact ⟨s,.refl _,h⟩
    · exact ⟨-s,by unfold s; ugrow [], by ugrow [ev_not.mpr h]⟩
  have ym := t.ticks
  have xm := p.far.ticks
  have jtiny : d j x ≺ R j x := by ugrow [ym,p.cost,he]
  have itiny : d i x ≺ R i x := by ugrow [p.ordinary,p.far_small]
  have e : s * ‖v‖ ≺[poly] R j x := by ugrow [ss,ym,he,hv]
  have e2 : s * ‖v‖ ≺[poly] R i x := by ugrow [p.ordinary,e,ym,subp_poly]
  have jstep := t.step jtiny v s (by ugrow [e,subp_poly])
  have istep := p.far.step itiny v s (by ugrow [e2,subp_poly])
  let y : Hy (V 4) := x + (rad x * s) • v
  have dy : ‖y-x‖ ≺[poly] R j x * rad x := by
    simp only [y, add_sub_cancel_left]
    vgrow [e,ym]
  have oj := t.local_strike (y := y) jtiny (by ugrow [dy,subp_poly])
  have oi := p.far.local_strike (y := y) itiny (by ugrow [dy,p.ordinary,ym,subp_poly])
  have my := p.cost
  have jerr : (s*‖v‖)^2/R j x ≲[poly] D i j x := by ugrow [ss,my,hv]
  have ierr : (s*‖v‖)^2/R i x ≲[poly] D i j x := by ugrow [p.ordinary,ym,jerr,subp_poly]
  have js : σ j k y ≲[poly] D i j x := by
    ugrow [jstep,t.label_size,ym,zero,my,jerr,subp_poly]
  have jd : d j y ≲[poly] D i j x := by
    ugrow [js,cone_d_any r_pos k (back kit j y),ym,my]
  have id : d i y ≺[poly] 1 := by
    have dy' : ‖y-x‖ ≺[subp] rad x := by ugrow [dy,ym,subp_poly]
    ugrow [(p.far.sizes dy').2,p.far_small,dy,ym,subp_poly]
  obtain ⟨w,c,l⟩ := p.order oi oj id (by ugrow [jd,my])
  have err : σ i (H i j) y - σ i (H i j) x - s*(κ i (H i j) x ⬝ᵥ v)
      ≲[poly] D i j x := by
    ugrow [istep,ierr,subp_poly]
  have q : s*(κ i (H i j) x ⬝ᵥ v) ≲[poly] D i j x := by
    ugrow [err,p.far.label_size,xm,c,l,hs,jd,my,sign_unit k]
  ugrow [ss,q,my]

lemma reed_diff (hc : Ev (Dome.Cone kit j k x)) :
    ∃ c : Hy ℝ, Ev (0 < c) ∧ c ≐[poly] 1 ∧
      ‖κ i (H i j) x - c • κ j k x‖ ≲[poly] eveGap i j x := by
  have t : Strike j k x := ⟨p.nxt,hc⟩
  by_cases he : 1 ≲[poly] eveGap i j x
  · exact ⟨1,.of_forall zero_lt_one,by ugrow [],by
      vgrow [p.far.arrow.size,t.arrow.size,he,subp_poly]⟩
  · exact p.far.arrow.by_test t.arrow (p.tangent t he)

lemma aimed : angle kit i j x ^ 2 ≲[poly] R j x * D i j x := by
  have sky : ‖ν i (H i j) x - N i j‖ ≲[poly] eveGap i j x * R j x := by
    by_cases he : 1 ≲[poly] eveGap i j x
    · have hr : R j x ≺[poly] 1 := by ugrow [he,p.cost]
      ugrow [(p.narrow_case hr).2,he]
    · obtain ⟨k,t⟩ := p.in_cone he
      obtain ⟨_,cp,_,cg⟩ := p.reed_diff t.cone
      exact p.sky p.far t p.far_small he
        (by ugrow [p.far.arrow.direction t.arrow cp,cg,subp_poly])
        (by ugrow [p.cost,t.ticks])
  unfold angle
  ugrow [sky,radius_tick (ν i (H i j) x - N i j),p.cost]

end FarPair

/-! ## Pair contract -/

lemma FarPair.aligned (p : FarPair i j x) : AlignedPair kit i j x where
  adj := p.adj
  cone := p.far.cone
  ord := p.ordinary
  thin_age := p.compare
  sky := p.aimed
  error hj := by
    obtain ⟨c,_,hc,hd⟩ := p.reed_diff hj
    refine ⟨c,hc,?_⟩
    show _ ≲[poly] D i j x / R j x
    ugrow [p.cost, hd, p.nxt.ticks]

lemma across (e : Encounter kit i j x) (no : Ev (Off kit i j)) :
    Across kit i j x where
  left := off_radius (window e.right) (window e.left) e.thin_right (off_swap no)
  right := off_radius (window e.left) (window e.right) e.thin_left no
  cross hi hj := Strike.transverse ⟨window e.left,hi⟩ ⟨window e.right,hj⟩
    e.thin_left e.thin_right no

lemma align (e : Encounter kit i j x) (ha : Ev (Adj kit i j)) :
    AlignedPair kit i j x ∨ AlignedPair kit j i x :=
  (oriented ⟨ha⟩ (window e.left) (window e.right) e.thin_left e.thin_right).imp
    FarPair.aligned FarPair.aligned

omit [Zoom] [Depth] [Bench] [Scene] [Early] [Slow] [Brief] [Deep] in
theorem pairAPI : PairAPI where
  across hd _ _ _ e no :=
    letI : Scene := ⟨_,hd⟩
    across e no
  aligned hd _ _ _ e ha :=
    letI : Scene := ⟨_,hd⟩
    align e ha

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Rig.Shell.pairAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Shell
