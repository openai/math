module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Entry.GearingUpForEntryConstruction
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.MovingLoop.Playback
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Gap.RibbonSeparationPrinciple

/-!
# Excavating a canal

## Local geometry in meridional area coordinates; guide for lifting

Two ingredients:

* The band coordinate `surface` is a good chart locally, with
  longitudinal derivative costing the metric $g$. Its argument
  is **area** offset relative to center, not distance.
* On the centered path *before* any movement, lifting via the
  strand winding gives a good guide on the eigenplane. In particular
  longitude $u$ moves at speed comparable
  to $g$.

All this is at the single entry time.
-/

open OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative
open scoped OAI.Analysis.AsymptoticField.StandardScale OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set Filter
open scoped Topology

namespace HarmonicTransfer.FoldingLayer.Entry
open Analysis.AsymptoticField Meridian

namespace Dig

variable [Scale]

section
variable [Setting] [MovingLoop] [MovingLoop.Wind]

/-! ### Surface -/

def addr (p : Plane) := (now p.1, film.center p.1 + p.2)

def origin (x : 𝓡) : Plane := (x, -film.center x)

variable [Params] [Rich]

theorem center_lt (x) : ‖film.center x‖ < 1 := by trop [(jet_center x).norm]

theorem addr_lt {p} (hp : p ∈ banks) : ‖(addr p).2‖ < 1 := by
  change ‖film.center p.1 + p.2‖ < 1
  change ‖p.2‖ < 1 at hp
  trop [hp, center_lt p.1]

theorem origin_mem (x) : origin x ∈ banks := by simpa [origin, banks] using center_lt x

theorem addr_regular : Regular addr :=
  (regular_now.after RegularOn.id.fst).prod
    ((regular_center.after RegularOn.id.fst).add RegularOn.id.snd)

variable [MovingLoop.Room]

theorem addr_in {p} (hp : p ∈ banks) : addr p ∈ MovingLoop.areaTube := by
  change _ < ‖MovingLoop.r (now _)‖ ^ 2
  rw [radius_unit, one_pow]
  exact addr_lt hp

theorem reg_surface : RegularOn surface banks :=
  MovingLoop.reg_chartY.comp addr_regular.onSet (fun _ hp => addr_in hp)

theorem jet_surface {p} (hp : p ∈ banks) : JetBound (cap2 p.1) surface p 1 := by
  have pair : PositiveOrderJetBound (cap2 p.1) (fun x => x) p (cap2 p.1) :=
    .refl _ ⟨by simp [cap1, costs], unit_zero⟩
  refine (MovingLoop.Sheet.jet_chartY (addr_in hp)).comp (f := addr) ?_
  unfold MovingLoop.Sheet.areaCap
  rw [show ‖MovingLoop.r (addr p).1‖ = 1 from radius_unit _, one_pow]
  have j : JetBound _ _ p 1 := ((jet_center _).comp pair.fst).mono (by trop [])
  exact ((PositiveOrderJetBound.const _ unit_zero).prod pair.fst).prod (j.map.add pair.snd cost_add)

omit [Rich] in
theorem surface_origin (x) : surface (origin x) = pre x := by
  simp only [surface, origin, add_neg_cancel]
  exact MovingLoop.Sheet.chartY_zero _

theorem period_surface {p} (hp : p ∈ banks) {k} (hk : k ∈ cInt) :
    surface (p + (k, 0)) = surface p := by
  have r : Regular (fun t => surface (t, p.2)) :=
    reg_surface.comp (RegularOn.id.prod (.const _)) (fun _ _ => hp)
  have h : Function.Periodic (fun t => surface (t, p.2)) 1 := by
    intro t
    simp only [surface, period_center (one_mem _) t]
    simpa only [here, Prod.mk_add_mk, add_zero] using
      MovingLoop.period_chartY (now t, film.center t + p.2)
  rcases p with ⟨x, y⟩
  rw [Prod.mk_add_mk, add_zero]
  exact periodic_cInt_one r.ni h hk x

theorem jac_surface {p} (hp : p ∈ banks) :
    (surface p).1 * Meridian.jac surface p = -gg p.1 := by
  have v := addr_in hp
  have h := MovingLoop.reg_chartY.regAt (MovingLoop.areaTube_open.mem_nhds v)
  let c (a : 𝓡) := dirDerivWithin univ a film.center p.1
  have base (a b) : HasRegularDerivAlongAt p (a, b) addr ((0, a), c a + b) :=
    ((HasRegularDerivAlongAt.const _).prod HasRegularDerivAlongAt.id.fst).prod
      ((regular_center.atPoint.cdat a |>.comp HasRegularDerivAlongAt.id.fst).add
        HasRegularDerivAlongAt.id.snd)
  let j : Plane × 𝓡 := ((0, 1), 0)
  let k : Plane × 𝓡 := (0, 1)
  have x : HasRegularDerivAlongAt p (1, 0) addr (j + c 1 • k) := (base 1 0).of_eq (by simp [j, k])
  have y : HasRegularDerivAlongAt p (0, 1) addr k :=
    (base 0 1).of_eq (by simp [k, c, dirDerivWithin_univ])
  change _ * Meridian.jac (fun p => MovingLoop.chartY (addr p)) p = _
  rw [Meridian.jac, ← dirDerivWithin_univ, ← dirDerivWithin_univ,
    ((h.cdat _).comp x).eqn, ((h.cdat _).comp y).eqn]
  rw [dirDerivWithin_univ, map_add, map_smul, ← dirDerivWithin_univ, ← dirDerivWithin_univ,
    wedge_add_left, wedge_smul_left,
    wedge_self, mul_zero, add_zero, wedge_comm, mul_neg]
  exact congrArg Neg.neg (MovingLoop.det_chartY v)

/-! ### Local chord -/

theorem chord {p q : Plane} (hq : q ∈ banks) (h : ‖q.1 - p.1‖ < reach p.1) :
    ‖surface q - surface p‖ =
      max (‖gg p.1‖ * ‖q.1 - p.1‖) ‖MovingLoop.height (addr q) - MovingLoop.height (addr p)‖ :=
  Gap.local_chord h _ ((MovingLoop.height_mem (addr_in hq)).trans_eq (radius_unit _))

theorem chord_vert (x) {a b} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ‖surface (x, a) - surface (x, b)‖ = ‖a - b‖ := by
  rw [chord ha (by simpa using reach_pos x)]
  simpa [addr, radius_unit] using MovingLoop.Sheet.height_distance
    (addr_in (p := (x, a)) ha) (addr_in (p := (x, b)) hb)

theorem surface_inj {p q} (hp : p ∈ banks) (hq : q ∈ banks) (h : ‖q.1 - p.1‖ < reach p.1)
    (e : surface p = surface q) : p = q := by
  have f := (le_max_left ..).trans_eq (chord hq h).symm
  rw [e, sub_self, norm_zero] at f
  have ex : q.1 = p.1 := sub_eq_zero.mp (norm_eq_zero.mp (by trop [f, g_low p.1]))
  rcases p with ⟨x, a⟩
  rcases q with ⟨_, b⟩
  cases ex
  congr 1
  simpa [e, sub_eq_zero] using (chord_vert x (a := a) (b := b) hp hq).symm

theorem near_pre {p} (hp : p ∈ banks) : ‖surface p - pre p.1‖ < 1 := by
  rcases p with ⟨x, y⟩
  change ‖surface (x, y) - pre x‖ < 1
  rw [← surface_origin, origin, chord_vert x (a := y) (b := -film.center x) hp (origin_mem x)]
  trop [center_lt x, show ‖y‖ < 1 from hp]

end

section
open Long MovingLoop.Base MovingLoop.Threaded

/-! ### Guide wire -/

/-- Unstable coordinate remains sizable in the winding tangent cone. -/
theorem cone {x : Plane} (h : 0 < x.1) (hg : |x.2| ≤ 3 / 2 * x.1) :
    ‖x‖ ≤ ‖u x‖ := by
  have h2 := (pow_pos tilt_pos 2).le
  have hs : tilt ≤ 1 / 3 := by linear_combination tilt_eq / 10 + h2 / 10
  have hl : x.1 / 2 ≤ x.1 + tilt * x.2 := by
    have hz := mul_le_mul_of_nonneg_left (abs_le.mp hg).1 tilt_pos.le
    linear_combination hz + (3 / 2) * mul_le_mul_of_nonneg_right hs h.le
  have ht := add_pos_of_pos_of_nonneg zero_lt_one h2
  have ha := csqrt_pos.mpr ht
  rw [u_eq_dot, eu, dot_smul_left, Meridian.dot, one_mul]
  rw [Prod.norm_def, norm_mul, norm_inv, norm_csqrt ht.le]
  ptrop (mode := fine) [h, hg, hs, tilt_pos, ha, hl]

variable [Setting]

def retreat := Function.invFun route.S

public class Attached [MovingLoop.Base] : Prop where
  start : route.Starts clogN⁻¹ (atlas.place ∘ atlas.pillow.proj)

variable [MovingLoop.Base] [Attached]

theorem s_retreat (x) : route.S (retreat x) = x :=
  Function.rightInverse_invFun Attached.start.bij.2 x

variable [MovingLoop] [MovingLoop.Threaded]

def guide (x : 𝓡) := uv (retreat (wire x))

theorem guide_regular : Regular guide :=
  (Attached.start.inv_regular.after wind.reg).clm uv

variable [Tour]

theorem guide_mark (x) : 100 ≤ mark (guide x) := by
  rw [mark, guide, xy_uv, base_node.score_iff (by constructor <;> norm_num)]
  intro c hc
  let y := retreat (wire x)
  have eps : route.eps 0 c ≤ route.eo 0 := by
    rw [Route.eps]
    split
    · exact le_rfl
    · exact base_node.eo_lb
  refine (mul_le_mul_of_nonneg_left eps (by norm_num : (0 : 𝓡) ≤ 100)).trans ?_
  have clear : clogN⁻¹ ≤ rad (route.S y - c) := by
    unfold y
    rw [s_retreat]
    exact wind.clearance x c hc
  change _ ≤ rad (y - c)
  ptrop (mode := arch) [clear, rad_triangle (route.S y) y c,
    Attached.start.close y, Attached.start.eo_initial]

theorem guide_one (x) : 1 ≤ mark (guide x) :=
  le_trans (by norm_num) (guide_mark x)

omit [Tour] in
theorem guide_period {k} (hk : k ∈ cInt) :
    ∃ l, Lattice l ∧ ∀ x, guide (x + k) = guide x + l := by
  obtain ⟨l, hl, hp⟩ := wind.circuit
  have shifted (x) : guide (x + 1) = guide x + uv l := by
    unfold guide
    rw [hp, ← map_add]
    refine congrArg _ (Attached.start.bij.1 ?_)
    rw [s_retreat, Attached.start.deck _ hl, s_retreat]
  refine ⟨k • uv l, ?_, ?_⟩
  · rw [Lattice, map_smul, xy_uv]
    exact ⟨mul_mem hk hl.1, mul_mem hk hl.2⟩
  intro x
  simpa using shift_cInt guide_regular.ni shifted hk x

omit [Tour] in
theorem guide_cone (x) : ‖(deriv guide x).1‖ = ‖deriv guide x‖ := by
  obtain ⟨b, hb⟩ := wind.slope
  let v := deriv wire x
  have vp : 0 < v.1 := wind.speed_pos x
  have vb : |v.2| ≤ 3 / 2 * v.1 := by
    rw [show v.2 = b (wire x) * v.1 from hb.tangent x, abs_mul, abs_of_pos vp]
    exact mul_le_mul_of_nonneg_right (hb.bound _) vp.le
  have dh : HasRegularDerivAlongAt x 1 wire v :=
    (wind.reg.atPoint.cdat _).of_eq (by rw [dirDerivWithin_univ]; rfl)
  have eq : (fun z => (guide z).1) = fun z => u (wire z) := by
    funext z
    rw [guide, uv_apply]
    exact (Attached.start.triangle (retreat (wire z))).symm.trans (congrArg u (s_retreat _))
  let a := dirDerivWithin univ v retreat (wire x)
  have dz : HasRegularDerivAlongAt x 1 guide (uv a) :=
    ((Attached.start.inv_regular.atPoint.cdat v).comp dh).clm uv
  have e : (uv a).1 = u v := by
    rw [← dz.fst.eqn, eq, (dh.clm u).eqn]
  rw [deriv, ← dirDerivWithin_univ, dz.eqn]
  have hn := cone vp vb
  refine le_antisymm (le_max_left ..) ?_
  rw [e, norm_uv]
  refine le_trans ?_ hn
  simpa [a, retreat] using ((Attached.start.inv_jet (wire x)).dirDerivWithin_ball zero_lt_one v).norm

variable [Params] [MovingLoop.Wind] [MovingLoop.Room]

theorem guide_place (x) : world (guide x) = pre x := by
  have hm := Attached.start.eq (mark_one.mp (guide_one x))
  have he : route.Y 0 (xy (guide x)) = area (pre x) :=
    hm.trans (by
      rw [guide, xy_uv, s_retreat]
      exact (placed x).symm)
  rw [world, he]
  exact Prod.ext (Polar.rad_half_sq (MovingLoop.Room.r_pos _).le) rfl

theorem guide_speed (x) : ‖deriv guide x‖ = ‖gg x‖ := by
  have h : HasDerivAt (fun z => world (guide z)) (fderiv 𝓡 world (guide x) (deriv guide x)) x :=
    world_regular.atPoint.diff.hasFDerivAt.comp_hasDerivAt x
      guide_regular.atPoint.diff.hasDerivAt
  rw [show (fun z => world (guide z)) = pre from funext guide_place] at h
  rw [← world_iso (guide_one x), dirDerivWithin_univ, ← h.deriv, deriv_pre, norm_smul,
    MovingLoop.norm_tangent, mul_one]

theorem guide_close {x y} (h : ‖y - x‖ < reach x) : ‖guide y - guide x‖ < 1 := by
  refine lt_of_le_of_lt (b := ‖y - x‖ * ‖gg x‖) ?_ (by trop [h, g_low x])
  apply guide_regular.ni.onSet.norm_sub_le'
    (fun _ _ => guide_regular.atPoint.diff.hasDerivAt.hasDerivWithinAt)
  intro t ht
  rw [guide_speed]
  exact (MovingLoop.norm_g_eq (by simp) ((col_step ht).trans_lt h)).le

end

/-!
## The lift

Lift the area band chart (offset relative to center) into the folding
plane, using the wire guide. Obtain local unit jets after charging the
arc factor, transversality to vertical along the keel, and spacing info from
isolation for the *unmoved* circuit.

This constructs `Dug`.
-/

open Metric

variable [Setting]

/-! ### Lifting relative to a guide -/

def watch : Set (Plane × Plane) :=
  {p | 1 < mark p.2 ∧ ‖p.2 - p.1‖ < 1}

def observe (p : Plane × Plane) := (p.1, world p.2)

def locate (t : Plane × Plane) := (Function.invFunOn observe watch t).2

variable [Tour]

theorem watch_open : OpenRep watch := by
  have e : watch = (fun p => mark p.2) ⁻¹' Ioi 1 ∩
      (fun p => p.2 - p.1) ⁻¹' ball 0 1 := by ext; simp [watch]
  rw [e]
  exact ((OpenRep.Ioi _).preimage (mark_regular.after RegularOn.id.snd).ni).inter
    ((OpenRep.ball ..).preimage (NearlyInternalOn.id.snd.sub NearlyInternalOn.id.fst))

theorem observe_inj : InjOn observe watch := by
  rintro ⟨x, y⟩ ⟨hy, h⟩ ⟨x', z⟩ ⟨_, h'⟩ e
  obtain ⟨rfl, e⟩ := Prod.mk.inj e
  have h : ‖y - z‖ < 1 := um_trans_lt' h h'
  have : y = z := by
    simpa [e, sub_eq_zero] using (world_chord hy.le h).symm
  rw [this]

theorem locate_reg : RegularOn locate (observe '' watch) := by
  have r : Regular (fun p : Plane × Plane => world p.2) := world_regular.after RegularOn.id.snd
  have q : RegularOn observe watch := (RegularOn.id.fst.prod r).onSet
  refine (q.leftInv watch_open ?_ observe_inj.leftInvOn_invFunOn).snd
  intro p hp
  exact bijective_fderiv_fiber (p := fun _ => world)
    r.atPoint.diff (bij_world hp.1.le)

theorem lifted (x y : Plane) (hx : 100 ≤ mark x) (hy : ‖y - world x‖ < 1) :
    (x, y) ∈ observe '' watch ∧
    world (locate (x, y)) = y ∧
    ‖locate (x, y) - x‖ < 1 ∧
    90 ≤ mark (locate (x, y)) := by
  have hx' : 1 ≤ mark x := le_trans (by norm_num) hx
  have sur : Function.Surjective (fun v => dirDerivWithin univ v world x) := by
    simp only [dirDerivWithin_univ]
    exact (bij_world hx').2
  obtain ⟨z, hz, rfl⟩ := unit_fill world_regular.onSet
    (fun w _ => world_jet w) (world_iso hx') sur (by rwa [mem_ball, dist_eq_norm])
  have hz : ‖z - x‖ < 1 := by rwa [← dist_eq_norm]
  have hm : 90 ≤ mark z := by
    have n := (mark_lip z x).trans_lt hz
    have l : 0 < 10 + (mark z - mark x) :=
      col_pos (by norm_num : (0 : 𝓡) ≤ 10) (by simpa)
    linear_combination hx + l
  have hw : (x, z) ∈ watch := ⟨lt_of_lt_of_le (by norm_num) hm, hz⟩
  have here : locate (x, world z) = z := congrArg Prod.snd (observe_inj.leftInvOn_invFunOn hw)
  rw [here]
  exact ⟨⟨_, hw, rfl⟩, rfl, hz, hm⟩

/-! ### Construction of the canal -/

variable [MovingLoop.Base] [Attached]
variable [MovingLoop] [MovingLoop.Threaded] [MovingLoop.Wind]

def mine (p : Plane) := locate (guide p.1, surface p)
def branch (x : 𝓡) := mine (x, 0)

variable [Params] [Rich] [MovingLoop.Room]

theorem along_surface {p} (hp : p ∈ banks) :
    (guide p.1, surface p) ∈ observe '' watch ∧
    world (mine p) = surface p ∧
    ‖mine p - guide p.1‖ < 1 ∧
    90 ≤ mark (mine p) :=
  lifted _ _ (guide_mark p.1) (by rw [guide_place]; exact near_pre hp)

theorem match_surface {p} (hp : p ∈ banks) : world (mine p) = surface p :=
  (along_surface hp).2.1

theorem germ {p} (hp : p ∈ banks) :
    (fun p => world (mine p)) =ᶠ[𝓝 p] surface :=
  Eventually.mono (banks_nhds hp) (fun _ h => match_surface h)

theorem stays {p} (hp : p ∈ banks) : ‖mine p - guide p.1‖ < 1 :=
  (along_surface hp).2.2.1

theorem safe {p} (hp : p ∈ banks) : 1 ≤ mark (mine p) :=
  le_trans (by norm_num) (along_surface hp).2.2.2

theorem reg : RegularOn mine banks :=
  locate_reg.comp ((guide_regular.after RegularOn.id.fst).prod reg_surface)
    (fun _ h => (along_surface h).1)

theorem at_reg {p} (hp : p ∈ banks) : RegularAt mine p :=
  reg.regAt (banks_nhds hp)

theorem jet {p} (hp : p ∈ banks) : PositiveOrderJetBound (cap2 p.1) mine p (costs 1) := by
  refine .of_comp (at_reg hp) world_regular.atPoint
    ((jet_surface hp).map.congr (germ hp)) unit_zero cost_sub
    (fun vs h _ => (world_jet _).bound vs h) ?_
  intro v hv
  change ‖v‖ ≤ 1
  rw [← world_iso (safe hp)]
  exact hv

theorem det {p} (hp : p ∈ banks) : Meridian.jac mine p = -gg p.1 / density := by
  have je : Meridian.jac (fun p => world (mine p)) p = Meridian.jac surface p := by
    rw [Meridian.jac, (germ hp).fderiv_eq]; rfl
  rw [jac_comp world_regular.atPoint.diff (at_reg hp).diff] at je
  rw [eq_div_iff density_pos.ne', mul_comm, ← world_jac (safe hp),
    mul_assoc, je, match_surface hp, jac_surface hp]

theorem hits {p} (hp : p ∈ banks) {y}
    (hy : world y = surface p) (h : ‖y - guide p.1‖ < 1) : mine p = y := by
  have e := world_chord (safe hp) (um_trans_lt' (stays hp) h)
  simpa [hy, match_surface hp, sub_eq_zero] using e.symm

theorem mine_origin (x) : mine (origin x) = guide x :=
  hits (origin_mem x) (by rw [surface_origin, guide_place]) (by simp [origin])

theorem repeats {k} (hk : k ∈ cInt) :
    ∃ l, Lattice l ∧ ∀ p ∈ banks, mine (p + (k, 0)) = mine p + l := by
  obtain ⟨l, hl, e⟩ := guide_period hk
  refine ⟨l, hl, fun p hp => hits (banks_move hp k) ?_ ?_⟩
  · rw [period_surface hp hk, ← match_surface hp]
    simpa using world_fixed (.shift hl) (mine p)
  · change ‖mine p + l - guide (p.1 + k)‖ < 1
    rw [e, add_sub_add_right_eq_sub]
    exact stays hp

theorem speed (x) : ‖(deriv branch x).1‖ = ‖gg x‖ := by
  let v := (gg x)⁻¹
  let d := dirDerivWithin univ v film.center x
  have hd : ‖d‖ < 1 :=
    ((jet_center x).cd (inv_cap x)).norm.trans_lt (by trop [])
  have h : HasRegularDerivAlongAt x v origin ((v, 0) - d • dy) :=
    (HasRegularDerivAlongAt.id.prod ((jet_center x).reg.cdat v).neg).of_eq (by simp [d, dy])
  have near1 : ‖dirDerivWithin univ v guide x - dirDerivWithin univ (v, 0) mine (origin x)‖ < 1 := by
    rw [← show (fun x => mine (origin x)) = guide from funext mine_origin,
      (((at_reg (origin_mem x)).cdat _).comp h).eqn]
    rw [dirDerivWithin_univ, map_sub,
      map_smul, ← dirDerivWithin_univ, ← dirDerivWithin_univ, sub_sub_cancel_left]
    trop [hd, ((jet (origin_mem x)).cjet_dirDerivWithin (vertical x)).norm]
  have b : dirDerivWithin univ v branch x = dirDerivWithin univ (v, 0) mine (x, 0) :=
    (at_reg (banks_zero x)).dirDerivWithin_left v
  have n : ‖dirDerivWithin univ v guide x - dirDerivWithin univ v branch x‖ < 1 := by
    rw [b]
    exact um_trans_lt near1
      ((banks_dirDerivWithin reg jet (horizontal x) (origin_mem x)).trans_lt (origin_mem x))
  have size := (guide_cone x).trans (guide_speed x)
  have s := um_symm_lt n
  rw [dirDerivWithin_as_smul_deriv, dirDerivWithin_as_smul_deriv, ← smul_sub] at s
  have l : ‖(deriv branch x).1 - (deriv guide x).1‖ < ‖(deriv guide x).1‖ := by
    change ‖(deriv branch x - deriv guide x).1‖ < _
    trop [s, size, g_low x]
  exact (um_eq_of_near l).trans size

/-! ### Spacing -/

theorem core_close {p : Plane} {r : ℝ} (hr : r ≤ 1) (hp : ‖p.2‖ < r) :
    ‖world (mine p) - post p.1‖ < r := by
  rcases p with ⟨x, b⟩
  have h : ‖b‖ < 1 := hp.trans_le hr
  simpa only [match_surface (p := (x, b)) h, post,
    chord_vert x h (by simp : ‖(0 : 𝓡)‖ < 1), sub_zero] using hp

theorem lock {p q : Plane} {d : Shift}
    (hp : ‖p.2‖ < reach p.1) (hq : ‖q.2‖ < reach p.1)
    (h : ‖mine p - d.act (mine q)‖ < reach p.1) :
    d.s = 1 ∧ ∃ k ∈ cInt, ‖q.1 + k - p.1‖ < reach p.1 ∧
      ∀ v ∈ banks, d.act (mine v) = mine (v + (k, 0)) := by
  have hr := reach_le p.1
  have n : ‖world (mine p) - world (mine q)‖ < reach p.1 := by
    rw [← world_fixed d (mine q)]
    exact (world_lip ..).trans_lt h
  have g : ‖pre p.1 - pre q.1‖ < MovingLoop.weight (now p.1) := by
    rw [← chord_post, MovingLoop.weight_eq, radius_unit, one_pow, mul_one]
    exact um_trans_lt (um_symm_lt (core_close hr hp)) (um_trans_lt n (core_close hr hq))
  obtain ⟨k, hk, close⟩ := Gap.isolation g
  have c : ‖q.1 + k - p.1‖ < reach p.1 := by rwa [norm_sub_rev, ← sub_sub]
  have bp : p ∈ banks := hp.trans_le hr
  have bq : q ∈ banks := hq.trans_le hr
  obtain ⟨l, hl, per⟩ := repeats hk
  let e := Shift.shift hl
  have acts (v) (hv : v ∈ banks) : e.act (mine v) = mine (v + (k, 0)) := by
    rw [Shift.shift_act, per v hv]
  have s : ‖e.act (mine q) - d.act (mine q)‖ < 1 := by
    rw [acts q bq]
    exact um_trans_lt (stays (banks_move bq k)) (um_trans_lt (guide_close c)
      (um_trans_lt (um_symm_lt (stays bp)) (h.trans_le hr)))
  have f : e⁻¹ * d = 1 := shift_free (safe bq) (by
    rw [Shift.mul_act, ← e.norm_act_sub, Shift.act_inv]
    exact s)
  rw [← inv_mul_eq_one.mp f]
  exact ⟨rfl, k, hk, c, acts⟩

theorem lock_same {p q} {d : Shift} (hp : p ∈ thin) (hq : q ∈ thin)
    (h : mine p = d.act (mine q)) :
    d.s = 1 ∧ ∃ k ∈ cInt, p = q + (k, 0) := by
  wlog m : reach q.1 ≤ reach p.1 generalizing p q d
  · obtain ⟨s, k, hk, e⟩ := this (d := d⁻¹) hq hp (by simp [h]) (le_of_not_ge m)
    exact ⟨s, -k, neg_mem hk, by rw [e, add_assoc]; simp⟩
  have n : ‖mine p - d.act (mine q)‖ < reach p.1 := by
    simpa [h] using reach_pos p.1
  obtain ⟨s, k, hk, c, acts⟩ := lock hp (lt_of_lt_of_le hq m) n
  refine ⟨s, k, hk, ?_⟩
  let z := q + (k, 0)
  have hz : z ∈ banks := banks_move (thin_banks hq) k
  have e : mine p = mine z := h.trans (acts q (thin_banks hq))
  refine surface_inj (thin_banks hp) hz c ?_
  rw [← match_surface hz, ← match_surface (thin_banks hp), e]

public theorem exists_canal : ∃ _ : Canal, Dug := by
  let : Canal := ⟨mine⟩
  refine ⟨inferInstance, {
    reg := reg
    jet := jet
    place := match_surface
    high := fun hp => (along_surface hp).2.2.2
    jac := det
    period := repeats
    speed := speed
    align := ?_
    same := lock_same
  }⟩
  intro x y d h z
  have l : ‖(0 : 𝓡)‖ < reach x := by simpa using reach_pos x
  obtain ⟨_, k, _, _, acts⟩ := lock (p := (x, 0)) (q := (y, 0)) l l h
  refine ⟨z + k, ?_⟩
  have e := acts (z, 0) (banks_zero z)
  rw [Prod.mk_add_mk, zero_add] at e
  exact e

end Dig
end HarmonicTransfer.FoldingLayer.Entry

end

end OAI.MathematicalPhysics.NavierStokes
