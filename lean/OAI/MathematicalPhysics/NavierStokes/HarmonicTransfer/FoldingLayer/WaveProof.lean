module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.WaveStatement
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.FoldingLayer.Wave.WaveAssembly
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.AnalyticDisc.Joint
import OAI.Analysis.AsymptoticField.Hyperfinite.HyperfiniteSums
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Statement
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
public import OAI.Analysis.AsymptoticField.Signature.Sig.Slots

/-!
# Proof that the folding motions meet the specification
-/

open OAI.Analysis AsymptoticField.AnalyticDisc AsymptoticField.Flow
open AsymptoticField.Hyperfinite AsymptoticField.SeparatedParameters
open AsymptoticField.Signature AsymptoticField.StandardScale
open Harmonic.SolidHarmonic
open OAI.MathematicalPhysics.NavierStokes.VorticityPreparation
open scoped NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section
namespace HarmonicTransfer.FoldingLayer

open AsymptoticField Set Filter Topology TwoRegionControl Metric MovingLoop
open scoped Matrix.Norms.Elementwise FastCol

namespace Wave

variable [Scale]

section

/-!
## Controls on the resulting motion

* Joint sharp jets near the folding layer. After restricting the
  time radius to the coarse scale we have time discs pointwise.
  Combine with fixed-time spatial jets by joint disc calculus.
* The cart: travel near the shuttle passenger. We never get
  too close to the layer since the latter fills an open ball
  from the corresponding initial ball.
* The Session cone: ensure the shuttle high-cone inclusion
  works with this cone by choosing the transverse aspect ratio
  wide enough.
-/

/-! ### Sharp near the fold -/

lemma Ready.joint [Params] {R : ℝ} {S : Set AsymptoticVector3} {k : ℝ} {u : Clip}
    (h : Ready R S k u)
    {r} (hr : 0 < r) (hk : r ≤ k⁻¹) (t : 𝓡) {x} (hx : x ∈ S) :
    JetBound ({z | ‖z‖ ≤ r} ×ˢ {v | ‖v‖ ≤ 1})
      (fun q => (u q.1).f q.2) (t, x) 1 := by
  obtain ⟨a, rfl⟩ := NormSurj.exists_eq (K := 𝓡) hr
  have m := h.reach.snd.fst
  exact Disc.joint_jetNorm isOpen_univ isOpen_univ (m.reg.mono (subset_univ _))
    (fun _ _ => trivial)
    (fun y _ => (m.width ((WDisc.affine t hk).prodMk (.const y (hr.le.trans hk)))).disc)
    (mem_univ x) (fun _ _ => h.site _ hx)

/-! ### The concert of motions -/

variable [p : Params]

/-- Cart starting point, before step i. -/
def seed (i : 𝓡) (x : AsymptoticVector3) := if i = 0 then x else pSide + x

lemma ni_seed (r : Route) : NearlyInternalOn (Function.uncurry seed) (r.steps ×ˢ univ) :=
  NearlyInternalOn.ite_int_eq NearlyInternalOn.id.fst (.const 0)
    (fun _ hp => hp.1.1) (fun _ _ => zero_mem _)
    NearlyInternalOn.id.snd ((NearlyInternalOn.const pSide).add NearlyInternalOn.id.snd)

open Assembly (side_norm)

structure Concert (r : Route) extends Tempo r where
  rail : Axial.Lift
  v : 𝓡 → Clip
  ascent : rail.Good rSide
  good : r.Good
  budget : ∃ K : ℕ, r.Cheap (de 1) K ∧ (K : ℝ) ≤ p.B 1
  expansion : ‖r.q r.N‖ = de 1
  film : Film v r.steps
  play {i} : i ∈ r.steps → MotionScore r rail i (v i)

namespace Concert

variable {r : Route} (c : Concert r) {i : 𝓡}

def act (j) := gesture (c.v j)

lemma begin (hi : i ∈ r.steps) : (c.v i 0).b = id := by
  funext x
  simpa only [(c.play hi).start, id_eq] using (c.play hi).ready.left 0 x

lemma boost_sites {x} (h : x ∈ sites i) : boost c.rail i x = x := by
  rw [boost]
  split
  · subst i; exact c.ascent.anchored _ (on_deck h)
  · rfl

variable [FarApart]

lemma gestures [HarmCol] (hi : i ∈ r.steps) : (c.act i).Good r i := by
  have m := c.play hi
  have k := m.ready
  refine ⟨k.reach.snd.fst.reg.mono (subset_univ _), fun _ => congrFun m.start _,
    ?_, fun {t} _ => Function.LeftInverse.injective (k.left t), fun _ _ => k.det _ _,
    ?_, ?_, fun {t} _ => without_expected_type
      (Harmonic.SolidHarmonic.VJet.regular_ceval _).after
        ((RegularOn.const (c.v i t).p).prod .id), m.replays⟩
  · intro x hx
    simp only [act, gesture, m.finish, Function.comp_apply, c.boost_sites (site c.good hi x)]
    exact Mirror.finish (c.good.node (Route.src hi)) (c.good.step hi) hx
  · intro t _ x
    simp only [closedBall, dist_zero_right]
    exact k.joint (by trop []) (by trop []) t (site c.good hi x)
  · intro t _ x
    exact k.ode ((k.site t (site c.good hi x)).norm.trans (by trop []))

lemma drive [HarmCol] {z} (hz : ‖z‖ ≤ maxClock) : Drive r c.act z := by
  refine ⟨hz, c.expansion, ?_, c.gestures⟩
  have h := c.film
  unfold Film at h
  exact h.snd.fst.mono fun _ hp => ⟨hp.1, trivial⟩

/-! ### Cart -/

lemma small_cart (hi : i ∈ r.steps) (t) {x} (hx : ‖x‖ < 1) :
    ‖(c.v i t).f (seed i x)‖ ≤ ‖rSide‖ := by
  have h : ‖seed i x‖ ≤ ‖rSide‖ := by
    rw [seed]; split
    · exact hx.le.trans Assembly.norm_rSide.le
    · exact (side_norm hx).le
  trop [h, price_high i, (c.play hi).ready.radial t (seed i x)]

lemma cart_end (hi : i ∈ r.steps) {x} (hx : ‖x‖ < 1) :
    (c.v i 1).f (seed i x) = pSide + x := by
  have h : boost c.rail i (seed i x) = pSide + x := by
    rw [boost, seed]
    split
    · rw [c.ascent.pocket hx, add_comm]
      congr 1
      ext j
      by_cases e : j = 2 <;> simp [asymptoticUnitVec, pSide, e]
    · rfl
  rw [(c.play hi).finish, Function.comp_apply, h]
  exact (Mirror.draft (c.good.step hi)).outside _ (by rw [side_norm hx]; exact Assembly.norm_rSide)

lemma far (hi : i ∈ r.steps) (t) {x y} (hx : ‖x‖ < 1)
    (hy : ‖y - (c.v i t).f (seed i x)‖ < 1) :
    (c.act i).Far r i t y := by
  intro z _
  by_contra! h
  change ‖(c.v i t).f (r.place i z) - y‖ < 1 at h
  have k := (c.play hi).ready
  have cover := unit_fill_det ((k.motion t).reg.mono (subset_univ (ball (r.place i z) 1)))
    (fun _ hp => k.site t (near_place c.good hi (by rwa [← dist_eq_norm])))
    (by rw [k.det, norm_one])
  have near : (c.v i t).f (seed i x) ∈ ball ((c.v i t).f (r.place i z)) 1 := by
    rw [mem_ball, dist_comm]
    exact (IsUltrametricDist.dist_triangle_max _ y _).trans_lt
      (max_lt (by rwa [dist_eq_norm]) (by rwa [dist_eq_norm]))
  obtain ⟨p, hp, e⟩ := cover near
  have pe := Function.LeftInverse.injective (k.left t) e
  subst p
  have hh := near_place c.good hi (x := z) (y := seed i x) (by rwa [← dist_eq_norm])
  have le := (k.site 1 hh).norm
  rw [c.cart_end hi hx, side_norm hx] at le
  exact Assembly.norm_rSide.not_ge le

/-! ### Cone after pocket transport -/

omit [Scale] [Params] [FarApart] in
private lemma slope {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {z Z A E H b : K} (high : 10000000 ≤ H) (pos : 0 < E)
    (wide : E ≤ 1) (area : 0 ≤ A) (close : Z - z < 1)
    (cone : 10000 < z → 25 * z ≤ b + 1 / 4) (bound : b ^ 2 ≤ 2 * A) :
    Z ≤ 0 ∨ Z ^ 2 ≤ (H ^ 2 + A / E) / 102 := by
  rcases le_or_gt Z 0 with low | low
  · exact .inl low
  right
  -- If below cone threshold, 20Z ≤ H; otherwise, 20Z ≤ b.
  have gain : A ≤ A / E := (le_div_iff₀ pos).mpr (mul_le_of_le_one_right area wide)
  have cmp (u : K) (h : 20 * Z ≤ u) : (20 * Z) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) h _
  have top := cmp H
  have side := cmp b
  have nonneg := sq_nonneg H
  clear pos wide low cmp
  grind only

variable [Score] [Session]

omit [FarApart] in
private lemma cone {x y}
    (hx : ‖c.rail.c c.rail.n x‖ < ‖rSide‖)
    (hy : ‖y - x‖ < 1) :
    y 2 ≤ 0 ∨ (y 2) ^ 2 ≤ (Session.high ^ 2 + area y / Session.cone) / 102 := by
  obtain ⟨a, b⟩ := window hy
  refine slope Session.high_ge Session.cone_ok.1 Session.cone_le (area_nonneg y) b
    (fun high => le_trans ?_ a) ?_
  · exact le_of_not_gt fun l => hx.not_ge (c.ascent.split l high)
  · rw [two_mul_area, Axial.wideC]
    rcases max_choice |y 0| |y 1| with m|m <;> rw [m, sq_abs]
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)

lemma final_cone {x y} (hx : ‖x‖ ≤ scalePowerNorm (p.S 232))
    (hy : ‖y - (c.v 0 1).b x‖ < 1) :
    ‖y‖ ≤ scalePowerNorm (p.S 232) ∧
      (y 2 ≤ 0 ∨ (y 2) ^ 2 ≤ (Session.high ^ 2 + area y / Session.cone) / 102) := by
  let z := (c.v 0 1).b x
  have h : ‖c.rail.c c.rail.n z‖ ≤ scalePowerNorm (p.S 232) := by
    rcases le_or_gt ‖c.rail.c c.rail.n z‖ 1 with l | l
    · exact l.trans (by trop [])
    have m := c.play c.good.zero_step
    have k : (c.v 0 1).f z = x := m.ready.right 1 x
    rw [m.finish, boost, ite_eq_left rfl, Function.comp_apply,
      (Mirror.draft (c.good.step c.good.zero_step)).outside 1 l] at k
    rwa [k]
  change ‖y - z‖ < 1 at hy
  exact ⟨by trop [c.ascent.concise z, h, hy], c.cone (h.trans_lt (by trop [])) hy⟩

end Concert

end

section

/-!
## The folding performance

Play it all in slot time. Glue the commands and the carts.
This gives the requested puppet except for the weight and SAM
assurances.
-/

open Hyper
variable [p : Params]
variable {r : Route}
namespace Concert

variable (c : Concert r) {i : Hyper ℕ} {t : 𝓡}
/-! ### Playing the segments -/

def scene (j : Hyper ℕ) : Clip := run c.clock⁻¹ (c.u j) (c.v (c.leg j))

lemma scenes : Film c.scene (Iio c.line.n) :=
  (c.film.reindex c.leg_ni (fun _ hi => c.leg_mem hi)).run (.const _) c.ni_u

def command (i) (t) := (c.scene i t).p

def pulse := c.line.glue c.command

def vel (t) := VJet.ceval (c.pulse t)

def q (i) (t) := (c.scene i t).b

def driveCart (x) (i) (t) := (c.scene i t).f (seed (c.leg i) x)

def cart (t) (x) := c.line.glue (c.driveCart x) t

def puppet (W : Hyper ℕ → 𝓡) : Puppet r where
  toTempo := c.toTempo
  pulse := c.pulse
  act := c.act
  q := c.q
  weight := W
  cart := c.cart

lemma q_left (hi : i < c.line.n) :
    c.q i (c.line.t i) = (c.v (c.leg i) 1).b := by
  rw [q, scene, run, c.u_left hi]; rfl

lemma q_right (hi : i < c.line.n) : c.q i (c.line.t (i + 1)) = id := by
  rw [q, scene, run, c.u_right]
  exact c.begin (c.leg_mem hi)

variable [FarApart]

section
variable [HarmCol]

lemma showtime (hi : i < c.line.n) :
    Between (c.line.t i) (c.line.t (i + 1)) (price (c.leg i)) (sites (c.leg i)) (e 175)
      (c.v (c.leg i) 1).f id (c.scene i) := by
  have m := c.play (c.leg_mem hi)
  rw [m.finish]
  refine ⟨(m.ready.run ?_ (l := e 190) (by trop []) ?_).mono (by trop []),
    fun l => (m.last ((c.u_left hi).symm.trans_le (c.anti i l))).tempo _,
    fun l => (m.first ((c.anti i l).trans (c.u_right i).le)).tempo _⟩
  · exact c.affine _
  · trop [c.clock_norm]

lemma audible (hi : i < c.line.n) (h : c.command i t ≠ 0) :
    t ∈ Ioo (c.line.t i) (c.line.t (i + 1)) :=
  ⟨lt_of_not_ge fun l => h ((c.showtime hi).first l).mute,
   lt_of_not_ge fun l => h ((c.showtime hi).last l).mute⟩

lemma command_match : Match c.line Slot.tiny c.command where
  fits := c.fits
  seam i hi t ht :=
    have d := ht.trans_le (show _ ≤ (e 175)⁻¹ by trop [])
    ((c.showtime (hsucc_le_iff.mp hi.le)).near_end d).mute.trans
      ((c.showtime hi).near_start d).mute.symm

lemma on_stage (hi : i < c.line.n) (ht : t ∈ c.stage i) :
    c.vel t = VJet.ceval (c.scene i t).p := by
  rw [vel, pulse, c.command_match.collar hi ht, command]

lemma active : Active Slot.flip ChargingGeometry.entry c.pulse (e 175) := by
  have h : Reach (e 175) c.pulse :=
    c.command_match.reach
      (c.scenes.eval NearlyInternalOn.id.fst
        (fun _ hp => hp.1) NearlyInternalOn.id.snd (.const 0)).fst
      (fun _ hi => (c.showtime hi).ready.pulse)
  refine ⟨h.reg, fun t => ?_, ?_⟩
  · simp only [closedBall, dist_zero_right]
    exact ((h.jet t).mono h.one).cjet ((c.showtime (c.line.idx_lt t)).ready.cost t)
  · intro t ht
    rw [← c.start, ← c.stop]
    have hi := c.line.idx_lt t
    have j := c.audible hi ht
    exact ⟨(c.line.mono (zero_le_nat _) hi.le).trans_lt j.1,
      j.2.trans_le (c.line.mono (hsucc_le hi) le_rfl)⟩

lemma synchronizes (hi : i < c.line.n) (ht : t ∈ c.stage i) :
    (c.act (c.leg i)).cmd (c.u i t) = c.clock • c.vel t := by
  funext x
  rw [c.on_stage hi ht, Pi.smul_apply]
  simp only [scene, run, Frame.tempo, Harmonic.SolidHarmonic.VJet.ceval_smul,
    smul_smul, mul_inv_cancel₀ c.clock_neg.ne, one_smul]
  rfl

lemma performs (W) : (c.puppet W).Performs :=
  ⟨c.active, c.drive c.clock_norm.le, fun {_} hi {_} ht => c.synchronizes hi ht⟩

/-! ### Cart across segments -/

variable {x : AsymptoticVector3}

lemma cart_match (hx : ‖x‖ < 1) : Match c.line Slot.tiny (c.driveCart x) where
  fits := c.fits
  seam i hi t ht := by
    have d := ht.trans_le (show _ ≤ (e 175)⁻¹ by trop [])
    rw [driveCart, ((c.showtime (hsucc_le_iff.mp hi.le)).near_end d).map,
      driveCart, ((c.showtime hi).near_start d).map, c.cart_end (c.leg_mem hi) hx,
      seed, ite_eq_right (c.leg_ne hi), id_eq]

lemma cart_start (hx : ‖x‖ < 1) : c.cart Slot.flip x = pSide + x := by
  rw [← c.start, cart, (c.cart_match hx).row c.line.pos (c.line.row_left_of_le le_rfl),
    Timeline.start, driveCart, (c.showtime c.line.pos).start, c.cart_end (c.leg_mem c.line.pos) hx]

lemma cart_stop (hx : ‖x‖ < 1) : c.cart ChargingGeometry.entry x = x := by
  rw [← c.stop, cart, (c.cart_match hx).row c.line.last_lt (c.line.row_right_of_ge le_rfl),
    Timeline.stop, ← c.line.last_add, driveCart, (c.showtime c.line.last_lt).finish, id_eq,
    c.leg_end c.line.last_add, seed, ite_eq_left rfl]

omit [HarmCol] in
lemma cart_small (t) (hx : ‖x‖ < 1) : ‖c.cart t x‖ ≤ ‖rSide‖ :=
  c.small_cart (c.leg_mem (c.line.idx_lt t)) _ hx

lemma cart_ni : NearlyInternalOn (Function.uncurry c.cart)
    (Icc Slot.flip ChargingGeometry.entry ×ˢ ball 0 1) := by
  refine c.line.niOn_idx_row (s := Prod.fst) (f := fun i p => c.driveCart p.2 i p.1)
    NearlyInternalOn.id.fst ?_ ?_
  · exact without_expected_type
      (c.scenes.eval NearlyInternalOn.id.fst (fun _ hp => hp.1) NearlyInternalOn.id.snd.fst
        ((ni_seed r).comp
          ((c.leg_ni.comp NearlyInternalOn.id.fst
            (fun _ hp => hp.1)).prod NearlyInternalOn.id.snd.snd)
          (fun _ hp => ⟨c.leg_mem hp.1, trivial⟩))).snd.fst
  · rintro i hi ⟨t, y⟩ hp e
    change t = _ at e
    subst t
    exact (c.cart_match (mem_ball_zero_iff.mp hp.2)).exact_seam hi

lemma cart_reach (t) : Reach (e 175) (c.cart t) := by
  refine ((c.showtime (c.line.idx_lt t)).ready.motion t).pre (f := seed _) ?_
  unfold seed
  split
  · exact .id
  · exact (Reach.const _).add Reach.id

lemma cart_det (t x) : (jacobianWithin univ (c.cart t) x).det = 1 := by
  let i := c.line.idx t
  suffices h : jacobianWithin univ (fun y => (c.scene i t).f (seed (c.leg i) y)) x =
      jacobianWithin univ (c.scene i t).f (seed (c.leg i) x) from
    (congrArg Matrix.det h).trans ((c.showtime (c.line.idx_lt t)).ready.det t _)
  unfold seed
  split
  · rfl
  · exact jacobianWithin_comp_add_left ..

lemma portage : Return.Portage Slot.flip ChargingGeometry.entry c.vel c.cart := by
  refine ⟨fun _ => c.cart_start, c.cart_ni, fun t _ => (c.cart_reach t).reg.mono (subset_univ _),
    ?_, fun t _ x _ => c.cart_det t x, fun t _ _ => c.cart_small t, ?_⟩
  · intro t _ x hx
    simp only [closedBall, dist_zero_right]
    exact (((c.cart_reach t).jet x).mono (c.cart_reach t).one).cjet
      ((c.cart_small t hx).trans (by trop []))
  · intro y hy
    refine ⟨without_expected_type c.cart_ni.comp (NearlyInternalOn.id.prod (.const y))
      (fun _ ht => ⟨ht, mem_ball_zero_iff.mpr hy⟩), fun t _ => ?_⟩
    have d := (c.showtime (c.line.idx_lt t)).ready.ode (x := seed (c.leg (c.line.idx t)) y) (t := t)
      ((c.cart_small t hy).trans (by trop []))
    exact (d.congr_of_eventuallyEq ((c.cart_match hy).near (c.line.idx_lt t)
      (c.line.row_idx t) |>.eventuallyEq_of_mem (ball_mem_nhds t c.fits.pos))).hasDerivWithinAt

end
end Concert

end

/-!
## Finale: SAM accounting, proof of eventual wave existence

The inverse maps on individual segments give the charts for SAM
through a folding performance. Use the route budget with an
extra allowance on the step with the shuttle.
-/

/-! ### Spatial costs -/

lemma Reach.jac {f : AsymptoticVector3 → AsymptoticVector3} {k} (h : Reach k f) (x) :
    JetBound (closedBall 0 k⁻¹) (jacobianWithin univ f) x k := by
  have j := (h.jet x).offset
  rw [directions, um_box_eq] at j
  have eq : jacobianWithin univ (fun y => f y - f x) = jacobianWithin univ f := by
    exact funext fun _ => jacobianWithin_sub_const ..
  simpa only [eq, one_div, inv_inv] using
    j.cjac (inv_pos.mpr h.pos) (Subset.refl _)

lemma Reach.hess {f : AsymptoticVector3 → AsymptoticVector3} {k} (h : Reach k f) (x d) :
    ‖dirDerivWithin univ d (jacobianWithin univ f) x‖ ≤ k ^ 2 * ‖d‖ := by
  rw [mul_comm, sq, ← div_inv_eq_mul k]
  exact ((h.jac x).dirDerivWithin_ball (inv_pos.mpr h.pos) d).norm

/-! ### Endpoint accounting -/

variable {r : Route}

variable [p : Params]

namespace Concert
variable (c : Concert r) {i : 𝓡}

lemma rear (hi : i ∈ r.steps) (hne : i ≠ 0) :
    (c.v i 1).b = Mirror.rear r i 1 := by
  funext x
  have h := (c.play hi).ready.left 1 (Mirror.rear r i 1 x)
  rwa [(c.play hi).finish, boost, ite_eq_right hne, Function.comp_id,
    (Mirror.draft (c.good.step hi)).right] at h

lemma idle (hi : i ∈ r.steps) (hne : i ≠ 0) {x} (hx : 1 < ‖x‖) :
    (c.v i 1).b x = x := by
  rw [c.rear hi hne]
  have a := Mirror.draft (c.good.step hi)
  simpa only [a.outside _ hx] using a.left 1 x

structure Funded (w : 𝓡 → 𝓡) : Prop where
  ni : NearlyInternalOn w r.nodes
  weight {i : _} : i ∈ r.nodes → 1 ≤ w i ∧ ‖w i‖ ≤ HyperfiniteJoining.gear
  cost {i : _} : i ∈ r.steps → ∀ x, cmag (jacobianWithin univ (c.v i 1).b x) ≤ w (i + 1) / w i / 100

variable [FarApart]

lemma affords {K : ℕ} (h : (K : ℝ) ≤ p.B 1) :
    ‖power 205‖ * de 1 ^ K ≤ HyperfiniteJoining.gear := by
  have m := mul_le_mul_of_nonneg_right h (show 0 ≤ Ex.fold * 1 by separate)
  rw [de, ← Real.exp_nat_mul]
  trop [lin%m]

lemma cheap (hi : i ∈ r.steps) (x) :
    cmag (jacobianWithin univ (c.v i 1).b x) ≤ power 205 / 100 := by
  refine (col_lt (div_nonneg (cpowN_pos _).le (by norm_num)) ?_).le
  rw [norm_cmag]
  exact (((c.play hi).ready.back 1).jac x).norm.trans_lt (by trop [])

lemma funds : ∃ w, c.Funded w := by
  obtain ⟨K, ⟨w, n, pos, hz, bd, step⟩, h⟩ := c.budget
  have mono : MonotoneOn w r.nodes := by
    refine Route.mono_of_step n (fun j hj => (one_le_div (pos j (Route.src hj))).mp ?_)
    obtain ⟨L, l, _, eq, _⟩ := step j hj
    rw [← eq]
    exact one_le_mul_of_one_le_of_one_le one_lt_clogN.le l
  have low {j} (hj : j ∈ r.nodes) : 1 ≤ w j :=
    hz ▸ (mono c.good.zero_node hj hj.2.1)
  have p : 0 < power 205 := cpowN_pos _
  refine ⟨fun i => if i = 0 then 1 else power 205 * w i,
    NearlyInternalOn.ite_int_eq .id (.const 0) (fun _ hi => hi.1) (fun _ _ => zero_mem _)
      (.const 1) ((NearlyInternalOn.const _).mul (n.mono fun _ hi => hi.1)), ?_, ?_⟩
  · intro j hj; split
    · exact ⟨le_rfl, by trop []⟩
    constructor
    · exact one_le_mul_of_one_le_of_one_le (col_lt p.le (by trop [])).le (low hj)
    · rw [norm_mul]
      have b := AsymptoticField.norm_mono (pos j hj).le (mono hj c.good.N_node hj.2.2)
      exact (mul_le_mul_of_nonneg_left (b.trans bd) (norm_nonneg _)).trans (affords h)
  · intro j hj x
    rw [ite_eq_right (add_pos_of_nonneg_of_pos hj.2.1 one_pos).ne']
    split
    · rw [div_one]
      exact (c.cheap hj x).trans (div_le_div_of_nonneg_right
        (le_mul_of_one_le_right p.le (low (Route.dst hj))) (by norm_num))

    · rename_i hne
      obtain ⟨L, l, _, eq, m⟩ := step j hj
      rw [mul_div_mul_left _ _ p.ne', ← eq, c.rear hj hne]
      exact Mirror.cheap (c.good.step hj) l (fun _ _ => (m _ _).1) (fun _ _ => (m _ _).2) x

end Concert

/-! ### In-motion charts -/

lemma Ready.lyap [HarmCol]
    {R : ℝ} {S : Set AsymptoticVector3} {k : ℝ} {u : Clip}
    (h : Ready R S k u) (hr : R ≤ arena)
    {H} {I : Set 𝓡} (oi : IsOpen I)
    (play : ∀ t ∈ I, H t = VJet.ceval (u t).p) :
    Lyap (fun t => (u t).b) H (I ×ˢ HyperfiniteJoining.outskirtsBall) := by
  have o : IsOpen HyperfiniteJoining.outskirtsBall :=
    IsUltrametricDist.isOpen_closedBall _ (Real.exp_pos _).ne'
  simp only [HyperfiniteJoining.outskirtsBall, closedBall, dist_zero_right] at o ⊢
  have within t {x} (hx : ‖x‖ ≤ arena) : ‖(u t).f x‖ ≤ arena :=
    (le_max_right ..).trans ((h.radial t x).trans_le (max_le hr hx))
  refine Lyap.from_inv (f := fun t => (u t).f) oi o
    (h.reach.snd.snd.reg.mono (subset_univ _)) ?_ ?_ ?_
  · intro t ht x _
    rw [play t ht]
    exact without_expected_type
      ((Harmonic.SolidHarmonic.VJet.regular_ceval 2).after ((RegularOn.const (u t).p).prod .id)).regAt
        (x := x) univ_mem
  · intro t _
    refine ⟨InvOn.bijOn (f' := (u t).b)
      ⟨fun x _ => h.left t x, fun x _ => h.right t x⟩ (fun _ hx => within t hx) ?_,
      fun x _ => h.left t x⟩
    exact fun x hx => (le_max_right ..).trans ((h.radial_back t x).trans_le (max_le hr hx))
  · intro t ht x hx
    rw [play t ht]
    exact h.ode (within t hx)

namespace Concert

variable [FarApart] [HarmCol]
  (c : Concert r) {w : 𝓡 → 𝓡}

lemma chart (m : c.Funded w)
    {i} (hi : i < c.line.n) :
    HyperfiniteJoining.Chart (c.line.t i) (c.line.t (i + 1)) c.vel (c.q i)
      (price (c.leg i)) (e 200) (w (c.node i) / w (c.node (i + 1))) := by
  have j := c.leg_mem hi
  have h := (c.showtime hi).ready
  -- Spatial costs ignore the shrinkage of the time segment
  have b t : Reach (e 210) (c.q i t) := (c.play j).ready.back _
  refine ⟨h.lyap ((price_high _).trans (by trop [])) isOpen_thicken
      (fun _ ht => c.on_stage hi ht),
    fun t _ x _ => h.radial_back t x, fun t _ x _ => h.det_back t x,
    fun t _ x _ => ((b t).jac x).norm.trans (by trop []),
    fun t _ x _ d => ((b t).hess x d).trans
      (mul_le_mul_of_nonneg_right (by trop []) (norm_nonneg d)),
    ?_, by rw [c.q_right hi]; exact fun _ _ => rfl⟩
  intro x _
  rw [c.q_left hi, ← c.leg_next hi]
  exact m.cost j x

lemma route (m : c.Funded w) :
    HyperfiniteJoining.Route c.line c.vel c.q (fun i => w (c.node i)) ‖rSide‖ (e 200) := by
  have small := c.g.poly.represents.slow_iff.mpr c.short.le
  refine ⟨c.fits, small, Assembly.norm_rSide.le, by trop [], by trop [], by trop [],
    m.ni.comp c.ni_node (fun _ hi => c.node_mem hi),
    fun _ hi => m.weight (c.node_mem hi), ?_, ?_⟩
  · intro i hi
    have n := c.leg_ne hi
    have p := Hyper.hsucc_le_iff.mp hi.le
    constructor
    · simpa only [price, ite_eq_right n] using c.chart m p
    · rw [c.q_left p]
      exact fun _ _ => c.idle (c.leg_mem p) n
  · intro i hi
    simpa only [c.leg_end hi, price_zero] using c.chart m (Hyper.hsucc_le_iff.mp hi.le)

include c in
lemma finale [Score] [Session] : ∃ P : Puppet r, P.Good := by
  obtain ⟨w, m⟩ := c.funds
  refine ⟨c.puppet (fun i => w (c.node i)), c.performs _, c.portage, fun _ => c.cart_stop,
    ?_, ?_, c.route m⟩
  · intro i hi t ht y z hy hz
    change ‖z - c.cart t y‖ < 1 at hz
    rw [cart, (c.cart_match hy).collar hi ht] at hz
    exact c.far (c.leg_mem hi) (c.u i t) hy hz
  · intro y z hy hz
    change ‖z - c.q c.line.last (c.line.t c.line.last) y‖ < 1 at hz
    rw [c.q_left c.line.last_lt, c.leg_end c.line.last_add] at hz
    exact c.final_cone hy hz

end Concert

/-! ### Wiring -/

end Wave
open Wave Wave.Axial

public theorem eventually_wave [Sig.SymTheory]
    [HarmCol] [HarmColShift] [HarmColAlgebra] :
    ∀ᶠ (p : Params) in separated, ∀ [Scale] [Score] [Session],
      ∀ (r : Route), r.Good → ‖r.q r.N‖ = de 1 → ∀ (K : ℕ), r.Cheap (de 1) K →
        (K : ℝ) ≤ p.B 1 → ∃ P : Puppet r, P.Good := by
  have h (x : ℝ) : ∀ᶠ p in separated, x < p.B 1 :=
    Earlier.eventually_lt_B (fun _ _ _ => rfl)
  filter_upwards [eventually_isSeparated, h fee,
    h AsymptoticSynthesis.cost] with p hp hd hc
  have : FarApart (p := p) := ⟨⟩
  intro _ _ _ r good expansion K cheap budget
  have h : 32 < rSide := col_lt (cpowN_pos _).le (by trop [])
  obtain ⟨rail, ascent⟩ := Axial.lift h
  obtain ⟨v, film, play⟩ := scores good ascent hd.le hc.le
  obtain ⟨n, h, e⟩ := Hyper.exists_colNat good.N_int good.N_pos.le
  have f := (Hyper.zero_le_nat n).lt_of_ne (by
    rintro rfl
    rw [Hyper.colNat_zero] at e
    exact good.N_pos.ne e)
  exact Concert.finale
    ⟨⟨n, h, f, e, by rw [e, good.norm_N], by trop []⟩, rail, v, ascent, good,
      ⟨K, cheap, budget⟩, expansion,
      film, fun {i} => play i⟩

end HarmonicTransfer.FoldingLayer

end

end OAI.MathematicalPhysics.NavierStokes
