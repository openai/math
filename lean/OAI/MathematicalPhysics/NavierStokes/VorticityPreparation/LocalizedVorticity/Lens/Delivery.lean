module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.PocketCash
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.LinearAlgebraOfOpticalDepths
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Torus
public import OAI.Analysis.Fourier.RectangularTorus.Periodize
public import OAI.Analysis.AsymptoticField.Growth
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.Play
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.Score
public import OAI.Analysis.IncompressibleFlow.VolumePreserving.Basic
import OAI.Analysis.IncompressibleFlow.VolumePreserving.CompositionDistortion
import OAI.Analysis.AsymptoticField.Tropical.Trop.Tactic

/-! # Delivery

We pass instantaneous frame estimates through periodization.
The only nonlocal estimate in a `Basic` frame is its cone inequality.
The working set sits well inside the central period, so this
inequality too copies across, even with no loss: compared against
the working set, a replicated piece of motion is farther away
than its central original.

The same transfer lemmas also give elementary monotonicity and
allowance for reparametrizing.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section

open Filter Set Metric
open scoped Topology
open scoped FastVector

namespace VorticityPreparation.LocalizedVorticity.Lens

/-! ## Copying frame estimates -/

variable {p : Cell} {k : Kind} {q : Depth} {P Q : ℝ}
  {A A' U : Set R3} {F G : Motion} {t s : ℝ}

lemma Depth.Safe.weakenFrame (hp : StrokeSize p) (h : q.Safe p k P) (hle : P ≤ Q) :
    q.Safe p k Q := by
  have hE (r : ℝ) := Real.rpow_nonneg (zero_le_one.trans hp.E_one) r
  have hh := mul_le_mul_of_nonneg_right hle
    (mul_nonneg (zero_le_one.trans hp.V_one) hp.h_pos.le)
  exact ⟨h.toOrdered, h.round,
    fun hk => (h.shear_m hk).trans hle,
    fun hk => (h.quad_m hk).trans (mul_le_mul_of_nonneg_right hle (hE _)),
    fun hk => (h.heat_m hk).trans (mul_le_mul_of_nonneg_right hle (hE _)),
    fun hk => (h.heat_d hk).trans hh,
    fun hk => (h.heat_e hk).trans (mul_le_mul_of_nonneg_right hh (hE _)),
    fun hk => (h.weak_d hk).trans (mul_le_mul_of_nonneg_right hh (hE _))⟩

lemma Relabel.copy (h : Relabel k P F)
    (hle : P ≤ Q) (c : Tiling F 0 G 0 U) : Relabel k Q G where
  fwd x := by
    obtain ⟨_, tile⟩ := c.all x
    have hx := tile.replica
    rw [hx.D]; exact (h.fwd _).trans hle
  bwd x := by
    obtain ⟨_, tile⟩ := c.all x
    have hx := tile.replica
    rw [hx.B]; exact (h.bwd _).trans hle
  trivial hk := by
    funext x
    obtain ⟨_, tile⟩ := c.all x
    have hx := tile.replica
    rw [hx.val, h.trivial hk, id_eq, add_sub_cancel_left]; rfl

namespace Depth

variable {side side' : (R3 → R3) → Prop}

lemma View.copy (hp : StrokeSize p) (h : q.View p k P A F t side) (hle : P ≤ Q)
    (hA : A' ⊆ A) (hU : A' ⊆ U)
    (c : Tiling F t G s U)
    (factor : ∀ B C : Motion, side (B 0) → side (C 0) → F t = B 0 ∘ C 0 →
      C 0 '' A' ⊆ U ∧ ∃ B' C' : Motion, side' (B' 0) ∧ side' (C' 0) ∧
        G s = B' 0 ∘ C' 0 ∧ Tiling B 0 B' 0 U ∧ Tiling C 0 C' 0 U) :
    q.View p k Q A' G s side' := by
  have hv := mul_le_mul_of_nonneg_right hle (pow_nonneg (zero_le_one.trans hp.V_one) 7)
  refine ⟨h.safe.weakenFrame hp hle, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨B, C, sB, sC, hB, hC, e⟩ := h.factor
    obtain ⟨hi, B', C', sB', sC', e', b, d⟩ := factor B C sB sC e
    refine ⟨B', C', sB', sC', ?_, hC.copy hle d, e'⟩
    rw [(d.eqOn.mono hU).image_eq]
    exact hB.copy h.safe.toOrdered hle (image_mono hA) hi b
  · intro hk x
    obtain ⟨_, tile⟩ := c.all x
    have hx := tile.replica
    rw [hx.db]
    exact (h.dbwd_shear hk _).trans (div_le_div_of_nonneg_right hle
      (mul_nonneg hp.h_pos.le h.safe.pos.le))
  · intro x
    obtain ⟨_, tile⟩ := c.all x
    have hx := tile.replica
    exact ((h.rough _).shift.congr hx.dgerm).weaken hv
  · intro x
    obtain ⟨_, tile⟩ := c.all x
    have hx := tile.replica
    exact ((h.rough_inv _).shift.congr hx.bgerm).weaken hv
  · intro x hx
    have hg : G.B s =ᶠ[𝓝 x] F.B t := by
      simpa only [zero_add] using (c.core x (hU hx)).replica.bgerm
    exact ((h.active x (hA hx)).congr hg).weaken (div_le_div_of_nonneg_right hle h.safe.pos.le)

lemma View.view_mono (hp : StrokeSize p) (h : q.View p k P A F t side) (hle : P ≤ Q)
    (hA : A' ⊆ A) (he : G s = F t) :
    q.View p k Q A' G s side :=
  h.copy hp hle hA (subset_univ _) (.of_eq he)
    fun B C sB sC e =>
      ⟨subset_univ _, B, C, sB, sC, he.trans e, .of_eq rfl, .of_eq rfl⟩

end Depth

/-! ## Periodization -/

section
variable {L r : ℝ}

lemma Replica.period (hg : F.IsPeriodization G L) (t : ℝ)
    {x k} (hk : x + perShift L k ∈ perBox L) :
    Replica F t G t x (perShift L k) := by
  let a := perShift L k
  have cont : Tendsto (· + a) (𝓝 x) (𝓝 (x + a)) :=
    (continuous_id.add continuous_const).continuousAt
  filter_upwards [cont.eventually (hg.eventuallyEq t hk)] with z hz
  rw [add_comm _ z, ← hz, hg.per.perShift, add_sub_cancel_right]

private lemma copy_distortion {x a : R3} {l n : ℝ}
    (g : EqOn (G s) (fun z => F t (a + z) - a) (ball x 2))
    (hle : (P * l)⁻¹ ≤ 1) (h : F.Distortion t (a + x) P l n) :
    G.Distortion s x P l n := by
  have e {z} (hz : z ∈ closedBall x (P * l)⁻¹) :
      a + z ∈ closedBall (a + x) (P * l)⁻¹ := by rwa [mem_closedBall, dist_add_left]
  have rep {z} (hz : z ∈ closedBall x (P * l)⁻¹) : Replica F t G s z a :=
    mem_of_superset (isOpen_ball.mem_nhds
      (closedBall_subset_ball (hle.trans_lt (by norm_num)) hz)) (fun _ hm => g hm)
  constructor
  · exact fun k z hz => (h.jetNorm_D k _ (e hz)).shift.congr
      (rep hz).dgerm
  · exact fun k z hz => (h.jetNorm_B k _ (e hz)).shift.congr
      (rep hz).bgerm

lemma Tile.warp {x a : R3} {l n : ℝ} (g : Tile F t G s x a A)
    (h : F.Warp t (a + x) P l n) : G.Warp s x P l n := by
  refine ⟨h.one_le, h.one_le_l, h.one_le_n,
    copy_distortion g.fwd (by pay [h.one_le, h.one_le_l]) h.fwd,
    copy_distortion g.bwd (by pay [h.one_le, h.one_le_n]) ?_⟩
  rw [g.replica.val, add_sub_cancel]
  exact h.bwd

/-- Within each tile (either a copy around a period or a far-away
identity region) we have a margin to read motion and inverse. -/
lemma Tiling.period (hr : 1 ≤ r) (room : 100 * r ≤ L)
    (hf : F.SupportedIn (closedBall 0 r)) (hg : F.IsPeriodization G L) (t : ℝ) :
    Tiling F t G t (closedBall 0 r) := by
  have sub : closedBall (0 : R3) r ⊆ closedBall 0 (4 * r) :=
    closedBall_subset_closedBall (by linarith only [hr, room])
  have box : closedBall (0 : R3) (4 * r) ⊆ perBox L :=
    (closedBall_subset_ball (by linarith only [hr, room])).trans (ball_subset_perBox L)
  -- Near a period: use its central representative for the whole tile.
  have near (x : R3) (k) (hx : x + perShift L k ∈ closedBall 0 (4 * r)) :
      Tile F t G t x (perShift L k) (closedBall 0 r) := by
    have fx := (hf.mono sub).mapsTo t hx
    have gx : G t x + perShift L k ∈ closedBall 0 (4 * r) := by
      rw [← hg.per.perShift, hg.eq _ (box hx)]; exact fx
    have reach {y z : R3} (hy : y + perShift L k ∈ closedBall 0 (4 * r)) (hz : z ∈ ball y 2) :
        z + perShift L k ∈ perBox L := by
      refine ball_subset_perBox _ (mem_ball.mpr ((dist_triangle _ (y + perShift L k) _).trans_lt ?_))
      rw [dist_add_right]
      exact (add_le_add (mem_ball.mp hz).le (mem_closedBall.mp hy)).trans_lt
        (by linarith only [hr, room])
    refine ⟨fun z hz => (Replica.period hg t (reach hx hz)).val, fun z hz => ?_, fun y hy => ?_⟩
    · exact (Replica.period (hg.symm hf (by linarith only [hr, room])) t (reach gx hz)).val
    · -- Comparing here realizes even periodized distance.
      have close : dist (F t (x + perShift L k)) (F t y) ≤ L / 2 :=
        (dist_triangle_right _ _ 0).trans
          ((add_le_add (mem_closedBall.mp fx) (mem_closedBall.mp (hf.mapsTo t hy))).trans
            (by linarith only [hr, room]))
      rw [add_comm _ x, ← perDist_of_dist_le close, ← hg.eq t (box hx),
        ← hg.eq t (box (sub hy)), hg.per.perShift, perDist_shift_left]
      exact perDist_le ..
  refine ⟨fun x hx => ?_, fun x => ?_⟩
  · simpa using near x 0 (by simpa using sub hx)
  by_cases hx : ∃ k, x + perShift L k ∈ closedBall 0 (4 * r)
  · obtain ⟨k, hk⟩ := hx
    exact ⟨_, near x k hk⟩
  -- Otherwise both maps are locally the identity; no translation needed.
  have far {z : R3} (hz : z ∈ ball x 2) : G t z = z ∧ F t z = z := by
    have out (k) : z + perShift L k ∉ closedBall 0 r := by
      refine fun hy => hx ⟨k, mem_closedBall.mpr ((dist_triangle _ (z + perShift L k) _).trans ?_)⟩
      rw [dist_add_right, dist_comm x]
      exact (add_le_add (mem_ball.mp hz).le (mem_closedBall.mp hy)).trans
        (by linarith only [hr, room])
    obtain ⟨k, hk⟩ := exists_shift_mem_perBox (by linarith only [hr, room] : 0 < L) z
    refine ⟨?_, hf t z (by simpa using out 0)⟩
    rw [← add_left_inj (perShift L k), ← hg.per.perShift, hg.eq t hk, hf t _ (out k)]
  obtain ⟨gx, fx⟩ := far (mem_ball_self (by norm_num))
  refine ⟨0, ?_, ?_, fun y hy => ?_⟩
  · intro z hz; simp only [zero_add, sub_zero, (far hz).1, (far hz).2]
  · rw [gx]
    intro z hz
    have g := G.symm_apply_apply t z
    have f := F.symm_apply_apply t z
    rw [(far hz).1] at g; rw [(far hz).2] at f
    simp only [zero_add, sub_zero, g, f]
  · rw [zero_add, gx, fx, hg.eq t (box (sub hy))]

private lemma Tiling.thaw (h : Tiling (F.freeze t) t G s A) : Tiling F t G s A :=
  have transfer {x a} (g : Tile (F.freeze t) t G s x a A) :
      Tile F t G s x a A := ⟨g.fwd, g.bwd, g.far⟩
  ⟨fun _ hx => transfer (h.core _ hx), fun x => (h.all x).imp fun _ => transfer⟩

/-- Periodize the factors separately. -/
lemma Depth.View.period (hp : StrokeSize p) (hr : 1 ≤ r) (room : 100 * r ≤ p.L)
    (hf : F.SupportedIn (closedBall 0 r)) (hg : F.IsPeriodization G p.L)
    (hA : A ⊆ closedBall 0 r)
    (h : q.View p k P A F t (sideSupp (closedBall 0 r))) (hle : P ≤ Q) :
    q.View p k Q A G t (sidePer p.L) := by
  refine h.copy hp hle .rfl hA (.period hr room hf hg t)
    (fun B C sB sC he => ?_)
  have hr' : r < p.L / 2 := by linarith only [hr, room]
  have hb : (B.freeze 0).SupportedIn (closedBall 0 r) := fun _ => sB
  have hc : (C.freeze 0).SupportedIn (closedBall 0 r) := fun _ => sC
  have pb := hb.periodization hp.L_pos hr'
  have pc := hc.periodization hp.L_pos hr'
  refine ⟨(image_mono hA).trans (hc.mapsTo 0).image_subset, _, _, pb.per 0, pc.per 0, ?_, ?_, ?_⟩
  · exact hg.eq_of_eq (pc.trans pb hc hr') hp.L_pos (s := 0) he
  · exact (Tiling.period hr room hb pb 0).thaw
  · exact (Tiling.period hr room hc pc 0).thaw

end

/-! ## Final play -/

namespace Rig

open ContinuousLinearMap in
lemma speed_of_velBound (hP : 1 ≤ P) (hv : F.VelBound P) (t x) :
    JetBoundAt 1 1 1 (F.velocity t) x (P ^ 2) := by
  have h (z) : JetBoundAt 1 2 1 (Function.uncurry F.velocity) z (P ^ 2) := by
    simpa only [mul_inv_cancel₀ (one_pos.trans_le hP).ne', pow_one, ← sq]
      using (hv 1 z).scale hP
  have ht : JetBoundAt 1 2 1 (F.velocity t) x (P ^ 2) := by
    simpa [Function.uncurry] using (h _).pull (inr ℝ ℝ R3) (a := (t, 0)) (z := x) (r := 1)
      (by rw [mul_one]; exact norm_inr_le_one ..)
  exact ⟨ht.smooth, by simpa only [jetNorm_one] using ht.le⟩

structure Reserve (r : Rig) (p : Cell) (Q : ℝ) : Prop where
  size : StrokeSize p
  good : r.Good p
  large : 32 ≤ Q
  cash : Q ^ 8 ≤ r.pay.P

/-- A sealed motion, projected to the torus in a time slot; either direction
of play is allowed. -/
structure Projection (r : Rig) (p : Cell) (Q : ℝ) (F : Motion) (a b : ℝ)
    (G : Motion) : Prop extends r.Reserve p Q where
  sealed : r.Seal Q F
  period : (F.slot a b).IsPeriodization G p.L
  speed (t : ℝ) (x : R3) : JetBoundAt 1 1 1 (G.velocity t) x r.pay.P

variable {r : Rig} {a b : ℝ}

namespace Reserve
variable (h : r.Reserve p Q)
include h

lemma one : 1 ≤ Q := (by norm_num : (1 : ℝ) ≤ 32).trans h.large
lemma pos : 0 < Q := zero_lt_one.trans_le h.one
lemma le : Q ≤ r.pay.P := (le_self_pow₀ h.one (by decide : 8 ≠ 0)).trans h.cash

lemma support_one : 1 ≤ r.support :=
  h.good.seat_min.trans (h.good.work_min.trans h.good.support_min)
lemma half : r.support < p.L / 2 := by linarith only [h.good.room, h.size.L_pos]
lemma seat : closedBall (0 : R3) r.seat ⊆ closedBall 0 r.support :=
  closedBall_subset_closedBall (h.good.work_min.trans h.good.support_min)

lemma project (hs : r.Seal Q F) (htime : Q⁻¹ ≤ b - a) :
    ∃ G, r.Projection p Q F a b G ∧
      MotionSchedule.Performs ⟨a, b, G.velocity⟩ r.pay ∧
      ∀ t, G.velocity t = periodize p.L ((F.slot a b).velocity t) := by
  have hq := inv_pos.mpr h.pos
  have hab : a < b := sub_pos.mp (hq.trans_le htime)
  have hspeed : (b - a)⁻¹ ≤ Q := by simpa only [inv_inv] using inv_anti₀ hq htime
  have hsupp := (h.good.supp hs).slot a b
  have h2 := one_le_mul_of_one_le_of_one_le h.one h.one
  let vel := hsupp.velocity_per h.size.L_pos h.half
  refine ⟨_, ⟨h, hs, hsupp.periodization h.size.L_pos h.half, ?_⟩, ?_, vel⟩
  · intro t
    rw [vel t]
    have supp : Function.support ((F.slot a b).velocity t) ⊆ closedBall 0 r.support := by
      intro x hx
      by_contra hn
      exact hx (hsupp.velocity t hn)
    have speed : JetBoundOn 1 1 1 ((F.slot a b).velocity t) univ r.pay.P := fun x _ =>
      (speed_of_velBound h2 (Motion.VelBound.playSlot hs.vel h.pos h.one hab hspeed) t x).weaken
        (by pay [h.large, h.cash])
    exact fun x => JetBoundOn.periodize (hj := speed) h.size.L_pos h.half supp x trivial
  · refine ⟨hab.le, _, (hs.slot h.good h.le (by pay [h.large, h.cash, htime])).paid, ?_⟩
    intro t _
    rw [h.good.length]; exact vel t

end Reserve

namespace Projection
variable (h : r.Projection p Q F a b G)
include h

lemma reach (t) : MapsTo (G t) (closedBall 0 r.seat) (closedBall 0 r.work) := by
  intro x hx
  rw [h.period.eq t (ball_subset_perBox _ (closedBall_subset_ball h.half (h.seat hx)))]
  exact h.good.reach h.sealed _ hx

lemma view (hA : A ⊆ closedBall 0 r.seat)
    (hv : q.View p k Q A F ((t - a) / (b - a)) r.side) :
    q.View p k r.pay.P A G t (sidePer p.L) :=
  .period h.size h.toReserve.support_one h.good.room ((h.good.supp h.sealed).slot a b)
    h.period (hA.trans h.seat)
    (hv.view_mono h.size le_rfl .rfl rfl) h.le

/-- Labels visiting a remote badge must have the geometry of the tether. -/
lemma badge (t : ℝ) :
    Idle r.pay.P {x | G t x ∈ p.badge} G t := by
  obtain ⟨U, hu, e⟩ := h.sealed.tether
  let τ := (t - a) / (b - a)
  have d := hu.bound.tame τ
  have c : (32 * Q ^ 3) ^ 2 ≤ r.pay.P := by pay [h.large, h.cash]
  have c' := (le_self_pow₀ d.one_le (by decide)).trans c
  have copy (x) (hx : G t x ∈ p.badge) : ∃ z, Replica U τ G t x z := by
    obtain ⟨j, hj⟩ := exists_shift_mem_perBox h.size.L_pos x
    let z := perShift p.L j
    have g := Replica.period h.period t hj
    have hn : z + x ∉ closedBall 0 r.seat := by
      intro hy
      have k := h.good.badge _ hx j
      rw [g.val, sub_add_cancel] at k
      exact k.not_ge (mem_closedBall_zero_iff.mp (h.good.reach h.sealed τ hy))
    have ct : Tendsto (z + ·) (𝓝 x) (𝓝 (z + x)) :=
      (continuous_const.add continuous_id).continuousAt
    refine ⟨z, EventuallyEq.trans g ?_⟩
    filter_upwards [ct.eventually (isClosed_closedBall.isOpen_compl.mem_nhds hn)] with y hy
    rw [← e _ _ (show z + y ∉ r.pay.seat from by rw [h.good.seat]; exact hy)]
    rfl
  constructor
  · intro x hx
    obtain ⟨_, g⟩ := copy x hx
    rw [g.D]; exact (d.norm_D _).trans c'
  · intro x hx
    obtain ⟨_, g⟩ := copy x hx
    rw [g.B]; exact (d.norm_B _).trans c'
  · intro x hx
    obtain ⟨_, g⟩ := copy x hx
    rw [g.db]
    exact (d _).fderiv_B.trans (by simpa only [mul_one, ← sq] using! c)

lemma frame (hA : A ⊆ closedBall 0 r.seat)
    (hv : ∃ q : Depth, q.View p k Q A F ((t - a) / (b - a)) r.side) :
    Frame p k r.pay.P A G t := by
  obtain ⟨q, hv⟩ := hv
  exact ⟨h.period.per t, ⟨q, h.view hA hv⟩, h.speed t, h.badge t⟩

end Projection

lemma Reserve.delivery (h : r.Reserve p Q) : r.Delivery p Q := by
  intro k P A F a b hs hP hA hv htime
  have hab := sub_pos.mp ((inv_pos.mpr h.pos).trans_le htime)
  obtain ⟨G, g, play, _⟩ := h.project (hs.mono h.good hP) htime
  have hg := g.period
  have endpt := hs.move.after hab le_rfl
  refine ⟨G, ?_, hg, ?_, fun he => hg.id h.size.L_pos (endpt.trans he), ?_⟩
  · refine ⟨hg.isMove h.size.L_pos (hs.move.slot hab), ?_, g.reach, play⟩
    intro t
    obtain ⟨q, hq⟩ := hv ((t - a) / (b - a))
    exact g.frame hA ⟨q, hq.view_mono h.size hP .rfl rfl⟩
  · intro t x hx
    exact hg.eq t (ball_subset_perBox _ (mem_ball_zero_iff.mpr
      (hx.trans_lt (by linarith only [h.size.L_pos]))))
  · exact fun _ _ _ v => g.view hA (v.view_mono h.size hP .rfl rfl)

end Rig

open Analysis.AsymptoticField

/-! ## Funding a lens

Here `G` is a geometric scale, `Q` a budget for winding, `S` a larger
budget for optical estimates. This pack serves both the small and
large slides.
-/

structure LensFund (p : Cell) (r : Rig) (G Q S : ℝ) : Prop
    extends RigNumbers p r G S where
  radii : 10 ^ 7 ≤ r.margin ∧ r.margin ≤ r.scope ∧ r.scope ≤ G ∧
    r.scope * r.margin ^ 9 ≤ r.seat
  does : r.Does (G ^ 100) Q
  budget : G ^ (1000000 : ℝ) ≤ Q ∧ Q ^ (1000000 : ℝ) ≤ S

lemma RigScale.margin_ge [Scale] {p r g s b} (h : RigScale p r g s b) (x : ℝ) :
    Ev i, x ≤ (r i).margin :=
  let ⟨_, hz, le⟩ := h.margin
  (tendsto_atTop_mono' _ le (scalePower_tendsto hz)).eventually (eventually_ge_atTop x)

lemma RigScale.fund [Scale] {p r g s b} (h : RigScale p r g s b) :
    Ev i, LensFund (p i) (r i) (scalePower g i) (scalePower (s / 10 ^ 6) i) (scalePower s i) := by
  filter_upwards [h.numbers, h.margin_ge (10 ^ 7), h.seat, h.does] with i n m seat does
  rw [Asymptotic.Npow_mul_left_apply, Real.rpow_ofNat] at does
  refine ⟨n, ⟨m, seat.2.2.2.1, seat.2.1, seat.2.2.2.2⟩, does, ?_⟩
  rw [← Asymptotic.Npow_mul_left_apply, ← Asymptotic.Npow_mul_left_apply]
  constructor <;> apply scalePower_mono <;> linarith only [h.opt]

lemma RigNumbers.delivery {r G S} (h : RigNumbers p r G S) :
    r.Delivery p (S ^ (10 ^ 16 : ℝ)) :=
  Rig.Reserve.delivery ⟨h.size, h.good, by pay [h.facts], by pay [h.facts]⟩

theorem RigScale.delivery [Scale] {p r g s b} (h : RigScale p r g s b) :
    Ev i, (r i).Delivery (p i) (scalePower (10 ^ 16 * s) i) := by
  filter_upwards [h.numbers] with i h
  rw [Asymptotic.Npow_mul_left_apply]
  exact h.delivery

end VorticityPreparation.LocalizedVorticity.Lens

end

end OAI.MathematicalPhysics.NavierStokes
