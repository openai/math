module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.Play

import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.PrefixEstimates
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Lens.Delivery
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.TipShear
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.Lamp
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexWinding.StackBasic


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Fourier.RectangularTorus
open OAI.Analysis.IncompressibleFlow.VolumePreserving OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

open Set Metric Filter
open scoped FastVector Topology Real

namespace VorticityPreparation.LocalizedVorticity.Lens
open Motion

namespace Rig.Projection

/-! Projection of the same trip but viewed with terminal labels.
This is itself the projection of a sealed trip, the reverse
(slotted with reversed times). Thus also inherits e.g. badge bounds.
-/

variable {p : Cell} {r : Rig} {a b Q : ℝ} {F G : Motion}

lemma reversed (h : r.Projection p Q F a b G) (hab : a < b) :
    r.Projection p Q F.reverse b a ((G.symm.freeze b).trans G) := by
  refine ⟨h.toReserve, Seal.reverse h.good h.sealed, ?_, ?_⟩
  · convert h.period.rebase ((h.good.supp h.sealed).slot a b) h.half b using 1
    apply Motion.ext; intro t x
    rw [trans_apply, freeze_apply, slot_apply, reverse_apply, slot_apply]
    have d := (sub_pos.mpr hab).ne'
    have e : 1 - (t - b) / (a - b) = (t - a) / (b - a) := by
      rw [← neg_sub b a, div_neg, sub_neg_eq_add, one_add_div d]
      ring
    rw [e]
    change _ = F _ (F.symm ((b - a) / (b - a)) x)
    rw [div_self d]
  · intro t; rw [velocity_freeze_trans]; exact h.speed t

end Rig.Projection
namespace Carry

variable {p : Cell} {r : Rig} {G Q S R : ℝ} {F : Motion}

structure Cheque (p : Cell) (r : Rig) (G Q S R : ℝ) : Prop extends LensFund p r G Q S where
  price : price p r R ∈ Icc 1 G
  drum : 1 ≤ R ∧ r.margin * R ≤ r.scope

/-- Instantaneous estimates for a half before projection. -/
structure Bearing (p : Cell) (r : Rig) (S : ℝ) (F : Motion) (t : ℝ) : Prop where
  clear : ∃ q : Depth, q.View p .shear S ∅ F t r.side
  patch (x : R3) : ‖x‖ ≤ r.aperture →
    jetNorm 2 1 p.h (F.B t) x ≤ p.h ^ (-0.5 : ℝ) * p.E ^ (0.0000001 : ℝ)

/-- A sealed trip aboard two suitable frames. Right-half estimates are
asked on the reversed motion (starting at the end). -/
structure Ticket (p : Cell) (r : Rig) (S : ℝ) (F : Motion) : Prop where
  sealed : r.Seal S F
  switch : F.velocity (1 / 2) = 0
  left (t : ℝ) : t ≤ 1 / 2 → Bearing p r S F t
  right (t : ℝ) : t ≤ 1 / 2 → Bearing p r S F.reverse t

/-- Endpoint switch of a sealed trip, in torus coordinates.
Independent of a slot. -/
def map (p : Cell) (F : Motion) : R3 ≃ R3 :=
  Equiv.ofBijective _ ((F.per p.L).bijective 1)

namespace Cheque
variable (h : Cheque p r G Q S R)
include h

/-- Recover enough from raw angle estimates: global frame with
empty active set, plus noise on a patch where we have the familiar
a-priori low backward rate. -/
lemma bearing {q : Depth} {t P} {l n : R3 → ℝ}
    (a : q.Angle P ∅ F t l n) (side : r.side (F t))
    (round : q.d = q.e) (room : p.h * q.m ≤ P) (cost : P ^ 100 ≤ S)
    (active : ∀ x, ‖x‖ ≤ r.aperture → n x = q.d⁻¹) :
    Bearing p r S F t := by
  have strong : q.Strong P ∅ F t l n := ⟨a, fun _ hx => hx.elim⟩
  have safe : q.Safe p .shear S := by
    refine ⟨a.toOrdered, fun _ => round, fun _ => room.trans (by pay [a.large, cost]),
      ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp
  refine ⟨⟨_, strong.view side .rfl safe h.size.h_pos (by pay [h.facts, room, cost, a.large])
    (by pay [h.facts]) le_rfl cost (fun _ => room)⟩, fun x hx => ?_⟩
  have det := a.det
  rw [← round] at det
  have w := a.warp x
  have g := (Depth.change_jet (w.jetNorm_B 2)).scale (show 1 ≤ P ^ 2 by pay [a.large])
  refine ((g.shrink ?_).weaken ?_).le
  · pay [room, a.large, a.forward x, w.pos_l, h.size.h_pos]
  · rw [active x hx]
    pay [h.facts, det, room, a.pos, a.one_le, cost, a.large]

lemma reserve : r.Reserve p S :=
  ⟨h.size, h.good, by pay [h.facts], by pay [h.facts]⟩

lemma small : r.aperture ≤ r.seat := by unfold Rig.aperture; pay [h.radii]

lemma box {x : R3} (hx : ‖x‖ ≤ r.aperture) : x ∈ perBox p.L :=
  ball_subset_perBox _ (closedBall_subset_ball h.reserve.half
    (h.reserve.seat (mem_closedBall_zero_iff.mpr (hx.trans h.small))))

lemma half {F' : Motion} {a b c d}
    (dr : d - c ∈ Icc 0 1) (g : r.Projection p S F a b F')
    (bear : ∀ t ∈ Icc c d, Bearing p r S F ((t - a) / (b - a)))
    (start : F'.velocity c = 0) (stop : F'.velocity d = 0) :
    Half p r c d F' := by
  refine ⟨⟨dr, g.period.per, ?_, fun t ht => g.frame (empty_subset _) (bear t ht).clear⟩,
    ?_, fun t _ => g.reach t, start, stop⟩
  · exact ⟨h.good.pay.one_le, by unfold strokeTiny; pay [h.facts]⟩
  · intro t ht x hx
    have s := mem_closedBall_zero_iff.mp hx
    have rep : Replica F ((t - a) / (b - a)) F' t x 0 := by
      simp only [Replica, zero_add, sub_zero]; exact g.period.eventuallyEq t (h.box s)
    have bg := rep.bgerm
    simp only [zero_add] at bg
    exact (jetNorm_congr bg).trans_le ((bear t ht).patch x s)

variable (f : Ticket p r S F)
include f

lemma per : F.IsPeriodization (F.per p.L) p.L :=
  (h.good.supp f.sealed).periodization h.size.L_pos h.reserve.half

lemma near {x : R3} (hx : ‖x‖ ≤ r.aperture) :
    ⇑(map p F) =ᶠ[𝓝 x] F 1 :=
  (h.per f).eventuallyEq _ (h.box hx)

lemma mirrored {G' : Motion} (g : Ticket p r S G')
    (e : F 1 ∘ G' 1 = id) :
    (map p F).symm = map p G' := by
  have c := (h.per g).trans (h.per f) (h.good.supp g.sealed) h.reserve.half
  have i := c.id h.size.L_pos (t := 1) e
  ext1 x
  apply (map p F).injective
  rw [Equiv.apply_symm_apply]
  exact congrFun i.symm x

lemma carry {a b} (dur : b - a ∈ Icc (Carry.price p r R)⁻¹ 1) :
    ∃ F' G', Pass p r a b (map p F) F' G' := by
  have hab : a < b := sub_pos.mp (by pay [h.price.1, h.price.2, dur.1])
  have pos := sub_pos.mpr hab
  obtain ⟨U, g, paid, vel⟩ := h.reserve.project f.sealed
    (show S⁻¹ ≤ b - a by pay [h.facts, h.price.1, h.price.2, dur.1])
  have yaw : U b = map p F :=
    g.period.eq_of_eq (h.per f) h.size.L_pos (f.sealed.move.after hab le_rfl)
  let m := (a + b) / 2
  have zero {t z} (e : (t - a) / (b - a) = z) (hz : F.velocity z = 0) : U.velocity t = 0 := by
    have idle : (F.slot a b).velocity t = 0 := by
      funext x
      rw [velocity_slot, e, hz, Pi.zero_apply, smul_zero]
    rw [vel, idle, periodize_zero]
  have left : U.velocity a = 0 := zero (by simp) (f.sealed.move.velocity_start _ le_rfl)
  have switch : U.velocity m = 0 := zero ((div_eq_iff pos.ne').mpr (by dsimp [m]; ring)) f.switch
  have right : U.velocity b = 0 := zero (div_self pos.ne') (f.sealed.move.velocity_stop _ le_rfl)
  let V := (U.symm.freeze b).trans U
  have velocity : V.velocity = U.velocity := funext fun _ => velocity_freeze_trans ..
  refine ⟨U, V, ?_, ?_, g.period.id h.size.L_pos (f.sealed.move.before hab le_rfl),
    ?_, ?_, velocity, paid⟩
  · exact h.half ⟨by linarith, by linarith [dur.2]⟩ g
      (fun t ht => f.left _ ((div_le_iff₀ pos).mpr (by linarith [ht.2]))) left switch
  · exact h.half ⟨by linarith, by linarith [dur.2]⟩ (g.reversed hab)
      (fun t ht => f.right _ ((div_le_iff_of_neg' (sub_neg.mpr hab)).mpr (by linarith [ht.1])))
      (velocity.symm ▸ switch) (velocity.symm ▸ right)
  · exact funext (U.apply_symm_apply _)
  · intro t
    rw [← yaw]
    funext x
    simp only [V, Function.comp_apply, trans_apply, freeze_apply, symm_apply_apply]

lemma runs {pitch}
    (disp : ∀ x, ‖x‖ ≤ r.aperture → ‖F 1 x - x‖ ≤ r.scope / 2)
    (slope : ∀ x, ‖x‖ ≤ r.aperture → ‖F.D 1 x‖ ≤ r.pay.P / pitch) :
    Runs p r R pitch (map p F) :=
  ⟨h.carry f, (F.per p.L).diff 1, fun x hx => by
    rw [(h.near f hx).eq_of_nhds]; exact disp x hx,
    fun x hx => by rw [(h.near f hx).fderiv_eq]; exact slope x hx⟩

end Cheque
end Carry

/-! ## The two-room apparatus -/

open VortexWinding

local instance : Drum Twin := ⟨fun w j => w.M.dilate ((w.L : ℝ) ^ j), fun w => w.L⟩

/-- Data for a twin winding excursion. Relative to one aperture this uses
an entrance into the traversing zone of a two-room coil. Still to choose:
tip action. -/
structure Arena where
  p : Cell
  r : Rig
  G : ℝ
  S : ℝ
  R : ℝ
  ρ : ℝ
  O : Axes
  T : ℝ
  d : Spool Twin
  E : Motion
  w : Ward
  k : ℕ
  W : ℝ
  y : ℝ

namespace Arena
variable (x : Arena)

def D (j : ℕ) := (x.d.w.d : ℝ) ^ j
def M (j : ℕ) := (x.d.w.m : ℝ) ^ j

def q (j : ℕ) : Depth := ⟨(x.D j)⁻¹, (x.D j)⁻¹, x.M j, x.O⟩
def top := x.M x.d.J
def scale := x.d.w.scale ^ x.d.J / x.d.δ

/-- Raw entry, with longitude offset to control the transition. -/
def entry (v : R3) :=
  x.d.δ⁻¹ • x.O.symm v + !₂[2, x.y, -(0.06 * x.T / x.d.δ)]

def disk := closedBall (0 : R3) (4 * x.r.aperture)
def lifted := x.w.spine x.d.J ∘ x.entry

structure Good : Prop extends Carry.Cheque x.p x.r x.G x.d.Q x.S x.R, x.d.Armed x.r where
  twin : x.d.w.Law x.k
  ward : x.w.Law x.d.w x.W
  extras :
    10 ^ 8 * Tip.C ≤ x.r.margin ∧
    (x.d.w.L : ℝ) ^ x.d.J ≤ x.r.margin ∧ x.d.w.K ^ x.d.J ≤ x.d.P
  dims :
    1 ≤ x.T ∧
    x.p.h / x.G ≤ x.ρ ∧ x.ρ ≤ x.p.h * x.G ∧
    x.r.scope * x.r.margin ^ 3 ≤ x.d.δ ∧ x.d.δ ≤ x.r.scope * x.r.margin ^ 4 ∧
    x.d.δ = x.ρ * x.top
  proper : Proper x.O
  entry : Win x.r x.d.Q x.E
  hit : ∀ v ∈ x.disk, x.E 1 v = x.d.δ • volumeCoordinates (x.entry v)
  traversal : MapsTo x.entry x.disk x.w.zone
  divide : ∀ v ∈ x.disk,
    ((x.lifted v) 2 ≤ -1 → x.lifted v ∈ ctube 0.4 0.4) ∧
    (1 ≤ (x.lifted v) 2 → x.lifted v - Twin.location true ∈ ctube 0.4 0.4)

variable {x}
namespace Good
variable (h : x.Good)
include h

lemma pair (j) : 1 ≤ x.D j ∧ x.M j = x.D j ^ 2 := by
  have a : 3 ≤ (x.d.w.d : ℝ) := by exact_mod_cast h.twin.d_large
  refine ⟨one_le_pow₀ (by linarith), ?_⟩
  rw [M, D, Twin.m, Nat.cast_pow, pow_right_comm]

lemma ordered (j) : (x.q j).Ordered := by
  have d := (h.pair j).1
  refine ⟨inv_pos.mpr (one_pos.trans_le d), le_rfl, inv_le_one_of_one_le₀ d,
    one_le_pow₀ h.twin.one_le_m, ?_⟩
  change (x.D j)⁻¹ * (x.D j)⁻¹ * x.M j = 1
  rw [← sq, inv_pow, (h.pair j).2, inv_mul_cancel₀ (by pay [d])]

/-- Currency facts for use below. -/
lemma cash :
    1 ≤ x.top ∧ 10 ^ 8 ≤ x.G ∧ 1 ≤ x.R ∧ 10 ^ 8 ≤ x.r.margin ∧
    x.R * x.r.margin ≤ x.r.scope ∧ x.r.scope ≤ x.G ∧
    0 < x.ρ ∧ x.G ^ 20 * x.ρ ≤ 1 ∧ x.p.h * x.top ≤ x.G ^ 6 ∧
    x.G ^ 1000 ≤ x.d.Q ∧ x.d.Q ^ (1000000 : ℝ) ≤ x.S ∧ x.S ≤ x.r.pay.P := by
  have top : 1 ≤ x.top := one_le_pow₀ h.twin.one_le_m
  have rate : 0 < x.ρ := by pay [h.dims, h.facts]
  have m : 10 ^ 8 ≤ x.r.margin := by pay [Tip.le_C, h.extras]
  refine ⟨top, by pay [m, h.radii], h.drum.1, m, ?_, h.radii.2.2.1,
    rate, ?_, ?_, ?_, h.budget.2, ?_⟩
  all_goals pay [top, rate, h.facts, h.dims, h.radii, h.drum, h.budget]

lemma room :
    1 ≤ x.d.roof ∧ x.d.roof ≤ x.r.scope * x.r.margin ^ 5 ∧
    0 < x.scale ∧ x.scale ≤ (x.G ^ 100)⁻¹ := by
  have a := h.cash
  have low : 1 ≤ x.d.δ := by pay [a, h.dims]
  refine ⟨one_le_mul_of_one_le_of_one_le low (one_le_pow₀ h.twin.one_le_L),
    ?_, div_pos (pow_pos h.twin.scale_pos _) h.dil, ?_⟩
  · rw [show x.d.roof = x.d.δ * (x.d.w.L : ℝ) ^ x.d.J from rfl]
    pay [a, h.dims, h.extras]
  · rw [scale, Twin.scale, inv_pow, mul_pow, ← D]
    have t : x.top = x.D x.d.J ^ 2 := (h.pair _).2
    have b : 100 ≤ (x.d.w.b : ℝ) := by exact_mod_cast h.twin.b_large
    pay [a, h.dims, h.facts, t, (h.pair x.d.J).1,
      one_le_pow₀ (by linarith : 1 ≤ (x.d.w.b : ℝ)) (n := x.d.J)]

lemma root {v} (hv : v ∈ x.disk) :
    x.d.place x.E v = volumeCoordinates (x.entry v) := by
  rw [Spool.place, h.hit v hv, inv_smul_smul₀ h.dil.ne']

variable {F : Motion} {t : ℝ} {j : ℕ}

/-- Global rates for a snapshot. We choose a lower backward rate on the
disk for patch control there. No cone estimate is needed (`Angle` on ∅). -/
lemma flow (hj : j ≤ x.d.J) (s : x.d.Snapshot x.E j (F t)) :
    ∃ l n, (x.q j).Angle (x.d.Q ^ 100) ∅ F t l n ∧ ∀ v ∈ x.disk, n v = x.D j := by
  have raw (v) : ∃ l n, l ≤ x.M j ∧ n ≤ x.M j ∧ l * n = x.M j * x.D j ∧
      (x.d.wheel j).Warp 0 (x.d.place x.E v) x.d.P l n ∧ (v ∈ x.disk → n = x.D j) := by
    have p : x.d.w.K ^ j ≤ x.d.P :=
      (pow_le_pow_right₀ h.twin.K_ge hj).trans h.extras.2.2
    by_cases core : v ∈ x.disk
    · refine ⟨x.M j, x.D j, le_rfl, by pay [h.pair j], rfl, ?_, fun _ => rfl⟩
      rw [h.root core]
      exact ((h.ward.spine j).warp _ (h.traversal core) 0).mono p
    · obtain ⟨l, n, fl, bn, len, -, warp⟩ := h.twin.warp (fun _ => 0) j (x.d.place x.E v)
      rw [mul_pow] at len
      rw [rollAng_zero_angle] at warp
      exact ⟨l, n, fl, bn, len, (warp 0).mono p, fun e => (core e).elim⟩
  choose l n fl bn len warp active using raw
  have rate : (x.q j).Rates ∅ l n :=
    ⟨fl, bn, fun v => (len v).trans (div_inv_eq_mul ..).symm, fun _ e => e.elim⟩
  exact ⟨l, n, h.angle (h.ordered j) h.proper
    h.entry.bound rate warp
    (fun _ _ e => e.elim) s, active⟩

lemma tip_norm (v : R3) : DifferentiableAt ℝ (x.d.crown x.E) v ∧
    ‖fderiv ℝ (x.d.crown x.E) v‖ ≤ x.d.Q ^ 100 * x.top := by
  let G := (x.E.freeze 1).trans (x.d.roll x.d.J)
  obtain ⟨l, n, a, -⟩ := h.flow (F := G) (t := 0) le_rfl
    (h.wound_snap _ _)
  have d := (G.diff 0 v).hasFDerivAt.const_smul x.d.roof⁻¹
  refine ⟨d.differentiableAt, ?_⟩
  change ‖fderiv ℝ (x.d.roof⁻¹ • G 0) v‖ ≤ _
  rw [d.fderiv, norm_smul]
  change _ * ‖G.D 0 v‖ ≤ _
  pay [h.large, (a.warp v).pos_l, (a.warp v).norm_D, h.room, (show l v ≤ x.top from a.forward v)]

lemma space : 0 < x.r.aperture := by unfold Rig.aperture; pay [h.radii]

lemma bearing (side : x.r.side (F t)) (snap : ∃ j ≤ x.d.J, x.d.Snapshot x.E j (F t)) :
    Carry.Bearing x.p x.r x.S F t := by
  obtain ⟨j, hj, s⟩ := snap
  obtain ⟨_, _, a, active⟩ := h.flow hj s
  have m : (x.q j).m ≤ x.top := pow_le_pow_right₀ h.twin.one_le_m hj
  exact h.toCheque.bearing a side rfl (by pay [h.cash, m, h.size.h_pos])
    (by pay [h.cash])
    (fun v hv => (active v (mem_closedBall_zero_iff.mpr (by pay [hv, h.space]))).trans
      (inv_inv _).symm)

/-- A tip move yields a ticket, with global characterization at the endpoint. -/
lemma ticket {G} (v : x.d.Voyage x.r (1 / 3) (1 / 2) x.E F G) :
    Carry.Ticket x.p x.r x.S G := by
  refine ⟨Rig.Seal.mono h.good v.sealed (by pay [h.cash]), v.switch, ?_, ?_⟩
  · exact fun t ht => h.bearing ((h.good.supp v.sealed) t) (v.outward ht)
  · exact fun t ht => h.bearing ((h.good.supp (Rig.Seal.reverse h.good v.sealed)) t)
      (v.returning (show 1 / 2 ≤ 0 + 1 - t by linarith))

lemma chart {v} (hv : v ∈ x.disk) : (x.d.crown x.E) v = volumeCoordinates (x.lifted v) := by
  have static : x.d.wheel x.d.J 0 = x.d.wheel x.d.J 1 := by
    calc
      _ = (x.d.wheel x.d.J).freeze 1 0 := by rw [Spool.wheel, freeze_endpoints]
      _ = _ := rfl
  rw [Spool.crown, Spool.wound, Spool.roll, Function.comp_apply, dilate_apply _ h.dil.ne',
    ← Spool.place, h.root hv, static]
  have eq : x.d.wheel x.d.J 1 (volumeCoordinates (x.entry v)) =
      (x.d.w.L : ℝ) ^ x.d.J • volumeCoordinates (x.lifted v) :=
    (h.ward.spine _).placed _ (h.traversal hv)
  rw [eq, smul_smul x.d.δ]
  exact inv_smul_smul₀ (one_pos.trans_le h.room.1).ne' _

/-- Unwrapped longitude after winding; `0.06 T` for the gap center,
`ρ` for one turn. -/
lemma longitude (v) :
    (x.lifted v) 2 = x.O.symm v 2 / x.ρ - 0.06 * x.T / x.ρ := by
  rw [lifted, Function.comp_apply, (h.ward.spine _).longitude]
  change x.top * (x.d.δ⁻¹ * x.O.symm v 2 + -(0.06 * x.T / x.d.δ)) = _
  have a : x.ρ ≠ 0 := by pay [h.cash]
  have b : x.top ≠ 0 := by pay [h.cash]
  rw [h.dims.2.2.2.2.2]
  field_simp
  ring

/-- At fixed longitude, within the disk chart,
transverse displacements are taken to transverse displacements multiplied
by `scale`, even within the transition region. -/
lemma chord {v u} (hv : v ∈ x.disk) (hu : v + x.O u ∈ x.disk) (slice : u 2 = 0) :
    x.lifted (v + x.O u) = x.lifted v + x.scale • u := by
  have aff (z) : x.entry (v + x.O z) = x.entry v + x.d.δ⁻¹ • z := by
    rw [Arena.entry, Arena.entry, map_add, x.O.symm_apply_apply, smul_add, add_right_comm]
  have diff : x.entry (v + x.O u) - x.entry v = x.d.δ⁻¹ • u := by
    rw [aff, add_sub_cancel_left]
  unfold lifted
  simp only [Function.comp_apply]
  rw [(h.ward.spine _).chord (p := x.entry v)]
  · rw [diff, smul_smul, scale, div_eq_mul_inv]
  · intro a ha
    rw [diff, smul_comm, ← aff]
    apply h.traversal
    have c := (convex_closedBall ..) hv hu (sub_nonneg.mpr ha.2) ha.1 (sub_add_cancel ..)
    rwa [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, ← map_smul] at c
  · simp [aff, slice]

end Good
end Arena

/-! ## The switch map in a large slide

At final winding depth our input aperture traversal lies in the
Twin zone. After the shear, the output-label point can be solved for
**within the same aperture chart with a little extra margin**, thanks
to the tip action preserving longitude and the transverse chord rule.
In particular one can afford a derivative bound on this whole region,
without paying for composition of two halves by generic derivative
estimates.
-/

namespace Arena

variable (x : Arena)
abbrev Fits := Carry.Pattern x.p x.r x.R x.ρ x.O

def tune (f : ℝ → ℝ) (z : ℝ) := x.scale * f (0.06 * x.T / x.ρ + z)
def nib (f : ℝ → ℝ) := Tip.act (x.tune f)

/-- Endpoint displacement in orientation coordinates. -/
def mark (f : ℝ → ℝ) (y : R3) := x.scale⁻¹ • lateral y (x.nib f 1 y)
def push (f : ℝ → ℝ) (v : R3) := x.mark f (x.d.crown x.E v)

abbrev Trip (f : ℝ → ℝ) (F : Motion) :=
  x.d.Voyage x.r (1 / 3) (1 / 2) x.E (x.nib f) F

namespace Good
variable {x} (h : x.Good) {f : ℝ → ℝ} (hf : x.Fits f)
include h hf

lemma jet (k z) : JetBoundAt k 2 ((x.G ^ 2)⁻¹) (x.tune f) z (x.scale * (5 * x.R)) := by
  have at_z (y) : JetBoundAt k 2 ((x.G ^ 2)⁻¹) f y (5 * x.R) := by
    have a := (hf.jet k y).shrink (show x.G⁻¹ ≤ _ by pay [h.cash, h.price.1, h.price.2])
    refine ⟨a.smooth, ?_⟩
    rw [jetNorm_eq, sq, mul_inv_rev]
    refine (add_le_add (hf.size y) ((jetSeminorm_shrink (by pay [h.cash]) (by pay [h.cash])).trans
      (show _ ≤ x.R by pay [a.hle, h.cash, h.price.2]))).trans ?_
    linarith
  exact (((at_z _).shift).const_smul x.scale).weaken
    (by rw [Real.norm_eq_abs, abs_of_pos h.room.2.2.1])

lemma cut : Tip.Cut ((x.G ^ 2)⁻¹) (x.scale * (5 * x.R)) (x.tune f) where
  jet := h.jet hf
  per z := by unfold tune; rw [← add_assoc, hf.per]
  pos := by pay [h.cash]
  room := by pay [h.cash]
  size := by pay [h.cash, h.room, h.extras, Tip.le_C]

lemma exists_trip : ∃ F, x.Trip f F := by
  have fare : Fare (1 / 3) (1 / 2) := by constructor <;> norm_num
  have c := h.cut hf
  exact ⟨_, h.voyage h.good h.entry fare h.does c.move c.supp
    (c.bound (Q := x.G ^ 4) (by pay [h.cash, h.extras, Tip.le_C]))
    (one_pos.trans_le h.room.1)
    (by pay [h.cash, h.room, h.radii]) (by pay [h.cash, h.room])⟩

lemma mark_jet (v) : JetBoundAt 1 2 ((x.G ^ 3)⁻¹) (x.mark f) v (x.r.scope / 2) := by
  have c' := h.cut hf
  have a := h.cash
  have c := And.intro Tip.le_C h.extras.1
  have i := c'.lateral_jet v
  refine (((i.const_smul x.scale⁻¹).shrink (by pay [a, c])).weaken ?_)
  pay [a, c, h.room]

lemma push_norm (v) : ‖x.push f v‖ ≤ x.r.scope / 2 :=
  (h.mark_jet hf _).norm_le

lemma push_deriv (v) : DifferentiableAt ℝ (x.push f) v ∧
    ‖fderiv ℝ (x.push f) v‖ ≤ x.S / (2 * x.ρ) := by
  have m := h.mark_jet hf (x.d.crown x.E v)
  have tt := h.tip_norm v
  have d := (m.smooth.differentiableAt (by simp)).hasFDerivAt.comp v
    tt.1.hasFDerivAt
  change DifferentiableAt ℝ (x.mark f ∘ _) _ ∧ ‖fderiv ℝ (x.mark f ∘ x.d.crown x.E) v‖ ≤ _
  refine ⟨d.differentiableAt, ?_⟩
  rw [d.fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le ..).trans ?_
  pay [h.cash, h.room, h.dims, tt.2, m.fderiv_le (by pay [h.cash]) le_rfl]

variable {F : Motion} (g : x.Trip f F)
include g

omit hf in
lemma through {v u : R3} (hv : ‖v‖ ≤ 2 * x.r.aperture)
    (slice : u 2 = 0) (size : ‖u‖ ≤ x.r.scope / 2)
    (step : x.nib f 1 (volumeCoordinates (x.lifted v)) =
      volumeCoordinates (x.lifted v + x.scale • u)) :
    F 1 v = v + x.O u := by
  have p : v ∈ x.disk := mem_closedBall_zero_iff.mpr (by pay [hv, h.space])
  have r : v + x.O u ∈ x.disk := by
    refine mem_closedBall_zero_iff.mpr ((norm_add_le ..).trans ?_)
    rw [x.O.norm_map]
    unfold Rig.aperture at *
    pay [hv, size, h.cash]
  apply g.inj
  rw [g.mirror, h.chart p, h.chart r, h.chord p r slice]
  exact step

/-- On this region, solve for the endpoint image by matching transverse
chords. The input doesn't have to be in either room core. -/
lemma push_eq {v} (hv : ‖v‖ ≤ 2 * x.r.aperture) :
    F 1 v = v + x.O (x.push f v) := by
  refine h.through g hv ?_ (h.push_norm hf v) ?_
  · simp [push, mark, lateral, unitVec]
  · have s : v ∈ x.disk := mem_closedBall_zero_iff.mpr (by pay [hv, h.space])
    have hp : x.lifted v ∈ x.w.zone :=
      (h.ward.spine _).image (h.traversal s)
    rw [push, mark, smul_inv_smul₀ h.room.2.2.1.ne', h.chart s]
    exact (h.cut hf).longitude (h.ward.level hp)

lemma slope (v) (hv : ‖v‖ ≤ x.r.aperture) :
    ‖F.D 1 v‖ ≤ x.r.pay.P / x.ρ := by
  have near : v ∈ ball (0 : R3) (2 * x.r.aperture) :=
    mem_ball_zero_iff.mpr (by pay [h.space, hv])
  have d := h.push_deriv hf v
  have φ := (hasFDerivAt_id v).add (x.O.hasFDerivAt.comp v d.1.hasFDerivAt)
  have eq : F 1 =ᶠ[𝓝 v] id + x.O ∘ x.push f := by
    filter_upwards [isOpen_ball.mem_nhds near] with y hy
    exact h.push_eq hf g (mem_ball_zero_iff.mp hy).le
  rw [Motion.D, (φ.congr_of_eventuallyEq eq).fderiv]
  refine (norm_add_le ..).trans ?_
  rw [ContinuousLinearMap.norm_id]
  refine (add_le_add le_rfl
    (x.O.toLinearIsometry.norm_toContinuousLinearMap_comp.le.trans d.2)).trans ?_
  pay [h.cash]

/-- Left of the transition we are in the first room, receiving the shear. -/
lemma donor (v : R3) (hv : ‖v‖ ≤ x.r.aperture) (left : x.O.symm v 2 ≤ 0.03 * x.T) :
    F 1 v = v + f (x.O.symm v 2 / x.ρ) • x.O (unitVec 0) := by
  have r : v ∈ x.disk := mem_closedBall_zero_iff.mpr (by pay [hv, h.space])
  have band : (x.lifted v) 2 ≤ -1 := by
    rw [h.longitude, ← sub_div, div_le_iff₀ (by pay [h.cash])]
    linarith only [left, show x.ρ ≤ 0.03 * x.T by pay [h.cash, h.dims]]
  rw [← map_smul]
  refine h.through g (by pay [h.space, hv]) (by simp [unitVec]) ?_ ?_
  · rw [norm_smul, norm_unitVec, mul_one]
    exact (hf.size _).trans (by pay [h.cash])
  · obtain ⟨a, b⟩ := (h.divide v r).1 band
    have core : x.lifted v ∈ ctube (1 / 2) (1 / 2) :=
      ⟨a.trans (by norm_num), b.trans (by norm_num)⟩
    rw [nib, (h.cut hf).shift _ core, tune, h.longitude, add_sub_cancel, smul_smul]

/-- Right of the transition we are in the second room,
outside the support of the tip motion. -/
lemma dormant (v : R3) (hv : ‖v‖ ≤ x.r.aperture) (right : 0.09 * x.T ≤ x.O.symm v 2) :
    F 1 v = v := by
  have r : v ∈ x.disk := mem_closedBall_zero_iff.mpr (by pay [hv, h.space])
  have band : 1 ≤ (x.lifted v) 2 := by
    rw [h.longitude, ← sub_div, le_div_iff₀ (by pay [h.cash])]
    linarith only [right, show x.ρ ≤ 0.03 * x.T by pay [h.cash, h.dims]]
  have off : 1 < volumeCoordinates (x.lifted v) 0 := by
    have a : |x.lifted v 0 - 4| ≤ 0.4 := ((h.divide v r).2 band).1
    change 1 < x.lifted v 0
    linarith [(abs_le.mp a).1]
  apply g.inj
  rw [g.mirror, h.chart r]
  exact (h.cut hf).narrow 1 _ (fun hx => off.not_ge ((le_abs_self _).trans hx.2))

lemma twin_slide : Carry.Twin x.p x.r x.R x.ρ x.T x.O f (Carry.map x.p F) := by
  refine ⟨h.runs (h.ticket g) ?_ (h.slope hf g), ?_, ?_⟩
  · intro v hv
    rw [h.push_eq hf g (by pay [hv, h.space]), add_sub_cancel_left, x.O.norm_map]
    exact h.push_norm hf v
  · exact fun v hv left => ((h.near (h.ticket g) hv).eq_of_nhds).trans (h.donor hf g v hv left)
  · exact fun v hv right => ((h.near (h.ticket g) hv).eq_of_nhds).trans (h.dormant hf g v hv right)

omit g in
lemma slides : ∃ yaw,
    Carry.Twin x.p x.r x.R x.ρ x.T x.O f yaw ∧
    Carry.Twin x.p x.r x.R x.ρ x.T x.O (-f) yaw.symm := by
  have neg : x.Fits (-f) :=
    ⟨hf.wide, hf.det, fun z => congrArg Neg.neg (hf.per z), fun k z => (hf.jet k z).neg,
      fun z => (abs_neg _).trans_le (hf.size z)⟩
  obtain ⟨F, g⟩ := h.exists_trip hf
  obtain ⟨G, g'⟩ := h.exists_trip neg
  refine ⟨_, h.twin_slide hf g, ?_⟩
  rw [h.mirrored (h.ticket g) (h.ticket g')]
  · exact h.twin_slide neg g'
  funext v
  apply g.inj
  have id : x.nib f 1 ∘ x.nib (-f) 1 = id := by
    rw [nib, nib, ← (h.cut hf).add (h.cut neg),
      show x.tune f + x.tune (-f) = 0 by ext; simp [tune], Tip.zero]
  rw [Function.comp_apply, g.mirror, g'.mirror]
  exact congrFun id _

end Good
end Arena

/-! ## Picking the two-room apparatus

We can largely fix it throughout a pocket: choose a standard
quality parameter `k` so that the exponential overheads will
fit the aperture margin. In particular the small traversing
ball is a fixed ball. Winding depth and dilation respond to each
pitch request.
-/

structure Crew where
  twin : Twin
  w : Ward
  k : ℕ
  W : ℝ
  y : ℝ
  r : ℝ
  C : ℝ

namespace Crew
variable (c : Crew)

structure Ready : Prop where
  high : 1 ≤ c.C
  hatch : Hatch c.C
  quality : 0 < c.k
  twin : c.twin.Law c.k
  ward : c.w.Law c.twin c.W
  width : 0 < c.r
  traverse : ∀ v ∈ closedBall (!₂[2, c.y, 0] : R3) c.r,
    v ∈ c.w.zone ∧ ∀ j : ℕ,
      ((c.twin.m : ℝ) ^ j * v 2 ≤ -1 → c.w.spine j v ∈ ctube 0.4 0.4) ∧
      (1 ≤ (c.twin.m : ℝ) ^ j * v 2 → c.w.spine j v - Twin.location true ∈ ctube 0.4 0.4)

structure Hired (p : Cell) (r : Rig) (G Q S R : ℝ) : Prop
    extends c.Ready, Carry.Cheque p r G Q S R where
  cheap :
    c.W ≤ r.margin ∧ 10 ^ 8 * Tip.C ≤ r.margin ∧ c.C ≤ r.margin ∧
    c.r⁻¹ ≤ r.margin ∧ (c.twin.m : ℝ) ≤ r.margin ∧ (c.twin.L : ℝ) ≤ r.margin
  cheap_pow : p.V ≤ r.margin ^ c.k

namespace Hired
variable {c} {p : Cell} {r : Rig} {G Q S R : ℝ} (h : c.Hired p r G Q S R)
include h

lemma depth {ρ} (lo : p.h / G ≤ ρ) (hi : ρ ≤ p.h * G) :
    ∃ (δ : ℝ) (J : ℕ), δ = ρ * (c.twin.m : ℝ) ^ J ∧
      r.scope * r.margin ^ 3 ≤ δ ∧ δ ≤ r.scope * r.margin ^ 4 ∧
      (c.twin.L : ℝ) ^ J ≤ r.margin ∧ c.twin.K ^ J ≤ r.margin := by
  have pos : 0 < ρ := by pay [lo, h.facts]
  have d : 3 ≤ (c.twin.d : ℝ) := by exact_mod_cast h.twin.d_large
  have m : 1 < (c.twin.m : ℝ) := by rw [Twin.m, Nat.cast_pow]; pay [d]
  obtain ⟨j, a, b⟩ := exists_nat_pow_near
    (show 1 ≤ r.scope * r.margin ^ 3 / ρ by pay [h.radii, h.facts, pos, hi]) m
  have high : ρ * (c.twin.m : ℝ) ^ (j + 1) ≤ r.scope * r.margin ^ 4 := by
    rw [pow_succ]; pay [m, pos, h.radii, a, h.cheap]
  have top : (c.twin.m : ℝ) ^ (j + 1) ≤ r.margin ^ c.k := by
    refine le_trans ?_ h.cheap_pow
    pay [h.facts, h.radii, high, pos, lo]
  have cheap {x : ℝ} (pos : 1 ≤ x) (k : x ^ c.k ≤ c.twin.m) :
      x ^ (j + 1) ≤ r.margin := by
    apply le_of_pow_le_pow_left₀ h.quality.ne' (by pay [h.radii])
    rw [pow_right_comm]
    exact (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans pos) _) k _).trans top
  refine ⟨_, j + 1, rfl, ((div_lt_iff₀' pos).mp b).le, high, ?_,
    cheap h.twin.K_ge h.twin.K_small⟩
  apply cheap h.twin.one_le_L
  have b : 100 ≤ (c.twin.b : ℝ) := by exact_mod_cast h.twin.b_large
  have s : (c.twin.L : ℝ) ^ 3 = (c.twin.b : ℝ) ^ 2 := by exact_mod_cast h.twin.scale
  refine (pow_le_pow_left₀ (by positivity)
    (show (c.twin.L : ℝ) ≤ c.twin.b by pay [b, s, h.twin.one_le_L]) _).trans ?_
  exact_mod_cast h.twin.b_small

lemma arm {δ : ℝ} (low : r.scope * r.margin ^ 3 ≤ δ) (high : δ ≤ r.scope * r.margin ^ 4)
    {J : ℕ} (lift : (c.twin.L : ℝ) ^ J ≤ r.margin) :
    (Spool.mk c.twin J (r.margin ^ 3) Q δ).Armed r := by
  have jl : (J : ℝ) ≤ r.margin ^ 3 := calc
    _ ≤ (2 : ℝ) ^ J := by exact_mod_cast Nat.lt_two_pow_self.le
    _ ≤ (c.twin.L : ℝ) ^ J := by
      apply pow_le_pow_left₀ (by norm_num)
      exact_mod_cast ((by decide : 2 ≤ 10).trans h.twin.L_large)
    _ ≤ _ := by pay [lift, h.radii]
  have bare : (Spool.mk c.twin J (r.margin ^ 3) Q δ).Bare := by
    constructor
    all_goals dsimp; pay [jl, h.radii, low, high, h.budget, h.facts]
  refine bare.arm_drum h.does ?_ ?_ ?_
  · dsimp; pay [h.radii, high]
  · dsimp; pay [h.radii, h.facts, low, high]
  intro j hj
  let z := (c.twin.L : ℝ) ^ j
  have a : 1 ≤ z := one_le_pow₀ h.twin.one_le_L
  have b : z ≤ r.margin := (pow_le_pow_right₀ h.twin.one_le_L hj.le).trans lift
  have pz := one_pos.trans_le a
  have bound : (c.twin.M.dilate z).Bound (r.margin ^ 3) :=
    (h.ward.move.dilate a pz.ne' (abs_of_pos pz).le (by pay [a])).mono
      (by pay [a, b, h.radii, h.cheap, h.ward.P_ge])
  refine ⟨h.twin.move.dilate _, bound, (h.twin.supp.dilate_closedBall pz.le).mono
    (closedBall_subset_ball ?_)⟩
  dsimp
  pay [a, b, h.radii, h.cheap, h.twin.one_le_L]

lemma slides {O ρ f} (fit : Carry.Pattern p r R ρ O f) {T : ℝ}
    (l : 1 ≤ T) (u : T ≤ 40 * r.aperture) :
    ∃ yaw, Carry.Twin p r R ρ T O f yaw ∧ Carry.Twin p r R ρ T O (-f) yaw.symm := by
  have lo : p.h / G ≤ ρ := by pay [h.facts, h.price.1, h.price.2, fit.wide.1]
  have hi : ρ ≤ p.h * G := by pay [h.facts, h.price.1, h.price.2, fit.wide.2]
  obtain ⟨δ, J, pitch, low, high, lift, tax⟩ := h.depth lo hi
  let z := -(0.06 * T / δ)
  let port : R3 := !₂[2, c.y, z]
  let ref : R3 := !₂[2, c.y, 0]
  have d : 1 ≤ δ := by pay [h.radii, low]
  unfold Rig.aperture at u
  have zoom : |z| ≤ r.margin⁻¹ / 2 := by rw [abs_neg]; pay [low, u, l, h.radii]
  have y : |c.y| ≤ 1.1 := (h.ward.box ref
    (h.traverse ref (mem_closedBall_self h.width.le)).1).2
  have small : ‖port‖ ≤ 10 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change √(‖(2 : ℝ)‖ ^ 2 + (‖c.y‖ ^ 2 + ‖z‖ ^ 2)) ≤ 10
    pay [y, zoom, h.radii]
  obtain ⟨F, m, s, b, eq⟩ := h.hatch d fit.det small (abs_le.mp y).1
  obtain ⟨g, b', e⟩ := h.does.act m
    (s.mono ((ball_subset_ball
      (by pay [h.cheap, h.high, high, d, h.radii])).trans ball_subset_closedBall))
    (b.mono (by pay [h.cheap, h.high, high, d, h.radii, h.facts]))
  let x : Arena :=
    ⟨p, r, G, S, R, ρ, O, T, ⟨c.twin, J, r.margin ^ 3, Q, δ⟩, r.cmd F, c.w, c.k, c.W, c.y⟩
  suffices a : x.Good from a.slides fit
  have norm (v) (hv : v ∈ x.disk) : ‖v‖ ≤ 4 * (r.scope * r.margin) :=
    mem_closedBall_zero_iff.mp hv
  have near (v) (hv : v ∈ x.disk) : x.entry v ∈ closedBall ref c.r := by
    rw [mem_closedBall, dist_eq_norm_sub]
    change ‖δ⁻¹ • O.symm v + port - ref‖ ≤ _
    rw [add_sub_assoc,
      show port - ref = z • unitVec 2 by ext i; fin_cases i <;> simp [port, ref, unitVec]]
    refine (norm_add_le ..).trans ?_
    rw [norm_smul, O.symm.norm_map, norm_smul, norm_unitVec]
    pay [low, h.radii, norm v hv, zoom, h.cheap, h.width]
  refine ⟨h.toCheque, h.arm low high lift, h.twin, h.ward,
    ⟨h.cheap.2.1, lift,
      tax.trans (show r.margin ≤ r.margin ^ 3 by pay [h.radii])⟩,
    ⟨l, lo, hi, low, high, pitch⟩, fit.det, ⟨g, b'⟩, ?_,
    fun v hv => (h.traverse _ (near v hv)).1, ?_⟩
  · intro v hv
    exact (congrFun e v).trans (eq v (by pay [low, h.radii, norm v hv]))
  · intro v hv
    have longitude : (x.lifted v) 2 = (c.twin.m : ℝ) ^ J * (x.entry v) 2 :=
      (h.ward.spine J).longitude _
    rw [longitude]
    exact (h.traverse _ (near v hv)).2 J

/-- For a shear across the whole aperture we can just center the gap
past the aperture. -/
lemma all : Carry.Ordinary p r R ∧ Carry.Twins p r R := by
  have fit : R ≤ 40 * r.aperture := by unfold Rig.aperture; pay [h.radii, h.drum]
  refine ⟨?_, fun pat _ ht => h.slides pat ht.1 (ht.2.trans fit)⟩
  intro ρ O f pat
  obtain ⟨yaw, a, -⟩ := h.slides pat (h.drum.1.trans fit) le_rfl
  refine ⟨_, a.toRuns, fun x hx _ => a.donor _ hx ?_⟩
  exact (le_abs_self _).trans (((O.symm x).norm_apply_le 2).trans
    ((O.symm.norm_map _).le.trans (by linarith [norm_nonneg x])))

end Hired
end Crew

open Analysis.AsymptoticField

lemma recruit
    [Scale] {p r R a g s b} (h : PocketScale p r R a g s b)
    (hg : 3000 * a ≤ g) :
    Ev i, Carry.Ordinary (p i) (r i) (R i) ∧ Carry.Twins (p i) (r i) (R i) := by
  obtain ⟨z, pos, floor⟩ := h.margin
  obtain ⟨exp, poly⟩ := polyGrowth_iff_le_scalePower.mp h.poly
  obtain ⟨k, khigh⟩ := exists_nat_gt (max 0 (exp / z))
  obtain ⟨C, large, hatch⟩ := hatch
  obtain ⟨t, w, W, law, ward, y, d, width, traverse⟩ := exists_traversal k
  let c : Crew := ⟨t, w, k, W, y, d, C⟩
  have ready : c.Ready :=
    ⟨large, hatch, by exact_mod_cast ((le_max_left ..).trans_lt khigh),
      law, ward, width, traverse⟩
  have paid := h.margin_ge
  filter_upwards [h.fund, h.within, h.speed, h.radius, h.base, floor, poly,
    paid W, paid (10 ^ 8 * Tip.C), paid C, paid d⁻¹, paid t.m, paid t.L]
    with i n within speed radius base low high cu tip fee band m l
  suffices H : c.Hired (p i) (r i) (scalePower g i)
    (scalePower (s / 10 ^ 6) i) (scalePower s i) (R i) from H.all
  refine ⟨ready, ⟨n, ?_, radius.1, within⟩,
    ⟨cu, tip, fee, band, m, l⟩, ?_⟩
  · unfold Carry.price
    have cap : scalePower a i ^ (3000 : ℝ) ≤ scalePower g i :=
      (Asymptotic.Npow_mul_left_apply ..).symm.trans_le (scalePower_mono hg i)
    constructor <;> pay [n.facts, radius.1, radius.2, speed.1, speed.2, base, cap]
  · exact (le_abs_self _).trans (high.trans
      ((scalePower_mono ((div_lt_iff₀' pos).mp ((le_max_right ..).trans_lt khigh)).le i).trans (by
        rw [scalePower_mul_natCast, Pi.pow_apply]; exact pow_le_pow_left₀
          (scalePower_pos _ _).le low _)))

public theorem Carry.ordinary : ForPockets Carry.Ordinary := by
  refine ⟨3000, by norm_num, ?_⟩
  intro _ _ _ _ _ _ _ _ h hg
  exact (recruit h hg).mono fun _ => And.left

public theorem Carry.twins : ForPockets Carry.Twins := by
  refine ⟨3000, by norm_num, ?_⟩
  intro _ _ _ _ _ _ _ _ h hg
  exact (recruit h hg).mono fun _ => And.right

end VorticityPreparation.LocalizedVorticity.Lens

end

end OAI.MathematicalPhysics.NavierStokes
