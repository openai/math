module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Config.SecondReady
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Arrivals -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.Resolution -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug.SecondRobustRegular -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.EpochCarrierDefs -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

-- internal

/-!
# The short linear evolution theorem for real data

On a full slab we can solve with **both**
high spatial control of the data and medium spacetime regularity.
This combines the regularity of the anchor itself
(automatic by prediction of seam data) and the use of the
IVP model at the anchor; we include force and profile controls.

Later we use the same theory for periodic return.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug

set_option autoImplicit false
set_option synthInstance.maxSize 512
noncomputable section

open Set
open Source (Config)

variable {c : Config}
namespace Play

/-- Solve on a full slab with state and trace estimates. -/
@[expose] public def Solve (p : Play c) (u : Feed ℝ) (v : State c) (free : Bool)
    (a : ℝ) (k : ℕ) (M : ℝ) : Prop :=
  ∃ x,
    p.LinWith free (Icc a (a+p.L)) u x ∧
    Snap.Agree (p.slice a) (p.linSnap u x a).ofReal v.decode ∧
    p.Reg (Icc a (a+p.L)) (5*c.W) x ∧
    ‖p.linTrace p.toStage (Icc a (a+p.L)) (4*c.W) x‖ ≤ M ∧
    ∀ t ∈ Icc a (a+p.L), ∃ w,
      p.Holds k t (p.linSnap u x t).ofReal w ∧ w.Bd k M

/-- On a full short slab based within the period, real bounded inputs
generate real solutions with estimates at every time. -/
@[expose] public def Short (p : Play c) (move : Bool) (B : Set (X 3)) (k : ℕ) (M : ℝ) : Prop :=
  ∀ (free : Bool), ∀ a ∈ p.block, p.Window free a (a+p.L) →
    ∀ (u : Feed ℝ) (v : State c) (r : ℝ),
      u.Reg (k+500) → u.Allowed move → u.Bound c B (k+500) r → v.Bd k r → v.Real →
      Solve p u v free a k (M*r)

end Play

-- begin internal

/-! ## Short linear flow estimate

First we isolate the solution estimate with a given majorant, and then
we test at majorants bigger than any moderate. -/

section
open scoped Sat.Tactic
open scoped Accelerate FastAdditive BoardMemo
open Filter Topology
open Play (Solve)
variable [c.Ready] {s : Stage} {K : Scale} {p : ℋ (Play c)}
    {m : Bool} {g : Game c} {a : ℋ ℝ}

def LimitCost (K : Scale) (M : ℋ ℝ) := Ev (0 < M) ∧ K.Negl M⁻¹

theorem LimitCost.bound {M : ℋ ℝ} (h : LimitCost K M)
    {x : ℋ ℝ} (hx : K.Modt x) : Ev (x ≤ M) := by
  evt [h.1, (hx.mul_negl h.2).cv.eventually (ge_mem_nhds zero_lt_one)] with h e
  exact (div_le_one h).mp (by rw [div_eq_mul_inv]; exact e)

theorem limitCost {P : ℋ (ℝ → Prop)} (K : Scale)
    (h : ∀ M : ℋ ℝ, LimitCost K M → Ev (P M)) :
    ∃ M : ℋ ℝ, K.Modt M ∧ Ev (0 < M ∧ P M) := by
  obtain ⟨b, hb⟩ := Scale.Negl.overspill
    (P := fun M : ℋ ℝ => Ev (0 < M → P M)) (f := fun M => M⁻¹) (K := K)
    (by sati) (fun M hM => Ev.imp_iff.mpr fun h' => h M ⟨h', hM⟩)
  have hm := K.pow_mag (-b)
  have hp := Ev.all (Real.rpow_pos_of_pos K.pos (-b))
  refine ⟨_, hm.bd.modt, hp.and (hp.mp (hb _ ?_))⟩
  simpa only [neg_neg] using hm.inv.bd

variable {k : ℕ}

namespace Game.Model
variable {F : ℋ (g.IVP a)} (h : g.Model K p a F)
include h

theorem solve (hk : c.r+1 ≤ k) (hr : k ≤ roof c g.h) {M : ℋ ℝ} (hM : LimitCost K M) :
    Ev (∀ v : g.Entry k, ∀ r : ℝ, ‖v‖ ≤ r →
      Solve p (v.1.send g.move) v.2.val g.free a k (M*r)) := by
  have f := h.low hk
  have hb : Ev (∀ t ∈ g.I a, ∀ v : g.Entry k, ∀ r : ℝ, ‖v‖ ≤ r →
      (F.push f t 0 v).1.val.Bd k (M*r)) := by
    refine Ev.forall_iff.mpr fun t => Ev.imp_iff.mpr fun ht => ?_
    obtain ⟨_, hm, op⟩ := (h.prop ht Scale.Negl.zero f.le).1
    evt [op, hM.bound (hm.add (h.slope ht).norm), h.center ht f] with op le e
    intro v r hv
    rw [e]
    have hx := v.2.has.bd.mono ((le_max_right ..).trans hv)
    have hl : ‖g.lower f.enter v‖ ≤ r := max_le ((le_max_left ..).trans hv)
      (hx.lower (Nat.cast_le.mpr f.enter)).norm_le
    have sm := (F.slope t (g.lower f.enter v)).has.bd.mono ((F.slope t).le_opNorm_of_le hl)
    refine ((op.bd hx).add (sm.lower (Nat.cast_le.mpr hr))).mono ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right le ((norm_nonneg _).trans hv)

  have ha : Ev (a ∈ g.I a) := Ev.all ⟨le_rfl, le_add_of_nonneg_right h.valid.pos.le⟩
  have hm := hM.bound ((h.display ha f).has (by decide)).2.norm
  evt [h.stage, h.tangent f h.refl, hb, hm, ha] with e ht hb hm ha
  intro v r hv
  unfold Solve
  rw [e]
  obtain ⟨x, hl, hreg, hsa, hx⟩ := ht v
  refine ⟨x, hl, hsa, hreg, ?_, ?_⟩
  · rw [(hx a ha).2]
    exact (le_max_right ..).trans ((F.push f a 0).le_of_opNorm_le_of_le hm hv)
  · intro t ht
    have b := hb t ht v r hv
    exact ⟨_, ⟨b.has, (hx t ht).1.fixed, (hx t ht).1.agree⟩, b⟩

end Game.Model

theorem Venue.estimate (hp : Venue K s p m) {B} (hB : Box B) (hk : Working c k) :
    ∃ M : ℋ ℝ, K.Modt M ∧ Ev (0 < M ∧ p.Short m B k M) := by
  refine limitCost K fun M hM => ?_
  refine Ev.forall_finite.mpr fun free => ?_
  refine Ev.forall_iff.mpr fun a => Ev.imp_iff.mpr fun ha => Ev.imp_iff.mpr fun hw => ?_
  let g : Game c := ⟨s, B, k+500, m, free⟩
  have hg : g.Valid K p a :=
    ⟨hp, hB, by dsimp [g]; costs c [hk],
     ha.mp (hp.stage.mono fun e ha => show a ∈ s.block from e ▸ ha), fun e => hw.mono fun h => h.start e⟩
  obtain ⟨_, h⟩ := hg.model
  evt [h.solve hk.1 (by dsimp [g]; costs c [hk]) hM] with solve
  intro u v r hu ha hb hv hr
  let d : g.Entry k := (Drive.pack _ _ _ u, ⟨⟨v, hv.has⟩, HScale.Space.ext hr⟩)
  rw [← hb.send_pack hu.profile ha]
  exact solve d _ (max_le (hb.pack_le hu.profile) hv.norm_le)

omit [c.Ready] in
theorem Prepared.uniform (h : Prepared K s p) :
    ∃ M : ℋ ℝ, K.Modt M ∧ Ev (0 < M ∧ ∀ t, (p.state t).Bd (high c) M) := by
  refine limitCost K (P := fun M => ∀ t, (p.state t).Bd (high c) M) fun M hM => ?_
  refine Ev.forall_iff.mpr fun t => ?_
  evt [(h.state t).has, hM.bound (h.state t).norm] with hx hb
  exact hx.bd.mono hb

namespace Play.Host
variable {p : Play c} (hp : p.Host)
include hp

theorem venue (K : Scale) (ho : m = true → p.CanTune) : Venue K p.toStage p m := by
  have h : p.Out m := by cases m; exact hp.out; exact ho rfl
  obtain ⟨δ, hδ⟩ := h
  exact ⟨PolyHost.of_const hp K, δ, (K.const_bd _).modt, Ev.all hδ⟩
end Play.Host
end

-- end internal

/-! ## Ordinary results -/

namespace Play.Host
variable [c.Ready] {p : Play c} (hp : p.Host)
include hp

public theorem short {B : Set (X 3)} (hB : Box B) {k : ℕ} (hk : Working c k)
    {move : Bool} (ho : move = true → p.CanTune) :
    ∃ M, 0 < M ∧ p.Short move B k M := /-impl-/
  let ⟨_, _, h⟩ := (hp.venue Ep.K ho).estimate hB hk
  Ev.const_iff.mp (h.mono fun h => ⟨_, h⟩)

/-- High data also at nonseam slices. -/
public theorem data_high (t : ℝ) : p.HasData (high c) t := /-impl-/
  (Ev.const_iff.mp (PolyHost.of_const hp Ep.K).prepare.rolls).hasData t

public theorem state_bound : ∃ M, ∀ t, (p.state t).Bd (high c) M := /-impl-/
  let ⟨_, _, h⟩ := (PolyHost.of_const hp Ep.K).prepare.uniform
  Ev.const_iff.mp (h.mono fun h => ⟨_, h.2⟩)

end Play.Host

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Aug
