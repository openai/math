module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Crown
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Console.Radiate
public import OAI.NumberTheory.Langlands.CAT0Line
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Stage

/-!
# The proto Stage from a crown and a broadcasting console

This step gives the anchor rail, including heater lock and identification
with zero-height rays for the incandescent displays.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open _root_.Filter Measurements Arith Selection Lab
open scoped SG _root_.Topology

variable [HaveSun] {U : UFrame ℕ} {B : Base} [Full B.R] {K : LabelKit}

namespace Console

section

variable (d : Console U B) (E : Finset Nat.Primes)

@[no_expose] def glow (s : Stock U) (a : ℝ) : B.R.generic (d.rig.row s) :=
  Classical.epsilon (d.Radiate E s a)

def mount (o : Loom K) (c : Crown U o.proto) : Stage B o where
  wide := d.rig.pull c.broad
  line A := d.glow E (c.shelf A)

lemma mount_line (o : Loom K) (c : Crown U o.proto) (A : Lab o.proto.kit) :
    (d.mount E o c).line A = d.glow E (c.shelf A) := rfl

lemma mount_gate (o : Loom K) (c : Crown U o.proto) {A X : Lab o.proto.kit}
    (e : Gate A X) :
    (d.mount E o c).proto.iso e = d.rig.iso (c.gate e) := rfl

lemma mount_mul (o : Loom K) (c : Crown U o.proto) (A X : Lab o.proto.kit) :
    (d.mount E o c).proto.mulIso A X =
      (d.rig.mulIso _ _).trans (d.rig.iso (c.mul A X)) := by
  let F := (d.mount E o c).wide
  change (F.mulIso (o.proto.enlarge A) (o.proto.enlarge X)).trans (F.iso (.id _)) = _
  rw [SGFun.iso_id, Row.Iso.trans_refl]
  rfl

end

namespace Broadcasting

variable [VerticalSystem] [TestAPI]
    {d : Console U B} {E : Finset Nat.Primes} {T : PlaceTower} {sch : Story.Schedule}
    (h : d.Broadcasting E T sch) {o : Loom K} {c : Crown U o.proto}
include h

omit h [HaveSun] in
private lemma sails (hc : c.On) (A) (a : ℝ) :
    (Grant.warmer (c.shelf A) a).Sailed E U.f (o.proto.labScale.rate A * a^2) :=
  Grant.sailed_warmer E c.belt _ _ (c.tendsto_inertia hc A)

lemma line (hc : c.On) (A) (a) :
    d.Radiate E (c.shelf A) a ((d.mount E o c).line A a) := by
  obtain ⟨x, hx, _⟩ := h.flag (sails hc A a)
    (Grant.paid_warmer _ _ _ _ _) (Grant.listed_warmer _ _)
  exact Classical.epsilon_spec (show ∃ _, _ from ⟨x,hx⟩)

lemma valid_mount (hc : c.On) : (d.mount E o c).Valid := by
  have hr := h.line hc
  have square (A a) := h.speed_snow (hr A a).projected (sails hc A a)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro A
    exact h.hot_unique (hr A 0) (h.hot_zero _)
  · intro A
    apply IsGeoLine.of_dist (√(o.proto.labScale.rate A))
    intro s t
    apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
    rw [mul_pow, sq_abs, Real.sq_sqrt (o.proto.labScale.rate_nonneg A), mul_comm]
    exact h.hot_square (c.tendsto_inertia hc A) (hr A s) (hr A t)

  · intro A a
    apply LMS.IsGauss₀.centered
    have sn := (square A a).2
    unfold Snow at sn
    erw [dist_comm] at sn
    exact sn
  · intro A X e a
    exact h.hot_unique (h.hot_wire (hr A a) (c.gate e)) (hr X a)
  · intro A X a
    erw [mount_mul, LMS.act_trans]
    exact h.hot_unique (h.hot_wire (h.hot_pair (hr A a) (hr X a)) (c.mul A X)) (hr (Lab.prod A X) a)
  · intro A X e he a b hb
    have eq : c.mul A X ≫₉ c.gate e = c.paired e ≫₉ c.mul A X := by
      simp [Crown.paired]
    dsimp only
    erw [mount_mul, mount_gate, LMS.act_trans,
      ← LMS.act_trans B.R.generic (d.rig.iso (c.mul A X)), ← SGFun.iso_seq, eq,
      SGFun.iso_seq, LMS.act_trans,
      h.hot_lock (hr A a) (hr X b) hb _ (c.lock e he)]
    rfl
  · intro A
    simpa using! (square A 1).1
  · intro A a
    rw [dist_comm]
    exact (square A a).2
  · intro A a
    apply le_antisymm
    · simpa using! h.cost (hr A a).projected (sails hc A a)
        (Grant.paid_warmer _ _ _ _ _) (Grant.listed_warmer _ _)
    · exact B.R.rowCost_nonneg (d.rig.neutral (c.shelf A)) _

end Broadcasting
end Console
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
