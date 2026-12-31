module

public import OAI.NumberTheory.Langlands.BlochKato.SW.Strike
public import OAI.NumberTheory.Langlands.BlochKato.CurveBasic

/-!
# Admission of strikes as thermal tilts

At any mesh containing the fork rays. First make the diagonal shifts,
then across the stop one can relay.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SW

open scoped Classical RealInnerProductSpace

namespace Fork

def Both (f : Fork) (m : Mesh) := ∀ i, f.ray i ∈ m.rays

namespace Both

variable {f : Fork} {m : Mesh} (h : f.Both m)

def idx (i : Bool) : m.Index := ⟨_, h i⟩

def hat (i : Bool) : Curve m :=
  (f.mul (f.z i) / f.z i) • Curve.tent (h.idx i)

def lift : Curve m := f.δ • (h.hat false - h.hat true)

@[simp] lemma hat_eval (i : Bool) (x) : (h.hat i).eval x = f.hat i x := by
  simp [hat, idx, Fork.hat]

@[simp] lemma lift_eval (x) : h.lift.eval x = f.lift x := by simp [lift, Fork.lift]

lemma hat_inner (i j : Bool) :
    ⟪h.hat i, h.hat j⟫ = min (f.z i) (f.z j) / (f.z i * f.z j) := by
  rw [hat, real_inner_smul_left, Curve.inner_tent_left, hat_eval, Fork.hat,
    ← f.min_flip (f.z_pos i) (f.z_pos j)]
  simp only [idx, ray]
  rw [min_comm]
  ring

lemma hat_inner_self (i : Bool) : ⟪h.hat i, h.hat i⟫ = 1 / f.z i := by
  have := f.z_pos i
  rw [hat_inner, min_self]; field_simp

lemma lift_pair :
    h.lift.pair h.lift = f.δ ^ 2 * (1 / f.s - 1 / f.y) := by
  have e : ⟪h.hat false, h.hat true⟫ = 1 / f.y := by
    have := f.spos
    have := f.ypos
    rw [hat_inner, show f.z false = f.s from rfl, show f.z true = f.y from rfl,
      min_eq_left f.ylarger.le]
    field_simp
  rw [Curve.pair_eq_inner, lift, real_inner_smul_left, real_inner_smul_right,
    inner_sub_left, inner_sub_right, inner_sub_right, hat_inner_self, hat_inner_self,
    real_inner_comm (h.hat false), e]
  simp [z]
  ring

def range : Tilt.Range m := ⟨h.idx true, !f.low⟩

@[simp] lemma thru (j : m.Index) : h.range.thru j ↔ f.Early j.val := by
  change (if (!f.low) then f.flip f.y ≤ j.val else j.val ≤ f.flip f.y) ↔ f.flip j.val ≤ f.y
  cases hl : f.low <;> simp [flip, hl]
  exact inv_le_comm₀ f.ypos j.pos

lemma linear {g} (l : f.Linear g) : h.range.Linear (fun j => g j.val) := by
  obtain ⟨c, l⟩ := l
  refine ⟨c, fun j hj => ?_⟩
  dsimp only
  rw [← f.wrap_wrap g j.pos, wrap, l _ (f.flip_pos j.pos) ((h.thru _).mp hj)]
  cases hl : f.low <;> simp [mul, flip, range, hl]
  · rw [mul_inv_cancel_left₀ j.pos.ne']
  · rw [mul_comm]

end Both
end Fork

namespace Press

open Lab Tilt

variable {A : Lab finiteKit} {P I : Type} {L : I → Lab finiteKit} [Fintype I]
  (r : Press P I) (S : Strike A L)
  {m : Mesh} (h : r.f.Both m)

def plan : Plan A m where
  I := I
  L := L
  p := S.first
  origin := S.origin
  diag := r.atLane (fun p => r.bump S p • h.hat (r.hit p)) 0

def relay : Relay (r.plan S h) :=
  ⟨r.i r.a, r.i r.c, h.range, h.lift, S.second⟩

lemma plan_post (j : m.Index) :
    (r.plan S h).post (S.factors m) j = r.post S j.val := by
  funext i
  change I at i
  have e : ((r.plan S h).origin i).depth (S.factors m) j = S.depth i j.val := by
    simp only [plan, Origin.depth, Strike.depth]
    cases (S.origin i).beam <;> rfl
  erw [Plan.post, e, post]
  simp only [plan]
  by_cases k : ∃ p, r.i p = i
  · obtain ⟨p, rfl⟩ := k
    rw [atLane_i, atLane_i, Curve.eval_smul, h.hat_eval]
    rfl
  · rw [atLane_of_not _ _ _ k, atLane_of_not _ _ _ k, Curve.eval_zero, add_zero]

lemma relay_valid (v : r.Valid S) : (r.relay S h).Valid (S.factors m) := by
  unfold relay Relay.Valid
  simp only [plan_post, Fork.Both.thru, Fork.Both.lift_eval]
  refine ⟨r.inj.ne r.ne, fun a b => ?_, v.same, fun j => v.equal_post j.pos, ?_,
    fun b hb => h.linear (v.linear _ hb),
    fun j hj => r.f.lift_zero j.pos (le_of_not_ge hj), ?_, ?_⟩
  · simp only [Prod.mk.injEq]
    exact (v.swap a b).symm
  · exact h.linear (g := fun x => r.post S x (r.i r.a))
      ⟨_, fun _ hx => v.linear_post _ (.inl rfl) hx⟩
  · apply r.f.lift_zero h.range.stop.pos
    change _ ≤ r.f.flip (r.f.flip r.f.y)
    rw [Fork.flip_flip]
  · exact r.f.lift_sign.imp (fun k j => k _ j.pos) (fun k j => k _ j.pos)

set_option backward.isDefEq.respectTransparency.types false in
lemma relay_tone (j : m.Index) :
    (r.relay S h).tone (S.factors m) j = r.tone S j.val := by
  simp only [relay, Relay.tone, Plan.tone, plan_post, Fork.Both.thru, Fork.Both.lift_eval]
  unfold tone
  split <;> rfl

variable [Fintype P]

set_option backward.isDefEq.respectTransparency.types false in
lemma relay_cost (rate : Lab finiteKit → ℝ) (N : ℝ)
    (hn : ∀ p, rate (L (r.i p)) = N) :
    (r.plan S h).normSq rate + (r.relay S h).normSq rate = r.twice S N := by
  simp only [Plan.normSq, Relay.normSq, relay, plan, twice, Fork.Both.lift_pair]
  rw [hn, Finset.mul_sum]
  congr 1
  symm
  apply Fintype.sum_of_injective _ r.inj
  · intro i hi
    rw [atLane_of_not _ _ _ hi, Curve.pair_eq_inner, inner_zero_left, mul_zero]
  · intro p
    rw [atLane_i, hn, Curve.pair_eq_inner, real_inner_smul_left, real_inner_smul_right,
      Fork.Both.hat_inner_self]
    ring

variable {r S}

include h in
lemma Valid.can (v : r.Valid S) (rate : Lab finiteKit → ℝ) (N : ℝ)
    (hn : ∀ p, rate (L (r.i p)) = N) :
    CanTilt rate S.base (S.factors m) (fun j => r.tone S j.val) (r.twice S N) :=
  ⟨r.plan S h, rfl, .inr ⟨_, r.relay_valid S h v, (funext (r.relay_tone S h)).symm,
    (r.relay_cost S h _ _ hn).le⟩⟩

end Press

end OAI.NumberTheory.Langlands.BlochKato.SW
