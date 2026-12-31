module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.CastList
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.MenuRay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.SplitMotion

/-!
# Both sides balanced
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Entropy.Comparison _root_.Filter
open scoped PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

variable [Full B.R] {d : Press B}

open Press
variable {p : Nat.Primes}

variable [VerticalSystem] [HaveSun]

namespace Office

variable {o : Office d}

private def fake : Story.Schedule := ⟨fun _ => 1, fun _ => le_rfl, fun _ _ _ _ _ => 0⟩

omit [VerticalSystem] in
lemma ray_zero (rd : d.Ready) (i : d.c.Sky p) :
    o.ray i 0 = 0 := by
  unfold ray
  rw [LMS.Solar.map_zero]
  exact (rd.voice _ _).zero _

variable (o)

omit [VerticalSystem] [HaveSun] in
lemma Rpos : 0 < o.g.R := by
  unfold Show.R
  exact_mod_cast Finset.card_pos.mpr ⟨_,o.g.two⟩

omit [VerticalSystem] [HaveSun] in
lemma κpos : 0 < o.g.κ := pow_pos o.g.epos _

lemma plus_bound {x : o.P} (hx : IsScalarBound 0 x) :
    IsScalarBound 0 (o.plus x) :=
  dil_bound (cone_bound (d.hn_bound (E := o.E) fake o.A) (dil_bound hx o.Rpos.le))
    (div_pos o.g.zpos o.Rpos).le

variable [EvalRank]

lemma ray_rank (rd : d.Ready) (i : d.c.Sky p) {x : o.P} (hx : IsScalarBound 0 x) :
    rk (o.ray i x) = rk x := by
  have dis {x : o.P} (h : IsScalarBound 0 x) :
      dist (o.ray i x) 0 = dist x 0 :=
    rd.ray_dist_zero fake (E := {p}) ⟨p,by simp⟩ _ i x h
  have hb : IsScalarBound 0 ((B.prime p).canSun x) := by
    obtain ⟨a,ha⟩ := lattice x hx p
    exact (Place.exists_pt_iff _).mp ⟨a,ha⟩
  have sh : o.ray i (shift x 1) = shift (o.ray i x) 1 := by
    unfold ray
    rw [LMS.Solar.map_shift]
    exact (rd.voice _ _).shift _ hb _

  have a := congrArg (· ^ 2) (dis (hx.shift 1))
  rw [sh, BTMetric.dist_shift_left_sq, BTMetric.dist_shift_left_sq, dis hx,
    LMS.rk_zero, LMS.rk_zero,LMS.mass,LMS.mass] at a
  linarith

variable {o}

lemma Authorized.left_balanced (rd : d.Ready) (h : o.Authorized) :
    o.lhs.Balanced where
  pos := o.g.zpos
  tame := h.left
  rank _ i := by
    change rk (o.ray i (o.plus o.f)) = rk (o.ray i (o.plus o.y))
    rw [o.ray_rank rd i (o.plus_bound (split_bound h.f)),
        o.ray_rank rd i (o.plus_bound (split_bound h.y))]
    unfold plus
    simp only [dil_rank _ (div_pos o.g.zpos o.Rpos).le, cone_rank, dil_rank _ o.Rpos.le,
      h.frank,h.yrank]
  ref _ i := by
    dsimp only [Side.a0,lhs,rhs]
    rw [o.ray_rank rd i (dil_bound (split_bound h.f) o.g.zpos.le),
      dil_rank _ o.g.zpos.le, h.frank,mul_zero]

lemma Authorized.right_balanced (rd : d.Ready) (h : o.Authorized) :
    o.rhs.Balanced where
  pos := o.κpos
  tame := h.right
  rank _ i := by
    dsimp only [Side.a0,lhs,rhs]
    rw [o.ray_rank rd i (dil_bound (split_bound h.f) o.κpos.le),
      dil_rank _ o.κpos.le, h.frank,mul_zero, o.ray_rank rd i (split_bound h.y), h.yrank]
  ref _ i := by
    dsimp only [Side.a0,lhs,rhs]
    rw [o.ray_rank rd i (dil_bound (split_bound h.f) o.κpos.le),
      dil_rank _ o.κpos.le, h.frank,mul_zero]

end Office
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
