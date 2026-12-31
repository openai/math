module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.PadBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Projection
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import all OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Quot

/-!
# Broad epochs: projection onto thin fusion bundles
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Fuse

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}
variable {p : Nat.Primes} {u v w : ℝ} {X Y Z : Box L}
variable {A B : Tape P L} {D E : Box L}

open Jet

namespace Pad

variable [Ambient R] (ha : Pad A)
include ha
variable (hb : Pad B)
include hb
local notation:max "Sh" => sheet A B
local notation:max "Q₀" => Q A B D
local notation:max "ep" => q A B D
local notation:max "J" => wall A B D
local notation:max "r₀" => m B D


omit hb in
lemma ev_projection (hv : D.mass < v) :
    Projection (A.T v) (A.S D v) (A.ev D v) (A.evG D v).ker :=
  ⟨ha.ev_epic hv, rfl⟩

omit ha hb [Ambient R] in
private lemma chosen {S : R.Bundle} {K} (h : S.Rational K) :
    isQuot S K (chooseQuot S K) := by
  have ex : ∃ q, isQuot S K q := by
    refine ⟨⟨h.quotBundle,(S.sat K).proj⟩,Sb.proj_epic _,?_⟩
    change (S.map h.quotBundle _).ker = _
    rw [h.quotBundle_map, Sb.ker_proj]
  rw [chooseQuot, dite_eq_left ex]
  exact ex.choose_spec

lemma proj (X u) (hv : D.mass < v) :
    Projection (Sh X u v) (Q₀ X u v) (ep X u v) (J X u v) := by
  have h : (Sh X u v).Rational (J X u v) :=
    ha.slot.rational (hb.code (D.mass_pos.trans hv).le D) X u
  exact ⟨(chosen h).1,(chosen h).2⟩

lemma rank (X u) (hv : D.mass < v) :
    (Q₀ X u v).rank = r₀ * (A.S X u).rank := by
  have s : (Sh X u v).rank = (B.T v).rank * (A.S X u).rank := R.rank_tensor ..
  unfold m
  rw [(ha.proj hb X u hv).rank, s, ← hb.valid.rankS D v, (hb.ev_projection hv).rank,
    sub_mul]
  rw [wall, ha.slot.rank (hb.code (D.mass_pos.trans hv).le D).1]

lemma wall_price (D X : Box L) (u) (hv : 0 ≤ v) :
    (Sh X u v).rd (wall A B D X u v) =
      rk (B.evG D v).ker * (A.S X u).deg + A.mult * X.moment * (B.T v).rd (B.evG D v).ker := by
  have he := (ha.spec.thick (ha.setup.thick X u) (hb.code hv D)).degree
  have e : ((Port.slot X).S A u).coDeg ((Port.slot X).F (tag A) u X.profile) =
      (A.S X u).deg := by
    change (A.S X u).coDeg ((tag A).slotK ..) = _
    rw [ha.slot.bottom]
    simp [Bundle.coDeg]
  rw [ha.spec.slot_den, Bundle.d_bot, EReal.toReal_zero, sub_zero, e, Box.moment_profile] at he
  exact he

lemma deg (X u) (hv : D.mass < v) :
    (Q₀ X u v).deg =
      r₀ * (A.S X u).deg + A.mult * X.moment * (B.S D v).deg := by
  have h0 := (D.mass_pos.trans hv).le
  have s : (Sh X u v).deg = (B.T v).rank * (A.S X u).deg + (B.T v).deg * (A.S X u).rank := by
    rw [Bundle.rank_eq_rk, Bundle.rank_eq_rk]
    exact R.deg_tensor _ _
  unfold m
  rw [(ha.proj hb X u hv).degree, s, ha.wall_price hb D X u h0,
    ← hb.valid.rankS D v, (hb.ev_projection hv).rank, (hb.ev_projection hv).degree,
    (hb.valid.neutral h0).deg]
  ring

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
