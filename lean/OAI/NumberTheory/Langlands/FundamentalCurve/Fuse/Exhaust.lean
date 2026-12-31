module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Epis
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Tile
import OAI.NumberTheory.Langlands.Degree.CapacityRecovery
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map

/-!
# Exhaust a wall by loom threads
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

abbrev loom (A B : Tape P L) (u v : ℝ) := (B.T v).tensor (A.T u)

abbrev warp (A B : Tape P L) (D : Box L) (u v : ℝ) : (loom A B u v).Cut :=
  (jetSource (tag A)).sections (test P) u (B.T v) (B.evG D v).ker

/-- Evaluate the tape-width factor of loom onto sheet. -/
abbrev castOn (A B : Tape P L) (X : Box L) (u v : ℝ) :
    Mor (loom A B u v).obj (sheet A B X u v).obj :=
  (B.T v).obj ◁ₐ A.ev X u

abbrev thread (A B : Tape P L) (D X : Box L) (u v : ℝ) : (sheet A B X u v).Cut :=
  ((loom A B u v).map (sheet A B X u v) (castOn A B X u v)).push (warp A B D u v)

namespace Pad

open CategoryTheory.Langlands

variable [Ambient R] (ha : Pad A)
include ha
variable (hb : Pad B)
include hb
local notation:max "Sh" => sheet A B
local notation:max "Q₀" => Q A B D
local notation:max "ep" => q A B D
local notation:max "J" => wall A B D
local notation:max "r₀" => m B D

variable (D : Box L)

lemma thread_le (X) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thread A B D X u v ≤ wall A B D X u v := by
  have b := (ha.spec.lift (ha.setup.thick X u).fits).image_le (hb.code hv D).1 hu
  unfold thread loom sheet castOn
  rw [Bundle.map_tensor,Bundle.map_aid]
  exact le_sup_left.trans b


lemma thread_rank (X) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    rk (thread A B D X u v) =
      A.mult * ((B.T v).degree.capacity (B.evG D v).ker u -
        (B.T v).degree.capacity (B.evG D v).ker (u-X.mass)) := by
  unfold thread loom sheet castOn
  rw [Bundle.map_tensor,Bundle.map_aid,rk_push,gap]
  have c := (hb.code hv D).1
  rw [mul_sub]
  refine congrArg₂ (· - ·) (ha.sections.rk_sections hu c) ?_
  have e := ha.sections.rk_prior hu c X.profile
  rw [KernelSource.prior,ha.ker hu,Box.mass_profile,(tLeft_exact _).sub_ker] at e
  exact e

/-- Threads exhaust the wall. -/
lemma thread_exhaust (X) (hv : 0 ≤ v) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ w in atTop, gap (wall A B D X w v) (thread A B D X w v) ≤ ε := by
  have hy := hb.code hv D
  have hm := ha.valid.mult_pos
  have mp := mul_pos hm X.mass_pos
  have hbot : (B.T v).degree (B.evG D v).ker ≠ ⊥ := Bundle.d_ne_bot.mpr hy.2
  have t := (tendsto_atTop_add_const_right atTop (-X.mass) tendsto_id).eventually
    ((B.T v).degree.eventually_capacity_sub_le hbot (div_pos he mp))
  filter_upwards [t, eventually_ge_atTop 0] with w h hw
  specialize h w (add_le_of_nonpos_right (neg_nonpos.mpr X.mass_pos.le))

  simp only [id_eq, ← sub_eq_add_neg, sub_sub_cancel] at h
  rw [gap,inf_eq_right.mpr (ha.thread_le hb D X hw hv),
    ha.thread_rank hb D X hw hv,wall,ha.slot.rank hy.1,ha.valid.rankS]
  refine (sub_le_sub le_rfl (mul_le_mul_of_nonneg_left h hm.le)).trans ?_
  rw [← mul_assoc A.mult, mul_sub, mul_div_cancel₀ _ mp.ne']
  exact le_of_eq (by ring)


/-- To kill a wall, widen and check on threads (evaluated loom sections). -/
lemma kill_wall (hv : 0 ≤ v) {H : R.Bundle} (f : Mor (Sh X u v).obj H.obj)
    (he : ∀ᶠ w in atTop, ∃ (p : Nat.Primes) (K : R.Bundle)
      (g : Mor (Sh X w v).obj K.obj) (i : Mor H.obj K.obj),
      Tile f g ((B.T v).obj ◁ₐ A.radS p X u w) i ∧ (H.map K i).Monic ∧
      warp A B D w v ≤ ((loom A B w v).map K (castOn A B X w v ≫ₐ g)).ker) :
    wall A B D X u v ≤ ((Sh X u v).map H f).ker := by
  suffices gap (wall A B D X u v) ((Sh X u v).map H f).ker ≤ 0 by
    exact gap_nonpos.mp this
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨w,⟨p,K,g,i,h,mo,hg⟩,he,hw⟩ :=
    (he.and ((ha.thread_exhaust hb D X hv hε).and (eventually_ge_atTop u))).exists
  rw [Bundle.map_seq _ (Sh X w v),Mor.ker_seq,← Mor.push_le_iff] at hg
  rw [zero_add, ← mo.ker_seq, ← Bundle.map_seq, h.eq,
    Bundle.map_seq _ (Sh X w v), Mor.ker_seq, ← Mor.gap_gc]
  unfold sheet
  rw [Bundle.map_tensor,Bundle.map_aid, (ha.slot.radix (hb.code hv D).1 (ha.use p) hw X).2]
  exact (gap_anti_right hg _).trans he


lemma kill_warp (X) (hu : 0 ≤ u) (hv : D.mass < v) :
    warp A B D u v ≤ ((loom A B u v).map (Q A B D X u v)
      (castOn A B X u v ≫ₐ q A B D X u v)).ker := by
  rw [Bundle.map_seq _ (Sh X u v), Mor.ker_seq, (ha.proj hb X u hv).ker, ← Mor.push_le_iff]
  exact ha.thread_le hb D X hu (D.mass_pos.trans hv).le

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Fuse
