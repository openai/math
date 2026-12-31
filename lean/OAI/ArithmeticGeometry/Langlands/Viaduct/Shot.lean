module

public import OAI.ArithmeticGeometry.Langlands.Viaduct.Terms
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalAPI
public import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.Chamber
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.WindowEvalSize
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RedSp
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor

/-!
# A single shot and its normalized length function
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.Langlands

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open ArithmeticIntersections
open scoped Ac

/-- One prime, evaluation and duration, i.e. all we need in one shot
to get the length-valued PP system on reductions. -/
structure Shot (B : Base) where
  p : Nat.Primes
  e : (B.prime p).Eval
  d : ℝ
  pos : 0 < d

namespace Shot

variable {B : Base} (s : Shot B) {X Y : B.R.N}

@[implicit_reducible] def half : Shot B := { s with d := s.d / 2, pos := half_pos s.pos }

abbrev v := B.prime s.p

abbrev pp := redPP B s.p s.d

def raw : s.pp.toRawPP.Length :=
  (s.e.redLen (-s.d) 0).pull B.R.nIncl

/-- Length normalized by duration. -/
def r : s.pp.toRawPP.Length where
  val u := s.raw u / s.d
  bot := by simp
  add f u := by rw [← add_div, ← s.raw.add]

theorem width : Arith.width (-s.d) 0 = s.d := by simp [Arith.width, s.pos.le]

theorem mono : s.r.Mono :=
  fun _ _ _ h => div_le_div_of_nonneg_right
    ((s.e.redLen_mono _ _).pull B.R.nIncl h) s.pos.le

variable [B.R.NeutralTensor]

abbrev ten := redTensor B s.p s.d

abbrev sp (x : B.R.wires.pred X) : s.pp.pred X := reduce B s.p s.d x

theorem mass_eq_rank (B : Base) [B.R.NeutralTensor] (X : B.R.N) :
    B.R.wires.mass X = (B.R.ofN X).rank :=
  WireSys.mass_ofCategory B.R.G (B.R.ofN X).gen

theorem top (X : B.R.N) : s.r (⊤ : s.pp.pred X) = B.R.wires.mass X := by
  have a := s.e.redLen_top (-s.d) 0 (B.R.nIncl X)
  rw [s.width] at a
  rw [mass_eq_rank]
  exact (div_eq_iff s.pos.ne').mpr (a.trans (mul_comm ..))

theorem le_mass (u : s.pp.pred X) : s.r u ≤ B.R.wires.mass X :=
  (s.mono le_top).trans_eq (s.top X)

theorem cyl (Y : B.R.N) (u : s.pp.pred X) :
    s.r (s.ten.cyl Y u) = s.r u * B.R.wires.mass Y := by
  rw [redTensor_cyl, mass_eq_rank]
  change _ / _ = (_ / _) * _
  rw [div_mul_eq_mul_div]
  congr 1
  exact s.e.redLen_cyl (-s.d) 0 (A := B.R.nIncl X) (B.R.nIncl Y) u

end Shot

end OAI.ArithmeticGeometry.Langlands.Viaduct

/-!
## Rank measurements on frames taken one at a time
-/

namespace OAI.ArithmeticGeometry.Langlands.Viaduct

open ArithmeticIntersections Arith

namespace Shot

variable {B : Base} [B.R.NeutralTensor] (s : Shot B) {X Y : B.R.N}

/-- Measured rank overlap. -/
def pair (x y : B.R.wires.pred X) : ℝ := s.r (s.sp x ⊓ s.sp y)

/-- Excess of intersection for two cuts of a high wire. -/
def excess (x y : B.R.wires.pred X) : ℝ := s.pair x y - rk (x ⊓ y)

variable [s.v.canSpec.Good]

theorem sp_top : s.sp (⊤ : B.R.wires.pred X) = ⊤ :=
  s.v.canSpec.ppSp_top _ _ (A := B.R.nIncl X)

theorem sp_bot : s.sp (⊥ : B.R.wires.pred X) = ⊥ :=
  s.v.canSpec.ppSp_bot _ _ (A := B.R.nIncl X)

theorem map_sp (f : Mor X Y) (x : B.R.wires.pred X) :
    s.pp.map f (s.sp x) ≤ s.sp (B.R.wires.map f x) :=
  Specialization.Good.push_sp_le' (s := s.v.canSpec) _ _
    (B.R.ofN X) (B.R.ofN Y) f le_rfl

theorem sp_cyl (Y : B.R.N) (x : B.R.wires.pred X) :
    s.sp (B.R.wires.ten.cyl Y x) = s.ten.cyl Y (s.sp x) := by
  rw [← TensorPP.rect_top, B.R.wires_rect, redTensor_cyl]
  exact s.v.canSpec.sp_lft _ _ (B.R.ofN X) (B.R.ofN Y) x

theorem sp_mono : Monotone (fun x : B.R.wires.pred X => s.sp x) :=
  s.v.canSpec.sp_mono _ _ (B.R.ofN X)

variable [EvalRank]

theorem r_sp (x : B.R.wires.pred X) : s.r (s.sp x) = rk x := by
  have e := s.e.len_sp s.v.canSpec (-s.d) 0 (B.R.ofN X) x
  rw [s.width] at e
  exact (div_eq_iff s.pos.ne').mpr (e.trans (mul_comm ..))

theorem le_pair (x y : B.R.wires.pred X) : rk (x ⊓ y) ≤ s.pair x y := by
  rw [← s.r_sp]
  exact s.mono (le_inf (s.sp_mono inf_le_left) (s.sp_mono inf_le_right))

theorem excess_nonneg (x y : B.R.wires.pred X) : 0 ≤ s.excess x y :=
  sub_nonneg.mpr (s.le_pair x y)

theorem sp_dist (x y : B.R.wires.pred X) :
    s.r.dist (s.sp x) (s.sp y) ≤ dist x y := by
  rw [dist_eq_rdist, rdist_eq, RawPP.Length.dist]
  refine sub_le_sub ?_ (s.le_pair x y)
  rw [← s.r_sp]
  exact s.mono (sup_le (s.sp_mono le_sup_left) (s.sp_mono le_sup_right))

end Shot

end OAI.ArithmeticGeometry.Langlands.Viaduct
