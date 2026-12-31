module

public import OAI.NumberTheory.Langlands.FundamentalCurve.FocusRoll
public import OAI.NumberTheory.Langlands.FocusArrow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Roll.RollMeter
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadTangent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.RankPP.Transport

/-!
# Meter for a rational chamber lens
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Focus

open scoped Ac
open ArithmeticIntersections Arith

theorem _root_.OAI.NumberTheory.Langlands.RankPP.gap_map_kernel {C : Ac} (S : RankPP C)
    {X Y : C} (a : Mor X Y) (x y : S.pred X) :
    gap x (y ⊔ S.pre a ⊥) = gap (S.map a x) (S.map a y) := by
  have h (z : S.pred X) : rk (S.map a z) = gap z (S.pre a ⊥) :=
    S.rk_map_eq_sub a z
  rw [gap_eq, gap_eq (S.map ..), ← PP.map_sup, h, h, gap_eq, gap_eq,
    sup_assoc, sub_sub_sub_cancel_right]

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {T W X : C}
variable {R : Arith} {F : TFun C R.B} {f : S.Emb (R.wireOver F)}

/-- Rational lens kernel at a wide width. -/
structure Frame (f : S.Emb (R.wireOver F)) (k : S.pred W) : Prop where
  pos : 0 < S.mass W - rk k
  rat : Bundle.Rational (F W) (f k)

variable {k : S.pred W}

namespace Frame

variable (j : Frame f k)

/-- Focus quotient in the arithmetic realization. -/
def Q : R.B := j.rat.quotBundle

def π : Mor (F W) j.Q :=
  (Bundle.sat (F W) (f k)).proj

def map (X : C) := arrow F j.π X

theorem epic : (R.obj.map j.π).Epic :=
  Sb.proj_epic _

theorem rank : R.rank (R.gen j.Q) = S.mass W - rk k := by
  rw [← WinRead.rank_map_wire f, ← f.rk_app k]
  rw [eq_sub_iff_add_eq']
  exact (R.rank_exact (Sb.short (f k))).symm

section Point

variable [RankQuotients.{0}]
variable {v : R.Place} {s : Specialization v} {e : v.Eval} {d : ℝ}

local notation "p" => WinRead.chamber e s f d
local notation "A" => e.chamber (-d) 0
local notation "c" => e.chamberTensor (-d) 0

variable [s.Good] (g : (WinRead.chamber e s f d).Good d)
include g

theorem sp_lcyl (X : C) :
    (p).sp (S.ten.lcyl X k) = (A).pre (j.map X) ⊥ := by
  rw [g.sp_lcyl, map, arrow_pre_bot]
  suffices (p).sp k = (A).pre j.π ⊥ by rw [this]; rfl
  rw [← (e.Q (-d) 0).app_bot, ← (e.Q (-d) 0).app_pre]
  refine congrArg (e.Q (-d) 0).app ?_
  change s.sp (-d) 0 (F W) (f k) =
    ((v.reduce (-d) 0).map (Bundle.sat (F W) (f k)).proj).pull ⊥
  rw [s.sp_eq_spRat _ _ j.rat, Mor.pull_bot]
  exact (v.reduce_rightExact _ _).sub_eq_ker_proj _

include j in
theorem lens : (p).Lens k where
  pos := j.pos
  cost {X} u := by
    rw [j.sp_lcyl g, gap]
    refine ((A).rk_map_eq_sub (j.map X) (((c).pull F).cyl W u)).symm.trans ?_
    rw [map, arrow_cyl _ _ _ _ _ j.epic, ← j.rank]
    exact e.chamber_len_cyl _ _ _ u

def slot (a : S.pred (X ⊗ₒ W)) : (A).pred (F X ⊗ₒ j.Q) :=
  (A).map (j.map X) ((p).sp a)

theorem tax (a : S.pred (X ⊗ₒ W)) (u : (p).pred X) :
    (p).tax k a u =
      gap (j.slot (s := s) a) ((c).cyl j.Q u) / (S.mass W - rk k) := by
  rw [WinRead.tax, j.sp_lcyl g]
  congr 1
  refine ((A).gap_map_kernel (j.map X) ((p).sp a) (((c).pull F).cyl W u)).trans ?_
  rw [slot, map, arrow_cyl _ _ _ _ _ j.epic]

theorem tax_bot (a : S.pred (X ⊗ₒ W)) :
    (p).tax k a ⊥ = rk (j.slot (s := s) (e := e) (d := d) a) / (S.mass W - rk k) := by
  rw [j.tax g, TensorPP.cyl_bot, gap, inf_bot_eq, RankPP.rk_bot, sub_zero]

end Point

include j in
theorem sound [RankQuotients.{0}] {v : R.Place} {s : Specialization v} [s.Good]
    {d : v.Eval → ℝ} {H : S.Sub}
    (g : ∀ e, (WinRead.chamber e s f (d e)).Good (d e))
    (l : ∀ e, (WinRead.chamber e s f (d e)).Lights H)
    (ρ : Mor T W) :
    (lensRoll (fun e => WinRead.chamber e s f (d e)) H ρ k).Sound := by
  apply Roll.sound_of_meter
  intro e
  let A := e.chamber (-(d e)) 0
  refine ⟨{
    target := A.pull (F.toAF.seq (tRight j.Q))
    m := S.mass W - rk k
    pos := j.pos
    side := ((e.chamberTensor (-(d e)) 0).cylHom j.Q).pull F.toAF
    rk_side := by intro _ u; rw [← j.rank]; exact e.chamber_len_cyl _ _ _ u
    slot := j.slot (s := s) (e := e) (d := d e)
    tax := j.tax (g e)
    sup := ?_
    map := ?_
  }⟩
  · intro X x y hx hy
    unfold slot
    rw [(l e).sp_sup hx hy]
    exact A.map_sup _ _ _
  · intro X Y a x hx
    unfold slot
    rw [(l e).sp_map _ hx]
    refine (A.map_seq (F.map (a ▷ₐ W)) (arrow F j.π Y) _).symm.trans ?_
    rw [arrow_nat]
    exact A.map_seq _ _ _

end Frame
end OAI.NumberTheory.Langlands.FundamentalCurve.Focus
