module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze.Sound
import OAI.NumberTheory.Langlands.Divisible
import OAI.NumberTheory.Langlands.Wires.Flow

/-!
# Closed columns stream down
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze

open CategoryTheory.Langlands

open Filter
open scoped Ac Topology

variable [Wires.ExtensionKit.{0,0}]
variable [GenericKit.{0}]
  {K : Ac.{0}} [Tensor K] {S : Store.{0}} {B : ChartBook S} {M : PackOn B K}
  {P Q : WireSys K} {G H : Stock K.op S}
section
variable (s : Site M P)
variable {d : ℝ} (hd : 0 < d)

variable {t : ℝ} {X : K} (c : B.Chart)

local notation "D" => s.lamp.raw
local notation "F" => s.lamp.F

def shut (p : Sb (win d (s.V (M.bat c ⊗ₒ X)))) :
    Sb ((D).W.eval d (F X)) :=
  (s.lamp.amp hd).close c p

theorem shut_length (p : Sb (win d (s.V (M.bat c ⊗ₒ X)))) :
    (len (D).C).sb (shut s hd c p) = (len s.C).sb p := by
  have h : (len (D).C).sb (shut s hd c p) / d = (len s.C).sb p / d :=
    (s.lamp.amp hd).rk_close c p
  exact (div_left_inj' hd.ne').mp h

variable (p : Sb (gen s.C (s.V (M.bat c ⊗ₒ X))))

theorem shut_down (ht : 0 < t) (h : t ≤ d) :
    ((D).W.down h (F X)).push (shut s hd c (genRed d p)) =
      shut s ht c (genRed t p) :=
  (s.lamp.down_push ht h c _).symm.trans (congrArg (shut s ht c) (genRed_down p h))

theorem shut_flat : (len (D).C).Flat d (shut s hd c (genRed d p)).obj := by
  have hh := half_pos hd
  rw [(D).W.flat_iff_sb_down _ (half_le_self hd.le), shut_down s hd c p hh,
    shut_length, shut_length]
  have hp := saturated_genRed p
  rw [hp.sb_eq (len s.C) (d / 2), hp.sb_eq (len s.C) d,
    max_eq_left hh.le, max_eq_left hd.le]
  ring

theorem shut_pull (ht : 0 < t) (h : t ≤ d) :
    ((D).W.up h (F X)).pull (shut s hd c (genRed d p)) =
      shut s ht c (genRed t p) := by
  rw [← (D).W.push_down_eq_pull_up _ (shut_flat s hd c p)]
  exact shut_down s hd c p ht h

theorem chart_down (ht : 0 < t) (h : t ≤ d) {Y : K.op}
    (a : P.op.pred (M.op.bat c ⊗ₒ Y)) :
    (s.room.W.down h (s.route Y)).push (s.chart hd c a) =
      s.chart ht c a := by
  let p0 := s.picked ((P.toOp (M.bat c ⊗ₒ Y.unop)).symm a)
  have e := congrArg Sb.op (shut_pull s (mul_pos s.pos hd) c p0 (mul_pos s.pos ht)
    (mul_le_mul_of_nonneg_left h s.pos.le))
  rw [Sb.op_pull] at e
  exact e

end

variable [Serre.Available.{0}] [Brew]
variable (g : Console M.op P.op G) (h : Console M.op Q.op H)
variable {b : Breeze M P} {inc : Q.Emb P} (k : Harp b inc)

theorem air_down {t d : ℝ} (h' : t ≤ d) {X} (p : Sb (G.F X)) :
    (b.field.W.down h' (b.route X)).push ((air g h k).cut d p) =
      (air g h k).cut t p := by
  by_cases ht : 0 < t
  · have hd := ht.trans_le h'
    obtain ⟨c, a, rfl⟩ := g.full p
    rw [read_close g h k hd, read_close g h k ht]
    exact (b.U.bsub_push b.rooms d t (b.route X) (b.route X)
      (fun i => (b.rooms i).W.down h' ((b.site i).route X))
      (fun i => (b.site i).chart hd c a)).symm.trans <|
        congrArg _ (funext fun i => chart_down (b.site i) hd c ht h' a)
  · have hz : (⊤ : Sb (b.field.W.eval t (b.route X))) = ⊥ := by
      apply (len_faithful _).sb_eq_zero.mp
      rw [Length.sb_top, b.field.W.len_eval, max_eq_right (not_lt.mp ht), zero_mul]
    exact le_antisymm (le_top.trans (hz.trans_le bot_le)) (le_top.trans (hz.trans_le bot_le))

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze
