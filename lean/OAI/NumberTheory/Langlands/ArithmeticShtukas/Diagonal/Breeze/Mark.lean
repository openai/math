module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze.Fan
import OAI.NumberTheory.Langlands.Reach
import OAI.NumberTheory.Langlands.Low.Cylinder
import OAI.NumberTheory.Langlands.Length.WinProfile

/-!
# Depth markers on base cuts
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
variable (s : Site M P)
variable {d : ℝ} (hd : 0 < d)

open Depths

variable {X : K}

local notation "A" => s.lamp.raw
local notation "F" => s.lamp.F

theorem bare_len (p : Sb (win d (s.V X))) :
    (len (A).C).sb (s.lamp.bare hd p) = (len s.C).sb p := by
  have h : (len (A).C).sb (s.lamp.bare hd p) / d = (len s.C).sb p / d :=
    (s.lamp.amp hd).base.rk_app p
  exact (div_left_inj' hd.ne').mp h

theorem bare_top (X : K) : s.lamp.bare hd (⊤ : Sb (win d (s.V X))) = ⊤ :=
  (s.lamp.amp hd).base.app_top

theorem bare_bot (X : K) : s.lamp.bare hd (⊥ : Sb (win d (s.V X))) = ⊥ :=
  (s.lamp.amp hd).base.app_bot

private theorem bare_close (c : B.Chart) (p : Sb (win d (s.V X))) :
    s.lamp.bare hd p =
      (s.lamp.amp hd).close c (Low.lcyl s.V hd (M.bat c) p) :=
  ((s.lamp.amp hd).close_lcyl _ p).symm

theorem bare_down {t : ℝ} (ht : 0 < t) (h : t ≤ d) (p : Sb (win d (s.V X))) :
    ((A).W.down h (F X)).push (s.lamp.bare hd p) =
      s.lamp.bare ht ((down _ h).push p) := by
  obtain ⟨c, _⟩ := (eventually_true (f := B.tails)).exists
  rw [bare_close s hd c, bare_close s ht c, Low.lcyl_push _ hd]
  exact (s.lamp.down_push ht h c _).symm


include hd in
theorem bare_total (X : K) :
    len (A).C ((A).W.eval d (F X)) = len s.C (win d (s.V X)) := by
  have e := bare_len s hd (⊤ : Sb (win d (s.V X)))
  rwa [bare_top, Length.sb_top, Length.sb_top] at e

theorem bare_rank (X : K) :
    (A).W.rank (F X) = len s.C (win 1 (s.V X)) := by
  have e := bare_total s zero_lt_one X
  rwa [(A).W.len_eval, max_eq_left zero_le_one, one_mul] at e

theorem bare_depth (t : ℝ) (X : K) :
    s.lamp.bare hd (D t (win d (s.V X))) = D t ((A).W.eval d (F X)) := by
  apply (len_faithful _).sb_eq
  · rcases le_or_gt t 0 with ht | ht
    · rw [D_nonpos ht, D_nonpos ht]; exact le_top
    rcases le_total d t with h | h
    · rw [((killed_win _ _).mono h).D_eq, bare_bot]; exact bot_le
    · rw [← (A).W.down_ker h, ← Mor.pull_bot, ← Mor.push_le_iff, bare_down s hd ht h,
        ← tau_range, ← Mor.range_seq, (exact_tau_down _ h).seq_eq_zero,
        Mor.range_zero, bare_bot]
  · rw [bare_len, Length.sb_D, Length.sb_D, Length.h_win, (A).W.h_eval,
      bare_total s hd, bare_rank]


theorem room_depth (t : ℝ) (X : K) :
    (s.lamp.bare (mul_pos s.pos hd)
      (tau (s.scale*t) (win (s.scale*d) (s.V X))).range).op =
    D (d - t) (s.room.W.eval d (s.route X.op)) := by
  rw [tau_range, bare_depth, (A).W.D_eval, ← tau_ker, Sb.op_ker, ← tau_range, ← mul_sub]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Diagonal.Breeze
