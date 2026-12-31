module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Soundcheck
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mood
import OAI.NumberTheory.Langlands.BL.BLInterval
import OAI.CategoryTheory.Langlands.ReductionTail

/-! Successful paths are unique and preserve rank and order. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open scoped Ac
open Cyc

variable {N : Ac.{0}} [Tensor N]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}] [TensorMeasured (FG C)]
  [LMS.CompletionTheory.{0}]
variable {S : WireSys N} {F : TFun N (FB C)} {p : ℕ} [Fact p.Prime]
  {X Y : N} {s : Soundcheck p S F}

omit [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)]
  [LMS.CompletionTheory.{0}] in
lemma rk_lamp {A : FB C} (x : Sb (gen C A)) {d : ℝ} (hd : 0 ≤ d) :
    rk (lamp x d) = (rk x - len C (win 1 A)) * d := by
  rw [lamp,BL.rk_ofSb hd,rk_genRed,max_eq_left hd]
  ring

namespace Soundcheck

lemma Valid.peaks (vS : s.Valid) : Peaks s.z := ⟨vS.good,vS.peak⟩
lemma Valid.volume_pos (vS : s.Valid) (i : s.I) : 0 < s.volume i := (vS.good i).vpos

variable [Subsingleton (Eval C)] [Rack.NatTransferWorks.{0,0}]
  {x x' : S.pred X} {y y' : K p → Sb (gen C (F X))}

lemma Plays.le (h : s.Plays x y) (k : s.Plays x' y') (vS : s.Valid)
    (e : x ≤ x') {z} (hz : Good z) : y z ≤ y' z := by
  apply (genRed_le_iff _ _).mp
  have rel d (hd : 0 ≤ d) : genRed (d*v z) (y z) ≤ genRed (d*v z) (y' z) := by
    refine BL.ofSb_le_ofSb.mp
      ((h.mood d hd).pos.le (k.mood d hd).neg vS.toValid vS.peaks ?_ z hz)
    intro i
    rw [h.sample,k.sample]
    exact BL.ofSb_le_ofSb.mpr (genRed_mono _ ((s.still i).app_le_app.mpr e))
  intro d
  let e := max d 0
  have q : genRed e (y z) ≤ genRed e (y' z) := by
    have t := rel _ (div_nonneg (show 0 ≤ e from le_max_right ..) hz.vpos.le)
    rwa [div_mul_cancel₀ _ hz.vpos.ne'] at t
  rw [← genRed_down (y z) (show d ≤ e from le_max_left ..),
    ← genRed_down (y' z) (show d ≤ e from le_max_left ..)]
  exact Mor.push_mono _ q

lemma Plays.eq (h : s.Plays x y) (k : s.Plays x y') (vS : s.Valid)
    {z} (hz : Good z) : y z = y' z :=
  le_antisymm (h.le k vS le_rfl hz) (k.le h vS le_rfl hz)

lemma Shows.eq {f : Film p S F} (h : s.Shows f) (k : s.Plays x y) (vS : s.Valid)
    {z} (hz : Good z) : f.genCut z x = y z :=
  (h x).eq k vS hz

lemma Plays.rank (h : s.Plays x y) (vS : s.Valid) {z} (hz : Good z) : rk (y z) = rk x := by
  have m := h.mood 1 zero_le_one
  simp only [one_mul] at m
  have q i : rk (lamp (y (s.z i)) (v (s.z i))) = (rk x - len C (win 1 (F X))) * v (s.z i) := by
    rw [rk_lamp _ (vS.good i).vpos.le,h.sample]
    rw [show rk ((s.still i).genCut x) = rk x from (s.still i).rk_app x]
  have t := m.pos.slope vS.toValid vS.peaks q z hz
  rw [rk_lamp _ hz.vpos.le] at t
  exact sub_left_inj.mp (mul_right_cancel₀ hz.vpos.ne' t)

end Soundcheck
end OAI.NumberTheory.Langlands.ArithmeticShtukas
