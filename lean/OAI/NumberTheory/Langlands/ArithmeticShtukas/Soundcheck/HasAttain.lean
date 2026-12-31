module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Soundcheck.Approx
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mixer.MoodLimits
public import OAI.NumberTheory.Langlands.WireSys.Buffer
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Clipper
import OAI.NumberTheory.Langlands.WireSys.Sample
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-! Exact spectator descent and attainment-closure. -/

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

namespace Soundcheck

open Rack

local notation "G" => TFun.wireSys (TFun.seq F (genT C))

lemma Valid.mass (vS : s.Valid) (Y : N) : (G).mass Y = S.mass Y := by
  obtain ⟨i,-⟩ := vS.peak 0
  exact ((s.still i).mass_eq Y).symm

lemma Valid.length (vS : s.Valid) (Y : N) : len C (win 1 (F Y)) = S.mass Y := by
  rw [← vS.mass, ← len_gen]
  exact (WireSys.mass_ofCategory (FG C) (gen C (F Y))).symm

variable [Subsingleton (Eval C)] [NatTransferWorks.{0,0}]
  {x : S.pred X} {a : K p → Sb (gen C (F (X ⊗ₒ Y)))}

lemma Plays.symmetric (h : s.Plays (S.ten.cyl Y x) a) (vS : s.Valid) {z} (hz : Good z) :
    (G).ten.cyl12 Y (a z) = (G).ten.cyl13 Y (a z) := by
  have l : s.Plays (S.ten.cyl12 Y (S.ten.cyl Y x)) (fun z => (G).ten.cyl12 Y (a z)) :=
    (h.cyl vS Y).map vS (tAssoc X Y Y).hom
  have r : s.Plays (S.ten.cyl13 Y (S.ten.cyl Y x)) (fun z => (G).ten.cyl13 Y (a z)) :=
    l.map vS (X ◁ₐ (tBraid Y Y).hom)
  rw [WireSys.Sample.same_point] at l
  exact l.eq r vS hz

variable [DeleteAPI.{0,0}] [(F.seq (genT C)).wireSys.Attained]

theorem Has.of_cyl (h : s.Has (S.ten.cyl Y x)) (vS : s.Valid) (pos : 0 < S.mass Y) : s.Has x := by
  obtain ⟨a,h⟩ := h
  have g : 0 < (G).mass Y := (vS.mass Y).symm ▸ pos
  choose! u e using fun z hz => (G).descend_eq g (h.symmetric vS (z := z) hz)
  change ∀ z, Good z → genCyl F Y (u z) = a z at e
  refine ⟨u,fun i => ?_,fun d hd => ?_⟩
  · change u (s.z i) = (s.still i) x
    apply dist_eq_zero.mp
    apply mul_right_cancel₀ g.ne'
    rw [← (G).dist_cyl, ← (s.still i).app_cyl]
    exact (dist_eq_zero.mpr ((e _ (vS.good i)).trans (h.sample i))).trans (zero_mul _).symm
  · have k : 0 < len C (win 1 (F Y)) := by rwa [vS.length]
    refine Mixer.Mood.delete ?_ k vS.toValid (modest_win hd _)
    refine ((h.mood d hd).act (F.mul X Y).symm).congr vS.toValid fun z hz => ?_
    rw [← e z hz,lamp_cyl _ (mul_nonneg hd hz.vpos.le),latCyl]
    exact BF.act_symm_act ((bd C).iso (F.mul X Y)) _

theorem Valid.access_attain (vS : s.Valid) (b : S.Buffer) : vS.access.AttainClosed := by
  intro X x h
  obtain ⟨Y,pos,k⟩ := h.one_buffer b
  exact (Has.of_approx vS k).of_cyl vS pos

end Soundcheck
end OAI.NumberTheory.Langlands.ArithmeticShtukas
