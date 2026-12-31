module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Soundcheck.HasPP
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Clipper
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mixer.MoodLimits
import OAI.CategoryTheory.Langlands.GenRedGap
import OAI.NumberTheory.Langlands.BL.BLInterval

/-! The window criterion by uniform approximation on samples only. -/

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

open Mixer Filter Topology

variable [Subsingleton (Eval C)] [Rack.NatTransferWorks.{0,0}] {d : ℝ}

private lemma extend_dist (vS : s.Valid) (hd : 0 ≤ d)
    (W W' : ∀ z : K p, Sb (win (d*v z) (F X)))
    (h : s.toMixer.Mood (fun z => BL.ofSb (W z)))
    (k : s.toMixer.Mood (fun z => BL.ofSb (W' z))) (ε : ℝ)
    (e : ∀ i, dist (W (s.z i)) (W' (s.z i)) ≤ ε*v (s.z i)) {z} (hz : Good z) :
    dist (W z) (W' z) ≤ ε*v z := by
  rw [dist_eq_rdist, ← BL.rdist_ofSb (mul_nonneg hd hz.vpos.le)]
  refine (h.rdist k vS.toValid).le vS.peaks (fun i => ?_) z hz
  rw [BL.rdist_ofSb (mul_nonneg hd (vS.good i).vpos.le), ← dist_eq_rdist]
  exact e i

/-- Approximation criterion: accuracy on samples suffices. -/
lemma mimes_approx (vS : s.Valid) (hd : 0 ≤ d) {t : PPTrial S.pred ℝ X}
    (app : ∀ ε : ℝ, 0 < ε →
      ∃ W : ∀ z : K p, Sb (win (d*v z) (F X)),
        s.toMixer.Mood (fun z => BL.ofSb (W z)) ∧
        ∀ i, dist (W (s.z i)) ((s.still i).trial (v (s.z i)) d t) ≤ ε*v (s.z i)) :
    ∃ W, s.Mimes d t W := by
  obtain ⟨ε,-,pos,l⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose W h k using fun n => app _ (pos n)
  have e n m z (hz : Good z) : dist (W n z) (W m z) ≤ (ε n + ε m)*v z :=
    extend_dist vS hd _ _ (h n) (h m) _ (fun i => (dist_triangle_right ..).trans
      ((add_le_add (k n i) (k m i)).trans_eq (add_mul ..).symm)) hz
  have cau z (hz : Good z) : CauchySeq (fun n => W n z) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    refine squeeze_zero (fun _ => dist_nonneg) (fun _ => e _ _ _ hz) ?_
    simpa only [prod_atTop_atTop_eq,add_zero,zero_mul,Function.comp_apply] using
      ((l.comp tendsto_fst).add (l.comp tendsto_snd)).mul_const (v z)
  choose! V g using fun z hz => cauchySeq_tendsto_of_complete (cau z hz)
  refine ⟨V, fun i => tendsto_nhds_unique (g _ (vS.good i)) ?_,
    .of_approx vS.toValid (modest_win hd V) (fun δ p => ?_)⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ => dist_nonneg) (fun _ => k _ i) (by
      simpa using l.mul_const (v (s.z i)))
  · obtain ⟨m,q⟩ := (l.eventually (gt_mem_nhds p)).exists
    refine ⟨_,h m, fun z hz => ?_⟩
    rw [BL.rdist_ofSb (mul_nonneg hd hz.vpos.le), ← dist_eq_rdist]
    exact (le_of_tendsto_of_tendsto' ((g z hz).dist tendsto_const_nhds)
      ((l.add_const (ε m)).mul_const (v z)) (fun n => e n m z hz)).trans
      (mul_le_mul_of_nonneg_right (by rw [zero_add]; exact q.le) hz.vpos.le)

lemma Has.of_approx (vS : s.Valid) {x : S.pred X}
    (app : ∀ ε : ℝ, 0 < ε → ∃ y, s.Has y ∧ dist y x ≤ ε) :
    s.Has x := by
  apply has vS
  intro d hd
  apply mimes_approx vS hd
  intro ε p
  obtain ⟨δ,pos,q⟩ : ∃ δ > (0 : ℝ), d*δ ≤ ε := by
    rcases hd.eq_or_lt with rfl|h
    · exact ⟨ε,p,by simpa using p.le⟩
    exact ⟨_,div_pos p h,(mul_div_cancel₀ _ h.ne').le⟩
  obtain ⟨y,⟨a,h⟩,e⟩ := app _ pos
  refine ⟨_,(h.mimes hd).mood, fun i => ?_⟩
  rw [h.sample]
  have v := (vS.good i).vpos.le
  have k := mul_nonneg hd v
  rw [dist_eq_rdist]
  refine ((genRedMono _ _).rdist_le ((s.still i).genCut y) ((s.still i).genCut x)).trans ?_
  rw [genRedMono_scale,max_eq_left k, ← dist_eq_rdist]
  have t : dist ((s.still i).genCut y) ((s.still i).genCut x) ≤ δ :=
    ((s.still i).dist_app y x).trans_le e
  apply (mul_le_mul_of_nonneg_left t k).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right q v

end Soundcheck
end OAI.NumberTheory.Langlands.ArithmeticShtukas
