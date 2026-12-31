module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Soundcheck
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Soundcheck.Approx
import OAI.NumberTheory.Langlands.BL.BLInterval
import OAI.CategoryTheory.Langlands.GenRedGap

/-! Interpolation by interlacing paths in all widths. -/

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

@[expose] def Crosses (s : Soundcheck p S F) (c : ℝ) (x y : S.pred X) : Prop :=
  ∀ {f}, s.Shows f → ∀ {z z'}, Good z → Good z' →
    ∀ {q t}, Contact q z z' → 0 < t → t < c * q →
    f.cut z t x ≤ f.cut z' t y

/-- Primitive separator. -/
structure Slide (s : Soundcheck p S F) (c : ℝ) (x y : S.pred X) where
  L : K p → ℝ → BL (F X)
  window {z d} : Good z → 0 ≤ d → L z d ∈ Set.Icc ((BL.base _).move (-d)) (BL.base _)
  mood {d} : 0 ≤ d → s.toMixer.Mood (fun z => L z (d*v z))
  sample i {d} : 0 ≤ d → L (s.z i) d ∈
    Set.Icc (lamp ((s.still i).genCut x) d) (lamp ((s.still i).genCut y) d)
  close {z z' q t} : Good z → Good z' → Contact q z z' → 0 ≤ t → t < c*q → L z t = L z' t

variable [Subsingleton (Eval C)] [Rack.NatTransferWorks.{0,0}]
  {c : ℝ} {x y : S.pred X}

lemma Slide.sandwich (g : s.Slide c x y) (vS : s.Valid) {f} (hf : s.Shows f)
    {z t} (hz : Good z) (ht : 0 ≤ t) :
    g.L z t ∈ Set.Icc (BL.ofSb (f.cut z t x)) (BL.ofSb (f.cut z t y)) := by
  obtain ⟨d,rfl⟩ : ∃ d, d*v z = t := ⟨_,div_mul_cancel₀ _ hz.vpos.ne'⟩
  have hd := nonneg_of_mul_nonneg_left ht hz.vpos
  have samp i := g.sample i (mul_nonneg hd (vS.good i).vpos.le)
  constructor
  · exact ((hf x).mood d hd).pos.le (g.mood hd).neg vS.toValid vS.peaks
      (fun i => by rw [(hf x).sample]; exact (samp i).1) z hz
  · exact (g.mood hd).pos.le ((hf y).mood d hd).neg vS.toValid vS.peaks
      (fun i => by rw [(hf y).sample]; exact (samp i).2) z hz

lemma Slide.crosses (g : s.Slide c x y) (vS : s.Valid) :
    s.Crosses c x y := by
  intro f hf z z' hz hz' q t hc ht b
  rw [← BL.ofSb_le_ofSb]
  refine (g.sandwich vS hf hz ht.le).1.trans ?_
  rw [g.close hz hz' hc ht.le b]
  exact (g.sandwich vS hf hz' ht.le).2

lemma Has.slide (vS : s.Valid)
    (h : ∀ ε : ℝ, 0 < ε → ∃ c x, rk y - rk x ≤ ε ∧ Nonempty (s.Slide c x y)) :
    s.Has y := by
  apply has vS
  intro d hd
  apply mimes_approx vS hd
  intro δ p
  obtain ⟨ε,pos,q⟩ : ∃ ε > (0 : ℝ), d*ε ≤ δ := by
    rcases hd.eq_or_lt with rfl|h
    · exact ⟨δ,p,by simpa using p.le⟩
    exact ⟨_,div_pos p h,(mul_div_cancel₀ _ h.ne').le⟩
  obtain ⟨c,x,b,⟨g⟩⟩ := h _ pos
  have e z (hz : Good z) : ∃ W : Sb (win (d*v z) (F X)), g.L z (d*v z) = BL.ofSb W := by
    have ht := mul_nonneg hd hz.vpos.le
    obtain ⟨W,hW⟩ := (BL.ofSbIso ht).surjective ⟨_,g.window hz ht⟩
    exact ⟨W,congrArg Subtype.val hW.symm⟩
  choose! W hW using e
  refine ⟨W,(g.mood hd).congr vS.toValid hW, fun i => ?_⟩
  have n := (vS.good i).vpos.le
  have t := mul_nonneg hd n
  obtain ⟨l,r⟩ := g.sample i t
  rw [hW _ (vS.good i),lamp,BL.ofSb_le_ofSb] at l r
  rw [dist_eq_rdist]
  apply (rdist_of_le r).trans_le
  refine (sub_le_sub_left (rk_mono l) _).trans ?_
  rw [rk_genRed,rk_genRed,max_eq_left t,← mul_sub,
    show rk ((s.still i).genCut x) = rk x from (s.still i).rk_app _,
    show rk ((s.still i).genCut y) = rk y from (s.still i).rk_app _]
  apply (mul_le_mul_of_nonneg_left b t).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right q n

end Soundcheck
end OAI.NumberTheory.Langlands.ArithmeticShtukas
