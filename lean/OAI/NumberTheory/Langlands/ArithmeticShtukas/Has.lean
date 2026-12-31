module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Soundcheck.Mimes
import OAI.CategoryTheory.Langlands.SaturatedDown
import OAI.NumberTheory.Langlands.LocalFlare
import OAI.CategoryTheory.Langlands.ReductionTail
import OAI.NumberTheory.Langlands.BL.BLInterval

/-!
# Window criterion

Relative windows can be realized separately, yet automatically
match under shortening, hence come from a generic cut.
-/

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


omit [GenericKit.{0}] [LMS.CompletionTheory.{0}] in
private lemma pi_surj {ι κ : Type} (f : ι → κ) (hf : Function.Bijective f)
    {α : κ → Type} (x : ∀ i, α (f i)) :
    ∃ y : ∀ j, α j, ∀ i, y (f i) = x i := by
  let e := Equiv.ofBijective f hf
  exact ⟨_,fun i => Equiv.piCongrLeft_apply_apply α e x i⟩

namespace Soundcheck

variable [Subsingleton (Eval C)] [Rack.NatTransferWorks.{0,0}]
  {d e : ℝ} {x : S.pred X}
  {W : ∀ z : K p, Sb (win (d*v z) (F X))} {V : ∀ z : K p, Sb (win (e*v z) (F X))}

omit [Subsingleton (Eval C)] [Rack.NatTransferWorks.{0,0}] in
lemma Mimes.cut_sample (h : s.Mimes d (.cut x) W) (i) :
    W (s.z i) = genRed _ ((s.still i).genCut x) := h.sample i

lemma Mimes.bl_slope {t} (h : s.Mimes d t W) (vS : s.Valid) (hd : 0 ≤ d) :
    ∃ c, ∀ z, Good z → rk (BL.ofSb (W z)) = c * v z := by
  obtain ⟨a,u⟩ := h.slope vS hd
  refine ⟨a - len C (win 1 (F X)) * d, fun z hz => ?_⟩
  rw [BL.rk_ofSb (mul_nonneg hd hz.vpos.le), u _ hz, sub_mul,mul_assoc]

lemma Mimes.cut_rank (h : s.Mimes d (.cut x) W) (vS : s.Valid) (hd : 0 ≤ d)
    {z} (hz : Good z) : rk (W z) = (d*v z) * rk x := by
  obtain ⟨c,u⟩ := h.slope vS hd
  obtain ⟨i,-⟩ := vS.peak 0
  have p := u _ (vS.good i)
  rw [h.cut_sample,rk_genRed,max_eq_left (mul_nonneg hd (vS.good i).vpos.le),
    show rk ((s.still i).genCut x) = rk x from (s.still i).rk_app _] at p
  have e : c = d * rk x := mul_right_cancel₀ (vS.good i).vpos.ne' (by rw [← p]; ring)
  rw [u _ hz,e]
  ring

lemma Mimes.down (h : s.Mimes d (.cut x) W) (k : s.Mimes e (.cut x) V)
    (vS : s.Valid) (hd : 0 ≤ d) (he : d ≤ e) {z} (hz : Good z) :
    (down _ (mul_le_mul_of_nonneg_right he hz.vpos.le)).push (V z) = W z := by
  let L u := BL.ofSb (V u) ⊔ (BL.base (F X)).move (-(d*v u))
  have q i : L (s.z i) = BL.ofSb (W (s.z i)) := by
    have w := (vS.good i).vpos.le
    dsimp only [L]
    rw [h.cut_sample,k.cut_sample,
      ← BL.ofSb_push_down (mul_nonneg hd w) (mul_le_mul_of_nonneg_right he w), genRed_down]
  obtain ⟨c,g⟩ := h.bl_slope vS hd
  have pos : s.toMixer.Cadence .pos L := by
    refine k.mood.pos.sup (Mixer.Mood.pos ?_)
    simp only [← neg_mul]
    exact .move .base vS.toValid _
  have m := pos.promote vS.toValid vS.peaks c (fun i => by rw [q,g _ (vS.good i)])
  have inj : Function.Injective (BL.ofSb (d := d*v z) (A := F X)) :=
    fun _ _ e => le_antisymm (BL.ofSb_le_ofSb.mp e.le) (BL.ofSb_le_ofSb.mp e.ge)
  apply inj
  rw [BL.ofSb_push_down (mul_nonneg hd hz.vpos.le)]
  exact m.eq h.mood vS.toValid vS.peaks q z hz

theorem has (vS : s.Valid)
    (h : ∀ d : ℝ, 0 ≤ d → ∃ W, s.Mimes d (.cut x) W) : s.Has x := by
  choose! W hw using h
  have red z (hz : Good z) :
      ∃ T : Sb (gen C (F X)), ∀ d, genRed (d*v z) T = W d z := by
    have b : Function.Bijective (· * v z) := (Equiv.mulRight₀ _ hz.vpos.ne').bijective
    obtain ⟨D,k⟩ := pi_surj _ b (α := fun t => Sb (win t (F X))) (fun i => W i z)
    have sat : Saturated D := by
      refine saturated_of_down (len_faithful C) D ?_ (r := rk x) ?_
      · intro t u e
        rcases le_total t 0 with n|n
        · exact sb_win_nonpos n _ _
        obtain ⟨d,rfl⟩ := b.surjective t
        obtain ⟨d',rfl⟩ := b.surjective u
        have hd := nonneg_of_mul_nonneg_left n hz.vpos
        have le := (mul_le_mul_iff_left₀ hz.vpos).mp e
        rw [k,k]
        exact (hw d hd).down (hw d' (hd.trans le)) vS hd le hz
      · intro t
        change rk (D t) = _
        rcases le_total t 0 with n|n
        · rw [sb_win_nonpos n (D t) ⊥, rk_bot, max_eq_right n, zero_mul]
        obtain ⟨d,rfl⟩ := b.surjective t
        have hd := nonneg_of_mul_nonneg_left n hz.vpos
        rw [k, max_eq_left n, (hw d hd).cut_rank vS hd hz]
    obtain ⟨T,r⟩ := (genRedIso (F X)).surjective ⟨D,sat⟩
    exact ⟨T,fun d => by rw [← genRedIso_apply,r]; exact k _⟩
  choose! y hy using red
  refine ⟨y, ?_, fun d hd => (hw d hd).mood.congr vS.toValid ?_⟩
  · intro i
    apply (genRedIso (F X)).injective
    apply Subtype.ext
    funext t
    rw [genRedIso_apply,genRedIso_apply]
    rcases le_total t 0 with n|n
    · exact sb_win_nonpos n _ _
    obtain ⟨d,rfl⟩ : ∃ d, d*v (s.z i) = t := ⟨_,div_mul_cancel₀ _ (vS.good i).vpos.ne'⟩
    rw [hy _ (vS.good i),(hw d (nonneg_of_mul_nonneg_left n (vS.good i).vpos)).cut_sample]
  · intro z hz
    rw [lamp,hy _ hz]

end Soundcheck
end OAI.NumberTheory.Langlands.ArithmeticShtukas
