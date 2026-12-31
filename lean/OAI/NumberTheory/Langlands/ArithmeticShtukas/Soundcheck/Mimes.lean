module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Plays
import OAI.NumberTheory.Langlands.BL.BLInterval
import OAI.NumberTheory.Langlands.LocalFlare

/-!
# Moving trials

One relative window at a time, we keep a trial expression for comparison
across all samples. Having cadence and this comparison suffices by slope rigidity.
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

namespace Soundcheck

/-- A moving window cut, of sample-trial type. -/
structure Mimes (s : Soundcheck p S F) (d : ℝ) (t : PPTrial S.pred ℝ X)
    (W : ∀ z : K p, Sb (win (d*v z) (F X))) : Prop where
  sample (i : s.I) : W (s.z i) = (s.still i).trial (v (s.z i)) d t
  mood : s.toMixer.Mood (fun z => BL.ofSb (W z))

variable {d : ℝ} {t : PPTrial S.pred ℝ X}
  {W W' : ∀ z : K p, Sb (win (d*v z) (F X))}

lemma Plays.mimes {x : S.pred X} {y : K p → Sb (gen C (F X))}
    (h : s.Plays x y) (hd : 0 ≤ d) :
    s.Mimes d (.cut x) (fun z => genRed _ (y z)) :=
  ⟨fun i => by rw [h.sample]; rfl,h.mood _ hd⟩

lemma Mimes.congr (h : s.Mimes d t W) (vS : s.Valid)
    (e : ∀ z, Good z → W z = W' z) : s.Mimes d t W' :=
  ⟨fun i => (e _ (vS.good i)).symm.trans (h.sample i),
   h.mood.congr vS.toValid fun z hz => congrArg _ (e z hz)⟩

-- Basic inputs
lemma Mimes.top : s.Mimes d (.top (X := X)) (fun _ => ⊤) :=
  ⟨fun _ => rfl, by simp only [BL.ofSb_top]; exact .base⟩

section
omit [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)]
  [Measured C] [GenericKit.{0}] [LMS.CompletionTheory.{0}]

lemma bl_bottom {A : FB C} (hd : 0 ≤ d) :
    BL.ofSb (⊥ : Sb (win d A)) = (BL.base A).move (-d) := by
  let : Fact ((BL.base A).move (-d) ≤ BL.base A) :=
    ⟨(BL.le_ofSb hd ⊥).trans (BL.ofSb_le _)⟩
  exact congrArg Subtype.val (map_bot (BL.ofSbIso hd))

private lemma bl_mark {A : FB C} {e} (he : 0 ≤ e) (h : e ≤ d) :
    BL.ofSb (tau e (win d A)).range = (BL.base A).move (-e) := by
  have q : (tau e (win d A)).range = (down A h).ker :=
    ((FB.tower A).exact h).range
  rw [q,← Mor.pull_bot,BL.ofSb_pull_down, bl_bottom he]

end

private lemma floor_mood (vS : s.Valid) (d : ℝ) :
    s.toMixer.Mood (fun z => (BL.base (F X)).move (-(d*v z))) := by
  simp only [← neg_mul]
  exact (.move .base vS.toValid _)

lemma Mimes.bot (vS : s.Valid) (hd : 0 ≤ d) : s.Mimes d (.bot (X := X)) (fun _ => ⊥) :=
  ⟨fun _ => rfl,(floor_mood vS d).congr vS.toValid fun _ hz =>
    (bl_bottom (mul_nonneg hd hz.vpos.le)).symm⟩

lemma Mimes.mark (vS : s.Valid) (hd : 0 ≤ d) (a : ℝ) :
    s.Mimes d (.mark (X := X) a) (fun z => (tau (a*v z) _).range) := by
  refine ⟨fun _ => rfl,?_⟩
  rcases le_total a 0 with ha | ha
  · refine Mixer.Mood.base.congr vS.toValid fun z hz => ?_
    rw [tau_nonpos (mul_nonpos_of_nonpos_of_nonneg ha hz.vpos.le),Mor.range_aid,BL.ofSb_top]
  rcases le_total a d with h | h
  · exact (floor_mood vS a).congr vS.toValid fun _ hz =>
      (bl_mark (mul_nonneg ha hz.vpos.le) (mul_le_mul_of_nonneg_right h hz.vpos.le)).symm
  refine (Mimes.bot vS hd).mood.congr vS.toValid fun z hz => ?_
  rw [tau_range]
  apply congrArg
  symm
  exact (killed_win _ _).mono (mul_le_mul_of_nonneg_right h hz.vpos.le)

private lemma hasSlope (vS : s.Valid) (hd : 0 ≤ d)
    (g : ∀ i : s.I, W (s.z i) = (s.still i).trial (v (s.z i)) d t) :
    ∃ c : ℝ, ∀ i, rk (BL.ofSb (W (s.z i))) = c * v (s.z i) := by
  obtain ⟨j,-⟩ := vS.peak 0
  refine ⟨rk ((s.still j).trial (s.volume j) d t) / s.volume j -
    len C (win 1 (F X)) * d, fun i => ?_⟩
  rw [← vS.law i j, g, BL.rk_ofSb (mul_nonneg hd (vS.good i).vpos.le),sub_mul]
  rw [show v (s.z i) = s.volume i from rfl, div_mul_cancel₀ _ (vS.volume_pos i).ne',mul_assoc]

variable [Subsingleton (Eval C)] [Rack.NatTransferWorks.{0,0}]

lemma mimes (vS : s.Valid) (hd : 0 ≤ d)
    (g : ∀ i : s.I, W (s.z i) = (s.still i).trial (v (s.z i)) d t)
    {j} (h : s.toMixer.Cadence j (fun z => BL.ofSb (W z))) :
    s.Mimes d t W :=
  let ⟨c,q⟩ := hasSlope vS hd g
  ⟨g,h.promote vS.toValid vS.peaks c q⟩

namespace Mimes

lemma slope (h : s.Mimes d t W) (vS : s.Valid) (hd : 0 ≤ d) :
    ∃ c, ∀ z, Good z → rk (W z) = c * v z := by
  obtain ⟨c,q⟩ := hasSlope vS hd h.sample
  refine ⟨c + len C (win 1 (F X)) * d, fun z hz => ?_⟩
  have u := h.mood.pos.slope vS.toValid vS.peaks q z hz
  rw [BL.rk_ofSb (mul_nonneg hd hz.vpos.le)] at u
  rw [add_mul,mul_assoc]
  exact sub_eq_iff_eq_add.mp u

lemma le {t'} (h : s.Mimes d t W) (k : s.Mimes d t' W') (vS : s.Valid)
    (e : ∀ i, W (s.z i) ≤ W' (s.z i)) {z} (hz : Good z) : W z ≤ W' z :=
  BL.ofSb_le_ofSb.mp <| h.mood.pos.le k.mood.neg vS.toValid vS.peaks
    (fun i => BL.ofSb_le_ofSb.mpr (e i)) z hz

lemma eq (h : s.Mimes d t W) (k : s.Mimes d t W') (vS : s.Valid)
    {z} (hz : Good z) : W z = W' z :=
  le_antisymm (h.le k vS (fun _ => by rw [h.sample,k.sample]) hz)
    (k.le h vS (fun _ => by rw [h.sample,k.sample]) hz)

lemma sup {t'} (h : s.Mimes d t W) (k : s.Mimes d t' W') (vS : s.Valid) (hd : 0 ≤ d) :
    s.Mimes d (t.sup t') (fun z => W z ⊔ W' z) :=
  mimes vS hd (fun i => by rw [h.sample,k.sample]; rfl)
    ((h.mood.pos.sup k.mood.pos).congr vS.toValid fun _ hz =>
      (BL.ofSb_sup (mul_nonneg hd hz.vpos.le) _ _).symm)

lemma inf {t'} (h : s.Mimes d t W) (k : s.Mimes d t' W') (vS : s.Valid) (hd : 0 ≤ d) :
    s.Mimes d (t.inf t') (fun z => W z ⊓ W' z) :=
  mimes vS hd (fun i => by rw [h.sample,k.sample]; rfl)
    ((h.mood.neg.inf k.mood.neg).congr vS.toValid fun _ hz =>
      (BL.ofSb_inf (mul_nonneg hd hz.vpos.le) _ _).symm)

lemma map (h : s.Mimes d t W) (vS : s.Valid) (hd : 0 ≤ d) (f : Mor X Y) :
    s.Mimes d (t.map f) (fun z => ((win _).map (F.map f)).push (W z)) :=
  mimes vS hd (fun i => by rw [h.sample]; rfl)
    ((h.mood.pos.push (floor_mood vS d).pos (F.map f)).congr vS.toValid fun _ hz =>
      (BL.ofSb_push (mul_nonneg hd hz.vpos.le) _ _).symm)

lemma pre (h : s.Mimes d t W) (vS : s.Valid) (hd : 0 ≤ d) (f : Mor Y X) :
    s.Mimes d (t.pre f) (fun z => ((win _).map (F.map f)).pull (W z)) :=
  mimes vS hd (fun i => by rw [h.sample]; rfl)
    ((Mixer.Mood.base.neg.pull h.mood.neg (F.map f)).congr vS.toValid fun _ _ =>
      (BL.ofSb_pull _ _).symm)

end Mimes

lemma Shows.mimes {f : Film p S F} (h : s.Shows f) (vS : s.Valid) (hd : 0 ≤ d)
    (t : PPTrial S.pred ℝ X) :
    s.Mimes d t (fun z => f.trial z d t) := by
  induction t with
  | var v =>
    cases v with
    | inl x => exact (h x).mimes hd
    | inr a => exact Mimes.mark vS hd a
  | top => exact Mimes.top
  | bot => exact Mimes.bot vS hd
  | sup _ _ h k => exact h.sup k vS hd
  | inf _ _ h k => exact h.inf k vS hd
  | map f _ h => exact h.map vS hd f
  | pre f _ h => exact h.pre vS hd f

theorem Shows.law {f : Film p S F} (h : s.Shows f) (vS : s.Valid) : f.Law := by
  intro X z z' hz hz' d t
  rcases le_total 0 d with hd | hd
  · obtain ⟨c,k⟩ := (h.mimes vS hd t).slope vS hd
    rw [k _ hz,k _ hz', mul_div_cancel_right₀ _ hz.vpos.ne', mul_div_cancel_right₀ _ hz'.vpos.ne']
  have q z (hz : Good z) : f.trial z d t = ⊥ := by
    refine le_bot_iff.mp (le_top.trans ?_)
    have e := tau_range (d*v z) (win (d*v z) (F X))
    rw [tau_nonpos (mul_nonpos_of_nonpos_of_nonneg hd hz.vpos.le), Mor.range_aid] at e
    rw [e]
    exact le_of_eq (killed_win _ _)
  rw [q _ hz,q _ hz', rk_bot,rk_bot,zero_div,zero_div]

end Soundcheck
end OAI.NumberTheory.Langlands.ArithmeticShtukas
