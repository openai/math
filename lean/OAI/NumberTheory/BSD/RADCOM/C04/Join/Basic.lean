module

public import OAI.NumberTheory.BSD.RADCOM.C04.Join.Trial
public import OAI.NumberTheory.BSD.RADCOM.ALE
import OAI.NumberTheory.ShaFiniteness.Flags.CutAdd

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.Join
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter Topology

section Gaps
variable {X : Type*} [WBTCone X]
variable {x y : X} {a b c d : ℝ}

lemma cadd_gap_le (x y z w : X) : gap (cadd x y) (cadd z w) ≤ gap x z + gap y w := by
  refine (gap_mono le_rfl (cadd_mono (x := x ⊓ z) (y := y ⊓ w) inf_le_right inf_le_right)).trans ?_
  rw [gap_of_ge (cadd_mono inf_le_left inf_le_left), len_cadd, len_cadd, gap_eq, gap_eq]
  exact le_of_eq (by ring)

lemma inCap_cadd (hx : InCap a b x) (hy : InCap c d y) :
    InCap (a+c) (b+d) (cadd x y) := by
  constructor
  · rw [← shift_anchor, ← cadd_anchor]
    exact cadd_mono hx.1 hy.1
  · rw [← shift_anchor, ← cadd_anchor]
    exact cadd_mono hx.2 hy.2

lemma clip_gap_self (x : X) (a b : ℝ) :
    gap (clip x a b) x ≤ gap (anchor a) x := by
  calc
    _ ≤ gap (x ⊔ anchor a) x := gap_mono (sup_le_sup_right inf_le_left _) le_rfl
    _ = _ := gap_sup' ..

end Gaps

section Cuts
variable {X : Type*} [Flags X] [CutTheory X] [ScoreTheory X]

lemma truncate_left (x : X) {y : X} (hy : 0 ≤ y) (b : ℝ) :
    cadd x y ⊓ anchor b ≤ cadd (x ⊓ anchor b) y := by
  rw [le_iff_cut]
  intro t
  rw [cut_inf, cut_anchor]
  split
  case isFalse => exact inf_le_right.trans bot_le
  rename_i ht
  rw [inf_top_eq]
  refine le_cut_of_forall_lt fun s hs => (cut_cadd_le _ _ hs).trans (iSup_le fun a => ?_)
  rcases le_total a b with ha|ha
  · simpa [cut_inf, cut_anchor, ha] using inf_le_cut_cadd (x ⊓ anchor b) y a (s - a)
  · have h : x ⊓ anchor b ≤ cadd (x ⊓ anchor b) y :=
      (cadd_zero _).ge.trans (cadd_mono le_rfl hy)
    refine inf_le_left.trans (le_trans ?_ (cut_mono h s))
    rw [cut_inf, cut_anchor, ite_eq_left (hs.le.trans ht), inf_top_eq]
    exact antitone_cut x (hs.le.trans (ht.trans ha))

lemma superadd_gap_anchor {x y : X} (hx : 0 ≤ x) (hy : 0 ≤ y) {t : ℝ} (ht : 0 ≤ t) :
    gap x (anchor t) + gap y (anchor t) ≤ gap (cadd x y) (anchor t) := by
  rw [gap_eq, gap_eq, gap_eq, len_cadd, sub_add_sub_comm]
  apply sub_le_sub le_rfl
  rw [← len_cadd]
  apply len_mono
  rw [cadd_comm (x ⊓ _)]
  refine le_trans (le_inf ?_ inf_le_right)
    (truncate_left y (le_inf hx (anchor_nonneg ht)) t)
  rw [cadd_comm y]
  exact truncate_left _ hy _

end Cuts

namespace Trial
variable {ι κ : Type} [FlagTheory.{1}] {l : Filter ι} {k : ι → κ} (T : Trial l k)
variable {a b c d t : ℝ} {f g : T.Test}

theorem rateR (i) : rate (F (T.R' i)) = len (T.C i) := by
  rw [rate_F]
  rfl

lemma bounds_anchor (ha : a ≤ t) (hb : t ≤ b) :
    T.bounds (fun _ => anchor t) a b :=
  .of_forall fun _ => ⟨anchor_mono ha, anchor_mono hb⟩

lemma bounds_roll (h : a ≤ b) (i : ι) : InCap a b (T.roll f a b i) := inCap_clip _ h

variable {T}

lemma bounds.mono (hf : T.bounds f a b) (ha : c ≤ a) (hb : b ≤ d) : T.bounds f c d :=
  Eventually.mono hf fun _ h => h.mono ha hb

lemma bounds.sum (hf : T.bounds f a b) (hg : T.bounds g c d) :
    T.bounds (fun n => cadd (f n) (g n)) (a+c) (b+d) :=
  (Eventually.and hf hg).mono fun _ h => inCap_cadd h.1 h.2

lemma bounds.sup (hf : T.bounds f a b) (hg : T.bounds g a b) :
    T.bounds (fun n => f n ⊔ g n) a b :=
  (Eventually.and hf hg).mono fun _ h => h.1.sup h.2

lemma bounds.translate (hf : T.bounds f a b) (t : ℝ) :
    T.bounds (fun n => shift (f n) t) (a+t) (b+t) :=
  Eventually.mono hf fun _ h => h.shift t

lemma bounds.rescale (hf : T.bounds f a b) (ht : 0 ≤ t) :
    T.bounds (fun n => dil t (f n)) (t*a) (t*b) :=
  Eventually.mono hf fun _ h => h.dil ht

namespace Sound
variable (S : T.Sound)
include S

lemma raw_super (f g : T.Test) :
    ∀ᶠ i in l, cadd (T.raw f i) (T.raw g i) ≤ T.raw (fun n => cadd (f n) (g n)) i := by
  filter_upwards [S.lift] with i hi
  unfold raw
  rw [similarity_cadd (c := 1) hi.2 (fun _ _ => by rw [one_mul, hi.1.dist_eq]), dil_cadd]
  exact cadd_restr_le _ _ _

variable [l.NeBot]

lemma le (hf : T.bounds f a b) : a ≤ b := by
  obtain ⟨i, hi, hm⟩ := (Eventually.and hf S.mass).exists
  simpa only [len_anchor, rate_F, hm, one_mul] using len_mono (hi.1.trans hi.2)

lemma lower_roll (h : T.bounds f t b) (ha : a ≤ t) :
    (fun i => gap (anchor t) (T.roll f a b i) / len (T.C i)) ≤ᵃ[l] (fun _ => 0) := by
  refine ALE.trans (ALE.of_eventually ?_) (S.tail h).ale
  filter_upwards [S.rank] with i hi
  refine div_le_div_of_nonneg_right ?_ hi.le
  have ht : InCap a b (anchor t : F (T.R' i)) := ⟨anchor_mono ha, anchor_mono (S.le h)⟩
  simpa only [roll, ht.clip_eq] using gap_clip_le (anchor t) (T.raw f i) a b

private lemma call_bound_mid (h : T.bounds f a b) (ha : a ≤ t) (hb : t ≤ b) :
    (fun i => gap (T.roll f a b i) (anchor t) / len (T.C i))
      ≤ᵃ[l] (fun i => gap (f (k i)) (anchor t)) := by
  let u : T.Test := fun _ => anchor t
  have ht :
      (fun i => (len (T.roll u a b i ⊓ anchor t) + gap (T.roll f a b i) (anchor t)) / len (T.C i))
      ≤ᵃ[l] (fun i => len (anchor t ⊔ f (k i))) :=
    S.two (T.bounds_anchor ha hb) h ha hb
  apply (ht.add (S.lower_roll (T.bounds_anchor le_rfl hb) ha)).mono_sub
  filter_upwards [S.rank, S.mass] with i hi hm
  rw [gap_eq_sup (f (k i)), gap_eq (anchor t), len_anchor, len_anchor, rate_F, hm, T.rateR]
  rw [inf_comm, sup_comm]
  field_simp
  dsimp only [u]
  exact le_of_eq (by ring)

lemma call_shortfall (h : T.bounds f a b) (ht : t ≤ a) :
    ∀ᶠ i in l, gap (T.roll f a b i) (anchor t) / len (T.C i) - gap (f (k i)) (anchor t)
      = len (T.roll f a b i) / len (T.C i) - len (f (k i)) := by
  filter_upwards [S.rank, S.mass, h] with i hi hm hf
  rw [gap_of_ge ((anchor_mono ht).trans (T.bounds_roll (S.le h) i).1),
    gap_of_ge ((anchor_mono ht).trans hf.1), len_anchor, len_anchor, T.rateR, rate_F, hm]
  field_simp
  ring

lemma len_bound (h : T.bounds f a b) :
    (fun i => len (T.roll f a b i) / len (T.C i))
    ≤ᵃ[l] (fun i => len (f (k i))) :=
  (S.call_bound_mid h le_rfl (S.le h)).mono_sub ((S.call_shortfall h le_rfl).mono fun _ hi => hi.ge)

lemma call_bound (h : T.bounds f a b) (t : ℝ) :
    (fun i => gap (T.roll f a b i) (anchor t) / len (T.C i))
      ≤ᵃ[l] (fun i => gap (f (k i)) (anchor t)) := by
  rcases le_total t a with ha | ha
  · exact (S.len_bound h).mono_sub ((S.call_shortfall h ha).mono fun _ hi => hi.le)
  rcases le_total t b with hb | hb
  · exact S.call_bound_mid h ha hb
  apply ALE.of_forall
  intro i
  rw [gap_of_le ((T.bounds_roll (S.le h) i).2.trans (anchor_mono hb)), zero_div]
  exact gap_nonneg _ _

omit [l.NeBot] in
lemma roll_to_raw (h : T.bounds f a b) :
    (fun i => gap (T.roll f a b i) (T.raw f i) / len (T.C i))
      ≤ᵃ[l] (fun _ => 0) := by
  refine ALE.trans (ALE.of_eventually ?_) (S.tail h).ale
  filter_upwards [S.rank] with i hi
  exact div_le_div_of_nonneg_right (clip_gap_self _ a b) hi.le

lemma gap_roll (h : T.bounds f a b) (h' : T.bounds f c d) :
    (fun i => gap (T.roll f a b i) (T.roll f c d i) / len (T.C i))
      ≤ᵃ[l] (fun _ => 0) := by
  apply ((S.roll_to_raw h).add (S.call_bound h d)).mono_sub
  filter_upwards [S.rank, h'] with i hi hf
  rw [gap_of_le hf.2, add_zero, sub_zero, sub_zero, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hi.le
  refine le_trans (gap_mono le_rfl (show T.raw f i ⊓ anchor d ≤ T.roll f c d i from le_sup_left)) ?_
  exact gap_add_target _ _ _

lemma call_roll (h : T.bounds f a b) (h' : T.bounds f c d) (t : ℝ) :
    (fun i => gap (T.roll f a b i) (anchor t) / len (T.C i))
      ≤ᵃ[l] (fun i => gap (T.roll f c d i) (anchor t) / len (T.C i)) := by
  apply (S.gap_roll h h').mono_sub
  filter_upwards [S.rank] with i hi
  rw [sub_zero, ← sub_div]
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr (gap_triangle ..)) hi.le

lemma roll_super (h : T.bounds f a b) (h' : T.bounds g c d) :
    (fun i => gap (cadd (T.roll f a b i) (T.roll g c d i))
         (T.roll (fun n => cadd (f n) (g n)) (a+c) (b+d) i) / len (T.C i))
      ≤ᵃ[l] (fun _ => 0) := by
  apply ((S.roll_to_raw h).add (S.roll_to_raw h')).mono_sub
  filter_upwards [S.rank, S.raw_super f g] with i hi hi'
  rw [add_zero, sub_zero, sub_zero, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hi.le
  have hc := inCap_cadd (T.bounds_roll (f := f) (S.le h) i) (T.bounds_roll (f := g) (S.le h') i)
  calc
    _ ≤ gap (cadd (T.roll f a b i) (T.roll g c d i)) (T.raw (fun n => cadd (f n) (g n)) i) := by
      simpa only [hc.clip_eq] using! gap_clip_le (cadd (T.roll f a b i) (T.roll g c d i))
        (T.raw (fun n => cadd (f n) (g n)) i) (a+c) (b+d)
    _ ≤ _ := (gap_mono le_rfl hi').trans (cadd_gap_le ..)

lemma super_call (h : T.bounds f 0 b) (h' : T.bounds g 0 d) {e : ℝ}
    (hs : T.bounds (fun n => cadd (f n) (g n)) 0 e) (ht : 0 ≤ t) :
    (fun i => gap (T.roll f 0 b i) (anchor t) / len (T.C i) +
              gap (T.roll g 0 d i) (anchor t) / len (T.C i))
      ≤ᵃ[l] (fun i => gap (T.roll (fun n => cadd (f n) (g n)) 0 e i) (anchor t) / len (T.C i)) := by
  refine ALE.trans ?_ (S.call_roll (h.sum h') hs t)
  apply (S.roll_super h h').mono_sub
  filter_upwards [S.rank] with i hi
  rw [sub_zero, ← add_div, ← sub_div]
  refine div_le_div_of_nonneg_right (sub_le_iff_le_add.mpr ?_) hi.le
  have hp := (T.bounds_roll (f := f) (S.le h) i).1
  have hq := (T.bounds_roll (f := g) (S.le h') i).1
  rw [anchor_zero] at hp hq
  exact (superadd_gap_anchor hp hq ht).trans (gap_triangle ..)

lemma good_of_call_and_order (hf : T.bounds f a b)
    (calls : ∀ t, a ≤ t → t ≤ b →
      (fun i => gap (f (k i)) (anchor t)) ≤ᵃ[l]
        (fun i => gap (T.roll f a b i) (anchor t) / len (T.C i)))
    (order : ∀ {g : T.Test} {c d : ℝ}, T.bounds f c d → T.bounds g c d →
      (∀ᶠ i in l, f (k i) ≤ g (k i)) →
      (fun i => gap (T.roll f c d i) (T.roll g c d i) / len (T.C i)) ≤ᵃ[l] (fun _ => 0)) :
    T.Good f where
  bounded := ⟨_,_,hf⟩
  law h t := by
    refine (S.call_bound h t).tendsto_sub (ALE.trans ?_ (S.call_roll hf h _))
    rcases le_total t a with ha | ha
    · apply (calls a le_rfl (S.le hf)).mono_sub
      filter_upwards [S.call_shortfall hf ha, S.call_shortfall hf le_rfl] with i hi hi'
      exact neg_le_neg_iff.mp (by rw [neg_sub, neg_sub, hi, hi'])
    rcases le_total t b with hb | hb
    · exact calls t ha hb
    apply ALE.of_eventually
    filter_upwards [S.rank, hf] with i hi hfi
    rw [gap_of_le (hfi.2.trans (anchor_mono hb))]
    exact div_nonneg (gap_nonneg _ _) hi.le
  order h h' hle := by
    refine ALE.tendsto (ALE.of_eventually ?_) (order h h' hle)
    filter_upwards [S.rank] with i hi
    exact div_nonneg (gap_nonneg _ _) hi.le

end Sound

end Trial

end OAI.NumberTheory.BSD.RADCOM.C04.Join
