module
public import OAI.NumberTheory.BSD.RADCOM.C13.MatchDefs
public import OAI.NumberTheory.BSD.RADCOM.C13.MixedRank
public import OAI.NumberTheory.BSD.RADCOM.C13.MixedBasic
import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Basic
import OAI.NumberTheory.BSD.RADCOM.HMat.DetBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.Cross
import OAI.NumberTheory.BSD.RADCOM.Cat.LocLen.Objects
import OAI.NumberTheory.BSD.RADCOM.Cat.Box
import OAI.NumberTheory.BSD.RADCOM.Pencil.Basic
import OAI.NumberTheory.BSD.RADCOM.C13.MixedProduct

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C13.Match

open Filter Topology HMat
variable {T : Tower} {m u : Finset ℕ} {d e D Q : HMat ℕ}

/-- Uniformly injective section (for mixed-domain exact pens satisfying
the determinant law for a strict local length). -/
structure Safe (T : Tower) (m u : Finset ℕ) (d : HMat ℕ) (s : T.A) : Prop where
  width : d.Width (m ∪ u)
  nonneg : 0 ≤ d
  mem : s ∈ T.H d
  mono {C : Sheet} {F : Pen T C} {ℓ : C.LocLen} [ℓ.Strict] {c : ℝ} :
    F.MixedEx m u 0 → F.IsLocal ℓ →
    (∀ ⦃A⦄, A ∈ F.dom → ℓ.obj (F.obj A) = c * (A.restr m).det) →
    ∀ {A}, A ∈ F.dom → (F.map A (A+d) s).Mono

/-- Sequence of pairs of such sections used for the comparison. -/
structure Plan (T : Tower) (m u : Finset ℕ) (D : HMat ℕ) where
  frame : Frame m u D
  R : ℕ → HMat ℕ
  small : Tendsto (fun n => (R n).onSet m) atTop (𝓝 0)
  s : ℕ → T.A
  t : ℕ → T.A
  left (n) : Safe T m u (R n) (s n)
  right (n) : Safe T m u (R n + D) (t n)

section Walk

private def Reach (T : Tower) (m u : Finset ℕ) (d : HMat ℕ) : Prop :=
  ∃ s, Safe T m u d s

variable [T.Laws]

private theorem Reach.zero : Reach T m u 0 := by
  refine ⟨1,.zero, le_rfl, T.one_mem, ?_⟩
  intro C F ℓ _ c hf hl det A ha
  rw [add_zero, hf.map_one ha]
  exact Sheet.Ob.mono_id _

private theorem Reach.add (hd : Reach T m u d) (he : Reach T m u e) :
    Reach T m u (d+e) := by
  obtain ⟨s,h⟩ := hd
  obtain ⟨t,h'⟩ := he
  refine ⟨s*t,h.width.add h'.width, add_nonneg h.nonneg h'.nonneg, T.mul_mem h.mem h'.mem, ?_⟩
  intro C F ℓ _ c hf hl det A ha
  have hb := mixedDom.add (hf.mixed ha) h.width h.nonneg
  have hc := mixedDom.add hb h'.width h'.nonneg
  rw [← add_assoc, mul_comm, ← hf.map_comp ha (hf.mem hb) (hf.mem hc)
    (by simpa using h.mem) (by simpa using h'.mem)]
  exact (h'.mono hf hl det (hf.mem hb)).comp (h.mono hf hl det ha) (by simp)

variable [Pen.Steps]

private theorem Reach.step (hon : d.On (m ∪ u)) (hd : d.Step)
    (hne : d.onSet m ≠ 0) : Reach T m u d := by
  obtain ⟨s,t,p⟩ := T.exists_pencil hd
  refine ⟨s, hd.width hon, hd.nonneg, p.1, ?_⟩
  intro C F ℓ _ c hf hl det A ha
  exact hf.mono_map_det hl det ha hon hd hne p

private theorem Reach.ray {v : QRow ℕ}
    (vr : v.Ray .E) (vc : v.Cols (m ∪ u)) (vn : v.colsOn m ≠ 0)
    {a : ℚ} (ha : 0 < a) : Reach T m u (a • v.sq) := by
  apply step (vc.sq.rat_smul _) (vr.step.rat_smul ha.le)
  rwa [onSet_rat_smul, onSet_sq, Ne, smul_eq_zero_iff_right ha.ne', QMat.sq_eq_zero]

/-- With a marker reserve available, any PSD width can be walked with
steps touching markers. For a pure auxiliary step, spend a fraction
of reserve and rotate by the parallelogram identity. -/
private theorem reserve (col : ∀ i ∈ m ∪ u, color i = .E) {v : QRow ℕ}
    (vr : v.Ray .E) (vc : v.Cols (m ∪ u)) (vn : v.colsOn m ≠ 0)
    (hw : d.Width (m ∪ u)) (hd : 0 ≤ d) :
    ∀ a : ℚ, 0 < a → Reach T m u (d + a • v.sq) := by
  refine Pen.Steps.walk .zero hw hd zero_lt_one
    (P := fun d => ∀ a : ℚ, 0 < a → Reach T m u (d + a • v.sq)) ?_ ?_
  · exact fun a ha => by rw [zero_add]; exact .ray vr vc vn ha
  · intro e d _ hon hd _ _ _ ih a ha
    rw [add_right_comm]
    by_cases hm : d.onSet m ≠ 0
    · exact (ih a ha).add (.step hon hd hm)
    obtain ⟨c,w,b,wr,wc,hb,rfl⟩ := hd.exists_ray hon
    have wm : w.colsOn m = 0 := by
      rw [not_ne_iff, onSet_rat_smul, onSet_sq,
        smul_eq_zero_iff_right hb.ne', QMat.sq_eq_zero] at hm
      exact hm
    have wr' : w.Ray .E := by
      by_cases hc : c = .E
      · exact hc ▸ wr
      have wz : w = 0 := by
        ext i j : 1
        change w i j = 0
        by_contra h
        exact hc ((wr.color h).trans (col j (wc h)))
      rw [wz]
      exact .zero
    obtain ⟨t,ht,ht'⟩ := exists_between (lt_min (div_pos ha hb) zero_lt_one)
    have hr : 0 < a - b*t^2 := by
      rw [sub_pos,mul_comm, ← lt_div_iff₀ hb]
      rw [sq]
      exact (mul_le_of_le_one_right ht.le (lt_min_iff.mp ht').2.le).trans_lt (lt_min_iff.mp ht').1
    rw [show
      e + a • v.sq + b • w.sq =
      e + (a - b*t^2) • v.sq +
        (b/2) • (t • v + w).sq + (b/2) • (t • v - w).sq by
      rw [QMat.sq_add, QMat.sq_sub, QMat.sq_rat_smul]
      module]
    have vc' : (t • v).Cols (m ∪ u) := by
      rw [← Rat.cast_smul_eq_qsmul ℝ]; exact vc.smul _
    refine ((ih _ hr).add (.ray ((vr.rat_smul _).add wr') (vc'.add wc)
      ?_ (half_pos hb))).add (.ray ((vr.rat_smul _).sub wr') (vc'.sub wc)
      ?_ (half_pos hb)) <;> simp [wm, ht.ne', vn]

end Walk

theorem Frame.plan (h : Frame m u D) (T : Tower) [T.Laws] [Pen.Steps] :
    Nonempty (Plan T m u D) := by
  rcases m.eq_empty_or_nonempty with he | ⟨i,hi⟩
  · have hz := h.markerless he
    subst D
    obtain ⟨s, hs⟩ : Reach T m u 0 := .zero
    exact ⟨⟨h, fun _ => 0, by simp,
      fun _ => s, fun _ => s, fun _ => hs, fun _ => by simpa⟩⟩
  let v := QMat.unitRow i
  have col : OAI.NumberTheory.BSD.RADCOM.color i = .E := h.color i (Finset.mem_union_left _ hi)
  have vr : v.Ray .E := by rw [← col]; exact .unitRow i
  have vc : v.Cols (m ∪ u) := QMat.cols_unitRow (Finset.mem_union_left _ hi)
  have vn : v.colsOn m ≠ 0 := by
    rw [(QMat.colsOn_eq_self_coe ..).mpr (QMat.cols_unitRow hi)]
    intro hz
    simpa [v, QMat.unitRow_apply] using congrArg (fun w : QRow ℕ => w () i) hz
  obtain ⟨q,-,hq,tq⟩ := exists_seq_strictAnti_tendsto (0 : ℚ)
  have both (n : ℕ) : ∃ (R : HMat ℕ) (s t : T.A),
      R.onSet m = q n • (diagId m + v.sq).onSet m ∧
      Safe T m u R s ∧ Safe T m u (R + D) t := by
    have hz : 0 ∈ mixedDom m u (-diagId m) :=
      ⟨.zero, by simpa using posDefOn_diagId m⟩
    have eq : (-D).onSet m = (0 : HMat ℕ).onSet m := by simp [h.marker]
    obtain ⟨A,hA,hl,hr,he⟩ := mixedDom.upper_pair
      (mixedDom.change hz h.width.neg eq) hz eq.le (hq n)
    have hd : 0 ≤ A + D := neg_le_iff_add_nonneg.mp hl
    obtain ⟨s,hs⟩ := reserve (T := T) h.color vr vc vn hA.1 hr (q n) (hq n)
    obtain ⟨t,ht⟩ := reserve (T := T) h.color vr vc vn (hA.1.add h.width) hd (q n) (hq n)
    refine ⟨_,s,t,?_,hs, by rw [add_right_comm]; exact ht⟩
    rw [onSet_add, he, zero_add, onSet_add, onSet_rat_smul, onSet_rat_smul, smul_add]
  choose R s t hm hs ht using both
  refine ⟨⟨h,R,?_,s,t,hs,ht⟩⟩
  simp_rw [hm, ← Rat.cast_smul_eq_qsmul ℝ]
  have cont : Continuous (fun r : ℚ => (r : ℝ)) := by fun_prop
  simpa [Function.comp_def] using
    ((cont.tendsto _).comp tq).smul_const ((diagId m + v.sq).onSet m)

/-! ## Analysis in one sheet -/
open Sheet

/-- Mixed pencil on full domain, with determinant rank law. -/
structure System (m u : Finset ℕ) {C : Sheet} (F : Pen T C) (ℓ : C.LocLen) : Prop
    extends F.MixedEx m u 0 where
  loc : F.IsLocal ℓ
  law : ∃ c : ℝ, ∀ ⦃A⦄, A ∈ F.dom → ℓ.obj (F.obj A) = c * (A.restr m).det

namespace Plan
variable {C : Sheet} (P : Plan T m u D) {t : HMat ℕ}

include P

theorem marker (Q) : (Q+D).onSet m = Q.onSet m := by
  rw [onSet_add, P.frame.marker, add_zero]

theorem shift (hq : Q ∈ mixedDom m u t) : Q+D ∈ mixedDom m u t :=
  mixedDom.twist hq P.frame.width P.frame.marker

theorem lower (hq : Q ∈ mixedDom m u t) :
    ∀ᶠ n in atTop, Q - P.R n ∈ mixedDom m u t := by
  have h : Tendsto (fun n => Q - (P.R n).onSet m) atTop (𝓝 Q) := by
    simpa using P.small.const_sub Q
  filter_upwards [h.eventually (mixedDom.eventually_mem hq)] with n hn
  exact mixedDom.change (hn (hq.1.sub ((P.left n).width.onSet _)))
    (hq.1.sub (P.left n).width) (by simp)

variable (F : Pen T C)

/-- Pair into the two endpoint values. We use its image as an
approximate graph. -/
def span (Q : HMat ℕ) (n : ℕ) : C.Arr :=
  (F.map (Q - P.R n) Q (P.s n)).pair (F.map (Q - P.R n) (Q+D) (P.t n))

theorem span_on (Q n) :
    P.span F Q n :ₒ F.obj (Q - P.R n) ⟶ F.obj Q ⊞ F.obj (Q+D) :=
  (F.map_on ..).pair (F.map_on ..)

theorem fst_span (Q n) :
    (F.obj Q).fst (F.obj (Q+D)) ⊚ P.span F Q n = F.map (Q - P.R n) Q (P.s n) := by
  simp [span]

theorem snd_span (Q n) :
    (F.obj Q).snd (F.obj (Q+D)) ⊚ P.span F Q n =
      F.map (Q - P.R n) (Q+D) (P.t n) := by
  simp [span]

theorem smem (Q) (n) : P.s n ∈ T.H (Q - (Q - P.R n)) := by simpa using (P.left n).mem
theorem tmem (Q) (n) : P.t n ∈ T.H (Q+D - (Q - P.R n)) := by
  rw [add_sub_right_comm, sub_sub_cancel]
  exact (P.right n).mem

variable {F} {n : ℕ}

theorem natural {G : Pen T C} {a} (hf : F.Hom G a)
    (hq : Q ∈ F.dom ∩ G.dom) (hd : Q+D ∈ F.dom ∩ G.dom)
    (hn : Q - P.R n ∈ F.dom ∩ G.dom) :
    (a Q ⊞ a (Q+D)).map (P.span F Q n).im ≤ (P.span G Q n).im := by
  have h : (a Q ⊞ a (Q+D)) ⊚ P.span F Q n = P.span G Q n ⊚ a (Q - P.R n) := by
    unfold span
    rw [Arr.plus_pair, Arr.pair_comp, hf.natural hn hq (P.smem ..),
      hf.natural hn hd (P.tmem ..)]
    · simp
    · rw [Pen.tgt_map, (hf.on hq).src]
    · rw [Pen.tgt_map, (hf.on hd).src]
  rw [← Arr.im_comp, h, Arr.im_comp]
  exact Arr.map_le_im ..

theorem span_shift (d Q) (n) :
    P.span (F.shift d) Q n = P.span F (Q+d) n := by
  unfold span Pen.shift Pen.slice
  simp only
  rw [add_sub_right_comm Q, add_right_comm Q d]

variable {ℓ : C.LocLen} (H : System m u F ℓ)
include H

theorem same (hq : Q ∈ mixedDom m u 0) :
    ℓ.obj (F.obj Q) = ℓ.obj (F.obj (Q+D)) := by
  obtain ⟨c,hc⟩ := H.law
  rw [hc (H.mem hq), hc (H.mem (P.shift hq)), restr_eq_restr_iff.mpr (P.marker Q)]

theorem tendsto (hq : Q ∈ mixedDom m u 0) :
    Tendsto (fun n => ℓ.obj (F.obj (Q - P.R n))) atTop (𝓝 (ℓ.obj (F.obj Q))) := by
  obtain ⟨c,hc⟩ := H.law
  have cont : Continuous (fun B => c * ((Q - B).restr m).det) := by fun_prop
  have h := (cont.tendsto 0).comp P.small
  simp only [Function.comp_def, sub_zero] at h
  rw [hc (H.mem hq)]
  refine h.congr' ?_
  filter_upwards [P.lower hq] with n hn
  rw [hc (H.mem hn), sub_restr, sub_restr, restr_onSet_self]

variable [ℓ.Strict]

private theorem left_mono (hn : Q - P.R n ∈ mixedDom m u 0) :
    (F.map (Q - P.R n) Q (P.s n)).Mono := by
  obtain ⟨c,hc⟩ := H.law
  simpa using (P.left n).mono H.toMixedEx H.loc hc (H.mem hn)

theorem mono (hn : Q - P.R n ∈ mixedDom m u 0) : (P.span F Q n).Mono :=
  (P.left_mono H hn).pair_left _

theorem length (hq : Q ∈ mixedDom m u 0) :
    Tendsto (fun n => ℓ (P.span F Q n).im) atTop (𝓝 (ℓ.obj (F.obj Q))) := by
  refine (P.tendsto H hq).congr' ?_
  filter_upwards [P.lower hq] with n hn
  rw [← (P.span_on F Q n).src]
  exact (ℓ.arr_of_mono (P.mono H hn)
    (by rw [(P.span_on F Q n).src]; exact H.loc (H.mem hn))).symm

theorem fst (hq : Q ∈ mixedDom m u 0) :
    Tendsto (fun n => ℓ (((F.obj Q).fst (F.obj (Q+D))).map (P.span F Q n).im))
      atTop (𝓝 (ℓ.obj (F.obj Q))) := by
  refine (P.tendsto H hq).congr' ?_
  filter_upwards [P.lower hq] with n hn
  rw [← Arr.im_comp, fst_span]
  simpa only [LocLen.arr, Pen.src_map] using
    (ℓ.arr_of_mono (P.left_mono H hn) (by simpa using H.loc (H.mem hn))).symm

theorem snd (hq : Q ∈ mixedDom m u 0) :
    Tendsto (fun n => ℓ (((F.obj Q).snd (F.obj (Q+D))).map (P.span F Q n).im))
      atTop (𝓝 (ℓ.obj (F.obj (Q+D)))) := by
  rw [← P.same H hq]
  refine (P.tendsto H hq).congr' ?_
  filter_upwards [P.lower hq] with n hn
  rw [← Arr.im_comp, snd_span]
  obtain ⟨c,hc⟩ := H.law
  have hm := (P.right n).mono H.toMixedEx H.loc hc (H.mem hn)
  rw [← add_assoc, sub_add_cancel] at hm
  simpa only [LocLen.arr, Pen.src_map] using
    (ℓ.arr_of_mono hm (by simpa using H.loc (H.mem hn))).symm

/-- Also gives asymptotic transport of matching cuts, even on a tail:
their lengths are equal; intersection of relation with product has
length asymptotically at least that common length. -/
theorem cuts [T.Laws] [Pen.Steps] [C.Reg]
    {X : HMat ℕ → C.Cut} (hq : Q ∈ mixedDom m u t)
    (sub : mixedDom m u t ⊆ F.dom) (hx : (F.over (mixedDom m u t)).LexCut X) :
    ℓ (X Q) = ℓ (X (Q+D)) ∧
    ∀ c < ℓ (X Q), ∀ᶠ n in atTop,
      c ≤ ℓ ((P.span F Q n).im ⊓ (F.obj Q).box (F.obj (Q+D)) (X Q) (X (Q+D))) := by
  have hm : (F.over (mixedDom m u t)).MixedEx m u t :=
    ⟨H.toEx.over sub (by rw [H.supp]; exact mixedDom.domain ..), H.supp, rfl⟩
  have hl : (F.over (mixedDom m u t)).IsLocal ℓ := fun _ h => H.loc (sub h)
  have hd := P.shift hq
  refine ⟨hm.cut_eq hl hx hq hd (P.marker Q).symm, fun c hc => ?_⟩
  have hlt : ℓ.obj (F.obj Q) - ℓ (X Q) + c < ℓ.obj (F.obj Q) := by linarith only [hc]
  filter_upwards [P.lower hq,
    (P.tendsto H (H.mixed (sub hq))).eventually (lt_mem_nhds hlt)] with n hn hlen
  have corank : ℓ.obj (F.obj (Q - P.R n)) - ℓ (X (Q - P.R n)) ≤
      ℓ.obj (F.obj Q) - ℓ (X Q) :=
    (hm.sqConcave_corank hl hx).monotoneOn (mixedDom.domain ..)
      hn hq (sub_le_self _ (P.left n).nonneg)
  have lower : c ≤ ℓ (X (Q - P.R n)) := by linarith only [corank,hlen]
  refine lower.trans ?_
  have spanOn := P.span_on F Q n
  rw [← ℓ.map_eq (P.mono H (H.mixed (sub hn)))
    ((H.loc (sub hn)).of_le (hx.le hn)) (by rw [spanOn.src]; exact hx.le hn)]
  apply ℓ.mono (LocLen.Local.inf_right
    (((H.loc (sub hq)).plus (H.loc (sub hd))).of_le (Ob.box_le_full ..)))
  refine le_inf (Arr.map_le_im ..) ((Ob.le_box_iff ?_).mpr ?_)
  · simpa only [spanOn.tgt] using (P.span F Q n).map_le_full (X (Q - P.R n))
  · rw [← Arr.map_comp, ← Arr.map_comp, fst_span, snd_span]
    exact ⟨hx.action hn hq (P.smem ..), hx.action hn hd (P.tmem ..)⟩

end Plan

end OAI.NumberTheory.BSD.RADCOM.C13.Match
