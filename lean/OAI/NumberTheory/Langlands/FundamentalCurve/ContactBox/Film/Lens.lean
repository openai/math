module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Kernels
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox.Blink

/-!
# Opening an eye through the thin limit
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox

open Filter hiding map_inf map_sup map_bot map_top
open _root_.Topology _root_.MeasureTheory

namespace Film

variable {ι : Type} {U : UFrame ι}
variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [SecondCountableTopology K] {S : Site K}
    {I : Type} [Fintype I] {V : ι → Tray K I}
variable {w : Shape I} {R : ∀ n, Rack (V n) w}
   {k l : I} {r : Ray K}

/-- Thin limit of the opened rack. -/
structure Lens (X : Film U R) (S : Site K) (i j : I) where
  ne : i ≠ j
  h (n) : (R n).Counts w (V n).v S
  o (n) : (R n).Opened S i j
  Y : Film U (fun n => (o n).big)

namespace Lens

variable {X : Film U R} {i j : I} (Z : X.Lens S i j)

def pad := X.pad Z.Y (fun n => (Z.o n).via)

lemma le {x y} : Z.pad x ≤ Z.pad y ↔ x ≤ y := X.mono_pad ..

lemma rk_pad (x) : rk (Z.pad x) = rk x := by
  rw [pad,X.rank_pad,div_self w.vol_pos.ne',one_mul]

lemma img (a : Signal U V k l r) (x) : Z.pad ((X.act a).img x) = (Z.Y.act a).img (Z.pad x) :=
  X.pad_img _ _ (.of_forall fun _ => congrFun Option.map_id.symm _) _

lemma kernel (a : Signal U V k l r) : Z.pad (X.kernel a) = Z.Y.kernel a := by
  rw [Film.kernel,pad,act,
    X.pad_pre _ _ (.of_forall fun _ => congrFun Option.map_id.symm _),map_bot]; rfl

lemma spare (c hc i A) : Z.pad (X.spare c hc i A) = Z.Y.spare c hc i A := by
  rw [pad,Film.spare,X.pad_cls]
  exact Z.Y.cong (.of_forall fun n => (Z.o n).via.spare ..)

def cut (F) (h : S.Covers (w i) (w j) F) : Z.Y.L :=
  Z.Y.cls fun n => (Z.o n).cut F h

variable {F G : Light K}

lemma rank (h : S.Covers (w i) (w j) F) :
    rk (Z.cut F h) = w.vol / w i * S.toll F := by
  have e : rk (Z.cut F h) / w.vol = S.toll F / w i :=
    Z.Y.eq_frac _ _ (.of_forall fun n => (Z.o n).rank _)
  rw [(div_eq_iff w.vol_pos.ne').mp e]
  ring

lemma mono (hf : S.Covers (w i) (w j) F) (hg : S.Covers (w i) (w j) G)
    (le : S.On F G) :
    Z.cut F hf ≤ Z.cut G hg :=
  Z.Y.mono (.of_forall fun n => (Z.o n).mono _ _ le)

variable [T2Space K]

lemma slide (a : Signal U V i j r) (h : S.Covers (w i) (w j) (F+r.val))
    (hf : S.Covers (w i) (w j) F) :
    (Z.Y.act a).img (Z.cut (F+r.val) h) ≤ Z.cut F hf := by
  have le (t) : F + r.val.trim t ≤ F + r.val :=
    fun z => add_le_add le_rfl (r.val.trim_le t z)
  rw [(Z.Y.act a).gc]
  refine le_of_rank_limit (fun t => Z.cut _ (h.smaller (le t))) ?_
    (fun t ht => ⟨Z.mono _ _ (S.on_of_le (le t)),?_⟩)
  · simp only [Z.rank,S.toll_add]
    exact (tendsto_const_nhds.add (Light.integral_trim (S.vol_int _))).const_mul _
  rw [← (Z.Y.act a).gc, act,cut,Z.Y.img]
  apply Z.Y.mono
  filter_upwards [a.entries,a.thin.eventually (r.clears (r.val.trim_under ht))]
    with n entry cl
  obtain ⟨d,e⟩ := entry
  rw [e.val]
  exact (Z.o n).slide _ _ e.src e.tgt (by rw [e.A,e.F]; exact cl)

lemma reverse (a : Signal U V j i F.back.ray) (h : S.Covers (w i) (w j) F) :
    Z.cut F h ≤ Z.Y.kernel a := by
  refine le_of_rank_limit (fun t => Z.cut _ (h.smaller (F.trim_le t))) ?_
    (fun t ht => ⟨Z.mono _ _ (S.on_of_le (F.trim_le t)),?_⟩)
  · simp only [Z.rank]
    exact (Light.integral_trim (S.vol_int _)).const_mul _
  rw [Film.kernel, ← (Z.Y.act a).gc, act,cut,Z.Y.img,Z.Y.bot_cls]
  apply Z.Y.mono
  have hu : (F.trim t).back.Under F.back.ray.val := by simpa using (F.trim_under ht).back
  filter_upwards [a.entries,a.thin.eventually (F.back.ray.clears hu)]
    with n entry cl
  obtain ⟨d,e⟩ := entry
  rw [e.val]
  exact (Z.o n).reverse _ e.src e.tgt (by rw [e.A,e.F]; exact cl)

lemma slit (a : Signal U V i j r) (h : S.Covers (w i) (w j) r.val) :
    Z.pad (X.kernel a) = Z.cut r.val h := by
  symm
  refine eq_of_le_of_rk_ge ?_ ?_
  · rw [Z.kernel,Film.kernel, ← (Z.Y.act a).gc]
    have hz := h.smaller (F := 0) (fun _ => r.val.nonneg _)
    have zero : Z.cut 0 hz = ⊥ := by
      symm; apply eq_of_le_of_rk_ge bot_le; rw [rk_bot,Z.rank,Site.toll_zero,mul_zero]
    rw [← zero]
    simpa only [zero_add] using Z.slide a (by simpa) hz
  · rw [Z.rk_pad,Z.rank, ← S.cost_ne Z.ne]
    exact X.kernel_upper Z.h a (fun e => (Z.ne e).elim)

lemma slit_ray (a : Signal U V i j F.ray) (h : S.Covers (w i) (w j) F) :
    Z.pad (X.kernel a) = Z.cut F h := by
  simpa using Z.slit a (by simpa)

include Z
section
variable {s : Ray K} (a : Signal U V i j r) (b : Signal U V i j s)

lemma ker_rank (h : S.Covers (w i) (w j) r.val) :
    rk (X.kernel a) = w.vol / w i * S.toll r.val := by
  rw [← Z.rk_pad, Z.slit a h, Z.rank]

lemma ker_mono (hr : S.Covers (w i) (w j) r.val) (hs : S.Covers (w i) (w j) s.val)
    (le : S.On r.val s.val) :
    X.kernel a ≤ X.kernel b := by
  rw [← Z.le,Z.slit a hr,Z.slit b hs]
  exact Z.mono _ _ le

lemma ker_press (hr : S.Covers (w i) (w j) r.val) (hs : S.Covers (w i) (w j) s.val)
    {Y : Light K} (hy : Y.Away) (hc : r.val.Clears s.val Y) (hd : w j ≤ S.depth Y) :
    X.kernel a ≤ X.kernel b := by
  rw [← Z.le,Z.slit a hr,Z.slit b hs]
  exact Z.Y.mono (.of_forall fun n => (Z.o n).press _ _ hy hc hd)

end

variable (a : Signal U V i j F.ray)

lemma ker_slide (b : Signal U V i j G.ray) (c : Signal U V i j (F+G).ray)
    (h : S.Covers (w i) (w j) (F+G)) :
    (X.act b).img (X.kernel c) ≤ X.kernel a := by
  have hf := h.smaller (F := F) (fun z => le_add_of_nonneg_right (G.nonneg z))
  rw [← Z.le,Z.img,Z.slit_ray c h,Z.slit_ray a hf]
  simpa using Z.slide b (by simpa) hf

lemma ker_flip (b : Signal U V j i F.back.ray) (h : S.Covers (w i) (w j) F) :
    X.kernel a ≤ X.kernel b := by
  rw [← Z.le,Z.slit_ray a h,Z.kernel]
  exact Z.reverse b h

lemma ker_beam (h : S.Covers (w i) (w j) F) {c : ∀ n, (V n).C} (hc)
    {A B : Light K} (ha : ∀ n, A.mass ≤ (V n).v (c n))
    (hb : ∀ n, B.mass ≤ (V n).v (c n)) (hs : A.Clears B F) :
    X.spare c hc i A ⊓ X.kernel a ≤ X.spare c hc j B := by
  rw [← Z.le,map_inf,Z.spare,Z.spare,Z.slit_ray a h,Film.spare,cut,Z.Y.inf_cls]
  exact Z.Y.mono (.of_forall fun n => (Z.o n).beam _ (hc n) (ha n) (hb n) hs)

end Lens
end Film

end OAI.NumberTheory.Langlands.FundamentalCurve.ContactBox
