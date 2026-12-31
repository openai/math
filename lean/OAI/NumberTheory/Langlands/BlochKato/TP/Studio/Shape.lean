module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Cue
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Short
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Badge

/-!
# Short shapes in hyper palettes

A dab has controlled support and height; turning it around costs the
front scale.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

variable {I : ℕ → Type}

def HT.felt (t : HT I) : HB I := HB.mk _ t.fit.qp

def HT.front (t : HT I) : HB I := HB.mk _ t.fit.exponential

def HT.back (t : HT I) : HB I := (-t).front

section

variable {t : HT I} {f : RowSeq I ℝ}

lemma Draw.felt (h : Draw t f) : Draw t.felt f :=
  ((HB.draw_mk _ _).iff).mpr h.eventually

lemma Draw.front (h : Draw t f) : Draw t.front (fun n i => Real.exp (f n i)) :=
  (HB.draw_mk _ _).iff.mpr (h.eventually.mono fun _ hn i => congrArg _ (hn i))

lemma Draw.back (h : Draw t f) : Draw t.back (fun n i => Real.exp (-f n i)) :=
  h.neg.front

namespace Slices

@[scoped ultra_rule] lemma reel_felt (h : Draw t f) : (reel h).felt = reel h.felt := rfl

@[scoped ultra_rule] lemma reel_front (h : Draw t f) : (reel h).front = reel h.front := rfl

@[scoped ultra_rule] lemma reel_back (h : Draw t f) : (reel h).back = reel h.back := rfl

end Slices

end

namespace HT

variable (s t : HT I)

@[simp] lemma felt_zero : (0 : HT I).felt = 0 := by ultra with n i; rfl

@[simp] lemma felt_neg : (-s).felt = -s.felt := by ultra with n i; rfl

@[simp] lemma felt_add : (s + t).felt = s.felt + t.felt := by ultra with n i; rfl

@[simp] lemma felt_le : s.felt ≤ t.felt ↔ s ≤ t :=
  ((draw s).felt.le (draw t).felt).trans ((draw s).le (draw t)).symm

@[simp] lemma felt_inj : s.felt = t.felt ↔ s = t :=
  ((draw s).felt.eq (draw t).felt).trans ((draw s).eq (draw t)).symm

lemma front_nonneg : 0 ≤ t.front := by
  ultra with n i
  exact (Real.exp_pos _).le

lemma back_nonneg : 0 ≤ t.back := front_nonneg _

@[simp] lemma front_neg : (-t).front = t.back := rfl

@[simp] lemma back_neg : (-t).back = t.front := by rw [back, neg_neg]

@[simp] lemma front_back : t.front * t.back = 1 := by
  ultra with n i
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

@[simp] lemma back_front : t.back * t.front = 1 := by rw [mul_comm, front_back]

lemma front_add : (s + t).front = s.front * t.front := by
  ultra with n i
  rw [Real.exp_add]

lemma back_add : (s + t).back = s.back * t.back := by
  ultra with n i
  rw [neg_add, Real.exp_add]

lemma front_mono : Monotone (front (I := I)) := by
  intro _ _ h
  ultra [h] with n hn i
  exact Real.exp_le_exp.mpr (hn i)

lemma back_anti : Antitone (back (I := I)) :=
  fun _ _ h => front_mono (neg_le_neg h)

end HT

variable {K : Type} [Group K] [TopologicalSpace K]

/-- Shape data lifted row by row. -/
def HS.Dab (E : HS I K) (c : HT I) (r : ℝ) (h : HB I) : Prop :=
  ∀ᶠ n in uf.f, ∀ i, (reps E n i).Sash (reps c n i - r) (reps c n i + r) (reps h n i)

variable {E F : HS I K} {c : HT I} {r : ℝ} {h k : HB I}

namespace Slices

@[scoped ultra_rule] lemma reel_dab {e f g} (he : Draw E e) (hc : Draw c f) (hh : Draw h g) :
    (reel he).Dab (reel hc) r (reel hh) ↔
      ∀ᶠ n in uf.f, ∀ i, (e n i).Sash (f n i - r) (f n i + r) (g n i) := by
  change E.Dab c r h ↔ _
  unfold HS.Dab
  apply eventually_congr
  filter_upwards [he.eventually, hc.eventually, hh.eventually] with _ he hc hh
  exact forall_congr' fun i => by rw [he i, hc i, hh i]

end Slices

lemma Cue.short (he : Cue E c) : E.Short := by
  have ha : TimeFit (fun n i => |reps c n i|) := by
    simpa only [TimeFit, abs_abs] using c.fit
  apply HS.InBox.short (t := HT.mk _ (ha.add (.const 0.8)))
  ultra [he] with n hn i
  intro z hz
  have hh := abs_le.mp (hn i z hz)
  exact abs_le.mpr ⟨by linarith [neg_abs_le (reps c n i)], by linarith [le_abs_self (reps c n i)]⟩

lemma Seam.Sash.span_center {e : Seam K} {c h : ℝ}
    (he : e.Sash (c-r) (c+r) h) (z) (hz : e z ≠ 0) : |z.1.toAdd - c| ≤ r :=
  abs_le.mpr ⟨by linarith [(he.span z hz).1], by linarith [(he.span z hz).2]⟩

lemma Seam.Sash.flip_center {e : Seam K} {c h : ℝ} (he : e.Sash (c-r) (c+r) h) :
    e.flip.Sash (-c-r) (-c+r) (2 * Real.exp c * h) := by
  rw [show -c-r = -(c+r) by ring, show -c+r = -(c-r) by ring]
  apply he.flip.mono (mul_le_mul_of_nonneg_right _ he.thick)
  rw [mul_comm, Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos c).le
  exact (Real.exp_le_exp.mpr (show r ≤ Real.log 2 by linarith [he.short, he.lo_hi])).trans_eq
    (Real.exp_log (by norm_num))

namespace HS.Dab

lemma nonneg (he : E.Dab c r h) : 0 ≤ E := by
  ultra [he] with n hn i
  exact (hn i).nonneg

lemma thick (he : E.Dab c r h) : 0 ≤ h := by
  ultra [he] with n hn i
  exact (hn i).thick

lemma cue (he : E.Dab c r h) : Cue E c := by
  ultra [he] with n hn i
  intro z hz
  refine ((hn i).span_center z hz).trans ?_
  linarith [(hn i).short, Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]

lemma short (he : E.Dab c r h) : E.Short := he.cue.short

lemma turn (he : E.Dab c r h) :
    (turn E).Dab (-c) r (2 * c.front * h) := by
  ultra [he] with n hn i
  exact (hn i).flip_center

lemma grow (he : E.Dab c r h) (hk : h ≤ k) : E.Dab c r k := by
  ultra [he, hk] with n hn hk i
  exact (hn i).mono (hk i)

lemma mono (he : E.Dab c r h) (hf : 0 ≤ F) (hle : F ≤ E) : F.Dab c r h := by
  ultra [he, hf, hle] with n hn hf hle i
  exact (hn i).subedge (hf i) (hle i)

lemma smul (he : E.Dab c r h) (hk : 0 ≤ k) : (k • E).Dab c r (k * h) := by
  ultra [he, hk] with n hn hk i
  exact (hn i).smul (hk i)

lemma add (he : E.Dab c r h) (hf : F.Dab c r k) : (E + F).Dab c r (h + k) := by
  ultra [he, hf] with n he hf i
  refine ⟨add_nonneg (he i).nonneg (hf i).nonneg, (he i).lo_hi,
    add_nonneg (he i).thick (hf i).thick, (he i).short,
    fun z => add_le_add ((he i).le z) ((hf i).le z), ?_⟩
  intro z hz
  by_cases h : reps E n i z = 0
  · apply (hf i).span z
    change reps E n i z + _ ≠ 0 at hz
    rwa [h, zero_add] at hz
  · exact (he i).span z h

lemma widen (he : E.Dab c r h) {s : ℝ} (hs : r ≤ s) (hw : 2 * s < Real.log 2) :
    E.Dab c s h := by
  ultra [he] with n hn i
  refine ⟨(hn i).nonneg, by linarith [(hn i).lo_hi], (hn i).thick,
    by linarith, (hn i).le, fun z hz => ?_⟩
  exact ⟨(sub_le_sub_left hs _).trans ((hn i).span z hz).1,
    ((hn i).span z hz).2.trans (by gcongr)⟩

end HS.Dab

lemma HS.Dab.const {e : Seam K} {c h : ℝ} (he : e.Sash (c-r) (c+r) h) :
    (HS.const I e).Dab (HT.const I c) r (HB.const I h) := by
  ultra with n i
  exact he

/-- Fixed seam of postcard size. -/
def Postcard (e : Seam K) : Prop := ∃ c h, e.Sash (c-0.06) (c+0.06) h

namespace Postcard

variable {e : Seam K}

lemma nonneg (he : Postcard e) : 0 ≤ e := he.choose_spec.choose_spec.nonneg

lemma compact [CompactSpace K] (he : Postcard e) : HasCompactSupport e :=
  he.choose_spec.choose_spec.compact

lemma flip (he : Postcard e) : Postcard e.flip :=
  ⟨_, _, he.choose_spec.choose_spec.flip_center⟩

lemma turn (he : Postcard e) : Postcard (turn e) := he.flip

end Postcard

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
