module

public import OAI.NumberTheory.Langlands.AG.Tiny.Panel.Spot.Pairing
import OAI.NumberTheory.Langlands.AG.ZerosTensor

/-! # Ready panel gives general ratio -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space QC

open Filter

variable {k : Type} [Field k] {X Y Z W : Space k}
  {I J : QIdeal X} {z : Z ⟶ X} {ι : Type}

namespace Tiny


open QIdeal hiding pull pull_comp
variable {j : QIdeal X} {h : Y ⟶ X} {w : W ⟶ Y} {H : W ⟶ Z} {D : Stamp Y}

namespace Panel

variable {L : ι → Line Z} {s : ∀ i, (L i).sheaf.Sec}
variable (P : Panel z L s) (E : Edge I z L s) (i : ι) {S T : Space k}

lemma spans {l : T ⟶ Z} {x : T ⟶ P.U} (e : l ≫ z = x ≫ P.a) :
    (cut (L i) (s i)).pull l = (spanOne (P.t i)).pull x := by
  erw [pull_cut, pull_spanOne, ← cut_one, ← P.sc_vec i e, ← P.map_vec i e]
  exact cut_iso (.one _) ((L i).pull l) ((P.t i).pullUnit x) (P.through i e)

namespace Spot

variable {P i} {sq : H ≫ z = w ≫ h} (R : P.Spot i h D)

def factor (R : P.Spot i h D) : QIdeal (pb P.a h) :=
  cut (D.L.pull _) R.v

lemma trail_factor (R : P.Spot i h D) :
    (spanOne (P.t i)).pull (pb.fst P.a h) =
      D.ideal.pull (pb.snd P.a h) * R.factor := by
  rw [pull_spanOne, ← R.eq]
  exact cut_map (D.pull _) _

variable {R} {r : (P.goal i D w H).sheaf.Sec}

lemma Fits.off (fit : R.Fits sq r) {x : T ⟶ P.U} {A : T ⟶ W}
    (e : x ≫ P.a = A ≫ w ≫ h) (t : T.Pt) :
    ptMap A t ∉ r.zeroSet ↔ ptMap (pb.lift x (A ≫ w) (g := h) e) t ∈ R.factor.good := by
  erw [factor, good_cut, Set.mem_compl_iff, ← Set.mem_preimage, ← Sec.zeroSet_pull]
  nth_rw 1 [← Set.mem_preimage]
  erw [← Sec.zeroSet_pull, fit x A e]
  unfold piece
  erw [Sec.zeroSet_tensor, Set.mem_union, not_or, and_iff_right (P.unvanish i (trail sq e) t)]
  rfl

lemma Fits.good (fit : R.Fits sq r) {t : W.Pt} :
    ptMap H t ∉ (s i).zeroSet ↔ ptMap w t ∉ D.sec.zeroSet ∧ t ∉ r.zeroSet := by
  let x := pb.fst P.a (w ≫ h)
  let A := pb.snd P.a (w ≫ h)
  have e : x ≫ P.a = A ≫ w ≫ h := pb.condition ..
  let g := pb.lift x (A ≫ w) (g := h) e
  obtain ⟨t, rfl⟩ := (P.cover.base (pb.isPullback _ (w ≫ h))).pt t
  have f := P.spans i (trail sq e)
  change _ = ((spanOne (P.t i)).pull (pb.fst P.a h)).pull g at f
  rw [R.trail_factor, pull_mul] at f
  change _ = D.ideal.pull (A ≫ w) * R.factor.pull g at f
  rw [fit.off e, ← ptMap_comp, ← ptMap_comp,
    ← Set.mem_compl_iff, ← good_cut (L i), ← Set.mem_preimage, ← good_pull, f, good_mul,
    good_pull, good_pull, D.sec.zeroSet_eq, D.nonvanishing_sec, Set.mem_compl_iff, not_not]
  rfl

end Spot

structure Ready (P : Panel z L s) (hz : Center I.vanishing z)
    (Φ : Set (Edge I z L s)) (j J : QIdeal X) : Prop extends LiftTuple Φ j J where
  local_shape : J.pull P.a = j.pull P.a ⊔ ⨆ i, spanOne (P.t i)
  compares : ∀ E ∈ insert (refl hz L s) Φ, ∀ i, P.Compares E i j

variable [ChartedAPI k] [CartierAPI] [ChartedExtra k]

namespace Ready

variable {P E} {hz : Center I.vanishing z} {Φ : Set (Edge I z L s)}

omit [ChartedAPI k] [ChartedExtra k] [CartierAPI] in
lemma shape (r : P.Ready hz Φ j J) (eq : D.ideal = J.pull h) :
    D.ideal.pull (pb.snd P.a h) =
      (j.pull h).pull (pb.snd P.a h) ⊔ ⨆ i, (spanOne (P.t i)).pull (pb.fst P.a h) := by
  rw [eq, ← QIdeal.pull_comp, ← QIdeal.pull_comp, ← pb.condition,
    QIdeal.pull_comp, r.local_shape, pull_sup, pull_iSup]
  rfl

lemma clip (r : P.Ready hz Φ j J) : GeneralClip Φ j J := by
  refine ⟨r.toLiftTuple, ?_⟩
  intro Y W h hd w hw H sq D eq
  have le : j.pull h ≤ D.ideal := eq.symm ▸ pull_mono h r.le
  have hJ : I.good ⊆ J.good :=
    le_trans (show I.good = j.good by simp [good, r.small_vanishing]).subset (good_mono r.le)
  have d : Firm D := ⟨hw.total, hd.mono (by rw [eq, good_pull, good_pull]; exact fun _ => @hJ _)⟩
  obtain ⟨B, f, g⟩ := d.factor (r.small_fg.pull h) le
  have cv := P.cov.pb hz.total hw.total h
  have v := d.etale cv.etale cv.charted
  have spot (i) : Nonempty (P.Spot i h D) := by
    obtain ⟨t, e⟩ := v.divide (s := (P.t i).pull (pb.fst P.a h)) (by
      rw [Stamp.ideal_pull, r.shape eq, ← pull_spanOne]
      exact (le_iSup (fun i => (spanOne (P.t i)).pull (pb.fst P.a h)) i).trans le_sup_right)
    exact ⟨⟨t, e⟩⟩
  let R i := (spot i).some
  choose u hu using fun i => (R i).stitch sq hz (r.compares _ (.inl rfl) i) d le
  refine ⟨⟨⟨u, fun i => (@hu i).good, ?_⟩, B, f, g, ?_⟩⟩
  · intro E hE Q i
    have e : D.ideal.pull Q.b = J.pull (Q.u ≫ E.f) := by
      rw [eq, ← QIdeal.pull_comp, Q.bh, QIdeal.pull_comp, ← r.eq hE]
      rfl
    refine (@hu i).pair hz.total Q (r.compares E (.inr hE) i)
      ⟨Q.charted, Q.dense.mono ?_⟩ ?_
    · rw [Stamp.ideal_pull, e, good_pull, good_pull]
      exact fun _ => @hJ _
    · rw [e]
      exact pull_mono _ r.le
  · have joint : 1 = B.pull (pb.snd P.a h) ⊔ ⨆ i, (R i).factor := by
      apply v.cancel
      rw [Stamp.ideal_pull, mul_one, mul_sup, mul_iSup, ← pull_mul, ← g]
      exact (r.shape eq).trans (congrArg (_ ⊔ ·) (iSup_congr fun i => (R i).trail_factor))
    intro t
    obtain ⟨t, rfl⟩ := (P.cover.base (pb.isPullback _ (w ≫ h))).pt t
    let x := pb.fst P.a (w ≫ h)
    let A := pb.snd P.a (w ≫ h)
    have e : x ≫ P.a = A ≫ w ≫ h := pb.condition ..
    let n := pb.lift x (A ≫ w) (g := h) e
    have ht : ptMap n t ∈ (1 : QIdeal _).good := by rw [one_eq_top, good_top]; trivial
    rw [joint, good_sup, good_pull, good_iSup, Set.mem_union, Set.mem_preimage,
      ← ptMap_comp, Set.mem_iUnion] at ht
    rcases ht with h'|⟨i, h'⟩
    · left; rw [← ptMap_comp]; exact h'
    · exact Or.inr ⟨i, ((@hu i).off e t).mpr h'⟩

end Ready
end Panel
end Tiny
end OAI.NumberTheory.Langlands.AG
