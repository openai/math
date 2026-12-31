module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomRep
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ZoomLower

/-!
# Magnified cut ranks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

open Filter
variable [Zoom] {S : Space} {k l : ℕ}
variable {x y : Cut (zoom S k)} {i j : Ivl (zoom S k)}
variable {X Y : ZIdx → Cut S} {I J : ZIdx → Ivl S}

namespace Cut.ZRep

lemma place (k : ℕ) {a : Mat} (e : Frame a) (p : (zSeq S).pred a) :
    (Cut.place e (zCls k p)).ZRep (fun i => Cut.place e (p i)) := by
  refine ⟨Cut.place e p, (map_place ..).symm, Eventually.of_forall fun i => ?_⟩
  exact map_place ..

lemma exists_place (hx : x.ZRep X) :
    ∃ (a : Mat) (e : Frame a) (p : (zSeq S).pred a),
      x = Cut.place e (zCls k p) ∧ ∀ᶠ i in thinU.f, X i = Cut.place e (p i) := by
  obtain ⟨t, rfl, h⟩ := hx
  obtain ⟨a, e, p, rfl⟩ := t.exists_place
  exact ⟨a, e, p, map_place .., h.mono fun _ hi => hi.symm.trans (map_place ..)⟩

lemma bdd (hx : x.ZRep X) : ∃ c, ∀ᶠ i in thinU.f, X i ≤ c := by
  obtain ⟨a, e, p, -, h⟩ := hx.exists_place
  exact ⟨Cut.place e ⊤, h.mono fun _ hi => hi.le.trans (place_le_place.mpr le_top)⟩

lemma of_bdd (k : ℕ) {c : Cut S} (h : ∀ᶠ i in thinU.f, X i ≤ c) :
    (zCut k X).ZRep X := by
  obtain ⟨a, e, p, rfl⟩ := c.exists_place
  apply of_exists
  refine ⟨_, (place k e (fun i => (X i).shadow e)).congr ?_⟩
  exact h.mono fun _ hi =>
    place_shadow (le_place_top.mp (hi.trans (place_le_place.mpr le_top)))

lemma of_le (hy : y.ZRep Y) (h : ∀ᶠ i in thinU.f, X i ≤ Y i) :
    (zCut k X).ZRep X := by
  obtain ⟨c,hc⟩ := hy.bdd
  exact of_bdd k (h.and hc |>.mono fun _ hi => hi.1.trans hi.2)

lemma _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Cut.exists_zRep (x : Cut (zoom S k)) :
    ∃ X, x.ZRep X := by
  obtain ⟨a, e, p, rfl⟩ := x.exists_place
  obtain ⟨p, rfl⟩ := zCls_surj p
  exact ⟨_,place k e p⟩

lemma std (k : ℕ) (c : Cut S) : (c.map (zStd k)).ZRep (fun _ => c) := by
  obtain ⟨a, e, p, rfl⟩ := c.exists_place
  rw [map_place]
  exact place k e (fun _ => p)

lemma lower (hx : x.ZRep X) (h : l ≤ k) : (x.map (zLower h)).ZRep X := by
  obtain ⟨a, e, p, rfl, hp⟩ := hx.exists_place
  rw [map_place, zLower_zCls]
  exact (place l e p).congr (hp.mono fun _ => Eq.symm)

lemma bdd_rk (hx : x.ZRep X) : ZRank.Bdd fun i => (X i).rk := by
  obtain ⟨_,hc⟩ := hx.bdd
  exact ZRank.bdd_of_bounds (.of_forall fun _ => Cut.rk_nonneg _) (hc.mono fun _ h => Cut.rk_mono h)

lemma rk (hx : x.ZRep X) : x.rk = ZRank.cls k (fun i => (X i).rk) := by
  obtain ⟨a, e, p, rfl, hp⟩ := hx.exists_place
  rw [rk_place, len_zCls]
  exact (ZRank.cls_congr (hp.mono fun _ hi =>
    (congrArg Cut.rk hi).trans (rk_place ..))).symm

lemma op₁ (o : {T : PP Mat} → Cut T → Cut T)
    (ho : ∀ {T U : PP Mat} (f : T.Hom U) x, (o x).map f = o (x.map f))
    (hx : x.ZRep X) : (o x).ZRep (fun i => o (X i)) := by
  obtain ⟨t,rfl,ht⟩ := hx
  exact ⟨o t, (ho ..).symm, ht.mono fun _ hi => (ho ..).trans (congrArg _ hi)⟩

lemma op₂ (o : {T : PP Mat} → Cut T → Cut T → Cut T)
    (ho : ∀ {T U : PP Mat} (f : T.Hom U) x y,
      (o x y).map f = o (x.map f) (y.map f))
    (hx : x.ZRep X) (hy : y.ZRep Y) : (o x y).ZRep (fun i => o (X i) (Y i)) := by
  obtain ⟨t,rfl,ht⟩ := hx
  obtain ⟨u,rfl,hu⟩ := hy
  exact ⟨o t u, (ho ..).symm, ht.and hu |>.mono fun _ hi =>
    (ho ..).trans (congrArg₂ _ hi.1 hi.2)⟩

lemma inf (hx : x.ZRep X) (hy : y.ZRep Y) : (x ⊓ y).ZRep (fun i => X i ⊓ Y i) :=
  op₂ (· ⊓ ·) map_inf hx hy

lemma gap (hx : x.ZRep X) (hy : y.ZRep Y) :
    x.gap y = ZRank.cls k (fun i => (X i).gap (Y i)) := by
  rw [Cut.gap, hx.rk, (hx.inf hy).rk, ← ZRank.cls_sub hx.bdd_rk (hx.inf hy).bdd_rk]
  rfl

lemma le (hx : x.ZRep X) (hy : y.ZRep Y) (h : ∀ᶠ i in thinU.f, X i ≤ Y i) :
    x ≤ y := by
  rw [← inf_eq_left]
  apply Cut.eq_of_le_of_rk_ge inf_le_left
  rw [hx.rk, (hx.inf hy).rk]
  exact (ZRank.cls_congr (h.mono fun _ hi => congrArg _ (inf_of_le_left hi))).ge

lemma uniq (hx : x.ZRep X) (hy : y.ZRep X) : x = y :=
  le_antisymm (hx.le hy (.of_forall fun _ => le_rfl)) (hy.le hx (.of_forall fun _ => le_rfl))

lemma eq (hx : x.ZRep X) (hy : y.ZRep Y) (h : ∀ᶠ i in thinU.f, X i = Y i) :
    x = y :=
  (hx.congr h).uniq hy

lemma zCut_eq (hx : x.ZRep X) : zCut k X = x := (of_exists ⟨_,hx⟩).uniq hx

end Cut.ZRep


namespace Ivl.ZRep

lemma bdd (hi : i.ZRep I) : ∃ c, ∀ᶠ n in thinU.f, (I n).hi ≤ c := hi.hi.bdd

lemma of_hi (hx : x.ZRep fun n => (I n).hi) : (zIvl k I).ZRep I := by
  have h := Eventually.of_forall (f := thinU.f) fun n => (I n).le
  have hl := hx.of_le h
  exact of_exists ⟨⟨_,_,hl.le hx h⟩,hl,hx⟩

lemma of_bdd (k : ℕ) {c : Cut S} (h : ∀ᶠ n in thinU.f, (I n).hi ≤ c) :
    (zIvl k I).ZRep I := of_hi (Cut.ZRep.of_bdd k h)

lemma of_le (hx : x.ZRep X) (h : ∀ᶠ n in thinU.f, (I n).hi ≤ X n) :
    (zIvl k I).ZRep I := of_hi (hx.of_le h)

lemma _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Ivl.exists_zRep (i : Ivl (zoom S k)) :
    ∃ I, i.ZRep I := by
  obtain ⟨X,hX⟩ := i.lo.exists_zRep
  obtain ⟨Y,hY⟩ := i.hi.exists_zRep
  exact ⟨fun n => ⟨X n ⊓ Y n, _, inf_le_right⟩, by rw [← inf_of_le_left i.le]; exact hX.inf hY, hY⟩

lemma std (k : ℕ) (i : Ivl S) : (i.map (zStd k)).ZRep (fun _ => i) :=
  ⟨.std .., .std ..⟩

lemma lower (hi : i.ZRep I) (h : l ≤ k) : (i.map (zLower h)).ZRep I :=
  ⟨hi.lo.lower h, hi.hi.lower h⟩

lemma uniq (hi : i.ZRep I) (hj : j.ZRep I) : i = j :=
  Ivl.ext (hi.lo.uniq hj.lo) (hi.hi.uniq hj.hi)

lemma eq (hi : i.ZRep I) (hj : j.ZRep J) (h : ∀ᶠ n in thinU.f, I n = J n) :
    i = j := (hi.congr h).uniq hj

lemma zIvl_eq (hi : i.ZRep I) : zIvl k I = i := (of_exists ⟨_,hi⟩).uniq hi

lemma bdd_size (hi : i.ZRep I) (hx : x.ZRep X) :
    ZRank.Bdd fun n => (I n).size (X n) := hx.bdd_rk.sub hi.lo.bdd_rk

lemma size (hi : i.ZRep I) (hx : x.ZRep X) :
    i.size x = ZRank.cls k (fun n => (I n).size (X n)) := by
  rw [Ivl.size, hx.rk, hi.lo.rk, ← ZRank.cls_sub hx.bdd_rk hi.lo.bdd_rk]
  rfl

lemma bdd_rk (hi : i.ZRep I) : ZRank.Bdd fun n => (I n).rk := hi.bdd_size hi.hi

lemma rk (hi : i.ZRep I) : i.rk = ZRank.cls k (fun n => (I n).rk) := hi.size hi.hi

lemma has (hi : i.ZRep I) (hx : x.ZRep X) (h : ∀ᶠ n in thinU.f, (I n).Has (X n)) :
    i.Has x := ⟨hi.lo.le hx (h.mono fun _ => And.left), hx.le hi.hi (h.mono fun _ => And.right)⟩

end Ivl.ZRep

namespace Cut

@[simp] lemma rk_zStd (k : ℕ) (x : Cut S) :
    (x.map (zStd k)).rk = ZRank.std k (x.rk) :=
  ((ZRep.std k x).rk).trans (ZRank.cls_const _)

@[simp] lemma rk_zLower (h : l ≤ k) :
    (x.map (zLower h)).rk = ZRank.lower h (x.rk) := by
  obtain ⟨_,hx⟩ := x.exists_zRep
  rw [(hx.lower h).rk, hx.rk, ZRank.lower_cls]

@[simp] lemma gap_zStd (k : ℕ) (x : Cut S) (y : Cut S) :
    (x.map (zStd k)).gap (y.map (zStd k)) = ZRank.std k (x.gap y) :=
  ((ZRep.std k x).gap (Cut.ZRep.std k y)).trans (ZRank.cls_const _)

@[simp] lemma gap_zLower (h : l ≤ k) :
    (x.map (zLower h)).gap (y.map (zLower h)) = ZRank.lower h (x.gap y) := by
  obtain ⟨_,hx⟩ := x.exists_zRep
  obtain ⟨_,hy⟩ := y.exists_zRep
  rw [(hx.lower h).gap (hy.lower h), hx.gap hy, ZRank.lower_cls]

end Cut

namespace Ivl

@[simp] lemma rk_zStd (k : ℕ) (i : Ivl S) :
    (i.map (zStd k)).rk = ZRank.std k (i.rk) :=
  ((ZRep.std k i).rk).trans (ZRank.cls_const _)

@[simp] lemma rk_zLower (h : l ≤ k) :
    (i.map (zLower h)).rk = ZRank.lower h (i.rk) := by
  obtain ⟨_,hi⟩ := i.exists_zRep
  rw [(hi.lower h).rk, hi.rk, ZRank.lower_cls]

@[simp] lemma size_zStd (k : ℕ) (i : Ivl S) (x : Cut S) :
    (i.map (zStd k)).size (x.map (zStd k)) = ZRank.std k (i.size x) :=
  ((ZRep.std k i).size (Cut.ZRep.std k x)).trans (ZRank.cls_const _)

@[simp] lemma size_zLower (h : l ≤ k) :
    (i.map (zLower h)).size (x.map (zLower h)) = ZRank.lower h (i.size x) := by
  obtain ⟨_,hi⟩ := i.exists_zRep
  obtain ⟨_,hx⟩ := x.exists_zRep
  rw [(hi.lower h).size (hx.lower h), hi.size hx, ZRank.lower_cls]

end Ivl

namespace Cut

@[simp] lemma zStd_le_zStd {x y : Cut S} :
    x.map (zStd k) ≤ y.map (zStd k) ↔ x ≤ y := by
  refine ⟨fun h => ?_, fun h => map_mono _ h⟩
  rw [← inf_eq_left]
  refine Cut.eq_of_le_of_rk_ge inf_le_left ((ZRank.std_le_std (k := k)).mp ?_)
  rw [← rk_zStd, ← rk_zStd, map_inf, inf_of_le_left h]

@[simp] lemma zStd_inj {x y : Cut S} :
    x.map (zStd k) = y.map (zStd k) ↔ x = y := by
  rw [le_antisymm_iff, zStd_le_zStd, zStd_le_zStd, ← le_antisymm_iff]

lemma ZRep.bdd_gap (hx : x.ZRep X) (hy : y.ZRep Y) :
    ZRank.Bdd fun n => (X n).gap (Y n) := hx.bdd_rk.sub (hx.inf hy).bdd_rk

@[simp] lemma zLower_zStd (h : l ≤ k) (x : Cut S) :
    (x.map (zStd k)).map (zLower h) = x.map (zStd l) :=
  ((ZRep.std k x).lower h).uniq (.std ..)

end Cut

@[simp] lemma Ivl.zLower_zStd (h : l ≤ k) (i : Ivl S) :
    (i.map (zStd k)).map (zLower h) = i.map (zStd l) :=
  ((ZRep.std k i).lower h).uniq (.std ..)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
