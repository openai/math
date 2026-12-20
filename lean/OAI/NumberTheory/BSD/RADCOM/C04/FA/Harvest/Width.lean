module

public import OAI.NumberTheory.BSD.RADCOM.C04.FA.Pace
public import OAI.NumberTheory.BSD.RADCOM.C04.FA.TripleBasic
public import OAI.NumberTheory.BSD.RADCOM.HMat.Support
import OAI.NumberTheory.BSD.RADCOM.HMat.SpanBasic
import OAI.NumberTheory.BSD.RADCOM.HMat.LDLDet

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C04.FA
open Filter

variable {A A' : HMat ℕ} {s t : Finset ℕ} {v : QRow ℕ}

/-- Multiplier at a padded width. -/
def density (A : HMat ℕ) : ℝ :=
  let s := A.exists_on.choose
  ((HMat.diagId s + A).restr s).detP

lemma density_eq (ha : A.On s) : density A = ((HMat.diagId s + A).restr s).detP := by
  let d := fun t => ((HMat.diagId t + A).restr t).detP
  have aux {s t} (ha : A.On s) (h : s ⊆ t) : d t = d s := by
    have K := ((HMat.on_diagId s).add ha).detP_restr_add_union
      (HMat.on_diagId (t \ s)) Finset.disjoint_sdiff
    rwa [Finset.union_sdiff_of_subset h, HMat.restr_diagId, HMat.detP_one, mul_one,
      HMat.diagId_sdiff h, show _ + A + (HMat.diagId t - HMat.diagId s) =
        HMat.diagId t + A by abel] at K
  exact (aux A.exists_on.choose_spec Finset.subset_union_left).symm.trans
    (aux ha Finset.subset_union_right)

lemma density_pos (ha : A.On s) :
    0 < density A ↔ (HMat.diagId s + A).PosDefOn s := by
  rw [density_eq ha, HMat.detP_pos, HMat.posDef_restr_iff]

lemma density_nonneg (A) : 0 ≤ density A := HMat.detP_nonneg _

lemma density_mono : Monotone density := by
  intro A B h
  obtain ⟨s, ha⟩ := A.exists_on
  obtain ⟨t, hb⟩ := B.exists_on
  rw [density_eq (s := s ∪ t) (ha.mono Finset.subset_union_left),
    density_eq (s := s ∪ t) (hb.mono Finset.subset_union_right)]
  exact HMat.detP_mono (HMat.restr_mono _ (by gcongr))

/-- Span at padded width. -/
def extent (A : HMat ℕ) (v : QRow ℕ) : ℝ :=
  sSup {t : ℝ | 0 < density (A - t • v.sq)}

lemma extent_eq (ha : A.On s) (hp : 0 < density A) (hv : v.Cols s) (hn : v ≠ 0) :
    extent A v = (HMat.diagId s + A).span s v := by
  unfold extent
  refine (congrArg sSup ?_).trans csSup_Iio
  ext t
  rw [Set.mem_ofPred_eq, density_pos (ha.sub (hv.sq.smul _)), ← add_sub_assoc, Set.mem_Iio]
  exact ((density_pos ha).mp hp).posDefOn_sub_iff hv hn

lemma extent_pos (hp : 0 < density A) (hn : v ≠ 0) : 0 < extent A v := by
  obtain ⟨s, ha⟩ := A.exists_on
  obtain ⟨t, hv⟩ := v.exists_cols
  replace ha : A.On (s ∪ t) := ha.mono Finset.subset_union_left
  replace hv : v.Cols (s ∪ t) := hv.mono Finset.subset_union_right
  rw [extent_eq ha hp hv hn]
  exact ((density_pos ha).mp hp).span_pos hv hn

/-- Positive position at matrix width. -/
structure Rich (A : HMat ℕ) : Prop where
  rat : A.EntriesIn qRat
  pos : 0 < density A

/-- Positive position at full width. -/
structure Live (X : Width) : Prop where
  rich : Rich X.1
  pos : 0 < X.2

/-- Tape rank at width. -/
def massAt (X : Width) : ℝ := density X.1 * max X.2 0

variable {P : GoodSet} {X Y Z : Width} {e f : TI}

lemma Live.allowed (hx : Live X) : Allowed X := hx.rich.rat


namespace AllowedStep

lemma zero : AllowedStep P 0 := ⟨∅, .zero⟩

lemma add (he : AllowedStep P e) (hf : AllowedStep P f) : AllowedStep P (e + f) := by
  obtain ⟨s, he⟩ := he
  obtain ⟨t, hf⟩ := hf
  exact ⟨s ∪ t, (he.mono Finset.subset_union_left).add (hf.mono Finset.subset_union_right)⟩

lemma sup (he : AllowedStep P e) (hf : AllowedStep P f) : AllowedStep P (e ⊔ f) := by
  obtain ⟨s, he⟩ := he
  obtain ⟨t, hf⟩ := hf
  exact ⟨s ∪ t, (he.mono Finset.subset_union_left).sup (hf.mono Finset.subset_union_right)⟩

lemma nonneg (he : AllowedStep P e) : 0 ≤ e :=
  let ⟨_, h⟩ := he
  h.nonneg

lemma rat (he : AllowedStep P e) : (TI.wt e).1.EntriesIn qRat :=
  let ⟨_, h⟩ := he
  h.wi.wt_rat

variable {p : Nat.Primes} {u : ℝ}

lemma digit (hp : p ∈ P) (hu : 0 ≤ u) : AllowedStep P (TI.digit p u) :=
  ⟨∅, TI.legal_digit hp hu⟩

lemma wall (hv : v.EntriesIn qRat) (hn : v ≠ 0) (k) (hr : RatReal u) (hu : 0 ≤ u) :
    AllowedStep P (TI.wall' v k u) :=
  let ⟨s, hc⟩ := v.exists_cols
  ⟨s, TI.legal_wall' hv hn hc k hu hr⟩

end AllowedStep


namespace Edge

lemma mk' (hx : Allowed X) (he : AllowedStep P e) (h : X + TI.wt e = Y) : Edge P X Y e :=
  ⟨hx, by rw [← h]; exact HMat.EntriesIn.add hx he.rat, he, h⟩

lemma into (hy : Allowed Y) (he : AllowedStep P e) : Edge P (Y - TI.wt e) Y e :=
  ⟨HMat.EntriesIn.sub hy he.rat, hy, he, sub_add_cancel _ _⟩

lemma zero (hx : Allowed X) : Edge P X X 0 := .mk' hx .zero (by simp)

lemma add (h : Edge P X Y e) (h' : Edge P Y Z f) : Edge P X Z (e + f) :=
  .mk' h.src (h.step.add h'.step) (by rw [map_add, ← add_assoc, h.add_wt, h'.add_wt])

lemma le (h : Edge P X Y e) : X ≤ Y := by
  rw [← h.add_wt]
  exact le_add_of_nonneg_right (TI.wt_nonneg h.step.nonneg)

lemma live (h : Edge P X Y e) (hx : Live X) : Live Y :=
  ⟨⟨h.tgt, hx.rich.pos.trans_le (density_mono h.le.1)⟩, hx.pos.trans_le h.le.2⟩

variable {p : Nat.Primes} {u w : ℝ}

lemma radix (ha : A.EntriesIn qRat) (hp : p ∈ P) (h : w ≤ u) :
    Edge P (A, w) (A, u) (TI.digit p (u-w)) :=
  .mk' ha (.digit hp (sub_nonneg.mpr h)) (by simp)

end Edge

/-- A triple index at the specified width. -/
structure Indexed (E : Curve) (p : Triple) (X : Width) (x : TI) : Prop where
  index : p.Index E x
  A : p.A x = HMat.diagId p.axes + X.1
  w : p.w x = X.2

variable {E : Curve} {p : Triple} {x : TI}

namespace Indexed

variable (h : Indexed E p X x)
include h

lemma on : X.1.On p.axes := by
  rw [eq_sub_of_add_eq' h.A.symm]
  exact (p.A_on h.index).sub (HMat.on_diagId _)

lemma ρ : p.ρ x = p.scale * density X.1 := by
  rw [Triple.ρ, density_eq h.on, h.A]

lemma mass : p.ρ x * max (p.w x) 0 = p.scale * massAt X := by
  rw [h.ρ, h.w, massAt, mul_assoc]

lemma live (hx : Live X) : p.Live E x :=
  ⟨h.index, by rw [h.A]; exact (density_pos h.on).mp hx.rich.pos,
    by rw [h.w]; exact hx.pos⟩

lemma span (hx : Live X) (hv : Probe p.axes v) : p.span x v = extent X.1 v := by
  rw [Triple.span, h.A, extent_eq h.on hx.rich.pos hv.cols hv.ne]

lemma add (he : p.Index E e) : Indexed E p (X - TI.wt e) (x + e) := by
  refine ⟨h.index.add he, ?_, ?_⟩
  · rw [p.A_add, h.A, Prod.fst_sub, TI.wt_fst, add_sub_assoc]
  · rw [p.w_add, h.w, Prod.snd_sub, TI.wt_snd]

end Indexed

end OAI.NumberTheory.BSD.RADCOM.C04.FA
