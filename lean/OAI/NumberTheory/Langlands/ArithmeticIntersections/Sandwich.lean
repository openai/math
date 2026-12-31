module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SlotPrice
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation
public import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Partition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore

/-!
# Regular profiles by separation

We use a price certificate (`Tariff`). It certifies a bound on the tape
price and specialization error once interpolation is known.
The main lemma here is a sandwich theorem with uniform price control
for **all** pitch translates.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Multiplicative Filter Set

lemma Box.shift_moment {L} (B : Box L) (s) :
    (B.shift s).moment = B.moment * Real.exp s := by
  simp [moment, shift, FBand.shift_moment, mul_assoc]


open scoped Topology

lemma FBand.exists_narrow {L x : ℝ} (hL : 0 < L) {d : ℝ} (hd : 0 < d)
    {s : Set ℝ} (hx : s ∈ 𝓝 x) :
    ∃ I : FBand L, x ∈ I.interior ∧ Icc I.lo I.hi ⊆ s ∧ I.len ≤ d := by
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhds_iff.mp hx
  obtain ⟨δ,hδ,l⟩ := exists_between (show 0 < min ε (min L d) by positivity)
  obtain ⟨le,lb,ld⟩ : δ < ε ∧ δ < L ∧ δ < d := by simpa only [lt_min_iff] using l
  refine ⟨⟨x - δ/2,x + δ/2,by linarith,by linarith⟩, ?_, subset_trans ?_ h, ?_⟩
  · constructor <;> dsimp <;> linarith
  · rw [Real.ball_eq_Ioo]
    rintro y ⟨hy,hy'⟩
    dsimp at hy hy'
    constructor <;> linarith
  · simp only [len]; linarith

namespace Tape.Label

open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} (hl : l.Valid) (ht : t.Valid)
variable {f g : Profile G} {B C : Box L} {w : ℝ}

inductive Tariff (l : t.Label G) (w : ℝ) : Profile G → ℝ → Prop where
  | zero : l.Tariff w 0 0
  | single {f : Profile G} (r : l.Regular f) (B : Box L) (small : B.mass ≤ w)
      (fit : f ≤ B.profile) {c : ℝ} (le : l.qdeg B w f ≤ c) :
      l.Tariff w f c
  | sup {f g p q} (a : l.Tariff w f p) (b : l.Tariff w g q) :
      l.Tariff w (f ⊔ g) (p + q)

variable {K U : Set G} {c : ℝ}

namespace IsSeparator

theorem bound_interior (h : l.IsSeparator B K U c f) (z : TimeGroup G) (hz : f z ≠ 0) :
    z.1.toAdd ∈ B.band.interior ∧ z.2 ∈ U ∧ f z ≤ B.age := by
  classical
  have le := h.upper z
  change f z ≤ Set.indicator _ _ z at le
  rw [Set.indicator_apply] at le
  split at le
  · rename_i m; exact ⟨m.1,m.2,le⟩
  · exact False.elim (hz (le.antisymm (f.nonneg z)))

theorem ge_age (h : l.IsSeparator B K U c f) {z : TimeGroup G}
    (hz : z.1.toAdd ∈ B.band.interior) (mk : z.2 ∈ K) : B.age ≤ f z := by
  have le := h.le z
  change Set.indicator _ _ z ≤ f z at le
  rwa [Set.indicator_of_mem (by exact ⟨hz,mk⟩)] at le

theorem fit (h : l.IsSeparator B K U c f) : f ≤ B.profile := by
  intro z
  by_cases hz : f z = 0
  · rw [hz]; exact nonneg ..
  have b := h.bound_interior z hz
  rw [Box.profile, Box.bar_mem B .univ ⟨⟨b.1.1,b.1.2.le⟩, trivial⟩]
  exact b.2.2

include hl ht

theorem qdeg_le [LengthComplete R.G] (h : l.IsSeparator B K U c f) (w) :
    l.qdeg B w f ≤ B.band.lower * B.age * c + w * f.moment := by
  have e := h.regular.runs_qdeg hl ht B w
  dsimp only at e
  rw [inf_eq_left.mpr h.fit] at e
  exact e.le.trans (add_le_add h.cost le_rfl)

theorem tariff [LengthComplete R.G] (h : l.IsSeparator B K U c f) (small : B.mass ≤ w) :
    l.Tariff w f (B.band.lower * B.age * c + w * B.moment) := by
  have m := moment_le_moment h.fit
  rw [Box.moment_profile] at m
  exact .single h.regular B small h.fit ((h.qdeg_le hl ht w).trans (by
    gcongr
    exact B.mass_pos.le.trans small))

end IsSeparator

variable [LengthComplete R.G]
include hl ht

lemma Tariff.regular (r : l.Tariff w f c) : l.Regular f := by
  induction r with
  | zero => exact hl.regular_zero ht
  | single r => exact r
  | sup _ _ ih ih' => exact ih.sup hl ht ih'


private theorem tariff_local (sep : l.Separation) (hw : 0 < w)
    (hf : UpperSemicontinuous f.toFun) (hg : LowerSemicontinuous g.toFun)
    (z : TimeGroup G) (gap : f z < g z) :
    ∃ V ∈ 𝓝 z, ∃ C : ℝ, ∀ s : ℝ, ∃ h : Profile G,
      LowerSemicontinuous h.toFun ∧ l.Tariff w h (C * Real.exp s) ∧
      (∀ x, h (x * (ofAdd s, 1)) ≤ g x) ∧
      ∀ x ∈ V, f x ≤ h (x * (ofAdd s, 1)) := by
  obtain ⟨b,lo,hi⟩ := exists_between gap
  have hb := (f.nonneg z).trans_lt lo
  have hn : {x | f x < b ∧ b < g x} ∈ 𝓝 z := inter_mem (hf z b lo) (hg z b hi)
  have hx : ∃ (s : Set ℝ), s ∈ 𝓝 z.1.toAdd ∧ ∃ u ∈ 𝓝 z.2,
      ∀ x : TimeGroup G, x.1.toAdd ∈ s → x.2 ∈ u → f x < b ∧ b < g x := by
    obtain ⟨s,hs,u,hu,r⟩ := mem_nhds_prod_iff.mp hn
    exact ⟨ofAdd ⁻¹' s, hs, u, hu, fun _ a b => r ⟨a,b⟩⟩
  obtain ⟨D,hD,u,hu,r⟩ := hx
  let U := interior u
  obtain ⟨K,hK,zK,sub⟩ :=
    exists_compact_subset (show IsOpen U from isOpen_interior) (mem_interior_iff_mem_nhds.mpr hu)
  obtain ⟨δ,hδ,key⟩ := sep K U hK isOpen_interior sub
  obtain ⟨I,zI,inc,small⟩ :=
    FBand.exists_narrow ht.pos (lt_min hδ (div_pos hw hb)) hD
  obtain ⟨la,lb⟩ := le_min_iff.mp small
  obtain ⟨c,_,pick⟩ := key I.len I.len_pos la
  let B : Box L := ⟨I,b,hb⟩
  have sm : B.mass ≤ w := (le_div_iff₀' hb).mp lb
  have zn : {x : TimeGroup G | x.1.toAdd ∈ I.interior ∧ x.2 ∈ K} ∈ 𝓝 z :=
    inter_mem (continuous_fst.continuousAt (isOpen_Ioo.mem_nhds zI))
      (continuous_snd.continuousAt (mem_interior_iff_mem_nhds.mp zK))
  refine ⟨_, zn, B.band.lower * B.age * c B.age + w * B.moment, fun s => ?_⟩
  obtain ⟨h,H⟩ := pick (B.shift s) (B.band.shift_len s)
  have shift (x : TimeGroup G) :
      toAdd (x * (ofAdd s,1)).1 ∈ (B.shift s).band.interior ↔ x.1.toAdd ∈ I.interior := by
    simp [FBand.interior, Box.shift, FBand.shift, B]
  refine ⟨h,H.lsc, ?_, ?_, ?_⟩
  · have sm' : (B.shift s).mass ≤ w := by
      simpa [Box.mass, Box.shift, FBand.shift_len] using sm
    have t := H.tariff hl ht sm'
    rw [Box.shift_moment] at t
    have e : (B.shift s).band.lower = B.band.lower * Real.exp s := Real.exp_add ..
    rw [e] at t
    convert t using 1
    change _ = _ * B.age * c B.age + _
    ring
  · intro x
    by_cases hz : h (x * (ofAdd s, 1)) = 0
    · rw [hz]; exact g.nonneg _
    obtain ⟨m,n,e⟩ := H.bound_interior _ hz
    have i := (shift x).mp m
    have n' : x.2 ∈ U := by simpa using n
    exact e.trans (r x (inc ⟨i.1.le,i.2.le⟩) (interior_subset n')).2.le
  · rintro x ⟨i,k⟩
    exact (r x (inc ⟨i.1.le,i.2.le⟩) (interior_subset (sub k))).1.le.trans
      (H.ge_age ((shift x).mpr i) (by simpa using k))

theorem Separation.sandwich_tariff (sep : l.Separation) (hw : 0 < w)
    (hf : UpperSemicontinuous f.toFun) (hg : LowerSemicontinuous g.toFun)
    (gap : ∀ z ∈ tsupport f.toFun, f z < g z) :
    ∃ C : ℝ, ∀ s : ℝ, ∃ h : Profile G,
      LowerSemicontinuous h.toFun ∧ l.Tariff w h (C * Real.exp s) ∧
      f.right (ofAdd s,1) ≤ h ∧ h ≤ g.right (ofAdd s,1) := by
  let P (V : Set (TimeGroup G)) := ∃ C : ℝ, ∀ s : ℝ, ∃ h : Profile G,
      LowerSemicontinuous h.toFun ∧ l.Tariff w h (C * Real.exp s) ∧
      (∀ x, h (x * (ofAdd s, 1)) ≤ g x) ∧
      ∀ x ∈ V, f x ≤ h (x * (ofAdd s, 1))
  have key : P (tsupport f.toFun) := by
    refine IsCompact.induction_on f.hasCompactSupport ?_ ?_ ?_ ?_
    · exact ⟨0, fun _ => ⟨0,continuous_const.lowerSemicontinuous,by rw [zero_mul]; exact .zero,
        g.nonneg, by simp⟩⟩
    · rintro s t h ⟨c,k⟩
      refine ⟨c,fun s => ?_⟩
      obtain ⟨m,a,b,d,e⟩ := k s
      exact ⟨m,a,b,d,fun _ mx => e _ (h mx)⟩
    · rintro V W ⟨c,k⟩ ⟨d,j⟩
      refine ⟨c+d,fun s => ?_⟩
      obtain ⟨X,a,b,o,r⟩ := k s
      obtain ⟨Y,A,B,O,S⟩ := j s
      rw [add_mul]
      refine ⟨X ⊔ Y,a.sup A,b.sup B,fun x => max_le (o x) (O x), ?_⟩
      rintro x (m|m)
      · exact le_max_of_le_left (r x m)
      · exact le_max_of_le_right (S x m)
    · intro z mz
      obtain ⟨V,vm,good⟩ := tariff_local hl ht sep hw hf hg z (gap z mz)
      exact ⟨V,mem_nhdsWithin_of_mem_nhds vm,good⟩
  obtain ⟨C,h⟩ := key
  refine ⟨C,fun s => ?_⟩
  obtain ⟨m,a,b,c,d⟩ := h s
  refine ⟨m,a,b,fun x => ?_,fun x => ?_⟩
  · rw [Profile.right_apply]
    by_cases hx : f (x * (ofAdd s,1)⁻¹) = 0
    · rw [hx]; exact m.nonneg _
    simpa only [inv_mul_cancel_right] using d _ (subset_tsupport _ hx)
  · rw [Profile.right_apply]
    specialize c (x * (ofAdd s,1)⁻¹)
    rw [inv_mul_cancel_right] at c; exact c

theorem Separation.sandwich (sep : l.Separation)
    (hf : UpperSemicontinuous f.toFun) (hg : LowerSemicontinuous g.toFun)
    (gap : ∀ z ∈ tsupport f.toFun, f z < g z) :
    ∃ h : Profile G, l.Regular h ∧ LowerSemicontinuous h.toFun ∧ f ≤ h ∧ h ≤ g := by
  obtain ⟨C,k⟩ := sep.sandwich_tariff hl ht zero_lt_one hf hg gap
  obtain ⟨h,hc,tt,le⟩ := k 0
  rw [show ((ofAdd 0,1) : TimeGroup G) = 1 from rfl, right_one, right_one] at le
  exact ⟨h,tt.regular hl ht,hc,le⟩

end Tape.Label
end OAI.NumberTheory.Langlands.ArithmeticIntersections
