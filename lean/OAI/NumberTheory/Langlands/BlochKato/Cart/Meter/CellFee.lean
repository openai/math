module

public import OAI.NumberTheory.Langlands.BlochKato.TurnBill
import OAI.NumberTheory.Langlands.BlochKato.Section.External.ExternalExact

/-!
# J dial sum

If an ordinary model splits on the external frame, its action
on frame weights is linear with coefficients the actions on cells.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section Fam Scope Descent

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {F : Fam B.D}

namespace Cart

variable [Scene F] [Gates F] (C : Cart F)
namespace Meter
variable {C} (A : C.Meter) (g : F.Glint) (q : Dial C.Ext)

open _root_.MeasureTheory Set

private def span (x b t : ℝ) :=
  (if t ≤ b then x else 0) - (if t ≤ 0 then x else 0)

private lemma span_integral (x b : ℝ) :
    Integrable (span x b) ∧ (∫ t, span x b t) = b * x := by
  have e : span x b =
      fun t => (Ioc 0 b).indicator (fun _ => x) t - (Ioc b 0).indicator (fun _ => x) t := by
    funext t; simp [span, indicator]; grind
  have i a b : Integrable ((Ioc a b).indicator (fun _ : ℝ => x)) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrable_const _)
  rw [e]
  refine ⟨(i _ _).sub (i _ _), ?_⟩
  rw [integral_sub (i ..) (i ..)]
  simp [integral_indicator measurableSet_Ioc, Real.volume_real_Ioc,
    ← sub_mul]

variable [F.Sound] [BasicAPI] [AxisAPI] [OrdinaryAPI]
include A

lemma axis_ext {m} (hm : Near g.d F.free m) (x) :
    m.axis g.i (C.hom x) = ↑(B.D.deg g.d g.i *
      g.R.J (Score2.ind (C.hom x)) (g.R.pt m)) := by
  rw [F.ord.axis_J g.nonneg hm,C.hom_apply,C.ext.axis_inc (A.std.focused x),zero_add]

variable [RoomAPI] [SunAPI]

lemma cell_fee {m} (hm : Near g.d F.free m) (sp : (A.wheels q).Splits m) :
    g.R.J (C.hom.mapScore2 q.up) (g.R.pt m) =
      ∑ i, q.f i * g.R.J (Score2.ind (C.hom (q.frame.cell i))) (g.R.pt m) := by
  classical
  let j s := g.R.J (Score2.ind (C.hom (q.frame s))) (g.R.pt m)
  have co s : rk (g.R.pt m) - j s - j sᶜ = 0 := (A.wheels q).split_zero g s hm sp
  have sup s t : j s + j t ≤ j (s ∪ t) + j (s ∩ t) := by
    have p := (m.axis g.i).supermod (C.hom (q.frame s)) (C.hom (q.frame t))
    rw [← map_sup,← map_inf,← q.frame.union,← q.frame.inter] at p
    simp only [A.axis_ext g hm, ← EReal.coe_add, EReal.coe_le_coe_iff, ← mul_add,
      mul_le_mul_iff_right₀ g.pos] at p
    exact p
  have mod s t : j s + j t = j (s ∪ t) + j (s ∩ t) := by
    have p := sup sᶜ tᶜ
    rw [← compl_union, ← compl_inter] at p
    linarith [sup s t,co s,co t,co (s ∪ t),co (s ∩ t)]
  have e : j ∅ = 0 := by simp [j,g.valid.J_bot]
  have full : j univ = rk (g.R.pt m) := by simp [j,g.valid.J_top]
  have val (s : Finset q.ι) : j s = ∑ i ∈ s, j {i} := by
    induction s using Finset.induction with
    | empty => simpa
    | @insert i s h ih =>
      rw [Finset.sum_insert h,← ih,mod, show ({i} : Set q.ι) ∩ s = ∅ by ext; simp; grind,e]
      simp
  let f := C.hom.mapScore2 q.up
  have exp : g.R.slice f (g.R.pt m) =
      fun t => ∑ i, span (j {i}) (q.f i) t := by
    funext t
    simp only [slice,f,RankHom.toScore_mapScore2,RankHom.ge_mapScore,q.ge_up]
    change j (q.north t) - _ = _
    simp only [span, Finset.sum_sub_distrib]
    congr 1
    · simpa [Dial.north, ← Finset.sum_filter] using val (Finset.univ.filter fun i => t ≤ q.f i)
    · by_cases h : t ≤ 0
      · simpa [h,full] using val Finset.univ
      · simp [h]
  change g.R.J f _ = _
  rw [(g.valid.depth_integral f hm).2,exp,
    integral_finsetSum _ (fun i _ => (span_integral _ _).1)]
  simp only [(span_integral _ _).2]; rfl

end Meter
end Cart
end OAI.NumberTheory.Langlands.BlochKato
