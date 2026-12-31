module

public import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
public import OAI.NumberTheory.Langlands.Price.SeqDefs
import OAI.NumberTheory.Langlands.Price.SeqMap

/-! # Reflection of summits -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands

open CategoryTheory DG

theorem Price.MassNull.map_bounded {C D : TriCat.{0}} {P : Price C} {Q : Price D}
    {X : ℕ → C} {F : C ⥤ D} (a : P.MassNull X) (b : P.MapBounded Q F) :
    Q.MassNull (fun i => F.obj (X i)) := by
  obtain ⟨K,h⟩ := b.mass
  exact ⟨a.bounded.map b.phase.choose_spec,
    squeeze_zero (fun _ => Q.mass_nonneg _) (fun i => h (X i))
      (by simpa using a.small.const_mul K)⟩

namespace DG.DMap.Shows

variable {A B : DGCat.{0}} [Stable A] [Stable B]
  {P : Price A.triCat} {Q : Price B.triCat}
  {F : A ⟶ B} {r : ℝ}

variable (a : F.Shows P Q r)
include a

theorem cost {X Y} (f : X ⟶ Y) :
    Q.cost (F.h.map f) = r * P.cost f :=
  (Q.cost_map F.exact f).trans (a.mass _)

theorem bounded_iff {ι : Type*} {X : ι → A.Obj} :
    Q.Bounded (fun i => F.obj (X i)) ↔ P.Bounded X := by
  simp only [Price.Bounded, Cuts.Ioc, a.high_iff,a.low_iff]

theorem reflect_sum {ι : Type*} {X Y : ι → A.Obj} {f : ∀ i, X i ⟶ Y i}
    (h : Summable (fun i => Q.cost (F.h.map (f i)))) :
    Summable (fun i => P.cost (f i)) := by
  simpa only [a.cost, inv_mul_cancel_left₀ a.pos.ne'] using h.mul_left r⁻¹


theorem seq_iff {X : Diag seq A} : Q.SeqSummit (F.rep.comp X) ↔ P.SeqSummit X := by
  refine ⟨fun h => ⟨a.bounded_iff.mp h.bounded,a.reflect_sum ?_⟩,
    fun h => Price.SeqSummit.comp h a.bounded⟩
  simpa only [DGCat.Obj.comp_step] using! h.summable

theorem twr_iff {X : Diag twr A} : Q.TwrSummit (F.rep.comp X) ↔ P.TwrSummit X := by
  refine ⟨fun h => ⟨a.bounded_iff.mp h.bounded,a.reflect_sum ?_⟩,
    fun h => Price.TwrSummit.comp h a.bounded⟩
  simpa only [DGCat.Obj.comp_back] using! h.summable

end DG.DMap.Shows

theorem Price.twrConv_cone {D : DGCat.{0}} [Stable D] {P : Price D.triCat}
    {X Y Z : Diag twr D} {f : X ⟶ Y} {g : Y ⟶ Z} (t : (twr ⤇ D).triCat.tri f g) :
    P.TwrConv f ↔ twr.IsConst X ∧ P.MassNull Z.ob := by
  constructor
  · rintro ⟨hx,hy,h⟩
    simp only [P.cost_eq (t.vertex _)] at h
    exact ⟨hx,(P.bounded_twr hx).cone hy (fun i => (t.vertex i).ext),h⟩
  · rintro ⟨hx,hz⟩
    exact ⟨hx,(P.bounded_twr hx).ext hz.bounded (fun i => (t.vertex i).ext),
      by simpa only [P.cost_eq (t.vertex _)] using hz.small⟩

end OAI.NumberTheory.Langlands
