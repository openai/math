module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint.Print
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Semantics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CellOps

/-! A few side checks for the Book triangle statement. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint

open scoped ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
open Set

variable (G) in
lemma pages [T2Space G] (j d e : ℝ) :
    ∃ P Q : Page G, P.p.wire ≠ Q.p.wire ∧ P.width = d ∧ Q.width = e ∧
      (∀ i ∈ P.base.support, i < j) ∧ (∀ i ∈ Q.base.support, i < j) := by
  obtain ⟨p,b,hb,x⟩ := exists_width (G := G) j d
  obtain ⟨q,c,hc,y⟩ := exists_width (G := G) j e
  obtain ⟨k,hk⟩ := exists_ne p.copy
  exact ⟨⟨p,b⟩, ⟨⟨q.n,k⟩,c⟩, fun eq => hk (congrArg Wire.copy eq.symm), x, y, hb, hc⟩

namespace Book

lemma edge_of_test {f : Profile G} (s t : Strip G) (pass : Test f s t) :
    Edge f s.profile t.profile ∧ 0 < s.profile.mass ∧ 0 < t.profile.mass := by
  have region : ∀ r : Strip G, tsupport r.profile ⊆ closure r.cell.set :=
    fun r => closure_mono fun x hx => by
      by_contra hn
      exact hx (by rw [Strip.profile_apply,indicator_of_notMem hn])
  have bound : ∀ (r : Strip G) (x), r.profile x ≤ r.age := by
    intro r x
    rw [Strip.profile_apply]
    by_cases hx : x ∈ r.cell.set
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      exact r.pos.le
  rw [Strip.mass_profile, Strip.mass_profile]
  refine ⟨⟨_,s.pos,_,t.pos,bound s,bound t,?_⟩,s.mass_pos,t.mass_pos⟩
  intro r hr v hv
  obtain ⟨_,lt,e⟩ := pass r (region s hr) v (region t hv)
  exact lt.trans_le e.self_of_nhds

open TimeGroup Filter
open scoped _root_.MeasureTheory

variable (B : Book G)

private lemma slot_congr (P : Page G) (i : ℝ) {x y : Profile G}
    (eq : x.toFun =ᵐ[kappa G] y.toFun) :
    B.slot P.p (P.base + .single i x) =
      B.slot P.p (P.base + .single i y) := by
  have e : ∀ j, (P.base + Finsupp.single i x) j =ᵐ[kappa G]
      (P.base + Finsupp.single i y) j := by
    intro j
    by_cases h : i = j
    · rw [Finsupp.add_apply,Finsupp.add_apply,h,
        Finsupp.single_eq_same,Finsupp.single_eq_same]
      exact eq.mono fun _ h => by simp only [Profile.add_apply,h]
    · rw [Finsupp.add_apply,Finsupp.add_apply,Finsupp.single_eq_of_ne (Ne.symm h),
        Finsupp.single_eq_of_ne (Ne.symm h)]
  exact le_antisymm (B.slot_ae _ fun j => (e j).le) (B.slot_ae _ fun j => (e j).symm.le)

lemma amount_congr_ae (P Q : Page G) {κ : Type} [Fintype κ] (i : κ → ℝ)
    {X Y X' Y' : κ → Profile G}
    (h : ∀ k, (X k).toFun =ᵐ[kappa G] (X' k).toFun)
    (g : ∀ k, (Y k).toFun =ᵐ[kappa G] (Y' k).toFun) :
    B.amount P Q i X Y = B.amount P Q i X' Y' := by
  have eq : (fun k => B.plate P Q (i k) (X k) (Y k)) =
      (fun k => B.plate P Q (i k) (X' k) (Y' k)) := by
    funext k
    rw [plate,B.slot_congr _ _ (h k),B.slot_congr _ _ (g k)]
    rfl
  rw [amount,amount,eq]


/-- Even if Jordan is not stipulated independently on another
lower semicontinuous representative. -/
lemma jordan_representative {x y : Profile G} (j : x.Jordan)
    (l : LowerSemicontinuous y) (e : x.toFun =ᵐ[kappa G] y.toFun) :
    y.Jordan := by
  have dense := MeasureTheory.Measure.dense_of_ae e
  filter_upwards [j,e] with z hz eq
  refine tendsto_order.mpr ⟨fun r h => l z r h, fun r h => ?_⟩
  obtain ⟨u,zu,ur⟩ := exists_between h
  have low := (tendsto_order.mp hz).2 u (eq.trans_lt zu)
  filter_upwards [low.eventually_nhds] with v hv
  refine lt_of_le_of_lt ?_ ur
  by_contra! lt
  obtain ⟨_,sub,o,w⟩ := mem_nhds_iff.mp (hv.and (l v u lt))
  obtain ⟨a,ea,ha⟩ := dense.exists_mem_open o ⟨v,w⟩
  exact ((sub ha).2.trans' (sub ha).1).ne ea

end Book
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Imprint
