module

public import OAI.NumberTheory.Langlands.Profile.ShadowBasic
public import OAI.NumberTheory.Langlands.Profile.Plateaux
public import OAI.NumberTheory.Langlands.BraidPrep

/-!
# Approximation by regular charts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Profile Filter Set Function Topology

section
variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [SecondCountableTopology G]
  [RegularSpace G]

namespace Profile
variable {D : Profile G → Prop}

/-- Monotone pointwise approximation from strictly inside. -/
theorem Pleat.below (h : Pleat D) (hc : ∀ q, D q → Continuous q.toFun)
    (f : Profile G) (hf : LowerSemicontinuous f) :
    ∃ a : ℕ → Profile G, (∀ n, D (a n)) ∧ Monotone a ∧ (∀ n, a n ≤ f) ∧
      (∀ n, f.Covers (a n).shadow ∧ tsupport (a n) ⊆ support f) ∧
      ∀ z, Tendsto (fun n => a n z) atTop (𝓝 (f z)) := by
  let Q := {q : Profile G // D q ∧ q ≤ f ∧ ∀ z ∈ tsupport q, q z < f z}
  let o : Q := ⟨0,h.zero,bot_le,by simp [coe_zero]⟩
  let s := {p : TimeGroup G × ℝ | 0 ≤ p.2 ∧ p.2 < f p.1}
  let u (q : Q) := {p : TimeGroup G × ℝ | p.2 < q.val p.1}
  have hu q : IsOpen (u q) :=
    isOpen_lt continuous_snd ((hc _ q.property.1).comp continuous_fst)
  have cover : s ⊆ ⋃ q, u q := by
    rintro ⟨z,c⟩ ⟨cz,cf⟩
    change c < f z at cf
    obtain ⟨t,ct,tf⟩ := exists_between cf
    obtain ⟨v,hv,cv,iv⟩ := exists_mem_nhds_isClosed_subset (hf z t tf)
    obtain ⟨q,hq,supp,bnd,top⟩ := h.clip z v hv t (cz.trans_lt ct)
    have k x (hx : x ∈ tsupport q) : q x < f x :=
      (bnd x).trans_lt (iv (closure_minimal supp cv hx))
    have le x : q x ≤ f x := by
      by_cases hx : q x = 0
      · simp [hx]
      · exact (k _ (subset_closure hx)).le
    exact mem_iUnion.mpr ⟨⟨q,hq,le,k⟩, ct.trans_eq top.self_of_nhds.symm⟩
  have hs : IsLindelof s := isLindelof_iff_lindelofSpace.mpr inferInstance
  obtain ⟨r,hr,cov⟩ := hs.elim_countable_subcover u hu cover
  obtain ⟨b,hb⟩ := (hr.insert o).exists_eq_range (insert_nonempty ..)
  let join (q p : Q) : Q := ⟨q.val ⊔ p.val,h.sup q.property.1 p.property.1,
    sup_le q.property.2.1 p.property.2.1,by
      have sub : tsupport (q.val ⊔ p.val) ⊆ tsupport q.val ∪ tsupport p.val := by
        refine closure_minimal ?_ ((isClosed_tsupport _).union (isClosed_tsupport _))
        intro x hx
        by_cases e : q.val x = 0
        · right
          apply subset_closure
          intro hz
          exact hx (by rw [Pi.sup_apply,e,hz,sup_idem])
        · exact .inl (subset_closure e)
      intro z hz
      have h0 : 0 < f z := by
        rcases sub hz with he|he
        · exact (q.val.nonneg z).trans_lt (q.property.2.2 z he)
        · exact (p.val.nonneg z).trans_lt (p.property.2.2 z he)
      have k (g : Q) : g.val z < f z := by
        by_cases e : g.val z = 0
        · exact e.trans_lt h0
        · exact g.property.2.2 _ (subset_closure e)
      exact max_lt (k _) (k _)⟩
  let a : ℕ → Q := Nat.rec o fun i x => join x (b i)
  have mon : Monotone (fun n => (a n).val) :=
    monotone_nat_of_le_succ fun _ => le_sup_left
  refine ⟨_,fun n => (a n).property.1,mon,fun n => (a n).property.2.1,fun n => ⟨fun p hp => ?_,
    fun x hx => ?_⟩,fun z => tendsto_order.2 ⟨fun c cf => ?_,fun c fc => ?_⟩⟩
  · exact ((a n).val.le_of_shadow hp (hc _ (a n).property.1).continuousAt).trans_lt
      ((a n).property.2.2 _ ((a n).val.fst_shadow hp))
  · exact (((a n).val.nonneg _).trans_lt ((a n).property.2.2 _ hx)).ne'
  · rcases lt_or_ge c 0 with h0|h0
    · exact .of_forall fun n => h0.trans_le ((a n).val.nonneg z)
    obtain ⟨q,hq⟩ := mem_iUnion.mp (cov (show (z,c) ∈ s from ⟨h0,cf⟩))
    obtain ⟨qr,cq⟩ := mem_iUnion.mp hq
    obtain ⟨n,rfl⟩ : q ∈ range b := hb ▸ mem_insert_of_mem _ qr
    have k : (b n).val ≤ (a (n+1)).val := le_sup_right
    change c < _ at cq
    filter_upwards [eventually_ge_atTop (n+1)] with m hm
    exact cq.trans_le (k.trans (mon hm) z)
  · exact .of_forall fun n => ((a n).property.2.1 z).trans_lt fc

end Profile
end

namespace ArithmeticIntersections.Tape.Label

variable {R : Arith} {P : PrimePlaces R} {G : Type} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] {L : ℝ} {t : Tape P L}

structure IsChart (l : t.Label G) (A : Profile G) : Prop where
  regular : l.Regular A
  cont : Continuous A

variable {l : t.Label G} {A B : Profile G}

theorem IsChart.reg (h : l.IsChart A) : l.RegularLsc A :=
  ⟨h.regular,h.cont.lowerSemicontinuous⟩

namespace BraidPrep

variable (g : l.BraidPrep)
include g

theorem zeroChart : l.IsChart 0 := ⟨g.zero.regular,continuous_const⟩
theorem infChart (ha : l.IsChart A) (hb : l.IsChart B) : l.IsChart (A ⊓ B) :=
  ⟨g.inf ha.regular hb.regular,ha.cont.min hb.cont⟩
theorem supChart (ha : l.IsChart A) (hb : l.IsChart B) : l.IsChart (A ⊔ B) :=
  ⟨g.sup ha.regular hb.regular,ha.cont.max hb.cont⟩
theorem subChart (ha : l.IsChart A) (hb : l.IsChart B) : l.IsChart (A - B) :=
  ⟨g.sub ha.regular hb.regular,(ha.cont.sub hb.cont).max continuous_const⟩

end BraidPrep
end ArithmeticIntersections.Tape.Label
end OAI.NumberTheory.Langlands
