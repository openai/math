module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TagCut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Stable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StableUI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.UITail
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut

/-!
# Relaxed degree at UI symbols
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac Topology
open Filter (Tendsto)

variable {I : Type} {U : UFrame I} {R : I → Arith}


namespace FSeed.Tag

variable {D : Found U R} {c : UIClosed U R} {P Q S : D.gen.G}
  (x : Tag (D.F c) P) (y : Tag (D.F c) Q) (z : Tag (D.F c) S)

def d := x.atCut.relax (fun i => (x.bd i).d)

variable [U.CI]

theorem usc : UpperSemicontinuous x.d := x.atCut.usc_relax _

theorem lower (p : Sb P) :
    ∃ X, x.atCut X = p ∧ Tendsto (fun i => (x.bd i).d (X i)) U.f (𝓝 (x.d p)) := by
  simpa [d] using x.atCut.relax_attain (fun i => (x.bd i).d) (x.onto p)

theorem upper (X : ∀ i, (x.bd i).Cut) :
    ∃ r ≤ x.d (x.atCut X), Tendsto (fun i => (x.bd i).d (X i)) U.f (𝓝 r) := by
  simpa [d] using (x.atCut.relaxes_relax (fun i => (x.bd i).d)).upper X

theorem le {X : ∀ i, (x.bd i).Cut} {r : EReal}
    (h : Tendsto (fun i => (x.bd i).d (X i)) U.f (𝓝 r)) :
    r ≤ x.d (x.atCut X) := by
  obtain ⟨_,e,g⟩ := x.upper X
  exact (tendsto_nhds_unique h g).trans_le e

variable [∀ i, Coherent (R i)]

theorem bound : ∃ K : ℝ, ∀ p, x.d p ≤ K := by
  obtain ⟨K,h⟩ := x.ui.bound_d
  refine ⟨K, fun p => ?_⟩
  obtain ⟨X,_,t⟩ := x.lower p
  exact le_of_tendsto t (h.mono fun _ hi => hi _)

theorem ne (p) : x.d p ≠ ⊤ := by
  obtain ⟨_,h⟩ := x.bound
  exact ((h p).trans_lt (EReal.coe_lt_top _)).ne

theorem super (p q) : x.d p + x.d q ≤ x.d (p ⊔ q) + x.d (p ⊓ q) :=
  (x.atCut.relaxes_relax _).supermodular (x.ne)
    (.of_forall fun _ => Bundle.d_add_d_le _) p q

theorem stable (X) :
    Stable U x.bd X ↔ x.atCut.Gets (fun i => (x.bd i).d) x.d X (x.atCut X) :=
  stable_iff_gets (x.atCut.relaxes_relax _) x.bound x.usc X

theorem top :
    x.d ⊤ ≠ ⊥ ∧ Tendsto (fun i => ((x.bd i).deg : EReal)) U.f (𝓝 (x.d ⊤)) := by
  have h : Presents U x.bd x.bd (fun _ => 0) ⊤ :=
    .of_forall fun _ => ⟨aid _, 0, isoshort (.refl _), by simp⟩
  have t := (x.stable _).mp (h.stable x.ui c.zero)
  rw [map_top] at t
  exact ⟨t.ne,by simpa using t.tendsto⟩

theorem bot : x.d ⊥ = 0 := by
  have h : Presents U (fun _ => 0) x.bd x.bd ⊥ := by
    refine .of_forall fun i => ⟨0, aid _,⟨?_,ExactA.iff_range.mpr ?_,
      (IsoA.refl _).hom_epic⟩,?_⟩
    · intro a b _
      exact Subsingleton.elim (α := El (0 : (R i).C)) a b
    · simp
    · simp
  have t := (x.stable _).mp (h.stable c.zero x.ui)
  rw [map_bot] at t
  exact tendsto_nhds_unique t.tendsto (by simp)

theorem exists_chain {p} (h : x.d p ≠ ⊥) :
    ∃ (P Q : D.gen.G) (y : Tag (D.F c) P) (z : Tag (D.F c) Q)
      (k : Chain y x z), k.left.range = p := by
  obtain ⟨X,t⟩ := (x.atCut.relaxes_relax _).exists_gets h
  cases t.lim
  obtain ⟨hr,hu,hv⟩ := (stable_iff x.ui).mp ((x.stable X).mpr t)
  let y := atSrc (D.F c) (UISeq.of _ hu)
  let z := atSrc (D.F c) (UISeq.of _ hv)
  let K i := (x.bd i).sat (X i)
  let k : Chain y x z := {
    l := UISeq.mor _ _ (fun i => (K i).incl)
    r := UISeq.mor _ _ (fun i => (K i).proj)
    component i := (K i).short
  }
  refine ⟨_,_,y,z,k,?_⟩
  rw [Chain.left, ← range]
  exact x.atCut.congr (hr.mono fun i hi => by
    rw [gen, ← Bundle.fiber_range]
    change (x.bd i).fiber (K i).incl.range = X i
    rw [Sb.range_incl]
    exact hi.fiber_sat)

namespace Chain

variable {x y z} (k : Chain x y z)

theorem d_le (q : Sb Q) :
    y.d q ≤ x.d (k.left.pull q) + z.d (k.right.push q) := by
  obtain ⟨Y,rfl,t⟩ := y.lower q
  obtain ⟨a,ha,ta⟩ := x.upper (fun i => (x.gen y k.l i).pull (Y i))
  obtain ⟨b,hb,tb⟩ := z.upper (fun i => (y.gen z k.r i).push (Y i))
  rw [atCut_pull,atGen_gen] at ha
  rw [atCut_push,atGen_gen] at hb
  refine le_trans (le_of_tendsto_of_tendsto t ?_ (.of_forall fun i =>
    Bundle.d_le_of_exact _ _ _ (k.component i).monic (k.component i).exact _))
    (add_le_add ha hb)
  exact Filter.Tendsto.comp (EReal.continuousAt_add (p := (a, b))
    (.inl (ha.trans_lt (lt_top_iff_ne_top.mpr (x.ne _))).ne)
    (.inr (hb.trans_lt (lt_top_iff_ne_top.mpr (z.ne _))).ne))
    (ta.prodMk_nhds tb)

theorem d_push (p : Sb P) : y.d (k.left.push p) = x.d p := by
  apply le_antisymm
  · refine (k.d_le _).trans ?_
    rw [k.short.monic.pull_push, ← Mor.seq_push, k.short.exact.seq_eq_zero]
    simp [z.bot]
  · obtain ⟨X,rfl,t⟩ := x.lower p
    have h : _ = k.left.push (x.atCut X) := x.atCut_push y X (x.gen y k.l)
    rw [← h]
    exact y.le (t.congr' (.of_forall fun i => ((k.ses i).d_push _).symm))

theorem d_pull (p : Sb S) : y.d (k.right.pull p) = x.d ⊤ + z.d p := by
  apply le_antisymm
  · refine (k.d_le _).trans ?_
    rw [k.short.epic.push_pull, ← Mor.seq_pull, k.short.exact.seq_eq_zero]
    simp
  · obtain ⟨X,rfl,t⟩ := z.lower p
    have h : _ = k.right.pull (z.atCut X) := y.atCut_pull z X (y.gen z k.r)
    rw [← h]
    exact y.le (((EReal.continuousAt_add (.inl (x.ne ⊤)) (.inr (z.ne _))).tendsto.comp
      (x.top.2.prodMk_nhds t)).congr' (.of_forall fun i => ((k.ses i).d_pull _).symm))

end Chain
end FSeed.Tag
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
