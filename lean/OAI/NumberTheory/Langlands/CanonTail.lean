module
import OAI.NumberTheory.Langlands.Length.LengthBasic

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ALim.FactorG
public import OAI.NumberTheory.Langlands.UFrame.RankedFamily
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AF.Faithful.AFFullSub
public import OAI.NumberTheory.Langlands.EquivExact
public import OAI.NumberTheory.Langlands.TFun.EquivBack
public import OAI.NumberTheory.Langlands.FunctorExt

/-!
# The canonical generic-category model of a limit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

variable {I : Type} (U : UFrame I)
  {C D : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, Measured (C i)] [∀ i, Tensor (C i)] [∀ i, TensorMeasured (C i)]
  [∀ i, Abel (D i)] [∀ i, Measured (D i)] [∀ i, Tensor (D i)] [∀ i, TensorMeasured (D i)]
  [Serre.Available.{0}]

theorem rankedFamily_equivalence
    (F : ∀ i, TFun (C i) (D i)) (h : ∀ i, (F i).Scales 1) (e : ∀ i, (F i).IsEquiv) :
    (U.rankedFamilyT F h).IsEquiv := by
  let P := U.ranked C
  let Q := U.ranked D
  have hf := (U.rankedFamily_scales F h).faithful_one
  refine ⟨hf.full_of_sub_surjective ?_,hf,?_⟩
  · intro X s
    obtain ⟨t,rfl⟩ := Q.sub_surjective _ s
    choose r hr using fun i => (e i).sub_surjective (X := X.rep i) (t i)
    exact ⟨P.sub X r,(U.rankedFamily_sub ..).trans (congrArg _ (funext hr))⟩
  · intro Y
    choose x k using fun i => (e i).essSurj (Y.rep i)
    let g i := (k i).some
    have hz (i) : len _ (x i) = len _ (Y.rep i) :=
      ((h i).len_eq _).symm.trans ((len _).iso (g i))
    obtain ⟨c,hc⟩ := (Q.repr Y).2
    exact ⟨P.obj x ⟨c,hc.mono (fun i hi => (hz i).le.trans hi)⟩, ⟨Q.iso _ _ g⟩⟩

end OAI.NumberTheory.Langlands.UFrame


namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith}
  {T L : Arith} {s : Map T L} [Serre.Available.{0}]

namespace ALim

variable (l : ALim U R s)

@[instance_reducible]
def canTail : Tail l (plan U R).qT where
  F := l.under.inverse l.under_isEquiv
  exact := l.under_isEquiv.equiv.symm.exact
  iso := ((l.under.η l.under_isEquiv).pre (plan U R).qT).copyEnds
    (by rw [TFun.seq_id]) (by rw [← TFun.seq_assoc,l.q_seq_under])

abbrev anchor := l.canTail.fn

theorem anchor_scales : l.anchor.Scales 1 := by
  refine AF.scales_one_iff.mpr ⟨l.canTail.exact_fn, fun X => ?_⟩
  have e : IsoA (l.under (l.anchor X)) (s.g X) :=
    (l.under.ε l.under_isEquiv).app (s.g X)
  rw [← l.under_len,L.rank_iso e]
  exact s.rank_eq X

theorem anchor_equiv (h : s.g.IsEquiv) : l.anchor.IsEquiv :=
  h.seq l.under_isEquiv.equiv.symm.isEquiv

end ALim

namespace Bridge

variable {l : ALim U R s}
  {A A' : ∀ i, (R i).Bundle} {B B' : T.Bundle}
  (a : Bridge l.pass A B) (b : Bridge l.pass A' B')

local notation "P" => ALim.plan U R

abbrev atPlan : (P).cat := (P).q a.ui.gen

def spine : IsoA a.atPlan (l.anchor B.gen) :=
  l.canTail.edge a

theorem spine_map (f : ∀ i, Mor (A i).obj (A' i).obj) :
    (P).map _ _ (fun i => (A i).map (A' i) (f i)) ≫ₐ b.spine.hom =
      a.spine.hom ≫ₐ l.anchor.map (B.map B' (a.mor b f)) :=
  ((P).q.atMor_eq_iff ..).mp (l.canTail.edge_map a b f)

theorem spine_cut {p q} (e : a.Cut p q) :
    a.spine.hom.push ((P).sub _ p) = l.anchor.sub q :=
  l.canTail.edge_cut a e

theorem spine_tensor :
    (a.tensor b).spine.hom =
      (a.spine.hom ⊗ₐ b.spine.hom) ≫ₐ (l.anchor.mul _ _).hom := by
  unfold spine; erw [l.canTail.edge_tensor]
  rw [IsoA.trans_hom]
  congr 1
  exact Mor.aid_seq (a.spine.hom ⊗ₐ b.spine.hom)

theorem spine_unit :
    l.pass.unit.spine.hom = l.anchor.unit.hom := by
  unfold spine; erw [l.canTail.edge_unit]
  exact Mor.aid_seq l.anchor.unit.hom

end Bridge
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
