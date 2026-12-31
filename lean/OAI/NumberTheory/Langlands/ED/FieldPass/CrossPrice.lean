module

public import OAI.NumberTheory.Langlands.ED.FieldPass
public import OAI.NumberTheory.Langlands.ED.PriceAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Framed
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
import OAI.NumberTheory.Langlands.ED.FieldPass.Cross
import OAI.NumberTheory.Langlands.ED.FieldPass.Price
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.ArrivesOps

/-! # Price passage via external product splittings -/

namespace OAI.NumberTheory.Langlands.ED
open ArithmeticIntersections Arith
open scoped Ac

variable [Division] {I : Type} {U : UFrame I}
  {R : I → Arith} {S : Arith} {p : Passage U R S}
  {d : Type} [Fintype d]

variable {e : Type} [Fintype e]
  {A : ∀ i, Diagram d (R i).B} {B : ∀ i, Diagram e (R i).B}
  {C : ∀ i, Diagram (d ⊕ e) (R i).B}
  {X : Diagram d S.B} {Y : Diagram e S.B} {Z : Diagram (d ⊕ e) S.B}
  {s : ∀ i, Scalar (R i)} {t : Scalar S}

open FundamentalCurve.Spec

namespace FieldPass

variable (a : FieldPass p A X) (b : FieldPass p B Y)
  (u : ∀ i, TensorSplit (A i) (B i) (C i)) (v : TensorSplit X Y Z)

private theorem atBase (k : FieldPass p C Z)
    (h : ∀ W V, (k.bridge (W.sum V)).Arrives ((a.bridge W).tensor (b.bridge V))
      (fun i => (u i).hom W V) (v.hom W V)) :
    (k.bridge 0).Arrives ((a.bridge 0).tensor (b.bridge 0))
      (fun i => (baseSplit (u i)).hom) (baseSplit v).hom := by
  suffices aux : ∀ (D) (hD : D = Width.sum (0 : Width d) (0 : Width e)),
      (k.bridge D).Arrives ((a.bridge 0).tensor (b.bridge 0))
        (fun i => ((u i).isoAt (Set.mem_univ _) (Set.mem_univ _) hD).hom)
        (v.isoAt (Set.mem_univ _) (Set.mem_univ _) hD).hom from
    aux 0 (by simp)
  rintro _ rfl
  simpa [Splitting.isoAt, Splitting.iso] using h 0 0

variable {M : I → Type} [∀ i, MeasurableSpace (M i)]
  {N : Type} [MeasurableSpace N]
  {m : ∀ i, (C i).EMeter (M i)} {n : Z.EMeter N}
  {E : ∀ i, Set (M i)} {F : Set N}

public theorem cross_price [PencilExtension.{0}] [Division.Laws]
    (hs : ∀ i, (s i).Valid) (ht : t.Valid)
    (compat : ∀ r, p.unit.mor p.unit (fun i => s i r) = t r)
    (hc : ∀ i, IsPencil (s i).target Set.univ (C i))
    (hz : t.Horizontal Z)
    (dz : Z.EndAtZero)
    (hm : ∀ i, (C i).Priced (m i) (E i)) (hn : Z.Priced n F)
    (at0 : ((a.bridge 0).tensor (b.bridge 0)).Arrives ((a.bridge 0).tensor (b.bridge 0))
      (fun i => (baseSplit (u i)).inv ≫ₐ (C i).proj (m i) (E i) 0 ≫ₐ (baseSplit (u i)).hom)
      ((baseSplit v).inv ≫ₐ Z.proj n F 0 ≫ₐ (baseSplit v).hom)) :
    PriceLimit U C Z m n E F := by
  obtain ⟨k,h⟩ := a.cross b u v hs ht compat hc hz.pencil
  apply k.price dz hz.pos hm hn
  have ah := atBase a b u v k h
  simpa using ah.seq (at0.seq ah.inv)

end FieldPass
end OAI.NumberTheory.Langlands.ED
