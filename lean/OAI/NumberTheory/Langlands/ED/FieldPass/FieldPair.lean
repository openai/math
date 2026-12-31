module

public import OAI.NumberTheory.Langlands.ED.FieldPass
public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ED.PencilExtension
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
import OAI.NumberTheory.Langlands.ED.Scalar.Ambient
import OAI.NumberTheory.Langlands.ED.FieldPass.Cross
import OAI.NumberTheory.Langlands.ED.GramLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut

/-! # Inner products through passages -/

public section

namespace OAI.NumberTheory.Langlands.ED.FieldPass

open ArithmeticIntersections Arith Filter Topology
open scoped InnerProductSpace

variable [Division] [PencilExtension.{0}]
variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
variable {p : Passage U R S} {s : ∀ i, Scalar (R i)} {t : Scalar S}
variable {d e : Type} [Fintype d] [Fintype e]
variable {A : ∀ i, Diagram d (R i).B} {B : ∀ i, Diagram e (R i).B}
variable {X : Diagram d S.B} {Y : Diagram e S.B}

theorem tendsto_gram (a : FieldPass p A X)
    (hs : ∀ i, (s i).Valid) (ht : t.Valid)
    (ha : ∀ i, (s i).Horizontal (A i)) (hx : t.Horizontal X) (x y) :
    Tendsto (fun i => gram (A i) x y) U.f (𝓝 (gram X x y)) := by
  let := p.coherent_src
  let := p.coherent
  exact hx.tendsto_gram ht A (.of_forall fun i => (ha i).family (hs i))
    (a.bridge 0).tendsto_rank (fun W => (a.bridge W).tendsto_deg) x y

variable [Division.Laws]

variable (a : FieldPass p A X) (b : FieldPass p B Y)
  (hs : ∀ i, (s i).Valid) (ht : t.Valid)
  (compat : ∀ r, p.unit.mor p.unit (fun i => s i r) = t r)
  (ha : ∀ i, (s i).Horizontal (A i)) (hx : t.Horizontal X)
  (hb : ∀ i, (s i).Horizontal (B i)) (hy : t.Horizontal Y)

include a b hs ht compat ha hx hb hy

theorem tendsto_pair (x y) :
    Tendsto (fun i => (s i).pair (A i) (B i) x y) U.f (𝓝 (t.pair X Y x y)) := by
  have k i := (ha i).cross (hs i) (hb i)
  have k' := hx.cross ht hy
  obtain ⟨c,_⟩ := a.cross b
    (fun i => ((ha i).product_cross (hs i) (hb i)).splits.some)
    (hx.product_cross ht hy).splits.some hs ht compat (fun i => (k i).pencil) k'.pencil
  exact c.tendsto_gram hs ht k k' _ _

theorem tendsto_inner (x y) :
    Tendsto (fun i => ⟪(s i).vec (A i) x, (s i).vec (B i) y⟫_ℂ)
      U.f (𝓝 ⟪t.vec X x, t.vec Y y⟫_ℂ) := by
  let := p.coherent_src
  let := p.coherent
  rw [ht.inner_vec hy hx]
  exact (b.tendsto_pair a hs ht compat hb hy ha hx y x).congr
    fun i => ((hs i).inner_vec (hb i) (ha i) y x).symm

end OAI.NumberTheory.Langlands.ED.FieldPass
