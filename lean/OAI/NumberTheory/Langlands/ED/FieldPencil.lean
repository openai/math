module

public import OAI.NumberTheory.Langlands.ED.FieldPass
public import OAI.NumberTheory.Langlands.ED.AmbientDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.ArrivesOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.CutOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Cut

/-! # Passing pencil axioms -/

public section

namespace OAI.NumberTheory.Langlands.ED
open ArithmeticIntersections Arith
open scoped Ac

variable [Division] {I : Type} {U : UFrame I}
  {R : I → Arith} {S : Arith} {p : Passage U R S}
  {d : Type} [Fintype d]
  {A : ∀ i, Diagram d (R i).B} {B : Diagram d S.B}

open Filter

omit [Division] in
private theorem arrives_scalar {X : ∀ i, (R i).B} {Y : S.B} (b : Bridge p X Y)
    (s : ∀ i, Scalar (R i)) (t : Scalar S) (a : K0)
    (h : p.unit.mor p.unit (fun i => s i a) = t a) :
    b.Arrives b (fun i => (s i).target.scalar a (X i)) (t.target.scalar a Y) := by
  have u : (p.unit.tensor b).Arrives b
      (fun i => (tLUnit (X i)).hom) (tLUnit Y).hom :=
    b.mor_tLUnit
  have v : p.unit.Arrives p.unit (fun i => s i a) (t a) := h
  exact u.inv.seq ((v.tensor b.arrives_aid).seq u)

namespace FieldPass
variable {s : ∀ i, Scalar (R i)} {t : Scalar S}

theorem pencil {D : Set (Width d)} (h : FieldPass p A B)
    (compat : ∀ a, p.unit.mor p.unit (fun i => s i a) = t a)
    (ha : ∀ i, IsPencil (s i).target D (A i)) :
    IsPencil t.target D B where
  domain := (ha (Classical.choice U.nonempty)).domain
  id W hw := (h.map _).unique
    ((h.bridge W).arrives_aid.of_eq (fun i => (ha i).id W hw))
  comp _ _ _ hw hv hu f g := (h.map _).unique
    (((h.map f).seq (h.map g)).of_eq (fun i => (ha i).comp hw hv hu f g))
  add _ _ hw hv f g := (h.map _).unique
    (((h.map f).add (h.map g)).of_eq (fun i => (ha i).add hw hv f g))
  scalar W hw a := (h.map _).unique
    ((arrives_scalar (h.bridge W) s t a (compat a)).of_eq (fun i => (ha i).scalar W hw a))
  pencil W hw j := by
    have h₁ := (h.map (Division.s W j)).lift (h.map (Division.t W j))
    have h₂ := (h.map (Division.t (W + axis j) j)).neg.desc (h.map (Division.s _ _))
    erw [← h₁.eq_mor, ← h₂.eq_mor]
    exact Bridge.mor_short _ _ _ (.of_forall (fun i => (ha i).pencil W hw j))

theorem horizontal (h : FieldPass p A B)
    (compat : ∀ a, p.unit.mor p.unit (fun i => s i a) = t a)
    (ha : ∀ i, IsPencil (s i).target Set.univ (A i))
    {r : ℝ} (hr : 0 < r)
    (lim : Tendsto (fun i => brank (A i 0)) U.f (nhds r)) :
    t.Horizontal B := by
  have k : brank (B 0) = r := tendsto_nhds_unique (h.bridge 0).tendsto_rank lim
  exact ⟨h.pencil compat ha, k.symm ▸ hr⟩

end FieldPass
end OAI.NumberTheory.Langlands.ED
