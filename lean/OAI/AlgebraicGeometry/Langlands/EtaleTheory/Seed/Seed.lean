module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sheet

/-! # Absolute normalization on every sheet -/

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory NumberTheory.Langlands.AG Space Function

variable {U : Spc} {K : Type} [Field K]

/-- Algebraic-closure condition around a generic probe. -/
public structure Seed (p : spec K ⟶ U) : Prop where
  generic (z) : IsGenericPoint (ptMap p z) Set.univ
  inj (s : Sheet U) (a : s.A →+* K) (e : sp a ≫ s.u = p) : Injective a
  closed (s : Sheet U) (a : s.A →+* K) (e : sp a ≫ s.u = p) (k : K) :
    a.IsIntegralElem k → k ∈ a.range

public lemma Seed.through {p : spec K ⟶ U} (h : Seed p) (s : Sheet U)
    [Nontrivial s.A] : s.Through p := by
  let z : (spec K).Pt := (ptSpec _).symm ⊥
  let y : (spec s.A).Pt := (ptSpec _).symm (Classical.arbitrary _)
  exact (s.through_iff p z).mpr (((h.generic z).specializes
    (y := ptMap s.u y) trivial).mem_open s.op.isOpenMap.isOpen_range ⟨y,rfl⟩)

public lemma Seed.miss {p : spec K ⟶ U} (h : Seed p) {s : Sheet U}
    (m : ¬ s.Through p) : Subsingleton s.A :=
  (subsingleton_or_nontrivial s.A).resolve_right (fun _ => m (h.through s))

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
