module

public import OAI.AlgebraicGeometry.Langlands.Stability.Leading
public import OAI.AlgebraicGeometry.Langlands.Stability.Pigment
public import OAI.AlgebraicGeometry.Langlands.Stability.Line

/-! Residue curve base in the unit disc case. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

open Leading

variable {k K F : Type} [Field k] [NormedField K] [NormedField F]
    [Algebra k K] [Algebra k F] [NormedAlgebra K F] [IsScalarTower k K F]

lemma Faint.up (h : Faint k K) : Faint k F :=
  fun x => by rw [IsScalarTower.algebraMap_apply k K F, norm_algebraMap']; exact h x

variable [IsUltrametricDist F] [Algebra k (Res F)]
    (paint : Paint k F)
include paint

lemma residue_sub (h : Represents k K) (c : K) {b : Res F}
    (hc : Lifts (algebraMap K F c) b) : b ∈ (⊥ : IntermediateField k (Res F)) := by
  obtain ⟨t,e⟩ := h.2 c (by simpa using hc.le)
  exact ⟨t,((hc.eq_iff (paint t)).mpr
    (by rwa [IsScalarTower.algebraMap_apply k K F, ← map_sub,norm_algebraMap'])).symm⟩

lemma line_base [IsAlgClosed k] [IsAlgClosed K] (h : Represents k K)
    {x : F} (g : Round K x) (hd : Dense (K⟮x⟯ : Set F)) :
    Line k (Res F) ∧ SameValue K F := by
  obtain ⟨a,ha⟩ := lifts_of_mem g.1.le
  let A := k⟮a⟯
  have sub (c : K) b (hc : Lifts (algebraMap K F c) b) : b ∈ A.toSubfield :=
    (bot_le (a := A)) (residue_sub paint h c hc)
  have leading := Leading.round g hd sub ha (mem_adjoin_simple_self _ _)
  refine ⟨Line.simple (t := a) ?_ (top_unique fun b _ => Leading.residue leading sub b),
    Leading.value leading⟩
  intro w
  have t := mem_algebraicClosure_iff.mpr w
  rw [eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure k (Res F))] at t
  obtain ⟨c,rfl⟩ := t
  have r := (ha.eq_iff (paint c)).mp rfl
  rw [IsScalarTower.algebraMap_apply k K F] at r
  exact (g.2 _).not_gt r

omit paint [Algebra k (Res F)]

lemma line_above [IsAlgClosed k] [IsAlgClosed K] (h : Represents k K)
    {x : F} (g : Round K x) (hd : Dense (K⟮x⟯ : Set F))
    (L : Type) [NormedField L] [IsUltrametricDist L]
    [NormedAlgebra F L] [FiniteDimensional F L]
    [Algebra k L] [IsScalarTower k F L] :
    (∃ _ : Algebra k (Res L), Paint k L ∧ Line k (Res L)) ∧ SameValue K F := by
  let f : Faint k F := h.faint.up
  let f' : Faint k L := f.up
  let := f.reduce.toAlgebra
  let := f'.reduce.toAlgebra
  have : IsScalarTower k (Res F) (Res L) := IsScalarTower.of_algebraMap_eq fun c => by
    have w := f'.lifts c
    rw [IsScalarTower.algebraMap_apply k F L] at w
    exact w.unique ((f.lifts c).map L)
  have := finite_res F L
  obtain ⟨l,v⟩ := line_base f.lifts h g hd
  exact ⟨⟨_,f'.lifts,l.up _⟩,v⟩

end OAI.AlgebraicGeometry.Langlands.Stability
