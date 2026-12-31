module

public import OAI.NumberTheory.Langlands.AG.ChowBuild.GCharge

/-!
# Ordinary bivariant building blocks
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace ChowBuild

open Space

variable {k : Type} [Field k]
variable {X Y Z S T U : Space k}

variable [ChowField k] [ChowBM k] [BMLibrary k] [Biv (Space k)]

variable (k) in
class QOps : Prop where
  charge {X Y : Space k} [QP X] [QP Y] {i : Y ⟶ X} {s}
      (h : Holds i s) (x : WK s) :
    ∃ α : Op i, Extends α.raw (chargeG i x)
  flat {X Y : Space k} [QP X] [QP Y] {i : Y ⟶ X} {d}
      (hf : Flat i) (hd : FibersPureDim i d) :
    ∃ α : Op i, Extends α.raw ((flatG i).part (-d))

/-- Charge on ordinary closed carriers. -/
def qCharge (i : Y ⟶ X) (s : Set X.Pt) (x : WK s) : Op i :=
  Classical.epsilon fun α => Extends α.raw (chargeG i x)

/-- Flat orientation on ordinary spaces. -/
def qFlat (i : Y ⟶ X) (d : ℕ) : Op i :=
  Classical.epsilon fun α => Extends α.raw ((flatG i).part (-d))

variable [QOps k] [QP X] [QP Y] {i : Y ⟶ X} {s : Set X.Pt} {d : ℕ}

lemma Holds.qCharge_extends (h : Holds i s) (x : WK s) :
    Extends (qCharge i s x).raw (chargeG i x) :=
  Classical.epsilon_spec (QOps.charge h x)

lemma qFlat_extends (hf : Flat i) (hd : FibersPureDim i d) :
    Extends (qFlat i d).raw ((flatG i).part (-d)) :=
  Classical.epsilon_spec (QOps.flat hf hd)

lemma Holds.qCharge_act (h : Holds i s) (x : WK s) [QP T]
    {u : T ⟶ X} {v : U ⟶ Y} {j : U ⟶ T}
    (q : IsPullback v j i u) {t} (e : ptMap u ⁻¹' s = t) (z : G.all T) :
    (qCharge i s x).act q (G.rr T z) =
      G.rr U (capDev j t (WK.pull u e.subset x) z) := by
  subst t; exact (h.qCharge_extends x).act_rr q z

lemma qFlat_act (hf : Flat i) (hd : FibersPureDim i d) [QP T]
    {u : T ⟶ X} {v : U ⟶ Y} {j : U ⟶ T}
    (q : IsPullback v j i u) (z : G.all T) :
    (qFlat i d).act q (G.rr T z) =
      G.rr U (gradePart (G.grading T) (G.grading U) (-d) (G.pull j _ _) z) :=
  (qFlat_extends hf hd).act_rr q z

variable [Refinement k]

omit [QOps k] in
lemma ext_rr {α β : Op i}
    (h : ∀ (T U : Space k) [QP T] [QP U] (u : T ⟶ X) (v : U ⟶ Y) (g : U ⟶ T)
      (q : IsPullback v g i u) z, α.act q (G.rr T z) = β.act q (G.rr T z)) :
    α = β := by
  have := testAPI (k := k)
  refine Op.ext_qp (BMLaws.rep_good _) ?_
  intro _ _ _ _ _ _ q x
  obtain ⟨z,rfl⟩ := (G.rr_bijective _).2 x
  have := Refinement.pullback q
  exact h _ _ _ _ _ q z

lemma qFlat_degree (hf : Flat i) (hd : FibersPureDim i d) :
    (qFlat i d).HasDegree (-d) := by
  have := testAPI (k := k)
  apply Op.degree_qp (BMLaws.rep_good _)
  intro T U _ u v j q r x hx
  have := Refinement.pullback q
  obtain ⟨z,rfl⟩ := (G.rr_bijective T).2 x
  rw [qFlat_act hf hd,G.rr_grade_iff]
  exact (G.split T).deg_part (G.split U) _ _ (G.rr_grade_iff.mp hx)

lemma qFlat_base (hf : Flat i) (hd : FibersPureDim i d) [QP T]
    {u : T ⟶ X} {v : U ⟶ Y} {j : U ⟶ T} (q : IsPullback v j i u) :
    (qFlat i d).base q = qFlat j d := by
  have := Refinement.pullback q
  apply ext_rr
  intro _ _ _ _ _ _ _ _ _
  rw [Op.base_act, qFlat_act hf hd, qFlat_act (hf.base q) (hd.base q)]

end ChowBuild
end OAI.NumberTheory.Langlands.AG
