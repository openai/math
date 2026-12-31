module

public import OAI.NumberTheory.Langlands.AG.PQP
public import OAI.NumberTheory.Langlands.AG.Functor
public import OAI.NumberTheory.Langlands.AG.DimensionRelative
public import OAI.NumberTheory.Langlands.AG.Op.Composition
import OAI.NumberTheory.Langlands.AG.Separated
import OAI.NumberTheory.Langlands.AG.PerfectionPoint
import OAI.NumberTheory.Langlands.PerfectionPullback
import OAI.NumberTheory.Langlands.AG.DimensionBasic

/-!
# Passing to a perfect-QP model
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AG


open _root_.CategoryTheory Space

/-! ## The push formula for the operation refined by an equivalence -/

section
variable {C : Type 1} [Category.{1} C] [BM C] [Biv C] [Limits.HasPullbacks C]
  {X Y Z T U V : C} {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
  {u : T ⟶ X} {v : U ⟶ Y} {w : V ⟶ Z} {p : U ⟶ T} {q : V ⟶ U} {r : V ⟶ T}

/-- Applying an operation then pulling back across an equivalence. -/
lemma Op.push_eq_iff [Good T] (α : Op f) (hf : BRep f)
    (e : BEquiv g) (hg : g ≫ f = h)
    (s : IsPullback v p f u) (t : IsPullback w q g v)
    (eq : q ≫ p = r) (st : IsPullback w r h u)
    (y : CH V) (x : CH T) :
    push q y = (α.base s).eval x ↔ y = ((α.thenAs e.op hg).base st).eval x := by
  have := hf s
  rw [Op.base_eval, Op.base_eval, thenAs_act α _ hf e.proper.rep s t eq]
  exact (iff_of_eq (congrArg _ (e.push_op t _).symm)).trans (e.bijective t).injective.eq_iff

end


variable {k : Type} [Field k]
variable {X Y X' Y' : Space k}
  [ChartedAPI k] [BM (Space k)] [Biv (Space k)] [ChartChow k] [ChartChowAPI k] [ChowModelAPI k]

lemma BProper.to_pqp {f : Y ⟶ X} (hf : BProper f) (hy : PerfectQP Y) (hx : PerfectQP X) :
    PQPProper f where
  rep := hy.rep hx.charted _
  separated := by
    have := hy.qcSepScheme
    exact .of_comp (g := toPt _) (show Separated (toPt Y) from QcSepScheme.separated)
  universallyClosed := by
    have := hy.good
    have := hx.good
    exact hf.uc

section
omit [ChartedAPI k] [Biv (Space k)] [ChartChow k] [ChartChowAPI k]
variable (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]

lemma exists_pqp_model (X : Space k) [Good X] :
    ∃ (X' : Space k) (v : X' ⟶ X), PerfectEquiv p v ∧ PerfectQP X' := by
  obtain ⟨Y, hy, v, hv⟩ := good_model p X
  have := ZeroCast.charP k p
  exact ⟨_, v, hv, hy.perfection p⟩

omit [BM (Space k)] [ChowModelAPI k]
variable {p}

omit [PerfectRing k p] in
lemma PerfectEquiv.dimLE {v : Y ⟶ X} (hv : PerfectEquiv p v)
    {d : ℤ} (hd : DimLE X d) : DimLE Y d :=
  (dim_le_of_inducing hv.isHomeomorph.isInducing).trans hd

end

variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {A B : Space k} {g : Y ⟶ A} {f : Y ⟶ X} {u : A ⟶ B} {h : X ⟶ B}
  {v : X' ⟶ X} {w : Y' ⟶ Y}

omit [ChartedAPI k] in
/-- If `Y → X` is pulled back from a PQP-representable map and `X'`, `Y'` are
perfect-QP models of `X`, `Y`, their vertical maps complete to a pullback.
We assume `Good Y` so that it is separated in the Zariski topology. -/
lemma exists_pqp_lift [Good Y]
    (s : IsPullback g f u h) (hu : PQPRep u)
    (hv : PerfectEquiv p v) (cx : PerfectQP X')
    (hw : PerfectEquiv p w) (cy : PerfectQP Y') :
    ∃ (f' : Y' ⟶ X'), IsPullback w f' f v := by
  have t := pb.isPullback f v
  have e : PerfectEquiv p (pb.fst f v) := hv.base t.flip
  have c : PerfectQP (pb f v) := hu (t.paste_horiz s) cx
  have := c.local_perfect p
  have := c.good
  have := cy.local_perfect p
  have := cy.good
  have := ChowModelAPI.zariski Y
  have := ChowModelAPI.zariski Y'
  have := ChowModelAPI.zariski (pb f v)
  obtain ⟨a, ha⟩ := (e.hom Y').surjective w
  change a ≫ pb.fst f v = w at ha
  have ai : IsIso a := PerfectEquiv.isIso ((ha.symm ▸ hw).of_comp_right e)
  rw [← ha]
  have r : IsPullback a (a ≫ pb.snd f v) (pb.snd f v) (𝟙 _) := .of_horiz_isIso ⟨by simp⟩
  exact ⟨_, r.paste_horiz t⟩

end OAI.NumberTheory.Langlands.AG
