module

public import OAI.NumberTheory.Langlands.AG.FluorStage
public import OAI.NumberTheory.Langlands.AG.Wrap
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Formulas for a palette over the lit portion

`focus_lit`: on a picked eye sector, an answer operation reads out
the pigment prescribed on the eye.
`focus_cross`: for a creation operation (via eye), over a test where
the desired sector picks are lit above eye, gives back precisely
the operation into eye, even *with support* (into palette cap).

Both are consequences of `pick_stage`.
-/

public section

namespace OAI.NumberTheory.Langlands.AG.palette.Wrap

open Space _root_.CategoryTheory

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
variable {X M P C V S B D : Space k}

omit [Orientation k] in
private lemma post_base {μ : M ⟶ P} {j : M ⟶ C} {c : C ⟶ P} [Mono c]
    (x : Op μ) (e : j ≫ c = μ) (hj : BProper j) (hc : BRep c)
    {g : B ⟶ P} {j' : D ⟶ V} {c' : V ⟶ B} {μ' : D ⟶ B}
    {v : V ⟶ C} {k : D ⟶ M}
    (sq : IsPullback v c' c g) (t : IsPullback k μ' μ g) (e' : j' ≫ c' = μ') :
    (x.post j e).base sq = (x.base t).post j' e' := by
  have u : IsPullback k j' j v := .of_bot (by rw [e,e']; exact t)
    (by rw [← cancel_mono c, Category.assoc,e,t.w,Category.assoc,sq.w,
          ← Category.assoc,e']) sq
  exact x.post_base hj hc sq u e' t

variable [FlatBasic k]
variable {f : M ⟶ X} (L : Wrap f)

lemma focus_lit
    (x : Op f) (hf : BRep f)
    (rep : BRep (locus.incl (cap f Unit))) (prop : BProper L.embark)
    {i : C ⟶ X} {r : V ⟶ M} {q : V ⟶ C} (v : IsPullback r q f i)
    {z : S ⟶ V} (hz : BFlat z 0)
    {s : S ⟶ C} (hs : BFlat s 0) (diag : OpenImm (diagonal s))
    (zs : z ≫ q = s) (u : Op (𝟙 C))
    (matchOp : (x.base v).thenAs (flatOp z) zs =
      u.thenAs (flatOp s) (Category.comp_id _))
    {g : B ⟶ palette f Unit} {k : B ⟶ S}
    (sel : (((k ≫ z) ≫ r) ≫ L.mark) = g)
    {w : B ⟶ locus (cap f Unit)}
    (sq : IsPullback w (𝟙 _) (locus.incl _) g) :
    (L.focus x).base sq =
      u.base (IsPullback.id_vert (k ≫ s)) := by
  have : Mono L.mark := L.classifier.closedImm.mono
  have t : IsPullback ((k ≫ z) ≫ r) (𝟙 _) L.mark g :=
    .of_vert_isIso_mono ⟨by rw [sel, Category.id_comp]⟩
  rw [focus_apply, post_base _ _ prop rep sq t (Category.id_comp _), Op.post_id _ (.iso _)]
  exact x.pick_stage L.comm hf L.classifier.diagonal v hz u (.iso _) hs diag
    zs _ matchOp (by rw [← sel, Category.assoc, L.comm, Category.assoc, v.w,
      ← Category.assoc, Category.assoc k z, zs]) _ t

lemma focus_cross
    (hf : BRep f)
    (rep : BRep (locus.incl (cap f Unit))) (prop : BProper L.embark)
    {i : C ⟶ X} {z : S ⟶ M} (hz : BProper z)
    {s : S ⟶ C} (hs : BFlat s 0) (diag : OpenImm (diagonal s))
    (zs : z ≫ f = s ≫ i)
    (u : Op i) (hi : BRep i)
    {g : B ⟶ palette f Unit} {d : D ⟶ B} {k : D ⟶ S}
    (eye : IsPullback (k ≫ s) d i (g ≫ proj f Unit))
    (sel : IsPullback k d (z ≫ L.mark) g)
    {w : V ⟶ locus (cap f Unit)} {b : V ⟶ B}
    (sq : IsPullback w b (locus.incl _) g)
    {j : D ⟶ V} (jd : j ≫ b = d) :
    (L.focus ((u.thenAs (flatOp s) rfl).post z zs)).base sq =
      (u.base eye).post j jd := by
  let x := u.thenAs (flatOp s) rfl
  have rx : BRep (s ≫ i) := hs.rep.comp hi
  have e : (z ≫ L.mark) ≫ proj f Unit = s ≫ i := by
    rw [Category.assoc,L.comm,zs]
  have mo : (x.base IsPullback.of_id_fst).thenAs (flatOp (𝟙 S)) (Category.id_comp _) = x := by
    rw [Op.base_id,flatOp_id,Op.thenAs_unit _ rx]
  have t : IsPullback ((k ≫ 𝟙 S) ≫ 𝟙 S) d (z ≫ L.mark) g := by
    rwa [Category.comp_id,Category.comp_id]
  have cut : (x.pick e).base sel = u.base eye :=
    x.pick_stage e rx L.classifier.diagonal _
      (BSmooth.iso _).flat u hi hs diag (Category.id_comp _) rfl mo rfl eye t
  have vem : (z ≫ L.embark) ≫ locus.incl _ = z ≫ L.mark := by
    rw [Category.assoc,L.embark_incl]
  rw [focus_apply, Op.post_pick _ _ hf L.classifier.diagonal hz zs e rfl,
    Op.post_post _ hz prop rep _ _ vem, post_base _ _ (hz.comp prop) rep sq sel jd, cut]

end OAI.NumberTheory.Langlands.AG.palette.Wrap
