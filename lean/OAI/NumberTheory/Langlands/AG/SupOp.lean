module

public import OAI.NumberTheory.Langlands.AG.Carries
public import OAI.NumberTheory.Langlands.AG.Op.Bind
public import OAI.NumberTheory.Langlands.AG.EO.Discrete

/-!
# Calculus on supported operations
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space locus
variable {k : Type} [Field k]
variable {X Y Z : Space k}
variable [ChowBM k] [Biv (Space k)]

abbrev SupOp (s : Set X.Pt) := Op (incl s)

omit [ChowBM k] [Biv (Space k)] in
lemma locus.identity (s : Set X.Pt) : ptMap (𝟙 X) ⁻¹' s = s := by
  ext x
  rw [Set.mem_preimage,ptMap_id]

namespace SupOp

variable {s t : Set X.Pt} {w : Set (locus t).Pt}
variable {s' t' : Set Y.Pt}

def pull (f : Y ⟶ X) (e : ptMap f ⁻¹' s = s') : SupOp s →ₗ[ℚ] SupOp s' :=
  Op.baseₗ (EO.change f e)

lemma pull_eq (f : Y ⟶ X) (e : ptMap f ⁻¹' s = s') {b}
    (sq : IsPullback b (incl s') (incl s) f) (x) : pull f e x = x.base sq :=
  EO.same_base x _ _ rfl

lemma pull_id (x : SupOp s) : pull (𝟙 X) (locus.identity s) x = x :=
  (pull_eq (𝟙 X) (locus.identity s) (.id_horiz _) x).trans (Op.base_id x)

lemma pull_pull (f : Y ⟶ X) (g : Z ⟶ Y) {s''}
    (e : ptMap f ⁻¹' s = s') (e' : ptMap g ⁻¹' s' = s'')
    (e'' : ptMap (g ≫ f) ⁻¹' s = s'') (x) :
    pull g e' (pull f e x) = pull (g ≫ f) e'' x :=
  (Op.base_base x (EO.change f e) (EO.change g e')).trans
    (pull_eq _ e'' _ x).symm

def enlarge (h : s ⊆ t) : SupOp s →ₗ[ℚ] SupOp t :=
  Op.postₗ (sub h) (sub_incl h)

/-- Feed one supported operation into a second supported operation on its support. -/
def bind (h : w ⊆ ptMap (incl t) ⁻¹' s) :
    SupOp t →ₗ[ℚ] SupOp w →ₗ[ℚ] SupOp s :=
  (Op.thenAsₗ rfl).compr₂ (Op.postₗ _ (map_incl (t := s) (incl t) h))


lemma bind_apply (h : w ⊆ ptMap (incl t) ⁻¹' s) (x) (y) :
    bind h x y = (x.thenOp y).post _ (map_incl (t := s) (incl t) h) := rfl

variable [BMLaws (Space k)] [CycleAPI k]

private lemma pull_post (hs : IsClosed s) {i : Z ⟶ X} {Z' : Space k} {i' : Z' ⟶ Y}
    (hi : BProper i) {b : Z ⟶ locus s} (e : b ≫ incl s = i)
    (f : Y ⟶ X) (hs' : ptMap f ⁻¹' s = s') {g : Z' ⟶ Z} (sq : IsPullback g i' i f)
    {b' : Z' ⟶ locus s'} (e' : b' ≫ incl s' = i')
    (x : Op i) :
    pull f hs' (x.post b e) = (x.base sq).post b' e' := by
  subst i i'
  have c := Carries.of_closed hs
  have hb : BProper b := hi.of_comp c.rep
  refine x.post_base hb c.rep (EO.change f hs') ?_ rfl sq
  apply IsPullback.of_bot sq
  · rw [← cancel_mono (incl s), Category.assoc, Category.assoc,
      (EO.change f hs').w, sq.w, Category.assoc]
  · exact EO.change f hs'

lemma pull_enlarge (hs : IsClosed s) (ht : IsClosed t) (h : s ⊆ t) (f : Y ⟶ X)
    (es : ptMap f ⁻¹' s = s') (et : ptMap f ⁻¹' t = t') (h' : s' ⊆ t')
    (x) :
    pull f et (enlarge h x) = enlarge h' (pull f es x) :=
  pull_post ht (Carries.of_closed hs).proper (sub_incl h) f et
    (EO.change f es) (sub_incl h') x

lemma pull_bind (hs : IsClosed s) (ht : IsClosed t) (hw : IsClosed w)
    (h : w ⊆ ptMap (incl t) ⁻¹' s) (f : Y ⟶ X)
    (es : ptMap f ⁻¹' s = s') (et : ptMap f ⁻¹' t = t') {w'}
    (ew : ptMap (EO.change_map f et) ⁻¹' w = w') (h' : w' ⊆ ptMap (incl t') ⁻¹' s')
    (x) (y) :
    pull f es (bind h x y) = bind h' (pull f et x) (pull _ ew y) := by
  have st := EO.change f et
  have sw := EO.change _ ew
  have ct := Carries.of_closed ht
  have cw := Carries.of_closed hw
  rw [bind_apply, bind_apply, pull_post hs (cw.proper.comp ct.proper) _ f es (sw.paste_vert st)
    (map_incl (t := s') (incl t') h'), Op.thenAs_base _ _ ct.rep cw.rep st sw rfl]
  rfl

end SupOp
end OAI.NumberTheory.Langlands.AG

