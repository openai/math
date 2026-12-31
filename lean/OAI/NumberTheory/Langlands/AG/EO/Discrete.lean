module

public import OAI.NumberTheory.Langlands.AG.EO.Basic
public import OAI.NumberTheory.Langlands.Fpqc
public import OAI.NumberTheory.Langlands.AG.GD.Composition

/-! # Restriction to atlas and the discrete case -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.EO
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {s : Set X.Pt}


def atlas (G : GD X) (s : Set X.Pt) : Test G s where
  space := X
  U := X
  cover := 𝟙 _
  surj _ _ := .of_forall fun _ => ⟨_,rfl⟩
  f := 𝟙 _
  map := (GD.pairToDiscrete _).trans (G.fromDiscrete (𝟙 _))
  locus := s
  cart := rfl

namespace Test

variable [Zariski X] (t : Test (GD.discrete X) s)

omit [Zariski X] in
lemma discrete_edge {A} (x y : t.U A) (h : t.cover.app x = t.cover.app y) :
    t.f.app x = t.f.app y :=
  (t.map.src ⟨(x,y),h⟩).symm.trans (t.map.tgt _)

def desc : t.space ⟶ X := (t.surj.exists_desc t.f t.discrete_edge).choose

lemma cover_desc : t.cover ≫ t.desc = t.f := (t.surj.exists_desc t.f t.discrete_edge).choose_spec

lemma desc_cart : ptMap t.desc ⁻¹' s = t.locus := by
  ext z
  obtain ⟨x,rfl⟩ := t.surj.fpqc.pt z
  rw [Set.mem_preimage,←ptMap_comp,t.cover_desc]
  exact (Set.ext_iff.mp t.cart x).symm

lemma over_desc : t.Over (atlas (GD.discrete X) s) t.desc := by
  refine ⟨t.f,t.cover_desc.symm,⟨.ofEq rfl (hom_ext fun _ x => t.map.src x)⟩⟩

lemma Over.desc {t u : Test (GD.discrete X) s} {f : t.space ⟶ u.space} (h : t.Over u f) :
    f ≫ u.desc = t.desc := by
  obtain ⟨v,e,⟨a⟩⟩ := h
  apply t.surj.hom_ext
  rw [← Category.assoc,←e, Category.assoc,t.cover_desc,u.cover_desc]
  exact hom_ext fun _ x => (a.edge x).tgt.symm.trans (a.edge x).src

end Test

def op [BM (Space k)] [Biv (Space k)] : EO G s →ₗ[ℚ] Op (locus.incl s) :=
  eval (atlas G s)

def change_map (f : X ⟶ Y) {t} (h : ptMap f ⁻¹' t = s) : locus s ⟶ locus t :=
  locus.map f h.symm.subset

lemma change (f : X ⟶ Y) {t} (h : ptMap f ⁻¹' t = s) :
    IsPullback (change_map f h) (locus.incl s) (locus.incl t) f := by
  subst s
  exact (locus.pb f t).flip

variable [BM (Space k)] [Biv (Space k)]

lemma same_base {t : Set Y.Pt} (a : Op (locus.incl t))
    {f f' : X ⟶ Y} {g g' : locus s ⟶ locus t}
    (b : IsPullback g (locus.incl s) (locus.incl t) f)
    (b' : IsPullback g' (locus.incl s) (locus.incl t) f')
    (h : f = f') :
    a.base b = a.base b' := by
  subst f'
  have : g = g' := (cancel_mono (locus.incl t)).mp (b.w.trans b'.w.symm)
  subst g'; rfl

variable [Zariski X]

lemma eval_discrete (t : Test (GD.discrete X) s) (a : EO (GD.discrete X) s) :
    eval t a = (op a).base (change _ t.desc_cart) :=
  (base a t.over_desc _).symm

lemma bijective_op_discrete : Function.Bijective (op (G:=GD.discrete X) (s:=s)) := by
  constructor
  · intro a b e
    exact ext fun t => by rw [eval_discrete,eval_discrete,e]
  · intro a
    refine ⟨mk (fun t => a.base (change _ t.desc_cart)) ?_, ?_⟩
    · intro t u f h _ b
      rw [Op.base_base]
      exact same_base a _ _ h.desc
    · exact (same_base a (change _ (atlas _ s).desc_cart) (.id_horiz _) (atlas _ s).cover_desc).trans
        (Op.base_id a)

lemma degree_discrete (a : EO (GD.discrete X) s) {i} :
    HasDegree a i ↔ (op a).HasDegree i :=
  ⟨fun h => h (atlas ..), fun h t => by rw [eval_discrete]; exact h.base _⟩

omit [Zariski X] in
lemma op_pull {H : GD Y} {t : Set Y.Pt} {f : X ⟶ Y} (m : GD.Map G H f)
    (h : ptMap f ⁻¹' t = s) (a : EO H t) :
    op (pull m h a) = (op a).base (change _ h) := by
  have e : ((atlas G s).post m h).Over (atlas H t) f := by
    refine ⟨f,rfl,⟨.ofEq rfl (hom_ext fun _ x => m.map_id x.val.1)⟩⟩
  exact (base a e (change _ h)).symm

end OAI.NumberTheory.Langlands.AG.EO
