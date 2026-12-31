module

public import OAI.NumberTheory.Langlands.AG.EO.Profile
public import OAI.NumberTheory.Langlands.AG.EO.Descent
public import OAI.NumberTheory.Langlands.AG.GD.Vertical

/-!
# Focusing a profile (test) on a support
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace EO

open Space locus
variable {k : Type} [Field k]
variable {X Y Z : Space k}
variable {G : GD X} {H : GD Y} {I : GD Z}
variable {S T U : Space k}

namespace Profile

variable {P : Profile G S} {Q : Profile G T} {R : Profile G U}

lemma Over.trans {f : S ⟶ T} {g : T ⟶ U} (o : P.Over Q f) (r : Q.Over R g) :
    P.Over R (f ≫ g) := by
  obtain ⟨v,e,⟨a⟩⟩ := o
  obtain ⟨w,d,⟨b⟩⟩ := r
  exact ⟨v ≫ w, by rw [Category.assoc,d,← Category.assoc,e,Category.assoc],
    ⟨a.vertical (b.pre (GD.pairMap e))⟩⟩

def base (P : Profile G S) (f : T ⟶ S) : Profile G T where
  U := pb f P.cover
  cover := pb.fst ..
  surj := zarFst f P.surj
  f := pb.snd .. ≫ P.f
  map := (GD.pairMap (pb.condition f P.cover).symm).trans P.map

lemma over_base (P : Profile G S) (f : T ⟶ S) : (P.base f).Over P f :=
  ⟨pb.snd .., (pb.condition f P.cover).symm, ⟨.ofEq rfl rfl⟩⟩

lemma over_base_iff {f : T ⟶ S} {g : U ⟶ T} :
    R.Over (P.base f) g ↔ R.Over P (g ≫ f) := by
  refine ⟨fun o => o.trans (P.over_base f), ?_⟩
  rintro ⟨v,e,⟨a⟩⟩
  exact ⟨pb.lift (R.cover ≫ g) v e.symm,rfl,⟨a⟩⟩

lemma Cut.base {s s'} (e : P.Cut s s') (f : T ⟶ S) :
    (P.base f).Cut s (ptMap f ⁻¹' s') := by
  ext x
  change ptMap f (ptMap (pb.fst f P.cover) x) ∈ s' ↔
    ptMap (pb.snd f P.cover ≫ P.f) x ∈ s
  erw [← ptMap_comp, pb.condition, ptMap_comp, ptMap_comp]
  exact e.iff _

lemma over_restrict_iff {i : Y ⟶ X} {P : Profile (G.restrict i) S}
    {Q : Profile (G.restrict i) T} {f : S ⟶ T} :
    (P.post (G.restrictMap i)).Over (Q.post (G.restrictMap i)) f ↔ P.Over Q f := by
  refine ⟨?_, fun o => o.post _⟩
  rintro ⟨v,e,⟨a⟩⟩
  refine ⟨v,e,⟨GD.Transform.intoRestriction ?_⟩⟩
  exact a

variable {s t : Set X.Pt} {s' t' : Set S.Pt}

/-- Focus a test on its support locus. -/
def focus (P : Profile G S) (e : P.Cut t t') :
    Profile (G.restrict (incl t)) (locus t') where
  U := _
  cover := (P.base (incl t')).cover
  surj := (P.base (incl t')).surj
  f := locus.lift (P.base (incl t')).f fun x =>
    ((e.base (incl t')).iff x).mp (mem _)
  map := (P.base (incl t')).map.lift _ rfl

lemma focus_post (P : Profile G S) (e : P.Cut t t') :
    (P.focus e).post (G.restrictMap (incl t)) = P.base (incl t') := rfl

lemma over_focus_iff (e : P.Cut t t') {R : Profile (G.restrict (incl t)) T}
    {f : T ⟶ locus t'} :
    R.Over (P.focus e) f ↔ (R.post (G.restrictMap (incl t))).Over P (f ≫ incl t') := by
  rw [← over_restrict_iff,focus_post,over_base_iff]

lemma Over.focus {f : S ⟶ T} (o : P.Over Q f) (e : P.Cut t t') {t''}
    (e' : Q.Cut t t'') (h : ptMap f ⁻¹' t'' = t') :
    (P.focus e).Over (Q.focus e') (change_map f h) := by
  rw [over_focus_iff, focus_post, (change f h).w]
  exact (P.over_base (incl t')).trans o

lemma Cut.focus (e : P.Cut t t') (u : P.Cut s s') :
    (P.focus e).Cut (ptMap (incl t) ⁻¹' s) (ptMap (incl t') ⁻¹' s') := by
  ext x
  change _ ↔ ptMap (incl t) (ptMap (P.focus e).f x) ∈ s
  rw [← ptMap_comp]
  exact (u.base (incl t')).iff x

end Profile

lemma identity_over {f : X ⟶ Y} (m : GD.Map G H f) :
    ((identity G).post m).Over (identity H) f := by
  refine ⟨f,rfl,⟨.ofEq rfl (hom_ext ?_)⟩⟩
  intro _ x
  exact m.map_id _

lemma identity_focus (G : GD X) (s : Set X.Pt) :
    (identity (G.restrict (incl s))).Over ((identity G).focus (identity_cut G s)) (𝟙 _) :=
  (Profile.over_focus_iff _).mpr (identity_over _)

/-- Induced map on the full subgroupoids over corresponding loci. -/
def subMap {f : X ⟶ Y} (m : GD.Map G H f) {s t} (e : ptMap f ⁻¹' t = s) :
    GD.Map (G.restrict (incl s)) (H.restrict (incl t)) (change_map f e) :=
  ((G.restrictMap (incl s)).trans m).lift _ (change f e).w

lemma Profile.post_focus (P : Profile G S) {s s'} (h : P.Cut s s') {f : X ⟶ Y}
    (m : GD.Map G H f) {t} (e : ptMap f ⁻¹' t = s) :
    (P.focus h).post (subMap m e) = (P.post m).focus (h.post m e) := rfl

end EO
end OAI.NumberTheory.Langlands.AG

