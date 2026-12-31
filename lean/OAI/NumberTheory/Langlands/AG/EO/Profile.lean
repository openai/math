module

public import OAI.NumberTheory.Langlands.AG.SupOp
public import OAI.NumberTheory.Langlands.AG.GD.Stable
public import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback
public import OAI.NumberTheory.Langlands.AG.SchemeFpqc

/-!
# EO tests independently of support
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

/-- Stable closed support. -/
structure Support (G : GD X) (s : Set X.Pt) : Prop where
  closed : IsClosed s
  stable : G.Stable s

lemma Support.univ (G : GD X) : Support G Set.univ := ⟨isClosed_univ,G.stable_univ⟩

lemma Support.preimage {s : Set X.Pt} (h : Support G s) {f : Y ⟶ X} (m : GD.Map H G f) :
    Support H (ptMap f ⁻¹' s) :=
  ⟨h.closed.preimage (continuous_ptMap f), h.stable.preimage m⟩

lemma Support.pull {s : Set X.Pt} (h : Support G s) {f : Y ⟶ X} (m : GD.Map H G f) {s'}
    (e : ptMap f ⁻¹' s = s') : Support H s' :=
  e ▸ h.preimage m

structure Profile (G : GD X) (S : Space k) where
  U : Space k
  cover : U ⟶ S
  surj : ZarSurj cover
  f : U ⟶ X
  map : GD.Map (GD.pair cover) G f

namespace Profile

open Langlands

variable (P : Profile G S)

def Over (Q : Profile G T) (g : S ⟶ T) :=
  ∃ (v : P.U ⟶ Q.U) (e : v ≫ Q.cover = P.cover ≫ g),
    Nonempty (GD.Transform P.map ((GD.pairMap e).trans Q.map))

lemma refl : P.Over P (𝟙 S) := ⟨𝟙 _,rfl,⟨.ofEq rfl rfl⟩⟩

def post {f : X ⟶ Y} (m : GD.Map G H f) : Profile H S :=
  ⟨P.U,P.cover,P.surj,P.f ≫ f,P.map.trans m⟩

lemma over_post {f g : X ⟶ Y} {m : GD.Map G H f} {n : GD.Map G H g} (a : GD.Transform m n) :
    (P.post m).Over (P.post n) (𝟙 S) := ⟨𝟙 _,rfl,⟨a.pre P.map⟩⟩

def Cut (s : Set X.Pt) (s' : Set S.Pt) : Prop :=
  ptMap P.cover ⁻¹' s' = ptMap P.f ⁻¹' s

def loc (s : Set X.Pt) := ptMap P.cover '' (ptMap P.f ⁻¹' s)

variable {s t : Set X.Pt} {s' t' : Set S.Pt}

lemma cut (hs : G.Stable s) : P.Cut s (P.loc s) := by
  ext x
  refine ⟨?_, fun hx => ⟨x,hx,rfl⟩⟩
  rintro ⟨y, hy, e⟩
  obtain ⟨a,rfl,rfl⟩ := (pb.isPullback ..).exists_pt y x e
  exact (hs.preimage P.map a).mp hy

variable {P} {Q : Profile G T} {g : S ⟶ T}

lemma Over.post (o : P.Over Q g) {f : X ⟶ Y} (m : GD.Map G H f) :
    (P.post m).Over (Q.post m) g := by
  obtain ⟨v,e,⟨a⟩⟩ := o
  exact ⟨v,e,⟨a.post m⟩⟩

lemma Cut.iff (h : P.Cut s s') (x) : ptMap P.cover x ∈ s' ↔ ptMap P.f x ∈ s :=
  Set.ext_iff.mp h x

lemma Cut.mono (h : P.Cut s s') (k : P.Cut t t') (e : s ⊆ t) : s' ⊆ t' := by
  intro x hx
  obtain ⟨x,rfl⟩ := P.surj.fpqc.pt x
  exact (k.iff x).mpr (e ((h.iff x).mp hx))

lemma Cut.unique (h : P.Cut s s') (k : P.Cut s t') : s' = t' :=
  (h.mono k le_rfl).antisymm (k.mono h le_rfl)

lemma Cut.closed (h : P.Cut s s') (hs : IsClosed s) : IsClosed s' :=
  P.surj.fpqc.quotient_pt.isClosed_preimage.mp
    (h ▸ hs.preimage (continuous_ptMap P.f))

lemma Cut.post (h : P.Cut s s') {f : X ⟶ Y} (m : GD.Map G H f) {t}
    (e : ptMap f ⁻¹' t = s) : (P.post m).Cut t s' := by
  subst s
  ext x
  change ptMap P.cover x ∈ s' ↔ ptMap (P.f ≫ f) x ∈ t
  erw [ptMap_comp]
  exact h.iff x

lemma Over.cut (o : P.Over Q g) (hs : G.Stable s) {t}
    (h : P.Cut s s') (k : Q.Cut s t) : ptMap g ⁻¹' t = s' := by
  obtain ⟨v,e,⟨a⟩⟩ := o
  have src : a.obj ≫ G.src = P.f := hom_ext fun _ x => (a.edge x).src
  have tgt : a.obj ≫ G.tgt = v ≫ Q.f := hom_ext fun _ x => (a.edge x).tgt
  ext x
  obtain ⟨x,rfl⟩ := P.surj.fpqc.pt x
  rw [h.iff x, Set.mem_preimage, ← ptMap_comp, ← e, ptMap_comp, k.iff,
    ← ptMap_comp]
  specialize hs (ptMap a.obj x)
  rw [← ptMap_comp, ← ptMap_comp, src, tgt] at hs
  exact hs.symm


def test (h : P.Cut s s') : Test G s :=
  ⟨S,P.U,P.cover,P.surj,P.f,P.map,s',h⟩

variable [ChowBM k] [Biv (Space k)]

def act (P : Profile G S) (h : P.Cut s s') : EO G s →ₗ[ℚ] SupOp s' := eval (test h)

lemma Over.act (o : P.Over Q g) (h : P.Cut s s') {t} (k : Q.Cut s t)
    (e : ptMap g ⁻¹' t = s') (x) :
    SupOp.pull g e (Q.act k x) = P.act h x :=
  base x (t := test h) (u := test k) o _

lemma Over.eq {Q : Profile G S} (o : P.Over Q (𝟙 _)) (h : P.Cut s s')
    (k : Q.Cut s s') (x) : P.act h x = Q.act k x :=
  (o.act h k (locus.identity _) x).symm.trans (SupOp.pull_id _)

lemma act_pull (h : P.Cut s s') {f : X ⟶ Y} (m : GD.Map G H f) {t}
    (e : ptMap f ⁻¹' t = s) (x) :
    P.act h (pull m e x) = (P.post m).act (h.post m e) x := rfl

end Profile

variable {s : Set X.Pt}

def Test.profile (t : Test G s) : Profile G t.space := ⟨_,_,t.surj,_,t.map⟩

lemma Test.cut (t : Test G s) : t.profile.Cut s t.locus := t.cart

def identity (G : GD X) : Profile G X := (atlas G Set.univ).profile

lemma identity_cut (G : GD X) (s) : (identity G).Cut s s := rfl

variable [ChowBM k] [Biv (Space k)]

lemma act_identity (x : EO G s) :
    (identity G).act (identity_cut G s) x = op x := rfl

lemma Test.act (t : Test G s) (x) : t.profile.act t.cut x = eval t x := rfl

lemma ext' {x y : EO G s} (h : ∀ {S} (P : Profile G S) {t} (e : P.Cut s t),
    P.act e x = P.act e y) : x = y :=
  ext fun u => h _ u.cut

end EO
end OAI.NumberTheory.Langlands.AG

