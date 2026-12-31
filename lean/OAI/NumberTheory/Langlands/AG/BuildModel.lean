module

public import OAI.NumberTheory.Langlands.AG.Pullback
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.PerfectionScheme
public import OAI.NumberTheory.Langlands.PerfectionPullback

/-!
# Building Chow theory: the models
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG


/-- Perfect field of positive characteristic. -/
class ChowField (k : Type) [Field k] : Prop where
  prime : Fact (ringChar k).Prime
  perfect : PerfectRing k (ringChar k)

lemma chow_char (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] :
    p = ringChar k := by
  let := ZeroCast.charP k p
  exact (ringChar.eq k p).symm

lemma chowField (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p] :
    ChowField k := by
  obtain rfl := chow_char k p
  exact ⟨inferInstance, inferInstance⟩

namespace ChowBuild

open Space

variable {k : Type} [Field k] [ChowField k]

local notation "p" => ringChar k

variable {X Y Z S T U : Space k}

attribute [scoped instance] ChowField.prime ChowField.perfect

/-- Models: we never reference perfection of the target. -/
structure Model (X : Space k) where
  S : Space k
  qp : QP S
  m : S.perfection p ⟶ X
  pe : PerfectEquiv p m

attribute [instance] Model.qp

def Model.self (X : Space k) [QP X] : Model X :=
  ⟨X, inferInstance, _, .proj p X⟩

def Model.perf (X : Space k) [QP X] : Model (X.perfection p) :=
  ⟨X, inferInstance, 𝟙 _, .of_isIso p _⟩

/-- Intended good predicate. -/
def Nice (X : Space k) : Prop :=
  Zariski X ∧ Nonempty (Model X)

lemma Nice.qp (X : Space k) [QP X] : Nice X :=
  ⟨inferInstance, ⟨.self _⟩⟩

lemma Nice.pe [Zariski X] [Zariski Y] {f : X ⟶ Y} (h : PerfectEquiv p f) :
    Nice X ↔ Nice Y := by
  constructor
  · rintro ⟨-,⟨S,_,m,pe⟩⟩
    exact ⟨inferInstance, ⟨S,inferInstance,_,pe.comp h⟩⟩
  · rintro ⟨-,⟨S,_,m,pe⟩⟩
    obtain ⟨g,rfl⟩ := (h.hom (S.perfection p)).2 m
    exact ⟨inferInstance, ⟨S,inferInstance,_,pe.of_comp_right h⟩⟩

lemma Nice.perf (h : Nice X) : Nice (X.perfection p) :=
  letI := h.1
  (pe (.proj p X)).mpr h

variable (k) in
/-- Upstream geometry input. The last two conditions follow from
affine limit preservation; equalization also follows by pulling back
the diagonal. -/
class Refinement : Prop where
  pt : QP (pt k)
  prod (X Y : Space k) [QP X] [QP Y] : QP (X ×ₛ Y)
  pullback {X Y S T : Space k} [QP X] [QP Y] [QP S]
    {f : X ⟶ Y} {u : S ⟶ Y} {v : T ⟶ X} {g : T ⟶ S} : IsPullback v g f u → QP T
  factor {X Y : Space k} [QP X] [QP Y] (f : X.perfection p ⟶ Y) :
    ∃ (Z : Space k) (_ : QP Z) (a : Z ⟶ X) (b : Z ⟶ Y),
      PerfectEquiv p a ∧ a.perfection p ≫ f = perfection.proj p Z ≫ b
  equalize {X Y : Space k} [QP X] [QP Y] {f g : X ⟶ Y} :
    perfection.proj p X ≫ f = perfection.proj p X ≫ g →
    ∃ (Z : Space k) (_ : QP Z) (a : Z ⟶ X), PerfectEquiv p a ∧ a ≫ f = a ≫ g

attribute [scoped instance 50] Refinement.pt Refinement.prod

/-- A roof square. -/
def Roof (M : Model X) (N : Model Y) (f : X ⟶ Y) (a : S ⟶ M.S) (b : S ⟶ N.S) : Prop :=
  PerfectEquiv p a ∧ a.perfection p ≫ M.m ≫ f = b.perfection p ≫ N.m

namespace Roof

variable {M : Model X} {N : Model Y} {O : Model Z}
  {f : X ⟶ Y} {g : Y ⟶ Z} {a : S ⟶ M.S} {b : S ⟶ N.S}

lemma refine {e : T ⟶ S} (r : Roof M N f a b) (he : PerfectEquiv p e) :
    Roof M N f (e ≫ a) (e ≫ b) :=
  ⟨he.comp r.1, by simp only [Hom.perfection_comp, Category.assoc, r.2]⟩

lemma id (M : Model X) : Roof M M (𝟙 X) (𝟙 _) (𝟙 _) :=
  ⟨.of_isIso p _, by rw [Category.comp_id]⟩

lemma comp {c : T ⟶ N.S} {d : T ⟶ O.S} {i : U ⟶ S} {j : U ⟶ T}
    (r : Roof M N f a b) (s : Roof N O g c d) (t : IsPullback i j b c) :
    Roof M O (f ≫ g) (i ≫ a) (j ≫ d) := by
  have e := r.refine (s.1.base t.flip)
  refine ⟨e.1, ?_⟩
  rw [← Category.assoc M.m, ← Category.assoc _ _ g, e.2, t.w]
  simp only [Hom.perfection_comp, Category.assoc, s.2]

lemma pe (r : Roof M N f a b) (hf : PerfectEquiv p f) : PerfectEquiv p b := by
  rw [← PerfectEquiv.perfection_iff]
  apply PerfectEquiv.of_comp_right _ N.pe
  rw [← r.2]
  exact ((PerfectEquiv.perfection_iff ..).mpr r.1).comp (M.pe.comp hf)

lemma exists_roof [Refinement k] [Zariski Y]
    (M : Model X) (N : Model Y) (f : X ⟶ Y) :
    ∃ (S : Space k) (_ : QP S) (a : S ⟶ M.S) (b : S ⟶ N.S), Roof M N f a b := by
  obtain ⟨g,hg⟩ := (N.pe.hom _).2 (M.m ≫ f)
  change g ≫ _ = _ at hg
  obtain ⟨S,_,a,b,ha,h⟩ := Refinement.factor (g ≫ perfection.proj p N.S)
  refine ⟨S,inferInstance,a,b,ha,?_⟩
  rw [← hg, ← Category.assoc]
  congr 1
  exact (PerfectEquiv.proj p N.S).hom_injective _ ((Category.assoc ..).trans h)

lemma joint [Refinement k] [QP S] [QP T] {c : T ⟶ M.S} {d : T ⟶ N.S}
    (r : Roof M N f a b) (s : Roof M N f c d) :
    ∃ (U : Space k) (_ : QP U) (i : U ⟶ S) (j : U ⟶ T),
      PerfectEquiv p i ∧ PerfectEquiv p j ∧ i ≫ a = j ≫ c ∧ i ≫ b = j ≫ d := by
  obtain ⟨U,i,j,t⟩ := obtain_pb a c
  have := Refinement.pullback t
  have hi := s.1.base t.flip
  have hj := r.1.base t
  have e : (i ≫ b).perfection p = (j ≫ d).perfection p :=
    N.pe.hom_injective _ (by
      change _ ≫ _ = _ ≫ _
      rw [← (r.refine hi).2, ← (s.refine hj).2, t.w])
  obtain ⟨V,_,v,hv,h⟩ := Refinement.equalize
    (f := i ≫ b) (g := j ≫ d) (by rw [← Hom.perfection_proj, e]; rfl)
  exact ⟨V,inferInstance,v ≫ i,v ≫ j,hv.comp hi,hv.comp hj,
    by simp only [Category.assoc, t.w], by simp only [Category.assoc, h]⟩

end Roof

/-- Refinement. -/
def Model.refine (M : Model X) [QP S] {a : S ⟶ M.S} (ha : PerfectEquiv p a) : Model X :=
  ⟨S,inferInstance,a.perfection p ≫ M.m,((PerfectEquiv.perfection_iff ..).mpr ha).comp M.pe⟩

def ModelArrow (M : Model X) (N : Model Y) (f : X ⟶ Y) (g : M.S ⟶ N.S) : Prop :=
  M.m ≫ f = g.perfection p ≫ N.m

namespace ModelArrow

variable {M : Model X} {N : Model Y} {O : Model Z}
  {f : X ⟶ Y} {g : Y ⟶ Z} {a : M.S ⟶ N.S} {b : N.S ⟶ O.S}

lemma comp (r : ModelArrow M N f a) (s : ModelArrow N O g b) : ModelArrow M O (f ≫ g) (a ≫ b) := by
  rw [ModelArrow, ← Category.assoc, r, Category.assoc, s, Hom.perfection_comp, Category.assoc]

lemma roof (r : ModelArrow M N f a) : Roof M N f (𝟙 _) a :=
  ⟨.of_isIso p _, by rw [Hom.perfection_id, Category.id_comp]; exact r⟩

lemma pe (r : ModelArrow M N f a) (hf : PerfectEquiv p f) : PerfectEquiv p a :=
  r.roof.pe hf

lemma refine [QP S] {e : S ⟶ M.S} (r : ModelArrow M N f a) (he : PerfectEquiv p e) :
    ModelArrow (M.refine he) N f (e ≫ a) := by
  change (_ ≫ _) ≫ _ = (e ≫ a).perfection p ≫ _
  rw [Category.assoc, r, Hom.perfection_comp, Category.assoc]

lemma self [QP X] [QP Y] (f : X ⟶ Y) : ModelArrow (.self _) (.self _) f f := rfl

lemma exists_lift [Refinement k] [Zariski Y] (h : Nice X) (N : Model Y) (f : X ⟶ Y) :
    ∃ (M : Model X) (a : M.S ⟶ N.S), ModelArrow M N f a := by
  obtain ⟨M⟩ := h.2
  obtain ⟨S,_,e,a,r⟩ := Roof.exists_roof M N f
  exact ⟨M.refine r.1,a,(Category.assoc ..).trans r.2⟩

lemma self_iff [QP Y] {f : X ⟶ Y} {a : M.S ⟶ Y} :
    ModelArrow M (.self _) f a ↔ M.m ≫ f = perfection.proj p _ ≫ a := Iff.rfl

end ModelArrow
end ChowBuild
end OAI.NumberTheory.Langlands.AG
