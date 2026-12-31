module

public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.T.TLocal
public import OAI.AlgebraicGeometry.Langlands.Betti.An
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Coeff.Derived
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Concrete
public import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.AlgebraicGeometry.Langlands.Betti.Nest.Sky
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Descent

/-! # Discontinuous complex of analytification cochains -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest

open EtaleTheory CategoryTheory NumberTheory.Langlands.AG Space Topology Function
local notation "Ab" => EtaleTheory.Ab

variable {X Y Z : Over (spec ℂ)} {A B D : Ab} {i j k : ℕ}

/-- Over-object induced by a map. -/
abbrev dom (X : Over (spec ℂ)) {U : Spc} (u : U ⟶ X.left) :=
  Over.mk (u ≫ X.hom)

abbrev inDom (X : Over (spec ℂ)) {U : Spc} (u : U ⟶ X.left) :
    dom X u ⟶ X := Over.homMk u rfl

def tag (x : An X) : etale.Pt X.left := ⟨GeoFld.of ℂ,x.hom⟩

lemma tag_inj : Injective (@tag X) := by
  intro x y e
  apply An.hom_injective
  exact HEq.eq (Site.Pt.mk.inj e).2

lemma tag_map (f : X ⟶ Y) (x) :
    tag (An.map f x) = (tag x).map f.left :=
  congrArg _ (An.hom_map _ _)

lemma tag_fill (f : Y ⟶ X) (x : An X) (q : etale.Pt Y.left)
    (e : tag x = q.map f.left) : ∃ y : An Y, tag y = q := by
  rcases q with ⟨p,a⟩
  obtain ⟨rfl,h⟩ := Site.Pt.mk.inj e
  have e' : a ≫ f.left = x.hom := h.eq.symm
  refine ⟨An.ofHom a (by rw [← Over.w f, ← Category.assoc,e',An.hom_over]),?_⟩
  exact congrArg _ (An.hom_ofHom ..)

@[instance_reducible]
def AT (X : Over (spec ℂ)) (A : Ab) : Coeff X.left where
  val u := T (An (dom X u)) A
  r u v := T.pull A (An.continuous (inDom (dom X u) v))
  laws.r_id _ i x := congrArg (fun z => z.f i x) T.pull_id
  laws.r_r _ _ _ _ _ := T.pull_pull_f _ _ _

/-- Analytification sends étale charts of schemes to local homeomorphisms. -/
class LocalAn : Prop where
  loc {X Y : Over (spec ℂ)} (f : X ⟶ Y) [IsScheme Y.left] (hf : Etale f.left) :
    IsLocalHomeomorph (An.map f)

namespace AT

variable (X)

def coeff (a : A →+ B) : (AT X A).Hom (AT X B) where
  app _ := T.coeff _ a
  natural u f i x :=
    congrArg (fun z => z.f i x) (T.pull_coeff (An.continuous (inDom (dom X u) f)) a)

def pair (p : A →+ B →+ D) : (AT X A).Pair (AT X B) (AT X D) where
  app _ := T.pair _ p
  natural _ _ := T.pull_pair _ p

variable (A) [Concrete] [LocalAn] [IsScheme X.left]

private lemma disc {W : Spc} {u : W ⟶ X.left} (hu : etale.Chart u) (i) :
    (((AT X A).pull u).term i).Discontinuous etale := by
  let Y := dom X u
  refine Sky.discontinuous {
    pt v := An (dom Y v)
    map v f := An.map (inDom (dom Y v) f)
    tag _ := tag
    inj _ := tag_inj
    tag_map _ _ := tag_map _
    fill v q x := tag_fill (inDom Y v) x q
    tail v := T.coord (An (dom Y v)) A i
    peek _ y := T.peek y i
    bij _ := T.peek_bijective
    localPeek v f hv hw z := ?_ }
  have h : IsLocalHomeomorph (An.map (inDom (dom Y v) f)) :=
    .of_comp (g := An.map (inDom X (v ≫ u)))
      (LocalAn.loc (inDom X ((f ≫ v) ≫ u)) (Concrete.et (etale.comp hw hu)))
      (LocalAn.loc (inDom X (v ≫ u)) (Concrete.et (etale.comp hv hu)))
      (An.continuous _)
  exact ⟨AddEquiv.ofBijective _ (T.coord_bijective h z),T.peek_pull _ z⟩

lemma enter_bijective (i) : Bijective ((AT X A).enter etale i) := by
  refine (AT X A).unit_on_basis (fun u => etale.Chart u) (fun _ _ h => h) ?_ (etale.id _) i
  intro U u hu P _ l
  choose M hM using l
  let Q : Family U := ⟨etale.Pt U, fun q => (M q).U, fun q => (M q).u⟩
  have c : Q.Cover etale :=
    ⟨fun q => (M q).chart, fun p x => ⟨⟨p,x⟩, _, (M ⟨p,x⟩).w⟩⟩
  exact ⟨Q,c, Coeff.desc_of_discontinuous _ (disc X A hu) c,
    fun _ _ => etale.comp (c.base _) hu, hM⟩

end AT

end OAI.AlgebraicGeometry.Langlands.Betti.Nest
