module

public import OAI.NumberTheory.Langlands.AG.Gr.Basic
public import OAI.NumberTheory.Langlands.AG.Space.Sheafify
public import OAI.NumberTheory.Langlands.AG.ZarEquiv

/-! # Extending groups and actions via Zariski equivalences -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Gr
open Space

variable {k : Type} [CommRing k] {G H : Space k} [Gr G]
variable {A : CommAlgCat.{0} k}

namespace Extend

variable [Zariski H] {f : G ⟶ H} (hf : ZarEquiv f)

/-- Product. -/
def mult : H ×ₛ H ⟶ H :=
  (hf.prod hf).desc ((Ac.regular G).mor ≫ f)

@[simp] lemma mult_app (a b : G A) :
    (mult hf).app (f.app a, f.app b) = f.app (a*b) :=
  (hf.prod hf).desc_app _ (a,b)

/-- Inverse. -/
def inversion : H ⟶ H :=
  hf.desc ((⟨fun x => x⁻¹, fun _ _ => (base_inv ..).symm⟩ : G ⟶ G) ≫ f)

@[simp] lemma inversion_app (a : G A) :
    (inversion hf).app (f.app a) = f.app a⁻¹ :=
  hf.desc_app _ a

lemma map_mult {B} (φ : A ⟶ B) (a b : H A) :
    H.map φ ((mult hf).app (a,b)) = (mult hf).app (H.map φ a, H.map φ b) :=
  ((mult hf).naturality φ _).symm

omit [Zariski H] in
lemma map_one {B} (φ : A ⟶ B) : H.map φ (f.app 1) = f.app 1 := by
  rw [← f.naturality, base_one]

/-- The extended group. -/
@[instance_reducible]
def group : Group (H A) where
  mul a b := (mult hf).app (a,b)
  one := f.app 1
  inv a := (inversion hf).app a
  one_mul a := by
    change (mult hf).app (f.app 1, a) = a
    refine LocEq.eq (ZLocal.mono (hf.surj a) ?_)
    rintro _ φ ⟨x,e⟩
    rw [map_mult, map_one, ← e, mult_app, one_mul]
  mul_one a := by
    change (mult hf).app (a, f.app 1) = a
    refine LocEq.eq (ZLocal.mono (hf.surj a) ?_)
    rintro _ φ ⟨x,e⟩
    rw [map_mult, map_one, ← e, mult_app, mul_one]
  inv_mul_cancel a := by
    change (mult hf).app ((inversion hf).app a, a) = f.app 1
    refine LocEq.eq (ZLocal.mono (hf.surj a) ?_)
    rintro _ φ ⟨x,e⟩
    rw [map_mult, map_one, ← Hom.naturality, ← e, inversion_app, mult_app, inv_mul_cancel]
  mul_assoc a b c := by
    change (mult hf).app ((mult hf).app (a,b),c) = (mult hf).app (a,(mult hf).app (b,c))
    refine LocEq.eq (((ZLocal.and (hf.surj a) (hf.surj b)).and (hf.surj c)).mono ?_)
    rintro _ φ ⟨⟨⟨x,hx⟩, ⟨y,hy⟩⟩, ⟨z,hz⟩⟩
    simp only [map_mult, ← hx, ← hy, ← hz, mult_app, mul_assoc]

end Extend

/-- Group structure extends across a Zariski equivalence into a sheaf. -/
@[instance_reducible] def extend [Zariski H] {f : G ⟶ H} (hf : ZarEquiv f) : Gr H where
  group _ := Extend.group hf
  base_mul := Extend.map_mult hf

lemma extend_isHom [Zariski H] {f : G ⟶ H} (hf : ZarEquiv f) :
    letI := extend hf
    IsHom f := by
  let := extend hf
  exact ⟨fun a b ↦ (Extend.mult_app hf a b).symm⟩

instance : Gr G.sheafify :=
  extend G.zarEquiv_toSheafify

lemma isHom_toSheafify : IsHom G.toSheafify :=
  extend_isHom G.zarEquiv_toSheafify

lemma isHom_of_zarSurj [Gr H] {K : Space k} [Gr K] [ZariskiSep K]
    {f : G ⟶ H} {g : H ⟶ K} (hf : ZarSurj f) (ff : IsHom f) (h : IsHom (f ≫ g)) :
    IsHom g := by
  constructor
  intro A x y
  refine LocEq.eq ((ZLocal.and (hf x) (hf y)).mono ?_)
  rintro B φ ⟨⟨x',hx⟩, ⟨y',hy⟩⟩
  rw [base_mul, ← g.naturality, ← g.naturality, ← g.naturality, base_mul,
    ← hx, ← hy, ← ff.mul]
  exact h.mul _ _

namespace Ac

variable {X Y : Space k} [Gr H] [Zariski Y]
variable (a : Ac G X) {f : G ⟶ H} {g : X ⟶ Y}
variable (hf : ZarEquiv f) (ff : IsHom f) (hg : ZarEquiv g)

/-- Extended action morphism. -/
def extendMor : H ×ₛ Y ⟶ Y :=
  (hf.prod hg).desc (a.mor ≫ g)

omit [Gr H] in
lemma extendMor_app (u : G A) (x : X A) :
    (a.extendMor hf hg).app (f.app u, g.app x) = g.app (a.act u x) :=
  (hf.prod hg).desc_app _ (u,x)

omit [Gr H] in
lemma extendMor_map {B} (φ : A ⟶ B) (u : H A) (y : Y A) :
    Y.map φ ((a.extendMor hf hg).app (u,y)) =
      (a.extendMor hf hg).app (H.map φ u, Y.map φ y) :=
  ((a.extendMor hf hg).naturality φ _).symm

include ff in
/-- Extend an action across Zariski equivalences. -/
def extend : Ac H Y where
  act u y := (a.extendMor hf hg).app (u,y)
  one_act y := by
    refine LocEq.eq (ZLocal.mono (hg.surj y) ?_)
    rintro _ φ ⟨x,hx⟩
    rw [extendMor_map, base_one, ← hx, ← ff.one, extendMor_app, one_act]
  mul_act u v y := by
    refine LocEq.eq (((ZLocal.and (hf.surj u) (hf.surj v)).and (hg.surj y)).mono ?_)
    rintro _ φ ⟨⟨⟨s,hs⟩, ⟨t,ht⟩⟩, ⟨x,hx⟩⟩
    simp only [extendMor_map, base_mul, ← hs, ← ht, ← hx, ← ff.mul, extendMor_app, a.mul_act]
  natural := a.extendMor_map hf hg

lemma act_extend (u : G A) (x : X A) :
    (a.extend hf ff hg).act (f.app u) (g.app x) = g.app (a.act u x) :=
  a.extendMor_app hf hg u x

end Ac
end OAI.NumberTheory.Langlands.AG.Gr
