module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Replay.Draft
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Reductions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.LRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Compact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.ForgetAb

/-!
# Compact comparison at all precisions

We assemble the natural UCT short exact sequence of towers from
the integral side. The first arrow is a pro-isomorphism.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P3.Replay

open BSD.Common Opposite
open BirchSwinnertonDyer.BSD.P3.Raw (FRep)

variable {K : Type} [Field K] [NumberField K] [Places K] {S : Finset Nat.Primes}
    {D : Type*} [Category* D]
    {p : Nat.Primes}


namespace Torsion
abbrev piece (M : Modules ℤ_[p]) (n : ℕ) : Modules ℤ_[p] :=
  ModuleCat.of _ (FGP.tors p n M)


variable {M N : Modules ℤ_[p]}

lemma zero {n : ℕ} (x : piece M n) : (p : ℤ_[p]) ^ n • x.1 = 0 :=
  (Submodule.mem_torsionBy_iff ..).mp x.prop

def step {n m : ℕ} (h : m ≤ n) : piece M n ⟶ piece M m :=
  ModuleCat.ofHom (((p : ℤ_[p]) ^ (n-m) • (FGP.tors p n M).subtype).codRestrict _ <| fun x ↦
    (Submodule.mem_torsionBy_iff ..).mpr <| by
      change (p : ℤ_[p]) ^ m • (p : ℤ_[p]) ^ (n-m) • x.1 = 0
      rw [smul_smul, ← pow_add, Nat.add_sub_of_le h]
      exact zero x)

def obj (M : Modules ℤ_[p]) : ℕᵒᵖ ⥤ Modules ℤ_[p] where
  obj n := piece M n.unop
  map f := step (leOfHom f.unop)
  map_id n := ModuleCat.hom_ext <| LinearMap.ext <| fun x ↦ Subtype.ext <| by
    change (p : ℤ_[p]) ^ (n.unop - n.unop) • x.1 = x.1
    rw [Nat.sub_self, pow_zero, one_smul]
  map_comp {n m l} f g := ModuleCat.hom_ext <| LinearMap.ext <| fun x ↦ Subtype.ext <| by
    have := leOfHom f.unop
    have := leOfHom g.unop
    change (p : ℤ_[p]) ^ (n.unop - l.unop) • x.1 =
      (p : ℤ_[p]) ^ (m.unop - l.unop) • (p : ℤ_[p]) ^ (n.unop - m.unop) • x.1
    rw [smul_smul, ← pow_add]
    congr 2
    omega


def atLevel (f : M ⟶ N) (n : ℕ) : piece M n ⟶ piece N n :=
  ModuleCat.ofHom ((f.hom.comp (FGP.tors p n M).subtype).codRestrict _ <| fun x ↦
    (Submodule.mem_torsionBy_iff ..).mpr <| by
      change (p : ℤ_[p]) ^ n • f.hom x.1 = 0
      rw [← f.hom.map_smul, zero, map_zero])

def map (f : M ⟶ N) : obj M ⟶ obj N where
  app n := atLevel f n.unop
  naturality _ _ _ := ModuleCat.hom_ext <| LinearMap.ext <| fun _ ↦
    Subtype.ext <| f.hom.map_smul _ _

end Torsion

/-- Tower of p^n torsion with transitions multiplying by p. -/
def torsTower (p : Nat.Primes) : Modules ℤ_[p] ⥤ ℕᵒᵖ ⥤ Modules ℤ_[p] where
  obj := Torsion.obj
  map := Torsion.map
  map_id _ := rfl
  map_comp _ _ := rfl

/-! Work generally with short exact sequences of towers
whose first arrow is a pro-isomorphism. -/

section
variable {J : Type*} [Category* J]

abbrev Systems (J D : Type*) [Category* J] [Category* D] :=
  J ⥤ ℕᵒᵖ ⥤ D

variable [Abelian D] {X Y Z : Systems J D}

structure GoodSequence (f : X ⟶ Y) (g : Y ⟶ Z) : Prop where
  ses (j n) : IsSES ((f.app j).app n) ((g.app j).app n)
  pro (j) : (f.app j).IsProIso


namespace GoodSequence
variable {f : X ⟶ Y} {g : Y ⟶ Z} (h : GoodSequence f g)

include h in
lemma send {E : Type*} [Category* E] [Abelian E] (W : D ⥤ E)
    [W.Additive] [PreservesFiniteLimits W] [PreservesFiniteColimits W] :
    GoodSequence ((post J (post ℕᵒᵖ W)).map f) ((post J (post ℕᵒᵖ W)).map g) where
  ses j n := (h.ses j n).map W
  pro j := (h.pro j).whiskerRight W

include h in
lemma switch {Y' : Systems J D} (e : Y ≅ Y') :
    GoodSequence (f ≫ e.hom) (e.inv ≫ g) where
  ses j n := (h.ses j n).of_iso (.refl _) ((e.app j).app n) (.refl _)
    (Category.id_comp _) (by rw [Iso.refl_hom, Category.comp_id]; exact Iso.hom_inv_id_assoc ..)
  pro j := (h.pro j).comp (NatTrans.IsProIso.of_isIso (e.hom.app j))

end GoodSequence

attribute [local instance] Pro.hasCofilteredLimits₀

variable (D) in
def proObjects : (ℕᵒᵖ ⥤ D) ⥤ Pro D := post ℕᵒᵖ Pro.const ⋙ lim

/-- Thus a natural isomorphism of pro-objects. -/
lemma GoodSequence.pro_iso {f : X ⟶ Y} {g : Y ⟶ Z} (h : GoodSequence f g) :
    IsIso (Functor.whiskerRight f (proObjects D)) := by
  have (j : J) : IsIso ((Functor.whiskerRight f (proObjects D)).app j) :=
    (h.pro j).isIso_pro
  exact NatIso.isIso_of_isIso_app _

end


section
variable {J : Type*} [Category* J]
  (A : J ⥤ CochainComplex (Modules ℤ_[p]) ℤ)
  (U : Systems J (CochainComplex (Modules ℤ_[p]) ℤ))

/-- Natural tower of reductions. -/
structure Reduced where
  r (j) : Reductions (A.obj j) (U.obj j)
  nat {j k} (f : j ⟶ k) (n) :
    (r j).red n ≫ (U.map f).app (op n) = A.map f ≫ (r k).red n

variable {A U}

namespace Reduced
variable (v : Reduced A U) (i : ℤ)

def incl : A ⋙ homologyFunctor _ _ i ⋙ modPowTower p ⟶
    U ⋙ post ℕᵒᵖ (homologyFunctor _ _ i) where
  app j := (v.r j).compare i
  naturality j k f := ((v.r j).naturality i (v.r k) _ _ (v.nat f)).symm

def torsAt (j : J) :
    U.obj j ⋙ homologyFunctor _ _ i ⟶
      (torsTower p).obj ((A.obj j).homology (i+1)) where
  app n := ModuleCat.ofHom (((v.r j).isRed n.unop).proj i)
  naturality n m a := ModuleCat.hom_ext <| LinearMap.ext <| fun x ↦
    Subtype.ext <| ((v.r j).isRed n.unop).proj_desc i ((v.r j).isRed m.unop)
      (leOfHom a.unop) _ ((v.r j).comm a) x


def proj : U ⋙ post ℕᵒᵖ (homologyFunctor _ _ i) ⟶
    A ⋙ homologyFunctor _ _ (i+1) ⋙ torsTower p where
  app := v.torsAt i
  naturality j k f := NatTrans.ext <| funext fun n ↦
    ModuleCat.hom_ext <| LinearMap.ext <| fun x ↦ Subtype.ext <|
      ((v.r j).isRed n.unop).proj_natural i ((v.r k).isRed n.unop)
        _ _ (v.nat f n.unop).symm x

lemma good (h : ∀ j, Module.Finite ℤ_[p] ((A.obj j).homology (i+1))) :
    GoodSequence (v.incl i) (v.proj i) where
  ses j n :=
    let g := (v.r j).isRed n.unop
    .of_module (g.incl_injective i) (g.exact i) (g.proj_surjective i)
  pro j := (v.r j).proIso i

end Reduced
end


variable (K S p) in
abbrev Lattices := LRep p (GalS K S)

variable (r : Ref K)

namespace Precision

variable (S p)

/-- Compact on the lattice. -/
def whole : Lattices K S p ⥤ CochainComplex (Modules ℤ_[p]) ℤ :=
  LRep.forget _ _ ⋙ CRep.compactFunctor _ _ r

/-- Compact on reductions. -/
def tower : Systems (Lattices K S p) (CochainComplex (Modules ℤ_[p]) ℤ) :=
  LRep.modTower _ _ ⋙ post ℕᵒᵖ (CRep.compactFunctor _ _ r)

variable {S p}

def ofFun (F : CRep ℤ_[p] (GalS K S) ⥤ CochainComplex (Modules ℤ_[p]) ℤ)
    (red : ∀ (M : Lattices K S p) (n), IsReduction n (F.map (M.obj.toModPow n))) :
    Reduced (LRep.forget _ _ ⋙ F) (LRep.modTower _ _ ⋙ post ℕᵒᵖ F) where
  r M := {
    red n := F.map (M.obj.toModPow n)
    isRed n := red M n
    comm a := (F.map_comp _ _).symm.trans
      (congrArg F.map (M.obj.toModPow_desc (leOfHom a.unop)))
  }
  nat f n := (F.map_comp _ _).symm.trans
    ((congrArg F.map (CRep.toModPow_natural f.hom n)).trans (F.map_comp _ _))

variable (S p)

def base : Reduced (whole S p r) (tower S p r) :=
  ofFun (CRep.compactFunctor _ _ r) (fun M ↦ M.obj.compact_reduction r)

lemma good (hp : p ∈ S) (i : ℤ) :
    GoodSequence ((base S p r).incl i) ((base S p r).proj i) :=
  (base S p r).good i (fun M ↦ M.obj.fg_Hc r hp _)



variable {S p}

section
variable {A J : Type*} [Category* A] [Category* J]

def restrict (P : ObjectProperty A) (X : Systems J A)
    (h : ∀ j n, P ((X.obj j).obj n)) :
    Systems J P.FullSubcategory where
  obj j := P.lift (X.obj j) (h j)
  map f := {
    app n := ⟨(X.map f).app n⟩
    naturality _ _ a := P.hom_ext ((X.map f).naturality a)
  }
  map_id j := NatTrans.ext (funext fun n ↦ P.hom_ext (NatTrans.congr_app (X.map_id j) n))
  map_comp f g := NatTrans.ext (funext fun n ↦ P.hom_ext (NatTrans.congr_app (X.map_comp f g) n))

/-- Whiskering on systems. -/
def attach (X : Systems J A) : (A ⥤ D) ⥤ Systems J D where
  obj F := X ⋙ post ℕᵒᵖ F
  map u := {
    app j := Functor.whiskerLeft (X.obj j) u
    naturality _ _ f := NatTrans.ext <| funext fun n ↦ u.naturality ((X.map f).app n)
  }

lemma attach_iso (X : Systems J A) {F F' : A ⥤ D} (u : F ⟶ F')
    (h : ∀ j n, IsIso (u.app ((X.obj j).obj n))) :
    IsIso ((attach X).map u) := by
  have (j : J) : IsIso (((attach X).map u).app j) := by
    have (n : ℕᵒᵖ) : IsIso ((((attach X).map u).app j).app n) := h j n
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

end


variable (K S p) in
/-- Label each precision as finite coefficient. -/
def labels : Systems (Lattices K S p) (FRep (GalS K S)) :=
  restrict _ (LRep.modTower _ _ ⋙ post ℕᵒᵖ CRep.abFunctor) (fun M n ↦
    show Finite (M.obj.modPow n.unop) ∧ DiscreteTopology (M.obj.modPow n.unop)
    from ⟨inferInstance, inferInstance⟩)

lemma adm (hp : p ∈ S) (M : Lattices K S p) (n : ℕᵒᵖ) :
    Admissible S (((labels K S p).obj M).obj n).obj := by
  change Admissible S (M.obj.modPow n.unop)
  exact KilledBy.admissible ModPow.nsmul_eq_zero ((SupportedOn.prime hp).pow _)

variable (S p)

/-- Section compact Hᵢ result on reductions, given that functor. -/
def observe (H : FRep (GalS K S) ⥤ D) : Systems (Lattices K S p) D :=
  (attach (labels K S p)).obj H

variable {S} (i : ℤ)

def abIso :
    CRep.HcFunctor ℤ_[p] S r i ⋙ forgetAb ℤ_[p] ≅
      CRep.abFunctor ⋙ CRep.HcFunctor ℤ S r i :=
  (NatIso.ofComponents (fun M ↦ M.HcAb r i) (fun f ↦ CRep.HcAb_naturality r f i)).symm


variable (W : Modules ℤ ⥤ D)

variable (S) in
/-- Wired compact cohomology functor on finite coefficients. -/
def source : FRep (GalS K S) ⥤ D :=
  FRep.incl _ ⋙ CRep.HcFunctor ℤ S r i ⋙ W

section
variable {J A A' B C E : Type*} [Category* J] [Category* A] [Category* A']
  [Category* B] [Category* C] [Category* E]

def connect (X : Systems J A) (g : A ⥤ A') (P : ObjectProperty A')
    (h : ∀ j n, P (((X ⋙ post ℕᵒᵖ g).obj j).obj n))
    (F : A ⥤ B) (G : B ⥤ C) (H : A' ⥤ E)
    (V : C ⥤ E) (e : (F ⋙ G) ⋙ V ≅ g ⋙ H) (W : E ⥤ D) :
    ((X ⋙ post ℕᵒᵖ F) ⋙ post ℕᵒᵖ G) ⋙ post ℕᵒᵖ (V ⋙ W) ≅
      (attach (restrict P (X ⋙ post ℕᵒᵖ g) h)).obj (P.ι ⋙ H ⋙ W) :=
  (attach X).mapIso (Functor.isoWhiskerRight e W)

end

variable (S) in
/-- Integral model reduces to `source`. -/
def toSource :
    (tower S p r ⋙ post ℕᵒᵖ (homologyFunctor _ _ i)) ⋙ post ℕᵒᵖ (through ℤ_[p] W) ≅
      observe S p (source S r i W) :=
  connect (LRep.modTower _ _) CRep.abFunctor (BSD.P3.Raw.finiteRep _)
    (fun M n ↦ (((labels K S p).obj M).obj n).property)
    (CRep.compactFunctor _ _ r) (homologyFunctor _ _ i)
    (CRep.HcFunctor ℤ S r i) (forgetAb ℤ_[p]) (abIso p r i) W

variable {r i W} {H : FRep (GalS K S) ⥤ D}

/-- From a comparison map α on finite coefficients. -/
def bridge (α : source S r i W ⟶ H) :
    (tower S p r ⋙ post ℕᵒᵖ (homologyFunctor _ _ i)) ⋙ post ℕᵒᵖ (through ℤ_[p] W) ⟶
      observe S p H :=
  (toSource S p r i W).hom ≫ (attach (labels K S p)).map α

private lemma iso_before {C : Type*} [Category* C] {X Y Z : C}
    (e : X ≅ Y) (a : Y ⟶ Z) (h : IsIso a) : IsIso (e.hom ≫ a) := by infer_instance

lemma bridge_iso (hp : p ∈ S) (α : source S r i W ⟶ H)
    (h : ∀ N, Admissible S N.obj → IsIso (α.app N)) :
    IsIso (bridge p α) := by
  have := attach_iso (labels K S p) α (fun M n ↦ h _ (adm hp M n))
  exact iso_before (toSource S p r i W) ((attach (labels K S p)).map α) this

end Precision
end BSD.P3.Replay

end OAI.NumberTheory.BirchSwinnertonDyer
