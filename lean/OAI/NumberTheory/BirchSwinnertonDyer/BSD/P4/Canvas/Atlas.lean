module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Canvas.Door
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Global.System
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Env.Roof

import OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.UnderH


@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open scoped BSD.P4.Rect.BottomWeight

namespace BSD.P4.Canvas

open SharedCat Rect Env

universe r
attribute [local instance] Abelian.hasFiniteBiproducts

variable {p : Cfg} {M : Type} [Finite M] {s t : Set ℝ}
  {R S : Type r} [Ring R] [Ring S]
  {C : Type*} [Category.{max 1 r} C] [Abelian C]

local notation "↑ₕ" F:max => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
local notation "κ" => fixer

private lemma tunnel_ht
    {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
    (F : A ⥤ B) [F.Additive]
    {X Y Z : CochainComplex A ℤ} {f : X ⟶ Y} {g : X ⟶ Z} {t : Y ⟶ Z}
    {P Q R : CochainComplex B ℤ}
    (x : P ⟶ (↑ₕF).obj X)
    (y : (↑ₕF).obj Y ⟶ Q) (z : (↑ₕF).obj Z ⟶ R)
    (u : Q ⟶ R) (h : (↑ₕF).map t ≫ z = y ≫ u) (k : Homotopy (f ≫ t) g) :
    Nonempty (Homotopy ((x ≫ (↑ₕF).map f ≫ y) ≫ u) (x ≫ (↑ₕF).map g ≫ z)) := by
  rw [Category.assoc, Category.assoc, ← h, ← Category.assoc ((↑ₕF).map f),
    ← Functor.map_comp]
  exact ⟨((F.mapHomotopy k).compRight z).compLeft x⟩

namespace Signature
universe u v
variable {E : Type u} [Category.{v} E] [Preadditive E] [HasFiniteBiproducts E]
    {σ : ExactData E} {X : Canvas p M s σ} {K L : CochainComplex E ℤ}
    {D : Type*} [Category.{max u v} D] [Abelian D]

lemma ht (a : X.Signature K) (b : X.Signature L)
    (t : K ⟶ L)
    (k : Nonempty (Homotopy (a.sign ≫ (κ).map ((↑ₕ(inc σ)).map t)) b.sign))
    (W : Wash σ D) :
    Nonempty (Homotopy (a.dispatch W ≫ (κ).map ((↑ₕW.functor).map t)) (b.dispatch W)) :=
  tunnel_ht W.tunnel.pip (inv (X.leave W))
    (W.tunnel.putChain (W.unitK K)) (W.tunnel.putChain (W.unitK L)) _
    (W.tunnel.putChain_square _ _ ((↑ₕ(inc σ)).map t) _ ((W.unit.mapHomologicalComplex _).naturality t)) k.some

end Signature

namespace Door.Key
variable {X : Door p M s R} (a b : X.Key)

lemma exists_compatible :
    ∃ e : HomotopyEquiv a.K b.K,
      Nonempty (Homotopy (a.sigla.sign ≫
        (κ).map ((↑ₕ(Env.free _)).map ((↑ₕ(MatP.free R)).map e.hom))) b.sigla.sign) := by
  exact roof (K := a.K) (L := b.K) (MatP.free R) X.panel.native.pp
    a.sigla.sign b.sigla.sign a.below b.below
    a.sigla.quasi b.sigla.quasi

noncomputable def transfer : HomotopyEquiv a.K b.K := (exists_compatible a b).choose

private lemma post_ht
    {A B : Type*} [Category* A] [Category* B] [Preadditive B]
    (F : A ⥤ CochainComplex B ℤ) {X Y X' Y' : A}
    {P : CochainComplex B ℤ} {f : P ⟶ F.obj X} {g : P ⟶ F.obj Y}
    (t : X ⟶ Y) (t' : X' ⟶ Y') (x : X ⟶ X') (y : Y ⟶ Y')
    (h : t ≫ y = x ≫ t') (k : Nonempty (Homotopy (f ≫ F.map t) g)) :
    Nonempty (Homotopy ((f ≫ F.map x) ≫ F.map t') (g ≫ F.map y)) := by
  rw [Category.assoc, ← F.map_comp, ← h, F.map_comp, ← Category.assoc]
  exact ⟨k.some.compRight _⟩

theorem transfer_unlock (N : RObj R C) :
    Nonempty (Homotopy (a.unlock N ≫ (κ).map ((↑ₕN.eval).map (a.transfer b).hom))
      (b.unlock N)) := by
  let W := Wash.free N.evalP
  have k := a.sigla.ht b.sigla ((↑ₕ(MatP.free R)).map (a.transfer b).hom)
    (exists_compatible a b).choose_spec W
  let e := (freeK N).hom
  exact post_ht κ ((↑ₕW.functor).map ((↑ₕ(MatP.free R)).map (a.transfer b).hom))
    ((↑ₕN.eval).map (a.transfer b).hom) (e.app a.K) (e.app b.K) (e.naturality (a.transfer b).hom) k

end Door.Key

open P3.Global

variable {I : Type}

structure Atlas (p : Cfg) (M : Type) (ν : Block I → Set ℝ) (σ : Supports I R) where
  door (A : Block I) : Door p M (ν A) (σ.R A.s)
  hinge {A B : Block I} (h : A.s ⊆ B.s) : (door A).Hinge (door B) (σ.incl h)

namespace Atlas

variable {ν : Block I → Set ℝ} {σ : Supports I R}
    (T : Atlas p M ν σ)

abbrev bigKey {A B : Block I} (h : A.s ⊆ B.s) : (T.door B).Key :=
  (T.hinge h).prolong (T.door A).key

abbrev left (A B : Block I) : (T.door (A.union B)).Key :=
  T.bigKey (A := A) Set.subset_union_left

abbrev right (A B : Block I) : (T.door (A.union B)).Key :=
  T.bigKey (A := B) Set.subset_union_right

variable [Nontrivial R]

@[instance_reducible]
def system : System σ where
  K A := (T.door A).key.K
  below A j h := Mat.isZero_iff.mp ((T.door A).key.below j h)
  trans A B _ := (T.left A B).transfer (T.right A B)

variable {A B : Block I}

abbrev office (A : Block I) (N : RObj (σ.R A.s) C) :=
  (T.door A).enter N

def receipt (A : Block I) (N : RObj (σ.R A.s) C) :
    (T.office A N).chain ⟶ (κ).obj ((T.system.eval A).obj N) :=
  (T.door A).key.unlock N

instance (A : Block I) (N : RObj (σ.R A.s) C) : QuasiIso (T.receipt A N) :=
  inferInstanceAs (QuasiIso ((T.door A).key.unlock N))

def slide {N N' : RObj (σ.R A.s) C} (f : N ⟶ N') :
    (T.office A N).chain ⟶ (T.office A N').chain :=
  Paint.map _ _ ((T.door A).panel.ink.whisker (RObj.evalPMap f)) (Set.Subset.refl _)

lemma receipt_nat {N N' : RObj (σ.R A.s) C} (f : N ⟶ N') :
    T.slide f ≫ T.receipt A N' =
      T.receipt A N ≫ (κ).map ((T.system.eval A).map f) :=
  (T.door A).key.unlock_nat f

def incline (h : A.s ⊆ B.s) (N : RObj (σ.R B.s) C) :
    (T.office B N).chain ⟶ (T.office A (σ.res N h)).chain :=
  (T.hinge h).entryMap N

instance (h : A.s ⊆ B.s) (N : RObj (σ.R B.s) C) : QuasiIso (T.incline h N) :=
  inferInstanceAs (QuasiIso ((T.hinge h).entryMap N))

lemma incline_receipt (h : A.s ⊆ B.s) (N : RObj (σ.R B.s) C) :
    T.incline h N ≫ T.receipt A _ = (T.bigKey h).unlock N :=
  ((T.hinge h).unlock_prolong _ N).symm

variable (A B)

private lemma carry_ht {D : Type*} [Category* D] [Preadditive D]
    {X Y Z : CochainComplex D ℤ} {f f' : X ⟶ Y} {g g' : X ⟶ Z} {k : Y ⟶ Z}
    (hf : f = f') (hg : g = g') (h : Nonempty (Homotopy (f' ≫ k) g')) :
    Nonempty (Homotopy (f ≫ k) g) := hf.symm ▸ hg.symm ▸ h

/-- The matrix transfer compares the two receipts over the joint door. -/
lemma transfer_receipt (h : Disjoint A.s B.s) (N : RObj (σ.R (A.s ∪ B.s)) C) :
    Nonempty (Homotopy
      ((T.incline (B := A.union B) Set.subset_union_left N ≫ T.receipt A _) ≫
        (κ).map (T.system.transfer A B h N).hom)
      (T.incline (B := A.union B) Set.subset_union_right N ≫ T.receipt B _)) :=
  carry_ht (T.incline_receipt (A := A) (B := A.union B) Set.subset_union_left N)
    (T.incline_receipt (A := B) (B := A.union B) Set.subset_union_right N)
    ((T.left A B).transfer_unlock (T.right A B) N)

end Atlas

/-! ## Passage to cohomology -/

section
variable {D : Type*} [Category* D] [Abelian D]
    {K L : CochainComplex D ℤ}
    {X Y Z : CochainComplex (PIP D) ℤ}

open _root_.CochainComplex CochainComplex _root_.HomologicalComplex HomologicalComplex

omit [Finite M] in
/-- Map induced on cohomology with constant target. -/
@[no_expose]
noncomputable def assess (f : X ⟶ (κ).obj K) (n : ℤ) :
    X.homology n ⟶ PIP.const.obj (K.homology n) :=
  underH PIP.const (X := K) f n

lemma assess_iso (f : X ⟶ (κ).obj K) (n : ℤ) (h : QuasiIsoAt f n) :
    IsIso (assess f n) := by
  have : IsIso (homologyMap f n) := by infer_instance
  exact inferInstanceAs (IsIso (homologyMap f n ≫ (K.mapHomologyIso PIP.const n).hom))

lemma assess_square (f : X ⟶ (κ).obj K) (g : Y ⟶ (κ).obj L)
    (a : X ⟶ Y) (b : K ⟶ L)
    (h : a ≫ g = f ≫ (κ).map b) (n : ℤ) :
    homologyMap a n ≫ assess g n =
      assess f n ≫ PIP.const.map (homologyMap b n) :=
  underH_square PIP.const f g a b h n

lemma assess_span (f : X ⟶ (κ).obj K) (g : Y ⟶ (κ).obj L)
    (x : Z ⟶ X) (y : Z ⟶ Y) (b : K ⟶ L)
    (h : Homotopy ((x ≫ f) ≫ (κ).map b) (y ≫ g)) (n : ℤ) :
    homologyMap x n ≫ assess f n ≫ PIP.const.map (homologyMap b n) =
      homologyMap y n ≫ assess g n := by
  unfold assess
  erw [← Category.assoc, underH_pre, underH_post, underH_pre]
  exact congrArg (· ≫ (L.mapHomologyIso PIP.const n).hom) (h.homologyMap_eq n)

end

namespace Atlas
open _root_.HomologicalComplex HomologicalComplex
variable {ν : Block I → Set ℝ} {σ : Supports I R} [Nontrivial R] (T : Atlas p M ν σ)
    {A B : Block I}

def report (A : Block I) (N : RObj (σ.R A.s) C) (n : ℤ) :
    (T.office A N).chain.homology n ⟶ PIP.const.obj ((T.system.H A n).obj N) :=
  assess (T.receipt A N) n

instance (A : Block I) (N : RObj (σ.R A.s) C) (n : ℤ) : IsIso (T.report A N n) :=
  assess_iso (T.receipt A N) n inferInstance

lemma report_nat {N N' : RObj (σ.R A.s) C} (f : N ⟶ N') (n : ℤ) :
    homologyMap (T.slide f) n ≫ T.report A N' n =
      T.report A N n ≫ PIP.const.map ((T.system.H A n).map f) :=
  assess_square _ _ _ ((T.system.eval A).map f) (T.receipt_nat f) n

lemma report_transfer (h : Disjoint A.s B.s) (N : RObj (σ.R (A.s ∪ B.s)) C) (n : ℤ) :
    homologyMap (T.incline (B := A.union B) Set.subset_union_left N) n ≫ T.report A _ n ≫
        PIP.const.map (T.system.transferH A B h n N).hom =
      homologyMap (T.incline (B := A.union B) Set.subset_union_right N) n ≫ T.report B _ n :=
  assess_span (T.receipt A _) (T.receipt B _) _ _
    (T.system.transfer A B h N).hom (T.transfer_receipt A B h N).some n

end Atlas
end BSD.P4.Canvas

end OAI.NumberTheory.BirchSwinnertonDyer
