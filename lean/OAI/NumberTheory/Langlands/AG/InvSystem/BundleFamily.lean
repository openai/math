module

public import OAI.NumberTheory.Langlands.AG.AffineLimitAPI

/-!
# Families of functors on bundles

Pictured as cocones for the system of categories of bundles.
-/

@[expose] public noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.InvSystem

variable {k : Type} [CommRing k] {ι : Type} [Preorder ι]
  {s : InvSystem k ι} {L : Space k} {π : ∀ i, L ⟶ s.obj i}
  {i j m : ι} {C : Type*} [Category* C]

abbrev vb (s : InvSystem k ι) (a : i ≤ j) := Bund.pull (s.map a)

def vbJoin (s : InvSystem k ι) (a : i ≤ j) (b : j ≤ m) (M : Bund (s.obj i)) :
    (s.vb b).obj ((s.vb a).obj M) ≅ (s.vb (a.trans b)).obj M :=
  eqToIso (congrArg (fun f => (Bund.pull f).obj M) (s.map_trans a b))

/-- Compatible family of functors: comparison isomorphisms with the usual
naturality and transitivity (the identity condition then follows). -/
structure BundleFamily (s : InvSystem k ι) (C : Type*) [Category* C] where
  F (i : ι) : Bund (s.obj i) ⥤ C
  step {i j : ι} (a : i ≤ j) (M) : (F i).obj M ≅ (F j).obj ((s.vb a).obj M)
  natural {i j : ι} (a : i ≤ j) {M N} (x : M ⟶ N) :
    (step a M).hom ≫ (F j).map ((s.vb a).map x) = (F i).map x ≫ (step a N).hom
  trans {i j m : ι} (a : i ≤ j) (b : j ≤ m) (M) :
    (step a M).hom ≫ (step b _).hom =
      (step (a.trans b) M).hom ≫ (F m).map (s.vbJoin a b M).inv

namespace BundleFamily

attribute [reassoc] natural trans

/-- Compatibility condition on a family of natural transformations. -/
def Squares (U V : BundleFamily s C) (e : ∀ i, U.F i ⟶ V.F i) : Prop :=
  ∀ {i j} (a : i ≤ j) (M), (U.step a M).hom ≫ (e j).app _ =
    (e i).app M ≫ (V.step a M).hom

end BundleFamily

namespace IsAffineLimit

set_option backward.isDefEq.respectTransparency.types false in
/-- The cone of projections. -/
def pullFamily (h : s.IsAffineLimit π) : BundleFamily s (Bund L) where
  F i := Bund.pull (π i)
  step a M := eqToIso (congrArg (fun f => (Bund.pull f).obj M) (h.comm a).symm)
  natural a _ _ x := (eqToHom_naturality (fun f => (Bund.pull f).map x) (h.comm a).symm).symm
  trans _ _ _ := by simp only [vbJoin, eqToIso, eqToHom_map, eqToHom_trans]

/-- Restrict a functor on bundles over the limit to a compatible family. -/
def legs (h : s.IsAffineLimit π) (G : Bund L ⥤ C) : BundleFamily s C where
  F i := h.pullFamily.F i ⋙ G
  step a M := G.mapIso (h.pullFamily.step a M)
  natural a _ _ x := by
    have e := congrArg G.map (h.pullFamily.natural a x)
    simp only [Functor.map_comp] at e
    exact e
  trans a b M := by
    have e := congrArg G.map (h.pullFamily.trans a b M)
    simp only [Functor.map_comp] at e
    exact e

/-- Universal property: essential surjectivity and full faithfulness. -/
structure Universal (h : s.IsAffineLimit π) (C : Type*) [Category* C] : Prop where
  essential (U : BundleFamily s C) :
    ∃ (G : Bund L ⥤ C) (e : ∀ i, U.F i ≅ (h.legs G).F i),
      U.Squares (h.legs G) (fun i => (e i).hom)
  unique {G H : Bund L ⥤ C} (e : ∀ i, (h.legs G).F i ⟶ (h.legs H).F i)
    (he : (h.legs G).Squares (h.legs H) e) :
    ∃! u : G ⟶ H, ∀ i, Functor.whiskerLeft (h.pullFamily.F i) u = e i

lemma squares (h : s.IsAffineLimit π) {G H : Bund L ⥤ C} (u : G ⟶ H) :
    (h.legs G).Squares (h.legs H) (fun i => Functor.whiskerLeft (h.pullFamily.F i) u) :=
  fun a M => u.naturality (h.pullFamily.step a M).hom

end IsAffineLimit

namespace BundleFamily
variable (U V : BundleFamily s C)

/-- A span representative and its realization. -/
def read (a : i ≤ m) (b : j ≤ m) {M N}
    (x : (s.vb a).obj M ⟶ (s.vb b).obj N) : (U.F i).obj M ⟶ (U.F j).obj N :=
  (U.step a M).hom ≫ (U.F m).map x ≫ (U.step b N).inv

lemma read_id (a : i ≤ m) (M) :
    U.read a a (𝟙 ((s.vb a).obj M)) = 𝟙 _ := by simp [read]

lemma read_comp {l} (a : i ≤ m) (b : j ≤ m) (c : l ≤ m) {M N P}
    (x : (s.vb a).obj M ⟶ (s.vb b).obj N) (y : (s.vb b).obj N ⟶ (s.vb c).obj P) :
    U.read a c (x ≫ y) = U.read a b x ≫ U.read b c y := by
  simp [read]

lemma read_map (a : i ≤ m) {M N} (x : M ⟶ N) :
    U.read a a ((s.vb a).map x) = (U.F i).map x := by simp [read, U.natural_assoc]

lemma read_step (a : i ≤ j) (b : j ≤ m) (M) :
    U.read (a.trans b) b (s.vbJoin a b M).inv = (U.step a M).hom := by
  rw [read, ← Category.assoc, ← U.trans]
  simp

def joined {l} (a : i ≤ m) (b : j ≤ m) (c : m ≤ l) {M N}
    (y : (s.vb c).obj ((s.vb a).obj M) ⟶ (s.vb c).obj ((s.vb b).obj N)) :=
  (s.vbJoin a c M).inv ≫ y ≫ (s.vbJoin b c N).hom

lemma read_joined {l} (a : i ≤ m) (b : j ≤ m) (c : m ≤ l) {M N}
    (y : (s.vb c).obj ((s.vb a).obj M) ⟶ (s.vb c).obj ((s.vb b).obj N)) :
    U.read (a.trans c) (b.trans c) (joined a b c y) =
      (U.step a M).hom ≫ U.read c c y ≫ (U.step b N).inv := by
  rw [← cancel_mono (U.step b N).hom, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  rw [← U.read_step b c N, ← U.read_comp, joined, Category.assoc, Category.assoc,
    Iso.hom_inv_id, Category.comp_id, U.read_comp _ c, U.read_step]

lemma read_advance {l} (a : i ≤ m) (b : j ≤ m) (c : m ≤ l) {M N}
    (x : (s.vb a).obj M ⟶ (s.vb b).obj N) :
    U.read (a.trans c) (b.trans c) (joined a b c ((s.vb c).map x)) = U.read a b x := by
  rw [read_joined, read_map]; rfl

lemma Squares.read {U V : BundleFamily s C} {e : ∀ i, U.F i ⟶ V.F i} (he : U.Squares V e)
    (a : i ≤ m) (b : j ≤ m) {M N} (x : (s.vb a).obj M ⟶ (s.vb b).obj N) :
    U.read a b x ≫ (e j).app _ = (e i).app _ ≫ V.read a b x := by
  simp only [BundleFamily.read]
  rw [← cancel_mono (V.step b N).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← he b, Iso.inv_hom_id_assoc, (e m).naturality, ← Category.assoc, he a, Category.assoc]

end BundleFamily

lemma IsAffineLimit.legs_read (h : s.IsAffineLimit π) (G : Bund L ⥤ C)
    (a : i ≤ m) (b : j ≤ m) {M N} (x : (s.vb a).obj M ⟶ (s.vb b).obj N) :
    (h.legs G).read a b x = G.map (h.pullFamily.read a b x) := by
  simp only [BundleFamily.read, G.map_comp]; rfl

end OAI.NumberTheory.Langlands.AG.InvSystem
