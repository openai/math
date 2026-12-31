module

public import OAI.NumberTheory.Langlands.AG.Grass.Lift
public import OAI.NumberTheory.Langlands.AG.Grass.Pullback
public import OAI.NumberTheory.Langlands.AG.BundTensor

/-!
# Segre map

Use the second projectivization over the first as our fiber product;
this way the projections commute definitionally.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory QC

variable {k : Type} [CommRing k] {X Y : Space k}

lemma QC.Surjective.tensorHom {M N M' N' : QC X} {f : M ⟶ M'} {g : N ⟶ N'}
    (hf : Surjective f) (hg : Surjective g) :
    Surjective (tensorHom f g) :=
  fun _ x => TensorProduct.map_surjective (g := f.appL x) (g' := g.appL x) (hf x) (hg x)

namespace Grass

variable (M N : QC X)

/-- Fiber product of projectivizations. -/
abbrev Pair := ProjB ((QC.pull (π M 1)).obj N)

namespace Pair

abbrev fst : Pair M N ⟶ ProjB M := Grass.π _ 1
abbrev snd : Pair M N ⟶ ProjB N := pullback (π M 1) N 1

lemma isPullback :
    IsPullback (fst M N) (snd M N) (π M 1) (π N 1) :=
  (Grass.isPullback ..).flip

abbrev π : Pair M N ⟶ X := fst M N ≫ Grass.π M 1

/-- External tensor product of twisting bundles. -/
abbrev O11 : QC (Pair M N) :=
  ((QC.pull (fst M N)).obj (Q M 1)).tensor ((QC.pull (snd M N)).obj (Q N 1))

lemma isLine : (O11 M N).IsLine :=
  ((hasRank_Q ..).pull _).tensor ((hasRank_Q ..).pull _)

/-- Segre coordinates. -/
def q : (QC.pull (π M N)).obj (M.tensor N) ⟶ O11 M N :=
  tensorHom ((QC.pull (fst M N)).map (Grass.q M 1)) ((QC.pull (snd M N)).map (Grass.q N 1))

lemma surjective_q : Surjective (q M N) :=
  ((Grass.surjective_q M 1).pull (fst M N)).tensorHom
    ((Grass.surjective_q N 1).pull (snd M N))

end Pair

/-- Segre map. -/
def segre : Pair M N ⟶ ProjB (M.tensor N) :=
  lift (Pair.π M N) _ (Pair.isLine M N) _ (Pair.surjective_q M N)

lemma segre_π : segre M N ≫ π (M.tensor N) 1 = Pair.π M N := rfl

def segreIso : (QC.pull (segre M N)).obj (Q (M.tensor N) 1) ≅ Pair.O11 M N :=
  liftIso ..

lemma segreIso_hom :
    (QC.pull (segre M N)).map (q (M.tensor N) 1) ≫ (segreIso M N).hom = Pair.q M N :=
  liftIso_hom ..

section

variable (a : Y ⟶ X) {L K : QC Y} (hL : L.IsLine) (hK : K.IsLine)
    (p : (QC.pull a).obj M ⟶ L) (hp : Surjective p)
    (p' : (QC.pull a).obj N ⟶ K) (hp' : Surjective p')

def Pair.lift (hp : Surjective p) (hp' : Surjective p') : Y ⟶ Pair M N :=
  Grass.lift (Grass.lift a _ hL p hp) _ hK p' hp'

@[reassoc (attr := simp)] lemma Pair.lift_fst :
    Pair.lift M N a hL hK p p' hp hp' ≫ Pair.fst M N = Grass.lift a _ hL p hp := rfl

@[reassoc (attr := simp)] lemma Pair.lift_snd :
    Pair.lift M N a hL hK p p' hp hp' ≫ Pair.snd M N = Grass.lift a _ hK p' hp' := rfl

lemma lift_segre :
    Pair.lift M N a hL hK p p' hp hp' ≫ segre M N =
      lift a (M.tensor N) (r := 1) (hL.tensor hK) _ (hp.tensorHom hp') := by
  let b := lift a _ hL p hp
  let c := lift a _ hK p' hp'
  let f := (QC.pull b).map (q M 1)
  let g := (QC.pull c).map (q N 1)
  let e := liftIso a _ hL p hp
  let e' := liftIso a _ hK p' hp'
  exact lift_iso a (M.tensor N) (r := 1)
    (((hasRank_Q M 1).pull b).tensor ((hasRank_Q N 1).pull c))
    (tensorHom f g)
    (((surjective_q M 1).pull b).tensorHom ((surjective_q N 1).pull c))
    _ _ _ (tensorIso e e') ((tensorHom_comp f g e.hom e'.hom).symm.trans
      (congrArg₂ tensorHom (liftIso_hom ..) (liftIso_hom ..)))

end
end Grass
end OAI.NumberTheory.Langlands.AG
