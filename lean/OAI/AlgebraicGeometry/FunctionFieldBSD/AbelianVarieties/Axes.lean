module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.SecBase
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.RigidSpec
import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Kernel
import OAI.NumberTheory.Transcendence.MixedTate.AV.BaseChange
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.Geo.Point.Section
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

/-!
# Rigidity on a product

Over field k for AGp A, B, D where A abelian variety, B connected,
if a map A × B → D over k vanishes on both axes then it's zero.

Indeed, over any base T→B on which the image lies in a fixed affine
neighborhood U of zero, vanishing on the B axis implies zero
on A × T by constancy of global functions.
Such locus on B is open since A proper. And closed, since
it is also the locus where the image lies in {0}, and projection is open.
-/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open AGp OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

@[expose] public def PeriodRelations.ModularPeriods.Sec.plug {S T : Scheme.{0}} {B D : AGp S}
    (f : Sec D B.alg.π) {t : T ⟶ S} (x : Sec B t) : Sec D t :=
  Sec.pull x.hom x.over f

namespace AGp.Axes

public lemma equal_affine {T X Y Z : Scheme.{0}} (π : X ⟶ T)
    (h : Function.Surjective π.appTop) {a b : Z ⟶ X} (e : a ≫ π = b ≫ π)
    (f : X ⟶ Y) [IsAffine Y] :
    a ≫ f = b ≫ f := by
  apply ext_of_isAffine
  ext y
  obtain ⟨t,ht⟩ := h (f.appTop y)
  change a.appTop (f.appTop y) = b.appTop (f.appTop y)
  rw [← ht]
  exact congrArg (fun g => Scheme.Hom.appTop g t) e

lemma equal_open {T X Y Z : Scheme.{0}} (π : X ⟶ T)
    (h : Function.Surjective π.appTop) {a b : Z ⟶ X} (e : a ≫ π = b ≫ π)
    (f : X ⟶ Y) {U : Y.Opens} (ha : IsAffineOpen U) (hU : ∀ x, f x ∈ U) :
    a ≫ f = b ≫ f := by
  have : IsAffine (U : Scheme) := ha
  have hu : Set.range f ⊆ Set.range U.ι := by rw [U.range_ι]; rintro _ ⟨x,rfl⟩; exact hU x
  rw [← IsOpenImmersion.lift_fac _ _ hu, ← Category.assoc, ← Category.assoc, equal_affine π h e]

variable {k : Type} [Field k] {A B D : AGp (Sp k)}
  (f : Sec D (A.prod B).alg.π)
  (left : ∀ {X : Scheme} {s : X ⟶ Sp k} (y : Sec B s), f.plug (Sec.tup 0 y) = 0)
  (right : ∀ {X : Scheme} {s : X ⟶ Sp k} (x : Sec A s), f.plug (x.tup 0) = 0)
  (hA : A.AbVar)

abbrev fiber (U : Set D.alg.X) : Set B.alg.X :=
  {y | ∀ z, (snd A B).alg.hom z = y → f.hom z ∈ U}

variable {U : D.alg.X.Opens}

include left hA in
lemma zero_aff [RigidTheory] (ha : IsAffineOpen U)
    {T : Scheme} [IsLocallyNoetherian T] {u : T ⟶ Sp k}
    (x : Sec A u) (y : Sec B u) (ry : ∀ z, y.hom z ∈ fiber f U) :
    f.plug (x.tup y) = 0 := by
  let G := A.baseChange u
  let a : Cart u G A := A.cart u
  let c := Sec.cart a (Category.id_comp _)
  let p := (Sec.cart a rfl (Sec.identity G)).tup (Sec.pull G.alg.π rfl y)
  let q := p.hom ≫ f.hom
  have hq (z) : q z ∈ U := by
    apply ry (G.alg.π z) (p.hom z)
    exact congrArg (fun g : G.alg.X ⟶ B.alg.X => g z)
      (congrArg Sec.hom (Sec.map_snd_tup ..))
  have eq (b : Sec G (𝟙 T)) : b.hom ≫ q = (f.plug ((c b).tup y)).hom := by
    have hb : Sec.pull b.hom (show _ = u by rw [← Category.assoc,b.over,Category.id_comp]) p =
        (c b).tup y := by
      dsimp only [p,c]
      rw [Sec.pull_tup, Sec.pull_cart _ b.over, Sec.pull_identity]
      refine congrArg _ (Sec.ext ?_)
      rw [Sec.pull_hom,Sec.pull_hom,← Category.assoc,b.over,Category.id_comp]
    rw [← hb,Sec.plug, Sec.pull_hom, Sec.pull_hom, Category.assoc]
  obtain ⟨x,rfl⟩ := c.surjective x
  rw [← left y, ← map_zero c]
  apply Sec.ext
  rw [← eq, ← eq]
  exact equal_open G.alg.π (RigidTheory.appTop (hA.baseChange u)).surjective
    (x.over.trans (Sec.over _).symm) q ha hq

include left hA in
lemma vanishes [RigidTheory] (ha : IsAffineOpen U)
    {T : Scheme} [IsLocallyNoetherian T] {u : T ⟶ Sp k}
    (p : Sec (A.prod B) u) (rp : ∀ z, (snd A B).alg.hom (p.hom z) ∈ fiber f U) :
    f.plug p = 0 := by
  rw [← Sec.tup_fst_snd p]
  exact zero_aff f left hA ha _ _ rp

lemma fiber_of_test (P : Set B.alg.X)
    (h : ∀ {l : Type} [Field l] {t : Sp l ⟶ Sp k} (p : Sec (A.prod B) t),
      (∀ z, (snd A B).alg.hom (p.hom z) ∈ P) → f.plug p = 0) :
    P ⊆ fiber f (Set.range D.zeroHom.hom) := by
  rintro _ m z rfl
  let x := (A.prod B).alg.X.ptRes z
  let p : Sec (A.prod B) (x.hom ≫ (A.prod B).alg.π) := ⟨x.hom,rfl⟩
  have e (s) : p.hom s = z := by
    calc
      _ = x.support := congrArg p.hom (Subsingleton.elim ..)
      _ = _ := by simp [x]
  rw [← e (default), ← Scheme.Hom.comp_apply]
  have w : p.hom ≫ f.hom = _ := congrArg Sec.hom (h p fun s => by rw [e]; exact m)
  rw [w]
  exact ⟨_,rfl⟩

include right in
lemma origin : Set.range B.zeroHom.hom ⊆ fiber f (Set.range D.zeroHom.hom) := by
  have := closed_zeroHom B
  apply fiber_of_test
  intro l _ t p rp
  let y := Sec.map (snd A B) p
  obtain ⟨g,hg⟩ := IsClosedImmersion.exists_lift_of_reduced y.hom B.zeroHom.hom
    (Set.range_subset_iff.mpr rp)
  have hgt : g = t := by
    have e : B.zeroHom.hom ≫ B.alg.π = 𝟙 _ := B.zeroHom.over
    rw [← y.over, ← hg, Category.assoc,e,Category.comp_id]
  rw [hgt] at hg
  have hy : Sec.map (snd A B) p = 0 := Sec.ext hg.symm
  rw [← Sec.tup_fst_snd p, hy, right]

lemma fiber_eq (P : Set D.alg.X) :
    fiber f P = ((snd A B).alg.hom '' (f.hom ⁻¹' Pᶜ))ᶜ := by
  ext
  simp [fiber]
  grind

open CategoryTheory.Limits

include left right hA in
public lemma rigidity [RigidTheory] [PreconnectedSpace B.alg.X] : f = 0 := by
  obtain ⟨V,ha,v,-⟩ := exists_isAffineOpen_mem_and_subset
    (show D.zeroHom.hom default ∈ (⊤ : D.alg.X.Opens) from trivial)
  have rv : Set.range D.zeroHom.hom ⊆ (V : Set D.alg.X) := by
    rintro _ ⟨z,rfl⟩; rwa [Subsingleton.elim z default]
  have e : fiber f V = fiber f (Set.range D.zeroHom.hom) :=
    Set.Subset.antisymm (fiber_of_test f _ fun p => vanishes f left hA ha p)
      (fun _ h z hz => rv (h z hz))
  have := hA.proper
  have := hA.smooth
  have := closed_zeroHom D
  have : IsProper (snd A B).alg.hom := by
    rw [snd_alg]; exact inferInstanceAs (IsProper (pullback.snd A.alg.π B.alg.π))
  have : Smooth (snd A B).alg.hom := by
    rw [snd_alg]; exact inferInstanceAs (Smooth (pullback.snd A.alg.π B.alg.π))
  have cl : IsClopen (fiber f V) := by
    constructor
    · rw [e,fiber_eq]
      exact ((snd A B).alg.hom.isOpenMap _
        ((D.zeroHom.hom.isClosedEmbedding.isClosed_range.isOpen_compl).preimage f.hom.continuous)).isClosed_compl
    · rw [fiber_eq]
      exact ((snd A B).alg.hom.isClosedMap _
        (V.isOpen.isClosed_compl.preimage f.hom.continuous)).isOpen_compl
  have all := cl.eq_univ (by rw [e]; exact (Set.range_nonempty _).mono (origin f right))
  have := LocallyOfFiniteType.isLocallyNoetherian (A.prod B).alg.π
  have hf := vanishes f left hA ha (Sec.identity _) (by rw [all]; intro; trivial)
  exact (Sec.ext (Category.id_comp _).symm : f = f.plug (Sec.identity _)).trans hf

end AGp.Axes
end OAI.NumberTheory.Transcendence
