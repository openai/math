module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Limit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Red.Red
public import OAI.NumberTheory.BirchSwinnertonDyer.Gears
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactSES
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal

/-!
# Integral assembly

* `Fold.ambient_fold`: Suppose given recurrence complexes with localization,
  indexed over precision, and compatible comparisons at finite precision.
  Then we get the integral comparison (with point formulas).
* `Fold.node`: Single-node version.
* `Point.natural`: generic square lemma, thus all the naturality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P4.Reverb
open Common Strict

open Opposite Plumb

variable {p : Nat.Primes} {A : Type*} [Category* A] [Abelian A] [HasCountableLimits A]
variable {W : ModuleCat.{0} ℤ ⥤ A} [W.Additive]

variable {H G : Type} [Group H] [Group G] [TopologicalSpace H] [TopologicalSpace G]

section
variable {D : Type*} [Category* D] [Abelian D] {y : A ⥤ D} [y.Additive]
  {M M' : CRep ℤ_[p] H} [IsModuleTopology ℤ_[p] M] [IsModuleTopology ℤ_[p] M']
  {ι : H →ₜ* G}
  {Y Y' : ℕᵒᵖ ⥤ CochainComplex A ℤ} {t : Cone Y} {t' : Cone Y'}

lemma vector_comp {R : Type} [CommRing R] {X Z : ModuleCat.{0} R}
    (x : X) (f : X ⟶ Z) : vector x ≫ f = vector (f x) := by
  refine ModuleCat.hom_ext (LinearMap.ext_ring ?_)
  change f (vector x (1:R)) = vector _ (1:R)
  rw [vector_one, vector_one]

lemma redAmb_comp {i : ℕ} (z : (M.ambient ι).X i) (f : M ⟶ M') (n : ℕ) :
    redAmb M ι z n ≫ ((f.modPow n).ab.ambient ι).f i =
      redAmb M' ι ((f.ambient ι).f i z) n := by
  refine cyc_ext ?_
  erw [ConcreteCategory.comp_apply, redAmb_one, redAmb_one]
  exact Subtype.ext (ContinuousMap.ext fun x => CRep.map_modPow_mk f n _)

lemma Point.natural [y.Faithful] {u : Spread p W}
    {b b' e e'} (h : Point (y := y) u M ι t b e) (h' : Point (y := y) u M' ι t' b' e')
    (ht : IsLimit t') (f : M ⟶ M') (d : t.pt ⟶ t'.pt)
    (g : ∀ n, Y.obj (op n) ⟶ Y'.obj (op n))
    (hd : ∀ n, d ≫ t'.π.app (op n) = t.π.app (op n) ≫ g n)
    (he : ∀ n, ((W ⋙ y).mapHomologicalComplex _).map ((f.modPow n).ab.ambient ι) ≫ e' n =
      e n ≫ (y.mapHomologicalComplex _).map (g n)) :
    (u.U.mapHomologicalComplex _).map (f.ambient ι) ≫ b' = b ≫ d := by
  apply ht.hom_ext
  rintro ⟨n⟩
  rw [Category.assoc b, hd, ← Category.assoc b]
  apply Common.Nonneg.hom_ext (fun hi => u.U.map_isZero (CRep.ambient_isZero_neg hi))
  intro i
  rw [comp_f, comp_f, comp_f, comp_f, Functor.mapHomologicalComplex_map_f]
  apply u.ext; intro z
  rw [← cancel_epi u.root.hom, Category.assoc, ← u.U.map_comp_assoc, vector_comp]
  let z' := (f.ambient ι).f i z
  apply y.map_injective
  calc
    _ = y.map ((u.root.hom ≫ u.U.map (vector z') ≫ b'.f i) ≫ (t'.π.app (op n)).f i)
        := by rw [Category.assoc, Category.assoc]
    _ = y.map ((u.root.hom ≫ u.U.map (vector z) ≫ b.f i) ≫ (t.π.app (op n)).f i) ≫
        y.map ((g n).f i) := by
          rw [h' z' n, h z n, ← redAmb_comp, Functor.map_comp, Category.assoc,
            Category.assoc, Category.assoc]
          congr 2
          exact congr_hom (he n) _
    _ = _ := by rw [← y.map_comp]; simp only [Category.assoc]

lemma Point.apply_functor {u : Spread p W} {b e} (h : Point (y := 𝟭 A) u M ι t b e)
    {g} (hg : ∀ n, (y.mapHomologicalComplex _).map (e n) = g n) :
    Point (y := y) u M ι t b g := by
  intro i z n
  have w := h z n
  simp only [Functor.id_map, Functor.comp_map] at w
  erw [← hg n, w, y.map_comp, y.map_comp]
  rfl

end

namespace Fold

section

variable (W) (M : CRep ℤ_[p] H) [IsModuleTopology ℤ_[p] M] (ι : H →ₜ* G)

abbrev source :=
  M.modTower ⋙ CRep.abFunctor ⋙ CRep.ambientFunctor ℤ ι ⋙ W.mapHomologicalComplex _

variable [PreservesFiniteLimits W]

abbrev stages := Red.stages (M.modTower ⋙ CRep.ambientFunctor _ ι) W

abbrev release : stages W M ι ⟶ source W M ι where
  app _ := (W.mapHomologicalComplex _).map (liftAb _ ι)
  naturality _ _ t :=
    ((W.mapHomologicalComplex _).map_comp ..).symm.trans <|
    (congrArg _ (liftAb_nat ι (M.modTower.map t))).trans <|
    ((W.mapHomologicalComplex _).map_comp ..)

variable {W M ι}
variable [Module.Finite ℤ_[p] M] [Module.IsTorsionFree ℤ_[p] M]
variable [IsTopologicalGroup H] [IsTopologicalGroup G] [CompactSpace H] [CompactSpace G]
  [T2Space G] [TotallyDisconnectedSpace G] [SecondCountableTopology G]
variable (u : Spread p W) (hi : Function.Injective ι)

abbrev echo := Red.cone u (ambientReductions M ι hi)

variable {Y : ℕᵒᵖ ⥤ CochainComplex A ℤ} {t : Cone Y}

lemma point
    (e : ∀ n, (source W M ι).obj (op n) ⟶ Y.obj (op n))
    (b : (u.U.mapHomologicalComplex _).obj (M.ambient ι) ⟶ t.pt)
    (h : ∀ n, b ≫ t.π.app (op n) =
      (echo (M := M) u hi).π.app (op n) ≫ (release W M ι).app (op n) ≫ e n) :
    Point (y := 𝟭 A) u M ι t b (by exact e) := by
  intro i z n
  simp only [Functor.id_map, Functor.comp_map]
  rw [Category.assoc, Category.assoc, ← comp_f, h, comp_f, comp_f]
  exact Red.point_assoc u ((M.toModPow n).ambient ι |>.f i)
    (Red.killed (ambientReductions M ι hi) n i) z
    ((liftAb (M.modPow n) ι).f i) (redAmb M ι z n)
    (redAmb_one M ι z n).symm _

variable [PreservesFiniteColimits W]

theorem node [Replete A] [CountableAB4Star A] (hi : Function.Injective ι)
    (fg : ∀ i, Module.Finite ℤ_[p] ((M.ambient ι).homology i))
    (ht : Converges t) (e : source W M ι ⟶ Y) {full : Prop}
    (he : ∀ n, Reaches (e.app n) full) :
    ∃ b : (u.U.mapHomologicalComplex _).obj (M.ambient ι) ⟶ t.pt, Reaches b full ∧
      Point (y := 𝟭 A) u M ι t b (fun n => by exact e.app (op n)) := by
  let a := release W M ι ≫ e
  have ha (n) : Reaches (a.app n) full := by
    refine .comp (.of_quasi ?_) (he n)
    change QuasiIso ((W.mapHomologicalComplex _).map (liftAb _ ι))
    infer_instance
  obtain ⟨b,hb,h⟩ := (red_rings u (ambientReductions M ι hi) fg).invoke ht a ha
  exact ⟨b,hb,point u hi (fun n => e.app (op n)) _ (fun n => h (op n))⟩

end

section
variable {S : Finset Nat.Primes} (W) (r : Ref ℚ)
  (M : CRep ℤ_[p] (GalS ℚ S)) [IsModuleTopology ℤ_[p] M]

abbrev sourceP :=
  M.modTower ⋙ CRep.abFunctor ⋙ ambient S ℤ r ⋙ Plumb.map W

abbrev stagesP :=
  M.modTower ⋙ ambient S _ r ⋙ Plumb.map (Red.wire p W)

variable [PreservesFiniteLimits W]

abbrev idInj (G : Type) [Group G] [TopologicalSpace G] :
    Function.Injective (ContinuousMonoidHom.id G) := fun _ _ => id

abbrev releaseP : stagesP W r M ⟶ sourceP W r M where
  app n := (Plumb.map W).map (ambientAb r (M.modPow n.unop))
  naturality _ _ t :=
    hom_ext
      ((release W M (ContinuousMonoidHom.id _)).naturality t)
      ((release W (M.loc r (SPlace.arch S)) (r.loc _)).naturality t)
      (fun q => (release W (M.loc r (SPlace.rat q q.prop)) (r.loc _)).naturality t)

variable {W} (u : Spread p W)
variable [Module.Finite ℤ_[p] M] [Module.IsTorsionFree ℤ_[p] M]


abbrev localEcho (v : Place ℚ) := echo (M := M.loc r v) u (r.loc_injective v)
abbrev localRed (v : Place ℚ) := ambientReductions (M.loc r v) _ (r.loc_injective v)

abbrev echoP : Cone (stagesP W r M) where
  pt := (Plumb.map u.U).obj ((ambient S _ r).obj M)
  π :=
    { app := fun n =>
        { G := (echo (M := M) u (idInj _)).π.app n
          B := (localEcho r M u (SPlace.arch S)).π.app n
          L := fun q => (localEcho r M u (SPlace.rat q q.prop)).π.app n
          arch := by
            exact Red.square u (ambientReductions M _ (idInj _))
              (localRed r M (SPlace.arch S)) n.unop
              ((ambient S _ r).obj M).arch ((ambient S _ r).obj (M.modPow n.unop)).arch
              ((ambient S _ r).map (M.toModPow n.unop)).arch
          fin := fun q => by
            exact Red.square u (ambientReductions M _ (idInj _))
              (localRed r M (SPlace.rat q q.prop)) n.unop
              (((ambient S _ r).obj M).fin q) (((ambient S _ r).obj (M.modPow n.unop)).fin q)
              (((ambient S _ r).map (M.toModPow n.unop)).fin q) }
      naturality := fun _ _ t =>
        Plumb.hom_ext ((echo (M := M) u (idInj _)).π.naturality t)
          ((localEcho r M u (SPlace.arch S)).π.naturality t)
          (fun q => (localEcho r M u (SPlace.rat q q.prop)).π.naturality t) }

variable [PreservesFiniteColimits W] [Replete A] [CountableAB4Star A]

lemma rings (hp : p ∈ S) : RingsP (echoP r M u) :=
  ⟨red_rings u (ambientReductions M _ (idInj _)) (fg_ambient r M hp .G),
    red_rings u (localRed r M (SPlace.arch S)) (fg_ambient r M hp .B),
    fun q => red_rings u (localRed r M (SPlace.rat q q.prop)) (fg_ambient r M hp (.L q))⟩

omit [HasCountableLimits A] [Replete A] [CountableAB4Star A] in
lemma levels_iso {X Y : Plumb S A} (a : X ⟶ Y) (ha : IsIso a) : Levels a p := by
  have h (x : Port S) : QuasiIso ((port A x).map a) := by
    have := (port A x).map_isIso a
    infer_instance
  exact .of_quasi _ (h .G) (h .B) (fun q => h (.L q))

variable {Y : ℕᵒᵖ ⥤ Plumb S A} {t : Cone Y}

omit [PreservesFiniteColimits W] [Replete A] [CountableAB4Star A] in
private lemma pointL (v : Place ℚ) {Z : ℕᵒᵖ ⥤ CochainComplex A ℤ} (s : Cone Z)
    (e : ∀ n, (source W (M.loc r v) (r.loc v)).obj (op n) ⟶ Z.obj (op n))
    (b : (u.U.mapHomologicalComplex _).obj ((M.loc r v).ambient (r.loc v)) ⟶ s.pt)
    (h : ∀ n, b ≫ s.π.app (op n) =
      (localEcho r M u v).π.app (op n) ≫ (release W (M.loc r v) (r.loc v)).app (op n) ≫ e n) :
    Point (y := 𝟭 A) u (M.loc r v) (r.loc v) s b (by exact e) :=
  point u (r.loc_injective v) e b h

abbrev Records (t : Cone Y) (e : sourceP W r M ⟶ Y) : Prop :=
  ∃ b : (Plumb.map u.U).obj ((ambient S _ r).obj M) ⟶ t.pt, Levels b p ∧
    Point (y := 𝟭 A) u M (ContinuousMonoidHom.id _) ((port A .G).mapCone t) b.G
      (fun n => by exact (e.app (op n)).G) ∧
    Point (y := 𝟭 A) u (M.loc r (SPlace.arch S)) (r.loc _) ((port A .B).mapCone t) b.B
      (fun n => by exact (e.app (op n)).B) ∧
    ∀ q : S, Point (y := 𝟭 A) u (M.loc r (SPlace.rat q q.prop)) (r.loc _)
      ((port A (.L q)).mapCone t) (b.L q) (fun n => by exact (e.app (op n)).L q)

set_option maxHeartbeats 300000 in
theorem ambient_fold (hp : p ∈ S) (ht : PlumbConverges t)
    (e : sourceP W r M ⟶ Y) (he : ∀ n, Levels (e.app n) p) :
    Records r M u t e := by
  have rel (n) : Levels ((releaseP W r M).app n) p := by
    have := isIso_ambientAb r (M.modPow n.unop)
    have h := (Plumb.map W).map_isIso (ambientAb r (M.modPow n.unop))
    exact levels_iso _ h
  obtain ⟨b,hb,h⟩ := (rings r M u hp).invoke ht (releaseP W r M ≫ e) (fun n => (rel n).comp (he n))
  exact ⟨b,hb,
    point (M := M) (t := (port A .G).mapCone t) u (idInj _) (fun n => (e.app (op n)).G) b.G
      (fun n => congrArg Plumb.Hom.G (h (op n))),
    pointL r M u (SPlace.arch S) ((port A .B).mapCone t) (fun n => (e.app (op n)).B) b.B
      (fun n => congrArg Plumb.Hom.B (h (op n))),
    fun q => pointL r M u (SPlace.rat q q.prop) ((port A (.L q)).mapCone t)
      (fun n => (e.app (op n)).L q) (b.L q)
      (fun n => congrArg (fun a => Plumb.Hom.L a q) (h (op n)))⟩

end
end Fold
end BSD.P4.Reverb

end OAI.NumberTheory.BirchSwinnertonDyer
