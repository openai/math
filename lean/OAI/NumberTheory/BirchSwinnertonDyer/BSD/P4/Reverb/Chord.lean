module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Reverb.Fold

/-!
# From finite-precision comparison to integral comparison

A chord is compatibility of the finite formal evaluations of a signal.
With axes these descend to evaluations in the actual category. Here
we reduce `Pact` to comparison for the formal evaluations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex BSD.SharedCat
namespace BSD.P4.Reverb
open Common Strict

open Opposite Plumb
open P3.Raw (FRep)

variable {A D : Type*} [Category* A] [Category* D] [Abelian A] [Abelian D]
         {S : Finset Nat.Primes} {p : Nat.Primes}
         {W : ModuleCat.{0} ℤ ⥤ A} {y : A ⥤ D}
         [W.Additive] [y.Additive]

local notation "ι" => y.mapHomologicalComplex (ComplexShape.up ℤ)

section

variable [PreservesFiniteLimits y] [PreservesFiniteColimits y] [y.Full] [y.Faithful]

lemma Reaches.reflect {X Y : CochainComplex A ℤ} {f : X ⟶ Y} {full}
    (h : Reaches ((ι).map f) full) : Reaches f full := by
  have eq (i : ℤ) :
      y.map (homologyMap f i) = (X.mapHomologyIso y i).inv ≫
        homologyMap ((ι).map f) i ≫ (Y.mapHomologyIso y i).hom := by
    rw [mapHomologyIso_hom_naturality, Iso.inv_hom_id_assoc]
  apply mk'
  · apply y.mono_of_mono_map
    rw [eq]
    have := h.two
    infer_instance
  intro i hi
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have := h.at' i hi
  have : IsIso (y.map (homologyMap f i)) := by rw [eq]; infer_instance
  exact isIso_of_reflects_iso _ y

lemma Levels.reflect {X Y : Plumb S A} {f : X ⟶ Y}
    (h : Levels ((Plumb.map y).map f) p) : Levels f p where
  compact := by
    have h' : QuasiIso ((ι).map ((port A .C).map f)) := by
      rw [← quasiIso_iff_comp_right _ (comm y .C Y).hom, comm_nat, quasiIso_iff_comp_left]
      exact h.compact
    exact (Reaches.reflect (full := True) (.of_quasi h')).quasi trivial
  B := Reaches.reflect (y := y) h.B
  L q := Reaches.reflect (y := y) (h.L q)

end

variable [HasLimitsOfShape ℕᵒᵖ D]

section
variable {X Y X' Y' : CochainComplex A ℤ} {F F' : ℕᵒᵖ ⥤ CochainComplex D ℤ}

lemma Axis.Square.listen {a : Axis y F Y} {a' : Axis y F' Y'} {φ : F ⟶ F'} {g : Y ⟶ Y'}
    (h : a.Square a' φ g)
    {U U' : CochainComplex D ℤ} {u : U ⟶ limit F} {u' : U' ⟶ limit F'}
    {f : U ⟶ U'} (hu : f ≫ u' = u ≫ limMap φ) :
    f ≫ u' ≫ a'.hom = (u ≫ a.hom) ≫ (ι).map g := by
  rw [← Category.assoc, hu, Category.assoc, h.comm, Category.assoc]

variable [y.Full] [y.Faithful]

/-- Evaluation in the actual category. -/
def Axis.hear (a : Axis y F Y) (u : (ι).obj X ⟶ limit F) : X ⟶ Y :=
  (ι).preimage (u ≫ a.hom)

lemma Axis.map_hear (a : Axis y F Y) (u : (ι).obj X ⟶ limit F) :
    (ι).map (a.hear u) = u ≫ a.hom :=
  Functor.map_preimage _ _

lemma Axis.Square.hear {a : Axis y F Y} {a' : Axis y F' Y'} {φ : F ⟶ F'} {g : Y ⟶ Y'}
    (h : a.Square a' φ g)
    {u : (ι).obj X ⟶ limit F} {u' : (ι).obj X' ⟶ limit F'}
    {f : X ⟶ X'} (hu : (ι).map f ≫ u' = u ≫ limMap φ) :
    f ≫ a'.hear u' = a.hear u ≫ g := by
  apply (ι).map_injective
  rw [Functor.map_comp, Axis.map_hear, Functor.map_comp, Axis.map_hear]
  exact h.listen hu

variable [PreservesFiniteLimits y] [PreservesFiniteColimits y]

lemma Axis.reaches_hear (a : Axis y F Y) (u : (ι).obj X ⟶ limit F)
    {full} (h : Reaches u full) :
    Reaches (a.hear u) full := by
  apply Reaches.reflect (y := y)
  rw [Axis.map_hear]
  exact h.comp (.of_quasi a.quasi)

end

abbrev Axes.arrow {F : Score S D} {Y : Plumb S A} (a : Axes y F Y) :
    (tip F.diagram).pt ⟶ (Plumb.map y).obj Y :=
  ⟨a.G.hom, a.B.hom, fun q => (a.L q).hom, a.arch.comm.symm, fun q => (a.fin q).comm.symm⟩

abbrev band (S : Finset Nat.Primes) (W : ModuleCat.{0} ℤ ⥤ A) [W.Additive] :
    FRep (GalS ℚ S) ⥤ Plumb S A :=
  FRep.incl _ ⋙ ambient S ℤ (Ref.canon ℚ) ⋙ Plumb.map W

structure Chord (σ : Signal S W y) : Prop where
  arch (N) :
    (ι).map ((band S W).obj N).arch ≫ σ.evalB N =
      σ.evalG N ≫ limMap (σ.score N).arch
  fin (N q) :
    (ι).map (((band S W).obj N).fin q) ≫ σ.evalL N q =
      σ.evalG N ≫ limMap ((σ.score N).fin q)
  natG {N N'} (f : N ⟶ N') :
    (ι).map ((band S W).map f).G ≫ σ.evalG N' =
      σ.evalG N ≫ limMap (σ.map f).G
  natB {N N'} (f : N ⟶ N') :
    (ι).map ((band S W).map f).B ≫ σ.evalB N' =
      σ.evalB N ≫ limMap (σ.map f).B
  natL {N N'} (f : N ⟶ N') (q : S) :
    (ι).map (((band S W).map f).L q) ≫ σ.evalL N' q =
      σ.evalL N q ≫ limMap ((σ.map f).L q)

namespace Chord

variable {σ : Signal S W y}

/-- The finite-modulus comparison into the formal limit. -/
abbrev ring (c : Chord σ) (N : FRep (GalS ℚ S)) :
    (Plumb.map y).obj ((band S W).obj N) ⟶ (tip (σ.score N).diagram).pt :=
  ⟨σ.evalG N, σ.evalB N, σ.evalL N, (c.arch N).symm, fun q => (c.fin N q).symm⟩

variable [y.Full] [y.Faithful] {Y Y' : Plumb S A}
         {N N' : FRep (GalS ℚ S)}

def hear (c : Chord σ) (a : Axes y (σ.score N) Y) :
    (band S W).obj N ⟶ Y where
  G := a.G.hear (σ.evalG N)
  B := a.B.hear (σ.evalB N)
  L q := (a.L q).hear (σ.evalL N q)
  arch := (a.arch.hear (c.arch N)).symm
  fin q := ((a.fin q).hear (c.fin N q)).symm

variable (c : Chord σ)

lemma hear_nat {a : Axes y (σ.score N) Y} {a' : Axes y (σ.score N') Y'}
    (f : N ⟶ N') (g : Y ⟶ Y') (h : a.Square a' (σ.map f) g) :
    (band S W).map f ≫ c.hear a' = c.hear a ≫ g :=
  hom_ext (h.G.hear (c.natG f)) (h.B.hear (c.natB f)) (fun q => (h.L q).hear (c.natL f q))

lemma map_hear (a : Axes y (σ.score N) Y) :
    (Plumb.map y).map (c.hear a) = c.ring N ≫ a.arrow :=
  hom_ext (a.G.map_hear _) (a.B.map_hear _) (fun q => (a.L q).map_hear _)

variable (T : Track σ p)

def precision : Fold.sourceP W (Ref.canon ℚ) T.M ⟶ T.Y where
  app n := c.hear (T.axes n.unop)
  naturality _ _ t := c.hear_nat _ _ (T.squares t)

variable [PreservesFiniteLimits y] [PreservesFiniteColimits y]

lemma levels_hear (h : Levels (c.ring N) p) (a : Axes y (σ.score N) Y) :
    Levels (c.hear a) p := by
  apply Levels.reflect (y := y)
  rw [map_hear]
  exact h.comp (.of_quasi a.arrow a.G.quasi a.B.quasi (fun q => (a.L q).quasi))

variable [HasCountableLimits A]

structure Verse (u : Spread p W) (T : Track σ p) where
  b : (Plumb.map u.U).obj ((ambient S _ (Ref.canon ℚ)).obj T.M) ⟶ T.t.pt
  levels : Levels b p
  G : Point u T.M (ContinuousMonoidHom.id _) ((port A .G).mapCone T.t) b.G T.eG
  B : Point u (T.M.loc (Ref.canon ℚ) (SPlace.arch S)) ((Ref.canon ℚ).loc _)
        ((port A .B).mapCone T.t) b.B T.eB
  L (q : S) :
    Point u (T.M.loc (Ref.canon ℚ) (SPlace.rat q q.prop))
      ((Ref.canon ℚ).loc _) ((port A (.L q)).mapCone T.t) (b.L q) (T.eL q)

variable {u : Spread p W}

omit [y.Full] [PreservesFiniteLimits y] [PreservesFiniteColimits y] in
include c in
lemma natural {T T' : Track σ p} (v : Verse u T) (v' : Verse u T')
    (f : T.M ⟶ T'.M) (d : T.t.pt ⟶ T'.t.pt)
    (g : ∀ n, T.Y.obj (op n) ⟶ T'.Y.obj (op n))
    (hd : ∀ n, d ≫ T'.t.π.app (op n) = T.t.π.app (op n) ≫ g n)
    (hg : ∀ n, (T.axes n).Square (T'.axes n) (σ.map (reducedMap f n)) (g n)) :
    (Plumb.map u.U).map ((ambient S _ (Ref.canon ℚ)).map f) ≫ v'.b = v.b ≫ d := by
  apply Plumb.hom_ext
  · exact Point.natural (t := (port A .G).mapCone T.t)
      (b := v.b.G) v.G v'.G T'.conv.G.limit.some f d.G (fun n => (g n).G)
      (fun n => congrArg Plumb.Hom.G (hd n))
      (fun n => (hg n).G.listen (c.natG (reducedMap f n)))
  · exact Point.natural (t := (port A .B).mapCone T.t)
      (b := v.b.B) v.B v'.B T'.conv.B.limit.some (f.loc ..) d.B (fun n => (g n).B)
      (fun n => congrArg Plumb.Hom.B (hd n))
      (fun n => (hg n).B.listen (c.natB (reducedMap f n)))
  · intro q
    exact Point.natural (t := (port A (.L q)).mapCone T.t)
      (b := v.b.L q) (v.L q) (v'.L q) (T'.conv.L q).limit.some (f.loc ..) (d.L q) (fun n => (g n).L q)
      (fun n => congrArg (fun a => Plumb.Hom.L a q) (hd n))
      (fun n => ((hg n).L q).listen (c.natL (reducedMap f n) q))


variable (u)
variable [PreservesFiniteLimits W] [PreservesFiniteColimits W] [Replete A] [CountableAB4Star A]
variable (hp : p ∈ S)
  (levels : ∀ (N : FRep (GalS ℚ S)) (n : ℕ), (∀ x : N.obj, p.val ^ n • x = 0) → Levels (c.ring N) p)

include hp levels

lemma verse : Nonempty (Verse u T) := by
  obtain ⟨b,hb,hg,hb',hl⟩ := Fold.ambient_fold (Ref.canon ℚ) T.M u hp T.conv (c.precision T)
    (fun n => c.levels_hear (levels _ n.unop ModPow.nsmul_eq_zero) (T.axes n.unop))
  refine ⟨⟨b,hb,?_,?_,?_⟩⟩
  · apply Point.apply_functor
    · exact hg
    · exact fun n => congrArg Plumb.Hom.G (c.map_hear (T.axes n))
  · apply Point.apply_functor
    · exact hb'
    · exact fun n => congrArg Plumb.Hom.B (c.map_hear (T.axes n))
  · intro q
    apply Point.apply_functor
    · exact hl q
    · exact fun n => congrArg (fun a => Plumb.Hom.L a q) (c.map_hear (T.axes n))

theorem pact : Nonempty (Pact σ u) := by
  let v (T) := (c.verse T u hp levels).some
  exact ⟨⟨fun T => (v T).b, c.natural (v _) (v _), fun T => (v T).levels,
    fun T => (v T).G, fun T => (v T).B, fun T => (v T).L⟩⟩

end Chord
end BSD.P4.Reverb

end OAI.NumberTheory.BirchSwinnertonDyer
