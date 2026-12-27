module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.GlassAQ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Proj.Raw
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Arch.Snap

/-!
# Realization in exact and hard precision categories

Over any window, realize rational (`AQ`) VP objects in exact real matrices
or at precision. Track comparisons under steps.

Conventions:

* `W.arch` the VPlot context for Arch projectives
  (`u = W.b.v`, `T = W.b.T`, supports like `W.vpG`).
* Exact: `W.arch.Cat`; precision `N`: `(W.arch.atPrec N).Cat`.
* `W.vpG (.rat _)` → exact via `W.toArch`; → precision via `W.toPrec N`.
* Window step `s : W.Step V`: `s.archPass`, `s.precPass h` witness
  reindexing. `s.toArchIso`, `s.toPrecIso h` compare with realizations.

For PMat use slot with rational glass first, then push along realization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4
open Log P2 P3.Vol _root_.CategoryTheory CategoryTheory

/-- Change of coefficients from rational to real. -/
abbrev Glass.ratReal (R : Realization) : (Glass.rat R).Over where
  K := End R.W.arch
  palette := R.paletteReal
  plot := archPlot R.W.arch
  map := R.W.archAQHom
  mem_live _ _ hx := hx

/-- Realization glass. Usually using `ratReal` instead. -/
abbrev Glass.real (R : Realization) : Glass R :=
  (Glass.rat R).trans (Glass.ratReal R)

namespace WX

variable {C : Context} (W : WX C)

/-- Exact context with the window's budgets and supports. -/
abbrev arch : Arch C.R.W.arch W.α :=
  Arch.ofBudget W.b (fun i => C.R.paletteReal.live (W.support i))

/-- Realization to the intermediate real virtual category. -/
abbrev toReal : W.vpG (.rat _) ⥤ W.arch.Virtual :=
  (Glass.ratReal _).pushVP W

/-- Realization to exact arch matrices. -/
abbrev toArch : W.vpG (.rat _) ⥤ W.arch.Cat :=
  W.toReal ⋙ W.arch.realize

/-- Realization at hard precision. -/
abbrev toPrec (N : W.α → ℝ) : W.vpG (.rat _) ⥤ (W.arch.atPrec N).Cat :=
  W.toArch ⋙ (W.arch.atPrec N).toPrec

lemma toPrec_eq_build (N) :
    W.toPrec N = W.toReal ⋙ (W.arch.atPrec N).build := rfl

instance : W.toReal.Faithful :=
  C.R.W.archAQHom.faithful_vp _ C.R.W.archAQ_injective

instance : W.toArch.Faithful :=
  inferInstanceAs (W.toReal ⋙ W.arch.trivialization.equiv.functor).Faithful

lemma toReal_concrete {X : W.vpG (.rat _)} (hx : X.IsConcrete) :
    (W.toReal.obj X).IsConcrete :=
  C.R.W.archAQHom.isConcrete _ hx

/-- Precision test on concrete gauges. -/
lemma toPrec_zero_iff (N) {X Y : W.vpG (.rat _)}
    (hx : X.IsConcrete) (hy : Y.IsConcrete) (f : X ⟶ Y) :
    (W.toPrec N).map f = 0 ↔
      ScaledMWeight W.b.v W.b.T (-N) (fun i => (f.raw i).toReal.matrix) :=
  (W.arch.atPrec N).tiny_iff_concrete rfl
    (W.toReal_concrete hx) (W.toReal_concrete hy) (W.toReal.map f)

namespace Step

variable {W} {V U : WX C} (s : W.Step V) (t : V.Step U)

/-- The arch reindex on a step. -/
lemma archPass : W.arch.Pass s.r V.arch :=
  Arch.pass_of_prec s.linLe.le
    (fun i => C.R.paletteReal.live.mono (s.support i)) (by intro h; cases h)

/-- Reindex also at precision, dropping precision. -/
lemma precPass {N M} (h : ∀ i, M i ≤ N (s.r i)) :
    (W.arch.atPrec N).Pass s.r (V.arch.atPrec M) :=
  Arch.pass_of_prec s.archPass.le s.archPass.sub (fun _ => ⟨rfl, h⟩)

/-- Strict compatibility in virtual projectives. -/
theorem toReal_comm : W.toReal ⋙ s.archPass.v = s.pullG (.rat _) ⋙ V.toReal := rfl

/-- Compare exact realizations on a step. -/
def toArchIso : W.toArch ⋙ s.archPass.p ≅ s.pullG (.rat _) ⋙ V.toArch :=
  Functor.isoWhiskerLeft W.toReal s.archPass.realizeIso

variable {N : W.α → ℝ} {M : V.α → ℝ} {L : U.α → ℝ}
  (h : (W.arch.atPrec N).Pass s.r (V.arch.atPrec M))
  (k : (V.arch.atPrec M).Pass t.r (U.arch.atPrec L))

/-- Compare precision realizations. Use `precPass` or
more generally any `Pass` witness. -/
def toPrecIso : W.toPrec N ⋙ h.p ≅ s.pullG (.rat _) ⋙ V.toPrec M :=
  Functor.isoWhiskerLeft W.toReal h.buildIso

theorem toArchIso_trans (X : W.vpG (.rat _)) :
    t.archPass.p.map (s.toArchIso.hom.app X) ≫
      t.toArchIso.hom.app ((s.pullG _).obj X) = (s.trans t).toArchIso.hom.app X :=
  s.archPass.realizeIso_trans t.archPass (W.toReal.obj X)

theorem toPrecIso_trans (X : W.vpG (.rat _)) :
    k.p.map ((s.toPrecIso h).hom.app X) ≫
      (t.toPrecIso k).hom.app ((s.pullG _).obj X) =
      ((s.trans t).toPrecIso (h.trans k)).hom.app X :=
  h.buildIso_trans k (W.toReal.obj X)

theorem toArchIso_id (X : W.vpG (.rat _)) :
    (Step.refl W).toArchIso.hom.app X = 𝟙 (W.toArch.obj X) :=
  Arch.Pass.realizeIso_id (W.toReal.obj X)

theorem toPrecIso_id (N) (X : W.vpG (.rat _)) :
    ((Step.refl W).toPrecIso (.id (W.arch.atPrec N))).hom.app X =
      𝟙 ((W.toPrec N).obj X) :=
  Arch.Pass.buildIso_id (A := W.arch.atPrec N) (W.toReal.obj X)

theorem toPrecIso_app (X : W.vpG (.rat _)) :
    (s.toPrecIso h).app X =
      (V.arch.atPrec M).toPrec.mapIso (s.toArchIso.app X) := rfl

theorem toArchIso_app (X : W.vpG (.rat _)) :
    s.toArchIso.app X = s.archPass.realizeIso.app (W.toReal.obj X) := rfl

theorem toPrecIso_build (X : W.vpG (.rat _)) :
    (s.toPrecIso h).app X = h.buildIso.app (W.toReal.obj X) := rfl

end Step

/-! ## Real arrows and their precision incarnations -/

variable {X Y Z : W.vpG (.rat _)} (N : W.α → ℝ)

/-- A real VP arrow, displayed as a matrix arrow (on exact realizations). -/
def enact (f : W.toReal.obj X ⟶ W.toReal.obj Y) :
    W.toArch.obj X ⟶ W.toArch.obj Y :=
  W.arch.realize.map f

/-- A real VP arrow at precision. -/
def portray (f : W.toReal.obj X ⟶ W.toReal.obj Y) :
    (W.toPrec N).obj X ⟶ (W.toPrec N).obj Y :=
  (W.arch.atPrec N).build.map f

theorem enact_bijective :
    Function.Bijective (W.enact (X := X) (Y := Y)) :=
  ⟨W.arch.trivialization.equiv.functor.map_injective,
   W.arch.trivialization.equiv.functor.map_surjective⟩

theorem portray_surjective :
    Function.Surjective (W.portray N (X := X) (Y := Y)) :=
  by
    have : ∀ (A : Arch C.R.W.arch W.α), A.build.Full := by intro; infer_instance
    have := this (W.arch.atPrec N)
    exact (W.arch.atPrec N).build.map_surjective

@[simp] theorem enact_id : W.enact (𝟙 (W.toReal.obj X)) = 𝟙 _ :=
  W.arch.realize.map_id _
@[simp] theorem portray_id : W.portray N (𝟙 (W.toReal.obj X)) = 𝟙 _ :=
  (W.arch.atPrec N).build.map_id _

@[simp] theorem enact_map (f : X ⟶ Y) : W.enact (W.toReal.map f) = W.toArch.map f := rfl

@[simp] theorem portray_map (f : X ⟶ Y) :
    W.portray N (W.toReal.map f) = (W.toPrec N).map f := rfl

variable (f f' : W.toReal.obj X ⟶ W.toReal.obj Y)
  (g : W.toReal.obj Y ⟶ W.toReal.obj Z)

theorem portray_eq : W.portray N f = (W.arch.atPrec N).toPrec.map (W.enact f) := rfl

theorem enact_comp : W.enact (f ≫ g) = W.enact f ≫ W.enact g :=
  W.arch.realize.map_comp ..

theorem portray_comp : W.portray N (f ≫ g) = W.portray N f ≫ W.portray N g :=
  (W.arch.atPrec N).build.map_comp f g

@[simp] theorem enact_zero : W.enact (X := X) (Y := Y) 0 = 0 :=
  W.arch.realize.map_zero ..

@[simp] theorem portray_zero : W.portray N (X := X) (Y := Y) 0 = 0 :=
  ((W.arch.atPrec N).realize ⋙ (W.arch.atPrec N).toPrec).map_zero _ _

theorem enact_add : W.enact (f + f') = W.enact f + W.enact f' :=
  W.arch.realize.map_add

theorem portray_add : W.portray N (f + f') = W.portray N f + W.portray N f' :=
  ((W.arch.atPrec N).realize ⋙ (W.arch.atPrec N).toPrec).map_add

theorem portray_sub : W.portray N (f - f') = W.portray N f - W.portray N f' :=
  ((W.arch.atPrec N).realize ⋙ (W.arch.atPrec N).toPrec).map_sub

theorem portray_zero_iff (hx : X.IsConcrete) (hy : Y.IsConcrete) :
    W.portray N f = 0 ↔ ScaledMWeight W.b.v W.b.T (-N) (fun i => (f.raw i).matrix) :=
  (W.arch.atPrec N).tiny_iff_concrete rfl
    (W.toReal_concrete hx) (W.toReal_concrete hy) f

/-- Equality in precision. -/
theorem portray_eq_iff (hx : X.IsConcrete) (hy : Y.IsConcrete) :
    W.portray N f = W.portray N f' ↔
    ScaledMWeight W.b.v W.b.T (-N) (fun i => (f.raw i).matrix - (f'.raw i).matrix) := by
  rw [← sub_eq_zero, ← portray_sub, portray_zero_iff _ _ _ hx hy]
  rfl

namespace Step

variable {W} {V : WX C} (s : W.Step V)

/-- Reindex a real VP arrow. -/
def pullReal (f : W.toReal.obj X ⟶ W.toReal.obj Y) :
    V.toReal.obj ((s.pullG _).obj X) ⟶ V.toReal.obj ((s.pullG _).obj Y) :=
  s.archPass.v.map f

@[simp] lemma pullReal_raw (f : W.toReal.obj X ⟶ W.toReal.obj Y) (i) :
    (s.pullReal f).raw i = f.raw (s.r i) := rfl

lemma pullReal_comp (f : W.toReal.obj X ⟶ W.toReal.obj Y)
    (g : W.toReal.obj Y ⟶ W.toReal.obj Z) :
    s.pullReal (f ≫ g) = s.pullReal f ≫ s.pullReal g := rfl

lemma pullReal_map (f : X ⟶ Y) :
    s.pullReal (W.toReal.map f) = V.toReal.map ((s.pullG _).map f) := rfl

/-- The reindex square on all real arrows. -/
lemma enact_pull (f : W.toReal.obj X ⟶ W.toReal.obj Y) :
    s.archPass.p.map (W.enact f) ≫ s.toArchIso.hom.app Y =
      s.toArchIso.hom.app X ≫ V.enact (s.pullReal f) :=
  s.archPass.realizeIso.hom.naturality f

/-- The same at precision. -/
lemma portray_pull {N : W.α → ℝ} {M : V.α → ℝ}
    (h : (W.arch.atPrec N).Pass s.r (V.arch.atPrec M))
    (f : W.toReal.obj X ⟶ W.toReal.obj Y) :
    h.p.map (W.portray N f) ≫ (s.toPrecIso h).hom.app Y =
      (s.toPrecIso h).hom.app X ≫ V.portray M (s.pullReal f) :=
  h.buildIso.hom.naturality f

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.Step
