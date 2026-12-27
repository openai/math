module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Tape
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.Grid
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Snake.PosSys.Simplex
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Tail.Cell

/-!
# Paired augmentation and filtration

Positive-system evaluation at zero twist, face diagram, fan-total
`Daybreak`, and augmentation `beam`.

For two-list grids, positive face systems with negative inner tuples:

* the uniform filtration (`reel`) by negative-prefix index, and
  its diagonal with face degree;
* the uniform filtration also naturally compatible with restricting
  positive list;
* augmentation of the nested tuple complex into this fan-total,
  also in the case with positives on the inside, via `exchange`.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits BSD.SharedCat
open scoped Cut


namespace BSD.P4.Snake

variable {ι T C : Type*} [LinearOrder ι] [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] {S : Scene ι T} {I I' J : Finset ι}

namespace PosSys

section
variable (X : PosSys S C I)

abbrev wall := X.faces ⋙ (evaluation _ _).obj 0

abbrev Hom.panel {X Y : PosSys S C I} (a : X.Hom [] Y) : X.wall ⟶ Y.wall :=
  Functor.whiskerRight a.faces _

lemma TermSES.panel {X Y Z : PosSys S C I} {a : X.Hom [] Y} {b : Y.Hom [] Z}
    (h : TermSES a b) : IsSES a.panel b.panel :=
  .of_app (fun s => (h.faces.app s).app 0)

end

variable (X : PosSys S (CochainComplex C ℤ) I)

abbrev Daybreak := (fan I).total X.wall

abbrev beam : X.tuple.obj.obj 0 ⟶ X.Daybreak :=
  X.aug ((evaluation _ _).obj 0)

lemma beam_qi : QuasiIso X.beam := X.quasiIso_aug _

abbrev dusk (u : I' ⊆ I) : X.Daybreak ⟶ (X.sub u).Daybreak :=
  X.totalRes ((evaluation _ _).obj 0) u

@[reassoc]
lemma dusk_dusk {I''} (u : I' ⊆ I) (v : I'' ⊆ I') :
    X.dusk u ≫ (X.sub u).dusk v = X.dusk (v.trans u) :=
  ((subfan v).totalRes_trans (subfan u) X.wall).symm

@[reassoc]
lemma dusk_beam (u : I' ⊆ I) :
    X.beam ≫ X.dusk u = (X.res u).hom.app 0 ≫ (X.sub u).beam :=
  (X.res_aug ((evaluation _ _).obj 0) u).symm

namespace Hom
variable {X} {Y : PosSys S (CochainComplex C ℤ) I} (a : X.Hom [] Y)

abbrev lit : X.Daybreak ⟶ Y.Daybreak := (fan I).totalMap a.panel

@[reassoc]
lemma beam_lit :
    X.beam ≫ a.lit = (a.map .nil).hom.app 0 ≫ Y.beam :=
  (a.aug ((evaluation _ _).obj 0)).symm

@[reassoc]
lemma lit_dusk (u : I' ⊆ I) :
    a.lit ≫ Y.dusk u = X.dusk u ≫ (a.sub u).lit :=
  (subfan u).totalRes_naturality a.panel
end Hom
end PosSys

namespace NGrid
section
variable (G : NGrid S C J I)

abbrev band (m b) := G.sub (rib_sub (m := m) (b := b))

variable (m : ℤ)

abbrev film (y : Faces I) : Tail (G.base.wall.obj y) :=
  (G.row (apex_in y)).tape m (forest_rays y)

def pan {x y : Faces I} (f : x ⟶ y) :
    (G.film m x).Map (G.film m y) (G.base.wall.map f) where
  level b := (G.band m b).base.wall.map f
  level_inc _ := (G.res rib_sub).panel.naturality f

abbrev reel := Tail.diagram (G.film m) (fun f => G.pan m f)

lemma reel_inc (b) :
    (G.reel m).inc b = (G.res rib_sub).panel := rfl

lemma reel_low {b} (h : b ≤ m + 1 - J.card) : IsIso ((G.reel m).inc b) :=
  @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _
    (fun y => (G.row (apex_in y)).tape_low (forest_rays y) h)

lemma reel_high {b} (h : m < b) : IsZero ((G.reel m).F b) :=
  (Functor.isZero_iff _).mpr (fun y => (G.row (apex_in y)).tape_high (forest_rays y) h)

lemma reel_finite : (G.reel m).Finite :=
  ⟨⟨_,fun _ h => G.reel_low _ h⟩,
    ⟨m+1,fun _ h => G.reel_high _ (by omega)⟩⟩

abbrev spool (p : ℤ) :=
  (G.reel m).diagonal (fun y => (fan I).deg y+p)
    (fun f => add_le_add_left (fan_deg_mono (leOfHom f)) _)

lemma spool_finite (p : ℤ) : (G.spool m p).Finite :=
  Tail.Finite.diagonal _ _ (fun f => add_le_add_left (fan_deg_mono (leOfHom f)) _) (G.reel_finite m)

/-- The paired subdiagram at diagonal index d contains
the faces of degree ≥ k−1, restricted to negative prefix k. -/
lemma panel_π {k : ℕ} (p : ℤ) (y : Faces I) (h : (k : ℤ) ≤ (fan I).deg y+1) :
    (G.res (prefn_subset J k)).panel.app y ≫ ((G.spool m p).π (m+p)).app y = 0 := by
  have u : prefn J k ⊆ rib J m (m+p-((fan I).deg y+p)) :=
    prefn_mono _ (by omega)
  have c : (G.res (prefn_subset J k)).panel.app y =
      ((G.band _ _).res u).panel.app y ≫ ((G.spool m p).inc (m+p)).app y := by
    exact (congrArg (fun f => (On.ar f (rays y) .nil).app 0)
      ((G.row (apex_in y)).res_comp rib_sub u)).symm
  erw [c, Category.assoc, (((G.spool m p).row (m+p)).app y).zero, comp_zero]

lemma angle_zero (p b : ℤ) (h : ∀ y, b ≤ m+1 - (fan I).deg y) :
    (G.spool m p).inc (m+p+1) ≫ (G.reel m).π b = 0 := by
  ext y
  let t := G.film m y
  have w : b ≤ m+p+1-((fan I).deg y+p) := by have := h y; omega
  change t.inc (m+p+1-((fan I).deg y+p)) ≫ t.π b = 0
  rw [← t.weak_inc w, Category.assoc, (t.row b).zero, comp_zero]

end
section
variable (G : NGrid S (CochainComplex C ℤ) J I) (m : ℤ)

lemma spool_quiet (p : ℤ) : (G.spool m p).Quiet (fan I) :=
  Tail.diagonal_quiet _ _ _ fan_deg_mono

/-- Uniform filtration of positive total. -/
abbrev wash := (G.reel m).total (fan I)

/-- Paired (diagonal) filtration. -/
abbrev eddy (p : ℤ) := (G.spool m p).total (fan I)

lemma wash_low {b} (h : b ≤ m + 1 - J.card) : IsIso ((G.wash m).inc b) :=
  have := G.reel_low m h
  (fan I).totalFunctor.map_isIso ((G.reel m).inc b)

lemma wash_high {b} (h : m < b) : IsZero ((G.wash m).F b) :=
  (fan I).totalFunctor.map_isZero (G.reel_high m h)

end
end NGrid

namespace PGrid

variable (G : PGrid S (CochainComplex C ℤ) I J)

abbrev song : G.base.tuple.obj.obj 0 ⟶ G.swap.base.Daybreak :=
  G.exchange.hom.app 0 ≫ G.swap.base.beam

lemma song_qi (h : QuasiIso (G.exchange.hom.app 0)) : QuasiIso G.song :=
  have := G.swap.base.beam_qi; inferInstance

variable (m : ℤ)

def songWash : (G.base.tape0 m).Map (G.swap.wash m) G.song where
  level b := (G.swap.band m b).swap.song
  level_inc b := by
    let H := G.swap.band m b
    let u : rib J m b ⊆ J := rib_sub
    change H.swap.song ≫ (G.swap.res u).lit = (G.base.res u).hom.app 0 ≫ G.song
    rw [song, Category.assoc]
    erw [(G.swap.res u).beam_lit, ← Category.assoc, ← NatTrans.comp_app,
      G.exchange_outer u, NatTrans.comp_app, Category.assoc]

lemma level_qi (h : ∀ (L) (u : L ⊆ J), QuasiIso ((G.swap.sub u).swap.exchange.hom.app 0))
    (b : ℤ) : QuasiIso ((G.songWash m).level b) :=
  (G.swap.band m b).swap.song_qi (h _ rib_sub)

abbrev night (u : I' ⊆ I) : G.swap.base.Daybreak ⟶ (G.sub u).swap.base.Daybreak :=
  G.swap.base.dusk u

lemma night_night {I''} (u : I' ⊆ I) (v : I'' ⊆ I') :
    G.night u ≫ (G.sub u).night v = G.night (v.trans u) :=
  G.swap.base.dusk_dusk u v

lemma song_night (u : I' ⊆ I) :
    G.song ≫ G.night u = ((G.res u).map .nil).hom.app 0 ≫ (G.sub u).song := by
  erw [song, night, Category.assoc, PosSys.dusk_beam,
    ← Category.assoc, ← NatTrans.comp_app, ← G.exchange_sub u,
    NatTrans.comp_app, Category.assoc]

def fade (u : I' ⊆ I) : (G.swap.wash m).Map ((G.sub u).swap.wash m) (G.night u) where
  level b := (G.swap.band m b).swap.night u
  level_inc _ := (Cell.FaceMap.totalRes_naturality (subfan u) ((G.swap.reel m).inc _)).symm

private lemma vanish_lower (u : I' ⊆ I)
    {X Y : Faces I ⥤ CochainComplex C ℤ}
    {Z : Faces I' ⥤ CochainComplex C ℤ}
    (f : X ⟶ Y) (g : (subfan u).functor ⋙ Y ⟶ Z)
    (h : Functor.whiskerLeft (subfan u).functor f ≫ g = 0) :
    (fan I).totalMap f ≫ (subfan u).totalRes Y ≫ (fan I').totalMap g = 0 := by
  rw [← Category.assoc, (subfan u).totalRes_naturality f, Category.assoc]
  erw [← (fan I').totalFunctor.map_comp, h, Functor.map_zero, comp_zero]

/-- On a short positive prefix, the diagonal tail is zero in
uniform quotients retaining only later negatives. -/
lemma eddy_night_zero (u : I' ⊆ I) (p b : ℤ) (h : b ≤ m + 2 - I'.card) :
    (G.swap.eddy m p).inc (m+p+1) ≫ G.night u ≫ ((G.sub u).swap.wash m).π b = 0 := by
  have := (G.sub u).swap.angle_zero m p b (fun y => by have := fan_deg_lt y; omega)
  exact vanish_lower u ((G.swap.spool m p).inc _) (((G.sub u).swap.reel m).π b) this

end PGrid

end BSD.P4.Snake

end OAI.NumberTheory.BirchSwinnertonDyer
