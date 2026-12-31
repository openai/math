module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Parcel
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley.Focus
public import OAI.NumberTheory.Langlands.LeesCube

/-!
# Portrait of an era tick
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Camera

open _root_.CategoryTheory DG
open LatticeModifications Emission PIT Supply Probe Galley
open Galley.Cup.Good
open scoped Ac
set_option backward.isDefEq.lazyProjDelta false

variable {K : Ac.{0}} [Tensor K] {S : Store} {I : Type} {U : UFrame I}
    [Serre.Available.{0}] {x : Brine K S U} [Db.Law]
    {T : Theme I} {p : Port x T} {m : T.Records} {F : Face} {L : Layout S}
    {σ : Type} [Fintype σ] {s : Lab.Stencil σ F} {d : σ → ℕ} {a : Cup p m F s d}

local notation "dates" => p.years L
local notation "b" => p.dock m F L Seal.Mode.direct
local notation "z" => p.bow m

variable [RoofLaw] {g : a.Good L} {l : Bearing p m F L .direct}
  (f : g.Focus l) (t : Line ℚ d)

abbrev shot (g : a.Good L) (t : Line ℚ d) :=
  (p.bill m F L).studio.seen F.cone .direct x.mint (g.tick t)


def portrait : a.aperture.snapshot (b) 1 t ≅ shot g t :=
  Functor.isoWhiskerRight (underlyingIso f.iso) (x.metal.atLine t) ≪≫ g.peg .direct x.mint t

abbrev click (c : (z).Cell F L) (e : a.aperture.Sees c.y t)
    (l : Bearing p m F L .direct) (g : a.Good L) :=
  l.iso ((z).name F L c) (g.tick t) ((g.live _ t).mpr e)

lemma portrait_click (c : (z).Cell F L) (e : a.aperture.Sees c.y t) :
    a.aperture.ink (b) 1 c.y c.X t ≫
      (portrait f t).hom.app ((b).cell c.y c.X) ≫ (click t c e l g).hom =
      (a.aperture.card c t).mark := by
  let h := ((b).cell c.y c.X)
  change _ ≫ (_ ≫ ((g.peg .direct x.mint t).app h).hom) ≫ _ = _
  erw [Category.assoc]
  change _ ≫ atV (atV f.iso.hom h) (corner d t.level) ≫ (g.point l c t e).hom = _
  erw [← Category.assoc, f.observes c t e, Category.assoc, Iso.inv_hom_id, Category.comp_id]

open Brine

variable (y : (p.bow m).Y F L) (e : a.aperture.Sees y t)

lemma lettering_click (open_ : a.aperture.Opens (b)) :
    dye (x.Ws.F.map (tLUnit (a.aperture.page y t)).inv) ≫
      a.aperture.ink (b) 1 y (tUnit _) t ≫
      (portrait f t).hom.app _ ≫ (click t ⟨y,tUnit _⟩ e l g).hom =
    (pageInk open_ y t e).rain := by
  rw [portrait_click f t ⟨y,tUnit _⟩ e]
  exact card_page ..

lemma payload_click [S.Pulls] [Rollout.Tools]
    (inked : a.aperture.Inked (b) 1)
    (valid : L.Valid)
    {A : Batch (z).M.N} (short : x.Short ((z).M.value A)) (mul) :
    a.aperture.ink (b) 1 y (pack short) t ≫
      (portrait f t).hom.app ((b).cell y (pack short)) ≫
      (shot g t).map ((b).parcel y (x.Ws.F.map (tLUnit (pack short)).inv)) ≫
      (click t ⟨y,tUnit _ ⊗ₒ pack short⟩ e l g).hom ≫
      x.mint.up.map (Cuisine.mealMap U (z).v.lamp (cube a.aperture y t A)) =
      ((packInk short).mul (pageInk inked.opens y t e) mul).rain := by
  have h := inked.parcel_one valid y
    (Stored.supports_passive _ _ (tLUnit (pack short)).inv) t e
  rw [Active.wr_passive] at h
  rw [← NatTrans.naturality_assoc (portrait f t).hom, ← Category.assoc, ← h,
    Category.assoc]
  erw [← Category.assoc ((portrait f t).hom.app _),
    ← Category.assoc (a.aperture.ink _ _ _ _ _),
    portrait_click f t ⟨y,tUnit _ ⊗ₒ pack short⟩ e]
  exact card_cube ..
