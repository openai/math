module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM.Stage.Run.Run
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Short.Core.Seat

/-!
# Transfer comparator and splittings across widening of support
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM

open _root_.CategoryTheory CategoryTheory Limits P2 Log SharedCat Short
open Germ

variable {R : Realization} [R.World] {N : Model R} {P : Stage N}
variable {α : Type} {b : Budget α} {B : α → AxBlock ℝ Unit}

open Tune

section
variable {T U : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
    [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

open scoped Cut

lemma stereo (H : C ⥤ D) [H.Additive] {F : T ⥤ C} {G : U ⥤ D} {x y}
    {A : C} {B : D}
    (a : H.obj A ≅ B) (b : H.obj (F.obj x) ≅ G.obj y)
    {f : F.obj x ⟶ A} {v : A ⟶ F.obj x} {w : B ⟶ G.obj y}
    (sq : a.hom ≫ w = H.map v ≫ b.hom)
    {q : Cut T} {r : Cut U} (hf : Quiet F q (𝟙 _ - f ≫ v))
    (h : Quiet G r (H.map (QSlot.inc F q x) ≫ b.hom)) :
    Quiet G r (𝟙 _ - (b.inv ≫ H.map f ≫ a.hom) ≫ w) := by
  obtain ⟨j,hj⟩ := hf
  have h := (h.pre (H.map j)).pre b.inv

  rw [← Category.assoc (H.map j), ← Functor.map_comp,hj,
    Functor.map_sub,CategoryTheory.Functor.map_id,Functor.map_comp,
    Preadditive.sub_comp,Category.id_comp,Preadditive.comp_sub,b.inv_hom_id] at h
  rwa [Category.assoc,Category.assoc,sq,← Category.assoc (H.map _)]

end

namespace Stage.Run

open Core

variable {D : α → AxBlock ℝ Unit}
variable (r : P.Run b B) (i : Widen.Inside B D) (s : Seat N b D)

def move : P.Run b D := ⟨s,r.c⟩

variable (R b) in
abbrev G (i : Widen.Inside B D) : Seen R b B ⥤ Seen R b D :=
  Seen.grow id (Widen.sub i)

variable (b) in
abbrev sq (i : Widen.Inside B D) :=
  growSquare (R := R) id (.refl b) (Widen.sub i)

private abbrev yStack : (G R b i).obj r.wireY ≅ (r.move s).wireY :=
  Widen.iso R i Panel.safe_nil r.Y r.width

private abbrev pStack (t) : (G R b i).obj (r.pinY t) ≅ (r.move s).pinY t :=
  Widen.iso R i (Germ.safe (r.mark t)) r.Y r.width

private abbrev cStack : (G R b i).obj r.wireC ≅ (r.move s).wireC :=
  Widen.iso R i Panel.safe_nil r.C r.width

private abbrev eStack : (G R b i).obj r.wireE ≅ (r.move s).wireE :=
  Widen.iso R i Panel.safe_nil r.E r.width

private lemma ly :
    (r.rigY.push (sq b i)).LIso (r.move s).rigY (r.yStack i s) :=
  Widen.dry N.catalog i Panel.safe_nil r.dirY.slot (r.move s).dirY.slot r.width

private lemma lp (t) :
    ((r.rigP t).push (sq b i)).LIso ((r.move s).rigP t) (r.pStack i s t) :=
  Widen.dry N.catalog i (Germ.safe _) (r.dirY.pinSlot _) ((r.move s).dirY.pinSlot _) r.width

private lemma read_stack (t) :
    (r.move s).readY t ≫ (r.pStack i s t).symm.hom =
      (r.yStack i s).symm.hom ≫ (G R b i).map (r.readY t) := by
  simp only [Iso.symm_hom,Iso.eq_inv_comp,← Category.assoc,Iso.comp_inv_eq]
  let j := ShelfSpot.rd () r.width (r.mark t)
  exact Widen.step i Panel.safe_nil (Germ.safe _) r.Y (ShelfSpot.step R B j) (ShelfSpot.step R D j)

private lemma ce_stack :
    (r.cStack i s).hom ≫ (r.move s).ce =
      (G R b i).map r.ce ≫ (r.eStack i s).hom :=
  Widen.vote i Panel.safe_nil (Rise.vote R B r.le_ce .nil r.width) (Rise.vote R D r.le_ce .nil r.width)

open scoped Cut

private lemma transfer {g} (ok : r.Correct g) :
    (r.move s).Correct ((r.eStack i s).inv ≫ (G R b i).map g ≫ (r.cStack i s).hom) := by
  intro k
  let t := k.withBlock B
  let j := Widen.joint i Panel.safe_nil k
  let d := Widen.deg_here B r.width k
  let H := Obj.change (k.grow b id (Widen.sub i))
  refine stereo H (j.iso d (r.C k.i)) (j.iso d (r.E k.i)) (w := (r.move s).ce k)
    (congrFun (r.ce_stack i s) k) (ok t) ?_
  have e : LegTwist.inflateTMap t.sense.ref (.refl Unit) (plate t r.width - (r.q t).val) =
      plate k r.width - ((r.move s).q k).val := by
    rw [LegTwist.inflateTMap_refl]
    rfl
  exact ⟨_,((j.lift _).naturality_land e d _ _).symm⟩

lemma wider
    (hs : (r.rigY.push (sq b i)).LSE ((r.rigP P.short).push (sq b i))
      ((G R b i).map (r.readY P.short)))
    (hm : (r.rigY.push (sq b i)).LSM ((r.rigP P.mid).push (sq b i))
      ((G R b i).map (r.readY P.mid)))
    {g} (ok : r.Correct g)
    (lift : (r.rigE.push (sq b i)).Lift (r.rigC.push (sq b i)) ((G R b i).map g)) :
    (r.move s).Goal := by
  refine ⟨hs.of_conjugate (r.ly i s).symm (r.lp i s _).symm (r.read_stack i s _),
    hm.of_conjugate (r.ly i s).symm (r.lp i s _).symm (r.read_stack i s _),?_⟩
  refine ⟨⟨_,?_,r.transfer i s ok⟩⟩
  exact (Widen.dry N.catalog i Panel.safe_nil r.dirE.slot (r.move s).dirE.slot r.width).inv.comp
    (lift.comp (Widen.dry N.catalog i Panel.safe_nil r.dirC.slot (r.move s).dirC.slot r.width).hom)

/-! ### Reindexing -/

variable {β : Type} {b' : Budget β} (f : β → α) (l : (b.comp f).LinLe b') (h : b'.Light)

def pull : P.Run b' (B ∘ f) :=
  ⟨r.toSeat.reindex f h, ⟨_,l.lin.trans (r.c.lin.comp f)⟩⟩

lemma pullY :
    (r.rigY.pull f l.le).LIso (r.pull f l h).rigY (.refl _) :=
  N.catalog.lIso_seat_pull (P := .nil) f l r.dirY.slot (r.pull f l h).dirY.slot r.width

lemma pullC :
    (r.rigC.pull f l.le).LIso (r.pull f l h).rigC (.refl _) :=
  N.catalog.lIso_seat_pull (P := .nil) f l r.dirC.slot (r.pull f l h).dirC.slot r.width

lemma pullE :
    (r.rigE.pull f l.le).LIso (r.pull f l h).rigE (.refl _) :=
  N.catalog.lIso_seat_pull (P := .nil) f l r.dirE.slot (r.pull f l h).dirE.slot r.width

lemma pullP (t) :
    ((r.rigP t).pull f l.le).LIso ((r.pull f l h).rigP t) (.refl _) :=
  N.catalog.lIso_seat_pull (P := pinPanel (r.mark t)) f l (r.dirY.pinSlot _)
    ((r.pull f l h).dirY.pinSlot ((r.pull f l h).mark t)) r.width

lemma compatible_pull {g} (hg : r.Compatible g) :
    (r.pull f l h).Compatible ((Seen.pull b' f).map g) where
  valid := (hg.valid.pull f l.le).replace (r.pullC f l h) (r.pullC f l h)
  silt k := hg.silt (k.over b B f)

end Stage.Run
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.CoverM
