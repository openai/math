module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Biextensions.Bend
public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.IntegralFrame
public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.Coordinates
public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Bi

/-!
# Line classes and biextensions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp CategoryTheory _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

variable {k : Type} [CommRing k] {X Y X' Y' : AGp (Sp k)}

def Biext.pic (B : Biext X Y) : Bi X Y :=
  (X.prod Y).alg.X.pic B.L

lemma Biext.pull_pic (B : Biext X Y) (f : X' ⟶ X) (g : Y' ⟶ Y) :
    (B.pull f g).pic = B.pic.pull f g := rfl

lemma Biext.flip_pic (B : Biext X Y) : B.flip.pic = B.pic.swap := rfl

lemma Biext.base_pic {k₀ : Type} [CommRing k₀] {u : Sp k₀ ⟶ Sp k}
    {X₀ Y₀ : AGp (Sp k₀)} (B : Biext X Y) (a : Cart u X₀ X) (b : Cart u Y₀ Y) :
    (B.base a b).pic = B.pic.base a b := rfl

private lemma universal_zero {P : Bi X Y} :
    P = 0 ↔ ∀ {T : Scheme} {s : T ⟶ Sp k} (x : Sec X s) (y : Sec Y s), P.eval x y = 0 := by
  constructor
  · rintro rfl; intros; simp [Bi.eval]
  · intro h
    let a := Sec.identity (X.prod Y)
    simpa [Bi.eval,a] using h (Sec.map (fst ..) a) (Sec.map (snd ..) a)

variable {T : Scheme} {s : T ⟶ Sp k}

private lemma eval_pull (P : Bi X Y) (f : X' ⟶ X) (g : Y' ⟶ Y)
    (x : Sec X' s) (y : Sec Y' s) :
    (P.pull f g).eval x y = P.eval (Sec.map f x) (Sec.map g y) := by
  rw [Bi.eval,Bi.pull,Bi.eval, Scheme.Hom.picMap_picMap,
    ← Sec.map_prodMap_tup, Sec.map_hom]

private lemma eval_swap (P : Bi X Y) (y : Sec Y s) (x : Sec X s) :
    P.swap.eval y x = P.eval x y := by
  have e : Sec.map (pair (snd Y X) (fst Y X)) (y.tup x) = x.tup y := by
    simp [Sec.map_pair]
  rw [Bi.eval,Bi.swap,Bi.eval, Scheme.Hom.picMap_picMap,
    ← e, Sec.map_hom]

private def classOf (L : Paper X Y) : Bi X Y := (X.prod Y).alg.X.pic L

private lemma combine_iff (L : Paper X Y) :
    (combine L).Isomorphic 1 ↔
      ∀ {T : Scheme} {s : T ⟶ Sp k} (x x' : Sec X s) (y : Sec Y s),
        (classOf L).eval (x + x') y = (classOf L).eval x y + (classOf L).eval x' y := by
  let P := classOf L
  let Q := classOf (combine L)
  rw [← Scheme.pic_eq_zero]
  change Q = 0 ↔ _
  rw [universal_zero]
  have hq {T : Scheme} {s : T ⟶ Sp k} (x x' : Sec X s) (y : Sec Y s) :
      Q.eval (x.tup x') y = 0 ↔ P.eval (x + x') y = P.eval x y + P.eval x' y := by
    have h : Q = P.pull (fst X X + snd X X) (𝟙 Y) -
        P.pull (fst X X) (𝟙 Y) - P.pull (snd X X) (𝟙 Y) := rfl
    rw [h, Bi.eval, map_sub,map_sub]
    simp only [← Bi.eval.eq_def, eval_pull, Sec.map_addHom, Sec.map_fst_tup, Sec.map_snd_tup,
      Sec.map_id, sub_sub, sub_eq_zero]
  constructor
  · intro h _ _ x x' y; exact (hq _ _ _).mp (h (x.tup x') y)
  · intro h _ _ z y
    rw [← Sec.tup_fst_snd z,hq]; apply h

private lemma isBi_iff (L : Paper X Y) :
    IsBi X Y (classOf L) ↔ (combine L).Isomorphic 1 ∧ (combine (flop L)).Isomorphic 1 := by
  have e : classOf (flop L) = (classOf L).swap := rfl
  simp only [combine_iff,e,eval_swap]
  exact ⟨fun h => ⟨h.add_left, fun _ _ _ => h.add_right ..⟩,
    fun h => ⟨h.1, fun _ _ _ => h.2 ..⟩⟩

variable [IsLocallyNoetherian (Sp k)]

lemma Biext.isBi (B : Biext X Y) : IsBi X Y B.pic :=
  (isBi_iff B.L).mpr ⟨B.adds,B.flip.adds⟩

lemma SBend.pic {B : Biext X Y} {C : Biext X' Y'} {f : X ⟶ X'} {g : Y' ⟶ Y}
    (σ : SBend B C f g) :
    B.pic.pull (𝟙 X) g = C.pic.pull f (𝟙 Y') := by
  rw [← Biext.pull_pic, ← Biext.pull_pic,Biext.pic,Biext.pic, Scheme.pic_eq]
  exact σ.gauge.iso

omit [IsLocallyNoetherian (Sp k)] in
private lemma axes {L : Paper X Y} (h : IsBi X Y (classOf L)) :
    OnAxes L := by
  constructor
  · have z := h.add_right (Sec.identity X) 0 0
    rw [add_zero] at z
    have e := (add_left_cancel ((z.symm).trans (add_zero _).symm))
    rw [Bi.eval, Sec.tup, map_zero, add_zero, Sec.map_hom, Sec.identity_hom,
      Category.id_comp] at e
    exact Scheme.pic_eq_zero _ |>.mp e
  · have z := h.add_left 0 0 (Sec.identity Y)
    rw [add_zero] at z
    have e := (add_left_cancel ((z.symm).trans (add_zero _).symm))
    rw [Bi.eval, Sec.tup, map_zero, zero_add, Sec.map_hom, Sec.identity_hom,
      Category.id_comp] at e
    exact Scheme.pic_eq_zero _ |>.mp e

variable {Q : AGp (Sp k) → Prop}

lemma SolidFamily.exists_biext (q : SolidFamily Q) (hx : Q X) (hy : Q Y)
    {P : Bi X Y} (h : IsBi X Y P) :
    ∃ B : Biext X Y, B.pic = P := by
  obtain ⟨L, rfl⟩ := (X.prod Y).alg.X.pic_surjective P
  have ha := axes (L := L) h
  have he : classOf (trimLine L) = _ := Scheme.pic_eq _ |>.mpr ha.trim
  obtain ⟨hl,hr⟩ := (isBi_iff (trimLine L)).mp (by rwa [he])
  obtain ⟨B,hB⟩ := exists_bi q hx hy (axial_trim L) hl hr
  exact ⟨B,by rw [Biext.pic,hB]; exact he⟩

lemma SolidFamily.exists_bend (q : SolidFamily Q) (hx : Q X) (hy : Q Y')
    {B : Biext X Y} {C : Biext X' Y'} {f : X ⟶ X'} {g : Y' ⟶ Y}
    (h : B.pic.pull (𝟙 X) g = C.pic.pull f (𝟙 Y')) :
    Nonempty (SBend B C f g) := by
  rw [← Biext.pull_pic, ← Biext.pull_pic,Biext.pic,Biext.pic, Scheme.pic_eq] at h
  obtain ⟨σ⟩ := (Gauge.iff q hx hy).mpr h
  exact ⟨.ofGauge σ⟩

omit [IsLocallyNoetherian (Sp k)]

namespace Depot

lemma comp_cutMap (x : X.ratPt) (a : Sec X s) (b : Sec Y s)
    (ha : a.hom = s ≫ x.val.hom) :
    b.hom ≫ cutMap x Y = (a.tup b).hom := by
  apply Scheme.Hom.ext_pt
  intro R _ t
  rw [Scheme.pt.pt_comp, ← Sec.atPt_val t rfl b, cutMap_pt,
      ← Sec.atPt_val t rfl (a.tup b), Sec.atPt_tup]
  have e : Sec.atPt t rfl a = X.ratMap _ x := by
    apply AGp.pt.ext
    rw [Sec.atPt_val,ha,Scheme.pt.pt_comp, val_ratMap,
        ← Scheme.pt.pt_hom, Sp.pt_toRingHom]
  rw [e]

end Depot

lemma Biext.pic_cut (B : Biext X Y) (x : X.ratPt) (a : Sec X s) (b : Sec Y s)
    (ha : a.hom = s ≫ x.val.hom) :
    b.hom.picMap (Y.alg.X.pic (Depot.cut B.L x)) = B.pic.eval a b := by
  rw [Bi.eval, ← Depot.comp_cutMap x a b ha, ← Scheme.Hom.picMap_picMap]
  rfl

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
