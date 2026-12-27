module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Scrap.Drive
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Scrap.FaceCube

/-! # The explicit cube projection by reading from finite strips -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSDSpec.Ports
open scoped ENNReal

namespace BSD.P4.Spec
open Depth P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound


namespace Scrap.Driver

open P3 Rope

variable {R : Context} {S : Finset Nat.Primes} {P : Config} {A : Ensemble R S}
variable {C : Type 1} [LargeCategory C] [Abelian C]

private lemma unshift {T X Y : C} {W : ℤ → C}
    {k n : ℤ} (e : k = n) (f : T ⟶ X) (a : X ⟶ W k) (b : X ⟶ Y) :
    f ≫ biprod.lift a b ≫ eqToHom (congrArg (fun i => W i ⊞ Y) e) =
      biprod.lift (f ≫ a ≫ eqToHom (congrArg W e)) (f ≫ b) := by
  subst k
  ext <;> simp

variable (m : Driver P A) (H : (dock R).Obj ⥤ C) [H.Additive]
variable (x : Entries S)

lemma map_pen {d e} (g : Grid P 1 d 0 e) (j : (strip P 1 d).I) :
    H.map (m.pen x g j) =
    ((m.sys x).map H).inv (glaze j.2) ≫
      ∑ i, ((m.sys x).map H).run g j.1 i ≫ ((m.lines x).map H).give _ i := by
  simp only [pen,Functor.map_comp,Functor.map_sum,Sys.map_run]
  rfl

variable [A.Additive]

abbrev page : (m.flower.ambient x).Reading H :=
  reading ..

lemma glazed_read (n : ℤ) (j : (strip P 1 (n+1)).I) :
    ((m.sys x).map H).inv (glaze j.2) ≫
        (program P).read ((m.lines x).map H) (Paired.std _) (n+1) j.1 ≫
        ((m.page H x).chart n).hom =
      biprod.lift (H.map ((m.read n).echo x j)) (H.map ((m.read n).head x j)) := by
  rw [Script.read]
  dsimp only [read]
  erw [H.map_comp,eqToHom_map,m.map_pen,m.map_pen,Category.assoc]
  erw [BinSum.std_lift]
  exact unshift (W := fun i => H.obj ((A.obj x).R i)) (add_sub_cancel_right ..) _ _ _

variable [HasLimitsOfSize.{0,0} C]
variable (F : Expansion ((m.laws x).map H))

abbrev specimen : Cube (m.flower.system.obj x) H :=
  faceCube H _ (F.restrict (domain P) (.short _ (by norm_num)) (fits P))

lemma probe (n : ℤ) (i : Center (n+1)) :
    F.probe 1 (n+1) i =
    ∑ k : Key (P.cell 1 (n+1) i),
      (m.specimen H x F).proj (glass k) (Finset.Subset.refl (Relay.initial (n+1))) ≫
        ((m.sys x).map H).inv (glaze k) := by
  calc
    _ = F.probe 1 (n+1) i ≫
          ∑ k : Key (P.cell 1 (n+1) i),
            ((m.sys x).map H).arr (glaze k).le ≫ ((m.sys x).map H).inv (glaze k) := by
      rw [sum_glass _ ((m.laws x).map H),Category.comp_id]
    _ = _ := by
      rw [Preadditive.comp_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      exact F.eval_arr_assoc Finset.Subset.rfl (glaze k).le _

abbrev publish : (m.specimen H x F).chain ⟶ (m.page H x).chain :=
  (m.toMuster.prediction H F).projection

lemma publish_read (n : ℤ) :
    (m.publish H x F).f (n+1) ≫ ((m.page H x).chart n).hom =
    ∑ j : (strip P 1 (n+1)).I,
      (m.specimen H x F).π (n+1) (Relay.initial (n+1)) ≫
        (m.specimen H x F).proj (glass j.2) Finset.Subset.rfl ≫
        biprod.lift (H.map ((m.read n).echo x j)) (H.map ((m.read n).head x j)) := by
  erw [publish,Script.Prediction.projection_f,Script.project,Script.row,
    Category.assoc,Preadditive.sum_comp,Preadditive.comp_sum,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [Category.assoc (F.probe ..), probe,Preadditive.sum_comp,Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  erw [← glazed_read, Category.assoc ((m.specimen H x F).proj ..)]
  rfl

theorem extraction : m.flower.Extraction where
  pulls n := ⟨m.pull n⟩
  perturbations := m.deltas
  comparison := by
    refine ⟨m.read,fun x _ _ _ _ H _ => ?_⟩
    let F := Stars.FaceLimit.chosen (domain P) ((m.laws x).map H).toLaws.subdivision
    refine ⟨_,_,m.publish H x F,?_,m.publish_read H x F⟩
    exact inferInstanceAs (QuasiIso (m.toMuster.prediction H F).projection)


variable {x} {y : Entries S} (G : Expansion ((m.laws y).map H))
variable (f : Tx x.obj.obj y.obj.obj)

omit [H.Additive] [HasLimitsOfSize.{0,0} C] in
lemma cell (n) (j : (strip P 1 (n+1)).I) :
    biprod.lift (H.map ((m.read n).echo x j)) (H.map ((m.read n).head x j)) ≫
      biprod.map (H.map (m.flower.lane x y f n)) (H.map (m.flower.lane x y f (n+1))) =
    H.map ((m.flower.star x y f).app (glass j.2)) ≫
      biprod.lift (H.map ((m.read n).echo y j)) (H.map ((m.read n).head y j)) := by
  ext
  · erw [Category.assoc,biprod.map_fst,biprod.lift_fst_assoc,
      Category.assoc,biprod.lift_fst,← H.map_comp,← H.map_comp]
    exact congrArg H.map ((m.read n).natural x y f j).1
  · erw [Category.assoc,biprod.map_snd,biprod.lift_snd_assoc,
      Category.assoc,biprod.lift_snd,← H.map_comp,← H.map_comp]
    exact congrArg H.map ((m.read n).natural x y f j).2

open HomologicalComplex

lemma natural :
    Cubes.arr (m.specimen H x F) (m.specimen H y G) (m.flower.star x y f) ≫ m.publish H y G =
      m.publish H x F ≫ (readMap (H := H) (Relative.act A x y f)).map := by
  ext i
  obtain ⟨n,rfl⟩ : ∃ n, i = n+1 := ⟨i-1,by omega⟩
  erw [← cancel_mono ((m.page H y).chart n).hom,comp_f,comp_f,Category.assoc,
    publish_read,Category.assoc,← Iso.hom_inv_id_assoc ((m.page H x).chart n)
      ((readMap (Relative.act A x y f)).map.f (n+1) ≫ ((m.page H y).chart n).hom),
    Pair.Reading.Map.term, ← Category.assoc,
    publish_read, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [Category.assoc ((m.specimen H x F).π ..), Category.assoc ((m.specimen H x F).proj ..),
    cell, ← Category.assoc ((m.specimen H y G).π ..),← Category.assoc,
    Cubes.arr_read, Category.assoc, Category.assoc]

local instance publish_quasiIso : QuasiIso (m.publish H x F) :=
  inferInstanceAs (QuasiIso (m.toMuster.prediction H F).projection)

theorem plant_exact (c : Certificate R m.frame A) : m.flower.Exact := by
  apply c.plant_exact
  intro C _ _ _ H _
  let F x := Stars.FaceLimit.chosen (domain P) ((m.laws x).map H).toLaws.subdivision
  refine ⟨fun x => ⟨m.specimen H x (F x),
    fun n =>
      let e := asIso (homologyMap (m.publish H x (F x)) n)
      e⟩, ?_⟩
  intro x y f n
  have k := congrArg (fun p => homologyMap p n) (m.natural H (F x) (F y) f)
  erw [homologyMap_comp,homologyMap_comp] at k
  exact k

end Scrap.Driver
end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
