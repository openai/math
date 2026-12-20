module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.AbelianVarieties.Slice
public import OAI.AlgebraicGeometry.FunctionFieldBSD.PicardSchemes.Morph

/-!
# Picard classification of pairs
-/

@[expose] public noncomputable section

open CategoryTheory Limits _root_.AlgebraicGeometry
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore
open OAI.AlgebraicGeometry.FunctionFieldBSD.PicCore renaming over → par

namespace OAI.NumberTheory.Transcendence.AGp

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularPeriods

variable {k : Type} [Field k]
  {A B D : AGp (Sp k)}
  {X : Scheme} {s : X ⟶ Sp k}
  {T : Over (Sp k)}

attribute [local implicit_reducible] SFT.prod

namespace Bi

abbrev Rep (P : Bi A D) := RepresentsZero A.alg A.zeroHom D P

variable (P : Bi A D)

lemma picMap_ev (y : Sec D T.hom) (x : Sec A s) (t : X ⟶ T.left) (w : t ≫ T.hom = s) :
    (pullback.lift x.hom t (x.over.trans w.symm)).picMap (ev D (X := A.alg) P T y)
      = P.eval x (Sec.pull t w y) := by
  rw [ev, specializeLine, Scheme.Hom.picMap_picMap, eval, Sec.hom_tup]
  suffices pullback.lift x.hom t (x.over.trans w.symm) ≫ changeParam A.alg (secOver D T y)
      = pullback.lift x.hom (Sec.pull t w y).hom (x.over.trans (Sec.over _).symm) from
    congrArg (fun g => Scheme.Hom.picMap g P) this
  unfold changeParam
  apply pullback.hom_ext
  · erw [Category.assoc,pullback.lift_fst,pullback.lift_fst,pullback.lift_fst]
  · erw [Category.assoc,pullback.lift_snd,pullback.lift_snd_assoc,pullback.lift_snd]; rfl

private lemma lines_ext {p q : Lines A.alg T}
    (h : ∀ {X : Scheme} {s : X ⟶ Sp k} (x : Sec A s) (t : X ⟶ T.left) (w : t ≫ T.hom = s),
      (pullback.lift x.hom t (x.over.trans w.symm)).picMap p =
        (pullback.lift x.hom t (x.over.trans w.symm)).picMap q) :
    p = q := by
  have := h ⟨pullback.fst _ _,pullback.condition⟩ (pullback.snd _ _) rfl
  simpa using this

lemma sameRow_ev (y z : Sec D T.hom) :
    P.SameRow y z ↔ ev D (X := A.alg) P T y = ev D (X := A.alg) P T z := by
  constructor
  · intro h
    exact lines_ext fun x t w => (P.picMap_ev ..).trans ((h t w x).trans (P.picMap_ev ..).symm)
  · intro h X s t w x
    rw [← picMap_ev, ← picMap_ev, h]

lemma based_iff :
    Based A.alg A.zeroHom (T := par D.alg) P ↔
      ∀ {X : Scheme} {s : X ⟶ Sp k} (y : Sec D s), P.eval 0 y = 0 := by
  have e : Based A.alg A.zeroHom (T := par D.alg) P ↔
      P.eval 0 (Sec.identity D) = 0 := by rw [eval,Sec.hom_tup]; rfl
  rw [e]
  refine ⟨fun h _ _ y => ?_, fun h => h _⟩
  have := P.picMap_eval 0 (Sec.identity D) y.hom y.over
  rw [h,map_zero,map_zero,Sec.pull_identity] at this
  exact this.symm

lemma neutral [GeometricallyConnected D.alg.π] (h : P.eval (Sec.identity A) 0 = 0) :
    Neutral A.alg (T := par D.alg) P := by
  rw [eval,Sec.hom_tup] at h
  exact neutral_of_conn (y := D.zeroHom) h

lemma eval_ev (x : Sec A s) (y : Sec D s) :
    P.eval x y =
      (pullback.lift x.hom (𝟙 X) (x.over.trans (Category.id_comp _).symm)).picMap
        (ev D (X := A.alg) P (Over.mk s) y) :=
  ((P.picMap_ev (T := Over.mk s) y x _ (Category.id_comp s)).trans (congrArg (P.eval x) (Sec.pull_id y))).symm

lemma primitive_iff :
    IsPrimitive D (X := A.alg) P ↔
      ∀ {X : Scheme} {s : X ⟶ Sp k} (x : Sec A s) (y z : Sec D s),
        P.eval x (y+z) = P.eval x y + P.eval x z := by
  rw [isPrimitive_iff]
  constructor
  · intro h X s x y z
    rw [P.eval_ev, P.eval_ev x y, P.eval_ev x z, h,map_add]
  · intro h T y z
    apply lines_ext
    intro X s x t w
    rw [P.picMap_ev (y+z) x t w,map_add,map_add,P.picMap_ev y x t w,P.picMap_ev z x t w,h]

lemma pull_right (g : B ⟶ D) :
    P.pull (𝟙 _) g = specializeLine A.alg (toOver g.alg) P := by
  rw [pull,prodMap_alg,id_alg,SFT.prodMap,Category.comp_id]
  suffices (SFT.pair (A.alg.fst B.alg) (A.alg.snd B.alg ≫ g.alg)).hom =
      changeParam A.alg (toOver g.alg) from congrArg (fun f => Scheme.Hom.picMap f P) this
  apply pullback.hom_ext
  · erw [changeParam,pullback.lift_fst]
    exact congrArg SFT.Hom.hom (SFT.pair_fst ..)
  · erw [changeParam,pullback.lift_snd]
    exact congrArg SFT.Hom.hom (SFT.pair_snd ..)

namespace Rep

variable {P : Bi A D} (r : P.Rep)

include r

lemma faithful : P.Faithful :=
  fun {_ s} _ _ h => r.evaluate_injective (Over.mk s) ((P.sameRow_ev ..).mp h)

lemma zero_left (y : Sec D s) : P.eval 0 y = 0 := P.based_iff.mp r.based y

lemma add_right (x : Sec A s) (y z : Sec D s) :
    P.eval x (y+z) = P.eval x y + P.eval x z :=
  P.primitive_iff.mp r.primitive x y z

lemma zero_right (x : Sec A s) : P.eval x 0 = 0 := by
  simpa using r.add_right x 0 0

lemma universal [GeometricallyConnected B.alg.π] (Q : Bi A B) (hQ : IsBi A B Q) :
    ∃! g : B ⟶ D, P.pull (𝟙 _) g = Q := by
  obtain ⟨g,e⟩ := r.exists_morphism (Q.neutral (hQ.zero_right _))
    (Q.based_iff.mpr hQ.zero_left) (Q.primitive_iff.mpr hQ.add_right)
  exact ⟨g,(P.pull_right _).trans e,fun f h =>
    r.hom_ext ((P.pull_right _).symm.trans (h.trans e.symm))⟩

lemma base_field {K : Type} [Field K] {u : Sp K ⟶ Sp k} {A' D' : AGp (Sp K)}
    (a : Cart u A' A) (d : Cart u D' D) : (P.base a d).Rep := by
  have e := congrArg Sec.hom (map_zero (Sec.cart a (Category.id_comp _)))
  change (𝟙 _ ≫ A'.zeroHom.hom) ≫ _ = _ at e
  rw [Category.id_comp] at e
  exact r.base a.alg d e

lemma pull_right_iff (i : B ⟶ D) :
    (P.pull (𝟙 _) i).Rep ↔ IsIso i := by
  constructor
  · intro h
    refine Compatible.isIso_id ?_ h r
    rw [Compatible,restrictLine_id]
    exact (P.pull_right i).symm
  · intro _
    have e : P.pull (𝟙 _) i = P.base (.id _) (.ofIso (asIso i)) := by
      apply ext; intros
      rw [eval_base _ _ _ (Category.comp_id _), Sec.cart_id, eval_pull, Sec.map_id]
      rfl
    rw [e]
    exact r.base_field ..

end Rep
end Bi

public lemma IsDual.faithful {P : Bi A D} (h : IsDual A D P) : P.Faithful :=
  Bi.Rep.faithful h.rep

end OAI.NumberTheory.Transcendence.AGp
