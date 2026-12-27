module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.FaceView
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Jumps
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Plant

/-! # Certifying an analytic plant from uniform moment estimates and a cube comparison -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open BSDSpec.Ports
open scoped ENNReal

namespace BSD.P4.Spec
open Depth P3.Vol _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound


open JumpBridge Relative P3
open scoped TensorProduct

variable (R : Context) {S : Finset Nat.Primes}

structure Certificate
    (F : Entries S ⥤ Test ⥤ (dock R).Obj)
    (A : Entries S ⥤ Paired.Pair (dock R).Obj ℤ) : Prop where
  constant {X Y} (f : X ⟶ Y) (t) : (dock R).Constant ((F.map f).app t)
  ready (X) : ReadyPair R (A.obj X)
  ticking {X Y} (f : X ⟶ Y) : Ticking R 0 0 (A.map f).f

namespace Certificate

variable {R}

section

abbrev freeze (R : Context) : (dock R).Obj ⥤ (dock R).Obj :=
  EntCat.head _ ⋙ EntCat.static _

lemma constant_iff {X Y : (dock R).Obj} (f : X ⟶ Y) :
    (dock R).Constant f ↔ (freeze R).map f = f := Iff.rfl

lemma acts {Q R' : Paired.Pair (dock R).Obj ℤ} (b : Q ⟶ R') (hb : Ticking R 0 0 b.f) :
    (promote (dock R) Q).Acts (promote (dock R) R') b.f where
  a := b.comm.a
  b := b.comm.b
  c := b.comm.c
  p := b.comm.p
  delay := ((ticking_iff R le_rfl _).mp hb).2.2
  constant i := (hb.pinned i).back

lemma ready_mask {Q : Paired.Pair (dock R).Obj ℤ} (h : ReadyPair R Q)
    {b : Q ⟶ Q} (hb : Ticking R 0 0 b.f) (sq : b ≫ b = b) :
    ReadyPair R (Q.mask b sq) := by
  obtain ⟨k,hk⟩ := h.ticks
  refine ⟨h.nonneg,h.zero,h.slender,k,fun t => ?_⟩
  simp only [Paired.Pair.mask_sub_get]
  exact hb.pre (hk t)

end

variable {F : Entries S ⥤ Test ⥤ (dock R).Obj} [F.Additive]
variable {A : Entries S ⥤ Paired.Pair (dock R).Obj ℤ} [A.Additive]
variable (h : Certificate R F A)
include h

omit [A.Additive] in
lemma star_act (X Y : Entries S) (f : Tx X.obj.obj Y.obj.obj) (t) :
    (dock R).Constant ((act F X Y f).app t) := by
  rw [constant_iff]
  induction f using _root_.TensorProduct.inductionOn with
  | add _ _ ih ik => rw [map_add,NatTrans.app_add,Functor.map_add,ih,ik]
  | tmul z g =>
    have := (constant_iff _).mp (h.constant (includeMap X Y g) t)
    rw [act_tmul,NatTrans.app_smul,Functor.map_smul,this]

omit h in
lemma ticking_act (tk : ∀ {X Y} (f : X ⟶ Y), Ticking R 0 0 (A.map f).f)
    (X Y : Entries S) (f : Tx X.obj.obj Y.obj.obj) :
    Ticking R 0 0 (act A X Y f).f := by
  induction f using _root_.TensorProduct.inductionOn with
  | add _ _ ih ik => rw [map_add]; exact ih.add ik
  | tmul z g => rw [act_tmul]; exact (tk _).smul_const z

theorem plant_exact
    (compare : ∀ (C : Type 1) [LargeCategory C] [Abelian C] [HasLimits C]
      (H : (dock R).Obj ⥤ C) [H.Additive],
      ∃ v : ∀ X, Gaze (F.obj X) (A.obj X) H,
        ∀ X Y f, (v X).Mirrors (v Y) (act F X Y f) (act A X Y f)) :
    (plantOf (dock R) F A).Exact where
  star_add X Y f g := (act F X Y).map_add _ _
  star_smul X Y z f := (act F X Y).map_smul _ _
  star_stack X Y Z g f := act_comp F X Y Z g f
  star_eye X := act_id F X
  star_arrow X Y f := (act_tmul F X Y 1 f.hom.hom).trans (one_smul ..)
  star_constant := h.star_act
  lane_add X Y f g n := congrArg (fun b : A.obj X ⟶ _ => b.f n) ((act A X Y).map_add _ _)
  lane_smul X Y z f n := congrArg (fun b : A.obj X ⟶ _ => b.f n) ((act A X Y).map_smul _ _)
  lane_stack X Y Z g f n := congrArg (fun b : A.obj X ⟶ _ => b.f n) (act_comp A X Y Z g f)
  lane_eye X n := congrArg (fun b : A.obj X ⟶ _ => b.f n) (act_id A X)
  joint := {
    acts := fun X Y f => acts _ (ticking_act h.ticking X Y f)
    compare := fun C _ _ _ H _ => by
      obtain ⟨v,hv⟩ := compare C H
      exact ⟨fun X => (v X).cube, fun X => readP _ (A.obj X) H,
        fun X => (v X).iso, fun X Y f =>
        ⟨Cubes.cubeMap ..,readMap (act A X Y f),hv X Y f⟩⟩
  }
  masks X f hf := masks _ (acts _ (ticking_act h.ticking X X f))
  models X f hf := models (act_sq F X hf) (act_sq A X hf)
    ((jumps_iff ..).mpr (ready_mask (h.ready X) (ticking_act h.ticking X X f) (act_sq A X hf))) (by
      intro C _ _ _ H _
      obtain ⟨v,hv⟩ := compare C H
      exact ⟨v X,hv X X f⟩)
  mask_eye X hx := by
    change promote _ ((A.obj X).mask _ (act_sq A X (b := 1 ⊗ₜ 𝟙 _) hx)) =
      promote _ (A.obj X)
    simp only [act_id,Paired.Pair.mask_id]

end Certificate


open OpenPort

variable {R}

lemma beaconPair {A : Entries S ⥤ Paired.Pair (PMCat (Ban ℝ R.R.P.up)) ℤ}
    (h : Beacon A) (X : Entries S) :
    ReadyPair R ((shine A).obj X) where
  zero := h.ready.zero X
  nonneg := h.nonneg X
  slender := (h.slender X).beam
  ticks := by
    obtain ⟨b,hb⟩ := h.ticks X
    refine ⟨b,fun t => (hb t).beam.congr fun i => ?_⟩
    have e : ((shine A).obj X).blocks - Paired.Blocks.basic _ =
        ((A.obj X).blocks - Paired.Blocks.basic _).map (beam _) := by
      rw [Paired.Blocks.map_sub, Paired.Blocks.map_basic]
      rfl
    exact congrArg MatSystem.Hom.mat
      ((Paired.Blocks.map_get ..).symm.trans (congrArg (fun w => w.get t i) e.symm))

end BSD.P4.Spec

end OAI.NumberTheory.BirchSwinnertonDyer
