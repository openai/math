module

public import OAI.NumberTheory.Langlands.AG.Wing.Foot
public import OAI.NumberTheory.Langlands.AG.Actor
public import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp.Air.Linearize
import OAI.NumberTheory.Langlands.AG.EStamp.EDiv

/-! # Equivariance of perfected wings

Works with any compatible actions on the strict and center pieces.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.Wing.Fire

open Langlands
open QC Space perfection GD

variable {k : Type} [Field k] {X T : Space k} {ι : Type}
variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
variable {u : Stem X ι} {F : Fire p u T} {G : GD T}

/-- Data for an action with linearization. -/
structure Torch (F : Fire p u T) (G : GD T) where
  airy : G.Airy
  blowup : IsBlowup F.w.ideal F.π
  ideal : G.Surcharge F.w.ideal
  scalar : F.δ.pull G.src = F.δ.pull G.tgt
  act : G.Action F.π

def torch (g : G.Airy) (h : IsBlowup F.w.ideal F.π)
    (s : G.Surcharge F.w.ideal) (d : F.δ.pull G.src = F.δ.pull G.tgt) :
    F.Torch G :=
  ⟨g,h,s,d,h.action' g s⟩

namespace Torch

variable (L : F.Torch G)

lemma air : F.stamp.Air L.act.gd :=
  ⟨L.blowup.domain, L.airy.action _, F.ideal_stamp.symm ▸ L.blowup.dense,
    F.ideal_stamp.symm ▸ L.ideal.keeps L.airy _ L.blowup.domain L.blowup.principal⟩


section
variable [StampAPI]

def stamp : EStamp L.act.gd := L.air.linearize

lemma b_invariant {A} {x y : F.Y A} {a} (i : L.act.gd.Edge a x y) :
    L.stamp.L.sheaf.act i (F.b.eval x) = F.b.eval y := by
  let d : EQC.unit G ⟶ EQC.unit G := ⟨F.δ.hom, by
    rintro A x y a ⟨rfl,rfl⟩ z
    exact congrArg (fun s => QC.Hom.app s.hom a z) L.scalar.symm⟩
  have e : F.b.hom ≫ L.stamp.e.hom = ((EQC.pull L.act.map).map d).hom := by
    change F.b.hom ≫ F.e = (F.δ.pull F.π).hom
    rw [← F.eb]
    exact (Sec.hom_map F.e F.b).symm
  have h : F.b.hom.app y 1 = L.stamp.L.sheaf.act i (F.b.hom.app x 1) :=
    EStamp.equivariant (s := L.stamp) L.air F.b.hom ((EQC.pull L.act.map).map d) e i (1 : A)
  simp only [Sec.hom_app, one_smul] at h
  exact h.symm

end
end Torch

set_option backward.isDefEq.respectTransparency.types false in
lemma sp_ideal (F : Fire p u T) :
    F.w.ideal.pull F.sp = u.ideal.pull (proj p X) := by
  refine QIdeal.ext fun a => ?_
  simp only [Stem.ideal, QIdeal.pull_span, QIdeal.val_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨(_|i),rfl⟩ <;> dsimp only
    · rw [F.none_sp]; exact Ideal.zero_mem _
    · rw [F.some_sp]; exact Ideal.subset_span ⟨i,rfl⟩
  · rw [Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    dsimp only
    erw [← F.some_sp i]
    exact Ideal.subset_span ⟨some i,rfl⟩


lemma _root_.OAI.NumberTheory.Langlands.AG.GD.existsActionJoint
    {Q C Y : Space k} {c : C ⟶ X} {y : Y ⟶ T} {r : Q ⟶ Y} {q : Q ⟶ C} {x : X ⟶ T}
    (sq : IsPullback r q y (c ≫ x)) {H : GD X} (m : Map H G x) (A : H.Action c)
    (B : G.Action y) {f : Q ⟶ X} (ef : f = q ≫ c) :
    ∃ D : H.Action f, D.Equivariant A (GD.refl H) q ∧ D.Equivariant B m r := by
  subst f
  have flip {R} (a : H.arr R) (b : Q R) (h : H.src.app a = (q ≫ c).app b) :
      G.src.app (m.arr.app a) = y.app (r.app b) := by rw [m.src, h, sq.w_app]; rfl
  have lift {R} (a : H.arr R) (b : Q R) (h : H.src.app a = (q ≫ c).app b) :
      ∃ d, r.app d = B.act _ _ (flip a b h) ∧ q.app d = A.act a (q.app b) h :=
    sq.exists_app _ _ (by simp)
  choose act ar aq using @lift
  have af {R} (a : H.arr R) b h : (q ≫ c).app (act a b h) = H.tgt.app a := by simp [aq]
  refine ⟨⟨act, af, ?_, ?_, ?_⟩, ⟨fun _ => rfl, aq⟩, ⟨sq.w_app, ar⟩⟩

  · intro R R' φ a b h
    apply sq.app_ext
    · rw [r.naturality, ar, ar, ← B.act_map]
      exact B.act_congr (m.arr.naturality ..) (r.naturality ..)
    · rw [q.naturality, aq, aq, ← A.act_map]
      exact A.act_congr rfl (q.naturality ..)
  · intro R a b h
    apply sq.app_ext
    · rw [ar]
      refine (B.act_congr (m.map_id a) rfl).trans (B.act_id _ _ ?_)
      rw [← m.map_id]; exact flip _ _ h
    · rw [aq, A.act_id]
  · intro R a a' b ha h
    apply sq.app_ext
    · rw [ar, ar]
      refine (B.act_congr (m.comp a a' ha) rfl).trans ((B.act_comp _ _ _ _ (flip a b h)).trans ?_)
      exact B.act_congr rfl (ar ..).symm
    · rw [aq, aq]
      exact (A.act_comp _ _ _ _ h).trans (A.act_congr rfl (aq ..).symm)

namespace Torch
variable (L : F.Torch G) {H : GD (X.perfection p)} (m : Map H G F.sp)

lemma strict (A : H.Action (u.s.perfection p)) (h : H.Airy)
    (bl : IsBlowup (u.ideal.pull (proj p X)) (u.s.perfection p)) :
    A.Equivariant L.act m F.rs := by
  apply L.blowup.equivariant' L.ideal A _ _ _ F.rs_π bl.domain h
  rw [QIdeal.pull_comp,F.sp_ideal]
  exact bl.dense

lemma liftQ (A : H.Action (u.c.perfection p)) (hf : F.Foot) :
    ∃ D : H.Action (u.q.perfection p ≫ u.c.perfection p),
      D.Equivariant A (GD.refl H) (u.q.perfection p) ∧
      D.Equivariant L.act m F.rq :=
  GD.existsActionJoint hf.rq_isPullback m A L.act rfl

end Torch
end OAI.NumberTheory.Langlands.AG.Wing.Fire

