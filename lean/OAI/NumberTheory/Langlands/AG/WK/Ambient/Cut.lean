module

public import OAI.NumberTheory.Langlands.AG.EG
public import OAI.NumberTheory.Langlands.AG.MorphismsClosed

/-! # Base-changing the closed embedding to an affine point; lifting arrows
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.AG

open _root_.CategoryTheory Space
variable {k : Type} [Field k] {X Y : Space k} {G : GD X} {s : Set X.Pt}


namespace WK.Ambient

open Langlands

variable {W : Space k} {H : GD W} {u : W ⟶ X} {i : H.Map G u}
variable {A B C : CommAlgCat.{0} k} {x : X A} {y : X B} {z : X C}
variable {φ : A ⟶ B} {ψ : B ⟶ C}

variable (h : Ambient i s)

abbrev I (h : Ambient i s) (x : X A) := h.closed.ideal.val x

lemma edge_ge {x y : X A} {a} (e : G.Edge a x y) : h.I y ≤ h.I x := by
  obtain ⟨B,q,_,k⟩ := exists_quotient (h.I x)
  have b (t : X A) : h.I t ≤ h.I x ↔ ∃ z, u.app z = X.map q t := by
    rw [h.closed.defines.mem,QIdeal.naturality,ideal_map_bot_iff,k]
  rw [b]
  obtain ⟨z,f⟩ := (b x).mp le_rfl
  obtain ⟨b,g,_⟩ := h.cart.sq.exists_app _ z ((e.map q).src.trans f.symm)
  exact ⟨_,(i.tgt b).symm.trans ((congrArg _ g).trans (e.map q).tgt)⟩

lemma map_I (a : G.Step φ x y) : (h.I x).map φ.hom = h.I y :=
  (h.closed.ideal.naturality φ x).symm.trans
    (le_antisymm (h.edge_ge a.edge.inv) (h.edge_ge a.edge))

structure Cut (h : Ambient i s) (x : X A) where
  R : CommAlgCat.{0} k
  q : A ⟶ R
  pt : W R
  sq : IsPullback (ofPoint pt) (Spec.map q) u (ofPoint x)
  surj : Function.Surjective q
  ker : RingHom.ker q.hom = h.I x

def cut (h : Ambient i s) (x : X A) : Cut h x :=
  Classical.choice (by
    obtain ⟨R,q,b,c⟩ := exists_quotient (h.I x)
    obtain ⟨pt,p⟩ := h.closed.defines.exists_sq x q b c
    exact ⟨⟨R,q,pt,p,b,c⟩⟩)

abbrev R (h : Ambient i s) (x : X A) := (h.cut x).R
abbrev q (h : Ambient i s) (x : X A) := (h.cut x).q
abbrev pt (h : Ambient i s) (x : X A) := (h.cut x).pt

lemma pt_eq (x : X A) : u.app (h.pt x) = X.map (h.q x) x := by
  have e : u.app (W.map (𝟙 _) (h.pt x)) =
      X.map (h.q x ≫ 𝟙 _) x := (h.cut x).sq.w_app _
  rwa [W.map_id, Category.comp_id] at e

structure Lift (h : Ambient i s) (a : G.Step φ x y) where
  l : h.R x ⟶ h.R y
  step : H.Step l (h.pt x) (h.pt y)
  comm : h.q x ≫ l = φ ≫ h.q y
  image : i.arr.app step.val = G.arr.map (h.q y) a.val


def lift (h : Ambient i s) (a : G.Step φ x y) : h.Lift a :=
  Classical.choice (by
    obtain ⟨l,e⟩ := (ker_le_iff_factor (h.cut x).surj (φ ≫ h.q y)).mp (by
      rw [(h.cut x).ker]
      intro r hr
      apply show φ r ∈ RingHom.ker (h.cut y).q.hom from ?_
      rw [(h.cut y).ker, ← h.map_I a]
      exact Ideal.mem_map_of_mem _ hr)
    have t := a.edge.map (h.q y)
    obtain ⟨b,f,g⟩ := h.cart.sq.exists_app (G.arr.map (h.q y) a.val)
      (W.map l (h.pt x)) (by
        rw [t.src, u.naturality, pt_eq, ← X.map_comp, ← X.map_comp, e])
    refine ⟨⟨l,⟨b,g,?_⟩,e,f⟩⟩
    have := h.closed.defines.mono
    apply app_injective u
    rw [← i.tgt, f, t.tgt, pt_eq])

abbrev l (h : Ambient i s) (a : G.Step φ x y) := (h.lift a).l
abbrev step (h : Ambient i s) (a : G.Step φ x y) := (h.lift a).step

lemma stepImage (a : G.Step φ x y) :
    i.arr.app (h.step a).val = G.arr.map (h.q y) a.val := (h.lift a).image

lemma comm (a : G.Step φ x y) : h.q x ≫ h.l a = φ ≫ h.q y := (h.lift a).comm

lemma l_comp (a : G.Step φ x y) (b : G.Step ψ y z) :
    h.l a ≫ h.l b = h.l (a.trans b) := by
  have : Epi (h.q x) := by
    constructor
    intro _ _ _ e
    ext r
    obtain ⟨r,rfl⟩ := (h.cut x).surj r
    exact congrArg (· r) e
  apply (cancel_epi (h.q x)).mp
  rw [comm, ← Category.assoc, comm, Category.assoc, comm, Category.assoc]

include h in
lemma arr_inj : Function.Injective (i.arr.app (A := A)) := by
  have := h.closed.defines.mono
  have := h.cart.sq.flip.mono_snd_of_mono
  exact app_injective i.arr

lemma step_comp (a : G.Step φ x y) (b : G.Step ψ y z) :
    ((h.step a).trans (h.step b)).val = (h.step (a.trans b)).val := by
  apply h.arr_inj
  rw [stepImage]
  simp only [GD.Step.trans, i.comp, i.arr.naturality, G.map_comp, stepImage]
  apply G.comp_congr _ rfl
  rw [← G.arr.map_comp, ← G.arr.map_comp, comm]

/-- The projection viewed as a step. -/
def π (h : Ambient i s) (x : X A) : G.Step (h.q x) x (u.app (h.pt x)) :=
  G.step (h.pt_eq x).symm

lemma step_π (a : G.Step φ x y) :
    ((h.π x).trans ((h.step a).push i)).val = (a.trans (h.π y)).val := by
  simp only [GD.Step.trans, GD.Step.push, π, GD.step, ← G.id.naturality,
    GD.id_comp, GD.comp_id, stepImage]

lemma q_bij (x : W A) : Function.Bijective (h.q (u.app x)) :=
  ⟨(RingHom.injective_iff_ker_eq_bot (h.q (u.app x)).hom).mpr
    ((h.cut _).ker.trans ((h.closed.defines.mem _).mp ⟨x,rfl⟩)),
    (h.cut _).surj⟩

def j (h : Ambient i s) (x : W A) : H.Step (h.q (u.app x)) x (h.pt (u.app x)) :=
  H.step (by
    have := h.closed.defines.mono
    apply app_injective u
    rw [u.naturality,h.pt_eq])

lemma step_j {x : W A} {y : W B} (a : H.Step φ x y) :
    ((h.j x).trans (h.step (a.push i))).val = (a.trans (h.j y)).val := by
  simp only [GD.Step.trans,j,GD.step,← H.id.naturality,GD.id_comp,GD.comp_id]
  apply h.arr_inj
  rw [stepImage,i.arr.naturality]
  rfl

end WK.Ambient

end OAI.NumberTheory.Langlands.AG
