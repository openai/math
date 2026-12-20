module
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Domain
public import OAI.NumberTheory.BSD.RADCOM.C04.Wall.Typed
public import OAI.NumberTheory.BSD.RADCOM.Cat.Wt

/-!
# Basic wall API
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.WallRep
open Sheet Sheet.Arr Sheet.Ob

variable {J : Type} {C : Sheet}
  {W W' W'' : WallRep C J} {D D' : WallDom}
  {A B : HMat ℕ} {p q : Wall J} {f g : HMat ℕ → C.Arr}

section Into

@[simp] theorem into_at (W : WallRep C J) (p : Wall J) (A : HMat ℕ) :
    W.into p (A + p.wt) = W.d p A := by simp [into]

@[simp] theorem im_at (W : WallRep C J) (p : Wall J) (A : HMat ℕ) :
    W.im p (A + p.wt) = (W.d p A).im := by simp [im]

variable (dc : D.Closed)
include dc

theorem Typed.into (h : W.Typed D) (hA : D.Valid A) (hp : D.Step p) :
    W.into p A :ₒ W.X (A - p.wt) ⟶ W.X A := by
  simpa [WallRep.into] using h.on (dc.back hA hp) hp

theorem Typed.im_le (h : W.Typed D) (hA : D.Valid A) (hp : D.Step p) :
    W.im p A ≤ (W.X A).full :=
  (h.into dc hA hp).tgt ▸ im_le_full _

theorem Laws.into (h : W.Laws D) (hA : D.Valid A) (hp : D.Step p) :
    W.into p A :ₒ W.X (A - p.wt) ⟶ W.X A :=
  h.typed.into dc hA hp

theorem Laws.im_le (h : W.Laws D) (hA : D.Valid A) (hp : D.Step p) :
    W.im p A ≤ (W.X A).full :=
  h.typed.im_le dc hA hp

omit dc in
theorem Laws.into_zero (h : W.Laws D) (hA : D.Valid A) (hp : D.Step p) (ht : p.t = 0) :
    W.into p A = (W.X A).id := by
  rw [WallRep.into, p.wt_zero ht, sub_zero]
  exact h.zero hA hp ht

omit dc in
theorem Laws.im_zero (h : W.Laws D) (hA : D.Valid A) (hp : D.Step p) (ht : p.t = 0) :
    W.im p A = (W.X A).full := by
  rw [im, h.into_zero hA hp ht]
  simp

theorem Laws.into_add (h : W.Laws D) (hA : D.Valid A) (hp : D.Step p) (hq : D.Step q)
    (ha : p.Same q) :
    W.into (p + q) A = W.into q A ⊚ W.into p (A - q.wt) := by
  rw [WallRep.into, ha.wt_add, add_comm, ← sub_sub, h.add (dc.back (dc.back hA hq) hp) hp hq ha,
    sub_add_cancel]
  rfl

theorem Laws.into_comm (h : W.Laws D) (hA : D.Valid A) (hp : D.Step p) (hq : D.Step q) :
    W.into q A ⊚ W.into p (A - q.wt) = W.into p A ⊚ W.into q (A - p.wt) := by
  have := h.comm (dc.back (dc.back hA hq) hp) hp hq
  rw [sub_add_cancel] at this
  unfold WallRep.into
  rw [this, sub_right_comm, sub_add_cancel]

theorem Laws.im_add (h : W.Laws D) (hA : D.Valid A) (hp : D.Step p) (hq : D.Step q)
    (ha : p.Same q) :
    W.im (p + q) A = (W.into q A).map (W.im p (A - q.wt)) := by
  rw [im, h.into_add dc hA hp hq ha, im_comp]; rfl

theorem Laws.im_anti (h : W.Laws D) (hA : D.Valid A) (hp : D.Step p) (hq : D.Step q)
    (ha : p.Same q) (ht : p.t ≤ q.t) :
    W.im q A ≤ W.im p A := by
  rw [← Wall.sub_add q p, h.im_add dc hA (dc.step_sub hq hp ht) hp ha.symm]
  exact map_le_im ..

theorem Laws.map_im_le (h : W.Laws D) (hA : D.Valid A) (hp : D.Step p) (hq : D.Step q) :
    (W.d q A).map (W.im p A) ≤ W.im p (A + q.wt) := by
  have := h.into_comm dc (dc.step hA hq) hp hq
  rw [into_at, add_sub_cancel_right] at this
  rw [im, ← im_comp, this]
  exact im_comp_le_im ..

theorem Hom.into_comm (h : W.Hom D W' f) (hA : D.Valid A) (hp : D.Step p) :
    f A ⊚ W.into p A = W'.into p A ⊚ f (A - p.wt) := by
  simpa only [into, sub_add_cancel] using h.comm (dc.back hA hp) hp

theorem Hom.map_im_le (h : W.Hom D W' f) (hA : D.Valid A) (hp : D.Step p) :
    (f A).map (W.im p A) ≤ W'.im p A := by
  rw [im, ← im_comp, h.into_comm dc hA hp]
  exact im_comp_le_im ..

theorem Hom.map_im (h : W.Hom D W' f) (t' : W'.Typed D) (hA : D.Valid A) (hp : D.Step p)
    (he : (f (A - p.wt)).Epi) :
    (f A).map (W.im p A) = W'.im p A := by
  have hf := h.on (dc.back hA hp)
  have hd := t'.into dc hA hp
  rw [im, ← im_comp, h.into_comm dc hA hp, he.im_comp (by wt)]; rfl

theorem Iso.map_im (h : W.Iso D W' f) (t' : W'.Typed D) (hA : D.Valid A) (hp : D.Step p) :
    (f A).map (W.im p A) = W'.im p A :=
  h.toHom.map_im dc t' hA hp (h.iso (dc.back hA hp)).epi

end Into

section Hom

theorem Hom.id (h : W.Typed D) : W.Hom D W (fun A => (W.X A).id) where
  on _ := by wt
  comm hA hp := by
    have := h.on hA hp
    rwₒ [id_comp, comp_id]

theorem Hom.trans (h : W.Hom D W' f) (k : W'.Hom D W'' g) :
    W.Hom D W'' (fun A => g A ⊚ f A) where
  on hA := (k.on hA).comp (h.on hA)
  comm hA hp := by
    rw [comp_assoc, h.comm hA hp, ← comp_assoc, k.comm hA hp, comp_assoc]

theorem Iso.refl (h : W.Typed D) : W.Iso D W (fun A => (W.X A).id) where
  toHom := .id h
  iso _ := by wt

theorem Iso.trans (h : W.Iso D W' f) (k : W'.Iso D W'' g) :
    W.Iso D W'' (fun A => g A ⊚ f A) where
  toHom := h.toHom.trans k.toHom
  iso hA := (k.iso hA).comp (h.iso hA) ((h.on hA).tgt.trans (k.on hA).src.symm)

theorem inv_square {u v a b : C.Arr} (iu : u.Iso) (iv : v.Iso)
    (sq : v ⊚ a = b ⊚ u) (ta : a.tgt = v.src) (sb : b.src = u.tgt) :
    v.inv ⊚ b = a ⊚ u.inv := by
  rwₒ [← comp_id sb, ← iu.comp_inv, ← comp_assoc (h := b), ← sq, ← comp_assoc, ← comp_assoc,
    iv.inv_comp, id_comp]

theorem Iso.symm (h : W.Iso D W' f) (dc : D.Closed) (t : W.Typed D) (t' : W'.Typed D) :
    W'.Iso D W (fun A => (f A).inv) where
  on hA := by have := h.on hA; wt
  comm hA hp := by
    have d := t.on hA hp
    have d' := t'.on hA hp
    have a := h.on hA
    have b := h.on (dc.step hA hp)
    exact inv_square (h.iso hA) (h.iso (dc.step hA hp)) (h.comm hA hp) (by wt) (by wt)
  iso hA := (h.iso hA).inv

theorem Hom.congr (h : W.Hom D W' f) (dc : D.Closed)
    (e : ∀ ⦃A⦄, D.Valid A → f A = g A) : W.Hom D W' g where
  on hA := e hA ▸ h.on hA
  comm hA hp := by rw [← e (dc.step hA hp), h.comm hA hp, e hA]

theorem Iso.congr (h : W.Iso D W' f) (dc : D.Closed)
    (e : ∀ ⦃A⦄, D.Valid A → f A = g A) : W.Iso D W' g where
  toHom := h.toHom.congr dc e
  iso hA := e hA ▸ h.iso hA

end Hom

namespace Agree

theorem refl (W : WallRep C J) (D : WallDom) : W.Agree D W :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem symm (h : W.Agree D W') : W'.Agree D W :=
  ⟨fun hA => (h.X hA).symm, fun hA hp => (h.d hA hp).symm⟩

theorem trans (h : W.Agree D W') (g : W'.Agree D W'') : W.Agree D W'' :=
  ⟨fun hA => (h.X hA).trans (g.X hA), fun hA hp => (h.d hA hp).trans (g.d hA hp)⟩

theorem iso (h : W.Agree D W') (t : W.Typed D) :
    W.Iso D W' (fun A => (W.X A).id) where
  on hA := by rw [← h.X hA]; wt
  comm hA hp := by
    have := t.on hA hp
    rwₒ [← h.d hA hp, id_comp, comp_id]
  iso _ := by wt

theorem typed (h : W.Agree D W') (dc : D.Closed) (t : W.Typed D) : W'.Typed D where
  on hA hp := by
    rw [← h.d hA hp, ← h.X hA, ← h.X (dc.step hA hp)]
    exact t.on hA hp

theorem into (h : W.Agree D W') (dc : D.Closed) (hA : D.Valid A) (hp : D.Step p) :
    W.into p A = W'.into p A :=
  h.d (dc.back hA hp) hp

theorem im (h : W.Agree D W') (dc : D.Closed) (hA : D.Valid A) (hp : D.Step p) :
    W.im p A = W'.im p A :=
  congrArg Arr.im (h.into dc hA hp)

end Agree

end OAI.NumberTheory.BSD.RADCOM.WallRep
