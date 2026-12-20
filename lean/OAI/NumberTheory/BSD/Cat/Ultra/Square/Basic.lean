module

public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Defs
public import OAI.NumberTheory.BSD.Cat.Ultra.Link
public import OAI.NumberTheory.BSD.Cat.Link
public import OAI.NumberTheory.BSD.Cat.Sq

/-!
# Transport squares: compatibility calculus

For a transport square `σ`, any links at the top and left give a bridge isomorphism.
Naturality for this bridge then allows us to solve uniquely for either of the other two links
given one, and prove naturality on routes through the square (`Compat.map`).

For testing compatibility against other squares, `mismatch` is the failure to commute,
an automorphism of the bottom-right object. `mismatch_sq` says it is natural in arrows
transferred simultaneously along all edges, enabling compatibility checks via epis or monos.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square
open Obj

variable {ι : Type*} {κ : Type*} {C : ι → Stage} {D : κ → Stage} {C' D' : Stage}
variable {ρ : κ → ι} {L : ∀ j, AddFun (C (ρ j)) (D j)} {R : AddFun C' D'}
  {T : Transport C C'} {B : Transport D D'} (σ : Square ρ L R T B)
variable {X X' : ∀ i, (C i).Obj} {x x' : C'.Obj} {Y Y' : ∀ j, (D j).Obj} {y y' : D'.Obj}
  {l : ∀ j, (L j).Link (X (ρ j)) (Y j)} {r : R.Link x y} {t : T.Link X x} {b : B.Link Y y}
  {l' : ∀ j, (L j).Link (X' (ρ j)) (Y' j)} {r' : R.Link x' y'} {t' : T.Link X' x'} {b' : B.Link Y' y'}

section
variable (l r t b)

include σ l t in
theorem adm_left : B.adm Y :=
  B.adm_iso (σ.adm t.adm) fun j => (l j).iso

def bridge : R.obj x ≅ₒ B.obj (σ.adm_left l t) :=
  (R.mapIso t.iso).symm.trans ((σ.app t.adm).trans
    (B.mapIso _ _ (fun j => (l j).iso)))

def right : R.Link x y := ⟨(σ.bridge l t).trans b.iso⟩

def bottom : B.Link Y y := ⟨_, (σ.bridge l t).symm.trans r.iso⟩

def mismatch : y ≅ₒ y :=
  r.iso.symm.trans ((σ.bridge l t).trans b.iso)

end

private theorem cancel_symm {D' : Stage} {x y z : D'.Obj}
    (e : x ≅ₒ y) (f : x ≅ₒ z) (g : y ≅ₒ z) :
    e.symm.trans f = g ↔ f = e.trans g := by
  constructor
  · rintro rfl
    rw [← Iso.trans_assoc, Iso.trans_symm, Iso.refl_trans]
  · rintro rfl
    rw [← Iso.trans_assoc, Iso.symm_trans_self, Iso.refl_trans]

theorem compat_iff_bridge :
    σ.Compat l r t b ↔ (σ.bridge l t).trans b.iso = r.iso := by
  unfold bridge
  rw [Iso.trans_assoc, cancel_symm]
  exact ⟨fun h => Iso.ext_hom h.comm, fun h => ⟨congrArg Iso.hom h⟩⟩

theorem compat_iff_mismatch :
    σ.Compat l r t b ↔ σ.mismatch l r t b = .refl _ := by
  rw [compat_iff_bridge, mismatch, cancel_symm, Iso.trans_refl]

section
variable (l r t b)

theorem compat_right : σ.Compat l (σ.right l t b) t b :=
  σ.compat_iff_bridge.mpr rfl

theorem compat_bottom : σ.Compat l r t (σ.bottom l r t) :=
  σ.compat_iff_bridge.mpr ((cancel_symm _ _ _).mp rfl).symm

end

variable {σ}

theorem Compat.eq_right (h : σ.Compat l r t b) : r = σ.right l t b :=
  AddFun.Link.ext (σ.compat_iff_bridge.mp h).symm

theorem Compat.eq_bottom (h : σ.Compat l r t b) : b = σ.bottom l r t :=
  Link.ext ((cancel_symm _ _ _).mpr (σ.compat_iff_bridge.mp h).symm).symm

theorem Compat.right_unique (h : σ.Compat l r t b) {s} (h' : σ.Compat l s t b) : r = s :=
  h.eq_right.trans h'.eq_right.symm

theorem Compat.bottom_unique (h : σ.Compat l r t b) {s} (h' : σ.Compat l r t s) : b = s :=
  h.eq_bottom.trans h'.eq_bottom.symm

theorem Compat.mismatch (h : σ.Compat l r t b) : σ.mismatch l r t b = .refl _ :=
  σ.compat_iff_mismatch.mp h

section
variable (σ l t l' t')

theorem bridge_sq (f : ∀ i, X i ⟶ₒ X' i) :
    Sq (σ.bridge l t).hom (σ.bridge l' t').hom
      (R.map (t.map t' f)) (B.map _ _ (fun j => (l j).map (l' j) (f (ρ j)))) := by
  have s₁ : Sq (R.mapIso t.iso).hom (R.mapIso t'.iso).hom
      (R.map (T.map t.adm t'.adm f)) (R.map (t.map t' f)) :=
    Sq.map ⟨(t.rel_map t' f).comm⟩ _
  have s₂ : Sq (σ.app t.adm).hom (σ.app t'.adm).hom
      (R.map (T.map t.adm t'.adm f)) (B.map _ _ (fun j => (L j).map (f (ρ j)))) :=
    ⟨σ.naturality _ _ _⟩
  have s₃ : Sq (B.map (σ.adm t.adm) (σ.adm_left l t) (fun j => (l j).iso.hom))
      (B.map (σ.adm t'.adm) (σ.adm_left l' t') (fun j => (l' j).iso.hom))
      (B.map _ _ (fun j => (L j).map (f (ρ j))))
      (B.map _ _ (fun j => (l j).map (l' j) (f (ρ j)))) := by
    constructor
    rw [← B.map_comp, ← B.map_comp]
    exact congrArg (B.map _ _) (funext fun j => ((l j).rel_map _ _).comm)
  exact s₁.vinv.vert (s₂.vert s₃)

variable (r b r' b')

theorem mismatch_sq_map (f : ∀ i, X i ⟶ₒ X' i) :
    Sq (σ.mismatch l r t b).hom (σ.mismatch l' r' t' b').hom
      (r.map r' (t.map t' f)) (b.map b' (fun j => (l j).map (l' j) (f (ρ j)))) :=
  (r.rel_map r' _).sq.vinv.vert ((σ.bridge_sq l t l' t' f).vert ⟨(b.rel_map b' _).comm⟩)

end

theorem Compat.map (h : σ.Compat l r t b) (h' : σ.Compat l' r' t' b') (f : ∀ i, X i ⟶ₒ X' i) :
    r.map r' (t.map t' f) = b.map b' (fun j => (l j).map (l' j) (f (ρ j))) := by
  have e := σ.mismatch_sq_map l r t b l' r' t' b' f
  rw [h.mismatch, h'.mismatch] at e
  exact e.w

section Tests

variable {f : ∀ i, X i ⟶ₒ X' i} {g : x ⟶ₒ x'} {k : ∀ j, Y j ⟶ₒ Y' j} {m : y ⟶ₒ y'}
-- Order top, bottom, left, right to facilitate inference with reindexing.
variable (ht : t.relHom t' f g) (hb : b.relHom b' k m)
  (hl : ∀ j, (l j).relHom (l' j) (f (ρ j)) (k j)) (hr : r.relHom r' g m)

theorem Compat.relHom (h : σ.Compat l r t b) (h' : σ.Compat l' r' t' b')
    (ht : t.relHom t' f g) (hl : ∀ j, (l j).relHom (l' j) (f (ρ j)) (k j)) :
    r.relHom r' g m ↔ b.relHom b' k m := by
  unfold AddFun.Link.relHom Link.relHom
  rw [← ht.eq, h.map h', funext fun j => (hl j).eq]

include ht hb hl hr

theorem mismatch_sq :
    Sq (σ.mismatch l r t b).hom (σ.mismatch l' r' t' b').hom m m := by
  have e := σ.mismatch_sq_map l r t b l' r' t' b' f
  rw [ht.eq, hr.eq, funext fun j => (hl j).eq, hb.eq] at e
  exact e

/-- For testing compatibility at source via maps out. -/
theorem mismatch_test (h' : σ.Compat l' r' t' b') (a : y) :
    m (σ.mismatch l r t b a) = m a := by
  have e := mismatch_sq (σ := σ) ht hb hl hr
  rw [h'.mismatch] at e
  exact (e.w_apply a).symm

/-- For testing compatibility at target via maps in. -/
theorem mismatch_cotest (h : σ.Compat l r t b) (a : y) :
    σ.mismatch l' r' t' b' (m a) = m a := by
  have e := mismatch_sq (σ := σ) ht hb hl hr
  rw [h.mismatch] at e
  exact e.w_apply a

theorem Compat.of_injective (h' : σ.Compat l' r' t' b') (hi : Function.Injective m) :
    σ.Compat l r t b := by
  rw [compat_iff_mismatch]
  ext a
  exact hi (mismatch_test ht hb hl hr h' a)

theorem Compat.of_surjective (h : σ.Compat l r t b) (hs : Function.Surjective m) :
    σ.Compat l' r' t' b' := by
  rw [compat_iff_mismatch]
  ext a
  obtain ⟨a, rfl⟩ := hs a
  exact mismatch_cotest ht hb hl hr h a

end Tests

theorem Compat.relIso (h : σ.Compat l r t b) (h' : σ.Compat l' r' t' b')
    {f : ∀ i, X i ≅ₒ X' i} {g : x ≅ₒ x'} {k : ∀ j, Y j ≅ₒ Y' j} {m : y ≅ₒ y'}
    (ht : t.relIso t' f g) (hl : ∀ j, (l j).relIso (l' j) (f (ρ j)) (k j)) :
    r.relIso r' g m ↔ b.relIso b' k m :=
  h.relHom h' ht.hom fun j => (hl j).hom

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.Square
