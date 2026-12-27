module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SheetSlotPane
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.Rel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Rect.Split

/-!
# A single-wire comparison for matrix sheaves

This file passes from a comparison on unary wires to a comparison
on arbitrary local slots, natural for restriction and operators.
The interface is `Through`, the single-wire analogue of `Txn`.

* `Through.flash` : from the pane to sections of the quotient slot.
* `Through.Rel` : comparing operators on the wire.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
open P2 SharedCat

variable {T C D : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Category* D] [Preadditive C] [Abelian D]
  {I : Type*} [Finite I]

/-- A single-wire comparison on sections, with a compatibility hypothesis
for critical slots. -/
structure Through (F : C ⥤ D) (τ : TMap Pole T) (W : Pole ⥤ C) (X : Sh I T D) where
  app (p : Pole) : F.obj (W.obj p) ≅ (Γ X).obj (τ p)
  naturality {p q : Pole} (h : p ≤ q) :
    F.map (W.go h) ≫ (app q).hom =
      (app p).hom ≫ (Γ X).go (τ.monotone h)
  binary : Rect.Binary 0 W
  critical (p : Pole) (c : Cut Pole) (h : mass p = mass c.val) :
    IsIso ((Γmap (QSlot.π X [τ.cut c])).app (τ p))
  inert {p q : Pole} {c : Cut Pole} (h : p ≤ q) (a : (q - p) ⊓ c.val = 0) :
    IsIso ((Γ (QSlot X [τ.cut c])).go (τ.monotone h))

variable {v : Place ℚ}

namespace Pane

def cut (S : Pane v) : Cut Pole := ⟨S.depth, S.depth_nonneg⟩

@[simp] lemma coe_cut (S : Pane v) : (S.cut : Pole) = S.depth := rfl

/-- Data for realizing a pane as a local slot in a system of twist map `τ`.
The pole `p` must agree with the pane in its region.
The parameter `z` avoids requiring the slot cut to match definitionally. -/
structure Filed (S : Pane v) (τ : TMap Pole T) (p : Pole) (z : Cut T) : Prop where
  aligned : ∀ x ∈ S.region, p x.lab = S.hi x.lab
  eq : z = τ.cut S.cut

namespace Filed

variable {S : Pane v} {τ : TMap Pole T} {p q : Pole} {z : Cut T}
  (h : S.Filed τ p z)
include h

lemma fits : S.Fits p :=
  fun x hx => (h.aligned x (S.mem_region x hx)).le

lemma top : S.Filed τ S.τ z :=
  ⟨fun x _ => S.τ_lab x, h.eq⟩

lemma sup (g : S.Filed τ q z) : S.Filed τ (p ⊔ q) z :=
  ⟨fun x hx => by simp [h.aligned x hx,g.aligned x hx], h.eq⟩

lemma ortho (g : S.Filed τ q z) (l : p ≤ q) : (q - p) ⊓ S.depth = 0 := by
  rw [← posPart_eq_self.mpr (sub_nonneg.mpr l)]
  apply S.orthogonal
  intro x hx
  have hy := S.mem_region _ hx
  simp [h.aligned x hy, g.aligned x hy]

end Filed
end Pane

namespace Through

attribute [reassoc] naturality

variable {F : C ⥤ D} {τ : TMap Pole T} {W : Pole ⥤ C} {X : Sh I T D}
  (H : Through F τ W X)

/-- Compatibility of operators. -/
structure Rel {d : Pole} {e : T} (f : Sat W W d) (g : Sat X X e) : Prop where
  fee : Txn.Fee τ τ d e
  comm (p q : Pole) (h : p + d ≤ q) :
    F.map (f.app p q h) ≫ (H.app q).hom =
      (H.app p).hom ≫ g.Γ.app (τ p) (τ q) (fee h)

attribute [reassoc] Rel.comm

variable {S U : Pane v} {p q : Pole} {z w : Cut T}
include H

lemma iso_go (h : S.Filed τ p z) (g : S.Filed τ q z) (le : p ≤ q) :
    IsIso ((Γ (QSlot X [z])).go (τ.monotone le)) := by
  rw [h.eq]
  exact H.inert le (h.ortho g le)

/-- Identify pane with sections of the corresponding quotient slot.
Specified under the `Filed` condition. -/
def flash (S : Pane v) (p : Pole) (z : Cut T) :
    F.obj (S.obj W) ⟶ (Γ (QSlot X [z])).obj (τ p) := by
  classical
  refine if h : S.Filed τ p z then ?_ else 0
  have := H.iso_go h (h.sup h.top) le_sup_left
  exact (H.app S.τ).hom ≫ (Γmap (QSlot.π X [z])).app (τ S.τ) ≫
    (Γ (QSlot X [z])).go (τ.monotone (le_sup_right (a := p))) ≫
    inv ((Γ (QSlot X [z])).go (τ.monotone le_sup_left))

lemma isIso_flash (h : S.Filed τ p z) : IsIso (H.flash S p z) := by
  rw [flash, _root_.dite_eq_left h]
  have := H.iso_go h (h.sup h.top) le_sup_left
  have := H.iso_go h.top (h.sup h.top) le_sup_right
  have : IsIso ((Γmap (QSlot.π X [z])).app (τ S.τ)) := by
    rw [h.eq]
    exact H.critical _ _ S.width_τ
  infer_instance

def flashIso (h : S.Filed τ p z) :
    F.obj (S.obj W) ≅ (Γ (QSlot X [z])).obj (τ p) :=
  have := H.isIso_flash h
  asIso (H.flash S p z)

@[simp] lemma flashIso_hom (h : S.Filed τ p z) :
    (H.flashIso h).hom = H.flash S p z := rfl

lemma flash_spec (h : S.Filed τ p z) (hp : p ≤ q) (ht : S.τ ≤ q) :
    H.flash S p z ≫ (Γ (QSlot X [z])).go (τ.monotone hp) =
      (H.app S.τ).hom ≫ (Γmap (QSlot.π X [z])).app (τ S.τ) ≫
        (Γ (QSlot X [z])).go (τ.monotone ht) := by
  have := H.iso_go h (h.sup h.top) le_sup_left
  rw [flash, _root_.dite_eq_left h]
  simp only [Category.assoc]
  rw [Functor.go_via _ _ (τ.monotone le_sup_left) (τ.monotone (sup_le hp ht)),
    IsIso.inv_hom_id_assoc, Functor.go_go]

@[reassoc]
lemma flash_go (h : S.Filed τ p z) (g : S.Filed τ q z) (le : p ≤ q) :
    H.flash S p z ≫ (Γ (QSlot X [z])).go (τ.monotone le) = H.flash S q z := by
  have := H.iso_go g (g.sup g.top) le_sup_left
  rw [← cancel_mono ((Γ (QSlot X [z])).go (τ.monotone (le_sup_left (b := S.τ)))),
    Category.assoc, Functor.go_go, H.flash_spec h (le.trans le_sup_left) le_sup_right,
    H.flash_spec g le_sup_left le_sup_right]

@[reassoc]
lemma flash_eq (h : S.Filed τ p z) (ht : S.τ ≤ p) :
    H.flash S p z =
      (H.app S.τ).hom ≫ (Γmap (QSlot.π X [z])).app (τ S.τ) ≫
        (Γ (QSlot X [z])).go (τ.monotone ht) := by
  simpa using H.flash_spec h le_rfl ht

omit H in
set_option backward.isDefEq.respectTransparency false in
private lemma π_slot_zero {ps : List (Cut T)} {x y : T}
    (a : x ≤ y) (hz : z ∈ ps) (b : x + z ≤ y) :
    (Γ X).go a ≫ (Γmap (QSlot.π X ps)).app y = 0 := by
  have : (sections I D).Additive := by
    unfold sections
    exact Functor.additive_of_preserves_binary_products _
  change (sections I D).map (X.go a) ≫ (sections I D).map ((QSlot.π X ps).app y) = 0
  rw [← Functor.map_comp, Functor.go, (QSlot.π_kills X ps y).comp_zero _ hz b, Functor.map_zero]

variable [F.Additive]

private lemma read_flash_high (h : S.Filed τ p z) (ht : S.τ ≤ p) :
    F.map (S.read W p) ≫ H.flash S p z =
      (H.app p).hom ≫ (Γmap (QSlot.π X [z])).app (τ p) := by
  have duo : Rect.Duo (W.go ht) (W.go (sub_le_self p S.depth_nonneg)) :=
    Lens.duo H.binary h.fits.lens ht
  apply (duo.map F).desc_ext <;> rw [← F.map_comp_assoc, Pane.go_read H.binary h.fits,
    H.naturality_assoc]
  · rw [Pane.read_τ H.binary, F.map_id, Category.id_comp, H.flash_eq h ht,
      NatTrans.go_naturality]
  · rw [Pane.read_zero H.binary h.fits.blind, F.map_zero, zero_comp, π_slot_zero _ List.mem_cons_self,
      comp_zero]
    rw [τ.sub, h.eq, TMap.coe_cut, Pane.coe_cut, sub_add_cancel]

/-- Passage from sections is the read map. -/
@[reassoc]
lemma read_flash (h : S.Filed τ p z) :
    F.map (S.read W p) ≫ H.flash S p z =
      (H.app p).hom ≫ (Γmap (QSlot.π X [z])).app (τ p) := by
  have g := h.sup h.top
  have := H.iso_go h g le_sup_left
  rw [← cancel_mono ((Γ (QSlot X [z])).go (τ.monotone (le_sup_left (b := S.τ)))),
    Category.assoc, H.flash_go h g le_sup_left,
    ← Pane.go_read H.binary g.fits le_sup_left, F.map_comp_assoc,
    H.read_flash_high g le_sup_right, H.naturality_assoc, NatTrans.go_naturality, Category.assoc]

variable {H} {d : Pole} {e k : T} {f : Sat W W d} {g : Sat X X e}

private lemma act_high (hf : H.Rel f g)
    (a : Sat (QSlot X [z]) (QSlot X [w]) k)
    (le : e ≤ k) (ha : a.prepend (QSlot.π X [z]) =
       (g.relax le).append (QSlot.π X [w]))
    (hs : S.Filed τ p z) (hu : U.Filed τ q w)
    (h : p + d ≤ q) (hk : τ p + k ≤ τ q) (ht : S.τ ≤ p) :
    F.map (f.onPane S U) ≫ H.flash U q w =
      H.flash S p z ≫ a.Γ.app (τ p) (τ q) hk := by
  have l := (add_le_add_left (τ.monotone ht) _).trans hk
  have sq := congrArg (fun b => b.Γ.app _ _ l) ha
  rw [Sat.Γ_prepend, Sat.prepend_app, Sat.Γ_append, Sat.Γ_relax,
    Sat.append_app, Sat.relax_app] at sq
  rw [Sat.onPane_eq H.binary f ((add_le_add_left ht _).trans h) hu.fits,
    F.map_comp_assoc, H.read_flash hu, hf.comm_assoc, H.flash_eq_assoc hs ht]
  rw [Functor.go, Sat.pre, sq]

/-- General slot action formula: `a` can be any compatible restriction of
the corresponding operator `g`, with possibly higher fee. -/
@[reassoc]
lemma Rel.act (hf : H.Rel f g)
    (a : Sat (QSlot X [z]) (QSlot X [w]) k)
    (le : e ≤ k) (ha : a.prepend (QSlot.π X [z]) =
       (g.relax le).append (QSlot.π X [w]))
    (hs : S.Filed τ p z) (hu : U.Filed τ q w)
    (sub : U.region ⊆ S.region) (h : p + d ≤ q) (hk : τ p + k ≤ τ q) :
    F.map (f.onPane S U) ≫ H.flash U q w =
      H.flash S p z ≫ a.Γ.app (τ p) (τ q) hk := by
  let l := (p ⊔ S.τ) - p
  have lp : 0 ≤ l := sub_nonneg.mpr le_sup_left
  have ht : S.τ ≤ p + l := by rw [add_sub_cancel]; exact le_sup_right
  have hs' : S.Filed τ (p+l) z := by rw [add_sub_cancel]; exact hs.sup hs.top
  have hu' : U.Filed τ (q+l) w :=
    ⟨fun x hx => by simp [l, hu.aligned x hx, hs.aligned x (sub hx)], hu.eq⟩
  have h' : p + l + d ≤ q + l := by rw [add_right_comm]; exact add_le_add_left h l
  have hk' : τ (p + l) + k ≤ τ (q + l) := by
    rw [τ.add, τ.add, add_right_comm]
    exact add_le_add_left hk _
  have := H.iso_go hu hu' (le_add_of_nonneg_right lp)
  rw [← cancel_mono ((Γ (QSlot X [w])).go (τ.monotone (le_add_of_nonneg_right lp))),
    Category.assoc, H.flash_go hu hu' (le_add_of_nonneg_right lp),
    act_high hf a le ha hs' hu' h' hk' ht,
    ← H.flash_go hs hs' (le_add_of_nonneg_right lp),
    Category.assoc, Category.assoc, Functor.go, Sat.pre, Functor.go, Sat.post]

@[reassoc]
lemma Rel.onPane_flash (hf : H.Rel f g)
    (hs : S.Filed τ p z) (hu : U.Filed τ q z)
    (sub : U.region ⊆ S.region) (h : p + d ≤ q) :
    F.map (f.onPane S U) ≫ H.flash U q z =
      H.flash S p z ≫ (g.qslot [z]).Γ.app (τ p) (τ q) (hf.fee h) :=
  hf.act _ le_rfl (Sat.ext fun x y _ => Sat.π_qslot g _ x y _) hs hu sub h _

omit H [F.Additive] in
lemma rel_id (H : Through F τ W X) : H.Rel (Sat.id W) (Sat.id X) :=
  ⟨Txn.Fee.zero _, fun p q h => H.naturality (by simpa using h)⟩

variable (H)

@[reassoc]
lemma move_flash_tail
    (hs : S.Filed τ p z) (hu : U.Filed τ q w) {r : Cut T} (le : w ≤ z + r)
    (sub : U.region ⊆ S.region) (h : p ≤ q) (hk : τ p + r ≤ τ q) :
    F.map (S.move U W) ≫ H.flash U q w =
      H.flash S p z ≫ (QSlot.tailTo X z r w le).Γ.app (τ p) (τ q) hk := by
  rw [← Sat.onPane_id]
  exact H.rel_id.act _ r.prop
    (Sat.ext fun x y _ => QSlot.π_tailTo X z r w le x y _)
    hs hu sub (by simpa) hk

@[reassoc]
lemma move_flash_shrink
    (hs : S.Filed τ p z) (hu : U.Filed τ p w) (le : w ≤ z)
    (sub : U.region ⊆ S.region) :
    F.map (S.move U W) ≫ H.flash U p w =
      H.flash S p z ≫ (Γmap (QSlot.shrink X le)).app (τ p) := by
  let a := Sat.ofNat (QSlot.shrink X le)
  have ha : a.prepend (QSlot.π X [z]) = (Sat.id X).append (QSlot.π X [w]) := by
    apply Sat.ext
    intro x y h
    rw [Sat.prepend_app, Sat.append_app, Sat.id_app, NatTrans.naturality]
    exact QSlot.π_res_app_assoc ..
  rw [← Sat.onPane_id, H.rel_id.act a le_rfl ha hs hu sub (by simp) (by simp)]
  simp [a]

@[reassoc]
lemma move_flash_go
    (hs : S.Filed τ p z) (hu : U.Filed τ q z)
    (sub : U.region ⊆ S.region) (h : p ≤ q) :
    F.map (S.move U W) ≫ H.flash U q z =
      H.flash S p z ≫ (Γ (QSlot X [z])).go (τ.monotone h) := by
  rw [← Sat.onPane_id, H.rel_id.onPane_flash hs hu sub (by simpa)]
  simp [Functor.go]

end Through

namespace Through.Rel

variable {F : C ⥤ D} {τ : TMap Pole T} {W : Pole ⥤ C} {X : Sh I T D}
  {H : Through F τ W X}
  {d d' : Pole} {e e' : T} {f : Sat W W d} {g : Sat X X e}

lemma relax (h : H.Rel f g) (hd : d ≤ d') (he : e ≤ e') (fee : Txn.Fee τ τ d' e') :
    H.Rel (f.relax hd) (g.relax he) :=
  ⟨fee, fun _ _ a => h.comm _ _ ((add_le_add_right hd _).trans a)⟩

lemma comp {f' : Sat W W d'} {g' : Sat X X e'}
    (h : H.Rel f g) (h' : H.Rel f' g') :
    H.Rel (f.comp f') (g.comp g') := by
  refine ⟨h.fee.comp h'.fee, fun p q a => ?_⟩
  have b : p + d + d' ≤ q := by rwa [add_assoc]
  rw [Sat.Γ_comp, Sat.comp_app', F.map_comp_assoc,
    h'.comm, h.comm_assoc, Sat.comp_app _ _ (h.fee le_rfl) (h'.fee b)]

lemma add [F.Additive] {f' : Sat W W d} {g' : Sat X X e}
    (h : H.Rel f g) (h' : H.Rel f' g') : H.Rel (f + f') (g + g') :=
  ⟨h.fee, by intros; simp [h.comm, h'.comm]⟩

end Through.Rel
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3
