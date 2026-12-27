module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Splice
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts

/-! Zero-clearance special cases of splicing; also zero-fee strip coordinates. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open BSD.SharedCat _root_.CategoryTheory CategoryTheory CategoryTheory.Limits Function
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

universe u v w z
open Space
variable {C : Type} [Preorder C]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {I : Type}

namespace Net
variable [Finite I] (N : Net I T)
theorem cost_zero_le : (N.cost 0).val ≤ (0:T) := by simp
theorem pay_zero {x y : T} (h : x ≤ y) : x + (N.cost 0).val ≤ y := by simpa
theorem pay_zero_self (x : T) : x + (N.cost 0).val ≤ x := N.pay_zero le_rfl
end Net

open BSD.P2
namespace Splice


variable {P : Type*} [Category* P] [Preadditive P]
variable [Finite I] {N : Net I T}
variable {F G H : T ⥤ C ⥤ Obj P}
variable {u : Skylight N F} {v : Skylight N G} {w : Skylight N H}
variable {s t r : Type} [Fintype s] [DecidableEq s] [Fintype t] [DecidableEq t]
  [Fintype r] [DecidableEq r]
variable {B : Grid I N.P s} {D : Grid I N.P t} {K : Grid I N.P r}

variable (η : Splice u v B) (h : B.Clears 0) (g : B⁻¹.Clears 0)

/-- Étale out with no clearance. -/
def out0 (h : B.Clears 0) (a : s) : G ⟶ F :=
  ((η.out 0 h a).relax N.cost_zero_le).nat

/-- Étale back with no clearance. -/
def back0 (g : B⁻¹.Clears 0) (a : s) : F ⟶ G :=
  ((η.back 0 g a).relax N.cost_zero_le).nat

theorem out0_app (a x) :
    (η.out0 h a).app x = (η.out 0 h a).app x x (N.pay_zero_self x) := rfl

theorem back0_app (a x) :
    (η.back0 g a).app x = (η.back 0 g a).app x x (N.pay_zero_self x) := rfl

@[reassoc] theorem back0_out0 (a b) :
    η.back0 g a ≫ η.out0 h b = if a = b then 𝟙 F else 0 := by
  apply NatTrans.ext
  funext x
  have hh := congrArg (fun f => f.app x x (by simp)) (η.back_out 0 g 0 h a b)
  rw [Sat.comp_app _ _ (N.pay_zero_self x) (N.pay_zero_self x)] at hh
  rw [NatTrans.comp_app, back0_app, out0_app, hh]
  split <;> simp

theorem out0_back0 : ∑ a, η.out0 h a ≫ η.back0 g a = 𝟙 G := by
  apply NatTrans.ext
  funext x
  have hh := congrArg (fun f => f.app x x (by simp)) (η.out_back 0 h 0 g)
  simp only [Sat.sum_app, Sat.comp_app _ _ (N.pay_zero_self x) (N.pay_zero_self x)] at hh
  change ((evaluation _ _).obj x).map _ = _
  rw [Functor.map_sum]
  simpa [out0_app,back0_app] using! hh

def parts (h : B.Clears 0) (g : B⁻¹.Clears 0) :
    Parts (fun _ : s => F) G where
  ι := η.back0 g
  π := η.out0 h
  ι_π a := by rw [back0_out0, _root_.ite_eq_left rfl]
  ι_π_ne ne := by rw [back0_out0, _root_.ite_eq_right ne]
  sum_id := ⟨Finset.univ, η.out0_back0 h g⟩

theorem parts_ι (a) : (η.parts h g).ι a = η.back0 g a := rfl
theorem parts_π (a) : (η.parts h g).π a = η.out0 h a := rfl

def iso0 [Subsingleton s] (h : B.Clears 0) (g : B⁻¹.Clears 0) (a : s) : F ≅ G where
  hom := η.back0 g a
  inv := η.out0 h a
  hom_inv_id := (η.parts h g).ι_π a
  inv_hom_id := by
    rw [← η.out0_back0 h g, Finset.sum_eq_single a]
    · exact fun _ _ hne => False.elim (hne (Subsingleton.elim ..))
    · simp

theorem out_eq_relax0 (k) (hk : B.Clears k) (a) :
    η.out k hk a = (Sat.ofNat (η.out0 h a)).relax (N.cost k).2 := by
  rw [out0, Sat.ofNat_nat, ← η.relax_out (show 0 ≤ k from fun i => Nat.zero_le _) h]
  rfl

theorem back_eq_relax0 (k) (hk : B⁻¹.Clears k) (a) :
    η.back k hk a = (Sat.ofNat (η.back0 g a)).relax (N.cost k).2 := by
  rw [back0, Sat.ofNat_nat, ← η.relax_back (show 0 ≤ k from fun i => Nat.zero_le _) g]
  rfl

end Splice

/-- Action on a live slot. -/
abbrev Skylight.act {D : Type*} [Category* D] [Abelian D] {N : Net I T} {F : T ⥤ C ⥤ D}
    (u : Skylight N F) (i : I) {ps} (hp : QSlot.Live F [N.c i] ps) :
    N.P.A →+* End (QSlot F ps) :=
  (TowerEnd.slot _ hp).comp (u.op i)

namespace Splice

open BSD.P2
variable {P : Type*} [Category* P] [Preadditive P]
variable [Finite I] {N : Net I T}
variable {F G : T ⥤ C ⥤ Obj P}
variable {u : Skylight N F} {v : Skylight N G}
variable {s : Type} [Fintype s] [DecidableEq s]
variable {B : Grid I N.P s}
open QSlot

/-- White coordinates on a unary window. -/
structure Strip (η : Splice u v B) (i : I) where
  /-- Coordinates. -/
  parts (ps : List (Cut T)) (p : Live F [N.c i] ps) (q : Live G [N.c i] ps) :
    Parts (fun _ : s => QSlot F ps) (QSlot G ps)
  res_π {ps qs : List (Cut T)} (p q)
      (hp : Restr F ps qs) (hq : Restr G ps qs) (a : s) :
    QSlot.res G _ _ hq ≫ (parts qs (p.res hp) (q.res hq)).π a =
      (parts ps p q).π a ≫ QSlot.res F _ _ hp
  act_π {ps} (p q) (j : I) (pj : Live F [N.c j] ps) (qj : Live G [N.c j] ps) (x a) :
    v.act j qj x ≫ (parts ps p q).π a =
      (parts ps p q).π a ≫ u.act j pj x
  /-- Matrix of the cleared étale map in white coordinates. -/
  ι_out {ps} (p q) (k hk) (a b x m)
      (e : N.P.incl m = N.P.incl x * (B i).val b a) :
    (((η.out k hk b).qslot ps).prepend ((parts ps p q).ι a)).append (u.act i p x) =
      (Sat.ofNat (u.act i p m)).relax (N.cost k).2
  /-- White projection in terms of the cleared étale map. -/
  π_eq {ps} (p q) (k hk) (a x) (m : s → N.P.A)
      (e : ∀ b, N.P.incl (m b) = N.P.incl x * (B i)⁻¹.val a b) :
    (Sat.ofNat ((parts ps p q).π a ≫ u.act i p x)).relax (N.cost k).2 =
      ∑ b, ((η.out k hk b).qslot ps).append (u.act i p (m b))
  /-- Matrix of the reverse étale map in white coordinates. -/
  back_π {ps} (p q) (l hl) (a b x m)
      (e : N.P.incl m = N.P.incl x * (B i)⁻¹.val b a) :
    ((η.back l hl a).qslot ps).append ((parts ps p q).π b ≫ u.act i p x) =
      (Sat.ofNat (u.act i p m)).relax (N.cost l).2

namespace Strip

attribute [reassoc] res_π act_π

variable {η : Splice u v B} {i : I} (w : η.Strip i)
variable {ps qs : List (Cut T)} (p : Live F [N.c i] ps) (q : Live G [N.c i] ps)

@[reassoc]
theorem res_ι (hp : Restr F ps qs) (hq : Restr G ps qs) (a : s) :
    QSlot.res F _ _ hp ≫ (w.parts qs (p.res hp) (q.res hq)).ι a =
      (w.parts ps p q).ι a ≫ QSlot.res G _ _ hq := by
  refine (w.parts qs (p.res hp) (q.res hq)).π_ext fun b => ?_
  rw [Category.assoc, Category.assoc, w.res_π p q hp hq]
  by_cases h : a = b
  · subst b; simp
  · rw [Parts.ι_π_ne_assoc _ h, Parts.ι_π_ne _ h]
    simp

@[reassoc]
theorem act_ι (j : I) (pj : Live F [N.c j] ps) (qj : Live G [N.c j] ps) (x a) :
    u.act j pj x ≫ (w.parts ps p q).ι a =
      (w.parts ps p q).ι a ≫ v.act j qj x := by
  refine (w.parts ps p q).π_ext fun b => ?_
  rw [Category.assoc, Category.assoc, w.act_π p q j pj qj]
  by_cases h : a = b
  · subst b; simp
  · rw [Parts.ι_π_ne_assoc _ h, Parts.ι_π_ne _ h]
    simp

theorem out_eq (k hk) (b x) (m : s → N.P.A)
    (e : ∀ a, N.P.incl (m a) = N.P.incl x * (B i).val b a) :
    ((η.out k hk b).qslot ps).append (u.act i p x) =
      (Sat.ofNat (∑ a, (w.parts ps p q).π a ≫ u.act i p (m a))).relax (N.cost k).2 := by
  apply Sat.ext
  intro t t' h

  refine ((w.parts ps p q).map ((evaluation _ _).obj t)).ι_ext fun a => ?_
  have hn : (w.parts ps p q).ι a ≫ ∑ j, (w.parts ps p q).π j ≫ u.act i p (m j) =
      u.act i p (m a) := by
    rw [Preadditive.comp_sum, Finset.sum_eq_single a]
    · rw [Parts.ι_π_assoc]
    · intro j _ hj
      rw [Parts.ι_π_ne_assoc _ (Ne.symm hj),zero_comp]
    · simp
  have ho := congrArg (fun f => f.app t t' h) (w.ι_out p q k hk a b x _ (e a))
  change ((w.parts ps p q).ι a).app t ≫ _ = ((w.parts ps p q).ι a).app t ≫ _
  simp only [Sat.append_app, Sat.prepend_app, Sat.relax_app,
    Sat.ofNat_app, Category.assoc] at ho ⊢
  rw [ho, ← Category.assoc, ← NatTrans.comp_app, hn]

@[reassoc] theorem ι_out0 (h : B.Clears 0) (a b m)
    (e : N.P.incl m = (B i).val b a) :
    (w.parts ps p q).ι a ≫ QSlot.map ps (η.out0 h b) = u.act i p m := by
  rw [out0, ← Sat.nat_qslot, Sat.relax_qslot]
  apply NatTrans.ext
  funext t
  have h := congrArg (fun f => f.app t t (N.pay_zero_self ..))
    (w.ι_out p q 0 h a b 1 m (by simpa))
  simpa using h

@[reassoc] theorem back0_π (h : B⁻¹.Clears 0) (a b m)
    (e : N.P.incl m = (B i)⁻¹.val b a) :
    QSlot.map ps (η.back0 h a) ≫ (w.parts ps p q).π b = u.act i p m := by
  rw [back0, ← Sat.nat_qslot, Sat.relax_qslot]
  apply NatTrans.ext
  funext t
  have h := congrArg (fun f => f.app t t (N.pay_zero_self ..))
    (w.back_π p q 0 h a b 1 m (by simpa))
  simpa using h

end Strip
end Splice
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
