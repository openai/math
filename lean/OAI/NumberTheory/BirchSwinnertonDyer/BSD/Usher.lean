module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Drama
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PushSlot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Move
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SendsTxn

/-!
# Measuring the matrix slots

The same seating diagram can be read by measuring individual slots,
since the measuring functor is exact. Thus we can move endomorphisms
over to the cinema.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

namespace BSD.P2
open SharedCat

variable {I T C D : Type*}
  [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  [Category* C] [Abelian C] [Category* D] [Abelian D]
  {x y : Folio T}

namespace Folio

variable (X : Sh I T C)

theorem move (h : x ≤ y) : QSlot.Move X x.ps y.ps (y.d - x.d) := by
  refine ⟨sub_nonneg.mpr h.le, fun p hp => ?_⟩
  obtain ⟨q, hq, g⟩ := h.reach p hp
  refine (QSlot.killed X hq).mono ?_
  change q.1 ≤ p.1 + (y.d - x.d)
  rw [← sub_le_iff_le_add', le_sub_iff_add_le, add_comm, ← add_sub_assoc,
    ← sub_add_eq_add_sub, ← le_sub_iff_add_le]
  exact g

theorem restrict_eq [Finite I] [LinearOrder I] (h : x ≤ y) :
    restrict X h = (move X h).sat.Γ.app x.d y.d (by simp) := by
  refine congrArg (sections I C).map ((sends X h).fwd_eq _ ?_)
  unfold drop
  rw [QSlot.Move.π_sat, NatTrans.naturality]

end Folio

namespace Txn

variable [Finite I] [LinearOrder I]
variable (F : C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable (X : Sh I T C)

theorem pushSlot_folio (h : x ≤ y) :
    F.map (Folio.restrict X h) ≫ ((pushSlot F X y.ps).app y.d).hom =
      ((pushSlot F X x.ps).app x.d).hom ≫ Folio.restrict _ h := by
  rw [Folio.restrict_eq, Folio.restrict_eq]
  have m := Folio.move X h
  have r := rel_pushSlot F m.sat
  rw [pushSlot_qslot_move m] at r
  exact r.comm x.d y.d _

end Txn
end BSD.P2

namespace BSD.P3.Timepiece.Escapement.Drama

open SharedCat P2

variable {R : Realization} [R.World] {z : ℝ} {c p : Nat.Primes} {n : ℕ}
variable {I : Type} [Fintype I] [LinearOrder I]
variable (A : Drama R z c p n) (B : Block z I)

abbrev mat := A.program.mat B

abbrev cashier :=
  let _ := A.program
  R.apply (c.val ^ n) ((R.refining z c p).palettePlus n B.s)

theorem booth_regular (s : State p I) : QSlot.Regular (A.mat B) s.box.pins :=
  (A.program.isSheaf B).regular ((A.program.frame B).forest_clean .seam s.box.forest)

abbrev booth (s : State p I) := s.folio.val (A.mat B)

def seat (s : State p I) : (A.cashier B).obj (A.booth B s) ≅ (A.obj B s).obj :=
  (Txn.pushSlot (A.cashier B) (A.mat B) s.box.pins).app s.tw

variable {s t : State p I}

@[reassoc]
theorem seat_naturality (h : s ≤ t) :
    (A.cashier B).map (Folio.restrict _ (State.folio_mono h)) ≫ (A.seat B t).hom =
      (A.seat B s).hom ≫ (A.arr B h).hom :=
  Txn.pushSlot_folio ..

@[reassoc]
theorem seat_drop (s : State p I) :
    (A.cashier B).map ((Γmap (QSlot.π (A.mat B) s.box.pins)).app s.tw) ≫
        (A.seat B s).hom =
      (Sh.Γpush (A.cashier B) (A.mat B)).hom.app s.tw ≫ A.drop B s :=
  Txn.natRel_push_π ..

section

variable {Y : R.sat.RAb} {Z : Cinema R}

def usher (e : Y ≅ Z.obj) : End Y →+* End Z where
  toFun f := ⟨e.inv ≫ f ≫ e.hom⟩
  map_zero' := ObjectProperty.hom_ext _ (by
    change e.inv ≫ (0 : Y ⟶ Y) ≫ e.hom = 0
    simp)
  map_add' f g := ObjectProperty.hom_ext _ (by
    change e.inv ≫ (f.coeHom + g.coeHom) ≫ _ = (_ ≫ f.coeHom ≫ _) + (_ ≫ g.coeHom ≫ _)
    rw [Preadditive.add_comp, Preadditive.comp_add])
  map_one' := ObjectProperty.hom_ext _ (by simp)
  map_mul' f g := ObjectProperty.hom_ext _ (by
    change e.inv ≫ (g ≫ f) ≫ e.hom = (e.inv ≫ g ≫ e.hom) ≫ e.inv ≫ f ≫ e.hom
    simp)

end

def ush (s : State p I) : End (A.booth B s) →+* End (A.obj B s) :=
  (usher (A.seat B s)).comp ((A.cashier B).mapEndRingHom _)

@[reassoc]
theorem ush_hom (s : State p I) (f : End (A.booth B s)) :
    (A.seat B s).hom ≫ (A.ush B s f).hom =
      (A.cashier B).map f ≫ (A.seat B s).hom :=
  (A.seat B s).hom_inv_id_assoc _

@[reassoc]
theorem ush_naturality (h : s ≤ t) (f : End (A.booth B s)) (g : End (A.booth B t))
    (he : f ≫ Folio.restrict _ (State.folio_mono h) =
      Folio.restrict _ (State.folio_mono h) ≫ g) :
    A.ush B s f ≫ A.arr B h = A.arr B h ≫ A.ush B t g := by
  refine ObjectProperty.hom_ext _ ((cancel_epi (A.seat B s).hom).mp ?_)
  change _ ≫ (A.ush B s f).hom ≫ _ = _ ≫ (A.arr B h).hom ≫ _
  rw [ush_hom_assoc, ← seat_naturality_assoc, ← seat_naturality, ush_hom,
    ← (A.cashier B).map_comp_assoc, ← (A.cashier B).map_comp_assoc, he]

end BSD.P3.Timepiece.Escapement.Drama

end OAI.NumberTheory.BirchSwinnertonDyer
