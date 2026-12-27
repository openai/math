module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Section
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Txn.Same
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRebase
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.High
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Descends
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Slot
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Virtual

/-!
# Window transactions at changed coefficients

`Step.txnToG` compares the ambient models on a window step after
coefficient push. `Step.slotTxnG` compares the quotient models for
matching regular slots. Both satisfy composition and compatibility with
further changes of coefficients.


-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits
namespace BSD.P2.Txn
open SharedCat Filter

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]
variable {F F' : C ⥤ D} {G : D ⥤ E}
variable {τ τ' : TMap T U} {σ : TMap U V}
variable {X X₁ : Sh I T C} {Y Y₁ : Sh J U D} {Z Z₁ : Sh K V E}
variable {S : Txn F τ X Y} {S' : Txn F' τ' X Y}

namespace NatRel
lemma identity (f : X ⟶ X₁) : (id X).NatRel (id X₁) f f := by
  intro x
  exact (Category.comp_id _).trans (Category.id_comp _).symm

set_option backward.isDefEq.respectTransparency false in
lemma seq {S₁ : Txn F τ X₁ Y₁} {R : Txn G σ Y Z} {R₁ : Txn G σ Y₁ Z₁}
    {f : X ⟶ X₁} {g : Y ⟶ Y₁} {k : Z ⟶ Z₁}
    (h : S.NatRel S₁ f g) (e : R.NatRel R₁ g k) :
    (S.trans R).NatRel (S₁.trans R₁) f k := by
  intro x
  simp only [Txn.trans, Iso.trans_hom, Functor.mapIso_hom, Functor.comp_map]
  rw [← G.map_comp_assoc, h x, G.map_comp_assoc, e _, Category.assoc]
  rfl

end NatRel

namespace Same
variable {A B : Type}
variable [AddCommGroup A] [PartialOrder A] [IsOrderedAddMonoid A] [IsDirectedOrder A]
variable [AddCommGroup B] [PartialOrder B] [IsOrderedAddMonoid B] [IsDirectedOrder B]
variable {r : RayData I A T} {s : RayData J B U}

lemma descend [PreservesFiniteColimits F]
    {S₁ : Txn F τ X₁ Y₁} {S₁' : Txn F' τ' X₁ Y₁}
    {f : X ⟶ X₁} {g : Y ⟶ Y₁}
    (e : S.Same S') (rays : τ.Rays r s)
    (epi : ∀ᶠ d in r.high, Epi ((Γmap f).app d))
    (hY : s.IsWeak Y₁)
    (h : S.NatRel S₁ f g) (h' : S'.NatRel S₁' f g) :
    S₁.Same S₁' := by
  cases e
  apply of_eq
  apply Txn.ext_high hY rays
  filter_upwards [epi] with d hd
  ext : 1
  exact (cancel_epi _).mp ((h d).trans (h' d).symm)

variable {C' D' : Type*} [Category* C'] [Category* D'] [Abelian C'] [Abelian D']
variable {X' : Sh I T C'} {Y' : Sh J U D'}
variable {i : C ⥤ C'} {j : D ⥤ D'} {H : C' ⥤ D'}

private lemma base (S : Txn F τ X Y)
    (p : Txn i (TMap.id T) X X') (q : Txn j (TMap.id U) Y Y')
    (e : i ⋙ H = F ⋙ j) (h : Transfers τ X' Y') :
    (p.trans (S.rebase p q (eqToIso e) h)).Same (S.trans q) := by
  apply of_agrees e (by rfl)
  intro x
  change _ = _ ≫ (Γ Y').map (𝟙 (τ x))
  rw [(Γ Y').map_id]; refine Eq.trans ?_ (Category.comp_id _).symm
  exact (S.rebase_app p q (eqToIso e) h x).symm

end Same
end BSD.P2.Txn
namespace BSD.P2.Obj
universe h
variable {P Q R : Type*} [Category.{h} P] [Category.{h} Q] [Category.{h} R]
  [Preadditive P] [Preadditive Q] [Preadditive R]
lemma changeId_hom_eq : (changeId P).hom = eqToHom change_id := rfl
lemma changeComp_hom_eq (F : P ⥤ Q) (G : Q ⥤ R) [F.Additive] [G.Additive] :
    (changeComp F G).hom = eqToHom (change_comp F G) := rfl
end BSD.P2.Obj

namespace BSD.P4.WX

open P2 SharedCat

variable {C : Context} {W V U : WX C} (g : Glass C.R)

lemma same_pushModel (k : g.Over) (w) :
    (W.pushModel (g.trans k) w).Same
      ((W.pushModel g w).trans (W.moreX g k w)) := by
  rw [pushModel_trans]
  exact (Txn.Same.change _ _).symm

namespace Step
variable (s : W.Step V) (t : V.Step U)

abbrev obsG := Obj.change (s.pullG g)

lemma refl_obsG : (refl W).obsG g = 𝟭 _ :=
  (Obj.change_congr (refl_pullIn _ _)).trans Obj.change_id

lemma trans_obsG : (s.trans t).obsG g = s.obsG g ⋙ t.obsG g :=
  (Obj.change_congr (s.trans_pullIn t _)).trans (Obj.change_comp ..)

lemma obsG_more (k : g.Over) :
    s.obsG g ⋙ k.change V = k.change W ⋙ s.obsG (g.trans k) :=
  Obj.change_square (s.pullIn_pushVP k)

section Model

variable {x : W.α → Wrd W.I} {y : V.α → Wrd V.I} {z : U.α → Wrd U.I}

/-- Window step transaction at changed coefficients. -/
def txnToG (hx : W.Valid x) (e : s.word x = y) :
    Txn (s.obsG g) s.tm (W.XG g x) (V.XG g y) :=
  (s.txnTo hx e).rebase (W.pushModel g x) (V.pushModel g y)
    (eqToIso (s.obsG_more (.clear _) g).symm)
    ((s.txnTo hx e).transfers_rebase (W.pushModel g x) (V.pushModel g y)
      (eqToIso (s.obsG_more (.clear _) g).symm) s.rays
      (W.isPMatG g hx).toIsWeak
      (V.isPMatG g (e ▸ s.valid hx)).toIsWeak
      (W.isPMat hx).conc_high)

lemma same_txnTo_push (hx : W.Valid x) (e : s.word x = y) :
    ((W.pushModel g x).trans (s.txnToG g hx e)).Same
      ((s.txnTo hx e).trans (V.pushModel g y)) :=
  Txn.Same.base ..

private lemma same_txnTo_refl (hx : W.Valid x) :
    ((refl W).txnTo hx (refl_word x)).Same (Txn.id _) :=
  by
    have h := txnTo_refl_agrees hx
    rw [Obj.changeId_hom_eq] at h
    exact Txn.Same.of_agrees (refl_obsG (.clear _)) refl_tm h

private lemma same_txnTo_trans (hx : W.Valid x) (hy : V.Valid y)
    (e : s.word x = y) (f : t.word y = z) :
    ((s.trans t).txnTo hx (show (s.trans t).word x = z by rw [trans_word,e,f])).Same
      ((s.txnTo hx e).trans (t.txnTo hy f)) :=
  by
    have h := s.txnTo_trans_agrees t hx hy e f
    rw [Obj.changeComp_hom_eq] at h
    exact Txn.Same.of_agrees (s.trans_obsG (.clear _) t) (s.trans_tm t) h

lemma same_txnToG_refl (hx : W.Valid x) :
    ((refl W).txnToG g hx (refl_word x)).Same (Txn.id _) := by
  apply Txn.Same.cancel (W.pushModel g x) (fun x => ⟨x,rfl⟩) (refl_obsG g)
  refine (same_txnTo_push ..).trans ?_
  refine ((same_txnTo_refl hx).post _).trans ?_
  exact (Txn.Same.id_seq _).trans (Txn.Same.seq_id _).symm

lemma same_txnToG_trans (hx : W.Valid x) (hy : V.Valid y)
    (e : s.word x = y) (f : t.word y = z) :
    ((s.trans t).txnToG g hx (show (s.trans t).word x = z by rw [trans_word,e,f])).Same
      ((s.txnToG g hx e).trans (t.txnToG g hy f)) := by
  apply Txn.Same.cancel (W.pushModel g x) (fun x => ⟨x,rfl⟩) (s.trans_obsG g t)
  refine (same_txnTo_push ..).trans ?_
  refine ((s.same_txnTo_trans t hx hy e f).post _).trans ?_
  refine (Txn.Same.assoc ..).trans ?_
  refine ((t.same_txnTo_push g hy f).symm.pre _).trans ?_
  refine (Txn.Same.assoc ..).symm.trans ?_
  refine ((s.same_txnTo_push g hx e).symm.post _).trans ?_
  exact Txn.Same.assoc ..


lemma same_txnToG_more (k : g.Over) (hx : W.Valid x) (e : s.word x = y) :
    ((s.txnToG g hx e).trans (V.moreX g k y)).Same
      ((W.moreX g k x).trans (s.txnToG (g.trans k) hx e)) := by
  apply Txn.Same.cancel (W.pushModel g x) (fun x => ⟨x,rfl⟩) (s.obsG_more g k)
  refine (Txn.Same.assoc ..).symm.trans ?_
  refine ((s.same_txnTo_push g hx e).post _).trans ?_
  refine (Txn.Same.assoc ..).trans ?_
  refine ((same_pushModel g k y).symm.pre _).trans ?_
  refine (s.same_txnTo_push (g.trans k) hx e).symm.trans ?_
  refine ((same_pushModel g k x).post _).trans ?_
  exact Txn.Same.assoc ..

end Model


section Slot

variable {g}
variable {x : W.Tray} {y : V.Tray} {z : U.Tray}

lemma descends_txnToG (hx : x.BlankG g) (hy : y.BlankG g) (e : s.MatchTray x y) :
    (s.txnToG g hx.valid e.w).Descends x.ps y.ps :=
  (s.txnToG g hx.valid e.w).descends s.rays hx.ambient.toIsWeak hy.ambient.toIsWeak
    hx.ambient.conc_high hx.regular hy.regular (fun _ => e.ps.symm.mem_iff)

/-- Step transaction on matching regular slots. -/
abbrev slotTxnG (hx : x.BlankG g) (hy : y.BlankG g) (e : s.MatchTray x y) :
    Txn (s.obsG g) s.tm (x.slotG g) (y.slotG g) :=
  (s.txnToG g hx.valid e.w).qslot (s.descends_txnToG hx hy e)

lemma slotTxnG_π (hx : x.BlankG g) (hy : y.BlankG g) (e : s.MatchTray x y) :
    (s.txnToG g hx.valid e.w).NatRel (s.slotTxnG hx hy e) (x.πG g) (y.πG g) :=
  Txn.natRel_π _ (s.descends_txnToG hx hy e)

lemma same_slotTxnG_refl (hx : x.BlankG g) :
    ((refl W).slotTxnG hx hx (.refl x)).Same (Txn.id _) :=
  (same_txnToG_refl g hx.valid).descend (refl W).rays
    (hx.regular.epi_high hx.ambient.conc_high)
    hx.pm.toIsWeak ((refl W).slotTxnG_π hx hx (.refl x)) (.identity _)

lemma same_slotTxnG_trans (hx : x.BlankG g) (hy : y.BlankG g) (hz : z.BlankG g)
    (e : s.MatchTray x y) (f : t.MatchTray y z) :
    ((s.trans t).slotTxnG hx hz (e.trans f)).Same
      ((s.slotTxnG hx hy e).trans (t.slotTxnG hy hz f)) :=
  (s.same_txnToG_trans g t hx.valid hy.valid e.w f.w).descend (s.trans t).rays
    (hx.regular.epi_high hx.ambient.conc_high)
    hz.pm.toIsWeak ((s.trans t).slotTxnG_π hx hz (e.trans f))
    ((s.slotTxnG_π hx hy e).seq (t.slotTxnG_π hy hz f))

attribute [local instance] comp_preservesFiniteColimits

lemma same_slotTxnG_more (k : g.Over)
    (hx : x.BlankG g) (hy : y.BlankG g) (e : s.MatchTray x y) :
    ((s.slotTxnG hx hy e).trans (y.moreSlot g k)).Same
      ((x.moreSlot g k).trans (s.slotTxnG (hx.more k) (hy.more k) e)) :=
  (s.same_txnToG_more g k hx.valid e.w).descend (s.rays.trans (.id _))
    (hx.regular.epi_high hx.ambient.conc_high)
    (hy.more k).pm.toIsWeak
    ((s.slotTxnG_π hx hy e).seq (y.moreSlot_π g k))
    ((x.moreSlot_π g k).seq (s.slotTxnG_π (hx.more k) (hy.more k) e))

end Slot
end Step
end BSD.P4.WX

end OAI.NumberTheory.BirchSwinnertonDyer
