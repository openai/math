module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Pt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.High
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SatHigh
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.Shift

/-!
# Recovering morphisms from the action on vectors
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

open CategoryTheory Limits Filter P2 SharedCat

variable {I J K : Type*} [Finite I] [LinearOrder I] [Finite J] [LinearOrder J]
variable [Finite K] [LinearOrder K]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {V : Type*} [AddCommGroup V] [Preorder V] [IsOrderedAddMonoid V]
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
variable [Abelian C] [Abelian D] [Abelian E]

variable {A B H : Type}
variable [AddCommGroup A] [PartialOrder A]
variable [AddCommGroup B] [PartialOrder B]
variable [AddCommGroup H] [PartialOrder H]

variable [IsOrderedAddMonoid A] [IsDirectedOrder A]
variable [IsOrderedAddMonoid B] [IsDirectedOrder B]
variable [IsOrderedAddMonoid H] [IsDirectedOrder H]
variable {X : Sh I T C} {Y : Sh J U D} {Z : Sh K V E}
variable {r : RayData I A T} {s : RayData J B U} {t : RayData K H V}

variable [HasVectors C] [HasVectors D] [HasVectors E]
variable [VectorSpan C] [VectorSpan D] [VectorSpan E]

def P2.RayData.SpannedHigh (r : RayData I A T) (X : Sh I T C) : Prop :=
  ∀ᶠ x in r.high, Vec.Spanned ((Γ X).obj x)

variable {X' : Sh I T C} {Y' : Sh J U D}

theorem SharedCat.Sat.ext_pt [HasFilteredColimitsOfSize.{0,0} C] [AB5OfSize.{0,0} C]
    [HasColimitsOfShape (Cut A) C]
    (hX : r.IsSheaf X) (hX' : r.IsSheaf X')
    (hx : r.SpannedHigh X) (hx' : r.SpannedHigh X')
    {d : T} {f g : Sat X X' d} (e : ∀ x, f.pt x = g.pt x) :
    f = g := by
  apply Sat.ext_Γ_high hX hX'
  filter_upwards [hx, (r.high_shift d).eventually hx'] with a ha ha'
  exact ha.ext ha' fun v _ => Pt.mk_eq_mk.mp (e ⟨a,v⟩)

namespace P2.Txn

variable {F : C ⥤ D} [Vec.Push F] [Vec.SpanPush F] {τ σ : TMap T U}

theorem ext_pt (rays : τ.Rays r s) (hY : s.IsWeak Y)
    (hx : r.SpannedHigh X)
    {S S' : Txn F τ X Y} (e : ∀ x, S.pt x = S'.pt x) : S = S' := by
  apply ext_high hY rays
  filter_upwards [hx] with a ha
  apply Iso.ext
  have b := ha.push F
  apply b.ext (b.iso (S.app a)).spanned
  rintro _ ⟨v,-,rfl⟩
  exact Pt.mk_eq_mk.mp (e ⟨a,v⟩)


theorem rel_pt (rays : σ.Rays r s) (hY : s.IsWeak Y')
    (hx : r.SpannedHigh X) (hx' : r.SpannedHigh X')
    {S : Txn F τ X Y} {R : Txn F σ X' Y'}
    {d : T} {e : U} {f : Sat X X' d} {g : Sat Y Y' e}
    (h : ∀ x, g.pt (S.pt x) ≤ R.pt (f.pt x)) : S.Rel R f g := by
  have fee : Fee τ σ d e := by
    intro a b ab
    exact (Pt.deg_mono (h ⟨a,0⟩)).trans (σ.monotone ab)
  apply rel_high rays hY fee
  filter_upwards [hx, (r.high_shift d).eventually hx'] with a ha ha'
  apply (ha.push F).ext ((ha'.push F).iso (R.app (a + d))).spanned
  rintro _ ⟨v,-,rfl⟩
  rw [Vec.ap_comp, Vec.ap_comp, Vec.push_ap]
  obtain ⟨_,hv⟩ := g.pt_le_iff.mp (h ⟨a,v⟩)
  exact hv.symm

theorem natRel_pt (rays : τ.Rays r s) (hY : s.IsWeak Y')
    (hx : r.SpannedHigh X) (hx' : r.SpannedHigh X')
    {S : Txn F τ X Y} {R : Txn F τ X' Y'}
    {f : X ⟶ X'} {g : Y ⟶ Y'}
    (h : ∀ x, (S.pt x).ap g = R.pt (x.ap f)) : S.NatRel R f g := by
  rw [← rel_ofNat]
  exact rel_pt rays hY hx hx' (fun x => by simpa using (h x).le)

end P2.Txn

theorem P2.Stack.ext_pt {μ : BiAdd C D E} [Vec.Prod μ] [Vec.SpanProd μ]
    {τ : TMap₂ T U V}
    (hl : ∀ x, (τ.left x).Rays s t) (hr : ∀ y, (τ.right y).Rays r t)
    (hZ : t.IsWeak Z) (hx : r.SpannedHigh X) (hy : s.SpannedHigh Y)
    {S S' : Stack μ τ X Y Z} (e : ∀ x y, S.pt x y = S'.pt x y) :
    S = S' := by
  apply Stack.ext_high hZ hl hr
  filter_upwards [hx] with a ha
  filter_upwards [hy] with b hb
  apply Iso.ext
  have c := ha.prod hb μ
  apply c.ext (c.iso (S.app a b)).spanned
  rintro _ ⟨v,-,w,-,rfl⟩
  exact Pt.mk_eq_mk.mp (e ⟨a,v⟩ ⟨b,w⟩)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD
