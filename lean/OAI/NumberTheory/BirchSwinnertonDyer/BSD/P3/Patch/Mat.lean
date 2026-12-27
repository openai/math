module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Kernel
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Exact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatRepr
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cut.CutDirected
import Mathlib.Order.Filter.Finite

/-!
# Projectivity after modification

Sheafness by literal kernel; high projectivity by copresentation of sections
via that same kernel, plus flatness. Assumes high concentration for the
modified sheaf (e.g., by inertia).
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Function Filter BSD.SharedCat
open scoped BSD.SharedCat.Cut

namespace BSD.P3.Patch

open P2

variable {I : Type} [Finite I]
variable {T : Type} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {W : Type} [AddCommGroup W] [PartialOrder W]
  [IsOrderedAddMonoid W]
variable {P : Type*} [Category* P] [Preadditive P]
variable {N : Net I T} {r : RayData I W T}
variable {s : Type} [Fintype s]


section
variable {t : Type} [Finite t]

private theorem parts_sheaf {X : t → Sh I T (Obj P)} {A : Sh I T (Obj P)}
    (p : Parts X A) (h : ∀ j, r.IsSheaf (X j)) : r.IsSheaf A := by
  classical
  have hL : r.IsSheaf (∏ᶜ X) := .isLimit (limit.isLimit _) (fun j => h j.1)
  exact hL.of_iso ((Parts.product .finite).diagIso p (fun _ => Iso.refl _))

theorem MatrixKernel.sheaf
    {A : Sh I T (Obj P)} {X : s → Sh I T (Obj P)} {Y : t → Sh I T (Obj P)}
    {f : ∀ i, A ⟶ X i} {R : ∀ j i, X i ⟶ Y j}
    (k : MatrixKernel f R)
    (h : ∀ i, r.IsSheaf (X i)) (g : ∀ j, r.IsSheaf (Y j)) : r.IsSheaf A := by
  obtain ⟨U,V,p,q,a,ha⟩ := as_block R
  obtain ⟨w,⟨hw⟩⟩ := (iff_isKernel p q a ha (p.lift f) (p.lift_π f)).mp k
  apply RayData.IsSheaf.isLimit hw
  rintro (_|_)
  · exact parts_sheaf p h
  · exact parts_sheaf q g

private theorem parts_repr [HasFiniteBiproducts P]
    {X : t → Obj P} {A : Obj P} (p : Parts X A)
    (h : ∀ j, (reps P).essImage (X j)) : (reps P).essImage A := by
  classical
  exact (Obj.repr_product h).ofIso ((Parts.product .finite).diagIso p (fun _ => Iso.refl _))


theorem MatrixKernel.copresented [HasFiniteBiproducts P]
    {A : Obj P} {X : s → Obj P} {Y : t → Obj P}
    {f : ∀ i, A ⟶ X i} {R : ∀ j i, X i ⟶ Y j}
    (k : MatrixKernel f R)
    (h : ∀ i, (reps P).essImage (X i)) (g : ∀ j, (reps P).essImage (Y j)) :
    Obj.Copresented A :=
  let ⟨_,_,p,q,a,ha⟩ := as_block R
  let ⟨w,⟨hw⟩⟩ := (iff_isKernel p q a ha (p.lift f) (p.lift_π f)).mp k
  ⟨_,_,parts_repr p h,parts_repr q g,p.lift f,a,Fork.IsLimit.mono hw,.of_isKernel w hw⟩

variable [LinearOrder I] {A : Sh I T (Obj P)}

omit [IsOrderedAddMonoid W] in
theorem MatrixKernel.copresented_high [HasFiniteBiproducts P]
    {X : s → Sh I T (Obj P)} {Y : t → Sh I T (Obj P)}
    {f : ∀ i, A ⟶ X i} {R : ∀ j i, X i ⟶ Y j}
    (k : MatrixKernel f R)
    (h : ∀ i, IsPMat r (X i)) (g : ∀ j, IsPMat r (Y j)) :
    ∀ᶠ d in r.high, Obj.Copresented ((Γ A).obj d) := by
  filter_upwards [eventually_all.mpr (fun i => (h i).repr_high),
    eventually_all.mpr (fun j => (g j).repr_high)] with d h g
  exact ((k.app d).map (sections I (Obj P))).copresented h g


omit [AddCommGroup T] [IsOrderedAddMonoid T] in
theorem FlatValues.preservesEpi {d} (h : FlatValues A) (c : Concentrated A d) :
    ((Γ A).obj d).obj.PreservesEpimorphisms := by
  suffices ∀ {R S U : TestAb P} {f : R ⟶ S} {g : S ⟶ U}, IsSES f g →
      IsSES (((Γ A).obj d).obj.map f) (((Γ A).obj d).obj.map g)
    from ⟨fun g => (this (.kernel g)).epi⟩
  intro R S U f g e
  exact (Sh.ses_Γpush_iff (evalMap f) (evalMap g) A d).mpr
    (IsSES.ses_Γ_of_one (.of_app fun _ => .of_app fun _ => h e _ _)
      ((c.push (Obj.eval R)).isZero _ one_ne_zero))

end


variable {F G : Sh I T (Obj P)} {u : Skylight N F} {v : Skylight N G}

namespace Splice
variable [DecidableEq s] {B : Grid I N.P s}
variable (η : Splice u v B)
include η

private theorem as_kernel {k} (hk : B.Clears k) {l M} (hm : B.Probe l M) :
    MatrixKernel (fun i => (η.out k hk i).asNat)
      (fun j i => (TMap.translate (N.cost k).val).functor.whiskerLeft
        (u.constraints k l M j i)) :=
  .of_app fun _ => η.kernel hk hm rfl

theorem sheaf (h : r.IsSheaf F) : r.IsSheaf G := by
  obtain ⟨k,hk⟩ := B.clear
  obtain ⟨l,M,hm⟩ := B.probe
  exact (η.as_kernel hk hm).sheaf (fun _ => h.translate _) (fun _ => (h.qslot _).translate _)

end Splice

variable [IsDirectedOrder W] [LinearOrder I]

theorem flatValues_pMat (h : IsPMat r F) : FlatValues F :=
  fun e => h.ses_chart e


namespace Splice
variable [HasFiniteBiproducts P] [IsIdempotentComplete P]
variable [DecidableEq s] {B : Grid I N.P s}
variable (η : Splice u v B)
include η

theorem isPMat (hb : B.Built) (h : IsPMat r F)
    (c : r.ConcentratedHigh (RΓ G)) : IsPMat r G where
  toIsSheaf := η.sheaf h.toIsSheaf
  conc_high := c
  repr_high := by
    obtain ⟨k,hk⟩ := B.clear
    obtain ⟨l,M,hm⟩ := B.probe
    have reg (i) (n : ℕ) : QSlot.Regular F [n • N.c i] :=
      QSlot.regular_singleton.mpr ((reg_iff_test ..).mpr fun t =>
        Space.injective_shift_nsmul ((u.eval t).box.one i) n)
    have cop := (η.as_kernel hk hm).copresented_high (r := r)
      (fun _ => h.translate _) (fun _ => (h.qslot (reg _ _)).translate _)
    filter_upwards [cop,c] with d hd cd
    have := FlatValues.preservesEpi (η.flatValues hb (flatValues_pMat h)) cd
    exact hd.repr

end Splice
end BSD.P3.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
