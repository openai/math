module
public import OAI.NumberTheory.BSD.AG.Rel.RelativeProof
import OAI.NumberTheory.BSD.AG.VB.ConstantRank

/-!
# Using bundle kernels and cokernels
-/

public section
namespace OAI.NumberTheory.BSD.C11.AuxGeom

open AG
open scoped AuxFast
local notation "k" => Kalg

private theorem test [Basic] (X : Shape) [Good X] : DetectZero (Set.range X.point) :=
  (Basic.tors X).mono (by rintro _ ⟨_,rfl⟩; exact ⟨_,rfl⟩)

theorem fibAPI [Basic] : FibAPI where
  ext_tors h := (Basic.tors _).hom_ext (by rintro _ ⟨t,rfl⟩; exact h t)
  inj h := (Basic.dense _).inj (by rintro _ ⟨x,rfl⟩; exact SplitInj.of_field (K := k) (h x))
  surj h := (Basic.dense _).surj (by rintro _ ⟨x,rfl⟩; exact h x)
  ses i e s := (Basic.dense _).ses_of_detectZero (test _) (by
    rintro _ ⟨x,rfl⟩
    exact ⟨i x,e x,s x⟩)
  image f n h := by
    obtain ⟨G,i,p,hi,hp,e,-⟩ := (Basic.dense _).image (test _) f n (by
      rintro _ ⟨x,rfl⟩
      exact SplitRank.of_field (K := k) (h x))
    exact ⟨G,i,p,hi,hp,e⟩
  lift_tors hi f h := hi.exists_lift_of_detect (Basic.tors _) f (by
    rintro _ ⟨t,rfl⟩
    exact h t)
  desc_tors hp f h := hp.exists_desc_of_detect (Basic.tors _) f (by
    rintro _ ⟨t,rfl⟩
    exact h t)

namespace Direct

theorem kernels [FibAPI] (Y : Shape) [Good Y] : Kernels Y := by
  intro E F f d h
  obtain ⟨G,j,p,hj,hp,rfl⟩ := FibAPI.image f (Module.finrank k (Fib E) - d.toNat)
    (fun y => by
      have := (fib f y).finrank_range_add_finrank_ker
      rw [← h y]
      omega)
  obtain ⟨B,i,hes⟩ := hp.ker
  refine ⟨B,i,hes.inj,fun y v => ?_⟩
  have hj' : Function.Injective (fib j y) := hj (Y.point y)
  rw [fib_comp_apply, map_eq_zero_iff _ hj']
  exact hes.exact (Y.point y) v

theorem relative [Basic] [FibAPI]
    (p : ∀ (Y X : Shape) [Good Y] [Good X], Prepared Y X) :
    Relative :=
  relative_of_prepared p (fun _ _ _ _ _ hf => hf.coker) kernels

end Direct
end OAI.NumberTheory.BSD.C11.AuxGeom
