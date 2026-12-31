module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.Cross
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR.DAPI
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.FCx.FKunneth
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.GMod.Kunneth.See

/-! # Field extension via the cross product -/

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR

open CategoryTheory HTheory
open scoped TensorProduct

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {X : Over (spec K)} {Y : Over (spec L)}

def fromScalar : L →ₗ[K] ((total (basePt L)).res (algebraMap K L)).H 0 where
  toFun y := y • unit (basePt L)
  map_add' x y := add_smul x y (unit (basePt L))
  map_smul' r x :=
    show (r • x) • unit (basePt L) = algebraMap K L r • x • unit (basePt L) by
      rw [Algebra.smul_def,mul_smul]

def undo (X : Over (spec K)) (n) : (total X).H n →ₗ[K] H full X n :=
  ⟨⟨fun x => x, fun _ _ => rfl⟩, fun _ _ => rfl⟩

variable (pt : (alg (basePt L)).Point)
  (g : Skew (algebraMap K L) Y X)

lemma cross_scalar (n) (x : H full X n) (r : L) :
    (cross g (toBase Y)).H (Nat.add_zero n) x (fromScalar (K:=K) r) =
      r • map full (algebraMap K L) g.f g.w n x :=
  (cross_H g (toBase Y) (Nat.add_zero n) x (r • unit (basePt L))).trans (by rw [map_smul,pull_unit,map_smul,cup_unit])

include pt

set_option backward.isDefEq.respectTransparency.types false in
lemma cross_read (k : (cross g (toBase Y)).desc.Good) (n) :
    ∃ r : H full Y n →+ L ⊗[K] H full X n,
      ∀ y x, r (y • map full (algebraMap K L) g.f g.w n x) = y ⊗ₜ x := by
  let e := LinearEquiv.ofBijective (fromScalar (K:=K) (L:=L)) pt.1
  let h := (cross g (toBase Y)).kunneth k
  let p := (TensorProduct.comm K _ _).toLinearMap ∘ₗ
    TensorProduct.map (undo X n) e.symm.toLinearMap ∘ₗ h.see (Nat.add_zero n)
  refine ⟨p.toAddMonoidHom,fun y x => ?_⟩
  rw [← cross_scalar]
  change p ((cross g (toBase Y)).H _ x (e y)) = _
  rw [LinearMap.comp_apply,LinearMap.comp_apply,h.see_self,
    TensorProduct.map_tmul,LinearEquiv.coe_coe e.symm,e.symm_apply_apply]
  rfl

lemma bc_inj (k : (cross g (toBase Y)).desc.Good) (n) :
    Function.Injective (HTheory.extendSL (map full (algebraMap K L) g.f g.w n)) := by
  obtain ⟨r,h⟩ := cross_read pt g k n
  refine Function.LeftInverse.injective (g := r) ?_
  intro x; induction x <;> simp [*]

lemma bc_gen (k : (cross g (toBase Y)).desc.Good) (n a) (M : Submodule L (H full Y n))
    (h : ∀ x ∈ Fil X n a, map full (algebraMap K L) g.f g.w n x ∈ M) :
    Fil Y n a ≤ M := by
  intro z hz
  refine (cross g (toBase Y)).filtered k (p:=a) (fun z => z ∈ M) M.zero_mem (fun _ _ => M.add_mem)
    ?_ ((flagH_iff Y z a).mpr hz)
  intro i j e s t le x y hx hy
  by_cases zero : y = 0
  · rw [zero,map_zero]; exact M.zero_mem
  have : j = 0 := by
    by_contra ne; exact zero ((pt.2 j ne).allEq ..)
  subst j
  have : t = 0 := by
    by_contra ne
    have m := (flagH_iff (basePt L) y t).mp hy
    erw [Fil_bot _ (Nat.pos_of_ne_zero ne),Submodule.mem_bot] at m
    exact zero m
  subst t
  simp only [Nat.add_zero] at e le
  subst i
  obtain ⟨r,hr⟩ := pt.1.2 y
  obtain rfl : y = fromScalar (K:=K) r := hr.symm
  erw [cross_scalar]
  exact M.smul_mem r (h x (Fil_anti _ _ le ((flagH_iff ..).mp hx)))

public lemma bc_by_cross (k : (cross g (toBase Y)).desc.Good) (n) :
    Function.Bijective (HTheory.extendSL (map full (algebraMap K L) g.f g.w n)) ∧
    ∀ a, Submodule.span L (map full (algebraMap K L) g.f g.w n '' (Fil X n a : Set _)) =
      Fil Y n a := by
  refine ⟨⟨bc_inj pt g k n,?_⟩,?_⟩
  · apply LinearMap.range_eq_top.mp
    apply top_unique
    rw [← Fil_zero Y n]
    exact bc_gen pt g k n 0 _ fun x _ => ⟨1 ⊗ₜ x, by rw [HTheory.extendSL_tmul,one_smul]⟩
  · intro a
    exact le_antisymm
      (Submodule.span_le.mpr (Set.image_subset_iff.mpr fun _ => map_Fil _ _ _))
      (bc_gen pt g k n a _ fun x hx => Submodule.subset_span ⟨x,hx,rfl⟩)

end OAI.AlgebraicGeometry.Langlands.EtaleTheory.DR
