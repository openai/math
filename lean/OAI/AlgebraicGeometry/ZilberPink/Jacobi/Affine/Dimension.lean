module

public import OAI.AlgebraicGeometry.ZilberPink.AG.SmoothAn
public import OAI.AlgebraicGeometry.ZilberPink.AG.Prod
import OAI.AlgebraicGeometry.ZilberPink.AG.HolDim
import OAI.AlgebraicGeometry.ZilberPink.AG.FiberUpper
import OAI.AlgebraicGeometry.ZilberPink.AG.Generic
import OAI.AlgebraicGeometry.ZilberPink.AG.Birational

/-!
# Dimension criterion for a smooth chart to be connected
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi

open OAI.NumberTheory.Transcendence Analytic AG _root_.AlgebraicGeometry Set

variable {X Y : Type} [Var X] [Var Y] {n : ℕ}

lemma equidim {u : Set X} (o : ZO u) (ne : u.Nonempty)
    (h : ∀ x : X, HasDim x n) : dimZ u = n := by
  obtain ⟨v,p,x,k⟩ := o.zk.exists_hasDim_patch ne

  exact k.unique ((HolIsoAt.subtype_val ((o.inter p).isOpen.mem_nhds x.prop)).hasDim_iff.mpr
    (h _))

variable [Smooth (model Y).π] [ConnectedSpace Y]
variable (hx : ∀ x : X, HasDim x n) (hy : ∀ y : Y, HasDim y n)
variable {f : X → Y} (m : Morph f)
include hx hy m

lemma full_dense {u : Set X} (o : ZO u) (ne : u.Nonempty) (inj : InjOn f u) :
    zcl (f '' u) = univ := by
  have y : ZI (univ : Set Y) := zi_univ_of_smooth inferInstance
  refine (y.zcl_eq_zcl_of_dimZ (ne.image f) (by simp) ?_).trans zcl_univ
  rw [m.dimZ_image_injOn o.zk inj subset_rfl,equidim o ne hx,
    equidim zo_univ univ_nonempty hy]

variable [Nonempty X]

lemma full_zi {u : Set X} (o : ZO u) (den : Dense u) (inj : InjOn f u) :
    ZI (univ : Set X) := by
  refine ⟨univ_nonempty,?_⟩
  intro a b (oa : ZO a) (ob : ZO b) na nb
  rw [univ_inter] at na nb ⊢
  have da := full_dense hx hy m (oa.inter o) (den.inter_open_nonempty _ oa.isOpen na)
    (inj.mono inter_subset_right)
  have db := full_dense hx hy m (ob.inter o) (den.inter_open_nonempty _ ob.isOpen nb)
    (inj.mono inter_subset_right)

  have ia : ZI (f '' (a ∩ u)) := zi_zcl.mp (da.symm ▸ zi_univ_of_smooth inferInstance)
  obtain ⟨v,ov,nv,kv⟩ := ia.exists_open ((oa.inter o).zk.image m)
  rw [da,univ_inter] at kv
  have : (v ∩ f '' (b ∩ u)).Nonempty := by
    by_contra h
    have := zcl_minimal (s := f '' (b ∩ u)) (fun z m n => h ⟨z,n,m⟩) ov.compl
    rw [db] at this
    exact this trivial nv.some_mem.2
  obtain ⟨_,v₀,x,xm,rfl⟩ := this
  obtain ⟨z,zm,e⟩ := kv v₀
  exact ⟨x,inj zm.2 xm.2 e ▸ zm.1,xm.1⟩

lemma full_open (inj : Function.Injective f) : OpenImm f :=
  m.openImm_of_normal inj
    (image_univ ▸ full_dense hx hy m zo_univ univ_nonempty inj.injOn)
    (full_zi hx hy m zo_univ dense_univ inj.injOn) (normalVar_of_smooth inferInstance)

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
