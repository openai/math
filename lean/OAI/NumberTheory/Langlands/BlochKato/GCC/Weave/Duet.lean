module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.Weave.Delay
public import OAI.NumberTheory.Langlands.LieAlg.LieTangent

/-!
# Cartan correspondence
-/

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.GCC.Weave

open LieTheory.Langlands

open Function
open scoped RealInnerProductSpace

variable {G P : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [Group P] [TopologicalSpace P] [IsCompactLie P]
  {T : SubTor G} {S : SubTor P} {r : G → P → Prop}

structure Duet (T : SubTor G) (S : SubTor P) (r : G → P → Prop) where
  echo : Echo r
  max : T.IsMax
  max' : S.IsMax
  f : T.S ≃ₜ* S.S
  d : T.h ≃ₗ[ℝ] S.h
  agree (t : T.S) : Agrees r t.val (f t).val
  exp (x) : f (T.exp x) = S.exp (d x)
  k : T.h ≃ₗ[ℝ] S.h
  inner (m x) : ⟪k m,d x⟫ = ⟪m,x⟫

def Duet.symm (D : Duet T S r) : Duet S T (flip r) where
  echo := D.echo.symm
  max := D.max'
  max' := D.max
  f := D.f.symm
  d := D.d.symm
  agree t := by simpa using (D.agree (D.f.symm t)).symm
  exp x := D.f.injective (by rw [D.f.apply_symm_apply,D.exp,D.d.apply_symm_apply])
  k := D.k.symm
  inner m x := by rw [← D.inner,D.d.apply_symm_apply,D.k.apply_symm_apply]

variable [TorusTheory.{0}]

open LieAlg

private def seats (T : SubTor G) : LieAlg T.S ≃ₗ[ℝ] T.h :=
  (tangentEquiv T.S).toLinearEquiv

private theorem exp_seat (x : LieAlg T.S) :
    T.exp (seats T x) = exp x := by
  apply Subtype.ext
  rw [T.coe_exp]
  change exp (tangentEquiv T.S x).val = _
  rw [coe_tangentEquiv,exp_map]
  rfl

private theorem derive (f : T.S ≃ₜ* S.S) :
    ∃ d : T.h ≃ₗ[ℝ] S.h, ∀ x, f (T.exp x) = S.exp (d x) := by
  let g : T.S →ₜ* S.S := f
  let b := LieEquiv.ofBijective (LieAlg.map g)
    ⟨map_injective g f.injective,map_surjective g f.surjective⟩
  refine ⟨(seats T).symm.trans (b.toLinearEquiv.trans (seats S)),fun x => ?_⟩
  obtain ⟨x,rfl⟩ := (seats T).surjective x
  rw [exp_seat,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,
    LinearEquiv.trans_apply,exp_seat]
  exact (exp_map g x).symm

theorem Echo.duet [ConnectedSpace G] [ConnectedSpace P]
    (e : Echo r) (hT : T.IsMax) (hS : S.IsMax) :
    Nonempty (Duet T S r) := by
  obtain ⟨f,a⟩ := e.torus hT hS
  obtain ⟨d,hd⟩ := derive f
  let k : T.h ≃ₗ[ℝ] S.h := LinearEquiv.ofLinearMap
    d.symm.toLinearMap.adjoint d.toLinearMap.adjoint
    (by rw [← LinearMap.adjoint_comp,d.comp_symm,LinearMap.adjoint_id])
    (by rw [← LinearMap.adjoint_comp,d.symm_comp,LinearMap.adjoint_id])
  refine ⟨e,hT,hS,f,d,a,hd,k,fun m x => ?_⟩
  exact (LinearMap.adjoint_inner_left d.symm.toLinearMap (d x) m).trans
    (congrArg _ (d.symm_apply_apply x))

theorem Duet.weyl (D : Duet T S r) (w : T.W) :
    ∃ v : S.W, ∀ x, D.d (w.val x) = v.val (D.d x) := by
  obtain ⟨t,ht⟩ := drone T
  obtain ⟨v,hv⟩ := (D.max'.isConj_iff _ _).mp (D.echo.transfer
    (D.agree t) (D.agree _) ((D.max.isConj_iff _ _).mpr ⟨w,rfl⟩))
  have eq (s) : S.onS v (D.f s) = D.f (T.onS w s) := by
    refine ht.induction_on s (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro n
    rw [map_zpow,map_zpow,map_zpow,map_zpow,hv]
  refine ⟨v,fun x => Subtype.ext (eq_of_exp_smul (fun c => ?_))⟩
  have k := eq (T.exp (c • x))
  rw [D.exp,S.onS_exp,T.onS_exp,D.exp] at k
  simp only [map_smul] at k
  replace k := congrArg Subtype.val k.symm
  rw [S.coe_exp,S.coe_exp] at k
  exact k

end OAI.NumberTheory.Langlands.BlochKato.GCC.Weave
