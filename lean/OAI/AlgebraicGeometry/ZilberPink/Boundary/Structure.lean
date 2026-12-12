module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Radial
import OAI.AlgebraicGeometry.ZilberPink.Boundary.Symplectic
import OAI.NumberTheory.Transcendence.Groups.Structure.Reductive

/-!
# Algebraic subgroups of J

Unipotent radical: precisely the kernel of projection, using reductivity
of GSp and that each element of the kernel is 1 plus a square-zero
matrix. The central line is also algebraic.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)
open Tri

lemma N_sq (v z) : ((S.N v z).val.val - 1)^2 = 0 := by
  apply toLin'.injective
  rw [map_zero]
  refine LinearMap.ext fun w => ?_
  have e (x b y) : ((S.N v z).val.val - 1) *ᵥ tri x b y =
      tri 0 (x • v) (z*x + S.E v b) := by
    rw [sub_mulVec,one_mulVec,← run_eq,S.run_N,sub_eq_iff_eq_add,tri_add]
    simp
  induction w using casesTri
  rw [sq,toLin'_apply,← mulVec_mulVec,e,e,map_smul,S.alt]
  simp

  exact tri_zero

lemma quotient : S.P.QuotientBy S.J.W := by
  refine ⟨S.P_surj, fun j => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine le_unipotentRadical (relComap_le S.P.hom ⊥)
      (relComap_normal _ ?_) ?_ ((mem_relComap _ _).mpr h)
    · rw [Subgroup.normalizer_eq_top]; exact le_top
    · rintro _ ⟨j,hj,rfl⟩
      change S.P j = 1 at hj
      rw [S.eq_N ((S.lev_one _).mpr hj)]
      exact ⟨2,S.N_sq ..⟩
  · have e : S.P.rep.range = S.G.sub := by
      refine le_antisymm (by rintro _ ⟨j,rfl⟩; exact (S.P j).property) ?_
      exact fun a ha => ⟨_,congrArg Subtype.val (S.P_L ⟨a,ha⟩)⟩
    exact Subtype.ext ((reductive_range_iff S.J.closed S.P.rep S.P.regular_rep).mp
      (by rw [e]; exact S.red) j h)

lemma lev_W (j : S.J) : S.lev j = 1 ↔ j.val ∈ S.J.W :=
  (S.lev_one _).trans (S.quotient.2 j)

lemma J_conn : S.J.Conn := by
  have hl : S.L.rep.range ≤ S.J.sub := by rintro _ ⟨g,rfl⟩; exact (S.L g).property
  apply zConnected_iff_le_zIdentityComponent.mpr
  suffices ∀ j : S.J, j.val ∈ zIdentityComponent S.J.sub from fun _ hj => this ⟨_,hj⟩
  intro j
  rw [← S.radial j,Subgroup.coe_mul]
  exact Subgroup.mul_mem _
    ((Radical.connected S.J.closed).le_zIdentityComponent (unipotentRadical_le _)
      ((S.lev_W _).mp (S.lev_N _ _)))
    ((S.L.regular_rep.zConnected_range_subgroup S.conn).le_zIdentityComponent hl ⟨_,rfl⟩)

/-- Center of unipotent radical (the Tate line). -/
def U : Subgroup (GL (Three n) ℂ) where
  carrier := range (fun z => (S.u z).val)
  one_mem' := ⟨0,congrArg Subtype.val S.u_zero⟩
  mul_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x+y,congrArg Subtype.val (S.u_add ..)⟩
  inv_mem' := by
    rintro _ ⟨x,rfl⟩
    have h : S.u (-x) = (S.u x)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one,← S.u_add,neg_add_cancel,S.u_zero]
    exact ⟨-x,congrArg Subtype.val h⟩

lemma mem_U (j : S.J) : j.val ∈ S.U ↔ j ∈ range S.u :=
  exists_congr fun _ => Subtype.ext_iff.symm

lemma U_le_W : S.U ≤ S.J.W := by
  rintro _ ⟨x,rfl⟩
  exact (S.lev_W _).mp (S.lev_u x)

lemma U_normal : S.J.sub ≤ Subgroup.normalizer (S.U : Set (GL (Three n) ℂ)) := by
  rw [← Subgroup.normal_subgroupOf_iff_le_normalizer
    (S.U_le_W.trans (unipotentRadical_le _))]
  constructor
  intro j hj g
  obtain ⟨x,rfl⟩ := (S.mem_U j).mp hj
  exact (S.mem_U _).mpr ⟨_,(S.conj_u g x).symm⟩

lemma U_closed : ZClosed (S.U : Set (GL (Three n) ℂ)) := by
  apply ZConstructible.zClosed_subgroup
  exact S.u_regular.subtype_val.zConstructible_range

lemma U_rat : DefinedOver ℚ (S.U : Set (GL (Three n) ℂ)) := by
  rintro σ _ _ ⟨x,rfl⟩
  exact ⟨_,congrArg Subtype.val (S.u_gal σ x)⟩

lemma W_closed : ZClosed (S.J.W : Set (GL (Three n) ℂ)) :=
  Radical.closed S.J.closed

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
