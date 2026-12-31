module

public import OAI.NumberTheory.Langlands.AG.Descent.DescentDim
public import OAI.NumberTheory.Langlands.AG.Cy.RelationMap
import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

/-!
# Proper descent cocone for Chow groups
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Descent

open Langlands

open _root_.CategoryTheory Space

variable {k : Type} [Field k]
variable {X Y Z : Space k}
variable [ChowBM k] [Biv (Space k)] [CycleAPI k] [DimLift k]
variable {V : Type*} [AddCommGroup V] [Module ℚ V]

private lemma value_pair [Good X] [Good Y] [Good Z] {f : Y ⟶ X} {g : Z ⟶ X}
    (hf : BProper f) (hg : BProper g)
    (F : CH Y →ₗ[ℚ] V) (G : CH Z →ₗ[ℚ] V)
    (agree : ∀ c, F (push (pb.fst f g) c) = G (push (pb.snd ..) c))
    (z : Z.Pt) (dim : iDim z = iDim (ptMap g z))
    (v : V) (val : G (cl Z z) = pushWeight g z • v)
    (y : Y.Pt) (eq : ptMap f y = ptMap g z) :
    F (cl Y y) = pushWeight f y • v := by
  have s := pb.isPullback f g
  have p := hg.base s.flip
  have q := hf.base s
  have := p.rep.source
  obtain ⟨a,ay,az⟩ := s.exists_pt y z eq
  obtain ⟨b,le,by',d⟩ := DimLift.down (pb.fst f g) a
  rw [ay] at by' d
  have bz : ptMap (pb.snd ..) b = z := by
    have := CycleAPI.t0 Z
    have le' : z ≤ ptMap (pb.snd ..) b := by
      rw [← az]; exact (Pt.le_iff.mp le).map (continuous_ptMap _)
    by_contra ne
    have dz := CycleAPI.ptMap_le g (ptMap (pb.snd ..) b)
    rw [← s.pt_comm, by', eq, ← dim] at dz
    exact dz.not_gt (iDim_lt (CycleAPI.dim_finite Z) (lt_of_le_of_ne le' (Ne.symm ne)))
  have e := agree (cl _ b)
  rw [push_cl p, push_cl q, by', bz, map_smul, map_smul, val, ← mul_smul] at e
  have w := pushWeight_comp p hf b
  rw [s.w, pushWeight_comp q hg, by',bz] at w
  rw [w,mul_smul] at e
  exact smul_right_injective _ (pushWeight_pos p (by rw [by',d])).ne' e

universe u

structure Cover (ι : Type u) (X : Space k) where
  src : ι → Space k
  map : ∀ i, src i ⟶ X
  prop : ∀ i, BProper (map i)
  hit : ∀ x, ∃ i, x ∈ Set.range (ptMap (map i))

variable {ι : Type u} [Good X]

instance (C : Cover ι X) (i : ι) : Good (C.src i) := (C.prop i).rep.source

variable (C : Cover ι X) (L : ∀ i, CH (C.src i) →ₗ[ℚ] V)

def Matches : Prop :=
  ∀ i j c, L i (push (pb.fst (C.map i) (C.map j)) c) = L j (push (pb.snd ..) c)

private lemma point_values (h : Matches C L) (x : X.Pt) :
    ∃ v, ∀ i y, ptMap (C.map i) y = x →
      L i (cl _ y) = pushWeight (C.map i) y • v := by
  obtain ⟨j,z,rfl⟩ := C.hit x
  obtain ⟨t,_,e,d⟩ := DimLift.down (C.map j) z
  rw [← e] at d ⊢
  refine ⟨(pushWeight (C.map j) t)⁻¹ • L j (cl _ t),fun i =>
    value_pair (C.prop _) (C.prop _) _ _ (h i j) t d _ ?_⟩
  rw [smul_smul, mul_inv_cancel₀ (pushWeight_pos (C.prop _) d.symm).ne', one_smul]

private lemma cycle_values (h : Matches C L) :
    ∃ F : Cy X →ₗ[ℚ] V, ∀ i c, F (Cy.push (C.map i) c) = L i (Cy.classMap _ c) := by
  choose v hv using point_values C L h
  refine ⟨Cy.lift v,fun i c => ?_⟩
  induction c using Cy.inductionOn with
  | gen y => rw [Cy.push_gen,map_smul,Cy.lift_gen,Cy.classMap_gen, hv _ i y rfl]
  | _ => simp_all only [map_add, map_zero, map_smul]

variable [Orientation k] [FlatAPI k] [ProjLineAPI k] [CycleRelAPI k]

variable (F : Cy X →ₗ[ℚ] V) (h : ∀ i c, F (Cy.push (C.map i) c) = L i (Cy.classMap _ c))

include h

omit [CycleRelAPI k] in
private lemma kills_boundary (c : Cy (ProjLine X)) (hc : c ∈ Cy.admissible X) :
    F (Cy.boundary X c) = 0 := by
  refine Cy.supported_induction hc (by simp) ?_ ?_ ?_
  · intro a b ha hb; rw [map_add, map_add, ha,hb, add_zero]
  · intro r a ha; rw [map_smul,map_smul,ha,smul_zero]
  intro x hx
  obtain ⟨i,t,e⟩ := C.hit (ptMap (ProjLine.π X) x)
  have s := ProjLine.pb (C.map i)
  obtain ⟨a,rfl,_⟩ := s.exists_pt x t e.symm
  obtain ⟨b,_,eb,d⟩ := DimLift.down (ProjLine.map (C.map i)) a
  rw [← eb] at hx d ⊢
  have hb : Cy.gen b ∈ Cy.admissible _ := Cy.gen_supported.mpr (by
    rw [← Cy.preimage_interior (C.map i)]; exact hx)
  have hbdy := h i (Cy.boundary _ (Cy.gen b))
  rw [Cy.classMap_boundary,map_zero,
    ← Cy.boundary_push (C.prop _) hb (Cy.gen_mem_graded.mpr rfl), Cy.push_gen,
    map_smul, map_smul] at hbdy
  exact (smul_eq_zero.mp hbdy).resolve_left (pushWeight_pos ((C.prop i).base s.flip) d.symm).ne'

omit h [Good X] [ChowBM k] [Biv (Space k)] [CycleAPI k] [DimLift k]
    [Orientation k] [FlatAPI k] [ProjLineAPI k] [CycleRelAPI k] in
private lemma split : SplitGrading (Cy.graded X) where
  span := by
    apply top_unique
    intro c hc; clear hc
    induction c using Cy.inductionOn with
    | zero => exact Submodule.zero_mem _
    | add _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul _ _ ha => exact Submodule.smul_mem _ _ ha
    | gen x => exact Submodule.subset_span ⟨_, Cy.gen_mem_graded.mpr rfl⟩
  exists_proj i := by
    refine ⟨Cy.lift (fun x => if i = iDim x then Cy.gen x else 0),fun j c hc => ?_⟩
    rw [Cy.as_sum c,map_sum]
    split <;> rename_i e
    · exact Finset.sum_congr rfl fun x hx => by
        rw [map_smul,Cy.lift_gen,Cy.mem_graded.mp hc x hx, ite_eq_left e]
    · exact Finset.sum_eq_zero fun x hx => by
        rw [map_smul,Cy.lift_gen,Cy.mem_graded.mp hc x hx, ite_eq_right e, smul_zero]

private lemma kills_kernel : LinearMap.ker (Cy.classMap X) ≤ LinearMap.ker F := by
  intro c hc
  change Cy.classMap X c = 0 at hc
  obtain ⟨s,hs⟩ := split.finite_sum c
  rw [LinearMap.mem_ker, ← hs s le_rfl,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have eq := split.map_proj (CycleAPI.split X) _ (fun _ _ => Cy.classMap_grade) i c
  rw [hc,map_zero] at eq
  obtain ⟨w,hw,_,e⟩ := Cy.mem_rational.mp (CycleRelAPI.rational (split.proj_mem i c) eq)
  rw [← e]
  exact kills_boundary C L F h _ hw

omit h

lemma cocone (hm : Matches C L) :
    ∃ G : CH X →ₗ[ℚ] V, ∀ i c, G (push (C.map i) c) = L i c := by
  obtain ⟨F,hF⟩ := cycle_values C L hm
  refine ⟨Submodule.liftQ _ F (kills_kernel C L F hF) ∘ₗ
    (LinearMap.quotKerEquivOfSurjective _ (Cy.classMap_surjective X)).symm.toLinearMap,
    fun i c => ?_⟩
  obtain ⟨d,rfl⟩ := Cy.classMap_surjective _ c
  rw [← Cy.classMap_push (C.prop _), ← hF, LinearMap.comp_apply,
    LinearEquiv.coe_coe, ← LinearMap.quotKerEquivOfSurjective_apply_mk _
      (Cy.classMap_surjective X), LinearEquiv.symm_apply_apply]
  rfl

end OAI.NumberTheory.Langlands.AG.Descent
