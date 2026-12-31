module

public import OAI.NumberTheory.Langlands.FRep.FRepRestriction
public import OAI.NumberTheory.Langlands.FRep.Isotypic

/-!
# Clifford theory: conjugation and isotypic blocks

Constituents of a simple on a normal subgroup form a single orbit.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FRep

open Langlands

open Function

variable {k : Type} [Field k] {G : Type*} [Group G]
  (X : FRep k G)

theorem ρ_bijective (g : G) : Bijective (X.ρ g) :=
  (Module.End.isUnit_iff _).mp ((Group.isUnit g).map X.ρ)

theorem iso_comp_conj {H : Type*} [Group H] {f f' : H →* G} (g : G)
    (h : ∀ n, g * f n = f' n * g) :
    (X.comp f).Iso (X.comp f') := by
  refine ⟨Equiv.mkOf _ _ (LinearEquiv.ofBijective _ (X.ρ_bijective g)) fun n x => ?_⟩
  change X.ρ g (X.ρ (f n) x) = X.ρ (f' n) (X.ρ g x)
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, h]

variable {N : Subgroup G} [N.Normal] (S : FRep k N) (i j : Irr k N) (g : G)

namespace Irr

instance : SMul G (Irr k N) where
  smul g i := i.comp (MulAut.conjNormal g⁻¹).surjective

theorem cl_conjugate_out : (i.out.conjugate g).cl = (g • i).val := rfl

theorem iso_conjugate_out : (i.out.conjugate g).Iso (g • i).out :=
  (i.out.conjugate g).out_cl.symm

theorem smul_eq_iff : g • i = j ↔ (i.out.conjugate g).Iso j.out := by
  rw [← cl_eq_iff, cl_conjugate_out, cl_out]
  exact ⟨congrArg _, Irr.ext⟩

instance : MulAction G (Irr k N) where
  one_smul i := by rw [smul_eq_iff, conjugate_one]
  mul_smul g h i := by
    rw [smul_eq_iff, conjugate_mul]
    exact ((i.iso_conjugate_out h).conjugate g).trans (iso_conjugate_out ..)

@[simp] theorem dim_smul : (g • i).out.dim = i.out.dim := by
  rw [← (i.iso_conjugate_out g).dim, dim_conjugate]

/-- Inertia subgroup. -/
def inertia : Subgroup G := MulAction.stabilizer G i

theorem mem_inertia : g ∈ i.inertia ↔ g • i = i := Iff.rfl

theorem le_inertia : N ≤ i.inertia := by
  intro g hg
  rw [mem_inertia, smul_eq_iff]
  change (i.out.comp (MulAut.conjNormal g⁻¹).toMonoidHom).Iso (i.out.comp (.id N))
  apply i.out.iso_comp_conj (⟨g, hg⟩ : N)
  intro n
  ext
  simp [mul_assoc]

end Irr

variable (N) in
theorem conjugate_res :
    ((X.comp N.subtype).conjugate g).Iso (X.comp N.subtype) := by
  unfold conjugate
  rw [comp_comp]
  exact X.iso_comp_conj g (fun n => by simp [mul_assoc])

theorem factors_conjugate : (S.conjugate g).factors = S.factors.map (g • ·) :=
  S.factors_comp_of_surjective (MulAut.conjNormal g⁻¹).surjective

@[simp] theorem count_factors_res_smul [DecidableEq (Irr k N)] :
    (X.comp N.subtype).factors.count (g • i) = (X.comp N.subtype).factors.count i := by
  nth_rw 1 [← (X.conjugate_res N g).factors]
  rw [factors_conjugate]
  exact Multiset.count_map_eq_count' _ _ (MulAction.injective g) i

@[simp] theorem smul_mem_factors_res :
    g • i ∈ (X.comp N.subtype).factors ↔ i ∈ (X.comp N.subtype).factors := by
  classical
  simp only [← Multiset.count_pos, count_factors_res_smul]

variable {X i j} in
theorem finiteIndex_inertia (hi : i ∈ (X.comp N.subtype).factors) :
    i.inertia.FiniteIndex := by
  have hf : (MulAction.orbit G i).Finite := by
    classical
    apply (X.comp N.subtype).factors.toFinset.finite_toSet.subset
    rintro _ ⟨g, rfl⟩
    simpa using hi
  refine ⟨?_⟩
  rw [Irr.inertia, MulAction.index_stabilizer]
  exact (Set.ncard_pos hf).mpr ⟨_, 1, rfl⟩ |>.ne'

variable {X i j} in
theorem Simple.conjugate_of_mem_factors (hx : X.Simple)
    (hi : i ∈ (X.comp N.subtype).factors) (hj : j ∈ (X.comp N.subtype).factors) :
    ∃ g : G, g • i = j := by
  have hss := hx.semisimple_normal N
  rw [hss.mem_factors_iff, i.simple_out.embeds_iff, homDim_pos] at hi
  obtain ⟨f, hf⟩ := hi
  obtain ⟨b, hb⟩ := (hss.mem_factors_iff j).mp hj
  obtain ⟨p, hp⟩ := hss.exists_leftInverse b hb
  by_contra! hn
  have he : p.ker = ⊤ := by
    apply top_unique
    rw [← hx.conjugate_span hf]
    refine iSup_le fun g => ?_
    have h : (i.out.conjugate g).Simple := (simple_conjugate ..).mpr i.simple_out
    have hh := h.hom_eq_zero j.simple_out (mt (Irr.smul_eq_iff ..).mpr (hn g))
      (p.comp (conjugateInto g f))
    rintro _ ⟨x, rfl⟩
    exact DFunLike.congr_fun hh x
  rw [p.ker_eq_top] at he
  subst p
  have := j.simple_out.nontrivial
  obtain ⟨x, h⟩ := exists_ne (0 : j.out)
  exact h (hp x).symm

variable {X i} in
theorem Simple.mem_factors_res (hx : X.Simple)
    (hi : i ∈ (X.comp N.subtype).factors) :
    j ∈ (X.comp N.subtype).factors ↔ ∃ g : G, g • i = j :=
  ⟨hx.conjugate_of_mem_factors hi, by
    rintro ⟨g, rfl⟩; exact (X.smul_mem_factors_res ..).mpr hi⟩

/-! ### Blocks -/

abbrev resBlock : (X.comp N.subtype).Subrep := (X.comp N.subtype).component i.out

theorem ρ_mem_resBlock {x : X} (h : x ∈ X.resBlock i) :
    X.ρ g x ∈ X.resBlock (g • i) := by
  suffices (X.resBlock i).toSubmodule ≤
      (X.resBlock (g • i)).toSubmodule.comap (X.ρ g) from this h
  unfold resBlock
  rw [← component_congr _ (i.iso_conjugate_out g)]
  rw [component, Subrepresentation.toSubmodule_iSup]
  refine iSup_le fun f => ?_
  rintro _ ⟨y, rfl⟩
  exact mem_component (conjugateInto g f) y

def cliffordSub : (X.comp i.inertia.subtype).Subrep :=
  ⟨(X.resBlock i).toSubmodule, fun g _ hx => by
    have := X.ρ_mem_resBlock i g hx
    rwa [(i.mem_inertia g).mp g.prop] at this⟩

/-- Isotypic block, with inertia group action. -/
@[instance_reducible] def clifford : FRep k i.inertia :=
  (X.comp i.inertia.subtype).sub (X.cliffordSub i)

theorem clifford_embeds : (X.clifford i).Embeds (X.comp i.inertia.subtype) := embeds_sub ..

theorem clifford_res :
    (X.clifford i).comp (Subgroup.inclusion i.le_inertia) =
      (X.comp N.subtype).sub (X.resBlock i) := rfl

theorem clifford_isotypic :
    ((X.clifford i).comp (Subgroup.inclusion i.le_inertia)).Isotypic i.out :=
  (X.comp N.subtype).isotypic_component i.simple_out

theorem dim_clifford_pos :
    0 < (X.clifford i).dim ↔ i.out.Embeds (X.comp N.subtype) := by
  change 0 < ((X.comp N.subtype).sub _).dim ↔ _
  rw [Nat.pos_iff_ne_zero, Ne, dim_sub_eq_zero, resBlock, component_eq_bot,
    i.simple_out.embeds_iff, Nat.pos_iff_ne_zero]

variable {X} in
theorem Semisimple.dim_clifford [DecidableEq (Irr k N)] (hx : X.Semisimple) :
    (X.clifford i).dim = (X.comp N.subtype).factors.count i * i.out.dim :=
  (hx.res_normal N).dim_component i

variable {X i}

theorem Simple.dim_eq_index_mul_clifford (hx : X.Simple)
    (hi : i ∈ (X.comp N.subtype).factors) :
    X.dim = i.inertia.index * (X.clifford i).dim := by
  classical
  let m := (X.comp N.subtype).factors
  have he : MulAction.orbit G i = m.toFinset := by
    ext j
    simp only [m, Finset.mem_coe, Multiset.mem_toFinset, hx.mem_factors_res j hi]
    rfl
  rw [hx.semisimple.dim_clifford, Irr.inertia, MulAction.index_stabilizer, he, Set.ncard_coe_finset,
    ← mul_assoc]
  have hs : m.card = m.toFinset.card * m.count i := by
    rw [← Multiset.toFinset_sum_count_eq, ← Finset.sum_const_nat]
    intro j hj
    obtain ⟨g, rfl⟩ := (hx.mem_factors_res j hi).mp (Multiset.mem_toFinset.mp hj)
    exact X.count_factors_res_smul i g
  rw [← hs, ← dim_comp X N.subtype, dim_eq_sum_factors]
  have hm : (m.map fun j => j.val.dim) = m.map fun _ => i.out.dim := by
    refine Multiset.map_congr rfl fun j hj => ?_
    obtain ⟨g, rfl⟩ := hx.conjugate_of_mem_factors hi hj
    exact i.dim_smul g
  rw [hm]
  simp

theorem Simple.dim_clifford_pos (hx : X.Simple)
    (hi : i ∈ (X.comp N.subtype).factors) : 0 < (X.clifford i).dim :=
  (X.dim_clifford_pos _).mpr (((hx.semisimple_normal N).mem_factors_iff _).mp hi)

end OAI.NumberTheory.Langlands.FRep
