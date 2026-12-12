module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Arithmetic

/-!
# Arithmetic centralizers

Using the rational unipotent families in the Jacobi group and that
some powers lie in any arithmetic subgroup.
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

lemma N_line (v) (z a b : ℂ) :
    S.N ((a+b) • v) ((a+b)*z) = S.N (a • v) (a*z) * S.N (b • v) (b*z) := by
  rw [S.N_mul,add_smul,add_mul,map_smul,map_smul,LinearMap.smul_apply,S.alt]
  simp

lemma central_Γ {Γ : Subgroup S.J} (ha : Arithmetic Γ) (k) (g)
    (hc : ∀ h ∈ Γ, Commute g h) : g ∈ range (S.step k) := by
  rw [S.range_step]
  apply S.centralizer
  let f (v : n → ℂ) (t : ℂ) := S.N (t • v) (t*0)
  let C := {h | g*h = h*g}
  intro v
  suffices f v 1 ∈ C by simpa [C,f,Commute,SemiconjBy] using this
  refine unipotent_mem ha (C := C) ?_ hc f
    (fun _ => S.N_regular (regular_const.smul regular_id) regular_const)
    (fun _ => S.N_regular (regular_id.smul regular_const) (regular_id.mul regular_const))
    (fun v => S.N_line v 0) ?_ (fun _ => S.N_sq ..) v 1
  · exact (regular_const.mul regular_id).zClosed_eq (regular_id.mul regular_const)
  · intro σ w
    simp only [f,one_smul,mul_zero,S.N_gal,map_zero]

lemma td_sq (v) :
    (((S.L (S.incl (S.td v 1))).val.val - 1)^2) = 0 := by
  apply toLin'.injective
  rw [map_zero]
  refine LinearMap.ext fun w => ?_
  have hm : S.m (S.incl (S.td v 1)) = 1 := (S.range_incl _).mp ⟨_,rfl⟩
  have e (x b y) : ((S.L (S.incl (S.td v 1))).val.val - 1) *ᵥ tri x b y =
      tri 0 ((S.E v b) • v) 0 := by
    rw [sub_mulVec,one_mulVec,← run_eq,S.run_L,S.incl_val,S.run_td,hm,
      sub_eq_iff_eq_add,tri_add]
    simp [add_comm]
  induction w using casesTri
  rw [sq,toLin'_apply,← mulVec_mulVec,e,e,map_smul,S.alt,smul_zero,zero_smul]
  exact tri_zero

lemma p_central_Γ [Needs] {Γ : Subgroup S.J} (ha : Arithmetic Γ) (a)
    (hc : ∀ h ∈ Γ, Commute a (S.p h)) : a = 1 := by
  let C := {j | a * S.p j = S.p j * a}
  let j := S.L.comp S.incl
  have key : ∀ v t, j (S.td v t) ∈ C := by
    refine unipotent_mem ha (C := C) ?_ hc (fun v t => j (S.td v t))
      (fun _ => j.regular.comp (f := fun v => S.td v _) ?_)
      (fun _ => j.regular.comp (f := S.td _) ?_) ?_ ?_ S.td_sq
    · exact (regular_const.mul S.p.regular).zClosed_eq (S.p.regular.mul regular_const)
    · exact regular_subtype_iff.mpr (S.T_regular regular_id regular_const)
    · exact regular_subtype_iff.mpr (S.T_regular regular_const regular_id)
    · intro v t u
      rw [← map_mul]
      exact congrArg j (Subtype.ext (S.T_add ..))
    · intro σ v
      rw [← j.gal]
      refine congrArg j (Subtype.ext ?_)
      change twist σ (S.T v 1) = _
      rw [S.T_gal,map_one]
      rfl
  let f := S.p.comp j
  have surj : Function.Surjective f := by
    intro b
    obtain ⟨d,rfl⟩ := (S.adj_incl S.adj).1 b
    exact ⟨d,S.p_L _⟩
  let H := (Subgroup.centralizer {a}).comap f.hom
  apply Subgroup.mem_bot.mp
  rw [← S.prime.centerless]
  refine Subgroup.mem_center_iff.mpr fun b => ?_
  obtain ⟨d,rfl⟩ := surj b
  suffices d ∈ H from Subgroup.mem_centralizer_singleton_iff.mp this
  have hh : d.val ∈ H.map S.D.sub.subtype :=
    S.generated (fun v t =>
      ⟨S.td v t, Subgroup.mem_centralizer_singleton_iff.mpr (key v t).symm,rfl⟩) d.property
  obtain ⟨e,he,hd⟩ := hh
  exact (Subtype.ext hd : e = d) ▸ he

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
