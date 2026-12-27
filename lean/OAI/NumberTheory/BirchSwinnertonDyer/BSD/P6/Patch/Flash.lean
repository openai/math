module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch.Vector
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Detecting a family of relative cocycles on a normal subgroup
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch

open Module Function

variable {k G ι H : Type} [Field k] [Group G] [Fintype ι] [DecidableEq ι]
    [AddCommGroup H] [Module k H]

structure Flash (N : Subgroup G) (V : RepMat G ι k) (c σ : G) (a : k)
    (A : G → H →ₗ[k] (ι → k)) : Prop where
  trivV : ∀ g ∈ N, V g = 1
  span : Submodule.span k (Set.range V) = ⊤
  arch : V c ≠ 1
  central : ∀ g, g * σ * g⁻¹ * σ⁻¹ ∈ N
  scalarV : V σ = a • 1
  first : a ≠ 1
  lawA : ∀ x, Law V (fun g => A g x)
  joint : ∀ x, (∀ g, A g x = 0) → x = 0
  zero : ∀ x, A c x = 0

namespace Flash

lemma commute_scalar {N : Subgroup G} {V : RepMat G ι k} {σ : G} {a : k}
    {z : G → ι → k} (law : Law V z) (sc : V σ = a • 1)
    (hc : ∀ g, g * σ * g⁻¹ * σ⁻¹ ∈ N)
    (hv : ∀ g ∈ N, V g = 1) (hz : ∀ g ∈ N, z g = 0) (g : G) :
    post V (z σ) g = (a - 1) • z g := by
  have he : z (g * σ) = z (σ * g) := by
    have hh := law (g * σ * g⁻¹ * σ⁻¹) (σ * g)
    rw [hz _ (hc g), hv _ (hc g), zero_add, one_act] at hh
    simpa [mul_assoc] using hh
  rw [law, law, sc, smul_act, one_act] at he
  unfold post
  rw [sub_smul, one_smul]
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm, he, add_comm])

lemma conjugate {V : RepMat G ι k} {z : G → ι → k}
    (law : Law V z) (g h : G) (hh : V h = 1) :
    z (g * h * g⁻¹) = act (V g) (z h) := by
  rw [law, map_mul, hh, mul_one, law, add_comm (z g), add_assoc, law.mul_inv, add_zero]

variable {N : Subgroup G} {V : RepMat G ι k} {c σ : G} {a : k}
    {A : G → H →ₗ[k] (ι → k)}
    (s : Flash N V c σ a A)
include s

lemma nonzero [Module.Finite k H] (S : Submodule k H) (dim : Fintype.card ι ≤ finrank k S) :
    ∃ x ∈ S, ∃ g ∈ N, A g x ≠ 0 := by
  by_contra! h
  let f : S →ₗ[k] (ι → k) := (A σ).domRestrict _
  have eq (x : S) (g : G) :
      post V (f x) g = (a - 1) • A g x :=
    commute_scalar (s.lawA x) s.scalarV s.central s.trivV (h _ x.2) g
  have inj : Injective f := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    refine Subtype.ext (s.joint x ?_)
    intro g
    have := (eq x g).symm
    rw [hx, post, act_zero, sub_self] at this
    exact (smul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr s.first)
  have surj : Surjective f := by
    rw [← finrank_fintype_fun_eq_card (R := k)] at dim
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (dim.antisymm' (LinearMap.finrank_le_finrank_of_injective inj))).mp inj
  have fixed (v : ι → k) : act (V c) v = v := by
    obtain ⟨x,rfl⟩ := surj v
    rw [← sub_eq_zero, ← post, eq, s.zero, smul_zero]
  apply s.arch
  ext i j
  have hv := congrFun (fixed (Pi.single j 1)) i
  simpa [act, bill_single, Pi.single_apply, Matrix.one_apply] using hv

/-- The evaluations at N span by conjugation and the span hypothesis on V. -/
lemma total [N.Normal] (x : H) (hx : ∃ g ∈ N, A g x ≠ 0)
    (q : (ι → k) →ₗ[k] k) (h : ∀ g ∈ N, q (A g x) = 0) :
    q = 0 := by
  obtain ⟨g,hg,hx⟩ := hx
  let L := q.comp ((actL k).flip (A g x))
  have hk : Submodule.span k (Set.range V) ≤ LinearMap.ker L :=
    Submodule.span_le.mpr (by
      rintro _ ⟨t,rfl⟩
      change q (act (V t) (A g x)) = 0
      rw [← conjugate (s.lawA x) t g (s.trivV g hg)]
      exact h _ (Subgroup.Normal.conj_mem inferInstance _ hg _))
  rw [s.span] at hk
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
  change A g x j ≠ 0 at hj
  apply LinearMap.ext
  intro v
  let D : Matrix ι ι k := Matrix.of fun i => Pi.single j (v i / A g x j)
  have hd : act D (A g x) = v := by
    ext i
    change bill (Pi.single j (v i / A g x j)) _ = _
    simp [single_bill, hj]
  change q v = 0
  rw [← hd]
  exact hk (show D ∈ (⊤ : Submodule k _) by trivial)

lemma detect [Module.Finite k H] [N.Normal] (dim : Fintype.card ι ≤ finrank k H) (j : ι) :
    ∃ g ∈ N, ∃ x, A g x j ≠ 0 := by
  obtain ⟨x,-,hx⟩ := s.nonzero ⊤ (by simpa)
  by_contra! h
  have e := s.total x hx (LinearMap.proj j) (fun g hg => h g hg x)
  simpa using DFunLike.congr_fun e (fun _ => 1)

end Flash

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Patch
