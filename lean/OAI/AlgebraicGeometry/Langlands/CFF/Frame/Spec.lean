module

public import OAI.AlgebraicGeometry.Langlands.CFF.Complete
public import OAI.AlgebraicGeometry.Langlands.CFF.CurveFrames
public import OAI.AlgebraicGeometry.Langlands.CFF.Branch.BranchAffine
public import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints

/-! # Star model specification -/

@[expose] public section

noncomputable section
open Topology Set Filter

namespace OAI.AlgebraicGeometry.Langlands.CFF

variable {k : Type} [Field k]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [Algebra k K]
  {A : Type} [NormedCommRing A] [NormedAlgebra K A]
  {F : Type} [Field F] [Algebra k F] [Curve k F] [IsAlgClosed k]
  {S : Finset (Place k F)} {R : Place k F → ℝ}

/-- The subalgebra of algebraic functions (finite linear combinations of
elements defined over k). -/
def Frame.alg (Γ : Frame K S A) : Subalgebra K A :=
  Algebra.adjoin K (range Γ.eval)

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem Frame.eval_mem (Γ : Frame K S A) (f) : Γ.eval f ∈ Γ.alg :=
  Algebra.subset_adjoin ⟨_, rfl⟩

/-- Strict affinoid with given pole bounds, over a field whose residue field
lifts via k. -/
structure Frame.Model (Γ : Frame K S A) (R : Place k F → ℝ) : Prop where
  rep : Stability.Represents k K
  nonempty : S.Nonempty
  strict : Strict K S R
  dense : Dense (Γ.alg : Set A)
  star : Γ.star R = univ
  inside : Γ.inside R ⊆ Berk.inner K A
  lift {B : Type} [NormedCommRing B] [NormedAlgebra K B] [IsUltrametricDist B]
    [CompleteSpace B] [Affinoid K B] (Δ : Frame K S B) :
    Δ.star R = univ → ∃ f : A →ₐ[K] B, ∀ a, f (Γ.eval a) = Δ.eval a

omit [CompleteSpace K] in
theorem Frame.of_eval (e : affine (S : Set (Place k F)) →+* A)
    (hc : ∀ a, e (algebraMap k _ a) = algebraMap K A (algebraMap k K a))
    (hr : Stability.Represents k K) (hs : S.Nonempty) :
    ∃ Γ : Frame K S A, Γ.eval = e := by

  let t (z : A →ₐ[K] K) : affine (S : Set (Place k F)) →ₐ[k] K :=
    { z.toRingHom.comp e with
      commutes' := fun a => by
        change z (e _) = _
        rw [hc, z.commutes]
        rfl }
  choose b hb h using fun z => Branch.exists_evalAffine hr hs (t z)
  refine ⟨⟨e, hc, b, hb, ?_⟩, rfl⟩
  intro z f
  rw [← (b z).evalAffine_apply (hb z), h]
  rfl

namespace Frame.Model

variable {Γ : Frame K S A} (m : Γ.Model R)

include m

theorem lift_branch (b : Branch K k F) (hb : b.InStar S R) :
    ∃ z, Γ.branch z = b := by
  let Δ : Frame K S K :=
    { eval := (b.evalAffine hb.1).toRingHom
      commutes := (b.evalAffine hb.1).commutes
      branch _ := b
      valid _ := hb.1
      eval_branch z f := (show z _ = _ from z.commutes _).trans (b.evalAffine_apply hb.1 _) }
  obtain ⟨z, hz⟩ := m.lift Δ (eq_univ_of_forall fun x => by
    have : x = Berk.pt (Algebra.ofId K K) := Subsingleton.elim _ _
    rw [this, Δ.pt_mem_star m.strict]
    exact hb)
  refine ⟨z, (Γ.branch z).eq_of_evalAffine b m.nonempty (hb := Γ.valid z) (hc := hb.1) ?_⟩
  ext f
  rw [Branch.evalAffine_apply, ← Γ.eval_branch, hz]
  rfl

variable [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A]

theorem branch_injective : Function.Injective Γ.branch := by
  intro z z' he
  have h : Γ.alg ≤ z.equalizer z' := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨a, rfl⟩
    change z _ = z' _
    rw [Γ.eval_branch, Γ.eval_branch, he]
  ext x
  exact closure_minimal (fun _ hx => show z _ = z' _ from h hx)
    (isClosed_eq (Affinoid.continuous z) (Affinoid.continuous z')) (m.dense x)

theorem branch_inStar (z) : (Γ.branch z).InStar S R := by
  rw [← Γ.pt_mem_star m.strict, m.star]
  trivial

theorem range_branch : range Γ.branch = {b | b.InStar S R} := by
  refine Subset.antisymm ?_ (fun b hb => m.lift_branch b hb)
  rintro _ ⟨z, rfl⟩
  exact m.branch_inStar _

end Frame.Model

end OAI.AlgebraicGeometry.Langlands.CFF
