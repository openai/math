module

public import OAI.AlgebraicGeometry.Langlands.Stability.Line
public import OAI.AlgebraicGeometry.Langlands.Stability.Pigment
import OAI.AlgebraicGeometry.Langlands.Stability.Copy
import OAI.AlgebraicGeometry.Langlands.Stability.Fraction

/-! Residue section over represented constants and curve residue field. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

variable {k L : Type} [Field k] [IsAlgClosed k] [NormedField L] [IsUltrametricDist L]
    [Algebra k L] [Algebra k (Res L)] (h : Paint k L)

include h

lemma Paint.point {x : L} {a : Res L} (hx : Lifts x a) (t : Transcendental k a) :
    Faint k⟮x⟯ L := by
  have one : ∀ z ∈ k⟮x⟯, z ≠ 0 → ‖z‖ = 1 := by
    intro z hz
    apply fractional _ _ _ _ _ hz
    · intro c hc
      exact h.faint.unit (by contrapose! hc; rw [hc,map_zero])
    · intro c _
      refine (hx.sub (h c)).unit.mp (sub_ne_zero.mpr ?_)
      rintro rfl
      exact t (isAlgebraic_algebraMap _)
    · intro y z hy hz w
      rw [norm_mul,hy (left_ne_zero_of_mul w), hz (right_ne_zero_of_mul w), mul_one]
    · intro y hy w
      rw [norm_inv,hy (by simpa using w),inv_one]
  rintro ⟨z,hz⟩
  change ‖z‖ ≤ 1
  rcases eq_or_ne z 0 with rfl | hn
  · simp
  · exact (one z hz hn).le

lemma Paint.sectionExists [CompleteSpace L] (p : ℕ) [Fact p.Prime] [CharP k p]
    (l : Line k (Res L)) : ∃ R : IntermediateField k L, Represents R L := by
  obtain ⟨a,ta,-,sep⟩ := l.separating
  obtain ⟨x,hx⟩ := exists_lift a
  let B := k⟮x⟯
  let f := h.point hx ta
  let e := h.reduce B f
  let A := k⟮a⟯
  have sub : A ≤ e.fieldRange := adjoin_simple_le_iff.mpr
    ⟨⟨x,mem_adjoin_simple_self _ _⟩,(f.lifts _).unique hx⟩
  let u : B ≃ₐ[k] e.fieldRange := AlgEquiv.ofInjectiveField e
  let v := u.symm.toAlgHom.comp (inclusion sub)
  let j : A →ₐ[k] L := B.val.comp v
  let := j.toAlgebra
  have : IsScalarTower k A L :=
    IsScalarTower.of_algebraMap_eq (fun t => (j.commutes t).symm)
  have : CharP A p :=
    CharP.of_ringHom_of_ne_zero (algebraMap k A) p (Fact.out : p.Prime).ne_zero
  have paint : Paint A L := by
    intro y
    have ey : f.reduce (v y) = algebraMap A (Res L) y :=
      congrArg Subtype.val (u.apply_symm_apply (inclusion sub y))
    rw [← ey]
    exact f.lifts _
  exact ⟨(algebraicClosure A L).restrictScalars k, paint.rep p⟩

end OAI.AlgebraicGeometry.Langlands.Stability
