module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Corona.Halo
public import OAI.NumberTheory.Langlands.FundamentalCurve.Extension.Marks

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Corona

open ArithmeticIntersections Arith ED
open scoped InnerProductSpace

variable [Division]


open Extension

variable {G : Type} [Group G] [TopologicalSpace G]
variable {R : Arith} {H : HilbRep (TimeGroup G)}
variable {m : Marks R H} {s : Scalar R} {τ : TimeGroup G → AF R.B R.B}

/-- Restrict to closed span to get totality. -/
theorem flare [Division.Laws] [PencilExtension.{0}]
    (hs : s.Valid) (hm : m.Good s τ) (u : H.Unitary) :
    ∃ (K : HilbRep (TimeGroup G)) (n : Marks R K),
      K.Unitary ∧ n.Good s τ ∧ n.Total s := by
  classical
  let V := halo s (fun A => m.vec A)
  have stable : H.Stable V := by
    intro z
    suffices V ≤ V.comap (H.ρ z).toLinearMap from this
    apply halo_le ((halo_closed s _).preimage (H.ρ z).continuous)
    intro d _ A ha x
    have h : m.vec (A.post (τ z⁻¹)) x ∈ V := mem_halo (hm.horizontal ha z⁻¹) x
    rw [hm.action ha, inv_inv] at h
    have pos := TimeGroup.scale_pos z⁻¹
    exact (V.smul_mem_iff (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr pos).ne')).mp h
  let K : HilbRep (TimeGroup G) :=
    { V := V
      complete := (halo_closed s _).completeSpace_coe
      ρ :=
        { toFun := fun z => (H.ρ z).restrict (fun _ => stable z)
          map_one' := ContinuousLinearMap.ext fun x =>
            Subtype.ext (show H.ρ 1 x = x from by simp)
          map_mul' := fun z w => ContinuousLinearMap.ext fun x =>
            Subtype.ext (show H.ρ (z*w) x = H.ρ z (H.ρ w x) from by simp) }
      continuous_ρ := fun x => (H.continuous_ρ x).subtype_mk _ }
  let n : Marks R K :=
    ⟨fun A => if ha : s.Horizontal A then
      (m.vec A).codRestrict V (mem_halo ha) else 0⟩
  have eq : ∀ {d : Type} [Fintype d] {A : Diagram d R.B}, s.Horizontal A →
      ∀ x, (n.vec A x : V).val = m.vec A x := by
    intro d _ A ha x
    dsimp [n]
    rw [dite_eq_left ha]; rfl
  refine ⟨K, n, fun z x => u z (x : V), ?_, ?_⟩
  · refine ⟨?_, ?_, hm.horizontal, ?_⟩
    · intro _ _ _ _ _ _ ha hb x y
      rw [← hm.inner ha hb, ← eq ha, ← eq hb]; rfl
    · intro _ _ _ _ ha hb i
      exact LinearMap.ext (fun x => Subtype.ext (by rw [eq ha, eq hb, hm.iso ha hb i]))
    · intro _ _ A ha z x
      apply Subtype.ext
      rw [eq (hm.horizontal ha z), hm.action ha, ← eq ha]; rfl
  · have shine : Shine s (fun A => m.vec A) := ⟨hs, hm.inner⟩
    apply shine.dense.mono
    rintro x ⟨A,ha,e⟩
    exact ⟨A,ha,Subtype.ext (e.trans (eq ha 1).symm)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Corona
