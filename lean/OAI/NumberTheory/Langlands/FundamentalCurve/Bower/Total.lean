module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Extension.Marks

/-! # Full support for markings -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Bower

open ArithmeticIntersections Arith ED Extension

open WireSys

variable {G : Type} [Group G] [TopologicalSpace G]

section

variable {H : HilbRep G} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (i : E →ₗᵢ[ℂ] H)

private lemma action (u : H.Unitary) (h : H.Stable i.range) :
    ∃ a : UAct G E, ∀ z x, i (a.ρ z x) = H.ρ z (i x) := by
  let f (z) := ((H.ρ z).comp i.toContinuousLinearMap).codRestrict i.range
    (fun x => h z ⟨x,rfl⟩)
  let ρ (z) := i.equivRange.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp (f z)
  have eq (z x) : i (ρ z x) = H.ρ z (i x) :=
    congrArg Subtype.val (i.equivRange.apply_symm_apply (f z x))
  have one : ρ 1 = 1 := by
    ext x
    apply i.injective
    rw [eq,map_one]
    rfl
  have mul (z y) : ρ (z*y) = ρ z * ρ y := by
    ext x
    apply i.injective
    change _ = i (ρ z (ρ y x))
    rw [eq,map_mul,eq,eq]
    rfl
  refine ⟨⟨⟨⟨ρ,one⟩,mul⟩,?_,?_⟩,eq⟩
  · intro x
    change Continuous (fun z => ρ z x)
    rw [i.isometry.isEmbedding.continuous_iff]
    simpa only [Function.comp_def,eq] using H.continuous_ρ (i x)
  · intro z x
    change ‖ρ z x‖ = _
    rw [← i.norm_map,eq,u,i.norm_map]

end

variable {R : Arith} [Division] {s : Scalar R}

theorem totalize {H : HilbRep (TimeGroup G)}
    {k : Marks R H} {τ : TimeGroup G → AF R.B R.B} {E : Scalar.Space R}
    (e : s.IsHeight E) (u : H.Unitary) (g : k.Good s τ) :
    ∃ (J : HilbRep (TimeGroup G)) (n : Marks R J),
      J.Unitary ∧ n.Good s τ ∧ n.Total s := by
  -- Compare vectors, as in Marks.exists_relates.
  obtain ⟨i,hi⟩ := isometry_from_inner (fun v w =>
    ∃ (d : Type) (_ : Fintype d) (A : Diagram d R.B) (x : d → ℂ),
      s.Horizontal A ∧ v = E.vec A x ∧ w = k.vec A x)
    (e.dense.mono (by rintro _ ⟨A,h,rfl⟩; exact ⟨_,Unit,_,A,1,h,rfl,rfl⟩))
    (by
      rintro _ _ _ _ ⟨_,_,_,_,ha,rfl,rfl⟩ ⟨_,_,_,_,hb,rfl,rfl⟩
      rw [g.inner hb ha,e.inner_vec hb ha])
  have eq {d : Type} [Fintype d] {A : Diagram d R.B} (ha : s.Horizontal A) (x) :
      i (E.vec A x) = k.vec A x :=
    hi ⟨_,_,_,x,ha,rfl,rfl⟩
  have stable : H.Stable i.range := by
    rintro z _ ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := inv_surjective z
    have hc : IsClosed {x | H.ρ z⁻¹ (i x) ∈ i.range} :=
      i.isometry.isClosedEmbedding.isClosed_range.preimage
        ((H.ρ z⁻¹).continuous.comp i.continuous)
    refine closure_minimal ?_ hc (e.dense x)
    rintro _ ⟨A,h,rfl⟩
    have nz : (Real.sqrt (TimeGroup.scale z) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (TimeGroup.scale_pos z)).ne'
    rw [Set.mem_ofPred,eq h, ← i.range.smul_mem_iff nz, ← g.action h,
      ← eq (g.horizontal h z)]
    exact ⟨_,rfl⟩
  obtain ⟨a,ha⟩ := action i u stable
  refine ⟨a.rep,⟨E.vec⟩,a.unitary,⟨e.inner_vec,?_,g.horizontal,?_⟩,e.dense⟩
  · intro _ _ A B h j t
    ext x
    apply i.injective
    change i (E.vec A x) = i (E.vec B x)
    rw [eq h,eq j,g.iso h j t]
  · intro _ _ A h z x
    apply i.injective
    change i (E.vec _ x) = i (_ • a.ρ z⁻¹ (E.vec A x))
    rw [eq (g.horizontal h z),map_smul,ha,eq h,g.action h]

end OAI.NumberTheory.Langlands.FundamentalCurve.Bower
