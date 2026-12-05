module

public import OAI.GeometricTopology.TorusSubdivision.Rescaling

namespace OAI

@[expose] public section

namespace GeometricTopology.TorusSubdivision
open Function Set Topology TopologicalSpace Metric Filter _root_.OAI.GeometricTopology.Shrinking
open scoped TorusSubdivision InvarianceOfDomain.Point OnePoint
set_option autoImplicit false
noncomputable section

lemma exists_rescaling (K : Set ℝ) (p : IsCompact K) {x : ℝ} {U : Set ℝ} (t : U ∈ 𝓝 x) :
    ∃ k > (0 : ℝ), ∀ s ∈ K, k*s+x ∈ U := by
  obtain ⟨δ, h, v⟩ := Metric.mem_nhds_iff.mp t
  obtain ⟨R, w⟩ := p.isBounded.exists_norm_le
  let m := max (R+1) 1
  have d : 0<m := zero_lt_one.trans_le (le_max_right ..)
  let k := δ/m
  have l : 0<k := by unfold k; positivity
  refine ⟨k, l, fun s s' => v ?_⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_right, norm_mul, Real.norm_eq_abs, abs_of_pos l]
  have i : R<m := lt_of_lt_of_le (by linarith) (le_max_left (R+1) 1)
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left ((w s s').trans_lt i) l)
    (le_of_eq (div_mul_cancel₀ _ d.ne'))

namespace HeightInterval
def middleHalf (p : HeightInterval) : Set ℝ := Ioo (p.a + (1/3)*p.length) (p.a + (2/3)*p.length)
lemma infinite_middle (p : HeightInterval) : p.middleHalf.Infinite :=
    Set.Ioo_infinite (by linarith [p.pos])
lemma middle_subset (p : HeightInterval) : p.middleHalf ⊆ p.openInterval := by
  have q := p.pos; rintro x (t : _ < x ∧ _); constructor; linarith [t.1]; unfold HeightInterval.length at *; linarith [t.2]
end HeightInterval

variable {ι : Type} [Finite ι] {C : DisjointTori ι} (p : HeightInterval)

namespace PlugTemplate
variable (f : ∀ i, PlugTemplate C i)

omit [Finite ι] in
theorem exists_plug_in_heights {x : ℝ} (i : ι) {S : Set ℝ} (s : S ∈ 𝓝 x) (v : S ⊆ p.middleHalf) :
    ∃ T : PlugPlacement p (f i), Prod.snd '' T.plugImage ⊆ S := by
  let g := f i
  obtain ⟨k, t, v'⟩ := exists_rescaling _ ((g.compact.image continuous_snd).union (isCompact_Icc (a := g.interval.a) (b := g.interval.z))) s
  let l : ℝ≃ₜℝ := affineHomeomorph k x t.ne'
  let T : HeightInterval := ⟨l g.interval.a, l g.interval.z, by
     change k*_+x<k*_+x; linarith [mul_lt_mul_of_pos_left g.interval.lt_end t]⟩
  have h : T.a ∈ p.middleHalf := v (v' _ (Or.inr g.interval.low))
  have d : T.z ∈ p.middleHalf := v (v' _ (Or.inr g.interval.high))
  have Z := T.lt_end
  let e : p.Subinterval := ⟨T, (p.middle_subset h).1, (p.middle_subset d).2, by linarith [h.2, p.pos], by
    have i := d.1; dsimp only [HeightInterval.length] at i ⊢; linarith [p.lt_end]⟩
  refine ⟨⟨e,l,(affineHomeomorph_image_Icc _ x g.interval.a g.interval.z t).symm⟩,?_⟩ -- argument order
  rintro _ ⟨b, ⟨a, m, u⟩, rfl⟩
  rw [← u]; exact v' _ (Or.inl ⟨a, m, rfl⟩)

/-- Reserve where the plugs will pass. At this point there's no cost to leaving only a very
small middle gap (with controlled upper and lower bands so they shrink on each reschedule). -/
structure DisjointPlacements (f : ∀ i : ι, PlugTemplate C i) (p : HeightInterval) (U : Set ℝ) where
  placement (i) : PlugPlacement p (f i)
  heights_avoid (i) : Prod.snd '' (placement i).plugImage ⊆ p.openInterval \ U
  disjoint_heights : Pairwise (Disjoint on fun i => Prod.snd '' (placement i).plugImage)

theorem exists_disjointPlacements {U : Set ℝ} (s : U.Finite) : Nonempty
    (DisjointPlacements f p U) := by
  classical
  let D := p.middleHalf \ U
  let := Fintype.ofFinite ι
  let v : ι ↪ D := ((Fintype.equivFin ι).toEmbedding.trans Fin.valEmbedding).trans
    ((p.infinite_middle.sdiff s).natEmbedding _)
  let h := Subtype.val ∘ v
  obtain ⟨H, x, E⟩ := (finite_range h).t2_separation
  let A i := H (h i) ∩ D
  choose P T using fun i => exists_plug_in_heights p f i ((x (h i)).2.inter (isOpen_Ioo.sdiff s.isClosed) |>.mem_nhds
    (show h i ∈ A i from ⟨(x _).1, (v i).prop⟩)) (inter_subset_right.trans sdiff_subset)
  exact ⟨⟨P, fun i => (T i).trans (inter_subset_right.trans (sdiff_subset_sdiff_left p.middle_subset)),
    fun i j k => Disjoint.mono ((T i).trans inter_subset_left) ((T j).trans inter_subset_left)
      (E (mem_range_self i) (mem_range_self j) (mt (fun e : h i = h j => v.injective (Subtype.ext e)) k))⟩⟩
end PlugTemplate
end
end GeometricTopology.TorusSubdivision

end

end OAI
