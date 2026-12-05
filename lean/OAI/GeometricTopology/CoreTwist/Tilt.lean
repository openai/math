module

public import OAI.GeometricTopology.TorusReplacement.Markings

namespace OAI

@[expose] public section

/-! Compression of the angular coordinates of an embedded torus. -/

open Set Function Filter Topology TopologicalSpace Metric Module
set_option autoImplicit false
noncomputable section
namespace GeometricTopology

open TorusSubdivision TorusCompression
open scoped CircleHomeomorphism
variable {ι X : Type}[Finite ι][TopologicalSpace X]
namespace CoreTwist

variable {α ε : ℝ}

theorem exists_uniform_radius (C : TorusReplacement ι) :
    ∃ α, 0<α ∧ α< (1 : ℝ) ∧ ∀ i x, x ∈ solid → ‖(C.e i x).1‖ ≤ α := by
 let S : Set OpenSolidTorus := {(0, markedAngle)} ∪ ⋃i, C.e i '' solid
 have c : IsCompact S := isCompact_singleton.union (isCompact_iUnion fun i =>
    solid_compact.image_of_continuousOn (C.cont i))
 have w : S.Nonempty := ⟨(0, markedAngle), Or.inl rfl⟩
 obtain ⟨u, y, z⟩ := c.exists_isMaxOn w continuous_fst.norm.continuousOn
 have l : ‖u.1‖<1 := by
    rcases y with k|k
    · obtain rfl : u = (0, markedAngle) := k; simp
    obtain ⟨i, _, t, rfl⟩ := mem_iUnion.mp k
    exact (mem_interior_solid _).mp (C.mapsTo_interior i t)
 exact ⟨(‖u.1‖+1)/2, by positivity, by linarith, fun i x t => le_trans
  (z (show C.e i x ∈ S from Or.inr (mem_iUnion.mpr ⟨i, x, t, rfl⟩))) (by dsimp; linarith)⟩

theorem compress_disk
    (u : 0<α) (v : α<1) (w : 0<ε) :
    ∃f : Plane ≃ₜ Plane,
      (∀ x, ‖x‖= 1 → f x = x) ∧
      (∀ x, ‖f x‖ ≤ 1 ↔ ‖x‖ ≤ 1) ∧
      ∀ x, ‖x‖ ≤ α → ‖f x‖ ≤ ε := by
 let a := min ε (1/2)
 have p : RadialCoordinates.PositiveRadii (E := Plane) (fun _ => α) (fun _ => 1) := ⟨continuous_const, fun _ => u, fun _ => v, continuous_const⟩
 have b : 0<a := by unfold a; positivity
 have c : a<1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
 have q : RadialCoordinates.PositiveRadii (E := Plane) (fun _ => a) (fun _ => 1) := ⟨continuous_const, fun _ => b, fun _ => c, continuous_const⟩
 have z (x : Plane) :‖RadialCoordinates.shift p q x‖ = RadialCoordinates.radiusAdjustment α a 1 ‖x‖ := by
   rcases eq_or_ne x 0 with rfl|n
   · simp
   nth_rw 1 [RadialCoordinates.show_dir n, RadialCoordinates.shift_mag p q _ _ (norm_nonneg _)]
 refine ⟨RadialCoordinates.shift p q,?_,?_,?_⟩

 · intro x h
   have n : x ≠ 0 := by intro y; rw[y, norm_zero] at h; exact zero_ne_one h
   rw[RadialCoordinates.show_dir n, RadialCoordinates.shift_axis _ _ _ _ (norm_nonneg _), h, RadialCoordinates.adjust_hi u v le_rfl]
 · intro x
   rw[z]
   conv_lhs => rhs; rw [← RadialCoordinates.adjust_hi (b := a) u v (le_refl 1)]
   exact (RadialCoordinates.strictMono_adjustment u v b c).le_iff_le
 intro x y
 rw[z]
 exact ((RadialCoordinates.strictMono_adjustment u v b c).monotone y).trans ((RadialCoordinates.radiusAdjustment_apply a u v).le.trans (min_le_left ..))

lemma interpolate_across_annulus {p q : CircleHomeomorphism} (j : Joined p q) (v : α<1) :
   ∃ f : Plane → CircleHomeomorphism, Continuous f ∧
       (∀ x : Plane, ‖x‖ ≤ α → f x = p) ∧ ∀ x : Plane, ‖x‖= 1 → f x = q := by
 let t (x : Plane) : ℝ := (‖x‖-α)/(1-α)
 have z : 0<1-α := by linarith
 refine ⟨fun x => j.somePath.extend (t x), by unfold t; fun_prop, ?_,?_⟩
 · intro x k; exact Path.extend_of_le_zero _ (div_nonpos_of_nonpos_of_nonneg (by linarith) z.le)
 intro x k
 exact Path.extend_of_one_le _ (by unfold t; rw[k, div_self z.ne'])

theorem admitsTilt {C : TorusReplacement ι} {L : AttachingMaps ι X}
    {m : GeometricTopology.BoundaryMarkings ι}
    (d : MarkedReplacement L C m) (p : C.HasEdgeAngles) : AdmitsTilt L := by
 intro a b u w ε e
 obtain ⟨clock, k, g⟩ := AngleCompression.exists_angleControl_joined u w e m.outerLongitude.symm
 choose child link j r using (fun i => g (m.innerLongitude i).symm)
 obtain ⟨α, t, v, y⟩ := exists_uniform_radius C
 obtain ⟨s, δ, s', squeeze⟩ := compress_disk t v e
 obtain ⟨A, A', A₀, A₁⟩ := interpolate_across_annulus k v
 choose B B' B₀ B₁ using (fun i => interpolate_across_annulus (p := (child i).symm) (q := m.innerLongitude i)
      (CircleHomeomorphism.joined_symm (link i)) (α := 1/2) (by norm_num))

 let F : FiberedHomeomorphism := ⟨(radialExtension m.outerMeridian.symm).trans s, A, A'⟩
 let G (i : ι) : FiberedHomeomorphism := ⟨radialExtension (m.innerMeridian i), B i, B' i⟩
 let V : TorusReplacement.CoordinateChanges ι :=
   ⟨F.totalHomeomorph, fun i => (G i).totalHomeomorph, F.image_prod (by
      intro x; rw[mem_closedBall_zero_iff, mem_closedBall_zero_iff]
      exact (s' (radialExtension m.outerMeridian.symm x)).trans (by rw[norm_radialExtension (x := x)])),
     fun i => (G i).image_prod (by simp [G]), fun i => (G i).image_prod (by simp [G])⟩
 refine ⟨C.changeCoordinates V, d.exact_of_matching_markings ?_,?_⟩

 · constructor
   · intro x y
     change (s (radialExtension m.outerMeridian.symm _), A _ _) = _
     rw[radialExtension_circlePoint, A₁ _ (norm_ring _), m.outerMeridian.symm_apply_apply, δ _ (norm_ring _),
        m.outerLongitude.symm_apply_apply]
   · intro i x y
     change (radialExtension _ _, B i _ _) = _
     rw[radialExtension_circlePoint, B₁ i _ (norm_ring _)]
 intro i
 have o (h : SquareBoundary → SquareBoundary → Prop) (u b : ℝ)
   (p :∀ x : OpenSolidTorus, x ∈ solid → h x.2 (C.e i x).2)
   (w : AngleCompression.AngleControl u b ε h clock (child i)) :
   AngularControl u b ε ((C.changeCoordinates V).restrictedTori.charts i) := by
    intro x l z q m'
    rw [(C.changeCoordinates V).restrictedChart_apply _ _ l]
    let t : OpenSolidTorus := ((1/2 : ℝ) • x.1, x.2)
    have ht : ‖t.1‖ ≤ 1/2 := by
      dsimp[t]; rw[norm_smul_of_nonneg (by norm_num)]; linarith [(mem_solid x).mp l]
    let E := V.innerChange i t
    have he : E ∈ solid := V.innerChange_image_solid i ▸
       (mem_image_of_mem (V.innerChange i) (TorusReplacement.inner_sub ((TorusReplacement.mem_inner _).mpr ht)))
    let D := C.e i E

    change dist (s (radialExtension m.outerMeridian.symm D.1), A D.1 D.2) ((0 : Plane), _) ≤ _
    rw [Prod.dist_eq, max_le_iff, A₀ D.1 (y _ _ he)]
    refine ⟨?_, (w D.2 E.2 z (p E he) q ?_).le⟩
    · simp only [dist_zero_right]
      exact squeeze (radialExtension m.outerMeridian.symm D.1) (by rw[norm_radialExtension]; exact y _ _ he)
    change child i (B i t.1 x.2) = _
    rw[B₀ i _ ht, (child i).apply_symm_apply, m']
 exact (p i).imp (fun l => o _ _ _ l (j i)) (fun l => o _ _ _ l (r i))

end CoreTwist
open TorusReplacement
theorem MarkedReplacement.tiltData {L : AttachingMaps ι X} {m : BoundaryMarkings ι}
    {C : TorusReplacement ι}
   (d : MarkedReplacement L C m) {b : Prop}
   (extra : b → C.HasEdgeAngles ∧ ∀ i, Nonempty (CoreParametrization (C.e i))) : TiltData L b :=
 ⟨⟨C.changeCoordinates m.coordinateChanges, d.exact_of_matching_markings m.realizesMarkings, fun h => C.changeCoordinates_stop _ (extra h).2⟩,
  fun h => CoreTwist.admitsTilt d (extra h).1⟩

end GeometricTopology

end

end

end OAI
