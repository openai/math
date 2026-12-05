module

public import OAI.GeometricTopology.InvarianceOfDomain.HemisphereInduction

/-! The antipodal involution acts on hemispherical singular chains with coefficients modulo two. -/

namespace OAI

@[expose] public section

namespace GeometricTopology.InvarianceOfDomain
open Function Set Topology TopologicalSpace Filter Metric ContinuousMap
open AlgebraicTopology AugmentedSingular AugmentedComplex AugmentedComplex.Subcomplex Suspension

set_option autoImplicit false
noncomputable section
variable {n : ℕ} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {E : Type*} [AddGroup E] [TopologicalSpace E] [ContinuousNeg E]

def antipodal (E : Type*) [AddGroup E] [TopologicalSpace E] [ContinuousNeg E] : Involution
    (Punct (0 : E)) := {
  map := {
    toFun x := ⟨-x.val, fun i => x.2 (neg_eq_zero.mp i)⟩
    continuous_toFun := by fun_prop }
  involutive x := Subtype.ext (neg_neg x.val) }

theorem nonbounding_dimension_zero :
    (antipodal (Suspension.EuclideanSpaceModel 0)).NonboundingHemisphere 0 := by
  let _ : IsEmpty (Punct (0 : Suspension.EuclideanSpaceModel 0)) := ⟨fun y => y.2 (Subsingleton.elim (y.val) 0)⟩
  refine ⟨basis default, rfl, fun ⟨u, h⟩ => ?_⟩
  rw [eq_zero_of_empty u, map_zero] at h
  exact (one_ne_zero (α := ModTwo)) (by
    simpa [basis, FaceSystem.basisVector, FaceSystem.Chains] using (congrArg
      (fun f : Simplex (Punct (0 : Suspension.EuclideanSpaceModel 0)) 0 →₀ ModTwo => f default) h.symm))

-- A left inverse suffices for carrying nonbounding chain from the equator.
def dimension_induction (n) : C(Punct (0 : Suspension.EuclideanSpaceModel n), ℝ×Punct (0 : Suspension.EuclideanSpaceModel n)) :=
  (ContinuousMap.const _ 0).prodMk (ContinuousMap.id _)

theorem raise_room (p : (antipodal (Suspension.EuclideanSpaceModel n)).NonboundingHemisphere n) : (antipodal (ℝ × Suspension.EuclideanSpaceModel n)).NonboundingHemisphere (n+1) := by
  let d := antipodal (ℝ × Suspension.EuclideanSpaceModel n)
  let h := PuncturedProduct.overlapHomeomorph (0 : Suspension.EuclideanSpaceModel n)
  let t := h.symm.toHomotopyEquiv.toFun.comp (dimension_induction n)
  refine Involution.injective_induced d _ (PuncturedProduct.cover_interiors _) ?_ ?_ t ?_ ?_ p
  · rintro x (a|b)
    · change 0< (-1 : ℝ)* -x.val.1 ∨ -x.val.2 ≠ _
      exact Or.inl (by simpa using a)
    change 0< (-1 : ℝ)* -x.val.1 ∨ -x.val.2 ≠ _
    exact Or.inr (neg_ne_zero.mpr b)
  · exact (Hom.vanishes_iff _ (quasiIso_homotopyEquiv (PuncturedProduct.homotopyEquiv_factor (0 : Suspension.EuclideanSpaceModel n) (e := 1) (by norm_num)) n)).mpr Suspension.contractible_vanishes
  · let r := ContinuousMap.snd (α := ℝ) (β := Punct (0 : Suspension.EuclideanSpaceModel n))
    unfold t; rw [← map_comp, Hom.homologyMap_comp, LinearMap.coe_comp]
    refine Injective.comp (quasiIso_homotopyEquiv h.symm.toHomotopyEquiv n).1
      (LeftInverse.injective (g:= ⇑((mapChains r (k:=ModTwo)).homologyMap n)) fun x=> LinearMap.congr_fun (show (mapChains r (k:=ModTwo)).homologyMap n ∘ₗ (mapChains (dimension_induction n)).homologyMap n=LinearMap.id from by rw [← Hom.homologyMap_comp,map_comp, show r.comp (dimension_induction n)=ContinuousMap.id _ from rfl,AugmentedSingular.map_id,Hom.homologyMap_id]) x)
  intro x; apply Subtype.ext
  refine Prod.ext ?_ rfl; exact neg_zero

set_option maxHeartbeats 400000 in
theorem trace_room (n) : (antipodal (Suspension.EuclideanSpaceModel n)).NonboundingHemisphere n := by
  induction n with
  | zero => exact InvarianceOfDomain.nonbounding_dimension_zero
  | succ n ih =>
    let h := Suspension.puncturedHomeomorph (Suspension.splitCoordinates (n := n)).symm (x := (0 : ℝ× Suspension.EuclideanSpaceModel n))
      (y := 0) ((Suspension.splitCoordinates (n := n)).symm_apply_eq.mpr Suspension.splitCoordinates_zero)
    obtain ⟨t, u, v⟩ := raise_room ih
    let g := h.toHomotopyEquiv
    have k : ∀ x, g.toFun ((antipodal _).map x) = (antipodal _).map (g.toFun x) := by
      intro x; apply Subtype.ext; funext i; refine Fin.cases ?_ (fun i => ?_) i
      · rfl
      change @Fin.cons n (fun _ => ℝ) (-x.val.1) (-x.val.2) i.succ = -(@Fin.cons n (fun _ => ℝ) x.val.1 x.val.2 i.succ)
      simp
    exact ⟨_, Involution.hemisphere_map _ _ g.toFun k _ u, fun F' => v (
      (mapChains g.toFun).injective_iff.mp (quasiIso_homotopyEquiv g _).1 _ ((antipodal _).hemisphere_cycle t u) F')⟩

/-- Every odd map has nonzero homology action on the punctured nth standard space. -/
theorem odd_degree (f : C(Punct (0 : Suspension.EuclideanSpaceModel n), Punct (0 : Suspension.EuclideanSpaceModel n))) (f0 : ∀ x,
    f ((antipodal _).map x) = (antipodal _).map (f x)) : ∃ t : augmentedHomology ModTwo (Punct (0 : Suspension.EuclideanSpaceModel n)) n, (mapChains f).homologyMap n t ≠ 0 := by
  obtain ⟨x, r, w⟩ := trace_room n; let p := antipodal (Suspension.EuclideanSpaceModel n)
  let t := homologyClass x (p.hemisphere_cycle x r)
  refine ⟨t, fun h => w ((class_zero (p.hemisphere_cycle x r)).mp ?_)⟩
  rw [p.hemisphere_class_eq Suspension.concentrated_at_origin _ _ r (p.hemisphere_map p f f0 _ r)]; exact h

end
end GeometricTopology.InvarianceOfDomain

end

end OAI
