module

public import OAI.DifferentialTopology.Handles.SurgeryDisks
public import OAI.DifferentialTopology.Handles.BoundaryCompatibility
public import OAI.DifferentialTopology.Handles.ClosedAttachments
public import OAI.DifferentialTopology.Handles.SitePushout

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

abbrev thickenedBlock (P Q : Type) [NormedAddCommGroup P] [NormedAddCommGroup Q] :=
  handleBlock P Q × timeParameter

variable {P Q : Type}
 [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
 [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]

def upperThickening (w : unitDisk P → diskCylinder P) (z : handleBlock P Q) : thickenedBlock P Q :=
  (((w z.1).1, z.2), (w z.1).2)

def lowerThickening (w : unitDisk Q → diskCylinder Q) (z : handleBlock P Q) : thickenedBlock P Q :=
  ((z.1, (w z.2).1), (w z.2).2)

variable {f : unitDisk P → diskCylinder P} {g : unitDisk Q → diskCylinder Q}

omit [InnerProductSpace ℝ P] [FiniteDimensional ℝ P] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ
    Q] in
lemma continuousInjection_upperThickening (w : ContinuousInjection f) : ContinuousInjection
    (upperThickening (Q := Q) f) := by
  have := w.continuous
  refine ⟨by unfold upperThickening; fun_prop,?_⟩
  intro z v h
  obtain ⟨l, t⟩ := Prod.mk.inj h
  obtain ⟨p, q⟩ := Prod.mk.inj l
  exact Prod.ext (w.injective (Prod.ext p t)) q

omit [InnerProductSpace ℝ P] [FiniteDimensional ℝ P] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ
    Q] in
lemma continuousInjection_lowerThickening (w : ContinuousInjection g) : ContinuousInjection
    (lowerThickening (P := P) g) := by
  have := w.continuous
  refine ⟨by unfold lowerThickening; fun_prop,?_⟩
  intro z v h
  obtain ⟨l, t⟩ := Prod.mk.inj h
  obtain ⟨p, q⟩ := Prod.mk.inj l
  exact Prod.ext p (w.injective (Prod.ext q t))

omit [InnerProductSpace ℝ P] [FiniteDimensional ℝ P] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ
    Q] in
lemma upperThickening_test (w : CoversBoundary 0 f) (z : thickenedBlock P Q) :
    z ∈ range (upperThickening f) ↔ z.1.1 ∈ range sphereToDisk ∨ z.2 = 1 := by
  refine Iff.trans ?_ ((w.range_iff (z.1.1, z.2)).trans (by simp))
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k.1, rfl⟩
  · rintro ⟨k, h⟩
    exact ⟨(k, z.1.2), Prod.ext (Prod.ext (congr_arg (Prod.fst (β := timeParameter)) h) rfl)
      (congr_arg (Prod.snd (α := unitDisk P)) h)⟩

omit [InnerProductSpace ℝ P] [FiniteDimensional ℝ P] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ
    Q] in
lemma lowerThickening_test (w : CoversBoundary 1 g) (z : thickenedBlock P Q) :
    z ∈ range (lowerThickening g) ↔ z.1.2 ∈ range sphereToDisk ∨ z.2 = 0 := by
  refine Iff.trans ?_ ((w.range_iff (z.1.2, z.2)).trans (by simp))
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k.2, rfl⟩
  · rintro ⟨k, h⟩
    exact ⟨(z.1.1, k), Prod.ext (Prod.ext rfl (congr_arg Prod.fst h))
      (congr_arg (Prod.snd (α := unitDisk Q)) h)⟩

lemma exists_compatible_boundary_homeomorph (w : CoversBoundary 0 f) (v : CoversBoundary 1 g) :
    HasCompatibleHomeomorphism (upperThickening f) (lowerThickening g) := by
  have e := (RadialBody.disk P).prod (RadialBody.disk Q)
  apply radialBody_ambientMap e (by simp [comp_def, Prod.map]; fun_prop) (continuousInjection_upperThickening w.continuousInjection) (continuousInjection_lowerThickening v.continuousInjection)
  · convert (e.prod RadialBody.radialBody_interval).compactRadialBody using 1
    ext z; rw [mem_union, upperThickening_test w, lowerThickening_test v]
    simp only [mem_ofPred_eq]; tauto
  · ext z
    rw [mem_preimage, lowerThickening_test v]
    unfold upperThickening
    dsimp
    rw [w.endpoint_iff]
    exact or_comm
  · ext z
    rw [mem_preimage, upperThickening_test w]
    unfold lowerThickening
    dsimp
    rw [v.endpoint_iff]

end DifferentialTopology.Handles

end
end
end OAI

namespace OAI

@[expose] public section

/-! Assembly of the cancelling pair model. Lower handle: thickenedBlock = Dp×Dq×I, upper handle also thickenedBlock, glued top to bottom. -/

open Set Function Filter Topology TopologicalSpace
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {A B X Y M I W : Type}
 [TopologicalSpace A] [CompactSpace A] [T2Space A]
 [TopologicalSpace B] [CompactSpace B] [T2Space B]
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
 [TopologicalSpace M] [CompactSpace M] [T2Space M]
 [TopologicalSpace I] [CompactSpace I] [T2Space I]
 [TopologicalSpace W] [CompactSpace W] [T2Space W]

variable {P Q : Type}
 [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
 [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]

structure LowerCover (x : X → A) (y : M → A) (p : I × thickenedBlock P Q → A) : Prop where
  continuousInjection : ContinuousInjection x
  lowerCover : JointlySurjective x p
  upperCover : JointlySurjective y p
  lower_eq : ∀ i z, p (i, z) ∈ range x ↔ z.1.1 ∈ range sphereToDisk
  upper_eq : ∀ i z, p (i, z) ∈ range y ↔ z.1.2 ∈ range sphereToDisk ∨ isEndpoint z.2

structure UpperCover (x : Y → B) (y : M → B) (p : I × thickenedBlock P Q → B) : Prop where
  continuousInjection : ContinuousInjection x
  lowerCover : JointlySurjective x p
  upperCover : JointlySurjective y p
  lower_eq : ∀ i z, p (i, z) ∈ range x ↔ z.1.2 ∈ range sphereToDisk
  upper_eq : ∀ i z, p (i, z) ∈ range y ↔ z.1.1 ∈ range sphereToDisk ∨ isEndpoint z.2

@[simp] lemma lo_ne_one (t) : firstHalf t ≠ 1 := fun h =>
  have f : firstHalf t = secondHalf 1 := h.trans hi_one.symm
  one_ne_zero ((lo_hi _ _).mp f).2
@[simp] lemma hi_ne_zero (t) : secondHalf t ≠ 0 := fun h =>
  have f : firstHalf 0 = secondHalf t := lo_zero.trans h.symm
  zero_ne_one ((lo_hi _ _).mp f).1
@[simp] lemma lo_zero_iff (t) : firstHalf t = 0 ↔ t = 0 := by
  conv_lhs => rhs; rw [← lo_zero]
  exact lo_continuousInjection.mem
@[simp] lemma hi_one_iff (t) : secondHalf t = 1 ↔ t = 1 := by
  conv_lhs => rhs; rw [← hi_one]
  exact hi_continuousInjection.mem

variable {x : X → A} {y : Y → B} {u : M → A} {v : M → B}
 {l : I × thickenedBlock P Q → A} {r : I × thickenedBlock P Q → B}
 {a : A → W} {b : B → W}

omit [CompactSpace A] [T2Space A] [CompactSpace B] [T2Space B] [CompactSpace X] [T2Space X]
    [CompactSpace Y] [T2Space Y] [CompactSpace M] [T2Space M] [CompactSpace W] [T2Space W] in
lemma exists_common_surgery_site
    (c : LowerCover x u l) (d : UpperCover y v r) (g : CompactPushout u v a b)
    (e : GluedEmbeddings (prodMapRight I (cylinderSlice (handleBlock P Q) 1)) (prodMapRight I (cylinderSlice (handleBlock P Q) 0))
      (a ∘ l) (b ∘ r)) :
    ∃ (z w : handleBlock P Q → thickenedBlock P Q) (n : I × thickenedBlock P Q → W),
      HasCompatibleHomeomorphism z w ∧ SurgerySite (prodMapRight I z) (a ∘ x) n ∧ SurgerySite (prodMapRight I w) (b ∘ y) n := by
  have h := (lo_compactPushout (handleBlock P Q)).idprod I
  obtain ⟨n, p, i, j⟩ := h.into e
  obtain ⟨f, k⟩ := coversBoundary_top (E := P)
  obtain ⟨t, m⟩ := coversBoundary_bottom (E := Q)
  refine ⟨_, _, n, exists_compatible_boundary_homeomorph k m,?_,?_⟩
  · apply SurgerySite.transfer_site g c.continuousInjection c.lowerCover d.upperCover p h.cover i j
      (continuousInjection_prodMapRight _ (continuousInjection_upperThickening k.continuousInjection))
    · rintro ⟨i, z⟩
      rw [range_prodMapRight, upperThickening_test k, c.lower_eq]
      simp [prodMapRight, Prod.map]
    · rintro ⟨i, z⟩ hz
      have w : z.2 ≠ 0 := by
        intro v
        apply hz
        use (i, (z.1, 1))
        dsimp [prodMapRight, Prod.map]
        rw [v]; exact Prod.ext rfl (Prod.ext rfl ((lo_hi _ _).mpr ⟨rfl, rfl⟩))
      rw [range_prodMapRight, upperThickening_test k, d.upper_eq]
      simp [prodMapRight, Prod.map, isEndpoint, w]
  · apply SurgerySite.transfer_site g.swap d.continuousInjection d.lowerCover c.upperCover p h.cover.swap j i
      (continuousInjection_prodMapRight _ (continuousInjection_lowerThickening m.continuousInjection))
    · rintro ⟨i, z⟩
      rw [range_prodMapRight, lowerThickening_test m, d.lower_eq]
      simp [prodMapRight, Prod.map]
    · rintro ⟨i, z⟩ hz
      have w : z.2 ≠ 1 := by
        intro v
        apply hz
        use (i, (z.1, 0))
        dsimp [prodMapRight, Prod.map]
        rw [v]; exact Prod.ext rfl (Prod.ext rfl ((lo_hi _ _).mpr ⟨rfl, rfl⟩).symm)
      rw [range_prodMapRight, lowerThickening_test m, c.upper_eq]
      simp [prodMapRight, Prod.map, isEndpoint, w]

end DifferentialTopology.Handles

end

end

end OAI
