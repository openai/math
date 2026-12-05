module

public import OAI.DifferentialTopology.Handles.ShiftCriticalValues
public import OAI.DifferentialTopology.Handles.ExteriorDisks

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

variable {n m : ℕ}

lemma hom_homotopicOn {f g : C(X, Y)} (h : ContinuousMap.Homotopic f g) :
    HomotopicOn f g univ univ := by
 obtain ⟨v⟩ := h
 exact homotopicOn_of_unitInterval v.continuous v.apply_zero v.apply_one

lemma SphereExtensionProperty.of_homotopyEquiv (n : ℕ) (e : ContinuousMap.HomotopyEquiv X Y)
    (h : SphereExtensionProperty Y n) : SphereExtensionProperty X n :=
 h.pull e.toFun.continuous e.invFun.continuous (hom_homotopicOn e.left_inv.symm)

lemma fill_round : SphereExtensionProperty (unitEuclideanDisk m) n := by
 have c : ContractibleSpace (unitEuclideanDisk m) :=
   (convex_closedBall (0 : euclidean m) 1).contractibleSpace (by simp)
 obtain ⟨x, h⟩ := (contractible_iff_id_nullhomotopic _).mp c
 exact fun f m => HasDiskExtension.edges
    ((hom_homotopicOn h).front m.continuousOn (mapsTo_univ _ _)) (.const x)
lemma fill_euclideanSphere (d : n < m) : SphereExtensionProperty (unitEuclideanSphere m) n :=
    RelativePushOff.fill (RelativePushOff.sphereToDisk_pushOff d) (continuousInjection_sphereToDisk _).continuous fill_round

variable {f : X → ℝ} {s : ℝ} {c : euclidean m → X}

lemma SublevelChart.continuousInjection (h : SublevelChart f s c) : ContinuousInjection c :=
 ⟨h.openEmbedding.continuous, h.openEmbedding.injective⟩

lemma SublevelChart.openSublevel_iff (h : SublevelChart f s c) (x : euclidean m) :
    f (c x) < s ↔ ‖x‖ < 1 :=
  (show c x ∈ _ ↔ _ from h.sublevelImage.symm ▸
    (h.openEmbedding.injective.mem_set_image.trans mem_ball_zero_iff))

lemma SublevelChart.level_iff (h : SublevelChart f s c) (x : euclidean m) :
    f (c x) = s ↔ ‖x‖ = 1 :=
  (show c x ∈ _ ↔ _ from h.levelImage.symm ▸
    (h.openEmbedding.injective.mem_set_image.trans mem_sphere_zero_iff_norm))

lemma SublevelChart.closedSublevel_iff (h : SublevelChart f s c) (x : euclidean m) :
    f (c x) ≤ s ↔ ‖x‖ ≤ 1 := by
 rw [le_iff_lt_or_eq, h.openSublevel_iff, h.level_iff, le_iff_lt_or_eq]

lemma SublevelChart.extends_in_complement [T2Space X] (h : SublevelChart f s c) {K U : Set X}
    (k : IsCompact K)
   (a : {x | f x ≤ s} ⊆ K) (u : U = {x | s ≤ f x ∧ x ∈ K})
   (d : n < m)
   (l : SphereExtensionProperty K n) : SphereExtensionProperty U n := by
 subst U

 let U := {x | s ≤ f x ∧ x ∈ K}
 have o : IsOpen {x | f x < s} := h.sublevelImage.symm ▸ h.openEmbedding.isOpenMap _ isOpen_ball
 have : CompactSpace K := isCompact_iff_compactSpace.mp k
 have : CompactSpace U := by
    have j := (k.inter_right o.isClosed_compl)
    rw [←isCompact_iff_compactSpace]
    exact j.of_isClosed_subset
      (show IsClosed U by
         have : U = K ∩ {x | f x < s}ᶜ := by ext; simp [U, and_comm]
         exact this.symm ▸ k.isClosed.inter o.isClosed_compl)
      (by intro z q; exact ⟨q.2, q.1.not_gt⟩)
 let i : U → K := fun x => ⟨x.val, x.prop.2⟩
 let j : unitEuclideanDisk m → K := fun x => ⟨c x.val, a ((h.closedSublevel_iff _).mpr x.le)⟩
 have e (x : unitEuclideanSphere m) := (h.level_iff _).mpr x.unit
 let p : unitEuclideanSphere m → U := fun x => ⟨_, (e x).ge, (j (sphereToDisk x)).prop⟩
 have t : CompactPushout p sphereToDisk i j := by
   refine ⟨⟨(ContinuousInjection.subtype U).codRestrict _, ((ContinuousInjection.subtype _).join h.continuousInjection).codRestrict _,?_⟩,
     ((ContinuousInjection.subtype (Metric.sphere (0 : euclidean m) 1)).join h.continuousInjection).codRestrict (K := U) (fun x => (p x).prop), continuousInjection_sphereToDisk _,?_⟩
   · intro x y
     constructor
     · intro v
       have y' : ¬ ‖y.val‖ < 1 := fun d =>
          x.prop.1.not_gt ((congr_arg f (Subtype.ext_iff.mp v)).trans_lt ((h.openSublevel_iff _).mpr d))
       exact ⟨⟨_, mem_sphere_zero_iff_norm.mpr (y.le.antisymm (not_lt.mp y'))⟩,
           Subtype.ext (Subtype.ext_iff.mp v).symm, rfl⟩
     · rintro ⟨z, rfl, rfl⟩; rfl
   · intro z
     rcases lt_or_ge (f z.val) s with t|t
     · obtain ⟨v, y, d⟩ := (h.sublevelImage ▸ (show z.val ∈ {x | f x < s} from t))
       exact .inr ⟨⟨_, ball_subset_closedBall y⟩, Subtype.ext d⟩
     exact .inl ⟨⟨_, t, z.prop⟩, rfl⟩
 exact RelativePushOff.fill (t.pushOff (RelativePushOff.sphereToDisk_pushOff d)) t.leftInjection.continuous l

lemma SublevelChart.unitSphere {U : Set X} [T2Space X] (h : SublevelChart f s c)
     (j : U = {x | f x = s}) : Nonempty (↥U ≃ₜ unitEuclideanSphere m) := by
 rw [j]
 have v (x : unitEuclideanSphere m) : c x.val ∈ {x | f x = s} := (h.level_iff _).mpr x.unit
 obtain ⟨e, _⟩ := (((ContinuousInjection.subtype (Metric.sphere (0 : euclidean m) 1)).join h.continuousInjection).codRestrict v).exists_homeomorph
    (by intro x
        obtain ⟨y, l, z⟩ := show x.val ∈ c '' Metric.sphere 0 1 by rw [←h.levelImage]; exact x.prop
        exact ⟨⟨y, l⟩, Subtype.ext z⟩)
 exact ⟨e.symm⟩

lemma sphereExtension_one_of_joined [Nonempty X] (j : ∀ x y : X, Joined x y) :
    SphereExtensionProperty X 1 :=
   (path_sphereExtensionProperty (U := univ)
       ⟨Classical.choice ‹Nonempty X›, trivial, fun y _ => joinedIn_univ.mpr (j _ _)⟩).of_homeomorph
     (Homeomorph.Set.univ X)

lemma CompactPushout.sphereExtension_one_gluing {L Z : Type} [TopologicalSpace L]
    [TopologicalSpace Z] [Nonempty L]
    {a : L → X} {b : L → Y} {p : X → Z} {q : Y → Z}
    (h : CompactPushout a b p q) (u : SphereExtensionProperty X 1) (v : SphereExtensionProperty Y 1) : SphereExtensionProperty Z 1 := by
 let x := Classical.choice ‹Nonempty L›
 have : Nonempty Z := ⟨p (a x)⟩
 have j (z : Z) : Joined (p (a x)) z := by
   rcases h.cover z with (⟨w, rfl⟩|⟨w, rfl⟩)
   · exact ⟨(u.joined _ _).somePath.map h.leftInjection.continuous⟩
   · rw [h.eqn]
     exact ⟨(v.joined _ _).somePath.map h.rightInjection.continuous⟩
 exact sphereExtension_one_of_joined (fun a b => (j _).symm.trans (j _))

end DifferentialTopology.Handles
end
end
end OAI

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

abbrev levelSet (f : X → ℝ) (s : ℝ) := {x | f x = s}
abbrev levelBand (f : X → ℝ) (s t : ℝ) := {x | s ≤ f x ∧ f x ≤ t}
abbrev sublevelSet (f : X → ℝ) (t : ℝ) := {x | f x ≤ t}

omit [TopologicalSpace X] [SmoothRetract X] in
lemma graph_mem_level {f : X → ℝ} {s r : ℝ}
    (e : r^2 = 1) (x : sublevelSet f s) :
    quadraticLift f (x.val, r * Real.sqrt (s - f x.val)) = s := by
 unfold quadraticLift
 rw [mul_pow, e, one_mul, Real.sq_sqrt (sub_nonneg.mpr x.prop)]
 simp

def boundaryInclusion (f : X → ℝ) (s : ℝ) (x : levelSet f s) : sublevelSet f s := ⟨x.val, x.prop.le⟩

def upperGraph (f : X → ℝ) (s : ℝ) (x : sublevelSet f s) : levelSet (quadraticLift f) s :=
 ⟨(x.val, Real.sqrt (s - f x.val)), by simpa using graph_mem_level (r := 1) (by simp) x⟩

def lowerGraph (f : X → ℝ) (s : ℝ) (x : sublevelSet f s) : levelSet (quadraticLift f) s :=
 ⟨(x.val,-Real.sqrt (s - f x.val)), by simpa using graph_mem_level (r := -1) (by simp) x⟩

variable {f : X → ℝ} {a b : ℝ}

omit [SmoothRetract X] in
lemma level_is_double (c : Continuous f) (b : ℝ) : CompactPushout (boundaryInclusion f b)
    (boundaryInclusion f b) (upperGraph f b) (lowerGraph f b) := by
 have p : ContinuousInjection (boundaryInclusion f b) := (ContinuousInjection.subtype (levelSet f b)).codRestrict (K := sublevelSet f b) (fun x => x.prop.le)
 refine ⟨⟨⟨by unfold upperGraph; fun_prop,?_⟩, ⟨by unfold lowerGraph; fun_prop,?_⟩,?_⟩, p, p,?_⟩
 · exact fun x y e => Subtype.ext (congr_arg Prod.fst (Subtype.ext_iff.mp e))
 · exact fun x y e => Subtype.ext (congr_arg Prod.fst (Subtype.ext_iff.mp e))
 · intro x y
   constructor
   · intro e
     have ex : x = y := Subtype.ext (congr_arg Prod.fst (Subtype.ext_iff.mp e))
     subst y
     have : Real.sqrt (b - f x.val) = -Real.sqrt (b - f x.val) :=
          congr_arg Prod.snd (Subtype.ext_iff.mp e)
     exact ⟨⟨x.val, by show f x.val = b; nlinarith [Real.sq_sqrt (sub_nonneg.mpr x.prop)]⟩,
       rfl, rfl⟩
   · rintro ⟨⟨x, t⟩, rfl, rfl⟩
     have : f x = b := t
     simp [upperGraph, lowerGraph, boundaryInclusion, this]

 · intro z
   have eq : b - f z.val.1 = z.val.2 ^ 2 := sub_eq_of_eq_add' z.prop.symm
   let x : sublevelSet f b := ⟨z.val.1, sub_nonneg.mp (eq.symm ▸ sq_nonneg z.val.2)⟩
   rcases le_total 0 z.val.2 with l|l
   · exact .inl ⟨x, Subtype.ext (Prod.ext rfl ((congr_arg _ eq).trans (Real.sqrt_sq l)))⟩
   exact .inr ⟨x, Subtype.ext (Prod.ext rfl
      (show -Real.sqrt (b - f z.val.1) = z.val.2 from by rw [eq, Real.sqrt_sq_eq_abs, abs_of_nonpos l, neg_neg]))⟩

variable {c : euclidean 4 → X} {n : ℕ}

lemma PuncturedSublevel.boundaryModel (h : PuncturedSublevel f a b c) : Nonempty
    (↥(levelSet f b) ≃ₜ unitEuclideanSphere 4) :=
  h.upperCap.unitSphere (by ext; simp [levelSet])

lemma PuncturedSublevel.lowerLevel_homeomorphic_sphere (h : PuncturedSublevel f a b c) :
    Nonempty (↥(levelSet (quadraticLift f) a) ≃ₜ unitEuclideanSphere 5) :=
 h.lowerChart.elim fun _ p => p.unitSphere rfl

lemma PuncturedSublevel.upperLevel_nonempty (h : PuncturedSublevel f a b c) : Nonempty
    (levelSet (quadraticLift f) b) := by
 obtain ⟨u⟩ := h.boundaryModel
 exact ((unitEuclideanSphere_ne (n := 4) (by decide)).map (upperGraph f b ∘ boundaryInclusion f b ∘ u.symm))

variable [CompactSpace X]

lemma PuncturedSublevel.extend_in_sublevel (h : PuncturedSublevel f a b c) (q : n < 4)
    (d : SphereExtensionProperty X n) : SphereExtensionProperty (sublevelSet f b) n := by
 exact h.upperCap.extends_in_complement isCompact_univ (subset_univ _) (by ext; simp [Handles.sublevelSet]) q
      (d.of_homeomorph (Homeomorph.Set.univ X).symm)

lemma PuncturedSublevel.upperLevel_extends_paths (h : PuncturedSublevel f a b c)
    (d : SphereExtensionProperty X 1) : SphereExtensionProperty (levelSet (quadraticLift f) b) 1 := by
 obtain ⟨u⟩ := h.boundaryModel
 have : Nonempty (levelSet f b) := (unitEuclideanSphere_ne (by decide)).map u.symm
 exact (level_is_double h.morsePresentation.cont b).sphereExtension_one_gluing (h.extend_in_sublevel (by decide) d) (h.extend_in_sublevel (by decide) d)

omit [SmoothRetract X] [CompactSpace X] in
lemma extend_in_lifted_sublevel
   (d : SphereExtensionProperty (sublevelSet f b) n) : SphereExtensionProperty (sublevelSet (quadraticLift f) b) n := by
 have k (z : sublevelSet (quadraticLift f) b) : f z.val.1 + z.val.2^2 ≤ b := z.prop
 let i : sublevelSet (quadraticLift f) b → sublevelSet f b := fun z =>
    ⟨_, show f z.val.1 ≤ b from by linarith [k z, sq_nonneg z.val.2]⟩
 let j : sublevelSet f b → sublevelSet (quadraticLift f) b := fun z =>
    ⟨(z.val, 0), show f z.val + (0 : ℝ)^2 ≤ b from by simpa using (show f z.val ≤ b from z.prop)⟩
 apply d.pull (show Continuous i by unfold i; fun_prop)
    (show Continuous j by unfold j; fun_prop)
 let a : timeParameter × sublevelSet (quadraticLift f) b → sublevelSet (quadraticLift f) b :=
  fun p => ⟨(p.2.val.1, (1-p.1.val)*p.2.val.2),
    show f _ + _^2 ≤ _ from (by
      have h := p.1.prop
      obtain ⟨l, r⟩ := (show 0 ≤ p.1.val ∧ p.1.val ≤ 1 from h)
      rw [mul_pow]
      exact le_trans (add_le_add_right (mul_le_of_le_one_left
        (sq_nonneg _) (by nlinarith)) _) (k _) )⟩
 exact homotopicOn_of_unitInterval (show Continuous a by unfold a; fun_prop)
   (fun y => Subtype.ext (by simp [a])) (fun y => Subtype.ext (by simp [a, j, i]))

lemma PuncturedSublevel.extend_in_band (h : PuncturedSublevel f a b c) (q : n < 4)
    (d : SphereExtensionProperty X n) : SphereExtensionProperty (levelBand (quadraticLift f) a b) n := by
 obtain ⟨_, p⟩ := h.lowerChart
 exact p.extends_in_complement (OpenSublevelChart.quadraticLift h.morsePresentation b) (fun _ z =>
   le_trans z h.lt.le) rfl (by omega) (extend_in_lifted_sublevel (h.extend_in_sublevel q d))

end DifferentialTopology.Handles

end

end

end OAI
