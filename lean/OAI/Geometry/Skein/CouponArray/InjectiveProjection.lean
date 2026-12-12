import OAI.Geometry.Skein.CouponArray.RegularHeights

/-!
Injectivity of tangle projection persists under small perturbations on the specified region.
-/

namespace OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open LittleDisks FramedFamily Manifold.Gluing Set Function Filter _root_.Topology
  _root_.CategoryTheory
open scoped Classical
open TangleCategory SpatialAlgebra PhasedTangle Skein
open _root_.OAI.Geometry.Skein.Cylinder (TestPlot plotFilter)

open Diagram

variable {k : Fin 2} {x u : BoxCoordinates}

def SameProjection (k : Fin 2) (x y : BoxCoordinates) :=
  aligned k x.1 y.1 ∧ x.2 = y.2

def axisVector (k : Fin 2) : BoxCoordinates := (basisVector k, 0)

lemma shaft_ne (k : Fin 2) : axisVector k ≠ 0 :=
  fun e => by simpa [axisVector,basisVector] using congrArg (fun v => v.1 k) e

lemma shaft_sameProjection (k : Fin 2) : SameProjection k (axisVector k) 0 :=
  ⟨fun m h => by simp [axisVector, basisVector, h], rfl⟩

lemma SameProjection.smul (h : SameProjection k u 0) : u = u.1 k • axisVector k := by
  apply Prod.ext
  · ext i
    by_cases e : i = k
    · subst i; simp [axisVector, basisVector]
    · simpa [axisVector, basisVector, e] using h.1 i e
  · simpa [axisVector] using h.2

lemma visible_axis (hu : u ≠ 0) : ∃ k : Fin 2, ¬ SameProjection k u 0 := by
  by_contra! h
  refine hu (Prod.ext ?_ (h 0).2)
  ext i
  obtain ⟨k, hk⟩ := exists_ne i
  exact (h k).1 _ hk.symm

structure TransverseCoordinate (k : Fin 2) where
  val : BoxCoordinates →L[ℝ] ℝ
  smoothAt (x : BoxCoordinates) : SmoothAt smoothBox R val x
  deriv_eq_self (x : BoxCoordinates) : derivAt smoothBox R val x = val
  respects {x y : BoxCoordinates} : SameProjection k x y → val x = val y

lemma visible_coord (h : ¬ SameProjection k u 0) : ∃ c : TransverseCoordinate k, c.val u ≠ 0 := by
  by_cases e : u.2 = 0
  · obtain ⟨m, g, n⟩ : ∃ m ≠ k, u.1 m ≠ 0 := by
      by_contra! n
      exact h ⟨n, e⟩
    let L : Diagram.Plane →L[ℝ] ℝ := EuclideanSpace.proj m
    have s (y : Diagram.Plane) : SmoothAt smoothPlane R L y :=
      smoothAt_id.post _ L.contDiff R.atlas.dim
    refine ⟨⟨L.comp (.fst ℝ _ _), fun x => (s x.1).comp
      (A := smoothBox) (B := smoothPlane) (x := x) (f := Prod.fst) smoothAt_fst, ?_,
      fun b => b.1 m g⟩, n⟩
    intro x
    refine ((s _).d_comp (A := smoothBox) (x := x) smoothAt_fst).trans ?_
    erw [d_fst, d_self, L.fderiv]
    rfl
  · exact ⟨⟨.snd ℝ _ _, fun _ => smoothAt_snd, fun _ => d_snd, fun b => b.2⟩, e⟩

lemma kernel_dir (L : BoxCoordinates →L[ℝ] Diagram.Plane) : ∃ d, L d = 0 ∧ d ≠ 0 := by
  have k : L.toLinearMap.ker ≠ ⊥ := by
    intro eq
    have e : 3 ≤ 2 := calc
      3 = Module.finrank ℝ BoxCoordinates := smoothBox.atlas.dim.symm
      _ ≤ Module.finrank ℝ Plane :=
        LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp eq)
      _ = 2 := smoothPlane.atlas.dim
    omega
  exact Submodule.exists_mem_ne_zero_of_ne_bot k

lemma visible_ker {L : BoxCoordinates →L[ℝ] Diagram.Plane} (e : L u = 0) (hu : u ≠ 0)
    (h : L (axisVector k) ≠ 0) : ¬ SameProjection k u 0 := by
  intro b
  rw [b.smul, map_smul] at e
  exact hu (b.smul.trans (by rw [(smul_eq_zero.mp e).resolve_right h, zero_smul]))

def SurjectiveWithCoordinate (c : TransverseCoordinate k) (t : WireFrame) (x : BoxCoordinates) :=
  Surjective ((t x).prod c.val)

variable {t : WireFrame}

lemma meets_of_face (g : Surjective (t x)) (h : t x (axisVector k) ≠ 0) :
    ∃ c : TransverseCoordinate k, SurjectiveWithCoordinate c t x :=
  let ⟨_, e, n⟩ := kernel_dir (t x)
  let ⟨_, a⟩ := visible_coord (visible_ker e n h)
  ⟨_, TransverseSlice.pair_surj (Y := smoothPlane) g _ e a⟩

lemma SurjectiveWithCoordinate.face {c : TransverseCoordinate k}
    (h : SurjectiveWithCoordinate c t x) :
    t x (axisVector k) ≠ 0 := by
  intro z
  have inj : Injective ((t x).prod c.val) :=
    LinearMap.injective_iff_surjective (f := ((t x).prod c.val).toLinearMap) |>.mpr h
  exact shaft_ne k (inj (Prod.ext (z.trans (map_zero _).symm)
    (c.respects (shaft_sameProjection k))))

lemma exists_face (g : Surjective (t x)) : ∃ k, t x (axisVector k) ≠ 0 :=
  let ⟨_, e, n⟩ := kernel_dir (t x)
  let ⟨_, h⟩ := visible_axis n
  let ⟨c, a⟩ := visible_coord h
  ⟨_, SurjectiveWithCoordinate.face (c := c) (TransverseSlice.pair_surj (Y := smoothPlane) g _ e a)⟩

def RegularProjection (k : Fin 2) (t : WireFrame) (x y : BoxCoordinates) :=
  t x ≠ 0 → t y ≠ 0 → SameProjection k x y → x = y ∧ t x (axisVector k) ≠ 0

lemma diagonal_regularProjection (h : t x ≠ 0 → t x (axisVector k) ≠ 0) :
    RegularProjection k t x x :=
  fun w _ _ => ⟨rfl, h w⟩

section
variable {m : ℕ} {A : OpenManifold m} {s : Set A.X} {v : A.X → WireFrame} {p : A.X}

lemma meets_here {f} (h : DefinesFamilyAt A smoothBox s v f (p, x)) (a : p ∈ s)
    (w : v p x ≠ 0) (c : TransverseCoordinate k) :
    SurjectiveWithCoordinate c (v p) x ↔ LocalDiffeoAt smoothBox smoothBox
      (fun y => (f (p, y), c.val y)) x := by
  have e := h.1.slice.d_pair (c.smoothAt x)
  erw [(h.jet a w).2, c.deriv_eq_self] at e
  unfold SurjectiveWithCoordinate
  erw [← e]
  exact ⟨fun m => (h.1.slice.pair (c.smoothAt x)).localDiffeoAt_surjective m rfl, fun m => m.bij.2⟩

lemma diag_regularProjection (n : RegularFamilyAt A smoothBox s v (p, x)) (a : p ∈ s)
    (w : v p x ≠ 0) (b : v p x (axisVector k) ≠ 0) :
    ∀ᶠ r in fiberNhds s (p, x, x), RegularProjection k (v r.1) r.2.1 r.2.2 := by
  obtain ⟨c, e⟩ := meets_of_face (n.surjective a w) b
  obtain ⟨f, h⟩ := n
  have s' : SmoothAt (A.prod smoothBox) smoothBox (fun z => (f z, c.val z.2)) (p, x) :=
    h.1.pair ((c.smoothAt x).comp smoothAt_snd)
  have r := s'.localDiffeoAt_over ((meets_here h a w c).mp e)
  obtain ⟨U, m, i⟩ := r.inj
  apply eventually_nhdsWithin_iff.mpr
  have t := (continuous_fst.prodMk continuous_snd.fst).tendsto (p, x, x)
  have t' := (continuous_fst.prodMk continuous_snd.snd).tendsto (p, x, x)
  filter_upwards [t m, t' m, t.eventually h.near, t'.eventually h.near, t.eventually r.near]
    with ⟨q, y, z⟩ u u' g g' k a w w' b
  refine ⟨?_, ((meets_here g a w c).mpr (localDiffeoAt_slice k)).face⟩
  exact congrArg Prod.snd (i u u' (Prod.ext rfl (Prod.ext
    (((g.test a).mpr w).trans ((g'.test a).mpr w').symm) (c.respects b))))

end

variable {P : Topology.Prism} {v : P → DiagramData} {p : P}

lemma sameProjection_closed (k) : IsClosed {z : BoxCoordinates × BoxCoordinates | SameProjection k z.1 z.2} := by
  refine IsClosed.inter ?_ (isClosed_eq continuous_fst.snd continuous_snd.snd)
  change IsClosed {z : BoxCoordinates × BoxCoordinates | aligned k z.1.1 z.2.1}
  unfold aligned
  rw [ofPred_forall]
  apply isClosed_iInter
  intro m
  rw [ofPred_forall]
  have e := (EuclideanSpace.proj (𝕜 := ℝ) m).continuous
  exact isClosed_iInter fun _ => isClosed_eq
    (e.comp continuous_fst.fst) (e.comp continuous_snd.fst)

lemma DiagramFamily.near_regularProjection (h : DiagramFamily v) {y} (c : OutsideSlots (v p) x)
    (b : RegularProjection k (v p).wire x y) :
    ∀ᶠ r in 𝓝 (p, x, y), RegularProjection k (v r.1).wire r.2.1 r.2.2 := by
  by_cases w : (v p).wire x = 0
  · filter_upwards [((continuous_fst.prodMk continuous_snd.fst).tendsto (p, x, y)).eventually
      (h.off w)]
    exact fun _ e m => (m e).elim
  by_cases w' : (v p).wire y = 0
  · filter_upwards [((continuous_fst.prodMk continuous_snd.snd).tendsto (p, x, y)).eventually
      (h.off w')]
    exact fun _ e _ m => (m e).elim

  by_cases m : SameProjection k x y
  · obtain ⟨rfl, hb⟩ := b w w' m
    apply DiskDensity.plotFilter_near
    filter_upwards [h.regular] with r n a g e
    subst p
    exact diag_regularProjection (n a g x c) g w hb
  · filter_upwards [(continuous_snd.tendsto (p, x, y))
        ((sameProjection_closed k).isOpen_compl.mem_nhds m)]
    exact fun _ e _ _ n => (e n).elim

lemma DiagramFamily.has_regularProjection (h : DiagramFamily v) (c : OutsideSlots (v p) x) :
    ∃ k, RegularProjection k (v p).wire x x := by
  by_cases w : (v p).wire x = 0
  · exact ⟨0, fun m => (m w).elim⟩
  · obtain ⟨k, e⟩ := exists_face (t := (v p).wire) (((h.diagram p).regular c).surjective w)
    exact ⟨k, diagonal_regularProjection fun _ => e⟩

lemma injectiveProjection_iff {D z} :
    InjectiveProjection k t D z ↔ ∀ y ∈ D, ∀ y' ∈ D, RegularProjection k t (y, z) (y', z) :=
  ⟨fun h _ a _ b w w' e => ⟨Prod.ext (h.unique _ a _ b w w' e.1) rfl, h.direction_ne_zero _ a w⟩,
  fun s => ⟨fun y a w => (s y a y a w w ⟨fun _ _ => rfl, rfl⟩).2,
    fun _ a _ b w w' e => congrArg Prod.fst (s _ a _ b w w' ⟨e, rfl⟩).1⟩⟩

/-- Test near an entire compact configuration. -/
lemma confine_near {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {U : Set (A × B)} (c : IsClosed U)
    {D : Set B} (d : IsCompact D) (sub : ∀ r ∈ U, r.2 ∈ D)
    {a : A} {F : A × B → Prop}
    (h : ∀ b, (a, b) ∈ U → ∀ᶠ r in 𝓝 (a, b), F r) :
    ∀ᶠ x in 𝓝 a, ∀ y, (x, y) ∈ U → F (x, y) := by
  have k : ∀ᶠ x in 𝓝 a, ∀ y ∈ D, (x, y) ∈ U → F (x, y) := by
    apply confine d
    intro b _
    rw [← nhds_prod_eq]
    by_cases m : (a, b) ∈ U
    · exact (h b m).mono fun _ e _ => e
    · filter_upwards [c.isOpen_compl.mem_nhds m]
      exact fun _ n i => (n i).elim
  exact k.mono fun _ e y m => e y (sub _ m) m

lemma DiagramFamily.near_hasInjectiveProjection (h : DiagramFamily v) (e : (v p).slots = ∅)
    {D : P → LittleDisk Diagram.Plane} {V : P → LittleDisk ℝ}
    (d : Continuous D) (a : Continuous V)
    (r : HasInjectiveProjection (v p).wire (D p).closedBall (V p).closedBall) :
    ∀ᶠ q in 𝓝 p, HasInjectiveProjection (v q).wire (D q).closedBall (V q).closedBall := by
  obtain ⟨k, b⟩ := r
  let U := {r : P × (Diagram.Plane × Diagram.Plane) × ℝ | (r.2.1.1 ∈ (D r.1).closedBall ∧
    r.2.1.2 ∈ (D r.1).closedBall) ∧ r.2.2 ∈ (V r.1).closedBall}
  have c : IsClosed U :=
    ((Continuity.body (Continuity.asScale.comp (d.comp continuous_fst)) continuous_snd.fst.fst).inter
      (Continuity.body (Continuity.asScale.comp (d.comp continuous_fst)) continuous_snd.fst.snd)).inter
      (Continuity.body (Continuity.asScale.comp (a.comp continuous_fst)) continuous_snd.snd)
  let F (r : P × (Diagram.Plane × Diagram.Plane) × ℝ) :=
    RegularProjection k (v r.1).wire (r.2.1.1, r.2.2) (r.2.1.2, r.2.2)
  have s : ∀ᶠ q in 𝓝 p, ∀ y, (q, y) ∈ U → F (q, y) := by
    apply confine_near c ((compact_court.prod compact_court).prod (isCompact_closedBall 0 1))
    · rintro r ⟨⟨m, n⟩, l⟩
      exact ⟨⟨(D _).fits_closedBall m, (D _).fits_closedBall n⟩,
        Metric.mem_closedBall.trans (by rw [dist_zero_right]) |>.mpr ((V _).fits_closedBall l)⟩

    rintro ⟨⟨y, w⟩, z⟩ ⟨⟨m, n⟩, l⟩
    have g : OutsideSlots (v p) (y,z) := fun _ a => by rw [e] at a; exact a.elim
    exact ((continuous_fst.prodMk
      ((continuous_snd.fst.fst.prodMk continuous_snd.snd).prodMk
        (continuous_snd.fst.snd.prodMk continuous_snd.snd))).tendsto
        (p, (y, w), z)).eventually
      (h.near_regularProjection g (injectiveProjection_iff.mp (b z l) y m w n))
  exact s.mono fun _ f =>
    ⟨k, fun z l => injectiveProjection_iff.mpr fun y m w n => f ((y, w), z) ⟨⟨m, n⟩, l⟩⟩

end

end OAI.Geometry.Skein.CouponArray.FreeCoupon.GridResolution
