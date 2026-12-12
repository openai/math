import OAI.Geometry.DifferentialTopology.Surgery.OrderedHandles
import OAI.Geometry.DifferentialTopology.Surgery.Replacement

/-!
Compare lower and upper handle gluings using product coordinates. Standard sphere caps and crossing
frames are compatible with rescaling.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

abbrev HandleCylinder (P Q : Type) [NormedAddCommGroup P] [NormedAddCommGroup Q] :=
  Handle P Q × Time

variable {P Q : Type}
 [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
 [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [FiniteDimensional ℝ Q]

def liftFirstDisk (w : Disk P → DiskCylinder P) (z : Handle P Q) : HandleCylinder P Q :=
  (((w z.1).1, z.2), (w z.1).2)

def liftSecondDisk (w : Disk Q → DiskCylinder Q) (z : Handle P Q) : HandleCylinder P Q :=
  ((z.1, (w z.2).1), (w z.2).2)

variable {f : Disk P → DiskCylinder P} {g : Disk Q → DiskCylinder Q}

omit [InnerProductSpace ℝ P] [FiniteDimensional ℝ P] [InnerProductSpace ℝ Q]
  [FiniteDimensional ℝ Q] in
lemma continuousInjection_liftFirstDisk (w : ContinuousInjection f) :
    ContinuousInjection (liftFirstDisk (Q := Q) f) := by
  have := w.continuous
  refine ⟨by unfold liftFirstDisk;fun_prop, ?_⟩
  intro z v h
  obtain ⟨l, t⟩ := Prod.mk.inj h
  obtain ⟨p, q⟩ := Prod.mk.inj l
  exact Prod.ext (w.inj (Prod.ext p t)) q

omit [InnerProductSpace ℝ P] [FiniteDimensional ℝ P] [InnerProductSpace ℝ Q]
  [FiniteDimensional ℝ Q] in
lemma continuousInjection_liftSecondDisk (w : ContinuousInjection g) :
    ContinuousInjection (liftSecondDisk (P := P) g) := by
  have := w.continuous
  refine ⟨by unfold liftSecondDisk;fun_prop, ?_⟩
  intro z v h
  obtain ⟨l, t⟩ := Prod.mk.inj h
  obtain ⟨p, q⟩ := Prod.mk.inj l
  exact Prod.ext p (w.inj (Prod.ext q t))

omit [InnerProductSpace ℝ P] [FiniteDimensional ℝ P] [InnerProductSpace ℝ Q]
  [FiniteDimensional ℝ Q] in
lemma mem_upperCylinder (w : CollaredDisk 0 f) (z : HandleCylinder P Q) :
    z ∈ range (liftFirstDisk f) ↔ z.1.1 ∈ range boundaryInclusion ∨ z.2 = 1 := by
  refine Iff.trans ?_ ((w.range_iff (z.1.1, z.2)).trans (by simp))
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k.1, rfl⟩
  · rintro ⟨k, h⟩
    exact ⟨(k, z.1.2), Prod.ext (Prod.ext (congr_arg (Prod.fst (β := Time)) h) rfl)
      (congr_arg (Prod.snd (α := Disk P)) h)⟩

omit [InnerProductSpace ℝ P] [FiniteDimensional ℝ P] [InnerProductSpace ℝ Q]
  [FiniteDimensional ℝ Q] in
lemma mem_range_liftSecondDisk (w : CollaredDisk 1 g) (z : HandleCylinder P Q) :
    z ∈ range (liftSecondDisk g) ↔ z.1.2 ∈ range boundaryInclusion ∨ z.2 = 0 := by
  refine Iff.trans ?_ ((w.range_iff (z.1.2, z.2)).trans (by simp))
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k.2, rfl⟩
  · rintro ⟨k, h⟩
    exact ⟨(z.1.1, k), Prod.ext (Prod.ext rfl (congr_arg Prod.fst h))
      (congr_arg (Prod.snd (α := Disk Q)) h)⟩

lemma handleCylinder_isVariable (w : CollaredDisk 0 f) (v : CollaredDisk 1 g) :
    IsVariableCylinder (liftFirstDisk f) (liftSecondDisk g) := by
  have e := (RadialCoordinates.disk P).prod (RadialCoordinates.disk Q)
  apply body_ambientMap e (by simp [comp_def, Prod.map];fun_prop) (continuousInjection_liftFirstDisk w.continuousInjection) (continuousInjection_liftSecondDisk v.continuousInjection)
  · convert (e.prod RadialCoordinates.time).radialBody using 1
    ext z; rw [mem_union, mem_upperCylinder w, mem_range_liftSecondDisk v]
    simp only [mem_ofPred_eq]; tauto
  · ext z
    rw [mem_preimage, mem_range_liftSecondDisk v]
    unfold liftFirstDisk
    dsimp
    rw [w.height_iff]
    exact or_comm
  · ext z
    rw [mem_preimage, mem_upperCylinder w]
    unfold liftSecondDisk
    dsimp
    rw [v.height_iff]

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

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

structure LowerGluing (x : X → A) (y : M → A) (p : I × HandleCylinder P Q → A) : Prop where
  continuousInjection : ContinuousInjection x
  covers_left : CoversByImages x p
  covers_right : CoversByImages y p
  mem_left : ∀ i z, p (i, z) ∈ range x ↔ z.1.1 ∈ range boundaryInclusion
  mem_right : ∀ i z, p (i, z) ∈ range y ↔ z.1.2 ∈ range boundaryInclusion ∨ IsEndpoint z.2

structure UpperGluing (x : Y → B) (y : M → B) (p : I × HandleCylinder P Q → B) : Prop where
  continuousInjection : ContinuousInjection x
  covers_left : CoversByImages x p
  covers_right : CoversByImages y p
  mem_left : ∀ i z, p (i, z) ∈ range x ↔ z.1.2 ∈ range boundaryInclusion
  mem_right : ∀ i z, p (i, z) ∈ range y ↔ z.1.1 ∈ range boundaryInclusion ∨ IsEndpoint z.2

@[simp] lemma lowerHalf_ne_one (t) : lowerHalf t ≠ 1 := fun h =>
  have f : lowerHalf t = upperHalf 1 := h.trans upperHalf_one.symm
  one_ne_zero ((lowerHalf_upperHalf _ _).mp f).2

@[simp] lemma upperHalf_ne_zero (t) : upperHalf t ≠ 0 := fun h =>
  have f : lowerHalf 0 = upperHalf t := lowerHalf_zero.trans h.symm
  zero_ne_one ((lowerHalf_upperHalf _ _).mp f).1

@[simp] lemma lowerHalf_zero_iff (t) : lowerHalf t = 0 ↔ t = 0 := by
  conv_lhs => rhs; rw [← lowerHalf_zero]
  exact lowerHalf_continuousInjection.apply_eq_iff

@[simp] lemma upperHalf_one_iff (t) : upperHalf t = 1 ↔ t = 1 := by
  conv_lhs => rhs; rw [← upperHalf_one]
  exact upperHalf_continuousInjection.apply_eq_iff

variable {x : X → A} {y : Y → B} {u : M → A} {v : M → B}
 {l : I × HandleCylinder P Q → A} {r : I × HandleCylinder P Q → B}
 {a : A → W} {b : B → W}

omit [CompactSpace A] [T2Space A] [CompactSpace B] [T2Space B] [CompactSpace X] [T2Space X]
  [CompactSpace Y] [T2Space Y] [CompactSpace M] [T2Space M] [CompactSpace W] [T2Space W] in
lemma exists_replacementRegion
    (c : LowerGluing x u l) (d : UpperGluing y v r) (g : PushoutDiagram u v a b)
    (e : GluingDiagram (idprod I (cylinderInclusion (Handle P Q) 1))
        (idprod I (cylinderInclusion (Handle P Q) 0))
      (a ∘ l) (b ∘ r)) :
    ∃ (z w : Handle P Q → HandleCylinder P Q) (n : I × HandleCylinder P Q → W),
      IsVariableCylinder z w ∧ ReplacementRegion (idprod I z) (a ∘ x) n ∧ ReplacementRegion
        (idprod I w) (b ∘ y) n := by
  have h := (lowerHalf_pushoutDiagram (Handle P Q)).id_prod I
  obtain ⟨n, p, i, j⟩ := h.into e
  obtain ⟨f, k⟩ := collaredDisk_top (E := P)
  obtain ⟨t, m⟩ := collaredDisk_bottom (E := Q)
  refine ⟨_, _, n, handleCylinder_isVariable k m, ?_, ?_⟩
  · apply ReplacementRegion.comp g c.continuousInjection c.covers_left d.covers_right p h.cover i j
      (continuousInjection_idprod _ (continuousInjection_liftFirstDisk k.continuousInjection))
    · rintro ⟨i, z⟩
      rw [range_idprod, mem_upperCylinder k, c.mem_left]
      simp [idprod, Prod.map]
    · rintro ⟨i, z⟩ hz
      have w : z.2 ≠ 0 := by
        intro v
        apply hz
        use (i, (z.1, 1))
        dsimp [idprod, Prod.map]
        rw [v]; exact Prod.ext rfl (Prod.ext rfl ((lowerHalf_upperHalf _ _).mpr ⟨rfl, rfl⟩))
      rw [range_idprod, mem_upperCylinder k, d.mem_right]
      simp [idprod, Prod.map, IsEndpoint, w]
  · apply ReplacementRegion.comp g.swap d.continuousInjection d.covers_left c.covers_right p
      h.cover.swap j i
      (continuousInjection_idprod _ (continuousInjection_liftSecondDisk m.continuousInjection))
    · rintro ⟨i, z⟩
      rw [range_idprod, mem_range_liftSecondDisk m, d.mem_left]
      simp [idprod, Prod.map]
    · rintro ⟨i, z⟩ hz
      have w : z.2 ≠ 1 := by
        intro v
        apply hz
        use (i, (z.1, 0))
        dsimp [idprod, Prod.map]
        rw [v]; exact Prod.ext rfl (Prod.ext rfl ((lowerHalf_upperHalf _ _).mpr ⟨rfl, rfl⟩).symm)
      rw [range_idprod, mem_range_liftSecondDisk m, c.mem_right]
      simp [idprod, Prod.map, IsEndpoint, w]

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {p q n m : ℕ} {I W M X : Type}

abbrev Ball (n : ℕ) := Disk (Euclidean n)

abbrev EuclideanHandleCylinder (p q : ℕ) := HandleCylinder (Euclidean p) (Euclidean q)

structure CompatibleCollar (t : Time) (c : Ball p → Sphere (p+1))
    (e : DiskCylinder (Euclidean p) ≃ₜ Ball (p+1)) : Prop where
  face : ∀ z, e (z, t) = boundaryInclusion (c z)
  side : ∀ z, e z ∈ range boundaryInclusion ↔ z.1 ∈ range boundaryInclusion ∨ IsEndpoint z.2

lemma exists_compatibleCollar {t : Time} (d : IsEndpoint t) {c b : Ball p → Sphere (p+1)}
    (a : PushoutDiagram boundaryInclusion boundaryInclusion c b) :
    ∃ e, CompatibleCollar t c e := by
  obtain ⟨k, w⟩ : ∃ k, CollaredDisk (E := Euclidean p) t k := by
    rcases d with rfl|rfl
    · exact collaredDisk_top
    · exact collaredDisk_bottom
  obtain ⟨l, r, m⟩ := covered_cylinder_boundary d w
  have h :
      range (boundaryInclusion ∘ c) ∪ range (boundaryInclusion ∘ b) = range boundaryInclusion := by
    rw [range_comp, range_comp, ← image_union, show range c ∪ range b = univ
      from eq_univ_of_forall a.cover, image_univ]
  have u := (RadialCoordinates.disk (Euclidean (p+1))).radialBody
  rw [← h] at u
  obtain ⟨e, he, hk⟩ := r.double u l
    (a.toGluingDiagram.comp (continuousInjection_boundaryInclusion (Euclidean (p+1))))
  refine ⟨e, he, ?_⟩
  intro z; rw [← m, ← h, ← show _ = boundaryInclusion ∘ c from funext he,
    ← show _ = boundaryInclusion ∘ b from funext hk]
  simp [Set.mem_range]

abbrev UniformHandles (I : Type) (m n : ℕ) := Handles (constantIndex I m) (constantIndex I n)

def lowerAttachment (a : DiskCylinder (Euclidean q) → Ball (q+1))
    (w : I × EuclideanHandleCylinder p q) : UniformHandles I (q+1) p :=
  ⟨w.1, a (w.2.1.2, w.2.2), w.2.1.1⟩

def upperAttachment (a : DiskCylinder (Euclidean p) → Ball (p+1))
    (w : I × EuclideanHandleCylinder p q) : UniformHandles I (p+1) q :=
  ⟨w.1, a (w.2.1.1, w.2.2), w.2.1.2⟩

lemma wall_iff (w : UniformHandles I m p) :
    w ∈ range (beltInclusion (constantIndex I m) (constantIndex I p)) ↔ w.2.2 ∈
      range boundaryInclusion := by
  constructor
  · rintro ⟨v, rfl⟩; exact ⟨v.2.1, rfl⟩
  rintro ⟨v, d⟩
  rcases w with ⟨i, z⟩
  refine ⟨⟨i, v, z.1⟩, congr_arg (Sigma.mk i) (Prod.ext rfl d)⟩

lemma face_iff (w : UniformHandles I m p) :
    w ∈ range (attachingInclusion (constantIndex I m) (constantIndex I p)) ↔ w.2.1 ∈
      range boundaryInclusion := by
  constructor
  · rintro ⟨v, rfl⟩; exact ⟨v.2.1, rfl⟩
  rintro ⟨v, d⟩
  rcases w with ⟨i, z⟩
  refine ⟨⟨i, v, z.2⟩, congr_arg (Sigma.mk i) (Prod.ext d rfl)⟩

variable [Finite I] [TopologicalSpace I] [DiscreteTopology I]

lemma exists_homeomorph_lowerAttachment (e : DiskCylinder (Euclidean q) ≃ₜ Ball (q+1)) :
    ∃ u : I × EuclideanHandleCylinder p q ≃ₜ UniformHandles I (q+1) p, ⇑u = lowerAttachment e := by
  let f (z : UniformHandles I (q+1) p) : I × EuclideanHandleCylinder p q :=
    (z.1, ((z.2.2, (e.symm z.2.1).1), (e.symm z.2.1).2))
  have i : LeftInverse f (lowerAttachment e) := by intro z; simp [f,lowerAttachment]
  have j : LeftInverse (lowerAttachment e) f := by rintro ⟨v,x,y⟩; simp [f,lowerAttachment]
  obtain ⟨w, b⟩ := ContinuousInjection.exists_homeomorph (f := f)
    ⟨continuous_sigma fun _ => continuous_const.prodMk
        ((continuous_snd.prodMk (e.symm.continuous.comp continuous_fst).fst).prodMk
         (e.symm.continuous.comp continuous_fst).snd), j.injective⟩ i.surjective
  exact ⟨w.symm, funext fun z => w.symm_apply_eq.mpr (by rw [b, i])⟩

lemma exists_homeomorph_upperAttachment (e : DiskCylinder (Euclidean p) ≃ₜ Ball (p+1)) :
    ∃ u : I × EuclideanHandleCylinder p q ≃ₜ UniformHandles I (p+1) q, ⇑u = upperAttachment e := by
  obtain ⟨u, h⟩ := exists_homeomorph_lowerAttachment (I := I) (p := q) e
  let f := (Homeomorph.refl I).prodCongr ((Homeomorph.prodComm (Ball p) (Ball q)).prodCongr
    (.refl Time))
  refine ⟨f.trans u, funext fun z => ?_⟩
  change u (f z) = _
  rw [h]
  rfl

variable
 [TopologicalSpace W] [CompactSpace W] [T2Space W]
 [TopologicalSpace M] [CompactSpace M] [T2Space M]
 [TopologicalSpace X] [CompactSpace X] [T2Space X]

abbrev UniformFaces (I : Type) (m p : ℕ) := AttachingFaces (constantIndex I m) (constantIndex I p)

variable {x : X → W} {y : M → W}

abbrev CapMap (n : ℕ) := Ball n → Sphere (n+1)

abbrev DiskCylinderHomeomorph (n : ℕ) := DiskCylinder (Euclidean n) ≃ₜ Ball (n+1)

omit [CompactSpace W] [T2Space W] [CompactSpace M] [T2Space M] [CompactSpace X] [T2Space X] in
lemma lowerAttachment_lowerGluing
    {h : UniformFaces I (q+1) p → M} {s : UniformFaces I p (q+1) → X}
    {u : UniformHandles I (q+1) p → W}
    {c : CapMap q} {e : DiskCylinderHomeomorph q}
    (v : CompatibleCollar 1 c e)
    (a : PushoutDiagram s (beltInclusion _ _) x u)
    (b : PushoutDiagram h (attachingInclusion _ _) y u) :
    LowerGluing x y (u ∘ lowerAttachment e) := by
  obtain ⟨d, r⟩ := exists_homeomorph_lowerAttachment (I := I) (p := p) e
  refine ⟨a.left_inj, fun z => ?_, fun z => ?_, fun i z => ?_, fun i z => ?_⟩
  · rw [← r, range_comp, d.surjective.range_eq, image_univ]; exact a.cover _
  · rw [← r, range_comp, d.surjective.range_eq, image_univ]; exact b.cover _
  · rw [comp_apply, a.range_iff, wall_iff]; rfl
  · rw [comp_apply, b.range_iff, face_iff]
    exact v.side (z.1.2, z.2)

omit [CompactSpace W] [T2Space W] [CompactSpace M] [T2Space M] [CompactSpace X] [T2Space X] in
lemma upperAttachment_upperGluing
    {h : UniformFaces I (p+1) q → M} {s : UniformFaces I q (p+1) → X}
    {u : UniformHandles I (p+1) q → W}
    {c : CapMap p} {e : DiskCylinderHomeomorph p}
    (v : CompatibleCollar 0 c e)
    (a : PushoutDiagram s (beltInclusion _ _) x u)
    (b : PushoutDiagram h (attachingInclusion _ _) y u) :
    UpperGluing x y (u ∘ upperAttachment e) := by
  obtain ⟨d, r⟩ := exists_homeomorph_upperAttachment (I := I) (q := q) e
  refine ⟨a.left_inj, fun z => ?_, fun z => ?_, fun i z => ?_, fun i z => ?_⟩
  · rw [← r, range_comp, d.surjective.range_eq, image_univ]; exact a.cover _
  · rw [← r, range_comp, d.surjective.range_eq, image_univ]; exact b.cover _
  · rw [comp_apply, a.range_iff, wall_iff]; rfl
  · rw [comp_apply, b.range_iff, face_iff]
    exact v.side (z.1.1, z.2)

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {M X Y : Type}
 [TopologicalSpace M] [CompactSpace M] [T2Space M]
 [TopologicalSpace X] [CompactSpace X] [T2Space X]
 [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]

variable {I : Type} {p q : ℕ}

def capCorner (v : CapMap q) (z : I × Handle (Euclidean p) (Euclidean q)) :
    UniformFaces I (q+1) p := ⟨z.1, v z.2.2, z.2.1⟩

def capCornerSwap (v : CapMap p) (z : I × Handle (Euclidean p) (Euclidean q)) :
    UniformFaces I (p+1) q := ⟨z.1, v z.2.1, z.2.2⟩

/-- Exact configuration of the attaching regions in the middle. -/
def ProductCrossing (f : UniformFaces I (q+1) p → M) (g : UniformFaces I (p+1) q → M)
    (u : CapMap p) (v : CapMap q) :=
  ∀ (i j : I) (x : Sphere (p+1)) (y : Sphere (q+1)) (z : Ball p) (w : Ball q),
    f ⟨i, y, z⟩ = g ⟨j, x, w⟩ ↔ i = j ∧ x = u z ∧ y = v w

variable {f : UniformFaces I (q+1) p → M} {g : UniformFaces I (p+1) q → M}
 {u : CapMap p} {v : CapMap q} {eu : DiskCylinderHomeomorph p} {ev : DiskCylinderHomeomorph q}

omit [TopologicalSpace M] [CompactSpace M] [T2Space M] in
lemma ProductCrossing.separated (h : ProductCrossing f g u v) :
    ExactOverlap (capCorner v) (capCornerSwap u) f g := by
  rintro ⟨i, y, z⟩ ⟨j, x, w⟩
  rw [h]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨(i, z, w), rfl, rfl⟩
  rintro ⟨⟨k, r, s⟩, d, e⟩
  have e' := congr_arg (fun z => (z.2 : AttachingFace (Euclidean (p+1)) (Euclidean q))) e
  have d' := congr_arg (fun z => (z.2 : AttachingFace (Euclidean (q+1)) (Euclidean p))) d
  obtain ⟨e1, e2⟩ := Prod.mk.inj e'
  obtain ⟨d1, d2⟩ := Prod.mk.inj d'
  dsimp [capCorner, capCornerSwap] at *
  subst_vars
  exact ⟨(congr_arg Sigma.fst d).symm.trans (congr_arg Sigma.fst e), rfl, rfl⟩

variable [Finite I]
 {fx : UniformFaces I p (q+1) → X} {gy : UniformFaces I q (p+1) → Y}
 {i : M → X → Prop} {j : M → Y → Prop}
 {r : CospanClass M X} {s : CospanClass M Y}

def MatchesRelations (i : M → X → Prop) (j : M → Y → Prop) (d : X ≃ₜ Y) :=
  ∀ z x y, i z x → j z y → d x = y

omit [T2Space M] in
lemma ProductCrossing.cylinder_eq (h : ProductCrossing f g u v)
    (fit : CompatibleCollar 0 u eu) (feet : CompatibleCollar 1 v ev)
    (a : CommonGluing f fx (attachingInclusion _ _) (beltInclusion _ _) i r)
    (b : CommonGluing g gy (attachingInclusion _ _) (beltInclusion _ _) j s) :
    (∃ d, MatchesRelations i j d ∧ (r.reverse •• s).withCylinder = (graphClass d).withCylinder) ∧
    ∀ [Unique I], ∀ d, MatchesRelations i j d → (r.reverse •• s).withCylinder =
      (graphClass d).withCylinder := by
  obtain ⟨A, m, x, t, ax, bx, jx, rfl⟩ := a
  obtain ⟨B, o, y, w, ay, by', jy, rfl⟩ := b
  obtain ⟨W, s, r, k⟩ := exists_compact_pushout ax.left_inj ay.left_inj
  have M (d : X ≃ₜ Y) :
      MatchesRelations i j d ↔ RespectsOverlap (s ∘ x) (r ∘ y) d := by
    constructor
    · intro e a b p
      obtain ⟨z, u, v⟩ := (k.intersection _ _).mp p
      exact e z _ _ ((jx z _).mp u) ((jy z _).mp v)
    · intro e z a b u v
      exact e a b ((k.intersection _ _).mpr ⟨z, (jx z _).mpr u, (jy z _).mpr v⟩)
  let : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  obtain ⟨p₁, e₁⟩ := exists_homeomorph_lowerAttachment (I := I) (p := p) ev
  obtain ⟨p₂, e₂⟩ := exists_homeomorph_upperAttachment (I := I) (q := q) eu
  let f₁ := idprod I (cylinderInclusion (Handle (Euclidean p) (Euclidean q)) 1)
  let f₂ := idprod I (cylinderInclusion (Handle (Euclidean p) (Euclidean q)) 0)
  have e : GluingDiagram f₁ f₂ (s ∘ t ∘ lowerAttachment ev) (r ∘ w ∘ upperAttachment eu) := by
    have z := ax.toGluingDiagram.restrict ay.toGluingDiagram k h.separated
      (k := p₁∘f₁) (e := p₂∘f₂)
      (by simp [f₁, idprod, e₁, lowerAttachment, feet.face]; intros; rfl)
      (by simp [f₂, idprod, e₂, upperAttachment, fit.face]; intros; rfl)
    rw [← e₁, ← e₂]
    exact z.transport p₁ p₂ (Equiv.refl _) (a' := f₁) (b' := f₂)
      (fun _ => rfl) (fun _ => rfl)
  obtain ⟨_, _, _, l, hx, hy⟩ := exists_replacementRegion (lowerAttachment_lowerGluing feet bx ax)
    (upperAttachment_upperGluing fit by' ay) k e
  rw [reverse_class, comp_classOf k]
  constructor
  · obtain ⟨d, o, j⟩ := cylinder_class l hx hy
    exact ⟨d, (M d).mpr o, j⟩
  · intro _ d h
    exact cylinder_graph_eq l hx hy ((M d).mp h)

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

abbrev SphereSplit (p : ℕ) := OrthogonalSplit (Euclidean (p+1)) (Euclidean p) ℝ

variable {p : ℕ} (P : SphereSplit p)

def sphereSplit (p : ℕ) : SphereSplit p := orthogonalSplitOfFinrank (by simp)

def cap (r : ℝ) : CapMap p := fun x => P.invStereo (r • x.val)

def openCap (r : ℝ) := P.invStereo '' ball 0 r

lemma openCap_open (r) : IsOpen (openCap P r) :=
  (P.injectiveRegularOn_invStereo.mono (subset_univ _)).image isOpen_ball

variable {r : ℝ}

lemma cap_continuousInjection (h : 0 < r) : ContinuousInjection (cap P r) := by
  have e := continuousOn_univ.mp P.injectiveRegularOn_invStereo.cont
  refine ⟨by unfold cap; fun_prop, fun x y d => Subtype.ext ?_⟩
  exact smul_right_injective _ h.ne' (P.invStereo_inj d)

lemma cap_range (h : 0 < r) :
    range (cap P r) = P.invStereo '' closedBall 0 r := by
  apply Subset.antisymm
  · exact range_subset_iff.mpr fun z => ⟨r • z.val, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg h.le]
      nlinarith [z.le]), rfl⟩
  · rintro _ ⟨v, k, rfl⟩
    exact ⟨⟨r⁻¹ • v, mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ h, mul_one]
      exact mem_closedBall_zero_iff.mp k)⟩, congr_arg P.invStereo (smul_inv_smul₀ h.ne' _)⟩

lemma cap_openCap (h : 0 < r) (x : Ball p) :
    cap P r x ∈ openCap P r ↔ x ∉ range boundaryInclusion := by
  unfold cap openCap
  rw [P.invStereo_inj.mem_set_image, mem_ball_zero_iff, norm_smul,
    Real.norm_of_nonneg h.le, not_mem_boundary_iff]
  simpa using (mul_lt_mul_iff_right₀ (b:=‖x.val‖) (c := 1) h)

/-- The complement of an open cap is the opposite closed cap. -/
lemma cap_comp (h : 0 < r) :
    range (cap P.negateRight r⁻¹) = (openCap P r)ᶜ := by
  ext x; rw [cap_range P.negateRight (inv_pos.mpr h)]
  unfold openCap
  by_cases k : x = P.pole
  · subst x
    exact iff_of_false
      (by rintro ⟨v, -, d⟩; exact P.negateRight.invStereo_ne v (P.negateRight_negateRight.symm ▸ d)) (by
        intro w; exact w ⟨0, mem_ball_self h, P.zero_invStereo⟩)
  by_cases k' : x = P.negateRight.pole
  · subst x
    exact iff_of_true ⟨0, mem_closedBall_self (by positivity), P.negateRight.zero_invStereo⟩
      (by rintro ⟨v, -, d⟩; exact P.invStereo_ne v d)
  obtain ⟨v,rfl⟩ : x ∈ range P.invStereo := by rw [P.range_invStereo]; exact k'
  have n : v ≠ 0 := by rintro rfl; exact k P.zero_invStereo
  rw [mem_compl_iff, P.invStereo_inj.mem_set_image, ← P.negateRight_invStereo n,
      P.negateRight.invStereo_inj.mem_set_image,
     mem_closedBall_zero_iff, mem_ball_zero_iff,norm_inversion,inv_le_inv₀ (by positivity) h,not_lt]

lemma cap_boundaryInclusion (h : 0 < r) (x : Sphere p) :
    cap P r (boundaryInclusion x) = cap P.negateRight r⁻¹ (boundaryInclusion x) := by
  unfold cap
  rw [← P.negateRight_invStereo (by simpa [boundaryInclusion] using (smul_ne_zero h.ne' x.coe_ne_zero)), inversion_smul,
    show inversion (boundaryInclusion x).val = x.val by simp [boundaryInclusion, inversion, x.unit]]
  rfl

lemma cap_pushoutDiagram (h : 0 < r) :
    PushoutDiagram boundaryInclusion boundaryInclusion (cap P r) (cap P.negateRight r⁻¹) := by
  have u := cap_continuousInjection P h
  have v := cap_continuousInjection P.negateRight (inv_pos.mpr h)
  refine ⟨⟨u, v, ?_⟩, continuousInjection_boundaryInclusion _,
      continuousInjection_boundaryInclusion _, fun z => ?_⟩
  · intro x y
    constructor
    · intro d
      have k : cap P r x ∉ openCap P r := by
        change cap P r x ∈ (openCap P r)ᶜ
        rw [← cap_comp P h]
        exact ⟨y, d.symm⟩
      obtain ⟨w, rfl⟩ := not_not.mp ((cap_openCap P h _).not.mp k)
      rw [cap_boundaryInclusion P h] at d
      exact ⟨w, rfl, v.inj d⟩
    · rintro ⟨w, rfl, rfl⟩; exact cap_boundaryInclusion P h w
  · rw [cap_range P h, cap_comp P h, mem_compl_iff]
    by_cases t : z ∈ openCap P r
    · exact .inl (image_mono ball_subset_closedBall t)
    · exact .inr t

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {M X Y : Type}
 [TopologicalSpace M] [SmoothRetract M] [CompactSpace M]
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]

abbrev EquidimensionalMaps (I : Type) (p q : ℕ) :=
  AttachingMaps (constantIndex I p) (constantIndex I q)

variable {p q : ℕ} {I : Type} [Finite I]
 {f : EquidimensionalMaps I (q+1) p M} {g : EquidimensionalMaps I (p+1) q M}
variable {fx : EquidimensionalMaps I p (q+1) X} {gy : EquidimensionalMaps I q (p+1) Y}
 {u : M → X} {v : M → Y}

def StandardCaps (f : EquidimensionalMaps I (q+1) p M) (g : EquidimensionalMaps I (p+1) q M)
    (s : ℝ) :=
  ProductCrossing (attachingMap f) (attachingMap g) (cap (sphereSplit p) s) (cap (sphereSplit q) s)

def CompatibleExterior (f : EquidimensionalMaps I (q+1) p M) (g : EquidimensionalMaps I (p+1) q M)
    (u : M → X) (v : M → Y) (k : M ≃ₜ M) (e : X ≃ₜ Y) :=
  ∀ z, z ∈ closedExterior f → k.symm z ∈ closedExterior g → e (u z) = v (k.symm z)

variable {s : ℝ} {k : M ≃ₜ M}

lemma StandardCaps.composite_eq_graph
    (h : StandardCaps f (castAttachingMaps k g) s) (d : 0 < s)
    (a : FramedSurgery f fx u) (b : FramedSurgery g gy v) :
    (∃ e, CompatibleExterior f g u v k e ∧ (a.trace.reverse •• graphClass k.symm ••
          b.trace).withCylinder = (graphClass e).withCylinder) ∧
    ∀ [Unique I], ∀ e, CompatibleExterior f g u v k e →
      (a.trace.reverse •• graphClass k.symm •• b.trace).withCylinder =
        (graphClass e).withCylinder := by
  obtain ⟨_, h₁⟩ :=
    exists_compatibleCollar (show IsEndpoint 0 from Or.inl rfl) (cap_pushoutDiagram
        (sphereSplit p) d)
  obtain ⟨_, h₂⟩ :=
    exists_compatibleCollar (show IsEndpoint 1 from Or.inr rfl) (cap_pushoutDiagram
        (sphereSplit q) d)
  let z (x : M) := crossingIndex g v (k.symm x)
  have c :
      CommonGluing (attachingMap (castAttachingMaps k g)) (attachingMap gy) (attachingInclusion _ _)
        (beltInclusion _ _) z
      (graphClass k.symm •• b.trace) := by
    have e := b.gluing_trace.conjugate k.symm (.refl Y) (.refl _) (.refl _) (.refl _)
      (l' := attachingMap (castAttachingMaps k g)) (r' := attachingMap gy)
      (d := z)
      (by intro i; exact k.symm_apply_apply (attachingMap g i)) (fun _ => rfl)
      (f' := attachingInclusion _ _) (g' := beltInclusion _ _) (fun _ => rfl) (fun _ => rfl) (fun _ _ => .rfl)
    simpa using e
  have w : ∀ e, MatchesRelations (crossingIndex f u) z e ↔ CompatibleExterior f g u v k e :=
    fun e => ⟨fun c _ i j => c _ _ _ ⟨i, rfl⟩ ⟨j, rfl⟩, by
      rintro c _ _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact c _ i j⟩
  simpa only [w] using ProductCrossing.cylinder_eq h h₁ h₂ a.gluing_trace c

def StandardCrossing (f : EquidimensionalMaps I (q+1) p M) (g : EquidimensionalMaps I (p+1) q M)
    (s : ℝ) :=
  ∀ (i j : I) (x : Sphere (p+1)) (y : Sphere (q+1)) z w,
    ‖z‖ ≤ s → ‖w‖ ≤ s →
    (f i (y, z) = g j (x, w) ↔ i = j ∧ x = (sphereSplit p).invStereo z ∧ y =
        (sphereSplit q).invStereo w)

omit [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] [Finite I] in
lemma StandardCrossing.crossing_eq
    (h : StandardCrossing f g s)
    {i j}
    {z : AttachingModel (q+1) p}
    {w : AttachingModel (p+1) q}
    (u : ‖z.2‖ ≤ s) (v : ‖w.2‖ ≤ s) :
    f i z = g j w ↔
    i = j ∧ w.1 = (sphereSplit p).invStereo z.2 ∧ z.1 = (sphereSplit q).invStereo w.2 :=
  h _ _ _ _ _ _ u v

omit [TopologicalSpace M] [SmoothRetract M] [CompactSpace M] [Finite I] in
lemma StandardCrossing.standardCaps_resize {t}
    (h : StandardCrossing f g s) (v : t ∈ Ioc 0 s) :
    StandardCaps (resized t f) (resized t g) t := fun i j x y z w =>
  h i j x y (t • z.val) (t • w.val)
    (by rw [norm_smul, Real.norm_of_nonneg v.1.le]; nlinarith [z.le, v.1, v.2])
    (by rw [norm_smul, Real.norm_of_nonneg v.1.le]; nlinarith [w.le, v.1, v.2])

end

end OAI.Geometry.DifferentialTopology.Surgery
