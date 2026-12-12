import OAI.Geometry.DifferentialTopology.Surgery.SingleHandle

/-!
Use the quadratic Morse model to parametrize a critical block and the attaching regions at its two
boundary levels.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
variable {I : Type} [Finite I] {k h : I → ℕ}
  {f : AttachingMaps k h X} {g : AttachingMaps h k Y} {c : X → Y}

omit [TopologicalSpace X] [SmoothRetract X] [CompactSpace X] [TopologicalSpace Y] [SmoothRetract Y]
  [CompactSpace Y] in
private lemma glue_bijections {A : Type} {p : A → X} {q : A → Y} {S : Set X} {T : Set Y}
   (i : Injective p) (j : Injective q) (n : BijOn c S T)
   (h : Disjoint (range p) S)
   (w : Disjoint (range q) T) :
 ∃ d, BijOn d (range p ∪ S) (range q ∪ T) ∧ EqOn d c S ∧ ∀ x, d (p x) = q x := by
 classical
 let d x := if t : x ∈ range p then q t.choose else c x
 have a : EqOn d c S := fun _ m => dite_eq_right (disjoint_right.mp h m)
 have b (x) : d (p x) = q x :=
  have t := mem_range_self (f := p) x
  (dite_eq_left t).trans (congr_arg _ (i t.choose_spec))
 have t : BijOn d (range p) (range q) := by
   refine ⟨?_, ?_, ?_⟩
   · rintro _ ⟨x, rfl⟩;exact ⟨_, (b _).symm⟩
   · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ e
     rw [b, b] at e; rw [j e]
   · rintro _ ⟨x, rfl⟩; exact ⟨_, mem_range_self x, b _⟩
 have z := n.congr a.symm
 refine ⟨d, t.union z ?_, a, b⟩
 rintro x (m|m) y (l|l) e
 · exact t.injOn m l e
 · exact False.elim ((disjoint_left.mp w (t.mapsTo m)) (e ▸ z.mapsTo l))
 · exact False.elim ((disjoint_left.mp w (t.mapsTo l)) (e ▸ z.mapsTo m))
 · exact z.injOn m l e

abbrev CollarDomain (k h : I → ℕ) :=
  Σ i, (HandleCorner (Euclidean (k i)) (Euclidean (h i)) × ↥(Ioo (0 : ℝ) 1))

abbrev collarParam (f : AttachingMaps k h X) (z : CollarDomain k h) : X :=
 f z.1 (radialArc z.2.1.1 z.2.1.2 z.2.2.val)

def swapCollar (k h : I → ℕ) : CollarDomain k h ≃ CollarDomain h k where
 toFun z := ⟨z.1, z.2.1.swap, z.2.2⟩
 invFun z := ⟨z.1, z.2.1.swap, z.2.2⟩

omit [CompactSpace X] [Finite I] in
lemma FramedAttachment.collarParam_inj (p : FramedAttachment f) : Injective (collarParam f) := by
 rintro ⟨i, ⟨x, y⟩, r, m, l⟩ ⟨j, ⟨u, z⟩, s, b, w⟩ e
 have n := radial_mem_attachingRegion x y ⟨m, l.le⟩
 have n' := radial_mem_attachingRegion u z ⟨b, w.le⟩
 obtain rfl := p.index_eq n n' e
 obtain ⟨rfl, t⟩ := Prod.mk.inj (p.coords_eq n n' e)
 obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ofPolar_inj (q := (y, r)) (c := (z, s)) m b t)
 rfl

omit [CompactSpace X] [Finite I] in
lemma FramedAttachment.collarParam_coreExterior (p : FramedAttachment f) :
   range (collarParam f) ∪ closedExterior f = coreExterior f := by
 ext x
 constructor
 · rintro (⟨⟨i,⟨u,z⟩,s,b,w⟩,rfl⟩|m)
   · exact p.radialArc_mem i _ _ ⟨b, w.le⟩
   exact closedExterior_subset_coreExterior f m
 intro m
 by_cases n : x ∈ closedExterior f
 · exact Or.inr n
 unfold closedExterior at n
 obtain ⟨i, z, w, rfl⟩ := mem_iUnion.mp (not_not.mp n)
 change ‖z.2‖ < 1 at w
 have a := (p.mem_coreExterior_iff w.le).mp m
 obtain ⟨y, e⟩ := FramedSurgery.exists_radial_coords a
 exact Or.inl ⟨⟨i, (z.1, y),‖z.2‖, norm_pos_iff.mpr a, w⟩, congr_arg _ e.symm⟩

omit [TopologicalSpace X] [SmoothRetract X] [CompactSpace X] [Finite I] in
lemma no_collarParam (f : AttachingMaps k h X) :
    Disjoint (range (collarParam f)) (closedExterior f) := by
 rw [disjoint_left]
 rintro _ ⟨⟨i, ⟨x, y⟩, r, m, l⟩, rfl⟩ w
 exact w (mem_iUnion.mpr
   ⟨i, radialArc x y r, mem_ofPred.mpr ((radial_normal_norm x y m.le).trans_lt l), rfl⟩)

omit [CompactSpace X] [Finite I] in
lemma ThickAttachment.toAttachingModel_closedExterior {R : ℝ} (p : ThickAttachment f R)
    (i : I) {z : AttachingModel (k i) (h i)} (l : ‖z.2‖ ∈ Icc 1 R) : f i z ∈ closedExterior f := by
 intro e
 obtain ⟨j, t, m, q⟩ := mem_iUnion.mp e
 have v := (show ‖t.2‖ < 1 from m).le.trans (l.1.trans l.2)
 obtain rfl := p.disjoint v l.2 q
 obtain rfl := (p.regular j).inj v l.2 q
 exact l.1.not_gt m

omit [CompactSpace X] [CompactSpace Y] in
theorem exists_framedSurgery
   (p : FramedAttachment f) (q : FramedAttachment g)
   (s : InjectiveRegularOn c (closedExterior f))
   (o : BijOn c (closedExterior f) (closedExterior g))
   (m : ∀ᶠ r : ℝ in 𝓝 1, 1 ≤ r → ∀ i x y,
              c (f i (radialArc x y r)) = g i (radialArc y x r)) :
 ∃ d, FramedSurgery f g d ∧ EqOn d c (closedExterior f) := by
 obtain ⟨d, b, e, w⟩ := glue_bijections p.collarParam_inj
      (q.collarParam_inj.comp (swapCollar k h).injective) o (no_collarParam f)
      (by rw [(swapCollar k h).surjective.range_comp]; exact no_collarParam g)
 rw [(swapCollar k h).surjective.range_comp, p.collarParam_coreExterior,
     q.collarParam_coreExterior] at b
 obtain ⟨R, hR, P⟩ := p.exists_thickening

 have eq : ∀ᶠ r in 𝓝 (1 : ℝ), ∀ i x y, d (f i (radialArc x y r)) = g i (radialArc y x r) := by
    filter_upwards [m, Ioo_mem_nhds zero_lt_one hR] with r h t
    intro i x y
    rcases lt_or_ge r 1 with a|a
    · exact w ⟨i, (x, y), r, t.1, a⟩
    exact (e (P.toAttachingModel_closedExterior _ (by rw [radial_normal_norm _ _ t.1.le];exact ⟨a, t.2.le⟩))).trans (h a i x y)
 have near (t : ℝ) (n : t ≤ 1) : ∀ᶠ r in 𝓝 t, 0 < r → ∀ i x y,
     d (f i (radialArc x y r)) = g i (radialArc y x r) := by
    rcases n.eq_or_lt with rfl|n
    · exact eq.mono fun _ a _ => a
    filter_upwards [gt_mem_nhds n] with r h s i x y using w ⟨i, (x, y), r, s, h⟩

 refine ⟨d, ⟨p, q, ⟨?_, b.injOn⟩, b.image_eq,
    fun i x y t n => (near t n.2).self_of_nhds n.1 i x y⟩, e⟩
 intro u r
 by_cases a : u ∈ range (attachingMap f)
 · obtain ⟨⟨i, z⟩, rfl⟩ := a
   let t := toAttachingModel z
   have N : t.2 ≠ 0 := (p.mem_coreExterior_iff (toAttachingModel_attachingRegion _)).mp r
   have : Nonempty (Sphere (h i)) := ⟨unitDir N⟩
   refine RegularAt.of_comp (p := f i) (x := t)
      (((regularAt_swapRadial N).compWith (q.regularAt i _ (by rw [norm_swapRadial_snd]; exact toAttachingModel_attachingRegion z))).congr ?_)
      (p.regularAt _ _ (toAttachingModel_attachingRegion z))
   filter_upwards [continuousAt_snd.norm.eventually
       (near ‖t.2‖ (toAttachingModel_attachingRegion _)),
      continuousAt_snd.eventually_ne N] with z h nz
   have g := norm_pos_iff.mpr nz
   obtain ⟨y, k⟩ := FramedSurgery.exists_radial_coords nz
   simp only [comp_apply]
   rw [k, h g, swapRadial_radialArc _ _ g]

 have j : ∀ᶠ z in 𝓝 u, z ∈ closedExterior f :=
    (p.continuousInjection.isClosedEmbedding.isClosed_range.isOpen_compl.eventually_mem a).mono fun _ h d => by
      obtain ⟨i, z, l, rfl⟩ := mem_iUnion.mp d
      exact h (mem_attachingImage f _ _ (show ‖z.2‖ < 1 from l).le)
 exact (s.regularAt u j.self_of_nhds).congr (j.mono fun _ h => e h)

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
open scoped Levels
variable {f : X → ℝ} {a b : ℝ} [ProperMorseFunction f]
   [RegularLevel f a] [RegularLevel f b] [Nonempty (levelSet f a)] [Nonempty (levelSet f b)]
   {E : Set X} {u : ℝ × X → X} {I : Set ℝ}
   {p q : ℕ} {L : AttachingChart p q (levelSet f a)} {R : AttachingChart q p (levelSet f b)}
   {V : Type} [TopologicalSpace V] [CompactSpace V] [T2Space V] {d : V → X}

theorem ordered_levelTrace (N : p + q = 5) (l : a < b)
   (t : LevelTrivialization f E u a I) (ia : a ∈ I) (ib : b ∈ I)
   (h : FramedAttachment (singleChart L)) (r : FramedAttachment (singleChart R))
   (lot0 : closedExterior (singleChart L) = levelSlice E f a)
   (lot1 : closedExterior (singleChart R) = levelSlice E f b)
   (m : ∀ᶠ r : ℝ in 𝓝 1, 1 ≤ r → ∀ x y,
             u (b, (L (radialArc x y r)).val) = (R (radialArc y x r)).val)
   (P : ContinuousInjection d) (goes : ∀ v, d v ∈ levelBand f a b)
   (cover : ∀ x ∈ levelBand f a b, x ∈ E ∨ x ∈ range d)
   (left : ∀ x : levelSet f a, x.val ∈ range d ↔ x ∈ range (restrictAttachingFace L))
   (right : ∀ y : levelSet f b, y.val ∈ range d ↔ y ∈ range (restrictAttachingFace R))
   (stitch : range (levelCollar u a b f L) = E ∩ range d)
   (brick : RadialBody (exteriorBoundary f a b E d)) :
   IndexOrdered (levelTrace f l.le) := by
 have w := t.end_injectiveRegularOn ib
 have z := t.end_bij ib
 rw [← lot0] at w z
 rw [← lot1] at z
 obtain ⟨c, n, e⟩ := exists_framedSurgery h r w z (by
    filter_upwards [m] with r eq s i x y
    exact (congr_arg (projectToSet (levelSet f b)) (eq s x y)).trans (projectToSet_coe _))

 have tr (x) (m : x ∈ closedExterior (singleChart L)) :=
     (congr_arg Subtype.val (e m)).trans (t.end_eq ib (lot0.subset m))
 rw [levelTrace_eq_surgeryTrace l t ia ib n lot0 tr P goes cover left right stitch brick]
 have D : IndexedTrace Unit p n.trace.withCylinder := by
    change SurgeryTrace (constantIndex Unit p) (constantIndex Unit (dualIndex p)) _
    rw [show dualIndex p = q by unfold dualIndex;omega]
    exact n.surgeryTrace
 exact (IndexTrace.mk D).indexOrdered (by omega) levelSet_hasDimension

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {p q : ℕ} {R S t δ : ℝ}

abbrev Coords (p q : ℕ) := Euclidean p × Euclidean q

def normSq (x : Coords p q) : ℝ := ‖x.1‖^2 + ‖x.2‖^2

def morseForm (x : Coords p q) : ℝ := ‖x.2‖^2 - ‖x.1‖^2

abbrev closedMorseBall (p q : ℕ) (R : ℝ) := {x : Coords p q | normSq x ≤ R}

abbrev openMorseBall (p q : ℕ) (R : ℝ) := {x : Coords p q | normSq x < R}

lemma continuous_normSq : Continuous (normSq (p := p) (q := q)) := by unfold normSq;fun_prop

lemma morseForm_cont : Continuous (morseForm (p := p) (q := q)) := by unfold morseForm;fun_prop

@[fun_prop] lemma length_smoothAt (x : Coords p q) : SmoothAt normSq x := by unfold normSq;fun_prop

@[fun_prop] lemma morseForm_smoothAt (x : Coords p q) : SmoothAt morseForm x := by
  unfold morseForm;fun_prop

lemma norm_sq_le_normSq (x : Coords p q) : ‖x‖^2 ≤ normSq x := by
 rw [Prod.norm_def]; unfold normSq; rcases le_total ‖x.1‖ ‖x.2‖ with g|g
 · rw [max_eq_right g]; nlinarith
 rw [max_eq_left g]; nlinarith

lemma ball_in_ball (p q : ℕ) (R : ℝ) :
   closedMorseBall p q R ⊆ closedBall 0 (Real.sqrt R) := by
 intro x t
 rw [mem_closedBall, dist_zero_right]
 exact Real.le_sqrt_of_sq_le ((norm_sq_le_normSq x).trans t)

lemma ball_compact (p q) (R : ℝ) : IsCompact (closedMorseBall p q R) :=
 (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_le continuous_normSq continuous_const) (ball_in_ball _ _ _)

lemma ball_small {K : Set (Coords p q)} (i : K ∈ 𝓝 0) :
    ∃ R > 0, closedMorseBall p q R ⊆ K := by
 obtain ⟨R, h, r⟩ := nhds_basis_closedBall.mem_iff.mp i
 refine ⟨R^2, by positivity, (ball_in_ball _ _ _).trans ?_⟩
 rw [Real.sqrt_sq h.le]; exact r

lemma levelRadius_swap (x : Coords p q) : normSq x.swap = normSq x :=
 by simp [normSq,add_comm]

lemma morseForm_swap (x : Coords p q) : morseForm x.swap = -morseForm x :=
 by simp [morseForm]

-- Coordinates on a neighborhood of the link.
abbrev MorseCorner (p q : ℕ) := HandleCorner (Euclidean p) (Euclidean q)

def levelRadius (R t : ℝ) := Real.sqrt ((R + t)/2)

lemma levelRadius_pos (a : |t| < R) : 0 < levelRadius R t :=
   Real.sqrt_pos.mpr (by linarith [(abs_lt.mp a).1])

lemma step_centeredSquare (a : |t| < R) : levelRadius R t ^ 2 = (R + t) / 2 :=
   Real.sq_sqrt (by linarith [(abs_lt.mp a).1])

lemma abs_lt_neg' (a : |t| < R) : |-t| < R := by rwa [abs_neg]

def cornerParam (R t : ℝ) (x : MorseCorner p q) : Coords p q :=
   (levelRadius R (-t) • x.1.val, levelRadius R t • x.2.val)

lemma cornerParam_cont :
    Continuous (fun z : ℝ × ℝ × MorseCorner p q => cornerParam z.1 z.2.1 z.2.2) :=
 by unfold cornerParam levelRadius; fun_prop

lemma cornerParam_swap (x : MorseCorner p q) :
    (cornerParam R t x).swap = cornerParam R (-t) x.swap :=
 by simp [cornerParam]

variable (x : MorseCorner p q)

lemma cornerParam_fst (a : |t| < R) : ‖(cornerParam R t x).1‖ = levelRadius R (-t) :=
 norm_ofPolar (q := (x.1, _)) (levelRadius_pos (abs_lt_neg' a)).le

lemma cornerParam_snd (a : |t| < R) : ‖(cornerParam R t x).2‖ = levelRadius R t :=
 norm_ofPolar (q := (x.2, _)) (levelRadius_pos a).le

lemma cornerParam_length (a : |t| < R) : normSq (cornerParam R t x) = R := by
 rw [normSq, cornerParam_fst x a, cornerParam_snd x a, step_centeredSquare (abs_lt_neg' a), step_centeredSquare a];ring

lemma cornerParam_morseForm (a : |t| < R) : morseForm (cornerParam R t x) = t := by
 rw [morseForm, cornerParam_fst x a, cornerParam_snd x a, step_centeredSquare (abs_lt_neg' a), step_centeredSquare a];ring

lemma cornerParam_range (a : |t| < R) {z : Coords p q}
    (b : normSq z = R) (c : morseForm z = t) :
    z ∈ range (cornerParam R t) := by
 unfold normSq at b; unfold morseForm at c
 have d := step_centeredSquare (abs_lt_neg' a)
 have e := step_centeredSquare a
 have i := levelRadius_pos (abs_lt_neg' a)
 have j := levelRadius_pos a
 have p : levelRadius R (-t) = ‖z.1‖ :=
   (sq_eq_sq₀ i.le (norm_nonneg _)).mp (by linarith)
 have q : levelRadius R t = ‖z.2‖ :=
   (sq_eq_sq₀ j.le (norm_nonneg _)).mp (by linarith)
 exact ⟨(unitDir (norm_pos_iff.mp (p.symm ▸ i)),
      unitDir (norm_pos_iff.mp (q.symm ▸ j))),
      by simp [unitDir,cornerParam,p,q,norm_ne_zero_iff.mpr (norm_pos_iff.mp (p.symm ▸ i)),
          norm_ne_zero_iff.mpr (norm_pos_iff.mp (q.symm ▸ j))]⟩

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! A generic parametrization of the entering (or exiting) sheet. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {p q : ℕ} {R t : ℝ}

def normalRadius (R t : ℝ) := Real.sqrt ((R-t)/2)

def baseRadius (R t : ℝ) (z : Euclidean q) := Real.sqrt (t+((R-t)/2)*‖z‖^2)

def radialLevel (R t r : ℝ) := t + (R-t)*r^2

@[simp] lemma radialLevel_one : radialLevel R t 1 = R := by simp [radialLevel]

lemma normalRadius_pos (l : t < R) : 0 < normalRadius R t := Real.sqrt_pos.mpr (by linarith)

lemma normalRadius_centeredSquare (l : t < R) : normalRadius R t ^ 2 = (R-t)/2 :=
  Real.sq_sqrt (by linarith)

lemma out_pos (h : t ∈ Ioo 0 R) (z : Euclidean q) : 0 < baseRadius R t z :=
 Real.sqrt_pos.mpr (by
    have : 0 < R-t := sub_pos.mpr h.2
    have := h.1
    positivity)

lemma out_centeredSquare (h : t ∈ Ioo 0 R) (z : Euclidean q) :
    baseRadius R t z ^ 2 = t+((R-t)/2)*‖z‖^2 :=
  Real.sq_sqrt (by
    have : 0 < R-t := sub_pos.mpr h.2
    have := h.1
    positivity)

def levelChart (R t : ℝ) (y : AttachingModel p q) : Coords p q :=
 (baseRadius R t y.2 • y.1.val, normalRadius R t • y.2)

lemma levelChart_smoothAt (h : t ∈ Ioo 0 R) (y : AttachingModel p q) :
    SmoothAt (levelChart R t) y := by
 have := h.1
 have : 0 < R-t := sub_pos.mpr h.2
 unfold levelChart baseRadius; fun_prop (disch := positivity)

lemma levelChart_norm (h : t ∈ Ioo 0 R) (y : AttachingModel p q) :
   ‖(levelChart R t y).1‖ = baseRadius R t y.2 :=
 norm_ofPolar (q := (y.1, _)) (out_pos h y.2).le

lemma levelChart_norm' (h : t ∈ Ioo 0 R) (y : AttachingModel p q) :
   ‖(levelChart R t y).2‖ = normalRadius R t * ‖y.2‖ := by
 simp [levelChart, norm_smul, abs_of_pos (normalRadius_pos h.2)]

lemma levelChart_length (h : t ∈ Ioo 0 R) (y : AttachingModel p q) :
   normSq (levelChart R t y) = radialLevel R t ‖y.2‖ := by
 rw [normSq, levelChart_norm h, levelChart_norm' h, out_centeredSquare h, mul_pow,
     normalRadius_centeredSquare h.2]
 unfold radialLevel;ring

lemma levelChart_morseForm (h : t ∈ Ioo 0 R) (y : AttachingModel p q) :
   morseForm (levelChart R t y) = -t := by
 rw [morseForm, levelChart_norm h, levelChart_norm' h, out_centeredSquare h, mul_pow, normalRadius_centeredSquare h.2];ring

def levelCoords (R t : ℝ) [Nonempty (Sphere p)] (z : Coords p q) : AttachingModel p q :=
 (direction z.1, (normalRadius R t)⁻¹ • z.2)

lemma levelCoords_left_inv [Nonempty (Sphere p)] (h : t ∈ Ioo 0 R) (x : AttachingModel p q) :
    levelCoords R t (levelChart R t x) = x :=
  Prod.ext (direction_ofPolar (q := (x.1, _)) (out_pos h x.2))
     (inv_smul_smul₀ (normalRadius_pos h.2).ne' _)

lemma levelChart_injectiveImmersionOn (h : t ∈ Ioo 0 R) : InjectiveImmersionOn (levelChart R t)
   (univ : Set (AttachingModel p q)) := by
 refine ⟨fun x _ => ?_, fun x _ y _ n => ?_⟩
 · have : Nonempty (Sphere p) := ⟨x.1⟩
   have w : (levelChart R t x).1 ≠ 0 :=
      norm_pos_iff.mp ((levelChart_norm h x).symm ▸ out_pos h _)
   exact SmoothLeftInverseAt.immersionAt (g := levelCoords R t)
     ⟨levelChart_smoothAt h _, ((SmoothAt.fst _).compWith (SmoothAt.direction_smoothAt w)).mk (by fun_prop),
       .of_forall (levelCoords_left_inv h)⟩
 · have : Nonempty (Sphere p) := ⟨x.1⟩
   exact LeftInverse.injective (f := levelChart R t) (levelCoords_left_inv h) n

lemma levelChart_range (h : t ∈ Ioo 0 R) (z : Coords p q) :
    z ∈ range (levelChart R t) ↔ morseForm z = -t := by
 refine ⟨?_, fun e => ?_⟩
 · rintro ⟨_, rfl⟩; exact levelChart_morseForm h _
 unfold morseForm at e
 have w : z.1 ≠ 0 := by intro d; rw [d,norm_zero] at e;nlinarith [h.1,sq_nonneg ‖z.2‖]
 let y : AttachingModel p q := (unitDir w, (normalRadius R t)⁻¹ • z.2)
 have k : (levelChart R t y).2 = z.2 := smul_inv_smul₀ (normalRadius_pos h.2).ne' _
 have E := levelChart_morseForm h y
 unfold morseForm at E
 rw [levelChart_norm h, k] at E
 have n : baseRadius R t y.2 = ‖z.1‖ :=
    (sq_eq_sq₀ (out_pos h _).le (norm_nonneg _)).mp (by linarith)
 exact ⟨y, Prod.ext (by unfold levelChart; rw [n]; simp [y, unitDir, w]) k⟩

lemma levelChart_radialArc (h : t ∈ Ioo 0 R) (x : Sphere p) (y : Sphere q)
    (r : ℝ) (u : 0 ≤ r) :
    levelChart R t (radialArc x y r) = cornerParam (radialLevel R t r) (-t) (x, y) := by
 have e : baseRadius R t (radialArc x y r).2 = levelRadius (radialLevel R t r) (- -t) := by
    rw [baseRadius, radial_normal_norm _ _ u, levelRadius, radialLevel]; congr 1;ring
 have b : normalRadius R t * r = levelRadius (radialLevel R t r) (-t) := by
    rw [levelRadius, radialLevel, show (t + (R-t)*r^2+-t)/2 =
        ((R-t)/2)*r^2 by ring, Real.sqrt_mul (show 0 ≤ (R-t)/2 by linarith [h.2]),
        Real.sqrt_sq u]
    rfl
 exact Prod.ext (congr_arg (fun d => d • x.val) e)
       ((mul_smul _ _ _).symm.trans (congr_arg (fun d => d • y.val) b))

lemma mem_closedBall_castQ (h : t ∈ Ioo 0 R) (y : AttachingModel p q) :
   normSq (levelChart R t y) ≤ R ↔ ‖y.2‖ ≤ 1 := by
 rw [levelChart_length h, radialLevel]
 have : 0 < R-t := sub_pos.mpr h.2
 rw [add_comm, ← le_sub_iff_add_le]
 conv_lhs => rhs; rw [←mul_one (R-t)]
 rw [mul_le_mul_iff_right₀ this]
 exact sq_le_one_iff₀ (norm_nonneg _)

lemma mem_openBall_castQ (h : t ∈ Ioo 0 R) (y : AttachingModel p q) :
   normSq (levelChart R t y) < R ↔ ‖y.2‖ < 1 := by
 rw [levelChart_length h, radialLevel]
 have : 0 < R-t := sub_pos.mpr h.2
 rw [add_comm, ← lt_sub_iff_add_lt]
 conv_lhs => rhs; rw [←mul_one (R-t)]
 rw [mul_lt_mul_iff_right₀ this]
 simp

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
open scoped Levels

variable {p q : ℕ} {a R δ : ℝ}
 {g : Coords p q → X} {f : X → ℝ}

def outsideBlock (g : Coords p q → X) (R : ℝ) : Set X := (g '' openMorseBall p q R)ᶜ

lemma isClosed_outsideBlock (P : InjectiveRegularOn g (closedMorseBall p q R)) :
    IsClosed (outsideBlock g R) := by
 apply IsOpen.isClosed_compl
 have r : IsOpen (openMorseBall p q R) := isOpen_lt continuous_normSq continuous_const
 apply isOpen_iff_mem_nhds.mpr
 rintro _ ⟨z, b, rfl⟩
 exact (P.regularAt z (show z ∈ closedMorseBall p q R from (show normSq z <
         R from b).le)).image_mem_nhds (r.mem_nhds b)

variable [ProperMorseFunction f] [RegularLevel f a] [Nonempty (levelSet f a)]

lemma lower_attaching_chart (d : δ ∈ Ioo 0 R) (P : InjectiveRegularOn g (closedMorseBall p q R))
   (j : ∀ z ∈ closedMorseBall p q R, ∀ᶠ w in 𝓝 z, f (g w) = a ↔ morseForm w = -δ)
   (H : p + q = 5) :
   ∃ L : AttachingChart p q (levelSet f a), FramedAttachment (singleChart L) ∧
     closedExterior (singleChart L) = levelSlice (outsideBlock g R) f a ∧
     (∀ x : levelSet f a, x.val ∈ g '' closedMorseBall p q R ↔ x ∈
         range (restrictAttachingFace L)) ∧
     (∀ᶠ r : ℝ in 𝓝 1, ∀ x y,
       (L (radialArc x y r)).val = g (cornerParam (radialLevel R δ r) (-δ) (x,y))) := by
 let L := projectToSet (levelSet f a) ∘ g ∘ levelChart R δ (p := p) (q := q)
 have m : MapsTo (levelChart R δ) (attachingRegion p q) (closedMorseBall p q R) :=
    fun _ v => (mem_closedBall_castQ d _).mpr v
 have near (y) (w : y ∈ attachingRegion p q) :=
      ((levelChart_smoothAt d y).cont.eventually (j _ (m w)))
 have eq (y) (w : y ∈ attachingRegion p q) :
    Subtype.val ∘ L =ᶠ[𝓝 y] g ∘ levelChart R δ := (near y w).mono
      fun z h => projectToSet_of_mem (h.mpr (levelChart_morseForm d _))
 have T : FramedAttachment (singleChart L) := by
    refine single_framedAttachment (fun z w => ImmersionAt.regular_of_dim
        (immersionAt_subtype (levelSet_immersionAt _)
         ((((levelChart_injectiveImmersionOn d).immersionAt _ (mem_univ _)).compWith
         (P.regularAt _ (m w)).toImmersionAt).congr (eq z w))) ?_) ?_
    · have := localDim_attachingModel z
      rw [levelSet_hasDimension _]
      omega
    · intro x y h
      have e := (eq _ (toAttachingModel_attachingRegion x)).eq_of_nhds.symm.trans
          ((congr_arg Subtype.val h).trans (eq _ (toAttachingModel_attachingRegion y)).eq_of_nhds)
      exact (continuousInjection_toAttachingModel _ _).inj ((levelChart_injectiveImmersionOn d).inj
          (mem_univ _) (mem_univ _)
          (P.inj (m (toAttachingModel_attachingRegion x)) (m (toAttachingModel_attachingRegion y)) e))
 have u {x : levelSet f a} {z} (w : z ∈ closedMorseBall p q R) (e : g z = x.val) :
    ∃ y, levelChart R δ y = z ∧ ‖y.2‖ ≤ 1 ∧ L y = x := by
    obtain ⟨y, rfl⟩ := (levelChart_range d z).mpr ((j _ w).self_of_nhds.mp (e.symm ▸ x.prop))
    have w := (mem_closedBall_castQ d _).mp w
    exact ⟨y, rfl, w, Subtype.ext ((eq _ w).eq_of_nhds.trans e)⟩

 refine ⟨L, T, ?_, ?_, ?_⟩
 · ext x
   exact not_congr <| show (_ ↔ _) from by
     constructor
     · intro w
       obtain ⟨⟨⟩, z, h, rfl⟩ := mem_iUnion.mp w
       exact ⟨_, (mem_openBall_castQ d z).mpr h, (eq _ (show ‖_‖ < 1 from h).le).eq_of_nhds.symm⟩
     rintro ⟨z, h, e⟩
     obtain ⟨y, rfl, _, n⟩ :=
       u (show z ∈ closedMorseBall p q R from (show normSq z < R from h).le) e
     exact mem_iUnion.mpr ⟨(), y, (mem_openBall_castQ d y).mp h, n⟩
 · intro x
   constructor
   · rintro ⟨z, h, e⟩
     obtain ⟨y, _, v, rfl⟩ := u h e
     exact ⟨toAttachingFace _ v, rfl⟩
   rintro ⟨y, rfl⟩
   exact ⟨_, m (toAttachingModel_attachingRegion y),
       (eq _ (toAttachingModel_attachingRegion y)).eq_of_nhds.symm⟩
 let v (r : ℝ × MorseCorner p q) := radialArc r.2.1 r.2.2 r.1
 have t :=
   OAI.Topology.Compactness.eventually_forall_of_prod_nhds (isCompact_univ (X := MorseCorner p q))
     (y := (1 : ℝ))
   (q := fun r z => (L (v (r, z))).val = g (levelChart R δ (v (r, z)))) (by
     intro z _
     have c : ContinuousAt v (1,z) := by unfold v radialArc;fun_prop
     exact c.eventually (eq _ (radial_mem_attachingRegion _ _ (right_mem_Ioc.mpr zero_lt_one))))
 filter_upwards [lt_mem_nhds zero_lt_one, t] with r h i
 intro x y
 exact (i _ (mem_univ (x, y))).trans (congr_arg _ (levelChart_radialArc d _ _ r h.le))

lemma upper_attaching_chart (d : δ ∈ Ioo 0 R) (P : InjectiveRegularOn g (closedMorseBall p q R))
   (j : ∀ z ∈ closedMorseBall p q R, ∀ᶠ w in 𝓝 z, f (g w) = a ↔ morseForm w = δ)
   (H : p + q = 5) :
   ∃ L : AttachingChart q p (levelSet f a), FramedAttachment (singleChart L) ∧
     closedExterior (singleChart L) = levelSlice (outsideBlock g R) f a ∧
     (∀ x : levelSet f a, x.val ∈ g '' closedMorseBall p q R ↔ x ∈
         range (restrictAttachingFace L)) ∧
     (∀ᶠ r : ℝ in 𝓝 1, ∀ x y,
       (L (radialArc x y r)).val = g (cornerParam (radialLevel R δ r) δ (y,x))) := by
 let G : Coords q p → X := g ∘ Prod.swap
 have swap (p q) (z) : DifferentialTopology.RegularAt (Prod.swap : Coords q p → _) z :=
    SmoothInverseAt.regularAt (g := Prod.swap) ⟨⟨(SmoothAt.snd _).mk (SmoothAt.fst _),
       (SmoothAt.snd _).mk (SmoothAt.fst _), .rfl⟩, .rfl⟩
 have m (p q) : MapsTo Prod.swap (closedMorseBall q p R) (closedMorseBall p q R) :=
    fun z h => show normSq z.swap ≤ _ by rw [levelRadius_swap]; exact h
 have n (p q) : MapsTo Prod.swap (openMorseBall q p R) (openMorseBall p q R) :=
    fun z h => show normSq z.swap < _ by rw [levelRadius_swap]; exact h
 have p0 : InjectiveRegularOn G (closedMorseBall q p R) :=
    InjectiveRegularOn.compWith ⟨fun _ _ => swap _ _ _, Prod.swap_injective.injOn⟩ P (m _ _)
 obtain ⟨L, w, u, v, b⟩ := lower_attaching_chart (f := f) (a := a) d p0 (by
    intro z h
    filter_upwards [(swap _ _ z).smoothAt.cont.eventually (j _ (m _ _ h))] with z e
    exact e.trans (by rw [morseForm_swap]; rw [neg_eq_iff_eq_neg])) (add_comm p q ▸ H)
 have e : g '' closedMorseBall p q R = G '' closedMorseBall q p R :=
    subset_antisymm (by rintro _ ⟨z, t, rfl⟩; exact ⟨_, m _ _ t, rfl⟩)
        (by rintro _ ⟨z, t, rfl⟩; exact ⟨_, m _ _ t, rfl⟩)
 have e' : g '' openMorseBall p q R = G '' openMorseBall q p R :=
    subset_antisymm (by rintro _ ⟨z, t, rfl⟩; exact ⟨_, n _ _ t, rfl⟩)
        (by rintro _ ⟨z, t, rfl⟩; exact ⟨_, n _ _ t, rfl⟩)
 refine ⟨L, w, by unfold outsideBlock; rw [e']; exact u, by rw [e]; exact v, ?_⟩
 filter_upwards [b] with r t
 intro x y; simp only [t, G, comp_apply, cornerParam_swap, neg_neg]; rfl

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {p q : ℕ} {R δ : ℝ}

def criticalBand (p q) (R δ : ℝ) := {z : Coords p q | normSq z ≤ R ∧ |morseForm z| ≤ δ}

def bandBoundary (p q : ℕ) (R δ) :=
   {z : criticalBand p q R δ | normSq z.val = R ∨ |morseForm z.val| = δ}

lemma criticalBand_compact (p q R δ) : IsCompact (criticalBand p q R δ) :=
 (ball_compact p q R).inter_right (isClosed_le morseForm_cont.abs continuous_const)

lemma radialBody_bandBoundary (p q : ℕ) (h : δ ∈ Ioo 0 R) :
    RadialBody (bandBoundary p q R δ) := by
 let r (z : Coords p q) := Real.sqrt (max (normSq z/R) (|morseForm z|/δ))
 have a := h.1
 have b := h.1.trans h.2
 have : CompactSpace (criticalBand p q R δ) :=
   isCompact_iff_compactSpace.mp (criticalBand_compact _ _ _ _)
 refine RadialCoordinates.radialBody_of_homogeneous (s := r) (ContinuousInjection.subtype _)
     ((isClosed_eq (continuous_normSq.comp continuous_subtype_val) continuous_const).union
       (isClosed_eq (morseForm_cont.abs.comp continuous_subtype_val) continuous_const)) ?_ ?_ ?_ ?_
 · simp [r, Real.sqrt_le_iff, div_le_one a, div_le_one b, criticalBand]
 · intro y
   unfold r
   rw [Real.sqrt_eq_one, max_eq_iff]
   have l := (div_le_one b).mpr y.prop.1
   have s := (div_le_one a).mpr y.prop.2
   rw [bandBoundary, mem_ofPred, ← div_eq_one_iff_eq b.ne', ← div_eq_one_iff_eq a.ne']
   grind
 · intro v n
   have e := (sq_pos_of_pos (norm_pos_iff.mpr n)).trans_le (norm_sq_le_normSq v)
   unfold r; positivity
 · intro v t ht
   have e : normSq (t • v) = t^2 * normSq v := by simp [normSq,norm_smul,mul_pow,mul_add]
   have i : |morseForm (t • v)| = t^2 * |morseForm v| := by
      simp [morseForm, norm_smul, mul_pow, ←mul_sub, abs_mul]
   unfold r
   rw [e, i, mul_div_assoc, mul_div_assoc, ←mul_max_of_nonneg _ _ (sq_nonneg t),
       Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

variable {X : Type} [TopologicalSpace X] [SmoothRetract X] {c : ℝ}
 {g : Coords p q → X} {f : X → ℝ}

structure MorseBlock (f : X → ℝ) (g : Coords p q → X) (c R : ℝ) : Prop where
   pos : 0 < R
   regular : InjectiveRegularOn g (closedMorseBall p q R)
   morse_eq : ∀ z ∈ closedMorseBall p q R, f ∘ g =ᶠ[𝓝 z] fun w => c + morseForm w
   regular_outside : ∀ x ∈ initialSlice (outsideBlock g R) f c, SurjectiveDeriv f x
   dim : p + q = 5

namespace MorseBlock

lemma outside_iff {z : Coords p q} (a : MorseBlock f g c R) (w : normSq z ≤ R) :
     g z ∈ outsideBlock g R ↔ normSq z = R :=
 ⟨fun h => le_antisymm w (not_lt.mp fun l => h ⟨_, l, rfl⟩),
  fun e h => by
    obtain ⟨u, m, i⟩ := h
    obtain rfl := a.regular.inj (show u ∈ _ from (show normSq u < R from m).le) w i
    exact e.ge.not_gt m⟩

def blockMap (g : Coords p q → X) (R δ : ℝ) (v : criticalBand p q R δ) := g v.val

lemma mem_levelBand_iff {z : Coords p q} (a : MorseBlock f g c R) (w : normSq z ≤ R) :
    g z ∈ levelBand f (c-δ) (c+δ) ↔ z ∈ criticalBand p q R δ := by
 simp only [levelBand, criticalBand, mem_ofPred, w, true_and, abs_le]
 rw [show f (g z) = _ from (a.morse_eq z w).eq_of_nhds];constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith

lemma unitCircleSet_eq (a : MorseBlock f g c R) (s : 0 ≤ δ) :
    exteriorBoundary f (c-δ) (c+δ) (outsideBlock g R) (blockMap g R δ) = bandBoundary p q R δ := by
 ext y
 rw [bandBoundary, exteriorBoundary, mem_ofPred, mem_ofPred, blockMap, a.outside_iff y.prop.1,
     show f (g y.val) = _ from (a.morse_eq y.val y.prop.1).eq_of_nhds,
     add_right_inj, abs_eq s, sub_eq_add_neg, add_right_inj]
 tauto

lemma mem_attachment_iff (a : MorseBlock f g c R) (x : X) (m : x ∈ levelBand f (c-δ) (c+δ)) :
    x ∈ range (blockMap g R δ) ↔ x ∈ g '' closedMorseBall p q R := by
 constructor
 · rintro ⟨y, rfl⟩;exact ⟨_, y.prop.1, rfl⟩
 rintro ⟨y, q, rfl⟩
 exact ⟨⟨_, (a.mem_levelBand_iff q).mp m⟩, rfl⟩

end MorseBlock

end

end OAI.Geometry.DifferentialTopology.Surgery
