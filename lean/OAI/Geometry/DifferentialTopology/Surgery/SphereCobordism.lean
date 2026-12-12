import OAI.Geometry.DifferentialTopology.Surgery.MorseHandles
import OAI.Geometry.DifferentialTopology.Surgery.NearbyLoops

/-!
Isolate the middle handles of an ordered trace. Use the critical bands of a stabilized Morse
function to construct the cobordism for sphere recognition.
-/

/-! Geometric handle reduction, leaving a middle pair. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [CompactSpace X]
 [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]

variable {p : CospanClass X Y}

lemma TraceExtendsLowSpheres.rev (h : TraceExtendsLowSpheres p) :
    TraceExtendsLowSpheres p.reverse :=
  fun _ m => (h _ m).rev

variable [Nonempty X] [Nonempty Y]

omit [Nonempty Y] in
lemma MiddleTraces.rev (h : MiddleTraces p) : MiddleTraces p.reverse := by
  obtain ⟨_, _, _, x, y, rfl⟩ := h
  exact ⟨_, _, _, y.rev (by decide), x.rev (by decide), rev_mul ..⟩

lemma reduce_to_middle_traces {A B C : CompactManifold}
    {a : CospanClass X A} {b : CospanClass A B} {c : CospanClass B C} {d : CospanClass C Y}
    (r : IndexTrace 1 a) (s : IndexTrace 2 b) (u : IndexTrace 3 c) (v : IndexTrace 4 d)
    (L : ExtendsSpheres X 1)
    (R : ExtendsSpheres Y 1)
    (x : HasDimension X 4) (y : HasDimension Y 4)
    (h : TraceExtendsLowSpheres ((a •• b •• c) •• d)) :
    MiddleTraces ((a •• b •• c) •• d) := by
  obtain ⟨_, _, i⟩ := r
  obtain ⟨M, p, q, e, f, t⟩ := middleTraces_of_one L x i s u
    (fun n m => v.relativeExtension (Nat.lt_add_one_of_le (m.2.trans (by decide : 2 ≤ 3)))) h
  rw [t] at h ⊢
  have j : IndexTrace 1 d.reverse := v.rev (by decide)
  have k := h.rev
  rw [rev_mul, rev_mul] at k
  obtain ⟨_, _, m⟩ := j
  simpa using (middleTraces_of_one R y m (f.rev (by decide)) (e.rev (by decide))
    (fun n _ => relativeExtension_graphClass n (.refl X)) (by simpa)).rev

lemma IndexOrdered.middleTraces
    (v : IndexOrdered p)
    (x : HasDimension X 4)
    (L : ExtendsSpheres X 1)
    (R : ExtendsSpheres Y 1)
    (h : TraceExtendsLowSpheres p) : MiddleTraces p := by
  have y := (show OrderedThrough 5 p from v).preserves_dimension le_rfl x
  obtain ⟨A, B, C, D, E, a, b, c, d, e, f, j, s, t, u, w, z, rfl⟩ := v.exists_factorization
  have i := h 1 (by decide)
  have g := cancel_index_zero j s
    ((t.extend le_rfl).mul ((u.extend (by decide)).mul ((w.extend (by decide)).mul (z.extend (by decide)))))
    i
  have l := i.rev
  simp only [rev_mul, cospanClass_assoc] at l
  have q : AllExtendFromLeft (d.reverse •• c.reverse •• b.reverse •• a.reverse) :=
    ((u.rev (by decide)).extend (by decide)).mul
      (((t.rev (by decide)).extend (by decide)).mul
        (((s.rev (by decide)).extend (by decide)).mul
          ((j.rev (by decide)).extend (by decide))))
  have vd : IndexTrace 4 (e••f) := by
    have j : IndexTrace 0 f.reverse := z.rev (by decide)
    simpa using (cancel_index_zero j (w.rev (by decide)) q l).rev (by decide)
  have k := reduce_to_middle_traces (A := B) (B := C) (C := D) g t u vd L R x y
    (by simpa [cospanClass_assoc] using h)
  simpa [cospanClass_assoc] using k

omit [Nonempty Y] in

/-- A five-dimensional trace presented by two- and three-handles from the middle level. -/
lemma MiddleTraces.exists_middle_traces
    (a : MiddleTraces p)
    (x : HasDimension X 4)
    (h : TraceExtendsLowSpheres p) :
    ∃ (M : CompactManifold), HasDimension M 4 ∧ ExtendsSpheres M 1 ∧ ExtendsSpheres M 2 ∧
      ∃ (I J : Type) (_ : Finite I) (_ : Finite J)
      (l : EquidimensionalMaps I 3 2 M) (r : EquidimensionalMaps J 3 2 M),
      ∃ f g, ∃ t : M → X, ∃ u : M → Y,
      ∃ c : FramedSurgery l f t, ∃ d : FramedSurgery r g u, p =
        c.trace.withCylinder.reverse •• d.trace.withCylinder := by
  obtain ⟨M, l, r, L, R, rfl⟩ := a
  have y := L.preserves_dimension (by decide) x
  have q := L.rev (by decide)
  have e :=
    (h 1 (by decide)).extends_middle (q.relativeExtension (by decide))
      (R.relativeExtension (by decide))
  have g :=
    (h 2 (by decide)).extends_middle (q.relativeExtension (by decide))
      (R.relativeExtension (by decide))
  refine ⟨M, y, e, g, ?_⟩
  obtain ⟨I, s, _, _, _, c, t⟩ := q
  obtain ⟨J, t', _, _, _, d, rfl⟩ := R
  exact ⟨I, J, s, t', _, _, _, _, _, _, c, d, by rw [← t, l.reverse_reverse]⟩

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

variable {p q : ℕ} {R c δ : ℝ}
 {g : Coords p q → X} {f : X → ℝ} [P : ProperMorseFunction f]
 {I : Set ℝ} {u : ℝ × X → X}

namespace MorseBlock

def collarChart (g : Coords p q → X) (c δ : ℝ) (z : ℝ → MorseCorner p q → Coords p q)
    (i : MorseCorner p q × Time) : X :=
   g (z (affineTime (c-δ) (c+δ) i.2 - c) i.1)

omit P in
lemma image_boundary (a : MorseBlock f g c R)
    (d : δ ∈ Ioo 0 R) :
   range (collarChart g c δ (cornerParam R)) =
      outsideBlock g R ∩ range (blockMap g R δ) := by
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, rfl⟩
      let w := affineTime (c-δ) (c+δ) t - c
      have r := affineTime_mem (show c-δ ≤ c+δ by linarith [d.1]) t
      have i : |w| ≤ δ := by
         rw [abs_le]; unfold w; constructor <;> linarith [r.1, r.2]
      have L := cornerParam_length z (i.trans_lt d.2)
      exact ⟨(a.outside_iff L.le).mpr L, ⟨⟨_, L.le,
        by rw [cornerParam_morseForm z (i.trans_lt d.2)]; exact i⟩,rfl⟩⟩
    · rintro ⟨n, y, rfl⟩
      have L := (a.outside_iff y.prop.1).mp n
      have h := (abs_le.mp y.prop.2)
      obtain ⟨t, v⟩ := affineTime_onto (show c-δ < c+δ by linarith [d.1])
        (show c + morseForm y.val ∈ _ by constructor <;> linarith [h.1, h.2])
      obtain ⟨z, e⟩ := cornerParam_range (y.prop.2.trans_lt d.2) L rfl
      exact ⟨(z, t), congr_arg g (by rw [v, add_sub_cancel_left, e])⟩

theorem ordered_trace (a : MorseBlock f g c R) (d : δ ∈ Ioo 0 R)
   (lo : c-δ ∈ I) (hi : c+δ ∈ I)
   (t : LevelTrivialization f (outsideBlock g R) u (c-δ) I)
   (tr : ∀ᶠ S in 𝓝 R, R ≤ S → ∀ w, |w| ≤ δ → ∀ z,
     u (c + w, g (cornerParam S (-δ) z)) = g (cornerParam S w z)) :
    HasOrderedTrace f (c-δ) (c+δ) := by
 intro hA hB xA xB l
 obtain ⟨L, h, k, s, e⟩ := lower_attaching_chart (f := f) (a := c-δ) d a.regular (fun z m => by
     filter_upwards [a.morse_eq z m] with w t
     rw [comp_apply] at t; rw [t, sub_eq_add_neg, add_right_inj])
      a.dim
 obtain ⟨V, j, u', v, b⟩ := upper_attaching_chart (f := f) (a := c+δ) d a.regular (fun z m => by
     filter_upwards [a.morse_eq z m] with w t
     rw [comp_apply] at t; rw [t, add_right_inj])
      a.dim
 have : CompactSpace (criticalBand p q R δ) :=
   isCompact_iff_compactSpace.mp (criticalBand_compact p q R δ)

 apply ordered_levelTrace (d := blockMap g R δ) a.dim l t lo hi h j k u'
 · have F : Tendsto (radialLevel R δ) (𝓝 1) (𝓝 R) :=
       by simpa using (show ContinuousAt (radialLevel R δ) 1 by unfold radialLevel; fun_prop).tendsto
   filter_upwards [e, b, F.eventually tr] with r i g h n x y
   rw [i, g, h _ _]
   · simp [abs_of_pos d.1]
   · unfold radialLevel; nlinarith [mul_nonneg (show 0 ≤ R-δ by linarith [d.2]) (show 0 ≤ r^2-1 by nlinarith)]
 · have p := a.regular
   exact ⟨p.cont.comp_continuous continuous_subtype_val (fun x => x.prop.1),
     fun x y z => Subtype.ext (p.inj x.prop.1 y.prop.1 z)⟩
 · exact fun v => (a.mem_levelBand_iff v.prop.1).mpr v.prop
 · intro x m
   classical
   refine or_iff_not_imp_left.mpr fun h => ?_
   obtain ⟨y, k, e⟩ := (not_not.mp h)
   exact (a.mem_attachment_iff _ m).mpr ⟨_, (show normSq y < R from k).le, e⟩
 · exact fun x => (a.mem_attachment_iff _ (lower_subset_levelBand _ l.le x.prop)).trans (s _)
 · exact fun y => (a.mem_attachment_iff _ (upper_subset_levelBand _ l.le y.prop)).trans (v _)
 · rw [← a.image_boundary d]
   congr 1
   funext x
   have eq : (restrictAttachingFace L (edge x.1)).val = g (cornerParam R (-δ) x.1) := by
     simpa [restrictAttachingFace, edge, boundaryInclusion, toAttachingModel, radialArc] using e.self_of_nhds x.1.1
       x.1.2
   have r := affineTime_mem l.le x.2
   have i : |affineTime (c-δ) (c+δ) x.2 - c| ≤ δ := by
      rw [abs_le]; constructor <;> linarith [r.1, r.2]
   simp only [levelCollar, collarChart, eq]
   simpa using tr.self_of_nhds le_rfl _ i x.1
 · rw [a.unitCircleSet_eq d.1.le]; exact radialBody_bandBoundary _ _ d

abbrev middleCorner (g : Coords p q → X) (R : ℝ) (x : MorseCorner p q) := g (cornerParam R 0 x)

theorem eventually_ordered_trace
    (a : MorseBlock f g c R)
    (h : ∀ x ∈ initialSlice (outsideBlock g R) f c, LevelShiftAt f u x)
    (j : ∀ x ∈ initialSlice (outsideBlock g R) f c,
            ∀ᶠ z in 𝓝 (0, x), z.2 ∈ outsideBlock g R ↔ u z ∈ outsideBlock g R)
    (r : ∀ z : MorseCorner p q, ∀ᶠ w : (ℝ × ℝ) × MorseCorner p q in 𝓝 ((R, 0), z),
        u (w.1.2, middleCorner g w.1.1 w.2) = g (cornerParam w.1.1 w.1.2 w.2) ∧
          (R ≤ w.1.1 → middleCorner g w.1.1 w.2 ∈ initialSlice (outsideBlock g R) f c)) :
   ∀ᶠ δ in 𝓝 (0 : ℝ), HasOrderedTrace f (c-δ) (c+δ) := by
 have : Nonempty X := ⟨g 0⟩
 have k := isClosed_outsideBlock a.regular
 obtain ⟨I, s, t⟩ := exists_levelTrivialization k h j
 have m :=
   OAI.Topology.Compactness.eventually_forall_of_prod_nhds isCompact_univ (y := (R, (0 : ℝ)))
     (q := fun v z =>
         u (v.2, middleCorner g v.1 z) = g (cornerParam v.1 v.2 z)
           ∧ (R ≤ v.1 → middleCorner g v.1 z ∈ initialSlice (outsideBlock g R) f c))
     (fun z _ => r z)
 rw [nhds_prod_eq] at m
 obtain ⟨s', U, A, V, e⟩ := eventually_prod_iff.mp m
 obtain ⟨d, n, D⟩ := Metric.mem_nhds_iff.mp V
 have l : Tendsto (fun δ => c-δ) (𝓝 (0 : ℝ)) (𝓝 c) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_sub c
 have l' : Tendsto (c+·) (𝓝 (0 : ℝ)) (𝓝 c) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add c
 filter_upwards [l s, l' s, gt_mem_nhds a.pos, gt_mem_nhds n] with δ i l R' d'
 by_cases m : 0 < δ
 swap
 · intro _ _ _ _ p
   linarith
 obtain ⟨w, F, L⟩ := t.exists_motion i
 refine a.ordered_trace ⟨m, R'⟩ i l F ?_
 filter_upwards [U] with S v n
 intro y b z
 have r {u} (q : |u| ≤ δ) := e v (D (show u ∈ _ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact q.trans_lt d')) z trivial
 have a := r (u := -δ) (by simp [abs_of_pos m])
 have Q := L (c+y) _ (a.2 n)
 simp only [shift, sub_sub_cancel_left, add_sub_cancel_left] at Q
 rw [← a.1, ←(r b).1]; exact Q

end MorseBlock

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]
variable {p q : ℕ} {t R c : ℝ} {z : Coords p q}

def setRadius (t : ℝ) (z : Euclidean p) := (t / ‖z‖) • z

def shiftMorseLevel (w : ℝ × Coords p q) : Coords p q :=
   (setRadius (levelRadius (normSq w.2) (-(w.1+morseForm w.2))) w.2.1,
    setRadius (levelRadius (normSq w.2) (w.1+morseForm w.2)) w.2.2)

lemma levelRadius_at (z : Coords p q) :
    levelRadius (normSq z) (-morseForm z) = ‖z.1‖ ∧
    levelRadius (normSq z) (morseForm z) = ‖z.2‖ :=
 ⟨by unfold levelRadius normSq morseForm; rw [show _ / (2:ℝ) = ‖z.1‖^2 by ring,
       Real.sqrt_sq (norm_nonneg _)],
  by unfold levelRadius normSq morseForm; rw [show _ / (2:ℝ) = ‖z.2‖^2 by ring,
       Real.sqrt_sq (norm_nonneg _)]⟩

lemma setRadius_norm (z : Euclidean p) : setRadius ‖z‖ z = z := by
 by_cases h : z = 0
 · simp [setRadius, h]
 simp [setRadius, norm_ne_zero_iff.mpr h]

lemma shiftMorseLevel_start (x : Coords p q) : shiftMorseLevel (0, x) = x := by
 simp [shiftMorseLevel, (levelRadius_at x).1, (levelRadius_at x).2, setRadius_norm]

lemma shiftMorseLevel_smoothAt (h : |morseForm z| < normSq z) : SmoothAt shiftMorseLevel (0,z) := by
 have n := (levelRadius_at z).1 ▸ levelRadius_pos (abs_lt_neg' h)
 have m := (levelRadius_at z).2 ▸ levelRadius_pos h
 have k := abs_lt.mp h
 unfold shiftMorseLevel levelRadius setRadius
 have y := norm_pos_iff.mp n
 have w := norm_pos_iff.mp m
 fun_prop (disch := first | positivity |dsimp ; linarith)

lemma norm_setRadius {z : Euclidean p} (p : 0 ≤ t) (n : 0 < ‖z‖) : ‖setRadius t z‖ = t := by
 simp [setRadius, norm_smul, abs_of_nonneg, n.ne', p]

lemma shiftMorseLevel_near (h : |morseForm z| < normSq z) :
    ∀ᶠ w in 𝓝 (0, z), normSq (shiftMorseLevel w) = normSq w.2 ∧ morseForm (shiftMorseLevel w) =
      w.1+morseForm w.2 := by
 have C := isOpen_lt
    (((continuous_fst (Y := Coords p q)).add (morseForm_cont.comp continuous_snd)).abs)
    (continuous_normSq.comp continuous_snd)
 have D := isOpen_lt (morseForm_cont (p := p) (q := q)).abs continuous_normSq
 filter_upwards [C.eventually_mem (show ((0:ℝ),z) ∈ _ from show |0+morseForm z| < normSq z by simpa using h),
     continuousAt_snd.eventually (D.eventually_mem h)] with w k t
 have n := levelRadius_pos (abs_lt_neg' t)
 have m := levelRadius_pos t
 change |morseForm w.2| < normSq w.2 at t
 change |w.1 + morseForm w.2| < normSq w.2 at k
 rw [(levelRadius_at w.2).1] at n
 rw [(levelRadius_at w.2).2] at m
 rw [normSq, morseForm, shiftMorseLevel, norm_setRadius (levelRadius_pos k).le m,
     norm_setRadius (levelRadius_pos (abs_lt_neg' k)).le n,
     step_centeredSquare k, step_centeredSquare (abs_lt_neg' k)]
 constructor <;> ring

lemma setRadius_smul {r : ℝ} (x : Sphere p) (h : 0 < t) :
   setRadius r (t • x.val) = r • x.val := by
 rw [setRadius, smul_smul, show ‖t • x.val‖ = t from norm_ofPolar (q := (x, t)) h.le,
    div_mul_cancel₀ _ h.ne']

lemma shiftMorseLevel_cornerParam (e : |(0:ℝ)| < R) (x : MorseCorner p q) :
   shiftMorseLevel (t, cornerParam R 0 x) = cornerParam R t x := by
 rw [shiftMorseLevel, cornerParam_length x e, cornerParam_morseForm x e, add_zero, cornerParam,
     setRadius_smul _ (levelRadius_pos (abs_lt_neg' e)), setRadius_smul _ (levelRadius_pos e), cornerParam]

variable {g : Coords p q → X} {f : X → ℝ}
namespace MorseBlock

lemma eventually_exterior_iff (a : MorseBlock f g c R) {x} (h : x ∈ closedMorseBall p q R) :
   ∀ᶠ y in 𝓝 x, g y ∈ outsideBlock g R ↔ R ≤ normSq y := by
 obtain ⟨U, o, d, Q⟩ := a.regular.exists_open_extension (ball_compact _ _ _)
 filter_upwards [o.eventually_mem (d h)] with y m
 exact ⟨fun n => not_lt.mp (fun e => n ⟨_, e, rfl⟩), fun e t => by
   obtain ⟨w, b, p⟩ := t
   have i := Q.inj (d (show w ∈ _ from (show normSq w < R from b).le)) m p
   subst y; exact e.not_gt b⟩

abbrev middleBoundary (g : Coords p q → X) (R : ℝ) :=
    g '' {z | normSq z = R ∧ morseForm z = 0}

lemma middleBoundary_sub (a : MorseBlock f g c R) :
   middleBoundary g R ⊆ initialSlice (outsideBlock g R) f c := by
 rintro _ ⟨z, ⟨p, q⟩, rfl⟩
 exact ⟨(a.outside_iff p.le).mpr p, (a.morse_eq _ p.le).eq_of_nhds.trans (by simp [q])⟩

lemma middleBoundary_compact (a : MorseBlock f g c R) : IsCompact (middleBoundary g R) :=
   have sub : {z : Coords p q | normSq z = R ∧ morseForm z = 0} ⊆ closedMorseBall p q R :=
     fun _ m => m.1.le
   ((ball_compact p q R).of_isClosed_subset
      ((isClosed_eq continuous_normSq continuous_const).inter
        (isClosed_eq morseForm_cont continuous_const)) sub).image_of_continuousOn (a.regular.cont.mono sub)

lemma exterior_near (a : MorseBlock f g c R) {x : X} (w : x ∈ initialSlice (outsideBlock g R) f c)
    (m : x ∉ middleBoundary g R) :
    ∀ᶠ y in 𝓝 x, y ∈ outsideBlock g R := by
 have h : x ∉ g '' closedMorseBall p q R := by
    rintro ⟨z, r, rfl⟩
    refine m ⟨z, ⟨(a.outside_iff r).mp w.1, ?_⟩, rfl⟩
    simpa using (a.morse_eq _ r).eq_of_nhds.symm.trans (show f (g z) = c from w.2)
 filter_upwards [((ball_compact p q R).image_of_continuousOn
    a.regular.cont).isClosed.compl_mem_nhds h] with y n
 rintro ⟨z, r, rfl⟩
 exact n ⟨_, (show normSq z < R from r).le, rfl⟩

def shiftChart (g : Coords p q → X) (r : X → Coords p q) (z : ℝ × X) :=
  g (shiftMorseLevel (z.1, r z.2))

lemma on_middleBoundary (a : MorseBlock f g c R) {r : X → Coords p q}
   (b : ∀ x ∈ closedMorseBall p q R, SmoothInverseAt g r x) (x) (i : x ∈ middleBoundary g R) :
   LevelShiftAt f (shiftChart g r) x ∧ ∀ᶠ z in 𝓝 (0, x),
       z.2 ∈ outsideBlock g R ↔ shiftChart g r z ∈ outsideBlock g R := by
 obtain ⟨y, ⟨p, q⟩, rfl⟩ := i
 have j := b _ p.le
 have d : |morseForm y| < normSq y := by simpa [q,p] using a.pos
 let m (z : ℝ × X) := (z.1, r z.2)
 have m0 : m (0, g y) = (0, y) := Prod.ext rfl j.left_apply
 have n : SmoothAt m (0, g y) :=
   (.fst _ : SmoothAt _ _).mk ((SmoothAt.snd _).compWith j.smooth_inverse)
 have t : Tendsto m (𝓝 (0, g y)) (𝓝 (0, y)) := m0 ▸ n.cont.tendsto
 have u : Tendsto (fun z => shiftMorseLevel (m z)) (𝓝 (0, g y)) (𝓝 y) :=
    (show Tendsto shiftMorseLevel (𝓝 (0, y)) (𝓝 y) by simpa [shiftMorseLevel_start] using (shiftMorseLevel_smoothAt d).cont.tendsto).comp t

 refine ⟨⟨(n.compWith (g := shiftMorseLevel) (by rw [m0];exact shiftMorseLevel_smoothAt d)).compWith
          (g:=g) (by rw [comp_apply,m0,shiftMorseLevel_start]; exact j.smoothAt),?_,?_⟩,?_⟩
 · simpa [shiftChart, shiftMorseLevel_start, Function.comp_def] using j.right
 · filter_upwards [u.eventually (a.morse_eq _ p.le),
       (continuousAt_snd.tendsto.comp t).eventually (a.morse_eq _ p.le),
       continuousAt_snd.eventually j.right, t.eventually (shiftMorseLevel_near d)]
       with z e h r B
   change f (g (m z).2) = _ at h
   change g (m z).2 = z.2 at r
   rw [r] at h
   exact e.trans (by rw [h, B.2]; change c+(z.1+_) = z.1 + (c + morseForm (m z).2) ; ring)
 · filter_upwards [u.eventually (a.eventually_exterior_iff p.le),
       (continuousAt_snd.tendsto.comp t).eventually (a.eventually_exterior_iff p.le),
       continuousAt_snd.eventually j.right, t.eventually (shiftMorseLevel_near d)]
       with z e h r B
   change g (m z).2 ∈ _ ↔ R ≤ normSq (m z).2 at h
   change g (m z).2 = z.2 at r
   rw [r] at h
   rw [B.1] at e
   exact h.trans e.symm

theorem eventually_elementaryTrace [P : ProperMorseFunction f] (a : MorseBlock f g c R) :
   ∀ᶠ δ in 𝓝 (0 : ℝ), HasOrderedTrace f (c-δ) (c+δ) := by
 obtain ⟨r, j⟩ := a.regular.toInjectiveImmersionOn.smoothLeftInverseAt (ball_compact p q R)
 have b (x) (m : x ∈ closedMorseBall p q R) :=
    (j x m).partner ((a.regular.regularAt _ m).dim_eq)
 obtain ⟨u, h, e⟩ :=
   levelShiftAt_ext P.morse.smoothAt (initialSlice_compact (isClosed_outsideBlock a.regular) c)
     a.regular_outside a.middleBoundary_compact a.middleBoundary_sub (v := shiftChart g r)
     (fun x m => (a.on_middleBoundary b x m).1)
 apply a.eventually_ordered_trace h
 · intro x m
   by_cases w : x ∈ middleBoundary g R
   · filter_upwards [e _ w, (a.on_middleBoundary b _ w).2] with z v d
     rw [v, d]
   have i := a.exterior_near m w
   filter_upwards [continuousAt_snd.eventually i,
      (h _ m).smoothAt.cont.eventually (show _ by rw [(h _ m).initial.eq_of_nhds]; exact i)] with z v d
      using iff_of_true v d
 intro z
 let x := cornerParam R 0 z
 have H : |(0:ℝ)| < R := by rw [abs_zero]; exact a.pos
 have L : normSq x = R := cornerParam_length _ H
 have i := b _ L.le
 let A (w : (ℝ × ℝ) × MorseCorner p q) := cornerParam w.1.1 0 w.2
 have t : Tendsto A (𝓝 ((R, 0), z)) (𝓝 x) :=
    cornerParam_cont.continuousAt.tendsto.comp ((continuousAt_fst.fst).prodMk
         (continuousAt_const.prodMk continuousAt_snd))
 filter_upwards [t.eventually (i.left.and ((a.morse_eq _ L.le).and
         (a.eventually_exterior_iff L.le))),
    ((continuousAt_fst.snd.tendsto.prodMk_nhds (i.smoothAt.cont.tendsto.comp t)).eventually
       (e _ ⟨x, ⟨L, cornerParam_morseForm _ H⟩, rfl⟩)),
    continuousAt_fst.fst.eventually (lt_mem_nhds H)] with w n eq d
 have n0 : r (g (A w)) = A w := n.1
 refine ⟨eq.trans ?_, fun B => ⟨?_, ?_⟩⟩
 · change g (shiftMorseLevel (_, r (g (A w)))) = _
   rw [n0];exact congr_arg _ (shiftMorseLevel_cornerParam d _)
 · exact n.2.2.mpr (B.trans_eq (cornerParam_length w.2 d).symm)
 · exact n.2.1.trans (by unfold A; rw [cornerParam_morseForm _ d, add_zero])

end MorseBlock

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

variable {a b : ℝ} {f : X → ℝ}

section
variable [p : ProperMorseFunction f]

lemma hasOrderedTrace_critical {x} (v : CriticalAt f x) :
 ∀ᶠ δ in 𝓝 (0 : ℝ), HasOrderedTrace f (f x-δ) (f x+δ) := by
 obtain ⟨i, j, g, h, b, e⟩ := p.morse.chart v
 have m : InjectiveRegularOn g {0} :=
   ⟨fun y t => (show y = 0 from t).symm ▸ h, injOn_singleton g _⟩
 obtain ⟨U, o, n, w⟩ := m.exists_open_extension isCompact_singleton
 obtain ⟨R, r, k⟩ := ball_small
   (((o.eventually_mem (n (mem_singleton _))).and (eventually_eventuallyEq_nhds.mpr e)))
 apply MorseBlock.eventually_elementaryTrace (g := g) (R := R)
 refine ⟨r, w.mono (fun _ m => (k m).1), fun _ m => (k m).2,
    fun y n => surjectiveDeriv_of_not_critical fun z => ?_, ?_⟩
 · obtain rfl := p.morse.distinct_values v z n.2.symm
   exact n.1 ⟨0, show normSq _ < R by simpa [normSq], b⟩
 · simpa [localDim_split, localDim_low] using (h.dim_eq.trans (p.dim _))

theorem levelTrace_indexOrdered [RegularLevel f a] [RegularLevel f b] (l : a < b)
    (v : ∀ s ∈ Icc a b, Nonempty (levelSet f s)) : IndexOrdered (levelTrace f l.le) := by
 apply sorted_levelTrace l v (fun _ _ => hasOrderedTrace_regular)
 intro c _
 by_cases i : ∃ x, CriticalAt f x ∧ f x = c
 · obtain ⟨x, w, rfl⟩ := i; exact hasOrderedTrace_critical w
 have t : Tendsto (fun d => (c-d, c+d)) (𝓝 (0 : ℝ)) (𝓝 (c, c)) := by
    simpa using (show ContinuousAt (fun d => (c-d, c+d)) (0 : ℝ) by fun_prop).tendsto
 exact t.eventually (hasOrderedTrace_regular (f := f)
     fun x e => surjectiveDeriv_of_not_critical fun w => i ⟨x, w, e⟩)

end

variable [CompactSpace X] {g : Euclidean 4 → X}

lemma SphereLevelData.regular_levels (h : SphereLevelData f a b g) :
  ProperMorseFunction (stabilize f) ∧ RegularLevel (stabilize f) a ∧ RegularLevel (stabilize f) b :=
  ⟨⟨h.morse.stabilize, CompactSublevels.stabilize h.morse,
    fun z => by rw [localDim_split,h.dim _,localDim_low,finrank_self]⟩,⟨h.regular_lower⟩,⟨h.regular_upper⟩⟩

omit [CompactSpace X] in
lemma SphereLevelData.levels_nonempty (h : SphereLevelData f a b g) :
    ∀ s ∈ Icc a b, Nonempty (levelSet (stabilize f) s) := by
 intro s n
 obtain ⟨t⟩ := h.lower_level_homeomorph_sphere
 obtain ⟨z⟩ := (sphere_ne (by decide)).map t.symm
 exact ⟨⟨(z.val.1, Real.sqrt (s - f z.val.1)), by
   have q : f z.val.1 ≤ a := le_trans
       (le_add_of_nonneg_right (sq_nonneg z.val.2)) (le_of_eq z.prop)
   change f _ + _ = _
   rw [Real.sq_sqrt (sub_nonneg.mpr (q.trans n.1)), add_sub_cancel]⟩⟩

omit [CompactSpace X] in
theorem SphereLevelData.indexOrdered [ProperMorseFunction (stabilize f)]
    [RegularLevel (stabilize f) a] [RegularLevel (stabilize f) b]
    (h : SphereLevelData f a b g) :
 IndexOrdered (levelTrace (stabilize f) h.lt.le) :=
 levelTrace_indexOrdered h.lt h.levels_nonempty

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

lemma immersionAt_edge {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
     [FiniteDimensional ℝ E] (x : UnitSphere E) :
   ImmersionAt Subtype.val x := by
 let : Nonempty (UnitSphere E) := ⟨x⟩
 apply SmoothLeftInverseAt.immersionAt (g := direction)
 exact ⟨SmoothAt.sphere_val _, SmoothAt.direction_smoothAt x.coe_ne_zero,
     .of_eq (funext fun y => Subtype.ext (by
   simp))⟩

lemma levelSet_isDiffeomorphism {f : X → ℝ} {a : ℝ}
   [ProperMorseFunction f] [RegularLevel f a] {g : Euclidean 5 → X}
     (s : InjectiveRegularOn g (sphere 0 1))
   (e : levelSet f a = g '' sphere 0 1) :
   ∃ k : Sphere 5 → levelSet f a, IsDiffeomorphism k := by
 let k (x : Sphere 5) : levelSet f a := ⟨_, e.symm ▸ mem_image_of_mem g x.prop⟩
 have B : Bijective k :=
    ⟨fun x y d => Subtype.ext (s.inj x.prop y.prop (congr_arg Subtype.val d)),
     fun y => by obtain ⟨x,q,w⟩ := (Set.ext_iff.mp e y.val).mp y.prop; exact ⟨⟨x,q⟩,Subtype.ext w⟩⟩
 refine ⟨k, fun x => ?_, B⟩
 apply ImmersionAt.regular_of_dim _ (by rw [levelSet_hasDimension _, hasDimension_sphere _ _])
 apply immersionAt_subtype (levelSet_immersionAt _)
 change ImmersionAt (g ∘ Subtype.val) x
 exact (immersionAt_edge x).compWith (s.regularAt x.val x.prop).toImmersionAt

structure ParametrizedSphereLevel (f : X → ℝ) (a : ℝ) : Prop where
 exists_param : ∃ g : Euclidean 5 → X, InjectiveRegularOn g (sphere 0 1) ∧ levelSet f a = g '' sphere 0 1

lemma SphereLevelData.choose_sphere_level [CompactSpace X] {f : X → ℝ} {a b : ℝ} {c}
    (h : SphereLevelData f a b c) : ∃ a', SphereLevelData f a' b c ∧ ParametrizedSphereLevel
      (stabilize f) a' := by
 have : Nonempty X := ⟨c 0⟩
 obtain ⟨y, -, m⟩ := isCompact_univ.exists_isMinOn univ_nonempty h.morse.cont.continuousOn
 have dv (x : X × ℝ) : stabilize f (y, 0) ≤ stabilize f x := by
    have i : f y ≤ f x.1 := m (mem_univ _)
    change f y + (0 : ℝ)^2 ≤ f _ + _
    linarith [sq_nonneg x.2]
 obtain ⟨x⟩ := h.levels_nonempty a ⟨le_rfl, h.lt.le⟩
 obtain ⟨s, l, p, o, g, r, -, -, u, d, e⟩ :=
   exists_sublevelChart_in_nhds (h.regular_levels.1.dim _) h.morse.stabilize
    h.regular_levels.1.compact_sublevel dv (lt_of_le_of_lt (dv x.val) (x.prop.symm ▸ h.lt)) univ_mem
 exact ⟨s, {h with lt := p, regular_lower := o, sublevel_chart := ⟨g, r⟩}, ⟨u, d, r.level_eq.trans (EqOn.image_eq e.symm)⟩⟩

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
variable [CompactSpace X] {a b : ℝ} {f : X → ℝ} {g : Euclidean 4 → X}

section
variable [ProperMorseFunction (stabilize f)] [RegularLevel (stabilize f) b]

lemma SphereLevelData.upper_level_simplyConnected (h : SphereLevelData f a b g)
    (d : ExtendsSpheres X 2) :
    ExtendsSpheres (levelSet (stabilize f) b) 2 := by
 let T := Surgery.sublevelSet f b
 let Z := levelSet (stabilize f) b
 have v := pushout_graphs h.morse.cont b
 have : CompactSpace ↥T :=
   isCompact_iff_compactSpace.mp (compactSublevels_of_compact h.morse.cont b)
 let i (z : Z) : T := ⟨z.val.1, show f z.val.1 ≤ b from
    le_trans (le_add_of_nonneg_right (sq_nonneg z.val.2)) z.prop.le⟩
 have j : Continuous i := by unfold i;fun_prop

 have e : KillsNearbyLoops univ (range (upperGraph f b)) :=
   KillsNearbyLoops.of_simplyConnected v.left_inj.continuous j (fun _ => rfl)
    (h.extends_sublevel (by decide) d)
 have u :=
   KillsNearbyLoops.of_simplyConnected v.right_inj.continuous j (fun _ => rfl)
     (h.extends_sublevel (by decide) d)

 have w : range (upperGraph f b) ∩ range (Surgery.lowerGraph f b) =
      range (upperGraph f b ∘ levelToSublevel f b) := by
   ext z
   constructor
   · rintro ⟨⟨p, rfl⟩, ⟨q, t⟩⟩
     obtain ⟨_, rfl, -⟩ := (v.intersection _ _).mp t.symm
     exact mem_range_self (f := upperGraph f b ∘ levelToSublevel f b) _
   rintro ⟨x, rfl⟩
   exact ⟨mem_range_self _, ⟨_, ((v.intersection _ (levelToSublevel f b x)).mpr ⟨x, rfl,
           rfl⟩).symm⟩⟩

 obtain ⟨k⟩ := h.boundary_homeomorph_sphere
 have : Nonempty (levelSet f b) := (sphere_ne (by decide)).map k.symm
 have : PreconnectedSpace ↥(levelSet f b) :=
   preconnectedSpace_iff_univ.mpr (((fill_sphere (by decide)).homeomorph
         k.symm).isPathConnected.isConnected.2)
 have p := e.union (isCompact_range v.left_inj.continuous) (isCompact_range v.right_inj.continuous)
    (by rw [w];exact isPreconnected_range (v.left_inj.continuous.comp (continuous_subtype_val.subtype_mk _))) u
 have e' : range (upperGraph f b) ∪ range (Surgery.lowerGraph f b) = univ :=
   eq_univ_of_forall v.cover
 rw [e'] at p
 exact p.simplyConnected

end

structure SphereCobordism {Y Z : Type} [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
   [TopologicalSpace Z] [SmoothRetract Z] [CompactSpace Z] (p : CospanClass Y Z) : Prop where
 source_diffeo : ∃ h : Sphere 5 → Y, IsDiffeomorphism h
 source_dim : HasDimension Y 4
 target_dim : HasDimension Z 4
 target_connected : ExtendsSpheres Z 1
 target_simple : ExtendsSpheres Z 2
 trace_extends : ExtendsSpheresInTrace 3 p
 decomposition :
  ∃ (M : CompactManifold), HasDimension M 4 ∧ ExtendsSpheres M 1 ∧ ExtendsSpheres M 2 ∧
      ∃ (I J : Type) (_ : Finite I) (_ : Finite J)
      (l : EquidimensionalMaps I 3 2 M) (r : EquidimensionalMaps J 3 2 M),
      ∃ f g, ∃ t : M → Y, ∃ u : M → Z,
      ∃ c : FramedSurgery l f t, ∃ d : FramedSurgery r g u, p = c.trace.withCylinder.reverse •• d.trace.withCylinder

/-- Reduction to middle-index handles. -/
def SphereRecognition :=
 ∀ {Y Z : Type} [TopologicalSpace Y] [SmoothRetract Y] [CompactSpace Y]
         [TopologicalSpace Z] [SmoothRetract Z] [CompactSpace Z] [Nonempty Z]
         {p : CospanClass Y Z}, SphereCobordism p → Nonempty (Z ≃ₜ Sphere 5)

theorem SphereLevelData.sphereCobordism
   [ProperMorseFunction (stabilize f)] [RegularLevel (stabilize f) a] [RegularLevel (stabilize f) b]
   (s : ParametrizedSphereLevel (stabilize f) a)
   (w : ExtendsThroughDimTwo X) (h : SphereLevelData f a b g) :
    SphereCobordism (levelTrace (stabilize f) h.lt.le) := by
 obtain ⟨d, m, n⟩ := s.exists_param
 obtain ⟨u, t⟩ := levelSet_isDiffeomorphism m n
 let : Nonempty (levelSet (stabilize f) b) := h.upper_nonempty
 let : Nonempty (levelSet (stabilize f) a) := (sphere_ne (by decide)).map u
 have j {n} (m : n < 4) (k : ExtendsSpheres X n) :
     ExtendsSpheresInTrace n (levelTrace (stabilize f) h.lt.le) :=
     ExtendsSpheresInTrace.mk _ _ (h.extends_band m k)
 have p : TraceExtendsLowSpheres (levelTrace (stabilize f) h.lt.le) := fun n i => by
   obtain rfl|rfl : n=1 ∨ n=2 := by have i' : 1≤n ∧ n≤2 := i; omega
   · exact j (by decide) w.1
   · exact j (by decide) w.2.1
 exact ⟨⟨u, t⟩, levelSet_hasDimension, levelSet_hasDimension, h.upper_connected w.1,
     h.upper_level_simplyConnected w.2.1,
    j (by decide) w.2.2,
    (h.indexOrdered.middleTraces levelSet_hasDimension ((fill_sphere (by decide)).homeomorph t.homeomorph)
       (h.upper_connected w.1) p).exists_middle_traces levelSet_hasDimension p⟩

def HasSphereCobordism (f : X → ℝ) (a b : ℝ) (g : Euclidean 4 → X) :=
 ∃ (_ : ProperMorseFunction (stabilize f)) (_ : RegularLevel (stabilize f) a)
   (_ : RegularLevel (stabilize f) b)
     (h : SphereLevelData f a b g), SphereCobordism (levelTrace (stabilize f) h.lt.le)

theorem SphereLevelData.exists_sphereCobordism (h : SphereLevelData f a b g)
    (w : ExtendsThroughDimTwo X) :
    ∃ a, HasSphereCobordism f a b g :=
   let ⟨a', i, e⟩ := h.choose_sphere_level
   let ⟨u, v, z⟩ := i.regular_levels
   ⟨a', u, v, z, i, i.sphereCobordism e w⟩

end

end OAI.Geometry.DifferentialTopology.Surgery
