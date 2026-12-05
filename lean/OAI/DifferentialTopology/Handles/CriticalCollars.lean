module

public import OAI.DifferentialTopology.Handles.CriticalNeighborhood

/-! The attaching collars for a critical block. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {p q : ℕ} {R δ : ℝ}

def criticalBlock (p q) (R δ : ℝ) := {z : morseCoordinates p q | radiusSq z ≤ R ∧ |morseForm z| ≤ δ}
def blockBoundary (p q : ℕ) (R δ) :=
   {z : criticalBlock p q R δ | radiusSq z.val = R ∨ |morseForm z.val| = δ}

lemma criticalBlock_compact (p q R δ) : IsCompact (criticalBlock p q R δ) :=
 (round_compact p q R).inter_right (isClosed_le morseForm_cont.abs continuous_const)

lemma radialBody_blockBoundary (p q : ℕ) (h : δ ∈ Ioo 0 R) :
    CompactRadialBody (blockBoundary p q R δ) := by
 let r (z : morseCoordinates p q) := Real.sqrt (max (radiusSq z/R) (|morseForm z|/δ))
 have a := h.1
 have b := h.1.trans h.2
 have : CompactSpace (criticalBlock p q R δ) := isCompact_iff_compactSpace.mp (criticalBlock_compact _ _ _ _)
 refine RadialBody.transport_radialBody (s := r) (ContinuousInjection.subtype _)
     ((isClosed_eq (length_cont.comp continuous_subtype_val) continuous_const).union
       (isClosed_eq (morseForm_cont.abs.comp continuous_subtype_val) continuous_const)) ?_ ?_ ?_ ?_
 · simp [r, Real.sqrt_le_iff, div_le_one a, div_le_one b, criticalBlock]
 · intro y
   unfold r
   rw [Real.sqrt_eq_one, max_eq_iff]
   have l := (div_le_one b).mpr y.prop.1
   have s := (div_le_one a).mpr y.prop.2
   rw [blockBoundary, mem_ofPred,← div_eq_one_iff_eq b.ne', ← div_eq_one_iff_eq a.ne']
   grind
 · intro v n
   have e := (sq_pos_of_pos (norm_pos_iff.mpr n)).trans_le (qnorm v)
   unfold r; positivity
 · intro v t ht
   have e : radiusSq (t • v) = t^2 * radiusSq v := by simp [radiusSq, norm_smul, mul_pow, mul_add]
   have i : |morseForm (t • v)| = t^2 * |morseForm v| := by
      simp [morseForm, norm_smul, mul_pow,←mul_sub, abs_mul]
   unfold r
   rw [e, i, mul_div_assoc, mul_div_assoc,←mul_max_of_nonneg _ _ (sq_nonneg t),
       Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

variable {X : Type} [TopologicalSpace X] [SmoothRetract X] {c : ℝ}
 {g : morseCoordinates p q → X} {f : X → ℝ}

structure MorseBlock (f : X → ℝ) (g : morseCoordinates p q → X) (c R : ℝ) : Prop where
   radius_pos : 0 < R
   diffeoOn : DiffeoOn g (closedCoordinateBall p q R)
   localForm : ∀ z ∈ closedCoordinateBall p q R, f ∘ g =ᶠ[𝓝 z] fun w => c + morseForm w
   regularOutside : ∀ x ∈ restrictedLevel (chartExterior g R) f c, SurjectiveDifferential f x
   dimension : p + q = 5

namespace MorseBlock

lemma mem {z : morseCoordinates p q} (a : MorseBlock f g c R) (w : radiusSq z ≤ R) :
     g z ∈ chartExterior g R ↔ radiusSq z = R :=
 ⟨fun h => le_antisymm w (not_lt.mp fun l => h ⟨_, l, rfl⟩),
  fun e h => by
    obtain ⟨u, m, i⟩ := h
    obtain rfl := a.diffeoOn.injOn (show u ∈ _ from (show radiusSq u < R from m).le) w i
    exact e.ge.not_gt m⟩

def blockEmbedding (g : morseCoordinates p q → X) (R δ : ℝ) (v : criticalBlock p q R δ) := g v.val
lemma band {z : morseCoordinates p q} (a : MorseBlock f g c R) (w : radiusSq z ≤ R) :
    g z ∈ levelBand f (c-δ) (c+δ) ↔ z ∈ criticalBlock p q R δ := by
 simp only [levelBand, criticalBlock, mem_ofPred, w, true_and, abs_le]
 rw [show f (g z) = _ from (a.localForm z w).eq_of_nhds]; constructor <;> intro ⟨_, _⟩ <;> constructor <;> linarith

lemma rim_eq (a : MorseBlock f g c R) (s : 0 ≤ δ) :
    endpointOrExterior f (c-δ) (c+δ) (chartExterior g R) (blockEmbedding g R δ) = blockBoundary p q R δ := by
 ext y
 rw [blockBoundary, endpointOrExterior, mem_ofPred, mem_ofPred, blockEmbedding, a.mem y.prop.1,
     show f (g y.val) = _ from (a.localForm y.val y.prop.1).eq_of_nhds,
     add_right_inj, abs_eq s, sub_eq_add_neg, add_right_inj]
 tauto

lemma mem_blockImage_iff (a : MorseBlock f g c R) (x : X) (m : x ∈ levelBand f (c-δ) (c+δ)) :
    x ∈ range (blockEmbedding g R δ) ↔ x ∈ g '' closedCoordinateBall p q R := by
 constructor
 · rintro ⟨y, rfl⟩; exact ⟨_, y.prop.1, rfl⟩
 rintro ⟨y, q, rfl⟩
 exact ⟨⟨_, (a.band q).mp m⟩, rfl⟩

end MorseBlock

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
open scoped Levels

variable {p q : ℕ} {R c δ : ℝ}
 {g : morseCoordinates p q → X} {f : X → ℝ} [P : MorseData f]
 {I : Set ℝ} {u : ℝ × X → X}

namespace MorseBlock

def sideChart (g : morseCoordinates p q → X) (c δ : ℝ)
    (z : ℝ → cornerSphereProduct p q → morseCoordinates p q)
    (i : cornerSphereProduct p q × timeParameter) : X :=
   g (z (affineTime (c-δ) (c+δ) i.2 - c) i.1)

omit P in
lemma side_eq_intersection (a : MorseBlock f g c R)
    (d : δ ∈ Ioo 0 R) :
   range (sideChart g c δ (cornerParametrization R)) =
      chartExterior g R ∩ range (blockEmbedding g R δ) := by
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, rfl⟩
      let w := affineTime (c-δ) (c+δ) t - c
      have r := affineTime_mem (show c-δ ≤ c+δ by linarith [d.1]) t
      have i : |w| ≤ δ := by
         rw [abs_le]; unfold w; constructor <;> linarith [r.1, r.2]
      have L := cornerParametrization_length z (i.trans_lt d.2)
      exact ⟨(a.mem L.le).mpr L, ⟨⟨_, L.le,
        by rw [cornerParametrization_morseForm z (i.trans_lt d.2)]; exact i⟩, rfl⟩⟩
    · rintro ⟨n, y, rfl⟩
      have L := (a.mem y.prop.1).mp n
      have h := (abs_le.mp y.prop.2)
      obtain ⟨t, v⟩ := affineTime_onto (show c-δ < c+δ by linarith [d.1])
        (show c + morseForm y.val ∈ _ by constructor <;> linarith [h.1, h.2])
      obtain ⟨z, e⟩ := cornerParametrization_range (y.prop.2.trans_lt d.2) L rfl
      exact ⟨(z, t), congr_arg g (by rw [v, add_sub_cancel_left, e])⟩

theorem realize_surgery (a : MorseBlock f g c R) (d : δ ∈ Ioo 0 R)
   (lo : c-δ ∈ I) (hi : c+δ ∈ I)
   (t : LevelTrivialization f (chartExterior g R) u (c-δ) I)
   (tr : ∀ᶠ S in 𝓝 R, R ≤ S → ∀ w, |w| ≤ δ → ∀ z,
     u (c + w, g (cornerParametrization S (-δ) z)) = g (cornerParametrization S w z)) :
    SortedLevelTrace f (c-δ) (c+δ) := by
 intro hA hB xA xB l
 obtain ⟨L, h, k, s, e⟩ := lower_side_chart (f := f) (a := c-δ) d a.diffeoOn (fun z m => by
     filter_upwards [a.localForm z m] with w t
     rw [comp_apply] at t; rw [t, sub_eq_add_neg, add_right_inj])
      a.dimension
 obtain ⟨V, j, u', v, b⟩ := upper_side_chart (f := f) (a := c+δ) d a.diffeoOn (fun z m => by
     filter_upwards [a.localForm z m] with w t
     rw [comp_apply] at t; rw [t, add_right_inj])
      a.dimension
 have : CompactSpace (criticalBlock p q R δ) := isCompact_iff_compactSpace.mp (criticalBlock_compact p q R δ)

 apply critical_trace_is_surgery (d := blockEmbedding g R δ) a.dimension l t lo hi h j k u'
 · have F : Tendsto (radiusSqAt R δ) (𝓝 1) (𝓝 R) :=
       by simpa using (show ContinuousAt (radiusSqAt R δ) 1 by unfold radiusSqAt; fun_prop).tendsto
   filter_upwards [e, b, F.eventually tr] with r i g h n x y
   rw [i, g, h _ _]
   · simp [abs_of_pos d.1]
   · unfold radiusSqAt; nlinarith [mul_nonneg (show 0 ≤ R-δ by linarith [d.2]) (show 0 ≤ r^2-1 by nlinarith)]
 · have p := a.diffeoOn
   exact ⟨p.cont.comp_continuous continuous_subtype_val (fun x => x.prop.1),
     fun x y z => Subtype.ext (p.injOn x.prop.1 y.prop.1 z)⟩
 · exact fun v => (a.band v.prop.1).mpr v.prop
 · intro x m
   classical
   refine or_iff_not_imp_left.mpr fun h => ?_
   obtain ⟨y, k, e⟩ := (not_not.mp h)
   exact (a.mem_blockImage_iff _ m).mpr ⟨_, (show radiusSq y < R from k).le, e⟩
 · exact fun x => (a.mem_blockImage_iff _ (descent _ l.le x.prop)).trans (s _)
 · exact fun y => (a.mem_blockImage_iff _ (ascent _ l.le y.prop)).trans (v _)
 · rw [← a.side_eq_intersection d]
   congr 1
   funext x
   have eq : (singleAttachingMap L (attachingEdge x.1)).val = g (cornerParametrization R (-δ) x.1) := by
     simpa [singleAttachingMap, attachingEdge, attachingCoordinates, radialCoordinates] using e.self_of_nhds x.1.1 x.1.2
   have r := affineTime_mem l.le x.2
   have i : |affineTime (c-δ) (c+δ) x.2 - c| ≤ δ := by
      rw [abs_le]; constructor <;> linarith [r.1, r.2]
   simp only [movingBoundary, sideChart, eq]
   simpa using tr.self_of_nhds le_rfl _ i x.1
 · rw [a.rim_eq d.1.le]; exact radialBody_blockBoundary _ _ d

abbrev middleCorner (g : morseCoordinates p q → X) (R : ℝ) (x : cornerSphereProduct p q) :=
    g (cornerParametrization R 0 x)

theorem trivialize_exterior_band
    (a : MorseBlock f g c R)
    (h : ∀ x ∈ restrictedLevel (chartExterior g R) f c, TransverseFlow f u x)
    (j : ∀ x ∈ restrictedLevel (chartExterior g R) f c,
            ∀ᶠ z in 𝓝 (0,x), z.2 ∈ chartExterior g R ↔ u z ∈ chartExterior g R)
    (r : ∀ z : cornerSphereProduct p q, ∀ᶠ w : (ℝ × ℝ) × cornerSphereProduct p q in 𝓝 ((R,0),z),
        u (w.1.2, middleCorner g w.1.1 w.2) = g (cornerParametrization w.1.1 w.1.2 w.2) ∧
          (R ≤ w.1.1 → middleCorner g w.1.1 w.2 ∈ restrictedLevel (chartExterior g R) f c)) :
   ∀ᶠ δ in 𝓝 (0:ℝ), SortedLevelTrace f (c-δ) (c+δ) := by
 have : Nonempty X := ⟨g 0⟩
 have k := isClosed_chartExterior a.diffeoOn
 obtain ⟨I, s, t⟩ := exists_level_trivialization k h j
 have m := isCompact_univ.eventually_uniform_on_compact (y := (R, (0 : ℝ)))
     (q := fun v z =>
         u (v.2, middleCorner g v.1 z) = g (cornerParametrization v.1 v.2 z)
            ∧ (R ≤ v.1 → middleCorner g v.1 z ∈ restrictedLevel (chartExterior g R) f c))
     (fun z _ => r z)
 rw [nhds_prod_eq] at m
 obtain ⟨s', U, A, V, e⟩ := eventually_prod_iff.mp m
 obtain ⟨d, n, D⟩ := Metric.mem_nhds_iff.mp V
 have l : Tendsto (fun δ => c-δ) (𝓝 (0 : ℝ)) (𝓝 c) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_sub c
 have l' : Tendsto (c+·) (𝓝 (0 : ℝ)) (𝓝 c) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add c
 filter_upwards [l s, l' s, gt_mem_nhds a.radius_pos, gt_mem_nhds n] with δ i l R' d'
 by_cases m : 0 < δ
 swap
 · intro _ _ _ _ p
   linarith
 obtain ⟨w, F, L⟩ := t.change_base_level i
 refine a.realize_surgery ⟨m, R'⟩ i l F ?_
 filter_upwards [U] with S v n
 intro y b z
 have r {u} (q : |u| ≤ δ) := e v (D (show u ∈ _ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact q.trans_lt d')) z trivial
 have a := r (u := -δ) (by simp [abs_of_pos m])
 have Q := L (c+y) _ (a.2 n)
 simp only [shift, sub_sub_cancel_left, add_sub_cancel_left] at Q
 rw [← a.1,←(r b).1]; exact Q

end MorseBlock

end DifferentialTopology.Handles

end

end

end OAI
