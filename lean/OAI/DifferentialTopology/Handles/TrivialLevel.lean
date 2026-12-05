module

public import OAI.DifferentialTopology.Handles.RegularBands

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

variable {f : X → ℝ} {E : Set X} {I : Set ℝ} {u v : ℝ × X → X} {a b c d : ℝ}

def affineTime (a b : ℝ) (t : timeParameter) := a + t.val * (b - a)

@[simp] lemma affineTime_left (a b) : affineTime a b 0 = a := by simp [affineTime]
@[simp] lemma affineTime_right (a b) : affineTime a b 1 = b := by simp [affineTime]

lemma affineTime_cont (a b) : Continuous (affineTime a b) := by unfold affineTime; fun_prop
lemma affineTime_inj (l : a < b) : Injective (affineTime a b) := fun _ _ e =>
  Subtype.ext ((mul_right_cancel₀ (sub_ne_zero.mpr l.ne') (add_left_cancel e)))

lemma affineTime_mem (l : a ≤ b) (t : timeParameter) : affineTime a b t ∈ Icc a b := by
 have h : 0 ≤ t.val ∧ t.val ≤ 1 := t.prop
 constructor <;> unfold affineTime <;> nlinarith

lemma affineTime_onto (l : a < b) {r} (h : r ∈ Icc a b) : r ∈ range (affineTime a b) :=
 have m : (r-a)/(b-a) ∈ unitInterval :=
    ⟨div_nonneg (by linarith [h.1]) (by linarith),
     (div_le_one (by linarith)).mpr (by linarith [h.2])⟩
 ⟨⟨_, m⟩, show a+_/_*_ = _ from by rw [div_mul_cancel₀ _ (sub_ne_zero.mpr l.ne')]; abel⟩

-- Z represents a compact subset of the lower level.
theorem LevelTrivialization.exists_level_trivialization {Z : Type} [TopologicalSpace Z]
    {d : Z → levelSet f a}
   (p : ContinuousInjection d) (q : range d = levelRestriction E f a)
   (h : LevelTrivialization f E u a I) (l : a < b) (i : a ∈ I) (j : b ∈ I) :
   ∃ e : Z × timeParameter → levelBand f a b, ContinuousInjection e ∧
      range e = (Subtype.val : levelBand f a b → X) ⁻¹' E ∧
      ∀ z t, (e (z, t)).val = u (affineTime a b t, (d z).val) := by
 have m (t) := h.connectedTimes.out i j (affineTime_mem l.le t)
 have r (z) : (d z).val ∈ restrictedLevel E f a :=
    ⟨show d z ∈ levelRestriction E f a by rw [← q]; exact mem_range_self _, (d z).prop⟩
 have s z t := (h.bijOn (m t)).mapsTo (r z)
 have b1 z t : f (u (affineTime a b t, _)) = _ := (s z t).2
 let e (x : Z × timeParameter) : levelBand f a b :=
  ⟨u (_, (d x.1).val),
   (show f (u (affineTime a b x.2, _)) ∈ _ by rw [b1]; exact affineTime_mem l.le _)⟩
 refine ⟨e, ⟨?_,?_⟩, subset_antisymm ?_ ?_, fun _ _ => rfl⟩
 · refine IsEmbedding.subtypeVal.continuous_iff.mpr (continuous_iff_continuousAt.mpr fun x =>
       ContinuousAt.comp (f := fun w : Z × timeParameter => (affineTime a b w.2, (d w.1).val))
          (h.smoothAt _ (m x.2) _ (r x.1)).continuousAt ?_)
   have := affineTime_cont a b; have := p.continuous; fun_prop
 · rintro ⟨x, t⟩ ⟨y, t'⟩ n
   have eq : u (_, _) = _ := congr_arg Subtype.val n
   simp only [e] at eq
   have g := congr_arg f eq
   rw [b1, b1] at g
   obtain rfl := affineTime_inj l g
   exact Prod.ext (p.injective (Subtype.ext ((h.bijOn (m t)).injOn (r x) (r y) eq))) rfl
 · rintro _ ⟨x, rfl⟩; exact (s _ _).1
 · intro x k
   obtain ⟨t, w⟩ := affineTime_onto l (show f x.val ∈ _ from x.prop)
   obtain ⟨y, m, n⟩ := (h.bijOn (m t)).surjOn (show x.val ∈ _ from ⟨k, w.symm⟩)
   obtain ⟨z, o⟩ := q.symm.subset (show (⟨y, m.2⟩ : levelSet f a) ∈ levelRestriction E f a from m.1)
   exact ⟨(z, t), Subtype.ext ((congr_arg _ (congr_arg Subtype.val o)).trans n)⟩

variable [p : MorseData f]

lemma LevelTrivialization.sorted_trace (h : LevelTrivialization f univ u a I) (i : a ∈ I)
    (j : b ∈ I) : SortedLevelTrace f a b := by
 intro ha hb na nb l
 have s : IsDiffeomorphism (levelEndpoint f u a b) :=
   ⟨fun x => (h.end_diffeoOn j).localDiffeoAt x trivial, bijOn_univ.mp (h.end_bij j)⟩
 let w := s.toHomeomorph
 have g : (homeomorphTrace w).withCylinder = levelTrace f l.le := by
    obtain ⟨r, k, m, e⟩ := h.exists_level_trivialization (ContinuousInjection.identity ↥(levelSet f a))
       (by rw [range_id]; rfl) l i j
    obtain ⟨d, t⟩ := k.exists_homeomorph (range_eq_univ.symm.mpr m)
    unfold Trace.withCylinder cylinderTrace levelTrace
    rw [homeomorphTrace_right]
    refine trace_iff.mpr ⟨d, fun x => ?_, fun y => ?_⟩
    · exact Subtype.ext (by rw [show d _ = _ from congrFun t _, cylinderSlice, e, affineTime_left]
                            exact h.initial (show (id x).val ∈ _ from ⟨trivial, x.prop⟩))
    · have c : y.val = u (b, (w.symm y).val) :=
       (congr_arg Subtype.val (w.apply_symm_apply y).symm).trans
       (h.end_eq j (show w.symm y ∈ _ from trivial))
      exact Subtype.ext (by rw [show d _ = _ from congrFun t _, comp_apply, cylinderSlice, e, affineTime_right]
                            exact c.symm)

 rw [← g]
 exact (SurgeryBatch.of_diffeomorphism (show IsDiffeomorphism ⇑w from s) 1).sorted (by decide) levelSet_height

theorem sorted_near_regular_level (q : RegularValue f c) :
   ∀ᶠ z in 𝓝 (c,c), SortedLevelTrace f z.1 z.2 := by
 obtain ⟨v, a⟩ := exists_transverse_flow p.morsePresentation.smoothAt (levelSet_compact f c) q
 obtain ⟨I, n, h⟩ := exists_level_trivialization isClosed_univ
      (f := f) (c := c) (v := v)
      (fun _ m => a _ m.2) (fun _ _ => .of_forall fun _ => Iff.rfl)
 filter_upwards [continuousAt_fst.eventually n, continuousAt_snd.eventually n] with z l r
 by_cases j : Nonempty X
 · obtain ⟨_, g, _⟩ := h.change_base_level l
   exact g.sorted_trace l r
 intro _ _ na
 exact (j (na.map Subtype.val)).elim

end DifferentialTopology.Handles

end

end

end OAI
