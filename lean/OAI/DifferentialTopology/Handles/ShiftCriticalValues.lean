module

public import OAI.DifferentialTopology.Handles.SublevelCaps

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

def quadraticLift (f : X → ℝ) (w : X × ℝ) := f w.1 + w.2 ^ 2

variable {x : X} {f : X → ℝ} {s : ℝ}

lemma HasMorseChart.liftChart (c : HasMorseChart f x) : HasMorseChart (quadraticLift f)
    (x, 0) := by
 obtain ⟨p, q, v, h, e, t⟩ := c
 let a : OrthogonalSplit (euclidean (q+1)) (euclidean q) ℝ := splitOfDim (by simp)
 let L := ((ContinuousLinearEquiv.refl ℝ (euclidean p)).prodCongr a.equiv).trans
    (ContinuousLinearEquiv.prodAssoc ℝ (euclidean p) (euclidean q) ℝ).symm
 refine ⟨p, q+1, (Prod.map v id) ∘ L, (LocalDiffeoAt.lin L _).join (by rw [map_zero]; exact h.prodMap (InverseGerms.identity _).localDiffeoAt), by simp; exact Prod.ext e rfl,?_⟩
 have w := t.comp_tendsto (show Tendsto (Prod.fst ∘ L) (𝓝 (0 : euclidean p × euclidean (q+1))) (𝓝 0) by
     simpa using (continuous_fst.comp L.continuous).tendsto 0)
 filter_upwards [w] with z i
 change f (v (L z).1) + (a.equiv z.2).2 ^ 2 = f x + (0 : ℝ)^2 + _
 exact Eq.trans (congrArg (· + (a.equiv z.2).2 ^ 2)
      (show f (v (L z).1) = f x + (‖(a.equiv z.2).1‖^2 - ‖z.1‖^2) from i))
       (by rw [←a.normSq]; simp; ring)

lemma MorsePresentation.quadraticLift_smoothAt (a : MorsePresentation f) (z : X × ℝ) : SmoothAt
    (quadraticLift f) z := by
 have := a.smoothAt z.1
 unfold quadraticLift
 fun_prop

lemma criticalPoint_quadraticLift {z} (a : MorsePresentation f) (d : CriticalPoint (quadraticLift f) z) :
    CriticalPoint f z.1 ∧ z.2 = 0 := by
 rcases z with ⟨x, t⟩
 have := a.smoothAt x
 have c := DFunLike.congr_fun (show differential (quadraticLift f) (x, t) = 0 from d) (0, 1)
 unfold quadraticLift at c; simp [pow_two, differentialProc, tangentProjection_eq_id] at c
 refine ⟨ContinuousLinearMap.ext fun v => ?_, by linarith⟩
 have h := DFunLike.congr_fun (show differential (quadraticLift f) (x, t) = 0 from d) (v, 0)
 unfold quadraticLift at h; simp [pow_two, differentialProc, tangentProjection_eq_id, this.differential_project v] at h
 simpa [this.differential_project v] using h

lemma MorsePresentation.quadraticLift (a : MorsePresentation f) : MorsePresentation
    (quadraticLift f) := by
 have b (z : X × ℝ) (d : CriticalPoint (Handles.quadraticLift f) z) : CriticalPoint f z.1 ∧ z.2 = 0 := criticalPoint_quadraticLift a d
 refine ⟨a.quadraticLift_smoothAt,?_,?_, (a.finiteCriticalSet.image fun x => (x, (0 : ℝ))).subset ?_⟩
 · intro z c
   rw [←Prod.eta z, (b z c).2]
   exact (a.hasMorseChart (b z c).1).liftChart
 · intro x p y q d
   refine Prod.ext (a.distinctCriticalValues (b x p).1 (b y q).1 ?_) ((b x p).2.trans (b y q).2.symm)
   simpa [Handles.quadraticLift, (b x p).2, (b y q).2] using d
 · intro z d
   exact ⟨z.1, (b z d).1, Prod.ext rfl (b z d).2.symm⟩

lemma quadraticLift_regularValue (a : MorsePresentation f) (b : RegularValue f s) : RegularValue
    (quadraticLift f) s := by
    intro z e
    apply regular
    intro d
    exact (b z.1 (by simpa [quadraticLift, (criticalPoint_quadraticLift a d).2] using e)).not_critical_of_submersion (criticalPoint_quadraticLift a d).1

lemma OpenSublevelChart.quadraticLift [CompactSpace X] (a : MorsePresentation f) :
    OpenSublevelChart (quadraticLift f) := by
 intro s
 obtain ⟨t, d⟩ := (isCompact_range a.cont).bddBelow
 let r := |s - t| + 1
 exact (isCompact_univ.prod (isCompact_Icc (a := -r) (b := r))).of_isClosed_subset
   (isClosed_le a.quadraticLift.cont continuous_const)
   (by
     intro z m
     have b : t ≤ f z.1 := d (mem_range_self _)
     have h : f z.1 + z.2^2 ≤ s := m
     have n := le_abs_self (s-t)
     exact ⟨mem_univ _, show -r ≤ z.2 ∧ z.2 ≤ r from by dsimp [r]; constructor <;> nlinarith⟩)

structure PuncturedSublevel (f : X → ℝ) (a b : ℝ) (c : euclidean 4 → X) : Prop where
 dimension : HasDimension X 4
 morsePresentation : MorsePresentation f
 lt : a < b
 lowerRegular : RegularValue (quadraticLift f) a
 upperRegular : RegularValue (quadraticLift f) b
 upperCap : SublevelChart (-f) (-b) c
 lowerChart : ∃ d : euclidean 5 → X × ℝ, SublevelChart (quadraticLift f) a d

theorem exists_punctured_sublevel [CompactSpace X] [Nontrivial X] (h : HasDimension X 4)
   (p : IsPreconnected (univ : Set X)) {K : Set X} (k : K ∈ 𝓝 x) :
    ∃ f a b c, PuncturedSublevel f a b c ∧ c 0 = x ∧ range c ⊆ K := by
 obtain ⟨f, g, s⟩ := exists_morse_maximum p x
 obtain ⟨y,-, m⟩ := isCompact_univ.exists_isMinOn univ_nonempty g.cont.continuousOn
 have q : f y < f x := by
   obtain ⟨z, d⟩ := exists_ne y
   by_contra! e
   exact d (g.bottom (fun _ => m (mem_univ _)) ((s _).trans e))
 obtain ⟨j, _, h', r, c, l, t, s⟩ := exists_sublevel_chart_at (h x) g.neg (exists_sublevel_chart g.neg.cont)
    (fun u => show (-f) x ≤ (-f) u from neg_le_neg (s _)) (neg_lt_neg q) k

 have w (u : X × ℝ) : quadraticLift f (y, 0) ≤ quadraticLift f u := by
    have i : f y ≤ f u.1 := m (mem_univ _)
    unfold quadraticLift
    change f y + (0 : ℝ)^2 ≤ _
    linarith [sq_nonneg u.2]
 have u : quadraticLift f (y, 0) < -j := by unfold quadraticLift; change f y + (0 : ℝ)^2 < _; linarith
 obtain ⟨a, _, r', l', d, h'', _⟩ := exists_sublevel_chart_at
    (show localDim (y, (0 : ℝ)) = 5 by rw [localDim_split, localDim_eq_finrank, h, finrank_self]) g.quadraticLift
    (OpenSublevelChart.quadraticLift g) w u univ_mem
 exact ⟨_, a,-j, c, ⟨h, g, r', l', quadraticLift_regularValue g (neg_regularValue g (by simpa)), by simpa, ⟨d, h''⟩⟩, t, s⟩

end DifferentialTopology.Handles

end

end

end OAI
