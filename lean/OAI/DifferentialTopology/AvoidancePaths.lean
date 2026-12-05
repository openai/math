module

public import OAI.DifferentialTopology.MovingPoints

/-! Smooth paths avoiding a set of small dimension. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]

variable {K L : Set X} {U R : Set Y} {t m n : ℕ} {f g : X → Y}

lemma avoid_position (k : IsCompact K) (l : IsCompact L)
    (c:ContinuousOn f K)(w:∀x∈L,SmoothAt g x)(q:EqOn g f (L∩K))
    (h : CountablyParametrized t R) (dx : HasDimension X n) (dy : HasDimension Y m) (v : n+t<m) :
    ∃ᶠa in compactOpenNhds K f,
       (∀ x ∈ K, SmoothAt a x) ∧ FixedFirstJet a g L ∧ ∀ x ∈ K, x ∉ L → a x ∉ R := by
 obtain ⟨A, u, p⟩ := h
 exact (generalPosition_position k l u c w q).mono fun _ z =>
    ⟨z.2.smoothAt, z.1, fun x i j => z.2.off p i j (by rw[dx, dy]; exact v)⟩

lemma frequently_smooth_avoiding (k : IsCompact K) (c : ContinuousOn f K)
    (h : CountablyParametrized t R) (dx : HasDimension X n) (dy : HasDimension Y m) (v : n+t<m) :
    ∃ᶠa in compactOpenNhds K f,
       (∀ x ∈ K, SmoothAt a x) ∧ MapsTo a K Rᶜ :=
 (avoid_position (g := f) k isCompact_empty c (by simp) (fun _ _ => rfl) h dx dy v).mono
   fun _ z => ⟨z.1, fun _ n => z.2.2 _ n (notMem_empty _)⟩

lemma exists_smooth_path_avoiding (h : CountablyParametrized t R) (dy : HasDimension Y m) (v : 1+t<m)
    (o : IsOpen U)
    {f : ℝ → Y} (c : ContinuousOn f timeInterval) (j : MapsTo f timeInterval U)
    (q : f 0 ∉ R) (r : f 1 ∉ R) :
    ∃ᶠa in compactOpenNhds timeInterval f, (∀x∈timeInterval,SmoothAt a x) ∧
         a 0 = f 0 ∧ a 1 = f 1 ∧ MapsTo a timeInterval (U\R) := by
 obtain ⟨g, c0, c1⟩ := glue_germs (f := fun _ : ℝ => f 0) (g := fun _ => f 1)
       (isCompact_singleton (x := (0 : ℝ))) (isCompact_singleton (x := 1))
         (by rintro _ ⟨rfl, m⟩; simp at m)
 simp only[nhdsSet_singleton] at c0 c1
 let K := ({0, 1} : Set ℝ)
 have b :∀ x ∈ K, SmoothAt g x := by
    rintro _ (rfl|m)
    · exact (SmoothAt.const _ _).congrOfEqOnNhd c0
    obtain rfl := mem_singleton_iff.mp m; exact (SmoothAt.const _ _).congrOfEqOnNhd c1
 have k : IsCompact timeInterval := isCompact_Icc
 have d : EqOn g f (K ∩ timeInterval) := by
   intro x m
   rcases show x = 0 ∨ x = 1 from m.1 with rfl|rfl
   exacts [c0.eq_of_nhds, c1.eq_of_nhds]
 refine ((avoid_position k (isCompact_singleton.insert _) c b d h height_real dy v).and_eventually
         (compactOpenNhds_open k Subset.rfl o j)).mono ?_
 rintro a ⟨⟨p, e, z⟩, l⟩
 have u : a 0 = f 0 := (e.eqOn (.inl rfl)).trans c0.eq_of_nhds
 have w : a 1 = f 1 := (e.eqOn (.inr rfl)).trans c1.eq_of_nhds
 refine ⟨p, u, w, fun x m => ⟨l m,?_⟩⟩
 by_cases i : x ∈ K
 · rcases show x = 0 ∨ x = 1 from i with rfl|rfl
   · rwa [u]
   · rwa [w]
 exact z x m i

lemma CountablyParametrized.cut (h : CountablyParametrized t R) (dy : HasDimension Y m) (v : 1+t<m)
    (o : IsOpen U)
    {x y : Y} (c : JoinedIn U x y) (q : x ∉ R) (r : y ∉ R) :
    JoinedIn (U\R) x y := by
 let d := c.somePath
 have w : MapsTo d.extend timeInterval U := by
   intro x _
   obtain ⟨z, j⟩ := d.extend_range ▸ (mem_range_self (f :=⇑d.extend) x)
   exact j ▸ c.somePath_mem z
 obtain ⟨a, b, l, j, i⟩ := (exists_smooth_path_avoiding h dy v o d.extend.continuous.continuousOn w
      (by rwa[d.extend_zero]) (by rwa[d.extend_one])).exists
 have u : IsPathConnected timeInterval :=
    (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).isPathConnected ⟨_, zero_mem_timeInterval⟩
 rw [←d.extend_zero,←l,←d.extend_one,←j]
 exact ((u.joinedIn 0 zero_mem_timeInterval 1 one_mem_timeInterval).map (fun x m => (b x m).continuousAt.continuousWithinAt)).mono
       (image_subset_iff.mpr i)

lemma CountablyParametrized.point (h : CountablyParametrized t R) (dy : HasDimension Y m) (v : t<m)
    (o : IsOpen U) (d : U.Nonempty) :
    (U\R).Nonempty := by
 obtain ⟨x, l⟩ := d
 have k := isCompact_singleton (x := (0 : Fin 0 → ℝ))
 have z : HasDimension (Fin 0 → ℝ) 0 := fun x => (localDim_eq_finrank _).trans (finrank_zero_iff.mpr inferInstance)
 obtain ⟨a, d, u⟩ := ((frequently_smooth_avoiding (f := fun _ : Fin 0 → ℝ => x) k continuousOn_const h z dy (by omega)).and_eventually
       (compactOpenNhds_open k Subset.rfl o (fun _ _ => l))).exists
 exact ⟨_, u rfl, d.2 rfl⟩

lemma CountablyParametrized.isPathConnected_complement (h : CountablyParametrized t R)
    (dy : HasDimension Y m) (v : 1+t<m)
    (o : IsOpen U) (d : IsConnected U) : IsPathConnected (U\R) :=
 isPathConnected_iff.mpr
   ⟨h.point dy (by omega) o d.nonempty, fun _ q _ r =>
     h.cut dy v o ((o.isConnected_iff_isPathConnected.mp d).joinedIn _ q.1 _ r.1) q.2 r.2⟩

end DifferentialTopology

end

end

end OAI
