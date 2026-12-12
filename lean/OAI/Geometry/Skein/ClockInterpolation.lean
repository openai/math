import OAI.Geometry.ExoticSphere.SlotChart

/-!
Smooth interpolation between two height reparametrizations gives a supported ambient isotopy
comparing their germs on a compact set.
-/

namespace OAI.Geometry.Skein.ClockInterpolation

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Skein SeparatingCut
open ExoticSphere.ParallelCore Retiming
open Manifold.SupportedIsotopy.RealLine (IncreasingDiffeomorph)
open Function Set Filter Manifold.PartialDiffeomorph _root_.Manifold
open ExoticSphere.SlotChart.Framing
noncomputable section

local notation "α" => Real.smoothTransition

variable (p q : SupportedClock)

def interpolate (u : ℝ) (t : ℝ) := (1-u)*p.clock t + u*q.clock t

private lemma deriv_pos {u} (h : 0 ≤ u) (v : u ≤ 1) (t : ℝ) : 0 < deriv (interpolate p q u) t := by
 rw [show deriv (interpolate p q u) t = _ from (((p.clock.hasDerivAt _).const_mul (1-u)).add ((q.clock.hasDerivAt _).const_mul u)).deriv]; rcases v.eq_or_lt with r|r
 · subst u; simp; exact q.clock.deriv_pos t
 exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr r) (p.clock.deriv_pos t))
   (mul_nonneg h (q.clock.deriv_pos t).le)

private theorem eq_id_outside_interval (u : ℝ) :
    ∃ L U : ℝ, Icc L U ⊆ collarInterval ∧ ∀ x ∉ Icc L U, interpolate p q u x = x := by
 obtain ⟨L, U, h, v⟩ := p.inside; obtain ⟨l, s, i, w⟩ := q.inside
 have c (x : ℝ) (r : x∉Icc L U) (t : x∉Icc l s) : interpolate p q u x=x := by rw [interpolate,v x r,w x t]; ring
 rcases le_or_gt L U with g|g; swap
 · refine ⟨_, _, i, fun x a => c x ?_ a⟩; rw [Icc_eq_empty_of_lt g]; simp
 rcases le_or_gt l s with k|k; swap
 · refine ⟨_, _, h, fun x a => c x a ?_⟩; rw [Icc_eq_empty_of_lt k]; simp
 refine ⟨min L l, max U s, ?_, fun x a => c x (mt (fun j => Icc_subset_Icc (min_le_left ..)
         (le_max_left ..) j) a) (mt (fun j => Icc_subset_Icc (min_le_right ..) (le_max_right ..) j)
       a)⟩
 exact fun x t => ⟨lt_of_lt_of_le (lt_min (h (left_mem_Icc.mpr g)).1 (i (left_mem_Icc.mpr k)).1)
     t.1, lt_of_le_of_lt t.2 (max_lt (h (right_mem_Icc.mpr g)).2 (i (right_mem_Icc.mpr k)).2)⟩

private lemma exists_program (t : ℝ) :
    ∃ w : SupportedClock, ∀ x, w.clock x = interpolate p q (α t) x := by
 have e : ContDiff ℝ ∞ (interpolate p q (α t)) :=
   (contDiff_const.mul p.clock.smooth).add (contDiff_const.mul q.clock.smooth)
 obtain ⟨L, U, h, v⟩ := eq_id_outside_interval p q (α t)
 have d : Surjective (interpolate p q (α t)) :=
   IncreasingDiffeomorph.surjective_of_tails (l := IncreasingDiffeomorph.identity)
     (u := IncreasingDiffeomorph.identity) (L := L-1) (U := U+1) e.continuous
     (fun x t => v x (fun h => by linarith [h.1])) (fun x t => v x (fun h => by linarith [h.2]))
 obtain ⟨f, r⟩ :=
   IncreasingDiffeomorph.of_pos (deriv_pos p q (Real.smoothTransition.nonneg _)
       (Real.smoothTransition.le_one _)) e d
 exact ⟨⟨f, ⟨L, U, h, fun x a => (congrFun r x).trans (v x a)⟩⟩, congrFun r⟩

def program (t : ℝ) := (exists_program p q t).choose

lemma program_apply (x t : ℝ) : (program p q t).clock x = interpolate p q (α t) x :=
  (exists_program p q t).choose_spec x

lemma program_zero (x : ℝ) : (program p q 0).clock x = p.clock x := by
  simp [program_apply, interpolate, Real.smoothTransition.zero]

lemma program_one (x : ℝ) : (program p q 1).clock x = q.clock x := by
  simp [program_apply, interpolate, Real.smoothTransition.one]

lemma program_mem_Ioo {a b c : ℝ} (h : p.clock b ∈ Ioo a c) (g : q.clock b ∈ Ioo a c) (t) :
    (program p q t).clock b ∈ Ioo a c := by
 rw [program_apply]; exact convex_Ioo a c h g (sub_nonneg.mpr (Real.smoothTransition.le_one _)) (Real.smoothTransition.nonneg _) (by ring)

variable (S : Ambient) {A : Set S.X} (o : IsOpen A) (h : A ⊆ S.height ⁻¹' collarInterval)

lemma contMDiffAt_move (x : S.X) (r : S.height x ∈ collarInterval) (v : ℝ) :
   ContMDiffAt (TimeProductModel AmbientSpace) (𝓡 4) ∞
     (fun (s : ℝ × S.X) => ((program p q s.1).move S).f s.2) (v, x) := by
 let ξ : ℝ × S.Y := S.collar.symm x
 have e : x∈S.collar.target := by rw [S.collar_target]; exact r

 let f := fun s : ℝ × S.X => S.collar.symm s.2
 let g := fun s : ℝ × S.X => ((program p q s.1).clock (f s).1, (f s).2)
 have t : g (v, x) ∈ S.collar.source := by
   rw [S.collar_source]; exact ((program p q v).clock_mem_iff ξ.1).2 (show ξ ∈ Prod.fst ⁻¹' collarInterval from ((S.collar_source) ▸ (S.collar.mem_source e)))
 refine ((S.collar.contMDiffAt t).comp (v, x) (f := g) ?_).congr_of_eventuallyEq ?_
 · have H :
       ContMDiffAt (TimeProductModel AmbientSpace) (modelWithCornersSelf ℝ (ℝ × Euclidean 3)) ∞ f
         (v, x) :=
     (S.collar.symm.contMDiffAt e).comp (v, x) contMDiff_snd.contMDiffAt
   rw [modelWithCornersSelf_prod (E := ℝ)] at H ⊢
   let b := fun y : ℝ × S.X => α y.1
   have B : ContMDiffAt (TimeProductModel AmbientSpace) 𝓘(ℝ, ℝ) ∞ b (v, x) :=
     Real.smoothTransition.contDiff.contMDiff.contMDiffAt.comp (v, x) contMDiff_fst.contMDiffAt
   have F :
       ContMDiffAt (TimeProductModel AmbientSpace) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
         (fun s : ℝ×S.X => (interpolate p q (b s) (f s).1, (f s).2)) (v, x) :=
     (((contMDiffAt_const.sub B).mul (p.clock.smooth.contMDiff.contMDiffAt.comp (v, x) H.fst)).add
       (B.mul (q.clock.smooth.contMDiff.contMDiffAt.comp (v, x) H.fst))).prodMk H.snd
   exact F.congr_of_eventuallyEq (.of_forall (fun s => Prod.ext (program_apply p q _ _) rfl))
 · filter_upwards [continuousAt_snd.eventually (S.collar.open_target.mem_nhds e)] with y v
   change ((program p q y.1).move S).f y.2 = S.collar _; nth_rewrite 1 [← S.collar.apply_symm_apply v]
   exact (program p q y.1).onChart S (f y) (S.collar.mem_source v)

/-- This family applies the interpolated height change to the ambient manifold. -/
def chartFamily : ChartFamily S AmbientSpace S.X A where
 chart t := ((program p q t).move S).chart
 subset_source t := by intro x w; trivial
 isOpen := o
 smooth t x i := contMDiffAt_move p q _ x (h i) t

include o h in
theorem exists_supported_isotopy {Z K : Set S.X} (t : IsOpen Z) (i : IsCompact K) (e : K ⊆ A)
    (u : ∀ t, ((program p q t).move S).f '' K ⊆ Z) :
    ∃ m : PositiveDiffeomorph S, m.IsotopicIn Z ∧ ∀ x ∈ K, m.f ∘ (p.move S).f =ᶠ[𝓝 x]
      (q.move S).f := by
 rcases AmbientSlide.slides_of_isPreconnected i e t (b := chartFamily p q S o h) u 0 1 with ⟨m, f, g⟩
 refine ⟨m, f, fun x v => ?_⟩
 nth_rw 1 [← (program p q 0).move_same S p (program_zero p q), ← (program p q 1).move_same S q (program_one p q)]
 exact g x v

end

end OAI.Geometry.Skein.ClockInterpolation
