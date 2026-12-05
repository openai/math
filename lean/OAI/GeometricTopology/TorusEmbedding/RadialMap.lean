module

public import OAI.GeometricTopology.SmoothEmbedding.Conjugation
public import OAI.GeometricTopology.TorusEmbedding.Model
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace OAI

@[expose] public section

namespace GeometricTopology.TorusEmbedding
open Set Function Metric Topology TopologicalSpace SmoothEmbedding Filter
open scoped NNReal ContDiff
set_option autoImplicit false
noncomputable section

/-- Ordering all the bands simultaneously, moving the tower in its open set. This really does
warp the tower (at arbitrary strict radii); `AmbientIsotopy M` on the end manifolds is later. -/
structure RadiusChange (p : TorusParametrization) (U : Set ComplexPlanePair) where
 motion : SmoothHomeomorph ComplexPlanePair
 preserves_set (x : ComplexPlanePair) : motion x ∈ U ↔ x ∈ U
 θ : ℝ ≃o ℝ
 fixes_zero : θ 0 = 0
 fixes_one : θ 1 = 1
 maps_radius (x y : UnitCircle) (r) (v : r ∈ Icc 0 1) : motion (p (polarPoint x y r)) = p (polarPoint x y (θ r))

namespace RadiusChange
variable {p : TorusParametrization} {U : Set ComplexPlanePair} (a b : RadiusChange p U)
def root : RadiusChange p U :=
    ⟨SmoothHomeomorph.identity, fun _ => Iff.rfl, .refl _, rfl, rfl, fun _ _ _ _ => rfl⟩
lemma preserves_closedInterval (r : ℝ) : a.θ r ∈ Icc 0 1 ↔ r ∈ Icc 0 1 := by
 constructor
 all_goals intro h
 · exact ⟨a.θ.le_iff_le.mp (a.fixes_zero.symm ▸ h.1), a.θ.le_iff_le.mp (a.fixes_one.symm ▸ h.2)⟩
 exact ⟨a.fixes_zero ▸ a.θ.monotone h.1, a.fixes_one ▸ a.θ.monotone h.2⟩
def compose : RadiusChange p U where
 motion := a.motion.compose b.motion
 preserves_set x := (b.preserves_set _).trans (a.preserves_set _)
 θ := a.θ.trans b.θ
 fixes_zero := by rw [OrderIso.trans_apply, a.fixes_zero, b.fixes_zero]
 fixes_one := by rw [OrderIso.trans_apply, a.fixes_one, b.fixes_one]
 maps_radius x y r v := by change b.motion (a.motion _) = _; rw [a.maps_radius x y r v, b.maps_radius x y _ ((a.preserves_closedInterval _).2 v)]; rfl
def inv : RadiusChange p U where
 motion := a.motion.inverse
 preserves_set x := by have H := a.preserves_set (a.motion.inverse x); rw [show a.motion (a.motion.inverse x) = x from a.motion.homeomorph.apply_symm_apply _] at H; exact H.symm
 θ := a.θ.symm
 fixes_zero := a.θ.symm_apply_eq.mpr a.fixes_zero.symm
 fixes_one := a.θ.symm_apply_eq.mpr a.fixes_one.symm
 maps_radius x y r v := by
   apply a.motion.homeomorph.symm_apply_eq.mpr; rw [show a.motion.homeomorph _ = _ from a.maps_radius x y (a.θ.symm r) ((a.preserves_closedInterval _).1 ?_), a.θ.apply_symm_apply]; rwa [a.θ.apply_symm_apply]

-- Collar tube helper for finite radial rectangles
def radii (x : ComplexPlanePair) : ℝ × ℝ := (‖x.1‖^2, ‖x.2‖^2)
theorem rad_sm : ContDiff ℝ ∞ radii := ((contDiff_norm_sq ℂ).comp contDiff_fst).prodMk
  ((contDiff_norm_sq ℂ).comp contDiff_snd)
theorem compact_sample (r : ℝ × ℝ) (ε : ℝ) : IsCompact (radii ⁻¹' closedBall r ε) := by
 have B (x : ComplexPlanePair) (k : x ∈ radii ⁻¹' closedBall r ε) : ∀ y ∈ ({x.1, x.2} : Set ℂ), ‖y‖^2 ≤ ‖r‖+ε := by
   intro y h
   have i : ‖radii x‖ ≤ ‖r‖ + ε := by have k : dist (radii x) r ≤ ε := k; linarith [abs_norm_sub_norm_le (radii x) r, dist_eq_norm (radii x) r, le_abs_self (‖radii x‖-‖r‖)]
   rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at i
   exact (max_le_iff.mp i) |> fun p => h.elim (fun h => h.symm ▸ le_trans (le_abs_self _) p.1) (fun h => (mem_singleton_iff.mp h).symm ▸ le_trans (le_abs_self _) p.2)
 refine (isCompact_closedBall (0 : ComplexPlanePair) (‖r‖ + |ε| + 2)).of_isClosed_subset (isClosed_closedBall.preimage rad_sm.continuous) (fun y p => mem_closedBall_zero_iff.mpr ?_)
 rw [Prod.norm_def]; exact max_le (by nlinarith [B y p _ (show y.1 ∈ ({_, _} : Set _) from Or.inl rfl), norm_nonneg r, le_abs_self ε])
    (by nlinarith [B y p _ (show y.2 ∈ ({_, _} : Set _) from Or.inr rfl), norm_nonneg r, le_abs_self ε])

theorem preimage_small_ball_subset (y : ℝ × ℝ) {v : Set ComplexPlanePair} (h : IsOpen v)
    (c : radii ⁻¹' {y} ⊆ v) :
    ∀ᶠ ε : ℝ in 𝓝 0, radii ⁻¹' closedBall y ε ⊆ v := by
 let K := radii ⁻¹' closedBall y 1
 have i := ((compact_sample y 1).inter_right h.isClosed_compl).image rad_sm.continuous
 obtain ⟨r, w, m⟩ := Metric.mem_nhds_iff.mp (i.isClosed.compl_mem_nhds (x := y) (by rintro ⟨t, p, rfl⟩; exact p.2 (c (show t ∈ radii ⁻¹' {_} from rfl))))
 filter_upwards [(gt_mem_nhds (show (0 : ℝ)<1 from zero_lt_one)), gt_mem_nhds w] with ε v εr x t
 by_contra a; exact m (closedBall_subset_ball εr t) (mem_image_of_mem _ (show x ∈ K\_ from ⟨preimage_mono (closedBall_subset_closedBall v.le) t, a⟩))

def radiusPair (r : ℝ) : ℝ × ℝ := (1, r^2)
lemma radii_polar (x y) (r) : radii (polarPoint x y r) = radiusPair r := by simp [radii, radiusPair]

/-- Freeze every small radius up through lo. -/
def CanChangeRadius (p : TorusParametrization) (U : Set ComplexPlanePair) (lo r s : ℝ) : Prop :=
    ∃ a : RadiusChange p U,
   a.θ r = s ∧ ∀ i ∈ Icc 0 lo, a.θ i = i

theorem change_nearby {p U} (h : TorusParametrization.AdmissibleRegion p U) {s r : ℝ}
    (l : 0 ≤ s) (p0 : s < r) (j : r < 1) :
    ∀ᶠ e in 𝓝 r, CanChangeRadius p U s r e := by
 -- warp in a compact sub-chart of the port (extended); don't change U there
 classical
 obtain ⟨e, x0, f, g, c⟩ := p.smooth_embedding.partialHomeomorph_of_compact (solidTorus_closed _)
 let w : Set ComplexPlanePair := {y| p y ∈ U ↔ y ∈ openDiskCylinder}
 let y := (radiusPair r); have t := l.trans_lt p0; have R : radii ⁻¹' {y} ⊆ interior w ∩ e.source := fun z d => by
   have a : radii z = y := d
   replace a : ‖z.1‖= 1 ∧ ‖z.2‖= r := ⟨by have b : ‖z.1‖^2 = 1 := congrArg Prod.fst a; nlinarith [norm_nonneg z.1],
     by have b : ‖z.2‖^2 = r^2 := congrArg Prod.snd a; nlinarith [norm_nonneg z.2]⟩
   have k : z ∈ openFiberTorus := ⟨mem_sphere_zero_iff_norm.mpr a.1, mem_ball_zero_iff.mpr (a.2.trans_lt j)⟩
   exact ⟨mem_interior_iff_mem_nhds.mpr (h.near_inner z k), x0 (cap_in k)⟩
 obtain ⟨ε, v, d, a, b⟩ : ∃ ε : ℝ, 0 < ε ∧ radii ⁻¹' closedBall y ε ⊆ interior w ∩ e.source ∧
     ε < 1 - r^2 ∧ ε < r^2-s^2 := by
   refine ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and (nhdsWithin_le_nhds
     (Eventually.and (preimage_small_ball_subset y (isOpen_interior.inter e.open_source) R) (Eventually.and (gt_mem_nhds ?_) (gt_mem_nhds ?_))))).exists
   · nlinarith
   nlinarith
 let A : ContDiffBump y := ⟨ε/2, ε, half_pos v, half_lt_self v⟩
 let V (x : ComplexPlanePair) : ComplexPlanePair := (0, A (radii x) • x.2)
 have V' : ContDiff ℝ ∞ V := contDiff_const.prodMk ((A.contDiff.comp rad_sm).smul contDiff_snd)
 have B : tsupport V ⊆ radii ⁻¹' closedBall y ε := closure_minimal (fun z p => by
   by_contra u; apply p; unfold V; rw [A.zero_of_le_dist (le_of_not_gt (fun q => u (show radii z ∈ closedBall y ε from mem_closedBall.mpr (le_of_lt q))))]; simp) (isClosed_closedBall.preimage rad_sm.continuous)
 have H := SmoothHomeomorph.exists_small_perturbation V' (show HasCompactSupport V from
   (compact_sample y ε).of_isClosed_subset (isClosed_tsupport _) B) (B.trans d)
 have L (x : UnitCircle) (a b : ℝ) (p : a • circleCoord x = b • circleCoord x) : a = b := by
   by_contra v; exact (smul_ne_zero (sub_ne_zero.mpr v) (norm_ne_zero_iff.mp ((circleCoord_norm x).symm ▸ one_ne_zero))) (by rw [sub_smul, p, sub_self])
 -- parameter r' comes from r+t r
 filter_upwards [(show ContinuousAt (fun u : ℝ => (u-r)/r) r from by fun_prop).eventually (by
     change ∀ᶠ i in 𝓝 ((r-r)/r), _; simpa using H)] with u U'
 obtain ⟨m, h', p'⟩ := U'
 let z := (u-r)/r; let F (i : ℝ) : ℝ := i + z*(A (radiusPair i)*i)
 have move x y i : m (polarPoint x y i) = polarPoint x y (F i) := by
   rw [show m (polarPoint x y i) = polarPoint x y i+z • V _ from p' _ _]; dsimp only [V]; rw [radii_polar]; simp [polarPoint, torusPoint, F, add_smul, mul_smul]
 have same {i : ℝ} (q : i^2 ≤ s^2 ∨ 1 ≤ i^2) : F i = i := by
   have d : A (radiusPair i) = 0 := A.zero_of_le_dist (by
     have G : |r^2-i^2| ≤ dist (radiusPair r) (radiusPair i) := le_max_right (dist (1 : ℝ) 1) (dist (r^2) (i^2))
     change ε ≤ _; rw [dist_comm]; apply le_trans ?_ G
     rcases q with w|w; · linarith [le_abs_self (r^2-i^2)]
     linarith [neg_le_abs (r^2-i^2)] )
   unfold F; simp [d]
 have J := same (i := 1) (Or.inr (by norm_num)); have X := same (i := 0) (Or.inl (by nlinarith))
 let S : UnitCircle := ⟨1, by simp [unitCircle, radiusCircle]⟩
 have anchor e t (u : polarPoint S S e = polarPoint S S t) := L _ _ _ (show e • circleCoord S = t • circleCoord S from congrArg Prod.snd u)
 have a : Continuous F := by unfold F radiusPair; have u := A.continuous; fun_prop
 let Rθ := StrictMono.orderIsoOfSurjective F ((a.strictMono_of_inj
    (fun b c h => anchor b c (m.homeomorph.injective (by
      rw [move, move, h])))).resolve_right (fun d => by
        have g := d zero_lt_one; rw [X, J] at g; linarith)) (a.surjective (tendsto_id.congr'
        ((eventually_ge_atTop (1 : ℝ)).mono (fun _ w => (same (Or.inr (by nlinarith))).symm))) (tendsto_id.congr'
        ((eventually_le_atBot (-1 : ℝ)).mono (fun _ w => (same (Or.inr (by nlinarith))).symm))))
 obtain ⟨Xw, g, H⟩ := SmoothHomeomorph.move (p := e) (by rw [c]; exact f) (h'.mono inter_subset_right)
 have q v (d : v ∈ e.source) : Xw (p v) = p (m v) := by rw [← c]; exact H _ d
 let C : RadiusChange p U := {
  motion := Xw, θ := Rθ, fixes_zero := X, fixes_one := J
  preserves_set u := by
    by_cases E : u ∈ e.target
    · let v := e.symm u; have U := e.map_target E
      rw [← e.right_inv E, H _ (e.map_target E)]
      change e (m v) ∈ _ ↔ e v ∈ _; rw [c]
      by_cases Vb : v ∈ interior w ∩ e.source
      · rw [(show p (m v) ∈ _ ↔ m v ∈ openDiskCylinder from (show m v ∈ w from interior_subset (((h'.mem_iff _).mpr Vb).1))),
            (show p v ∈ _ ↔ v ∈ openDiskCylinder from (show v ∈ w from interior_subset Vb.1))]
        rw [show m v = _ from p' v.1 v.2]; simp [V]
      rw [h'.apply_of_notMem _ Vb]
    rw [g.apply_of_notMem _ E]
  maps_radius x y v w := by rw [q _ (x0 (show polarPoint x y v ∈ solidTorus 1 from ?_)), move]; rfl; simpa [polarPoint, abs_of_nonneg w.1] using w.2
 }
 refine ⟨C, (show F r = u from ?_), fun i d => same (i := i) (Or.inl ?_)⟩
 · have E : A (radiusPair r) = 1 := A.one_of_mem_closedBall (mem_closedBall_self (by change 0 ≤ ε/2; positivity))
   unfold F z; rw [E]; field_simp; ring
 obtain ⟨x, y⟩ := d; nlinarith
end RadiusChange
end
end GeometricTopology.TorusEmbedding

end

end OAI
