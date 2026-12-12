import OAI.Geometry.DifferentialTopology.Surgery.TorusCurves

/-!
Radial retractions compare the boundary loop of a punctured surface with the loops around its
punctures.
-/

/-! Connectedness after removing the two torus curves. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

lemma preconnected_inter {X : Type*} [TopologicalSpace X] {K A B : Set X}
   (k : IsPreconnected K) (a : IsClosed A)(b : IsClosed B)
   (w : K ⊆ A∪B)(l : IsPreconnected (K∩A∩B)) :
   IsPreconnected (K∩A) := by
 rw [isPreconnected_closed_iff] at *
 have claim {u v} (x : IsClosed u)(y : IsClosed v)
    (c : K∩A ⊆ u∪v)(e : (K∩A∩u).Nonempty)(d : (K∩A∩v).Nonempty)(n : ¬(K∩A∩B∩v).Nonempty) :
    (K∩A∩(u∩v)).Nonempty := by
   obtain ⟨z, g, h, v, a⟩ := k _ _ (x.union b) (y.inter a)
     (fun z i => (w i).elim (fun j => (c ⟨i, j⟩).elim
         (fun h => Or.inl (Or.inl h)) (fun h => Or.inr ⟨h, j⟩)) fun j => Or.inl (Or.inr j))
     (let ⟨z, ⟨g, _⟩, h⟩ := e; ⟨z, g, Or.inl h⟩)
     (let ⟨z, ⟨g, h⟩, f⟩ := d; ⟨z, g, f, h⟩)
   exact ⟨z, ⟨g, a⟩, h.resolve_right (fun r => n ⟨z, ⟨⟨g, a⟩, r⟩, v⟩), v⟩

 intro u v x y c e d
 by_cases h : (K∩A∩B∩v).Nonempty
 · by_cases i : (K∩A∩B∩u).Nonempty
   · obtain ⟨z, ⟨t, _⟩, r⟩ := l _ _ x y (inter_subset_left.trans c) i h
     exact ⟨z, t, r⟩
   rw[inter_comm u]
   exact claim y x (union_comm .. ▸ c) d e i
 exact claim x y c e d h

lemma unitCircleSet_pre : IsPreconnected unitCircleSet := by
 change IsPreconnected (sphere (0 : ℂ) 1)
 rw [isPreconnected_iff_preconnectedSpace]
 exact inferInstanceAs (PreconnectedSpace UnitCircle)

lemma DiskPatch.preconnected_diff {A : Set ℂ} (p : DiskPatch)
    (m : IsPreconnected A) (u : p.chart '' unitCircleSet ⊆ A) :
    IsPreconnected (A \ p.openDisk) := by
 have o : IsOpen p.openDisk := (p.injectiveRegularOn _).image isOpen_ball
 refine preconnected_inter (A := p.openDiskᶜ) m o.isClosed_compl
   (isCompact_closedUnitDisk.image p.cont_chart).isClosed
    (fun x _ => Classical.byCases (p := x ∈ p.openDisk)
       (fun h => .inr (p.openDisk_subset_closedDisk h)) Or.inl) ?_
 change IsPreconnected (_ ∩ p.closedDisk)
 rw [p.closedDisk_coreExterior]
 suffices h : p.openDiskᶜ∩(p.openDisk∪p.chart '' unitCircleSet) = p.chart '' unitCircleSet by
   rw [inter_assoc, h, inter_eq_self_of_subset_right u]
   exact unitCircleSet_pre.image p.chart p.cont_chart.continuousOn
 ext x
 exact ⟨fun j => j.2.resolve_left j.1, fun r => ⟨by
   rintro ⟨y, k, rfl⟩
   rw[mem_ball_zero_iff, mem_unitCircleSet.mp (p.inj.mem_set_image.mp r)] at k
   linarith, Or.inr r⟩⟩

lemma PuncturedDisk.isPreconnected_planar (C : PuncturedDisk) {A : Set ℂ}
     (m : IsPreconnected A)
     (w : ∀p ∈ C.patches, p.chart '' unitCircleSet ⊆ A) : IsPreconnected (A∩C.closedPlane) := by
 let E (p : DiskPatch) : Set ℂ := p.openDisk
 have r : ∀p ∈ C.patches, p.chart '' unitCircleSet ⊆ C.closedPlane := fun _ j =>
     image_subset_iff.mpr fun _ i => (C.patch_circle_mem j i).2
 suffices h : ∀F : Set DiskPatch, F.Finite → F ⊆ C.patches →
           IsPreconnected (A \ (⋃p ∈ F, E p)) from h C.patches C.finite (Subset.refl _)
 intro F f
 induction F, f using Set.Finite.induction_on with
 | empty=> intro;simp;exact m
 | @insert p F _ _ n=>
    intro k
    obtain ⟨i, j⟩ := insert_subset_iff.mp k
    rw[biUnion_insert, union_comm]
    have d: C.closedPlane⊆ (⋃b∈F,E b)ᶜ:= compl_subset_compl.mpr <|
      biUnion_mono j (fun _ _ => Subset.refl _)
    rw [←sdiff_sdiff]
    exact p.preconnected_diff (n j) (subset_inter (w _ i) ((r _ i).trans d))

lemma square_convex : Convex ℝ square := by
   change Convex ℝ (Complex.equivRealProdCLM ⁻¹' (timeInterval×ˢtimeInterval))
   exact Convex.linear_preimage ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1))
     Complex.equivRealProdCLM.toLinearEquiv.toLinearMap

lemma openSquare_convex : Convex ℝ openSquare := by
   change Convex ℝ (Complex.equivRealProdCLM ⁻¹' (Ioo 0 1×ˢIoo 0 1))
   exact Convex.linear_preimage ((convex_Ioo (0 : ℝ) 1).prod (convex_Ioo (0 : ℝ) 1))
      Complex.equivRealProdCLM.toLinearEquiv.toLinearMap

lemma isCompact_square : IsCompact square := by
  change IsCompact (Complex.equivRealProdCLM ⁻¹' (timeInterval×ˢtimeInterval))
  exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod isCompact_Icc)

lemma exists_torus_rep (t : TwoTorus) :
    ∃x ∈ square, torusParam x = t ∧ (t ∉ axes →x ∈ openSquare) := by
 let z := Complex.equivRealProd.symm (angle 0 t.1, angle 0 t.2)
 have a := angle_mem 0 t.1; have b := angle_mem 0 t.2
 rw [zero_add] at a b
 refine ⟨z, ⟨⟨a.1, a.2.le⟩, ⟨b.1, b.2.le⟩⟩, Prod.ext (circleParam_angle ..) (circleParam_angle ..),
     fun h => ?_⟩
 have m := angle_gt (show t.1 ≠ circleParam 0 by rw [circleParam_zero]; exact fun e => h (.inl e))
 have n := angle_gt (show t.2 ≠ circleParam 0 by rw [circleParam_zero]; exact fun e => h (.inr e))
 rw [zero_add] at m n
 exact ⟨m, n⟩

lemma puncturedTorus_torusParam {x} (m : x ∈ square) :
    torusParam x ∈ PuncturedTorus ↔ x ∉ centerPatch.openDisk := by
 refine not_congr ⟨?_, ?_⟩
 · rintro ⟨z, n, e⟩
   exact ⟨_, n, square_eq m (in_square ((mem_ball_zero_iff.mp n).le.trans one_le_two))
       e.symm |>.symm⟩
 rintro ⟨z, n, rfl⟩
 exact ⟨_, n, rfl⟩

lemma puncturedTorus_square : torusParam '' (square \ centerPatch.openDisk) = PuncturedTorus := by
 ext t
 refine ⟨by rintro ⟨z,w,rfl⟩; exact (puncturedTorus_torusParam w.1).mpr w.2,
    fun n => ?_⟩
 obtain ⟨_, m, rfl, _⟩ := exists_torus_rep t
 exact ⟨_, ⟨m, (puncturedTorus_torusParam m).mp n⟩, rfl⟩

lemma puncturedTorus_openSquare :
    torusParam '' (openSquare \ centerPatch.openDisk) = PuncturedTorus\axes := by
 ext t
 refine ⟨?_, ?_⟩
 · rintro ⟨z, w, rfl⟩
   exact ⟨(puncturedTorus_torusParam (openSquare_subset w.1)).mpr w.2,
       not_or.mpr (torusParam_avoids_axes w.1)⟩
 intro n
 obtain ⟨_, m, rfl, i⟩ := exists_torus_rep t
 exact ⟨_, ⟨i n.2, (puncturedTorus_torusParam m).mp n.1⟩, rfl⟩

lemma torus_seam_subset : centerPatch.chart '' unitCircleSet ⊆ openSquare := image_subset_iff.mpr
   fun _ i => in_square ((mem_unitCircleSet.mp i).le.trans one_le_two)

lemma puncturedTorus_pre : IsPreconnected PuncturedTorus := by
 rw [←puncturedTorus_square]
 exact (centerPatch.preconnected_diff square_convex.isPreconnected
     (torus_seam_subset.trans openSquare_subset)).image _
            cont_torusParam.continuousOn

lemma preconnected_torus_diff_axes : IsPreconnected (PuncturedTorus\axes) := by
 rw [←puncturedTorus_openSquare]
 exact (centerPatch.preconnected_diff openSquare_convex.isPreconnected torus_seam_subset).image _
            cont_torusParam.continuousOn

namespace PuncturedDisk
variable (C : PuncturedDisk)

lemma ball_edges {p} (m : p ∈ C.patches) :
   p.chart '' unitCircleSet ⊆ ball 0 1 := image_subset_iff.mpr
    fun _ i => mem_ball_zero_iff.mpr (C.norm_lt_one m (p.mem_image_disk
          ((mem_unitCircleSet.mp i).le.trans one_le_two)))

lemma pre_planarRegion : IsPreconnected C.planarRegion := C.isPreconnected_planar
    (convex_closedBall ..).isPreconnected
    (fun _ m => (C.ball_edges m).trans ball_subset_closedBall)

lemma isPreconnected_gluing {A : Set ℂ} {K : Set TwoTorus}
    (r : IsPreconnected (A∩C.closedPlane))(t : IsPreconnected K)
    (b : K ⊆ OpenPuncturedTorus)
    (o : ∀p ∈ C.patches, p.chart 1 ∈ A)
    (n : torusPatch 1 ∈ K) :
    IsPreconnected (C.planarChart '' (A∩C.closedPlane) ∪ ⋃p ∈ C.patches, C.torusChart p '' K) := by
 let J := C.planarChart '' (A∩C.closedPlane)
 have m : IsPreconnected J :=
   r.image C.planarChart (C.regular_planarChart.cont.mono (fun _ h => C.closedPlane_subset h.2))
 suffices h : ∀S : Set DiskPatch, S.Finite → S ⊆ C.patches → IsPreconnected
       (J∪ ⋃p ∈ S, C.torusChart p '' K) from h _ C.finite Subset.rfl
 intro S g
 induction S, g using Set.Finite.induction_on with
 | empty=> intro; simpa using m
 | @insert p S _ _ f=>
    intro k; obtain ⟨i, j⟩ := insert_subset_iff.mp k

    rw [biUnion_insert, union_comm (C.torusChart p '' _), ←union_assoc]
    exact (f j).union (C.torusChart p (torusPatch 1)) (Or.inl <| ⟨_,⟨o p i,
          (C.patch_circle_mem i (by simp:1∈unitCircleSet)).2⟩,C.agrees_on_circle i (by simp)⟩)
       (mem_image_of_mem _ n) (t.image _ ((C.regular_torusChart i).cont.mono b))

lemma isPreconnected_region : IsPreconnected C.surfaceRegion :=
  C.isPreconnected_gluing C.pre_planarRegion puncturedTorus_pre puncturedTorus_sub
    (fun _ i => (C.patch_circle_mem i (by simp)).1) (unitCircleSet_torusPatch (by simp))

lemma regularInterior_pre : IsPreconnected C.regularInterior := by
 convert C.isPreconnected_gluing (C.isPreconnected_planar (convex_ball ..).isPreconnected (fun _ i => C.ball_edges i))
   preconnected_torus_diff_axes (sdiff_subset.trans puncturedTorus_sub)
   (fun _ i => C.ball_edges i ⟨_, by simp, rfl⟩)
   ⟨unitCircleSet_torusPatch (by simp), cut_avoids_axes (by rw[norm_one];norm_num)⟩ using 1
 ext x; constructor
 · intro h
   rcases C.mem_region.mp h.1.1 with ⟨z,w,rfl⟩|⟨p,i,t,k,rfl⟩
   · exact Or.inl ⟨_, ⟨mem_ball_zero_iff.mpr ((C.planarChart_regularInterior
             (C.planarRegion_subset w)).mp h), w.2⟩, rfl⟩
   exact Or.inr (mem_iUnion₂.mpr ⟨_, i, _,
         ⟨k, (C.torusChart_regularInterior i (puncturedTorus_sub k)).mp h⟩, rfl⟩)

 rintro (⟨_,w,rfl⟩|m)
 · exact (C.planarChart_regularInterior (C.closedPlane_subset w.2)).mpr (mem_ball_zero_iff.mp w.1)
 obtain ⟨p, i, t, k, rfl⟩ := mem_iUnion₂.mp m
 exact (C.torusChart_regularInterior i (puncturedTorus_sub k.1)).mpr k.2

end PuncturedDisk

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Marked points in disks and squares. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

namespace DiskPatch
variable (p : DiskPatch) {z x o : ℂ}

def circle := p.chart '' unitCircleSet

lemma openDisk_open : IsOpen p.openDisk := (p.injectiveRegularOn _).image isOpen_ball

lemma notMem_openDisk_iff : x ∉ p.openDisk ↔ 1 ≤ ‖p.inverse.chart x‖ := by
  rw [openDisk, DiskPatch.mem_image, mem_ball_zero_iff, not_lt]

lemma circle_notMem_openDisk : o ∈ p.circle → o ∉ p.openDisk := by
 rw[circle, DiskPatch.mem_image, mem_unitCircleSet, notMem_openDisk_iff]
 exact Eq.ge

lemma center_mem_openDisk : p.center ∈ p.openDisk := ⟨0, by simp, chart_zero p⟩

def pushOut (p : DiskPatch) (x : ℂ) : ℂ :=
     p.chart (max 1 (‖p.inverse.chart x‖⁻¹) • p.inverse.chart x)

lemma retract_eq_self (h : z ∉ p.openDisk) : p.pushOut z = z := by
 rw[pushOut,max_eq_left (inv_le_one_of_one_le₀ <| p.notMem_openDisk_iff.mp h),one_smul,chart_inverse]

lemma retract_mem (h : z ∈ p.closedDisk) (n : z ≠ p.center) :
    p.pushOut z ∈ p.circle := by
 have d:0<‖p.inverse.chart z‖:=norm_pos_iff.mpr fun i=>n <| by
   rw[←chart_zero, ←i, chart_inverse]
 have g : ‖p.inverse.chart z‖ ≤ 1 := mem_closedUnitDisk.mp (DiskPatch.mem_image.mp h)
 rw [pushOut, max_eq_right ((one_le_inv₀ d).mpr g)]
 exact mem_image_of_mem _ (mem_unitCircleSet.mpr (by rw[norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr d.le),
         inv_mul_cancel₀ d.ne']))

lemma pushOut_mem {D : Set ℂ} (a : p.circle ⊆ D) (w : x ∈ D) (n : x ≠ p.center) :
    p.pushOut x ∈ D\p.openDisk := by
 by_cases h : x ∈ p.openDisk
 · have r := p.retract_mem (p.openDisk_subset_closedDisk h) n
   exact ⟨a r, p.circle_notMem_openDisk r⟩
 rw [p.retract_eq_self h];exact ⟨w, h⟩

@[fun_prop] lemma cont_pushOut (n : z ≠ p.center) : ContinuousAt p.pushOut z := by
 unfold pushOut
 have :‖p.inverse.chart z‖≠0:=norm_ne_zero_iff.mpr fun i=>n <| by rw[←chart_zero,←i,chart_inverse]
 fun_prop (disch := assumption)

end DiskPatch

def halfRange : OrientedInterval := ⟨-(1/2), 1/2, by norm_num⟩

def ofCenterCoords : RealPlane→ℂ := fun s => squareCenter+Complex.equivRealProdCLM.symm s

def centerCoords : ℂ→RealPlane := fun x => Complex.equivRealProdCLM (x-squareCenter)

@[fun_prop] lemma continuous_ofCenterCoords : Continuous ofCenterCoords := by
  unfold ofCenterCoords;fun_prop

@[fun_prop] lemma continuous_centerCoords : Continuous centerCoords := by
  unfold centerCoords;fun_prop

@[simp] lemma ofCenterCoords_in(x) : ofCenterCoords (centerCoords x) = x := by
  rw[ofCenterCoords, centerCoords, ContinuousLinearEquiv.symm_apply_apply]; abel

@[simp] lemma centerCoords_out(s) : centerCoords (ofCenterCoords s) = s := by
  simp[centerCoords, ofCenterCoords]

@[simp] lemma centerCoords_zero {x} : centerCoords x = 0 ↔ x = squareCenter := by
  rw[centerCoords, map_eq_zero_iff _ Complex.equivRealProdCLM.injective, sub_eq_zero]

@[simp] lemma ofCenterCoords_re(s) : (ofCenterCoords s).re = 1/2+s.1 := by
 rw[ofCenterCoords, Complex.add_re, squareCenter_re]; rfl

@[simp] lemma ofCenterCoords_im(s) : (ofCenterCoords s).im = 1/2+s.2 := by
 rw[ofCenterCoords, Complex.add_im, squareCenter_im]; rfl

lemma mem_square_iff {s} : ofCenterCoords s ∈ square ↔ ‖s‖ ≤ 1/2 := by
 rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le, Real.norm_eq_abs, abs_le]
 simp only [square, mem_ofPred_eq, ofCenterCoords_re, ofCenterCoords_im, timeInterval, mem_Icc]
 constructor <;> rintro ⟨⟨_, _⟩, _, _⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

lemma mem_openSquare_iff {s} : ofCenterCoords s ∈ openSquare ↔ ‖s‖ < 1/2 := by
 rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, abs_lt, Real.norm_eq_abs, abs_lt]
 simp only [openSquare, mem_ofPred_eq, ofCenterCoords_re, ofCenterCoords_im, mem_Ioo]
 constructor <;> rintro ⟨⟨_, _⟩, _, _⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

variable {E : Type}[NormedAddCommGroup E][NormedSpace ℝ E]

def radialClamp (r : ℝ) (x : E) : E := (r/max r ‖x‖) • x

variable {r : ℝ} {x : E}

@[fun_prop] lemma cont_radialClamp(d : 0 < r) : Continuous (radialClamp (E := E) r) := by
  have : ∀x:E,max r ‖x‖≠0:=fun _=>ne_of_gt (d.trans_le <| le_max_left ..)
  unfold radialClamp; fun_prop (disch := apply this)

lemma radialClamp_eq_self (d : 0 < r) (i : ‖x‖ ≤ r) : radialClamp r x = x := by
 rw[radialClamp, max_eq_left i, div_self d.ne', one_smul]

lemma radialClamp_act (d : 0 < r) (i : r ≤ ‖x‖) : ‖radialClamp r x‖ = r := by
 rw[radialClamp, max_eq_right i, norm_smul, Real.norm_of_nonneg (by positivity),
     div_mul_cancel₀ _ (ne_of_gt (d.trans_le i))]

lemma radialClamp_bound(d : 0 < r) (x : E) : ‖radialClamp r x‖ ≤ r := by
 rcases le_total ‖x‖ r with i|i
 · rwa[radialClamp_eq_self d i]
 exact (radialClamp_act d i).le

def puncturedSquare : Set ℂ := square \ centerPatch.openDisk

def retractSquare : RealPlane→ℂ := centerPatch.pushOut ∘ ofCenterCoords ∘ radialClamp (1/2)

variable {s : RealPlane} {z : ℂ}

private lemma half_pos : 0 < (1/2 : ℝ) := by norm_num

lemma radialClamp_avoids_center (n : s ≠ 0) :
    ofCenterCoords (radialClamp (1/2) s) ≠ squareCenter := by
 intro v
 have u:radialClamp (1/2) s=0:=by rw [←centerCoords_out (radialClamp ..),centerCoords_zero,v]
 rcases le_total (1/2) ‖s‖ with h|h
 · have := radialClamp_act half_pos h
   rw[u, norm_zero] at this;norm_num at this
 exact n (by rwa[radialClamp_eq_self half_pos h] at u)

lemma retractSquare_at (i : ofCenterCoords s ∈ puncturedSquare) :
    retractSquare s = ofCenterCoords s := by
 dsimp only[retractSquare, comp_apply]
 rw[radialClamp_eq_self half_pos (mem_square_iff.mp i.1), centerPatch.retract_eq_self i.2]

lemma retractSquare_rectBoundary {z} (i : z ∈ square) (a : z ∉ openSquare) : z ∈ puncturedSquare :=
 ⟨i, fun ⟨_, g, h⟩ => a (h ▸ in_square ((mem_ball_zero_iff.mp g).le.trans one_le_two))⟩

lemma ne_squareCenter (w : z ∈ puncturedSquare) : z ≠ squareCenter :=
  fun e => w.2 (e ▸ centerPatch.center_mem_openDisk)

lemma retractSquare_in (n : s ≠ 0) : retractSquare s ∈ puncturedSquare :=
  centerPatch.pushOut_mem (torus_seam_subset.trans openSquare_subset)
  (mem_square_iff.mpr (radialClamp_bound half_pos _)) (radialClamp_avoids_center n)

lemma retractSquare_cont : ContinuousOn retractSquare (puncturedPlane univ) :=
 (show ContinuousOn centerPatch.pushOut (({squareCenter}ᶜ : Set ℂ)) from fun _ n =>
      (centerPatch.cont_pushOut n).continuousWithinAt).comp
        (continuous_ofCenterCoords.comp (cont_radialClamp half_pos)).continuousOn
          (fun _ v => radialClamp_avoids_center v.2)

lemma retractSquare_centerCoords(i : z ∈ puncturedSquare) : retractSquare (centerCoords z) = z := by
 rw [retractSquare_at, ofCenterCoords_in]
 rwa [ofCenterCoords_in]

lemma halfRange_retractSquare (i : s ∈ rectBoundary halfRange halfRange) :
   torusParam (retractSquare s) = (circleParam (1/2+s.1), circleParam (1/2+s.2)) := by
 have a : ofCenterCoords s ∈ square := by
   simp only [square, mem_ofPred_eq, ofCenterCoords_re, ofCenterCoords_im]
   obtain ⟨⟨a, b⟩, c, d⟩ := i.1
   simp only [halfRange] at *
   exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
 have b : ofCenterCoords s ∉ openSquare := by
   intro h;obtain ⟨⟨p, q⟩, u, v⟩ := h
   rw [ofCenterCoords_re] at p q;rw[ofCenterCoords_im] at u v
   exact i.2 (by simp only [rectInterior,mem_prod,halfRange,OrientedInterval.interior,mem_Ioo]
                 exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩)
 rw[retractSquare_at (retractSquare_rectBoundary a b), torusParam, ofCenterCoords_re,
     ofCenterCoords_im]

variable {X : Type} {G : Type} [Group G] {H : (Time→X)→G} {f : TwoTorus→X}

lemma halfRange_comm (h: Commute (H (circleLoop (f ∘ TorusAxis.first.loop))) (H (circleLoop (f ∘ TorusAxis.second.loop)))) :
 circuit (fun p => H ((f ∘ torusParam ∘ retractSquare)∘p)) halfRange halfRange = 1 := by
 let b := boundaryPaths_rectBoundary halfRange halfRange
 have e:∀t:Time,1/2+halfRange.param t=t.val:= fun _=>by unfold halfRange OrientedInterval.param;ring
 have d: 1/2+halfRange.left=0 ∧ 1/2+halfRange.right=1:=by norm_num [halfRange]

 have h := h.eq
 simp only [circleLoop, comp_def, paramLoop, TorusAxis.loop_a, TorusAxis.loop_b] at h
 simp only [circuit, comp_def,
    halfRange_retractSquare (b.bottom.mem _), halfRange_retractSquare (b.top.mem _),
    halfRange_retractSquare (b.left.mem _), halfRange_retractSquare (b.right.mem _)]
 simp only [horizontalPath, verticalPath, d, e, circleParam_zero, circleParam_one]
 rw[h];group

lemma trivialOnLoops_puncturedSquare {H : (Time→TwoTorus)→G} (a : PathCharacter PuncturedTorus H)
    (h:Commute (H (circleLoop TorusAxis.first.loop)) (H (circleLoop TorusAxis.second.loop))):
    TrivialOnLoops (fun p => H (torusParam ∘ p)) puncturedSquare := by
  have w : InteriorPunctures (puncturedPlane univ) {0} halfRange halfRange :=
     ⟨by norm_num [halfRange, rectInterior, OrientedInterval.interior], fun _ i => ⟨trivial, by simpa using i.2⟩⟩
  have j := a.pullback (cont_torusParam.comp_continuousOn retractSquare_cont)
     (fun _ i => puncturedTorus_square ▸ mem_image_of_mem _ (retractSquare_in i.2))
  have m:TrivialOnLoops _ _ :=Pin.trivialOnLoops isOpen_univ trivial convex_univ j (Eventually.frequently <| by
    filter_upwards [self_mem_nhdsWithin, (eventually_le_nhds half_pos).filter_mono
        nhdsWithin_le_nhds]
       with r (r' : 0 < r) b
    obtain ⟨_,_,d⟩:= contour_transportValues j w r r' <| by
      intro z i; apply closedBall_subset_closedBall b at i
      rw[mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le,
          Real.norm_eq_abs, abs_le] at i
      exact i
    exact MulEquiv.injective _ (d.symm.trans ((halfRange_comm (f := id) h).trans (map_one _).symm)))
  intro p i e
  have t :=
    m (i.comp_right continuous_centerCoords.continuousOn (fun _ w => ⟨trivial,
            mt centerCoords_zero.mp (ne_squareCenter w)⟩))
    (congr_arg centerCoords e)
  simpa only[comp_def, retractSquare_centerCoords (i.mem _)] using t

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

namespace PuncturedDisk
variable (C : PuncturedDisk) {p q : DiskPatch} {x : ℂ}
open scoped Classical

def punctures := DiskPatch.center '' C.patches

lemma finite_punctures : C.punctures.Finite := C.finite.image _

lemma notMem_punctures_of_closedPlane (d : x ∈ C.closedPlane) : x ∉ C.punctures := by
 rintro ⟨p, i, rfl⟩
 exact (p.notMem_openDisk_iff.mpr (C.mem_closedPlane.mp d p i)) p.center_mem_openDisk

def retractPlane(x : ℂ) : ℂ :=
   if e : ∃p ∈ C.patches, x ∈ p.doubleDisk then e.choose.pushOut x
   else radialClamp 1 x

lemma retractPlane_at (i : p ∈ C.patches) (a : x ∈ p.doubleDisk) :
    C.retractPlane x = p.pushOut x := by
 let h : ∃p ∈ C.patches, x ∈ p.doubleDisk := ⟨_, i, a⟩
 rw[retractPlane, dite_eq_left h, C.eq_of_mem_doubleDisk h.choose_spec.1 i h.choose_spec.2 a]

lemma pushOut_eq (i : p ∈ C.patches) (a : x ∉ p.openDisk) (b : x ∈ p.doubleDisk) :
    p.pushOut x = radialClamp 1 x := by
 rw [p.retract_eq_self a, radialClamp_eq_self one_pos (C.norm_lt_one i b).le]

lemma retractPlane_openPlane (x : ℂ) (i : x ∈ C.closedPlane) :
    C.retractPlane x = radialClamp 1 x := by
 dsimp[retractPlane]
 split
 next e => exact C.pushOut_eq e.choose_spec.1 (DiskPatch.notMem_openDisk_iff .. |>.mpr (C.mem_closedPlane.mp i _ e.choose_spec.1))
              e.choose_spec.2
 rfl

lemma retractPlane_planarRegion {x} (i : x ∈ C.planarRegion) : C.retractPlane x = x :=
  (C.retractPlane_openPlane _ i.2).trans (radialClamp_eq_self one_pos (mem_closedUnitDisk.mp i.1))

lemma retractPlane_in (i : x ∉ C.punctures) : C.retractPlane x ∈ C.planarRegion := by
 by_cases a : x ∈ C.closedPlane
 · rcases le_total ‖x‖ 1 with k|k
   · have j : x ∈ C.planarRegion := ⟨mem_closedUnitDisk.mpr k, a⟩
     exact (C.retractPlane_planarRegion j).symm ▸ j
   rw [C.retractPlane_openPlane _ a]
   exact C.planarRegion_side (mem_unitCircleSet.mpr (radialClamp_act one_pos k))

 obtain ⟨p, w, g⟩ := mem_iUnion₂.mp (notMem_compl_iff.mp a)
 have b := p.openDisk_subset_closedDisk g
 rw [C.retractPlane_at w (p.closedDisk_doubleDisk b)]
 obtain ⟨_, m, f⟩ := p.retract_mem b (fun r => i ⟨_, w, r.symm⟩)
 rw[←f]
 exact C.patch_circle_mem w m

lemma retractPlane_cont : ContinuousOn C.retractPlane C.puncturesᶜ := by
 intro x i
 by_cases a : ∃p ∈ C.patches, x ∈ p.closedDisk
 · obtain ⟨p, w, d⟩ := a
   let k := p.injectiveRegularOn _ |>.image (@isOpen_ball ℂ _ (0 : ℂ) 2)
   have s : p.chart '' ball 0 2 ⊆ p.doubleDisk := image_mono ball_subset_closedBall
   obtain ⟨y, z, rfl⟩ := d
   let h := k.mem_nhds (mem_image_of_mem p.chart (mem_ball_zero_iff.mpr
       ((mem_closedUnitDisk.mp z).trans_lt one_lt_two)))
   exact ((p.cont_pushOut (fun q => i ⟨_, w, q.symm⟩)).congr
      (mem_of_superset h (fun _ j => (C.retractPlane_at w (s j)).symm))).continuousWithinAt

 have h := (C.finite.isCompact_biUnion (fun p _ => show IsCompact p.closedDisk from
      isCompact_closedUnitDisk.image p.cont_chart)).isClosed.isOpen_compl.mem_nhds (show x∈_ from fun g=>a (by obtain ⟨p,i,f⟩:=mem_iUnion₂.mp g; exact ⟨p,i,f⟩))
 refine ((cont_radialClamp one_pos).continuousAt.congr ?_).continuousWithinAt
 filter_upwards[h] with y i
 exact (C.retractPlane_openPlane _ (fun g => i
       ((iUnion₂_mono fun p _ => DiskPatch.openDisk_subset_closedDisk p) g))).symm

end PuncturedDisk

lemma finite_thinComplement (A : Set ℂ) (F : A.Finite) : ThinComplement Aᶜ univ univ := by
 refine ⟨F.isClosed.isOpen_compl, isOpen_univ, subset_univ _, fun x e _ => ?_,
     0, by simp [SmoothDimLE.empty], by simp⟩
 let L := Complex.equivRealProdCLM
 let a : ℂ→ℂ := fun y => y-x
 let b : RegularAt a x := by
   have h : SmoothInverseAt a (·+x) x :=
     ⟨⟨by unfold a;fun_prop, by fun_prop, Eventually.of_forall fun _ => sub_add_cancel ..⟩,
       Eventually.of_forall fun _ => add_sub_cancel_right ..⟩
   exact h.regularAt
 let t := b.compWith (RegularAt.lin L _)
 refine ⟨_, t.smoothAt, t.surjectiveDeriv, by rw[comp_apply]; show L (x-x) = 0;rw[sub_self, map_zero], ?_⟩
 filter_upwards[(show (A \ {x}).Finite from F.sdiff).isClosed.isOpen_compl.mem_nhds (x := x)
     (by simp)] with y i
 rw[notMem_compl_iff, comp_apply, map_eq_zero_iff _ L.injective,
    show a y = y-x from rfl, sub_eq_zero]
 exact ⟨fun h => Classical.byContradiction fun n => i ⟨h, n⟩, by rintro rfl; exact notMem_compl_iff.mp e.2⟩

namespace PuncturedDisk
variable (C : PuncturedDisk) {G : Type} [Group G]

lemma planarRegion_trivialOnLoops {H : (Time→ℂ)→G}
 (h : PathCharacter C.planarRegion H)
 (s : ∀p ∈ C.patches, TrivialOnLoops H p.circle) :
 TrivialOnLoops H C.planarRegion := by
 have q := h.pullback C.retractPlane_cont (fun _ i => C.retractPlane_in i)
 have w : TrivialOnLoops _ _ :=
   trivialOnLoops_of_meridians q (finite_thinComplement _ C.finite_punctures)
     (convex_killsLoops convex_univ)
   (by intro x i _
       obtain ⟨p, a, rfl⟩ := notMem_compl_iff.mp i.2
       refine ⟨_, p.openDisk_open.mem_nhds p.center_mem_openDisk, ?_⟩
       intro y u e
       refine s p a (u.comp_right (C.retractPlane_cont.mono inter_subset_left) ?_)
         (congr_arg C.retractPlane e)
       intro z j
       have b := p.openDisk_subset_closedDisk j.2
       rw [C.retractPlane_at a (p.closedDisk_doubleDisk b)]
       exact p.retract_mem b (fun f => j.1 ⟨p, a, f.symm⟩))
 intro y u e
 have v := w (u.mono (fun _ i => C.notMem_punctures_of_closedPlane i.2)) e
 simpa only [comp_def, C.retractPlane_planarRegion (u.mem _)] using v

variable {H : (Time→C.Surface)→G}

def AxesCommute (H : (Time→C.Surface)→G) :=
 ∀p∈C.patches,Commute (H (circleLoop (C.axisLoop p .first))) (H (circleLoop (C.axisLoop p .second)))

lemma planarRegion_cont : ContinuousOn C.planarChart C.planarRegion :=
  C.regular_planarChart.cont.mono C.planarRegion_subset

lemma cycle_trivialTransport (h : PathCharacter C.surfaceRegion H) (a : C.AxesCommute H) :
 TrivialOnLoops (fun p => H (C.planarChart ∘ p)) C.planarRegion := by
 apply C.planarRegion_trivialOnLoops (h.pullback C.planarRegion_cont (fun _ => C.maps_planarRegion))
 intro p i l j d
 have m :=
   h.pullback ((C.regular_torusChart i).cont.mono puncturedTorus_sub) (fun _ => C.collar_mem i _)
 let b := centerPatch.chart ∘ p.inverse.chart
 have t := trivialOnLoops_puncturedSquare m (a p i)
      (j.comp_right ((centerPatch.cont_chart.comp p.inverse.cont_chart).continuousOn) (fun {x} w => by
           have n := DiskPatch.mem_image.mp w
           have e := mem_image_of_mem centerPatch.chart n
           exact ⟨openSquare_subset (torus_seam_subset e), centerPatch.circle_notMem_openDisk e⟩ :
          MapsTo b p.circle puncturedSquare))
      (congr_arg b d)
 have u : C.torusChart p ∘torusParam∘ (b∘l) = C.planarChart∘l := by
    funext z
    exact (C.agrees_on_circle i (DiskPatch.mem_image.mp (j.mem z))).symm.trans
       (congr_arg C.planarChart (p.chart_inverse ..))
 exact (congr_arg H u).symm.trans t

def boundaryLoop : UnitCircle→C.Surface := circleRestriction C.planarChart

lemma boundaryLoop_mem (u : UnitCircle) : C.boundaryLoop u ∈ C.surfaceRegion :=
  C.maps_planarRegion (C.planarRegion_side u.prop)

@[fun_prop] lemma boundaryLoop_cont : Continuous C.boundaryLoop :=
  C.planarRegion_cont.comp_continuous continuous_subtype_val
    (fun u => C.planarRegion_side u.prop)

lemma boundary_trivial_of_commute (h : PathCharacter C.surfaceRegion H) (a : C.AxesCommute H) :
    H (circleLoop C.boundaryLoop) = 1 :=
 C.cycle_trivialTransport h a (p := circleLoop Subtype.val)
    (ContinuousInto.circleParam ⟨continuous_subtype_val, fun u => C.planarRegion_side u.prop⟩)
    (by simp[circleLoop])

variable {X : Type} [TopologicalSpace X] {f : C.Surface→X} {U : Set X}

lemma boundaryLoop_in (c : ContinuousOn f C.surfaceRegion) (m : MapsTo f C.surfaceRegion U) :
    ContinuousInto (f∘ C.boundaryLoop) U :=
 ContinuousInto.comp_right ⟨C.boundaryLoop_cont, C.boundaryLoop_mem⟩ c m

lemma cycle_boundsIn (c : ContinuousOn f C.surfaceRegion) (m : MapsTo f C.surfaceRegion U)
    (i : ∀p ∈ C.patches, ∃r, BoundsIn U (f ∘ C.axisLoop p r)) : BoundsIn U (f∘C.boundaryLoop) := by
 refine ⟨C.boundaryLoop_in c m, fun H h => C.boundary_trivial_of_commute (h.pullback c m) ?_⟩
 intro p j
 obtain ⟨r, k⟩ := i p j
 unfold circleLoop
 simp only [←comp_assoc]
 have x := k.trivialTransport _ h;unfold circleLoop at x
 cases r <;> rw[x]
 · exact Commute.one_left _
 exact Commute.one_right _

end PuncturedDisk

end

end OAI.Geometry.DifferentialTopology.Surgery
