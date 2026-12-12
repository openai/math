import OAI.Geometry.DifferentialTopology.Surgery.FingerArcs

/-!
A cutoff displaces one sheet along a finger arc. Local coordinates detect the new transverse
crossings and parallel paths avoid the axis.
-/

/-! Height of the displaced sheet. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

def normalAxisPoint (x : ℝ) : NormalSlice := ((x, 0), 0)

@[simp] lemma normalAxisPoint_eq_zero_iff {x : ℝ} : normalAxisPoint x = 0 ↔ x = 0 := by
  simp[normalAxisPoint]

@[fun_prop] lemma smoothAt_normalAxisPoint (x : ℝ) : SmoothAt normalAxisPoint x := by
  unfold normalAxisPoint;fun_prop

@[fun_prop] lemma cont_normalAxisPoint : Continuous normalAxisPoint :=
  continuous_iff_continuousAt.mpr
   fun x => (smoothAt_normalAxisPoint x).cont

variable {b : NormalSlice→ℝ} {s : ℝ}

def cutoffHeight (b : NormalSlice→ℝ) (t : ℝ) (v : NormalSlice) := 1+b v*(t-1)

lemma cutoffHeight_smoothAt (d : SmoothCutoff b) (t : ℝ) (v : NormalSlice) :
    SmoothAt (cutoffHeight b t) v := by
 unfold cutoffHeight
 have := d.smoothAt v
 fun_prop

def cutoffOnAxis (b : NormalSlice→ℝ) (z : ℝ×ℝ) := cutoffHeight b z.1 (normalAxisPoint z.2)

lemma smoothAt_cutoffOnAxis (d : SmoothCutoff b) (p : ℝ×ℝ) : SmoothAt (cutoffOnAxis b) p := by
 unfold cutoffOnAxis cutoffHeight
 have := d.smoothAt (normalAxisPoint p.2)
 fun_prop

lemma cutoffHeight_surjectiveDeriv (d : SmoothCutoff b) {x : ℝ} (e : cutoffOnAxis b (s, x) = 0) :
 SurjectiveDeriv (cutoffOnAxis b) (s, x) := by
 have i:b (normalAxisPoint x)≠0:=fun r=>by simp[cutoffOnAxis,cutoffHeight,r] at e

 rw [SurjectiveDeriv.iff_surjective]
 intro w
 refine ⟨(w/b (normalAxisPoint x), 0), ?_⟩
 rw[←d_left (smoothAt_cutoffOnAxis d (s, x))]
 simp [cutoffOnAxis, cutoffHeight, ambientDerivProc]
 rw [tangentProj_euclidean]
 change b _ * (w / b _) = w
 exact mul_div_cancel₀ _ i

lemma cutoffHeight_neg (d : SmoothCutoff b) {A : Set ℝ} (n : A∈𝓝 (0 : ℝ)) :
 ∃t ∈ A, t < 0 ∧ ∀x, cutoffHeight b t (normalAxisPoint x) = 0→RegularAt
   (cutoffHeight b t∘normalAxisPoint) x := by
 obtain ⟨p, n, u⟩ := Metric.mem_nhds_iff.mp n
 let F := 𝓝 (-p/2) ⊓ haarAE ℝ
 have c:(-p/2)∈ball (0:ℝ) p:=by rw[mem_ball,Real.dist_eq,abs_lt];constructor<;>linarith
 have w : ∀ᶠt in F, (t ∈ ball 0 p ∧ t < 0) :=
    Eventually.filter_mono (show F≤𝓝 (-p/2) from inf_le_left)
       ((isOpen_ball.eventually_mem c).and (gt_mem_nhds (by linarith : -p/2 < 0)))
 obtain ⟨t, ⟨i, j⟩, q⟩ :=
   (w.and ((parametric_sard (cutoffOnAxis b)).filter_mono (show F ≤ _ from inf_le_right))).exists
 refine ⟨t, u i, j, fun x e => ?_⟩
 have r :=
   q x (by simp[localDim_low]) e (smoothAt_cutoffOnAxis d _) (cutoffHeight_surjectiveDeriv d e)
 have s : SmoothAt (cutoffHeight b t∘normalAxisPoint) x := (smoothAt_cutoffOnAxis d (t, x)).right
 exact ⟨⟨s, (injectiveDeriv_iff_surjectiveDeriv s (by simp[localDim_low])).2 r⟩, r⟩

structure AdmissibleHeight (o : FingerChart X) (c : NormalSlice→ℝ) : Prop where
 smoothAt : ∀w, SmoothAt c w
 mem : ∀w, c w ∈ o.interval
 le_one : ∀w, c w ≤ 1

structure FingerDisplacement (X : Type)[TopologicalSpace X] where
 height : NormalSlice→ℝ
 homeo : X≃ₜX

structure CrossingDisplacement (o : FingerChart X) (p : FingerDisplacement X) :
    Prop extends AdmissibleHeight o p.height where
 neg : p.height 0 < 0
 regular_zero : ∀x, p.height (normalAxisPoint x) = 0→RegularAt (p.height∘normalAxisPoint) x
 isotopic : AmbientIsotopic p.homeo o.image
 displaces : ∀w ∈ ball 0 o.radius, p.homeo (o.chart (1, w)) = o.chart (p.height w, w)

structure LocalizedDisplacement (o : FingerChart X) (p : FingerDisplacement X) (D : Set X) (x : ℝ) :
    Prop
   extends CrossingDisplacement o p where
 stationary : p.height (normalAxisPoint x) = 1
 support_subset : ∀w ∈ ball 0 o.radius, p.height w ≠ 1 → o.chart (1, w) ∈ D ∧ o.chart (p.height w, w) ∈ D

variable {o : FingerChart X} {D : Set X} {x : ℝ}

lemma cutoffHeight_icc (d : SmoothCutoff b) (h : s < 0) (w : NormalSlice) :
   cutoffHeight b s w ∈ Icc s 1 :=
   ⟨by unfold cutoffHeight;nlinarith[(d.range_subset w).2],
    by unfold cutoffHeight;nlinarith[(d.range_subset w).1]⟩

lemma IsFingerChart.exists_localized_displacement (i : IsFingerChart o)
    (v : D∈𝓝ˢ (axisImage o.chart)) (n : x ≠ 0) :
  ∃p, LocalizedDisplacement o p D x := by
  have y : (o.domain∩o.chart ⁻¹' D)∈𝓝ˢ fingerAxis := inter_mem
     (i.isOpen_domain.mem_nhdsSet.mpr i.axis_subset)
     (mem_nhdsSet_iff_forall.mpr fun t j => (i.regular.regularAt _ (i.axis_subset j)).smoothAt.cont
        (mem_nhdsSet_iff_forall.mp v _ (mem_image_of_mem _ j)))
  obtain ⟨A, W, a, r, b, l, u, _, q⟩ := exists_tubular_box (i.regular.mono i.axis_subset) y
  obtain ⟨c, h, w, d⟩ :=
    exists_smoothCutoff (p := fun t => t ∈ W ∧ t ≠ normalAxisPoint x) isCompact_singleton
      (by rintro _ (rfl:_=(0:NormalSlice));exact
        (b.eventually_mem u).and (eventually_ne_nhds (Ne.symm (mt normalAxisPoint_eq_zero_iff.mp n))))
  rw[nhdsSet_singleton] at w
  obtain ⟨T, g, k, p⟩ := cutoffHeight_neg h (a.mem_nhds (l zero_mem_timeInterval))
  obtain ⟨f, K, s, t, j, m, _⟩ := lift_isotopy_prod a r (l one_mem_timeInterval) g h
        (fun _ i => (d _ i).1)

  have a' (x : NormalSlice) : cutoffHeight c T x ∈ A :=
     r.ordConnected.out g (l one_mem_timeInterval) (cutoffHeight_icc h k x)
  obtain ⟨u', _, y', z', _⟩ := j.transfer i.regular i.isOpen_domain s
      ((t.trans q).trans inter_subset_left)
  obtain ⟨e, j', f'⟩ := y' _ one_mem_timeInterval
  have z (w : NormalSlice)(d' : cutoffHeight c T w ≠ 1) : w ∈ W ∧ w ≠ normalAxisPoint x :=
     d w (subset_closure (show c w ≠ 0 from
       fun r=>d' (by simp [cutoffHeight,r])))
  refine ⟨⟨cutoffHeight c T, e⟩, ⟨⟨⟨cutoffHeight_smoothAt h T,
    fun x => (q (a := (cutoffHeight c T x, 0)) ⟨a' x, u⟩).1.1,
    fun x => (cutoffHeight_icc h k x).2⟩, ?_, p, j', ?_⟩,
    by_contra fun l => (z _ l).2 rfl,
    fun w _ L => ⟨(q ⟨l one_mem_timeInterval, (z _ L).1⟩).2, (q ⟨a' w, (z _ L).1⟩).2⟩⟩⟩
  · change cutoffHeight c T 0 < 0
    unfold cutoffHeight
    rw[w.self_of_nhds]
    linarith
  intro v g
  change e _ = o.chart (cutoffHeight _ _ v, v)
  rw[f', z' _ one_mem_timeInterval _ ⟨i.contains_axis one_mem_timeInterval, g⟩, m, one_mul]
  rfl

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Chord relations through a new double point. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

def crossingCoords (c : NormalSlice→ℝ) (p : FingerModel) : RealPlane×RealPlane :=
   ((p.1, p.2.1.2), (p.1-c p.2, p.2.2))

variable {c : NormalSlice→ℝ} {x : ℝ}

lemma crossingCoords_regularAt (t : ℝ)
 (k : SmoothAt c (normalAxisPoint x))(a : RegularAt (c∘normalAxisPoint) x) :
   RegularAt (crossingCoords c) (t, normalAxisPoint x) := by

 have : SmoothAt c (t, normalAxisPoint x).2 := k
 apply ImmersionAt.regular_of_dim _ (by simp only[crossingCoords, localDim_low]; simp)
 refine ⟨by unfold crossingCoords;fun_prop, ?_⟩
 rintro ⟨d, ⟨u, b⟩, e⟩ _ h
 unfold crossingCoords at h
 simp only[ambientDerivProc] at h
 simp only [normalAxisPoint, tangentProj_euclidean] at h

 change ((d, b), (d-ambientDeriv c (normalAxisPoint x) ((u, b), e), e)) = ((0, 0), (0, 0)) at h

 simp only [Prod.mk.injEq] at h
 obtain ⟨⟨rfl, rfl⟩, h, rfl⟩ := h
 have p : u = 0 := a.injectiveDeriv _ (by simp[tangent_low]) (by
    rw[d_comp (smoothAt_normalAxisPoint x) k]

    have w : ambientDeriv normalAxisPoint x u = ((u, 0), 0) := by
      change ambientDeriv (fun x : ℝ => ((x, (0 : ℝ)), (0 : ℝ))) x u = _
      simp[ambientDerivProc, tangentProj_euclidean]
    rw[w]
    exact (sub_eq_zero.mp h).symm)
 rw[p];rfl

lemma crossingCoords_fst_zero {p : FingerModel} : (crossingCoords c p).1 = 0 ↔ p ∈ fixedPlane :=
  initialCoords_iff

lemma crossingCoords_snd_zero {p : FingerModel} : (crossingCoords c p).2 = 0 ↔ p ∈ shiftedPlane c :=
  displacedCoords_iff

structure FingerCrossing (o : FingerChart X) (c : NormalSlice→ℝ) (U : Set X) : Prop
 extends IsFingerChart o, AdmissibleHeight o c where
 isOpen_complement : IsOpen U
 sheets_eq : ∀p ∈ o.domain, o.chart p ∉ U ↔ p ∈ fixedPlane∪shiftedPlane c

variable {U : Set X} {o : FingerChart X} {p : FingerModel}

variable {G : Type} [Group G] {H : (Time→X)→G}

lemma FingerCrossing.locally_abelian (n : FingerCrossing o c U)
 (i : p ∈ o.domain)(j : p ∈ fixedPlane)(k : p ∈ shiftedPlane c)
 (h : PathCharacter U H)
 (a : RegularAt (crossingCoords c) p) :
 ∃ W, IsOpen W ∧ o.chart p ∈ W ∧ AbelianTransport (U∩W) H := by
 obtain ⟨r, b⟩ := (n.regular.regularAt _ i).smoothInverseAt
 refine locally_abelian_of_crossing h (b.flip.regularAt.compWith (b.left_apply.symm ▸ a)) ?_ ?_
 · rw[comp_apply, b.left_apply]
   exact Prod.ext (crossingCoords_fst_zero.mpr j) (crossingCoords_snd_zero.mpr k)
 · filter_upwards[b.right, b.smooth_inverse.cont.eventually
     (n.isOpen_domain.eventually_mem (b.left_apply.symm ▸ i))] with x y z
   have e := n.sheets_eq _ z
   rw[show o.chart (r x) = x from y] at e
   simpa only[realAxesComplement, comp_apply, mem_ofPred_eq, crossingCoords_fst_zero,
       crossingCoords_snd_zero, ne_eq] using by
        simpa only[mem_union, not_or, not_not] using not_congr e

lemma hasNormalPatch_of_chart {g : FingerModel→X} {d : FingerModel→RealPlane×RealPlane}
 (i : RegularAt g p)(j : RegularAt d p)
 (l : (d p).2 = 0)
 (e : ∀ᶠq in 𝓝 p, g q ∉ U ↔ (d q).2 = 0) :
 HasNormalPatch U (g p) := by
 obtain ⟨r, a⟩ := j.smoothInverseAt
 have y : d p = ((d p).1, 0) := Prod.ext rfl l
 have p' : RegularAt (g∘r) (d p) := a.flip.regularAt.compWith (a.left_apply.symm ▸ i)
 have e' : ∀ᶠv in 𝓝 (d p), (g∘r) v ∉ U ↔ v.2 = 0 :=
   ((a.smooth_inverse.cont.eventually (a.left_apply.symm ▸ e)).and a.right).mono fun x z => by
      rw[comp_apply, z.1, show d (r x) = x from z.2]
 rw[y] at p' e'
 obtain ⟨A, B, k, n, _⟩ := normalDiskChart_of_chart p' e' (show univ∈𝓝 _ from univ_mem)
 exact ⟨patchImage (g∘r) A B, ⟨((d p).1, 0), ⟨mem_of_mem_nhds k,
         n.zero_mem⟩, by rw[←y, comp_apply, a.left_apply]⟩, n.isNormalPatch⟩

lemma FingerCrossing.initialCoords_wall (n : FingerCrossing o c U)
 (i : p ∈ o.domain)(j : p ∈ fixedPlane)(d : p ∉ shiftedPlane c) : HasNormalPatch U (o.chart p) := by
 refine hasNormalPatch_of_chart (n.regular.regularAt _ i) (initialCoords_regularAt p)
   (initialCoords_iff.mpr j) ?_
 filter_upwards [n.isOpen_domain.eventually_mem i,
     ((displacedCoords_regularAt p (n.smoothAt p.2)).smoothAt.cont.snd.eventually
      (eventually_ne_nhds (mt displacedCoords_iff.mp d)))] with w z e
 rw[n.sheets_eq _ z, mem_union, initialCoords_iff, or_iff_left (mt displacedCoords_iff.mpr e)]

lemma FingerCrossing.displacedCoords_wall (n : FingerCrossing o c U)
 (i : p ∈ o.domain)(j : p ∈ shiftedPlane c)(d : p ∉ fixedPlane) : HasNormalPatch U (o.chart p) := by
 refine hasNormalPatch_of_chart (n.regular.regularAt _ i) (displacedCoords_regularAt p
     (n.smoothAt p.2)) (displacedCoords_iff.mpr j) ?_
 filter_upwards[n.isOpen_domain.eventually_mem i,
     ((initialCoords_regularAt p).smoothAt.cont.snd.eventually
    (eventually_ne_nhds (mt initialCoords_iff.mp d)))] with w z e
 rw[n.sheets_eq _ z, mem_union, displacedCoords_iff, or_iff_right (mt initialCoords_iff.mpr e)]

end

end OAI.Geometry.DifferentialTopology.Surgery

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X A B : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace A] [SmoothRetract A] [TopologicalSpace B]
   [SmoothRetract B]

lemma immersionAt_cancel {f : A→B} {g : B→X} {y : A} (b : SmoothAt f y) (c : SmoothAt g (f y))
  (a : ImmersionAt (g∘f) y) : ImmersionAt f y :=
    ⟨b, fun v i w => a.injectiveDeriv v i (by rw[d_comp b c, w, map_zero])⟩

variable {a : A} {b : B} {f : A→X} {g : B→X}

lemma along_snd {f : A→RealPlane×RealPlane}
  (s : ImmersionAt f a)(e : ∀ᶠv in 𝓝 a, (f v).1 = 0) :
  ImmersionAt (Prod.snd∘f) a :=
 immersionAt_cancel (s.smoothAt.compWith (SmoothAt.snd _)) (g := fun t : RealPlane => (0, t))
    (by fun_prop) (s.congr (e.mono fun _ t => Prod.ext t.symm rfl))

lemma along_fst {f : A→RealPlane×RealPlane}
  (s : ImmersionAt f a)(e : ∀ᶠv in 𝓝 a, (f v).2 = 0) :
  ImmersionAt (Prod.fst∘f) a :=
 immersionAt_cancel (s.smoothAt.compWith (SmoothAt.fst _)) (g := fun t : RealPlane => (t, 0))
    (by fun_prop) (s.congr (e.mono fun _ t => Prod.ext rfl t.symm))

lemma transverse_of_axes {h : X→RealPlane×RealPlane}
 (s : ImmersionAt f a)(t : ImmersionAt g b)(e : f a = g b)(d : localDim a = 2)(p : localDim b = 2)
 (k : RegularAt h (f a))
 (l : ∀ᶠu in 𝓝 a, (h (f u)).1 = 0)
 (r : ∀ᶠv in 𝓝 b, (h (g v)).2 = 0) :
  TransverseAt f g a b := by
 obtain ⟨w, y⟩ := k.smoothInverseAt
 let j := h∘f
 let i := h∘g
 have u : RegularAt (Prod.snd∘j) a :=
    (along_snd (s.compWith k.toImmersionAt) l).regular_of_dim (d.trans (realPlane_d _).symm)
 have v : RegularAt (Prod.fst∘i) b :=
    (along_fst (t.compWith (e ▸ k.toImmersionAt)) r).regular_of_dim (p.trans (realPlane_d _).symm)
 let c := Prod.map (Prod.fst∘i) (Prod.snd∘j)
 have m : c (b, a) = h (f a) := Prod.ext (by change (h (g b)).1 = _;rw[e]) rfl
 have q := ((v.prodMap u).compWith (m.symm ▸ y.flip.regularAt)).transverse_axes.swap
 refine q.congr ?_ ?_

 · filter_upwards [l, s.smoothAt.cont.eventually y.left] with x h₀ g₀
   exact g₀.symm.trans (congr_arg w
      (Prod.ext (by change (h _).1=(h (g b)).1;rw[h₀,←e,l.self_of_nhds]) rfl))
 · filter_upwards [r, t.smoothAt.cont.eventually (e ▸ y.left)] with x h₀ g₀
   exact g₀.symm.trans (congr_arg w
      (Prod.ext rfl (by change (h _).2=(h (f a)).2;rw[h₀,e,r.self_of_nhds])))

variable {o : FingerChart X} {p : FingerDisplacement X} {q : FingerModel}

def chartImage (o : FingerChart X) (Z : Set FingerModel) : Set X := o.chart '' (o.domain ∩ Z)
omit [TopologicalSpace X] [SmoothRetract X] in lemma chartImage_subset {Z:Set FingerModel}:
   chartImage o Z ⊆ o.image := image_mono inter_subset_left

lemma IsFingerChart.mem_sheet_iff (i : IsFingerChart o) {Z : Set FingerModel}
   (e : q ∈ o.domain) : o.chart q ∈ chartImage o Z ↔ q ∈ Z :=
 ⟨fun ⟨_, t, r⟩ => (i.regular.inj t.1 e r) ▸ t.2,
   fun n => ⟨_, ⟨e, n⟩, rfl⟩⟩

lemma CrossingDisplacement.move (t : CrossingDisplacement o p)
   (m : IsFingerChart o) : chartImage o (shiftedPlane p.height) =
     p.homeo '' chartImage o movingPlane := by
 apply Subset.antisymm
 · rintro _ ⟨q, ⟨i, j⟩, rfl⟩
   exact ⟨_, ⟨(1, q.2), ⟨⟨m.contains_axis one_mem_timeInterval, i.2⟩, ⟨rfl, j.2⟩⟩, rfl⟩,
     (t.displaces _ i.2).trans (congr_arg o.chart (Prod.ext j.1.symm rfl))⟩
 rintro _ ⟨_, ⟨⟨x, z⟩, ⟨i, j⟩, rfl⟩, rfl⟩
 obtain rfl : x = 1 := j.1
 exact ⟨(p.height z, z), ⟨⟨t.mem _, i.2⟩, ⟨rfl, j.2⟩⟩, (t.displaces _ i.2).symm⟩

theorem CrossingDisplacement.transverse (k : CrossingDisplacement o p) (m : IsFingerChart o)
    (s : ImmersionAt f a)(t : ImmersionAt g b)(e : f a = g b)(d : localDim a = 2)(n : localDim b =
        2)
    (red : ∀ᶠu in 𝓝 a, f u ∈ chartImage o fixedPlane)
    (blue : ∀ᶠv in 𝓝 b, g v ∈ chartImage o (shiftedPlane p.height)) :
    TransverseAt f g a b := by
 obtain ⟨⟨r, ⟨x, y⟩, z⟩, ⟨i, j⟩, l⟩ := red.self_of_nhds
 have h := (m.mem_sheet_iff i).mp (show _ ∈ chartImage o (shiftedPlane p.height) from
   l.symm ▸ e.symm ▸ blue.self_of_nhds)
 obtain rfl : r = 0 := j.1
 obtain rfl : y = 0 := j.2
 obtain rfl : z = 0 := h.2
 obtain ⟨q, w⟩ := (m.regular.regularAt _ i).smoothInverseAt
 have c : RegularAt (crossingCoords p.height ∘ q) (f a) :=
    l ▸ w.flip.regularAt.compWith (w.left_apply.symm ▸ crossingCoords_regularAt 0 (k.smoothAt (normalAxisPoint x))
       (k.regular_zero x h.1.symm))

 have y : ∀ᶠu in 𝓝 (f a), ∀ {Z}, u ∈ chartImage o Z→q u ∈ Z := by
   rw[←l]
   filter_upwards [w.smooth_inverse.cont.eventually
       (w.left_apply.symm ▸ m.isOpen_domain.eventually_mem i),
         w.right] with u v r _ z
   exact (m.mem_sheet_iff v).1 ((show o.chart (q u) = u from r).symm ▸ z)
 exact transverse_of_axes s t e d n c
    (((s.smoothAt.cont.eventually y).and red).mono fun _ z => crossingCoords_fst_zero.mpr (z.1 z.2))
    ((((t.smoothAt.cont.tendsto.mono_right (show 𝓝 (g b)≤𝓝 (f a) by rw[e])).eventually y).and blue).mono fun _ z => crossingCoords_snd_zero.mpr (z.1 z.2))

end

end OAI.Geometry.DifferentialTopology.Surgery

/-! Extend from the double point to an untouched chord. -/

namespace OAI.Geometry.DifferentialTopology.Surgery

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

def displacedPath (o : FingerChart X) (c : NormalSlice→ℝ) (x : ℝ) : Time→X :=
 fun t => o.chart (t.val * c (normalAxisPoint x), normalAxisPoint x)

def parallelPath (o : FingerChart X) : ℝ→Time→X := displacedPath o (fun _ => 1)

omit [SmoothRetract X] [TopologicalSpace X] in lemma displacedPath_eq_parallel {c:NormalSlice→ℝ}{x:ℝ}(o:FingerChart X)
 (e : c (normalAxisPoint x) = 1) : displacedPath o c x = parallelPath o x := by
 ext
 simp [parallelPath, displacedPath, e]

def InNormalRadius (o : FingerChart X) (x : ℝ) := 0 ≤ x ∧ x < o.radius

variable {o : FingerChart X} {c : NormalSlice→ℝ} {U V R B P : Set X}
 {x : ℝ}
 {G : Type}[Group G]{H : (Time→X)→G}

omit [TopologicalSpace X] [SmoothRetract X] in lemma InNormalRadius.near (r:InNormalRadius o x): normalAxisPoint x∈ball (0:NormalSlice) o.radius:=by
 rw[mem_ball, normalAxisPoint, Prod.dist_eq, Prod.dist_eq]
 simpa [max_lt_iff, abs_of_nonneg r.1] using (show
    (x < o.radius ∧ 0 < o.radius) ∧ 0 < o.radius from ⟨⟨r.2, r.1.trans_lt r.2⟩, r.1.trans_lt r.2⟩)

omit [TopologicalSpace X] [SmoothRetract X] in lemma InNormalRadius.mono {y:ℝ}(r:InNormalRadius o x)(i:y∈Icc 0 x):
  InNormalRadius o y := ⟨i.1, i.2.trans_lt r.2⟩

lemma FingerCrossing.graph_in_domain (n : FingerCrossing o c U)
   (r : InNormalRadius o x)(t : Time) :
    (t.val*c (normalAxisPoint x), normalAxisPoint x) ∈ o.domain := by
   refine ⟨?_, r.near⟩
   by_cases i : 0 ≤ c (normalAxisPoint x)
   · exact n.preconnected.ordConnected.out (n.contains_axis zero_mem_timeInterval) (n.mem _)
        ⟨mul_nonneg t.prop.1 i, mul_le_of_le_one_left i t.prop.2⟩
   exact n.preconnected.ordConnected.out (n.mem _) (n.contains_axis zero_mem_timeInterval)
     ⟨le_trans (one_mul (c _)).symm.le
       (mul_le_mul_of_nonpos_right t.prop.2 (le_of_not_ge i)),
       mul_nonpos_of_nonneg_of_nonpos t.prop.1 (le_of_not_ge i)⟩

lemma FingerCrossing.cont (n : FingerCrossing o c U)
 (r : InNormalRadius o x) : ContinuousOn (uncurry (displacedPath o c)) (Icc 0 x×ˢuniv) := by
 have : Continuous c := continuous_iff_continuousAt.mpr fun x => (n.smoothAt x).cont
 exact n.regular.cont.comp
     (show ContinuousOn
        (fun p : ℝ×Time => (p.2.val*c (normalAxisPoint p.1), normalAxisPoint p.1))
        _ from by fun_prop)
     (fun _ j => n.graph_in_domain (r.mono j.1) _)

lemma FingerCrossing.regularChord (n : FingerCrossing o c U) (r : InNormalRadius o x)
    (e : c (normalAxisPoint x) ≠ 0) :
 RegularChord U (displacedPath o c x) := by
 have v : (0, normalAxisPoint x) ∈ o.domain := ⟨n.contains_axis zero_mem_timeInterval, r.near⟩
 have w : (c (normalAxisPoint x), normalAxisPoint x) ∈ o.domain := ⟨n.mem _, r.near⟩
 have a : (0, normalAxisPoint x) ∈ fixedPlane := ⟨rfl, rfl⟩
 have b : (c (normalAxisPoint x), normalAxisPoint x) ∈ shiftedPlane c := ⟨rfl, rfl⟩
 have y:displacedPath o c x 0=o.chart (0,normalAxisPoint x):=by simp[displacedPath]
 have z:displacedPath o c x 1=o.chart (c (normalAxisPoint x),normalAxisPoint x):=by simp[displacedPath]
 refine ⟨⟨(n.cont r).comp_continuous (f := fun t => (x, t)) (by fun_prop)
     (fun _ => ⟨⟨r.1, le_rfl⟩, trivial⟩),
     by rw[y];exact (n.sheets_eq _ v).mpr (.inl a),
     by rw[z];exact (n.sheets_eq _ w).mpr (.inr b),?_⟩,

     y.symm ▸ n.initialCoords_wall v a (fun i => e i.1.symm),
     z.symm ▸ n.displacedCoords_wall w b (fun i => e i.1)⟩
 intro t j
 by_contra h
 rcases (n.sheets_eq _ (n.graph_in_domain r t)).mp h with b|b
 · exact mul_ne_zero (show 0 < t.val from j.1).ne' e b.1
 exact (show t.val < 1 from j.2).ne (mul_right_cancel₀ e (b.1.trans (one_mul _).symm))

omit [SmoothRetract X] [TopologicalSpace X] in lemma AdmissibleHeight.exists_last_zero (m:AdmissibleHeight o c)
   (a : 0 ≤ x)(b : c (normalAxisPoint 0) < 0)(d : 0 < c (normalAxisPoint x)) :
 ∃r ∈ Icc 0 x, r < x ∧ c (normalAxisPoint r) = 0 ∧ ∀ y ∈ Ioc r x, c (normalAxisPoint y) ≠ 0 := by
  let f := c∘normalAxisPoint
  have s : Continuous c := continuous_iff_continuousAt.mpr fun x => (m.smoothAt x).cont
  have q : Continuous f := s.comp cont_normalAxisPoint
  obtain ⟨t, u, v⟩ := intermediate_value_Icc a q.continuousOn (show 0 ∈ Icc (f 0) (f x) from
      ⟨b.le, d.le⟩)
  obtain ⟨r, ⟨r₀, r₁⟩, y⟩ :=
    (isCompact_Icc.inter_right (isClosed_singleton.preimage q)).exists_isMaxOn
      ⟨t, u, show f t = 0 from v⟩ (f := id) continuousOn_id
  have p : r < x := lt_of_le_of_ne r₀.2 (by
     rintro rfl;exact d.ne' r₁)
  exact ⟨r, r₀, p, r₁, fun _ j e => not_le.mpr j.1 (y ⟨⟨r₀.1.trans j.1.le, j.2⟩, e⟩)⟩

lemma CrossingDisplacement.chordCommutes {p : FingerDisplacement X} (t : CrossingDisplacement o p)
    (n : FingerCrossing o p.height U)
  (i : InNormalRadius o x)(e : p.height (normalAxisPoint x) = 1)
  (h : PathCharacter U H) : ChordCommutes U H (parallelPath o x) := by
  have u : 0 < p.height (normalAxisPoint x) := e.symm ▸ zero_lt_one
  obtain ⟨r, r₀, k, a, d⟩ := t.exists_last_zero i.1 (by exact t.neg) u
  have s : Ioc r x ⊆ Icc 0 x := Ioc_subset_Icc_self.trans (Icc_subset_Icc_left r₀.1)
  have T : ∀y ∈ Ioc r x, RegularChord U (displacedPath o p.height y) :=
      fun _ j => n.regularChord (i.mono (s j)) (d _ j)
  let z : FingerModel := (0, normalAxisPoint r)
  have m : z ∈ o.domain := ⟨n.contains_axis zero_mem_timeInterval, (i.mono r₀).near⟩
  obtain ⟨W, O, Z, w⟩ := n.locally_abelian m ⟨rfl, rfl⟩ ⟨a.symm, rfl⟩ h
      (crossingCoords_regularAt _ (t.smoothAt _) (t.regular_zero _ a))
  have R :
      Tendsto (displacedPath o p.height) (𝓝[Icc 0 x] r) (compactOpenNhds univ
          (displacedPath o p.height r)) :=
    tendsto_compactOpenNhds (fun _ j => by rw[←nhdsWithin_prod_eq];exact n.cont i _ ⟨r₀, j⟩)

  have : NeBot (𝓝[Ioc r x] r) := mem_closure_iff_nhdsWithin_neBot.mp (by
      rw[closure_Ioc k.ne]
      exact ⟨le_rfl, k.le⟩)
  obtain ⟨y, J, M⟩ := (eventually_mem_nhdsWithin.and
    ((R.mono_left (nhdsWithin_mono r s)).eventually
      (compactOpenNhds_open isCompact_univ Subset.rfl O (by intro _ _;simpa [displacedPath,a])))).exists
  have E := w.belong h O (fun _ => M trivial) (T _ J).toAdmissibleChord
  have Q := (chordCommutes_along h n.isOpen_complement isPreconnected_Ioc
       ((n.cont i).mono (prod_mono s Subset.rfl)) T J ⟨k, le_rfl⟩).mp E
  rwa[displacedPath_eq_parallel o e] at Q

lemma FingerChart.Adapted.initialComplement (m : o.Adapted U V R B P)
  (u : IsOpen U) : FingerCrossing o (fun _ => 1) U :=
 ⟨m.toIsFingerChart, ⟨by fun_prop, fun _ => m.contains_axis one_mem_timeInterval, fun _ => le_rfl⟩,
   u, fun _ i => (m.admissible _ i).outside_iff⟩

lemma FingerChart.Adapted.axis_iff (m : o.Adapted U V R B P) (u : IsOpen U)
  (r : InNormalRadius o x)(h : PathCharacter U H) :
   ChordCommutes U H (parallelPath o x) ↔ ChordCommutes U H o.axis := by
 have n := m.initialComplement u
 have a : parallelPath o 0 = o.axis := by
    ext; simp[parallelPath, displacedPath, FingerChart.axis, axisPath, show normalAxisPoint 0 = 0 from rfl]
 rw [←a]
 exact chordCommutes_along h u isPreconnected_Icc (n.cont r) (fun _ i => n.regularChord
     (r.mono i) one_ne_zero)
    ⟨r.1, le_rfl⟩ ⟨le_rfl, r.1⟩

lemma IsFingerChart.side_range (m : IsFingerChart o)
  (r : InNormalRadius o x)(t : Time) :
  parallelPath o x t ∈ o.image :=
    ⟨(t.val*1, normalAxisPoint x), ⟨by simpa using m.contains_axis t.prop, r.near⟩, rfl⟩

lemma IsFingerChart.side_avoids (m : IsFingerChart o) (r : InNormalRadius o x) (n : x ≠ 0)
    (t : Time) :
    parallelPath o x t ∉ axisImage o.chart := by
 rintro ⟨q, i, e⟩
 have y := m.regular.inj (m.axis_subset i)
       (x₂ := (t.val*1, normalAxisPoint x)) ⟨by simpa using m.contains_axis t.prop, r.near⟩ e
 exact n (normalAxisPoint_eq_zero_iff.mp ((congr_arg Prod.snd y).symm.trans i.2))

end

end OAI.Geometry.DifferentialTopology.Surgery
