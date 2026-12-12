import OAI.Geometry.Skein.TorusSlopes.DiagonalCoordinates

/-!
A square chart in the torus band contains a single crossing and the arcs of its two smoothings.
-/

/-! In diagonal coordinates use prism square of radius 1/4. -/

namespace OAI.Geometry.Skein.TorusSlopes.CrossingResolution

noncomputable section

set_option backward.isDefEq.respectTransparency false

open ExoticSphere.Charge.Collar Manifold.TorusGluing Manifold.Gluing Manifold.Cutting
open Manifold.Surface hiding logPolar
open ExoticSphere.Decomposition FramedFamily FramedCurve Set Function Filter _root_.Topology
  ExoticSphere.Diagram
open scoped ContDiff

def edge : Interval := ⟨-(1/4), 1/4, by norm_num⟩

def box : Prism := ⟨edge, edge, edge⟩

def through (s : ℝ) (t : ℝ) : Solid := ((t, s*smoothedAbs t), 0)

def other (s : ℝ) (t : ℝ) : Solid := ((s*smoothedAbs t, t), 0)

def top (t : ℝ) : Solid := ((t, -t), bumpHeight t)

def bottom (t : ℝ) : Solid := ((t, t), 0)

def intervalParam (t : ℝ) := t/2 - 1/4

def reverseParam (t : ℝ) := -intervalParam t

def skeinDiagram : CrossingArcs where
  prism := box
  a := ![CrossingResolution.through 1 ∘ intervalParam, top ∘ intervalParam, other (-1) ∘ reverseParam]
  b := ![CrossingResolution.through (-1) ∘ intervalParam, bottom ∘ intervalParam, other 1 ∘ reverseParam]

lemma mem_edge {x} : x ∈ edge.cl ↔ |x| ≤ 1/4 := abs_le.symm

lemma mem_open {x} : x ∈ edge.op ↔ |x| < 1/4 := abs_lt.symm

lemma block_small {p} : p ∈ box.block ↔ Small (1/4) p := by
  change ((_ ∈ edge.cl ∧ _ ∈ edge.cl) ∧ _ ∈ edge.cl) ↔ _
  rw [mem_edge, mem_edge, mem_edge, and_assoc]; rfl

lemma small_center {p} (hp : Small (3/16) p) : p ∈ box.center :=
  ⟨⟨mem_open.mpr (hp.1.trans_lt (by norm_num)),
    mem_open.mpr (hp.2.1.trans_lt (by norm_num))⟩,
   mem_open.mpr (hp.2.2.trans_lt (by norm_num))⟩

def radius (p : Base) := max |p.1| |p.2|

lemma mem_base {p} : p ∈ box.base ↔ radius p ≤ 1/4 :=
  (mem_edge.and mem_edge).trans max_le_iff.symm

lemma mem_angleCoordinates {p} : p ∈ box.floor ↔ radius p < 1/4 :=
  (mem_open.and mem_open).trans max_lt_iff.symm

private structure StrokeArc (g : ℝ → Solid) : Prop where
  smooth (t) : SmoothAt R ambientSpace g t
  chart : (∀ t, (g t).1.1 = t) ∨ (∀ t, (g t).1.2 = t)
  bound (t) : radius (g t).1 ≤ max |t| (3/16)
  below (t) : |(g t).2| ≤ 1/16

private lemma smoothAtR {f : ℝ → ℝ} {t} (h : ContDiff ℝ ∞ f) : SmoothAt R R f t :=
  smoothAt_of_global h.contMDiff _

private lemma top_arc : StrokeArc top where
  smooth t :=
    ((smoothAtR contDiff_id).pair (smoothAtR contDiff_id.neg)).pair (smoothAtR smooth_bumpHeight)
  chart := Or.inl fun _ => rfl
  bound t := by
    simp only [radius, top, abs_neg, max_self]
    exact le_max_left ..
  below t := by
    rw [top, abs_of_nonneg (bumpHeight_bounds t).1]
    exact (bumpHeight_bounds t).2

private lemma bottom_arc : StrokeArc bottom where
  smooth t :=
    ((smoothAtR contDiff_id).pair (smoothAtR contDiff_id)).pair (smoothAtR contDiff_const)
  chart := Or.inl fun _ => rfl
  bound t := max_le (le_max_left ..) (le_max_left ..)
  below t := by norm_num [bottom]

private lemma signed_bound {s : ℝ} (hs : |s| = 1) (t : ℝ) :
    |s*smoothedAbs t| ≤ max |t| (3/16) := by
  rw [abs_mul, hs, one_mul, abs_of_pos (smoothedAbs_pos _)]
  exact smoothedAbs_max t

private lemma through_arc {s : ℝ} (hs : |s| = 1) : StrokeArc (CrossingResolution.through s) where
  smooth t :=
    ((smoothAtR contDiff_id).pair (smoothAtR (contDiff_const.mul smooth_smoothedAbs))).pair
      (smoothAtR contDiff_const)
  chart := Or.inl fun _ => rfl
  bound t := max_le (le_max_left ..) (signed_bound hs _)
  below t := by norm_num [CrossingResolution.through]

private lemma other_arc {s : ℝ} (hs : |s| = 1) : StrokeArc (other s) where
  smooth t :=
    ((smoothAtR (contDiff_const.mul smooth_smoothedAbs)).pair (smoothAtR contDiff_id)).pair
      (smoothAtR contDiff_const)
  chart := Or.inr fun _ => rfl
  bound t := max_le (signed_bound hs _) (le_max_left ..)
  below t := by norm_num [other]

private lemma StrokeArc.lower {g} (h : StrokeArc g) (t) : |t| ≤ radius (g t).1 := by
  rcases h.chart with h|h
  · rw [radius, h]; exact le_max_left ..
  · rw [radius, h]; exact le_max_right ..

private lemma StrokeArc.small {g} (h : StrokeArc g) {t r : ℝ}
    (ht : |t| ≤ r) (hr : 3/16 ≤ r) : Small r (g t) := by
  obtain ⟨hx, hy⟩ := max_le_iff.mp ((h.bound t).trans (max_le ht hr))
  exact ⟨hx, hy, (h.below t).trans ((by norm_num : (1 : ℝ)/16 ≤ 3/16).trans hr)⟩

lemma localDiffeoAt_walk (t) : LocalDiffeoAt R R intervalParam t :=
  (Manifold.Orientation.positive_real (f := intervalParam) (by unfold intervalParam; fun_prop)
    (by intro x; unfold intervalParam; norm_num)).regular t

lemma injective_walk : Injective intervalParam := by
  intro x y e; unfold intervalParam at e; linarith

private structure RegularParametrization (f : ℝ → ℝ) : Prop where
  localDiffeoAt (t) : LocalDiffeoAt R R f t
  inj : Injective f
  speed (t) : |f t| = |intervalParam t|

private lemma walk_pace : RegularParametrization intervalParam :=
  ⟨localDiffeoAt_walk, injective_walk, fun _ => rfl⟩

private lemma back_pace : RegularParametrization reverseParam where
  localDiffeoAt t :=
    (Manifold.Orientation.negative_real (f := reverseParam) (by unfold reverseParam intervalParam; fun_prop)
      (by intro x; unfold reverseParam intervalParam; norm_num)).regular t
  inj := neg_injective.comp injective_walk
  speed _ := abs_neg _

private lemma StrokeArc.proj {g} (h : StrokeArc g) :
    ∃ P : Base → ℝ, (∀ t, P (g t).1 = t) ∧ ∀ x, SmoothAt floorPlane R P x := by
  rcases h.chart with e|e
  · exact ⟨_, e, fun _ => smoothAt_fst⟩
  · exact ⟨_, e, fun _ => smoothAt_snd⟩

private lemma StrokeArc.elbow {g f} (h : StrokeArc g) (p : RegularParametrization f) :
    box.Elbow (g ∘ f) where
  smooth t _ := (h.smooth _).comp (p.localDiffeoAt t).smoothAt
  flat := by
    obtain ⟨P, e, s⟩ := h.proj
    have eq : P ∘ shadow (g ∘ f) = f := funext fun t => e _
    exact ⟨fun t _ => ImmersionAt.of_comp (C := R) (g := P)
        (eq.symm ▸ (p.localDiffeoAt t).immersionAt)
      ((h.smooth _).comp (p.localDiffeoAt t).smoothAt).fst (s _),
      (Injective.of_comp (f:=P) (by rw [eq]; exact p.inj)).injOn⟩
  maps := by
    rintro t ⟨l, r⟩
    have ht : |f t| ≤ 1/4 := by
      rw [p.speed, abs_le, intervalParam]
      exact ⟨by linarith, by linarith⟩
    exact mem_base.mpr ((h.bound _).trans (max_le ht (by norm_num)))
  inner := by
    rintro t ⟨l, r⟩
    have ht : |f t| < 1/4 := by
      rw [p.speed, abs_lt, intervalParam]
      exact ⟨by linarith, by linarith⟩
    exact mem_angleCoordinates.mpr ((h.bound _).trans_lt (max_lt ht (by norm_num)))
  left he := by
    have hf := (h.lower (f 0)).trans_lt (mem_angleCoordinates.mp he)
    rw [p.speed] at hf
    norm_num [intervalParam] at hf
  right he := by
    have hf := (h.lower (f 1)).trans_lt (mem_angleCoordinates.mp he)
    rw [p.speed] at hf
    norm_num [intervalParam] at hf
  height t _ := mem_open.mpr ((h.below _).trans_lt (by norm_num))

private lemma proper : skeinDiagram.Proper where
  «over» i := by
    fin_cases i
    · exact (through_arc (s := 1) (by simp)).elbow walk_pace
    · exact top_arc.elbow walk_pace
    · exact (other_arc (s := -1) (by simp)).elbow back_pace
  under i := by
    fin_cases i
    · exact (through_arc (s := -1) (by simp)).elbow walk_pace
    · exact bottom_arc.elbow walk_pace
    · exact (other_arc (s := 1) (by simp)).elbow back_pace
  separate i hi := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨t, -, rfl⟩ ⟨u, -, e⟩
    fin_cases i
    · have k : -1 * smoothedAbs (intervalParam u) = 1 * smoothedAbs (intervalParam t) :=
        congrArg Prod.snd e
      linarith [smoothedAbs_pos (intervalParam u), smoothedAbs_pos (intervalParam t)]
    · exact hi rfl
    · have k : 1 * smoothedAbs (reverseParam u) = -1 * smoothedAbs (reverseParam t) :=
        congrArg Prod.fst e
      linarith [smoothedAbs_pos (reverseParam u), smoothedAbs_pos (reverseParam t)]
  cross := by
    have m : (1/2:ℝ) ∈ Ioo 0 1 := by norm_num
    have z : intervalParam (1/2) = 0 := by norm_num [intervalParam]
    refine ⟨_, m, _, m, ?_, ?_, ?_⟩
    · intro r _ s _
      change ((intervalParam r, -intervalParam r) = (intervalParam s, intervalParam s)) ↔ _
      rw [Prod.mk.injEq]
      unfold intervalParam
      constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    · change 0 < bumpHeight (intervalParam (1/2))
      rw [z, bumpHeight_zero]; norm_num
    · have d : HasDerivAt intervalParam (1/2) (1/2) :=
        ((hasDerivAt_id' _).div_const _).sub_const _
      have a : vel (skeinDiagram.a 1) (1/2) = (1/2, -(1/2)) :=
        (d.prodMk d.neg).deriv
      have b : vel (skeinDiagram.b 1) (1/2) = (1/2, 1/2) :=
        (d.prodMk d).deriv
      rw [a, b]
      norm_num [det]
  later := by
    change CrossingResolution.through 1 (intervalParam 0) = top (intervalParam 0) ∧
      CrossingResolution.through 1 (intervalParam 1) = bottom (intervalParam 1) ∧
      CrossingResolution.through (-1) (intervalParam 0) = bottom (intervalParam 0) ∧ CrossingResolution.through (-1) (intervalParam 1) = top (intervalParam 1)
    norm_num [top, bottom, CrossingResolution.through, intervalParam,
      smoothedAbs_out (t := 1/4) (by norm_num), smoothedAbs_out (t := -(1/4)) (by norm_num),
      bumpHeight_out (t:=1/4) (by norm_num), bumpHeight_out (t:=-(1/4)) (by norm_num)]
  earlier := by
    change other (-1) (reverseParam 0) = top (intervalParam 0) ∧ other (-1) (reverseParam 1) =
      bottom (intervalParam 0) ∧
      other 1 (reverseParam 0) = bottom (intervalParam 1) ∧ other 1 (reverseParam 1) = top (intervalParam 1)
    norm_num [top, bottom, other, reverseParam, intervalParam,
      smoothedAbs_out (t := 1/4) (by norm_num), smoothedAbs_out (t := -(1/4)) (by norm_num),
      bumpHeight_out (t:=1/4) (by norm_num), bumpHeight_out (t:=-(1/4)) (by norm_num)]

def curves : Fin 3 → (ℝ → Solid) × (ℝ → Solid) :=
  ![(CrossingResolution.through 1, CrossingResolution.through (-1)), (top, bottom),
      (other (-1), other 1)]

def path (r : ℝ) (i : Fin 3) : Set Solid :=
  (curves i).1 '' {t | |t| ≤ r} ∪ (curves i).2 '' {t | |t| ≤ r}

def curveSet (i : Fin 3) : Set thickenedTorus.X :=
  localChart '' path (1/2) i

private lemma curves_arc (i) : StrokeArc (curves i).1 ∧ StrokeArc (curves i).2 := by
  fin_cases i
  · exact ⟨through_arc (s := 1) (by simp), through_arc (s := -1) (by simp)⟩
  · exact ⟨top_arc, bottom_arc⟩
  · exact ⟨other_arc (s := -1) (by simp), other_arc (s := 1) (by simp)⟩

lemma path_small {r i p} (hr : 3/16 ≤ r) (hp : p ∈ path r i) : Small r p := by
  rcases hp with ⟨t,ht,rfl⟩|⟨t,ht,rfl⟩
  · exact (curves_arc i).1.small ht hr
  · exact (curves_arc i).2.small ht hr

lemma path_extend {p} (hp : p ∈ box.block) (i) :
    p ∈ path (1/2) i ↔ p ∈ path (1/4) i := by
  have small : radius p.1 ≤ 1/4 := mem_base.mp hp.1
  constructor
  · rintro (⟨t,-,rfl⟩|⟨t,-,rfl⟩)
    · exact Or.inl ⟨t, ((curves_arc i).1.lower t).trans small, rfl⟩
    · exact Or.inr ⟨t, ((curves_arc i).2.lower t).trans small, rfl⟩
  · have sub : {t : ℝ | |t| ≤ 1/4} ⊆ {t | |t| ≤ 1/2} :=
      fun t ht => le_trans (show |t| ≤ 1/4 from ht) (by norm_num : (1:ℝ)/4 ≤ 1/2)
    exact fun h => union_subset_union (image_mono sub) (image_mono sub) h

lemma walk_image : intervalParam '' seg = {t | |t| ≤ 1/4} := by
  ext x
  rw [mem_ofPred, abs_le]
  constructor
  · rintro ⟨t, ⟨l, r⟩, rfl⟩
    unfold intervalParam
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨l, r⟩
    exact ⟨2*x+1/2, ⟨by linarith, by linarith⟩, by unfold intervalParam; ring⟩

lemma back_image : reverseParam '' seg = {t | |t| ≤ 1/4} := by
  ext x
  rw [mem_ofPred, abs_le]
  constructor
  · rintro ⟨t, ⟨l, r⟩, rfl⟩
    unfold reverseParam intervalParam
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨l, r⟩
    exact ⟨-2*x+1/2, ⟨by linarith, by linarith⟩, by unfold reverseParam intervalParam; ring⟩

lemma trace_eq (i) : skeinDiagram.trace i = path (1/4) i := by
  rw [path]
  fin_cases i
  · rw [← walk_image, ← image_comp, ← image_comp]; rfl
  · rw [← walk_image, ← image_comp, ← image_comp]; rfl
  · rw [← back_image, ← image_comp, ← image_comp]; rfl

def Outer (p : Solid) : Prop := |p.1.1| = |p.1.2| ∧ p.2 = 0

private lemma curves_outer (i) {t} (ht : 1/8 ≤ |t|) :
    Outer ((curves i).1 t) ∧ Outer ((curves i).2 t) := by
  fin_cases i
  · change Outer (CrossingResolution.through 1 t) ∧ Outer (CrossingResolution.through (-1) t)
    simp [Outer, CrossingResolution.through, smoothedAbs_out ht]
  · change Outer (top t) ∧ Outer (bottom t)
    simp [Outer, top, bottom, bumpHeight_out ht]
  · change Outer (other (-1) t) ∧ Outer (other 1 t)
    simp [Outer, other, smoothedAbs_out ht]

lemma outer_of_path {p i} (far : ¬ Small (3/16) p)
    (hp : p ∈ path (1/2) i) : Outer p := by
  rcases hp with ⟨t,-,rfl⟩|⟨t,-,rfl⟩
  · have h : 3/16 < |t| :=
      lt_of_not_ge (fun h => far ((curves_arc i).1.small h le_rfl))
    exact (curves_outer i ((by norm_num : (1 : ℝ)/8 ≤ 3/16).trans h.le)).1
  · have h : 3/16 < |t| :=
      lt_of_not_ge (fun h => far ((curves_arc i).2.small h le_rfl))
    exact (curves_outer i ((by norm_num : (1 : ℝ)/8 ≤ 3/16).trans h.le)).2

lemma path_of_outer {p} (far : ¬ Small (3/16) p)
    (ho : Outer p) (hp : Small (1/2) p) (i) : p ∈ path (1/2) i := by
  rcases p with ⟨⟨x, y⟩, z⟩
  change |x| = |y| ∧ z = 0 at ho
  rcases ho with ⟨e, rfl⟩
  have h : 1/8 ≤ |x| := by
    by_contra! hh
    have X : |x| ≤ 3/16 := by linarith
    exact far ⟨X, show |y| ≤ _ by rw [← e]; exact X,
      show |(0:ℝ)| ≤ _ by norm_num⟩
  fin_cases i
  · rcases le_total 0 y with hy|hy
    · left; exact ⟨x, hp.1, show CrossingResolution.through 1 x = _ by rw [CrossingResolution.through, one_mul, smoothedAbs_out h, e, abs_of_nonneg hy]⟩
    · right
      exact ⟨x, hp.1, show CrossingResolution.through (-1) x = _ by
        rw [CrossingResolution.through, neg_one_mul, smoothedAbs_out h, e, abs_of_nonpos hy, neg_neg]⟩
  · rcases abs_eq_abs.mp e with rfl|rfl
    · right; exact ⟨_, hp.1, rfl⟩
    · left; exact ⟨_, hp.1, show top _ = _ by rw [top, bumpHeight_out h, neg_neg]⟩
  · rw [e] at h
    rcases le_total 0 x with hx|hx
    · right
      exact ⟨y, hp.2.1, show other 1 y =
          _ by rw [other, one_mul, smoothedAbs_out h, ← e, abs_of_nonneg hx]⟩
    · left
      exact ⟨y, hp.2.1, show other (-1) y = _ by
        rw [other, neg_one_mul, smoothedAbs_out h, ← e, abs_of_nonpos hx, neg_neg]⟩

lemma curveSet_outside (i j) :
    ∀ᶠ x in 𝓝ˢ (localChart '' box.center)ᶜ, x ∈ curveSet i ↔ x ∈ curveSet j := by
  let tiny := {p : Solid | Small (3/16) p}
  have C : IsCompact tiny := by
    let I := Icc (-(3/16) : ℝ) (3/16)
    rw [show tiny = (I ×ˢ I) ×ˢ I by
      ext p; simp only [mem_ofPred, mem_Icc, tiny, Small, I, mem_prod, abs_le, and_assoc]]
    exact (isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc
  have D : IsCompact (localChart '' tiny) :=
    C.image_of_continuousOn (fun p hp =>
      (LocalDiffeoAt.smoothAt (positive_localChart p
        ((show Small (3/16) p from hp).mono (by norm_num : (3:ℝ)/16 ≤ 1/2)).band).regular).continuous.continuousWithinAt)
  have N : (localChart '' tiny)ᶜ ∈ 𝓝ˢ (localChart '' box.center)ᶜ :=
    D.isClosed.isOpen_compl.mem_nhdsSet.mpr (compl_subset_compl.mpr
      (image_mono (fun _ => small_center)))
  filter_upwards [N] with x hx
  have all (i j) (hm : x ∈ curveSet i) : x ∈ curveSet j := by
    rcases hm with ⟨p, hp, rfl⟩
    have far : ¬ Small (3/16) p := fun h => hx ⟨p, h, rfl⟩
    exact ⟨p, path_of_outer far (outer_of_path far hp)
      (path_small (by norm_num : (3:ℝ)/16 ≤ 1/2) hp) _,rfl⟩
  exact ⟨all i j, all j i⟩

private lemma big {p} (hp : p ∈ box.block) : Small (1/2) p :=
  (block_small.mp hp).mono (by norm_num)

lemma localChart_mem_curveSet (i) (p) (hp : p ∈ box.block) :
    localChart p ∈ curveSet i ↔ p ∈ skeinDiagram.trace i := by
  rw [trace_eq, ← path_extend hp]
  constructor
  · rintro ⟨q, hq, e⟩
    have := localChart_inj (block_small.mp hp)
      (path_small (by norm_num : (3 : ℝ)/16 ≤ 1/2) hq) e.symm
    subst q; exact hq
  · exact mem_image_of_mem localChart

structure Fits (i) (a : Ribbon thickenedTorus.toOpenManifold) : Prop where
  curveSet_eq : a.s = curveSet i
  vector : ∀ x ∈ a.s, a.v x = verticalVector 1

lemma shows {a : Fin 3 → Ribbon thickenedTorus.toOpenManifold} (h : ∀ i : Fin 3, Fits i (a i)) :
    RepresentsCrossing thickenedTorus.orientation (fun i => (a i).s) (fun i => (a i).v) skeinDiagram
      localChart where
  proper := proper
  positive p hp := positive_localChart p (big hp).band
  inj _ hp _ hq := localChart_inj (block_small.mp hp) (big hq)
  screen i p hp := by rw [(h i).curveSet_eq]; exact localChart_mem_curveSet i p hp
  up i p hp := by
    have b := proper.within i hp
    have m : localChart p ∈ (a i).s :=
      (h i).curveSet_eq.symm ▸ (localChart_mem_curveSet i p b).mpr hp
    exact ⟨1, one_pos, by rw [(h i).vector _ m, d_localChart _ (big b).band, one_smul]⟩
  outside i := (curveSet_outside i 1).mono fun x e => by
    rw [← (h i).curveSet_eq, ← (h 1).curveSet_eq] at e
    exact ⟨e, fun m => ((h i).vector _ (e.mpr m)).trans ((h 1).vector _ m).symm⟩

end

end OAI.Geometry.Skein.TorusSlopes.CrossingResolution
