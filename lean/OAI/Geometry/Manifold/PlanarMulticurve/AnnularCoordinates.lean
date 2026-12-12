import OAI.Geometry.ExoticSphere.PageFibration.AngularCoordinates
import OAI.Geometry.Manifold.CircleReparametrization
import OAI.Geometry.Manifold.PlanarMulticurve.AnnularIsotopies

/-!
Lifting a circle reparametrization and twisting the annulus aligns two coordinate germs by ambient
isotopy.
-/

/-! Germ alignment of belts. -/

namespace OAI.Geometry.Manifold.PlanarMulticurve

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Gluing Set Function Filter
open Skein.FramedFamily PlanarIsotopy ExoticSphere.Pages.PlanarCurves Skein.FramedCurve
open scoped _root_.Topology

open scoped _root_.Manifold ContDiff

lemma exists_circleLift {f : Circle → Circle}
    (p : Orientation.PreservesOrientation Orientation.circleOrientation
        Orientation.circleOrientation f) (i : Injective f) :
    ∃ w : CircleLift, w.act = f := by
  obtain ⟨g, c, e⟩ :=
    ExoticSphere.PageFibration.spin_lift (p.regular.contMDiff.continuous.comp spin_continuous)
  have pos :
      Orientation.PreservesOrientation Orientation.realOrientation Orientation.realOrientation
        g := by
    have q := e ▸ spin_positive.comp p
    apply Orientation.positive_of
    intro x
    let h : Skein.FramedFamily.LocalDiffeoAt R Surface.smoothCircle spin (g x) := spin_here _
    have here : Skein.FramedFamily.LocalDiffeoAt R R g x :=
      (h.localDiffeoAt_inv.comp (show Skein.FramedFamily.LocalDiffeoAt R Surface.smoothCircle (spin ∘ g) x from q.regular x)).congr
        (h.left.comp_tendsto c.continuousAt)
    exact (spin_positive.pointwise (g x)).of_comp_left_regular here (q.pointwise x)
  have speed (x) := (Orientation.emitsReal_iff _).mp (pos.preserves x)
  have inc := strictMono_of_deriv_pos speed
  have eq (x) : f (spin x) = spin (g x) := congrFun e x
  have step (x) : g (x+1) = g x + 1 := by
    have l : g x < g (x+1) := inc (by linarith)
    have v : spin (g x) = spin (g (x+1)) := by rw [←eq,←eq,spin_period]
    have le : g x + 1 ≤ g (x+1) := le_of_not_gt fun m => spin_ne l m v
    obtain ⟨t, ⟨a, b⟩, y⟩ := intermediate_value_Icc (show x ≤ x+1 by linarith)
      c.continuousOn (show g x + 1 ∈ Icc (g x) (g (x+1)) from ⟨by linarith, le⟩)
    have ne : x ≠ t := by rintro rfl; linarith
    have s : spin x = spin t := i (by rw [eq, eq, y, spin_period])
    rcases b.eq_or_lt with r|r
    · rwa [← r]
    exact (spin_ne (lt_of_le_of_ne a ne) r s).elim
  have step' (x : ℝ) (z : ℤ) : g (x+z) = g x + z := by
    have h : Periodic (fun y => g y - y) 1 := fun y => by dsimp; rw [step]; ring
    have k := h.zsmul z x
    simp only [zsmul_eq_mul, mul_one] at k
    linarith
  have onto : Surjective g := by
    intro y
    obtain ⟨z, m, -⟩ := existsUnique_add_zsmul_mem_Ico (show (0 : ℝ) < 1 by norm_num) y (g 0)
    have t := Ico_subset_Icc_self m
    rw [zsmul_eq_mul, mul_one, ← step] at t
    obtain ⟨x, _, r⟩ := intermediate_value_Icc (by norm_num) c.continuousOn t
    exact ⟨x + ↑(-z), by rw [step', r]; simp⟩
  let w : CircleLift := ⟨⟨g, pos.regular.contMDiff.contDiff, speed, onto⟩, step⟩
  refine ⟨w, ?_⟩
  funext θ
  obtain ⟨x, rfl⟩ := spin_surj θ
  exact (w.act_spin _).trans (eq x).symm

namespace Cylinder

abbrev X := Circle × ℝ

def base : Set X := univ ×ˢ {0}

variable {F : X → X} {f : Circle → Circle}

structure PreservesCentralCircle (F : X → X) (f : Circle → Circle) : Prop where
  at_zero : ∀ θ, F (θ, 0) = (f θ, 0)
  inj : Injective f
  localDiffeoAt : ∀ θ, Skein.FramedFamily.LocalDiffeoAt InfiniteAnnulus InfiniteAnnulus F (θ, 0)
  sign : ∀ θ, ∀ᶠ z in 𝓝 (θ, (0 : ℝ)), 0 < (F z).2 → 0 ≤ z.2

namespace PreservesCentralCircle

lemma localDiffeoAt_f (g : PreservesCentralCircle F f) (θ) :
    Skein.FramedFamily.LocalDiffeoAt Surface.smoothCircle Surface.smoothCircle f θ := by
  let i (θ : Circle) : X := (θ, 0)
  have s x : SmoothAt Surface.smoothCircle InfiniteAnnulus i x :=
    smoothAt_id.pair (smoothAt_const (B := R) (0 : ℝ))
  have h : ImmersionAt Surface.smoothCircle InfiniteAnnulus i θ :=
    ImmersionAt.of_comp (C := Surface.smoothCircle) (g := Prod.fst) (by exact localDiffeoAt_id.immersionAt) (s θ) smoothAt_fst
  have j : ImmersionAt Surface.smoothCircle InfiniteAnnulus (i ∘ f) θ := by
    rw [show i ∘ f = F ∘ i from (funext g.at_zero).symm]
    apply ImmersionAt.comp (B := InfiniteAnnulus)
    · exact (g.localDiffeoAt θ).immersionAt
    · exact h
  exact (j.of_comp j.smoothAt.fst (s _)).localDiffeoAt rfl

def twist (F : X → X) (t : ℝ) (z : X) : X :=
  ((F (z.1, t*z.2)).1, z.2)

def blend (F : X → X) (t : ℝ) (z : X) : X :=
  ((F z).1, (1-t)*(F z).2+t*z.2)

private lemma swap {A B : OpenManifold 1} (z) :
    Skein.FramedFamily.LocalDiffeoAt (A.prod B) (B.prod A) Prod.swap z :=
  (ImmersionAt.of_comp (C := A.prod B) (g := Prod.swap)
    (show ImmersionAt (A.prod B) (A.prod B) id z from localDiffeoAt_id.immersionAt)
    (smoothAt_snd.pair smoothAt_fst) (smoothAt_snd.pair smoothAt_fst)).localDiffeoAt rfl

lemma twist_localDiffeoAt (g : PreservesCentralCircle F f) (t : ℝ) (θ) :
    Skein.FramedFamily.LocalDiffeoAt InfiniteAnnulus InfiniteAnnulus (twist F t) (θ, 0) := by
  let K (z : ℝ × Circle) := (F (z.2, t*z.1)).1
  have s : SmoothAt (R.prod Surface.smoothCircle) Surface.smoothCircle K (0, θ) := by
    have h :
        SmoothAt (R.prod Surface.smoothCircle) InfiniteAnnulus (fun z : ℝ × Circle => (z.2, t*z.1))
          (0, θ) :=
      smoothAt_snd.pair ((smoothAt_const (B := R) t).mul smoothAt_fst)
    exact (h.postSmoothAt (show SmoothAt InfiniteAnnulus InfiniteAnnulus F (θ, t*0) from
      by rw [mul_zero]; exact (g.localDiffeoAt θ).smoothAt)).fst
  have k :
      Skein.FramedFamily.LocalDiffeoAt Surface.smoothCircle Surface.smoothCircle
        (fun x => K (0, x)) θ := by
    simpa only [K, mul_zero, g.at_zero] using g.localDiffeoAt_f θ
  have h : Skein.FramedFamily.LocalDiffeoAt InfiniteAnnulus (R.prod Surface.smoothCircle) («over» K ∘ Prod.swap) (θ,0) :=
    by apply LocalDiffeoAt.comp (B:=R.prod Surface.smoothCircle); exact s.localDiffeoAt_over k; exact swap _
  exact (swap _).comp h

private lemma vertical {v : X → ℝ} {θ : Circle}
    (s : SmoothAt InfiniteAnnulus R v (θ, 0)) (z : v (θ, 0) = 0)
    (slope : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ v (θ, r))
    {t : ℝ} (h : t ∈ Ico 0 1) :
    Skein.FramedFamily.LocalDiffeoAt InfiniteAnnulus InfiniteAnnulus (fun x :
        X => (x.1, (1-t)*x.2+t*v x)) (θ, 0) := by
  let K (x : X) := (1-t)*x.2+t*v x
  have k : SmoothAt InfiniteAnnulus R K (θ, 0) :=
    ((smoothAt_const (B := R) (1-t)).mul smoothAt_snd).add ((smoothAt_const (B := R) t).mul s)
  have a : SmoothAt R InfiniteAnnulus (fun r => (θ, r)) (0 : ℝ) :=
    (smoothAt_const (B := Surface.smoothCircle) θ).pair smoothAt_id
  let V (r : ℝ) := v (θ, r)
  have d : HasDerivAt V (deriv V 0) 0 :=
    (((smoothAt_self_iff ..).mp (a.postSmoothAt s)).self_of_nhds.differentiableAt
      (by simp)).hasDerivAt
  have m : 0 ≤ deriv V 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds d.tendsto_slope_zero_right
    filter_upwards [slope, self_mem_nhdsWithin] with r vr (p : 0 < r)
    rw [zero_add, show V 0 = 0 from z, sub_zero]
    exact mul_nonneg (inv_nonneg.mpr p.le) vr
  apply k.localDiffeoAt_over
  have e : HasDerivAt (fun r => K (θ, r)) ((1-t)*1 + t*deriv V 0) 0 :=
    ((hasDerivAt_id _).const_mul (1-t)).add (d.const_mul t)
  exact (Orientation.positiveAt_real ((smoothAt_self_iff ..).mp (a.postSmoothAt k))
    (by
      change 0 < deriv (fun r => K (θ, r)) 0
      rw [e.deriv, mul_one]
      exact add_pos_of_pos_of_nonneg (sub_pos.mpr h.2) (mul_nonneg h.1 m))).regular

lemma blend_localDiffeoAt (g : PreservesCentralCircle F f) {t : ℝ} (ht : t ∈ Icc 0 1) (θ) :
    Skein.FramedFamily.LocalDiffeoAt InfiniteAnnulus InfiniteAnnulus (blend F t) (θ, 0) := by
  rcases ht.2.eq_or_lt with e|l
  · subst t
    rw [show blend F 1 = twist F 1 from funext (by rintro ⟨x, y⟩; simp [blend, twist])]
    exact g.twist_localDiffeoAt 1 θ
  let h := g.localDiffeoAt θ
  let G : X → X := h.inv
  let v (x : X) := (G x).2
  have right : ∀ᶠ x in 𝓝 (F (θ, 0)), 0 < x.2 → 0 ≤ v x := by
    filter_upwards [h.tendsto_inv.eventually (g.sign θ), h.right] with x m e p
    exact m (by rwa [show F (h.inv x) = x from e])
  let V (x : X) := (x.1, (1-t)*x.2+t*v x)
  have k : Skein.FramedFamily.LocalDiffeoAt InfiniteAnnulus InfiniteAnnulus V (F (θ, 0)) := by
    have s : SmoothAt InfiniteAnnulus R v (F (θ, 0)) := h.localDiffeoAt_inv.smoothAt.snd
    have z : v (F (θ, 0)) = 0 := congrArg Prod.snd h.at_inv
    rw [g.at_zero] at s z right ⊢
    refine vertical s z ?_ ⟨ht.1, l⟩
    have u : Continuous (fun r : ℝ => (f θ, r)) :=
      continuous_const.prodMk continuous_id
    filter_upwards [(u.continuousAt.eventually right).filter_mono
      nhdsWithin_le_nhds, self_mem_nhdsWithin] with r m p using m p
  apply (k.comp h).congr
  filter_upwards [h.left] with z e
  change ((F z).1, (1-t)*(F z).2 + t*(G (F z)).2) = _
  rw [show G (F z) = z from e]
  rfl

end PreservesCentralCircle

variable {n : ℕ} (B : AnnularChart n) {U : Set ℂ}

private local instance : SecondCountableTopology ComplexPlane.X :=
  inferInstanceAs (SecondCountableTopology ℂ)

/-- Any smooth path of cylinder diffeomorphism germs preserving the core. -/
lemma via (o : IsOpen U) (u : B.levelCircle 0 ⊆ U) (H : ℝ → X → X)
    (k : ℝ → Circle → Circle)
    (eq : ∀ t θ, H t (θ, 0) = (k t θ, 0))
    (inj : ∀ t, Injective (k t))
    (s : ∀ (t : ℝ) (θ : Circle), SmoothAt (R.prod InfiniteAnnulus) InfiniteAnnulus (uncurry H)
        (t, θ, 0))
    (h : ∀ t ∈ Icc 0 1, ∀ θ, Skein.FramedFamily.LocalDiffeoAt InfiniteAnnulus InfiniteAnnulus (H t)
        (θ, 0)) :
    IsotopicNear ComplexPlane U (𝓝ˢ base) (B ∘ H 0) (B ∘ H 1) := by
  refine isotopicNear_path (A := InfiniteAnnulus) (B := ComplexPlane) (fun t => B ∘ H t)
    (show IsCompact base from
      (isCompact_univ (X := Circle)).prod isCompact_singleton)
    o isPreconnected_Icc ?_ ?_ ?_ ?_
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  · rintro t _ ⟨θ, r⟩ ⟨-, rfl⟩
    rw [comp_apply, eq]
    exact u ⟨_, rfl⟩
  · rintro t _ ⟨θ, r⟩ ⟨-, rfl⟩
    exact (s t θ).postSmoothAt (B.localDiffeoAt _).smoothAt
  · rintro t ht ⟨θ, r⟩ ⟨-, rfl⟩
    exact (B.localDiffeoAt _).comp (h t ht θ)
  · rintro t _ ⟨θ, r⟩ ⟨-, rfl⟩ ⟨η, v⟩ ⟨-, rfl⟩ e
    rw [comp_apply, comp_apply, eq, eq] at e
    exact Prod.ext (inj t (congrArg Prod.fst (B.inj e))) rfl

open PreservesCentralCircle in
lemma PreservesCentralCircle.straight (g : PreservesCentralCircle F f) (o : IsOpen U)
    (u : B.levelCircle 0 ⊆ U) :
    IsotopicNear ComplexPlane U (𝓝ˢ base) (B ∘ F) (B ∘ Prod.map f id) := by
  have level : IsotopicNear ComplexPlane U (𝓝ˢ base) (B ∘ blend F 0) (B ∘ blend F 1) := by
    refine via B o u _ (fun _ => f) (by simp [blend, g.at_zero])
      (fun _ => g.inj) ?_ (fun _ h => g.blend_localDiffeoAt h)
    intro t θ
    have w : SmoothAt (R.prod InfiniteAnnulus) InfiniteAnnulus (fun z => F z.2) (t, θ, 0) :=
      smoothAt_snd.postSmoothAt (g.localDiffeoAt θ).smoothAt
    exact w.fst.pair ((((smoothAt_const (B := R) (1 : ℝ)).sub smoothAt_fst).mul w.snd).add
      (smoothAt_fst.mul smoothAt_snd.snd))
  have tip : IsotopicNear ComplexPlane U (𝓝ˢ base) (B ∘ twist F 0) (B ∘ twist F 1) := by
    refine via B o u _ (fun _ => f) (by simp [twist, g.at_zero])
      (fun _ => g.inj) ?_ (fun t _ => g.twist_localDiffeoAt t)
    intro t θ
    have w : SmoothAt (R.prod InfiniteAnnulus) InfiniteAnnulus
        (fun z : ℝ × X => (z.2.1, z.1*z.2.2)) (t, θ, 0) :=
      smoothAt_snd.fst.pair (smoothAt_fst.mul smoothAt_snd.snd)
    have m : SmoothAt InfiniteAnnulus InfiniteAnnulus F (θ, t*0) := by
      rw [mul_zero]; exact (g.localDiffeoAt θ).smoothAt
    exact (w.postSmoothAt m).fst.pair smoothAt_snd.snd
  rw [show blend F 0 = F by ext; all_goals simp [blend],
      show blend F 1 = twist F 1 from funext (by rintro ⟨x,y⟩; simp [blend,twist])] at level
  rw [show twist F 0 = Prod.map f id from funext (by
    rintro ⟨x, y⟩; simp [twist, g.at_zero])] at tip
  exact level.trans tip.symm

lemma unwind (p : Orientation.PreservesOrientation Orientation.circleOrientation
      Orientation.circleOrientation f) (i : Injective f)
    (o : IsOpen U) (u : B.levelCircle 0 ⊆ U) :
    IsotopicNear ComplexPlane U (𝓝ˢ base) B (B ∘ Prod.map f id) := by
  obtain ⟨w, rfl⟩ := exists_circleLift p i
  let τ := Real.smoothTransition
  have b (t) : τ t ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  let W (t : ℝ) := CircleLift.refl.blend w (τ t) (b t)
  have fair t : SmoothFamilyAt R W t :=
    (SmoothFamilyAt.const _).blend (SmoothFamilyAt.const _)
      (smoothAt_of_global (A := R) (B := R)
        Real.smoothTransition.contDiff.contMDiff _) b
  let H (t : ℝ) : X → X := Prod.map (W t).act id
  have start : W 0 = CircleLift.refl := by
    ext x
    change (1-τ 0)*x + τ 0*w x = x
    simp [τ]
  have end' : W 1 = w := by
    ext x
    change (1-τ 1)*x + τ 1*w x = w x
    simp [τ]
  have v : IsotopicNear ComplexPlane U (𝓝ˢ base) (B ∘ H 0) (B ∘ H 1) := by
    refine via B o u H (fun t => (W t).act) (fun _ _ => rfl)
      (fun t => (W t).act_inj) ?_ ?_
    · intro t θ
      have g : SmoothFamilyAt (R.prod InfiniteAnnulus) (W ∘ Prod.fst) (t, θ, 0) :=
        by apply SmoothFamilyAt.pull (Q:=R); exact fair t; exact smoothAt_fst
      exact (g.act smoothAt_snd.fst).pair smoothAt_snd.snd
    · intro t _ θ
      exact LocalDiffeoAt.prod (show Skein.FramedFamily.LocalDiffeoAt Surface.smoothCircle
          Surface.smoothCircle (W t).act θ
        from (W t).act_positive.regular θ) localDiffeoAt_id
  unfold H at v
  rw [start, end', show CircleLift.refl.act = id from
    funext CircleLift.act_refl] at v
  simpa only [Prod.map_id, comp_id] using v

lemma ambientIsotopy_oriented (p : CompactIsotopy ComplexPlane) (t : ℝ) :
    Orientation.PreservesOrientation Orientation.complexOrientation Orientation.complexOrientation
      (p.f t) :=
  Orientation.PreservesOrientation.along (A := ComplexPlane) (B := ComplexPlane) (P := R)
    (fun s => ⇑(p.f s))
    (isPreconnected_univ (α := ℝ))
    (fun _ _ _ => p.smooth _)
    (fun s _ x => localDiffeoAt_diffeo (A := ComplexPlane) (B := ComplexPlane) (p.f s) x)
    (mem_univ (0 : ℝ)) (mem_univ t)
    (by rw [p.start]; exact Orientation.PreservesOrientation.identity Orientation.complexOrientation)

/-- Slide from the first coordinates into second. -/
lemma finish (C : AnnularChart n) (g : PreservesCentralCircle F f)
    (eq : C.toFun =ᶠ[𝓝ˢ base] B ∘ F)
    (o : IsOpen U) (u : B.levelCircle 0 ⊆ U) :
    IsotopicNear ComplexPlane U (𝓝ˢ base) B C := by
  have d := (IsotopicNear.same eq).trans (g.straight B o u)
  have pos :
      Orientation.PreservesOrientation Orientation.circleOrientation Orientation.circleOrientation
        f := by
    obtain ⟨p, -, e⟩ := d
    refine Orientation.positive_of fun θ => ?_
    let v := Orientation.rightFirst Orientation.circleOrientation Orientation.realOrientation
    let k : X → X := Prod.map f id
    have h : Orientation.PreservesOrientationAt v v k (θ, 0) := by
      apply (B.oriented.pointwise (k (θ, 0))).of_comp_left B.inj
      exact ((C.oriented.comp (ambientIsotopy_oriented p 1)).pointwise _).germ
        (e.filter_mono (nhds_le_nhdsSet (by exact ⟨trivial, rfl⟩)))
    exact h.of_prod_left ((Orientation.PreservesOrientation.identity
          Orientation.realOrientation).pointwise _) (g.localDiffeoAt_f θ)
  exact (unwind B pos g.inj o u).trans d.symm

lemma slide (C : AnnularChart n) (core : B.levelCircle 0 = C.levelCircle 0)
    (sense : B.PointsOutward ↔ C.PointsOutward)
    (o : IsOpen U) (u : B.levelCircle 0 ⊆ U) :
    IsotopicNear ComplexPlane U (𝓝ˢ base) B C := by
  let G : ℂ → X := invFun B
  have left : LeftInverse G B := leftInverse_invFun B.inj
  let F : X → X := G ∘ C
  have m θ : C (θ, 0) ∈ B.levelCircle 0 := core ▸ ⟨θ, rfl⟩
  choose f wf using m
  have i : Injective f := by
    intro x y e
    have h : C (x,0) = C (y,0) := by rw [← wf,← wf,e]
    exact congrArg Prod.fst (C.inj h)
  have eq θ : C.toFun =ᶠ[𝓝 (θ, (0 : ℝ))] B ∘ F := by
    filter_upwards [(C.localDiffeoAt (θ, 0)).continuous (B.open_range.mem_nhds
      (by rw [← wf]; exact mem_range_self _))] with z t
    obtain ⟨w, e⟩ := t
    change C z = B (G (C z))
    rw [← e, left]
  refine finish B C (F := F) (f := f) ?_ ?_ o u
  · refine ⟨?_, i, ?_, ?_⟩
    · intro θ
      change G (C _) = _
      rw [← wf, left]
    · intro θ
      have h : Skein.FramedFamily.LocalDiffeoAt ComplexPlane InfiniteAnnulus G (C (θ, 0)) := by
        rw [← wf]
        exact (B.localDiffeoAt _).of_left (Eventually.of_forall left)
      exact h.comp (C.localDiffeoAt _)
    · intro θ
      filter_upwards [eq θ] with z e p
      by_contra! n
      have k : B ((F z).1, (F z).2) ∈ innerRegion (B.levelCircle 0) ↔
          C (z.1, z.2) ∈ innerRegion (C.levelCircle 0) := by
        change C z = B (F z) at e
        change B (F z) ∈ _ ↔ C z ∈ _
        rw [e, core]
      rw [B.innerRegion_iff, C.innerRegion_iff, sense] at k
      by_cases t : C.PointsOutward <;> simp [p, p.not_gt, n, n.not_gt, t] at k
  · apply mem_nhdsSet_iff_forall.mpr
    rintro ⟨θ, _⟩ ⟨-, rfl⟩
    exact eq θ

end Cylinder

end

end OAI.Geometry.Manifold.PlanarMulticurve
