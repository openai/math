import OAI.Geometry.DifferentialTopology.Surgery.WhitneyDisks

/-!
Localize a normal twist along one side of each Whitney bigon and choose compatible framings on its
boundary.
-/

namespace OAI.Geometry.DifferentialTopology.Surgery.Whitney

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {M : Type}
 [TopologicalSpace M] [SmoothRetract M]

structure BigonNeighborhood(U : Set ComplexPlanePair) (δ : ℝ) : Prop where
 pos : 0 < δ
 small : δ < 1/2
 isOpen : IsOpen U
 contains : Whitney.zeroSection boundary ⊆ U
 avoids : ∀z ∈ closedBall (0 : ComplexPlanePair) δ, lowerChart z ∈ U ∧ ¬UpperSheet (lowerChart z)

def safeDomain (U : Set ComplexPlanePair) (δ : ℝ) := U ∩ lowerCoords ⁻¹' (twistDomain δ)

def twistLower (δ : ℝ) (f : ℝ→UnitCircle) : ChartMap :=
  lowerChart ∘ localizedRotation δ f ∘ lowerCoords

variable {U : Set ComplexPlanePair} {δ : ℝ} {f : ℝ→UnitCircle}

namespace BigonNeighborhood
variable (a : BigonNeighborhood U δ)
include a

lemma isOpen_safeDomain : IsOpen (safeDomain U δ) :=
  a.isOpen.inter ((isOpen_twistDomain _).preimage cont_lowerCoords)

lemma boundary_subset : Whitney.zeroSection Whitney.boundary ⊆ safeDomain U δ := by
 refine fun z h => ⟨a.contains h, ?_⟩
 by_cases e : lowerCoords z ∈ closedBall 0 δ
 · have t := (a.avoids _ e).2; rw[lowerChart_lowerCoords] at t
   exact lowerCoords_mem a.pos h t
 exact .inl (.inr e)

lemma upperSheet_in {x} (p : lowerCoords x ∈ closedBall 0 δ):¬UpperSheet x := by
  simpa only [lowerChart_lowerCoords] using (a.avoids _ p).2

lemma preserves_sheets {x} (h : x ∈ U) :
    twistLower δ f x ∈ U ∧ (UpperSheet (twistLower δ f x) ↔ UpperSheet x) ∧
      (LowerSheet (twistLower δ f x) ↔ LowerSheet x) := by
  by_cases j : lowerCoords x ∈ ball 0 δ
  · have r := a.avoids (rotateNormal f (lowerCoords x))
      (mem_closedBall_zero_iff.mpr ((rotateNormal_norm ..).trans_le (mem_ball_zero_iff.mp j).le))

    simp only [twistLower, comp_apply, (localizedRotation_at f j).eq_of_nhds]
    refine ⟨r.1,iff_of_false r.2 (a.upperSheet_in <| ball_subset_closedBall j),?_⟩
    rw [lowerSheet_iff, lowerSheet_iff, lowerCoords_lowerChart]
    exact map_eq_zero_iff _ (invertible_rotation _).injective
  unfold twistLower
  simp [localizedRotation, j, h]

lemma fixes_upper {x} (e : UpperSheet x) : twistLower δ f x = x := by
  unfold twistLower
  simp[localizedRotation, show lowerCoords x ∉ ball 0 δ from fun j => a.upperSheet_in
      (ball_subset_closedBall j) e]

omit a in lemma injectiveRegularOn(z:LocalizedTwist δ f):InjectiveRegularOn (twistLower δ f) (safeDomain U δ):=
  ((regular_lowerCoords _).compWith (injectiveRegularOn_localizedRotation z) (fun _ x => x.2)).compWith (regular_lowerChart univ) (fun _ _ => trivial)
lemma twist_mapsTo : MapsTo (twistLower δ f) (safeDomain U δ) U :=
 fun _ x => (a.preserves_sheets x.1).1

def lowerExterior (U:Set ComplexPlanePair):=lowerChart ⁻¹' (U\ {x|UpperSheet x})

lemma localizedRotation_homotopic
    (z : LocalizedTwist δ f){c : UnitCircle→ComplexPlanePair}
    (h : Continuous c)
    (y : ∀x, c x ∈ twistDomain δ)
    (w : ∀x, c x ∈ lowerExterior U) :
    DifferentialTopology.HomotopicOn (localizedRotation δ f ∘ c) c univ (lowerExterior U) := by
  apply HomotopicOn.of_segments_subset ((injectiveRegularOn_localizedRotation z).cont.comp
      h.continuousOn (fun x _ => y x)) h.continuousOn
  intro x _ s k
  by_cases m : c x ∈ ball 0 δ
  · refine a.avoids _ (ball_subset_closedBall <| (convex_ball ..).add_smul_sub_mem ?_ m k)
    simp only [comp_apply, (localizedRotation_at f m).eq_of_nhds, mem_ball_zero_iff,
        rotateNormal_norm]
    exact mem_ball_zero_iff.mp m
  simpa only [comp_apply, (localizedRotation_apart z (y x) m).eq_of_nhds, id_eq, sub_self,
      smul_zero, add_zero] using w x

variable {N : Type} {J : N→ComplexPlanePair→M} {A B D : Set M}

lemma twist_bigons
   (t : BigonSystem A B D J U)(p : ∀i, InjectiveRegularOn (J i) U)
   (F : N→ℝ→UnitCircle)(v : ∀i, LocalizedTwist δ (F i)) :
   let H := fun i => J i ∘ twistLower δ (F i)
   BigonSystem A B D H (safeDomain U δ) ∧ ∀i, InjectiveRegularOn (H i) (safeDomain U δ) := by

 have s (i) : InjectiveRegularOn (J i ∘ twistLower δ (F i)) (safeDomain U δ) :=
    (injectiveRegularOn (v i)).compWith (p i) a.twist_mapsTo

 have b(i) : (J i ∘ twistLower δ (F i)) '' safeDomain U δ ⊆ J i '' U := by
    rw [image_comp];exact image_mono <|image_subset_iff.mpr a.twist_mapsTo
 refine ⟨⟨fun i => (s i).injectiveLocalHomeoOn, fun i => mem_of_superset
       (a.isOpen_safeDomain.mem_nhdsSet.mpr Subset.rfl)
   (fun x u => ?_), fun _ _ n => (t.disjoint n).mono (b _) (b _),
   t.covers_intersections.trans <|union_subset_union_right _ (iUnion_mono fun i=>
       range_subset_iff.mpr fun x =>
         ⟨x, congr_arg _ (a.fixes_upper (vertex_mem x).2.1)⟩)⟩, s⟩
 have j := (t.adapted i).self_of_nhdsSet _ (a.twist_mapsTo (f := F i) u)
 have w := a.preserves_sheets (f := F i) u.1
 exact ⟨j.1.trans w.2.1, j.2.1.trans w.2.2, j.2.2⟩

end BigonNeighborhood

end

end OAI.Geometry.DifferentialTopology.Surgery.Whitney

/-! Localize the normal twist along the lower arc. -/

namespace OAI.Geometry.DifferentialTopology.Surgery.Whitney

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

def quarterTurn : UnitCircle := ⟨-Complex.I, by simp⟩

def lowerLoop (r : ℝ) (x : UnitCircle) : ComplexPlanePair :=
  lowerCoords (collarChart r (rootParam x))

def lowerParam (r : ℝ) (x : UnitCircle) : ℝ := (lowerLoop r x).1.re

def twistArc(r δ : ℝ) : Set UnitCircle := (lowerLoop r) ⁻¹' ball 0 δ

@[fun_prop] lemma smoothAt_lowerLoop(r x) : SmoothAt (lowerLoop r) x := by
 have h z :=
   (injectiveRegularOn_bigonParam univ).prodMap (InjectiveRegularOn.id (univ : Set ℂ)) |>.smoothAt z
     ⟨trivial, trivial⟩
 exact ((smoothAt_rootParam _).compWith (SmoothAt.lin (scaleBase r) _) |>.compWith (h _)).compWith
   (smoothAt_lowerCoords _)

lemma continuous_lowerLoop(r) : Continuous (lowerLoop r) :=
  continuous_iff_continuousAt.mpr fun _ => (smoothAt_lowerLoop r _).cont

lemma lowerLoop_fst(r x) : (lowerLoop r x).1 = (sigmoidSymm (r*x.val.re) : ℝ) := by
 change complexMk (sigmoidSymm (r • (rootParam x).1).re) (0 : ℂ).im = _
 simp [rootParam]

lemma lowerLoop_snd(r x) :
    (lowerLoop r x).2 = ((1-sigmoidSymm (r*x.val.re)^2)*sigmoid (r*x.val.im) : ℝ) := by
 change complexMk ((bigonParam (r • x.val)).im-(bigonParam (r • x.val)).re^2) (0 : ℂ).re = _
 simp [bigonParam]

lemma lowerParam_eq(r x) : lowerParam r x = sigmoidSymm (r*x.val.re) := by
  simp [lowerParam, lowerLoop_fst]

@[simp] lemma lowerParam_eq_zero(r) : lowerParam r quarterTurn = 0 := by
  simp [lowerParam_eq, quarterTurn]

@[fun_prop] lemma smoothAt_lowerParam(r x) : SmoothAt (lowerParam r) x := by
 exact (smoothAt_lowerLoop r x).compWith (g := fun z => z.1.re) (by fun_prop)

variable {r δ : ℝ}

lemma quarterTurn_in (v : 0 < δ) : ∀ᶠr in atTop, quarterTurn ∈ twistArc r δ := by
 have a : Tendsto (fun r => Real.exp (-r)) atTop (𝓝 0) :=
   Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
 have j : Tendsto (fun r => sigmoid (-r)) atTop (𝓝 0) := by
   simpa [sigmoid] using! a.div ((tendsto_const_nhds (x := (1 : ℝ))).add a) (by simp)
 filter_upwards [j.eventually (gt_mem_nhds v)] with r hr
 show lowerLoop r quarterTurn ∈ ball 0 δ
 rw[mem_ball_zero_iff, Prod.norm_def, lowerLoop_fst, lowerLoop_snd]
 simpa [quarterTurn, v, abs_of_pos (sigmoid_mem _).1] using! (show max 0 (sigmoid (-r)) <
     δ from max_lt v hr)

variable {x : UnitCircle}

lemma re_eq_of_lowerParam_eq (p : 0 < r) {y : UnitCircle} (h : lowerParam r x = lowerParam r y) :
    x.val.re = y.val.re := by
 exact mul_left_cancel₀ p.ne' (by
    rw [lowerParam_eq, lowerParam_eq] at h; simpa using congr_arg intervalLogit h)

lemma twistArc_subset_lowerSemicircle (p : 0 < r) (s : δ < 1/4) (v : x ∈ twistArc r δ) :
    x.val.im < 0 := by
 have w := mem_ball_zero_iff.mp v
 rw [Prod.norm_def, lowerLoop_fst, lowerLoop_snd] at w
 simp only [Complex.norm_real, Real.norm_eq_abs, max_lt_iff, abs_lt] at w
 obtain ⟨⟨l, h⟩, -, u⟩ := w
 have q: sigmoidSymm (r*x.val.re)^2<1/4:=by nlinarith
 by_contra! t
 have i : sigmoid (r*x.val.im) ≥ 1/2 := by
   unfold sigmoid
   rw [ge_iff_le, le_div_iff₀ (by positivity)]
   linarith [Real.one_le_exp_iff.mpr (mul_nonneg p.le t)]
 nlinarith

lemma re_sq_add_im_sq(x : UnitCircle) : x.val.re^2+x.val.im^2 = 1 := by
 rw [pow_two, pow_two, ←Complex.normSq_apply, ←Complex.sq_norm, UnitSphere.unit]; norm_num

lemma injOn_longitude_lowerSemicircle {y : UnitCircle} (a : x.val.im < 0) (b : y.val.im < 0)
    (p : 0 < r)
   (h : lowerParam r x = lowerParam r y) : x = y := by
 have := re_eq_of_lowerParam_eq p h
 have s := re_sq_add_im_sq x
 rw [this] at s
 refine Subtype.ext (Complex.ext this ?_)
 nlinarith [re_sq_add_im_sq y]

def lowerSemicircle (u : ℝ) := direction (complexMk u (-Real.sqrt (1-u^2)))

@[fun_prop] lemma smoothAt_lowerSemicircle {u : ℝ} (h : u^2 < 1) : SmoothAt lowerSemicircle u := by
 have :0<Real.sqrt (1-u^2):=Real.sqrt_pos.mpr <|sub_pos.mpr h
 have n : complexMk u (-Real.sqrt (1-u^2)) ≠ 0 := fun w =>
   this.ne (neg_eq_zero.mp (congr_arg Complex.im w)).symm
 have t := sub_pos.mpr h
 unfold lowerSemicircle
 fun_prop (disch:=first|assumption|positivity)

lemma lowerSemicircle_at(w : x.val.im < 0) : lowerSemicircle x.val.re = x := by
 unfold lowerSemicircle
 rw[show 1-x.val.re^2=x.val.im^2 from by linarith [re_sq_add_im_sq x],Real.sqrt_sq_eq_abs,
    abs_of_neg w, neg_neg, complexMk_pair, direction_at]

lemma regularAt_lowerParam (p : 0 < r) (w : x.val.im < 0) : RegularAt (lowerParam r) x := by
 let g : ℝ→UnitCircle := fun t => lowerSemicircle (intervalLogit t/r)
 have h(x):intervalLogit (lowerParam r x)/r=x.val.re:=by simp[lowerParam_eq,p.ne']
 refine SmoothLeftInverseAt.immersionAt (g := g) (f := lowerParam r) (x := x)
   ⟨smoothAt_lowerParam .., ?_, ?_⟩
    |>.regular_of_dim (by simp [localDim_unitCircle, localDim_low])
 · have v :=
     smoothAt_intervalLogit (t := lowerParam r x) (lowerParam_eq .. ▸ sigmoidSymm_sq_lt_one _)
   exact (show SmoothAt (fun t => intervalLogit t/r)
       (lowerParam r x) by fun_prop (disch := simp[p.ne'])).compWith
    (smoothAt_lowerSemicircle (u := intervalLogit (lowerParam r x)/r) ((h x).symm ▸ show x.val.re^2 < 1 from by
      nlinarith [re_sq_add_im_sq x]))
 filter_upwards [show ∀ᶠy : UnitCircle in 𝓝 x, y.val.im < 0 from
    (Complex.continuous_im.comp continuous_subtype_val).continuousAt.eventually (gt_mem_nhds w)]
      with y t
 show lowerSemicircle _ = y
 rw[h, lowerSemicircle_at t]

lemma twistArc_injectiveRegularOn(p : 0 < r) (s : δ < 1/4) :
    InjectiveRegularOn (lowerParam r) (twistArc r δ) :=
 ⟨fun _ v => regularAt_lowerParam p (twistArc_subset_lowerSemicircle p s v),
   fun _ v _ w => injOn_longitude_lowerSemicircle (twistArc_subset_lowerSemicircle p s v) (twistArc_subset_lowerSemicircle p s w) p⟩

lemma localize_twist (p : 0 < r) (d : 0 < δ) (s : δ < 1/4) (h : quarterTurn ∈ twistArc r δ) :
    ∃ V : Set UnitCircle, IsOpen V ∧ V.Nonempty ∧
    ∀F : UnitCircle→UnitCircle, (∀x, SmoothAt F x)→EqOn F 1 Vᶜ→
     ∃ f : ℝ→UnitCircle, LocalizedTwist δ f ∧
        (∀x ∈ twistArc r δ, f (lowerParam r x) = F x) ∧
        (∀x ∉ twistArc r δ, F x = 1) := by

 classical
 have o : IsOpen (twistArc r δ) := isOpen_ball.preimage (continuous_lowerLoop r)
 have z := twistArc_injectiveRegularOn p s
 obtain ⟨e, x, y⟩ := z.exists_partialHomeomorph o
 have l : quarterTurn ∈ e.source := x.symm ▸ h
 have g : e quarterTurn = 0 := (congr_fun y _).trans (lowerParam_eq_zero _)
 obtain ⟨K, ⟨k, j⟩, L⟩ := (compact_basis_nhds _).mem_iff.mp (inter_mem (e.open_source.mem_nhds l)
    ((e.continuousAt l).tendsto.abs.eventually (eventually_lt_nhds
       (show |e quarterTurn|<δ/2 from by rw[g,abs_zero];positivity))))
 refine ⟨_root_.interior K, _root_.isOpen_interior, ⟨_, mem_interior_iff_mem_nhds.mpr k⟩, ?_⟩

 intro F b u
 let f (t : ℝ) := if t ∈ e.target then F (e.symm t) else (1 : UnitCircle)
 have i (a : UnitCircle)(w : a ∈ e.source) : f (e a) = F a := by
   simp [f, e.map_source w, e.left_inv w]

 have off (t)(w : t ∉ e '' K) : f t = 1 := by
   by_cases a : t ∈ e.target
   · rw[←e.right_inv a, i _ (e.map_target a)]
     exact u <|fun c=>w ⟨_,interior_subset c,e.right_inv a⟩
   simp[f, a]
 refine ⟨f, ⟨?_, fun t a => off _ ?_⟩, fun a w => ?_, fun a w =>
     u (fun c => w (x ▸ (L (interior_subset c)).1))⟩
 · intro t
   by_cases a : t ∈ e.target
   · have r:InjectiveRegularOn e e.source:=by rwa [x,y]
     refine (((r.inverts.regularAt _ a).smoothAt).compWith (b _)).congr ?_
     exact (e.open_target.eventually_mem a).mono fun _ m => ite_eq_left m
   have r : IsClosed (e '' K) := (j.image_of_continuousOn
      (e.continuousOn.mono (L.trans inter_subset_left))).isClosed
   refine (show SmoothAt (fun _ => 1 : ℝ→UnitCircle) t from by fun_prop).congr ?_
   exact (r.isOpen_compl.eventually_mem (x := t) (fun ⟨_, w, v⟩ => a
         (v ▸ e.map_source (L w).1))).mono off
 · rintro ⟨h, d, rfl⟩
   exact (L d).2.not_ge a.le
 rw [←y]
 exact i _ (x.symm ▸ w)

end

end OAI.Geometry.DifferentialTopology.Surgery.Whitney

namespace OAI.Geometry.DifferentialTopology.Surgery.Whitney

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

variable {f : ℝ→UnitCircle}

def ActsByRotation (A : ComplexPlanePair→L[ℝ]ComplexPlanePair) (x : UnitCircle) : Prop :=
 (∀ w, (A w).1 = w.1) ∧ ∀t, A (0, t) = normalRotation x (0, t)

lemma rotateNormal_actsByRotation (z : ComplexPlanePair) (h : ∀x, SmoothAt f x) :
    ActsByRotation (ambientDeriv (rotateNormal f) z) (f z.1.re) := by
 have k := (rotateNormal_regularAt h z).smoothAt
 constructor
 · intro w
   let L := ContinuousLinearMap.fst ℝ ℂ ℂ
   have m := d_comp k (SmoothAt.lin L _) w
   change ambientDeriv (⇑L) _ _ = _ at m
   erw [ambientDeriv_lin L, ambientDeriv_lin] at m
   exact m.symm
 intro t
 let i : ℂ→ComplexPlanePair := fun r => (z.1, r)
 have m := d_comp (x := z.2) (f := i) (by unfold i;fun_prop) k t
 have v : ambientDeriv i z.2 t = (0, t) := by
    dsimp [i]
    simp [ambientDerivProc, tangentProj_euclidean]
 rw[v] at m
 suffices ambientDeriv (rotateNormal f ∘ i) z.2 t = _ from Eq.trans m.symm this
 let L := rotation (f z.1.re)
 change ambientDeriv (fun r => (z.1, L r)) z.2 t = (0, L t)
 rw [ambientDeriv_mk (by fun_prop) (SmoothAt.lin L _)]
 erw [ContinuousLinearMap.prod_apply, ambientDeriv_lin]
 simp [ambientDerivProc]

variable {x : UnitCircle} {A : ComplexPlanePair→L[ℝ] ComplexPlanePair}

lemma ActsByRotation.interpolate(v : ActsByRotation A x) (s : ℝ) :
    ActsByRotation (A+s • (normalRotation x - A)) x :=
  ⟨fun w => by
     simp [add_apply, smul_apply, sub_apply, v.1, normalRotation],
   fun t=>by simp[v.2]⟩

lemma ActsByRotation.invertible(v:ActsByRotation A x):A.IsInvertible:=invertible_inj <| by
  suffices ∀ w, A w = 0→w = 0 by
     exact fun a b h=>sub_eq_zero.mp (this _ <|by rw [map_sub,h,sub_self])
  rintro ⟨z, t⟩ h
  have k := v.1 (z, t)
  rw[h] at k
  obtain rfl : z = 0 := k.symm
  rw[v.2] at h
  have l : rotation x t = 0 := congr_arg Prod.snd h
  rw [((map_eq_zero_iff _ (invertible_rotation _).injective).mp l)]
  rfl

lemma homotopic_normalRotation
   {δ r : ℝ} {F : UnitCircle→UnitCircle}
   (y : ∀x, lowerLoop r x ∈ twistDomain δ)
   (c : Continuous F)
   (h : LocalizedTwist δ f)
   (a : ∀x ∈ twistArc r δ, f (lowerParam r x) = F x)
   (e : ∀x ∉ twistArc r δ, F x = 1) :
   DifferentialTopology.HomotopicOn (ambientDeriv (localizedRotation δ f) ∘ lowerLoop r)
     (normalRotation ∘ F) univ (invertibles _ _) := by

 have p : Continuous (normalRotation ∘ F) := by
    unfold normalRotation
    change Continuous (fun x => ContinuousLinearMap.prodMapL ℝ ℂ ℂ ℂ ℂ (1, rotation (F x)))
    fun_prop
 change DifferentialTopology.HomotopicOn _ (normalRotation ∘ F) _
   (invertibles ComplexPlanePair ComplexPlanePair)
 refine HomotopicOn.of_segments_subset ?_ p.continuousOn (fun x _ t _ => ?_)
 · intro x _
   exact (((injectiveRegularOn_localizedRotation h).smoothAt _ (y _)).ambientDeriv.cont.comp
      (f := lowerLoop r) (continuous_lowerLoop r).continuousAt).continuousWithinAt
 change ContinuousLinearMap.IsInvertible (ambientDeriv (localizedRotation δ f) (lowerLoop r x) +
     t • (normalRotation (F x)- _))
 suffices u :
     ActsByRotation (ambientDeriv (localizedRotation δ f) (lowerLoop r x))
       (F x) from (u.interpolate t).invertible
 by_cases m : x ∈ twistArc r δ
 · erw [ambientDeriv_congr (localizedRotation_at f (show lowerLoop r x ∈ ball 0 δ from m)), ←a _ m]
   exact rotateNormal_actsByRotation _ h.1
 erw [ambientDeriv_congr (localizedRotation_apart h (y _) m), e _ m]
 exact ⟨fun _=>by simp[ambientDerivProc]; erw [tangentProj_euclidean];rfl,
     fun _=>by simp[ambientDerivProc,normalRotation];erw[tangentProj_euclidean];rfl⟩

end

end OAI.Geometry.DifferentialTopology.Surgery.Whitney

namespace OAI.Geometry.DifferentialTopology.Surgery.Whitney

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff

noncomputable section

namespace BigonNeighborhood

variable {U : Set ComplexPlanePair} {r δ : ℝ}
variable (a : BigonNeighborhood U δ)
include a

lemma untwisted_localizedRotation {G : ChartMap}
    (b : InjectiveRegularOn G (lowerExterior U))
    (s : δ < 1/4)
    (h : quarterTurn ∈ twistArc r δ)
    (p : 0 < r)
    (g : ∀x, lowerLoop r x ∈ twistDomain δ)
    (w : ∀x, lowerLoop r x ∈ lowerExterior U) :
    ∃f : ℝ→UnitCircle, LocalizedTwist δ f ∧ Untwisted (G ∘ localizedRotation δ f ∘ lowerCoords ∘
        collarChart r) := by

  let E := lowerCoords ∘ collarChart r
  let B : UnitCircle→ComplexPlanePair→L[ℝ]ComplexPlanePair := ambientDeriv G ∘ lowerLoop r
  let C : UnitCircle→ComplexPlanePair→L[ℝ]ComplexPlanePair := ambientDeriv E ∘ rootParam
  have EG(x) : RegularAt E x :=
    ((injectiveRegularOn_collarChart p univ).regularAt _ trivial).compWith
    ((smoothInverseAt_lowerCoords _).regularAt)
  have d : ContinuousOn (ambientDeriv G) (lowerExterior U) :=
    fun _ t => (b.smoothAt _ t).ambientDeriv.cont.continuousWithinAt
  have d1 : Continuous B := d.comp_continuous (continuous_lowerLoop _) w
  have d2 : Continuous C :=
    (continuous_iff_continuousAt.mpr fun _ => (EG _).smoothAt.ambientDeriv.cont).comp cont_rootParam
  have gC(x) : (C x).IsInvertible := (EG _).invertible
  obtain ⟨V, o, v, i⟩ := localize_twist p a.pos s h
  obtain ⟨F, l, j, m⟩ := homotopy_normalRotation o v d1 d2
     (fun _ => (b.regularAt _ (w _)).invertible) gC

  obtain ⟨f, h, k, n⟩ := i F l j.self_of_nhdsSet
  have r' := homotopic_normalRotation g (continuous_iff_continuousAt.mpr fun _ => (l _).cont) h k n
  have q := a.localizedRotation_homotopic h (continuous_lowerLoop _) g w
  have y :=
    q.compWith (S := invertibles ComplexPlanePair ComplexPlanePair) d
      (fun _ t => (b.regularAt _ t).invertible)

  have M :=
    y.compCLM (r'.compCLM (HomotopicOn.refl d2.continuousOn
          (U := invertibles ComplexPlanePair ComplexPlanePair) fun x _ => gC x))
  refine ⟨f, h, (M.congr ?_ (fun _ _ => rfl)).nullhomotopicOn m⟩
  intro x _
  have t := (injectiveRegularOn_localizedRotation h).smoothAt _ (g x)
  have : ambientDeriv (G ∘ localizedRotation δ f ∘ E) (rootParam x) = _ := ambientDeriv_comp
    ((EG (rootParam x)).smoothAt.compWith t)
    (b.smoothAt _ (q.maps (mem_univ x)))
  rw [ambientDeriv_comp (EG (rootParam x)).smoothAt t] at this
  exact this

end BigonNeighborhood
variable {M N : Type} [TopologicalSpace M][SmoothRetract M][Finite N]
variable {A B D : Set M} {J : N→ComplexPlanePair→M} {q : M→ComplexPlanePair}
variable {U : Set ComplexPlanePair}
open BigonNeighborhood

omit [Finite N] in lemma exists_framedBigons_on_safeDomain {δ}
   (v : ExteriorChart A B D q)
   (j : BigonSystem A B D J U)(m : ∀i, InjectiveRegularOn (J i) U)
   (a : BigonNeighborhood U δ)(s : δ < 1/4) :
     ∃H : N→ComplexPlanePair→M, ∃r, FramedBigons A B D q H r (safeDomain U δ) := by
  have z(i) : InjectiveRegularOn (q ∘ J i ∘ lowerChart) (lowerExterior U) :=
     ((regular_lowerChart (lowerExterior U)).compWith (m i) (fun _ x=>x.1)).compWith v.regular <|
     fun _ x => fun t => x.2 (((j.adapted i).self_of_nhdsSet _ x.1).1.mp t)
  obtain ⟨r, k, t, (w : 0 < r)⟩ :=
    ((quarterTurn_in a.pos).and ((truncatedBigon_subset_nhds (a.isOpen_safeDomain.mem_nhdsSet.mpr a.boundary_subset)).and
       (eventually_gt_atTop _))).exists
  have h(x):=t (collarChart_side w <|rootParam_rootCircle x)

  have g(x) : lowerLoop r x ∈ twistDomain δ := (h x).2
  have y(x) : lowerLoop r x ∈ lowerExterior U := by
    change lowerChart (lowerLoop r x) ∈ (U \ _ : Set ComplexPlanePair)
    rw [lowerLoop, lowerChart_lowerCoords]
    exact ⟨(h x).1, (interior_avoids_sheets (collarChart_fst_mem _)).1⟩
  choose F b c using fun i => a.untwisted_localizedRotation (z i) s k w g y

  exact ⟨_, r, v, w, t, a.isOpen_safeDomain, (a.twist_bigons j m F b).1, (a.twist_bigons j m F b).2,
      c⟩

theorem BigonCharts.exists_framedBigons (v : ExteriorChart A B D q)
   (u : BigonCharts A B D J) : ∃ H : N→ComplexPlanePair→M, ∃r U, FramedBigons A B D q H r U := by
  obtain ⟨U, o, i, j, p⟩ := u.extend_to_open
  obtain ⟨δ, d, w, s⟩ := exists_lower_neighborhood o i
  let a:BigonNeighborhood U (δ/2):=⟨_root_.half_pos d,by linarith,o,i,fun _ h=>s _
     (closedBall_subset_closedBall (show δ/2≤δ by linarith) h)⟩
  obtain ⟨_, _, b⟩ := exists_framedBigons_on_safeDomain v j p a (by linarith)
  exact ⟨_, _, _, b⟩

end

end OAI.Geometry.DifferentialTopology.Surgery.Whitney
