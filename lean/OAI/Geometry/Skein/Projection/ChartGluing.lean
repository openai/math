import OAI.Geometry.Skein.Projection.PositiveMatrixPaths

/-!
Rescale the inner and outer charts to agree on an annulus and glue them for substitution at an input
cone.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open GenericLink

lemma PullsBackAt.radial {f : SpaceTime→SpaceTime} {x : SpaceTime} (n : LocallyInvertible f x)
 (g : ∀ᶠ u in 𝓝 x, ∃r : ℝ, 0 < r ∧ f u = r • u)(M : GenericLink) :
   PullsBackAt (M.Cone 0) (M.Cone 0) f x := by
 obtain ⟨r, p, a⟩ := g.self_of_nhds
 have v:f x∈(M.Cone 0).support↔x∈(M.Cone 0).support:=by rw[a];exact (PullsBackAt.dilation M p _).mem
 refine ⟨v, fun _ => n, ?_⟩
 intro j
 have u := (shell j).1
 have b := (shell (v.mpr j)).1
 have e : radialCoordinate 0 ∘ f=ᶠ[𝓝 x]radialCoordinate 0 := g.mono fun y t => by
     obtain ⟨r, p, k⟩ := t
     rw [Function.comp_apply, k];simp [radialCoordinate, p.ne', smul_smul]

 refine ((FramedSurface.AgreeAt.etch (radial_pullback b) EventuallyEq.rfl).trans <|
        (show FramedSurface.AgreeAt ((pullbackMovie M.curve (radialCoordinate 0)).pullback _) (pullbackMovie M.curve (radialCoordinate 0)) x from
          ⟨by change (radialCoordinate 0∘f) x∈M.curve.support ↔ radialCoordinate 0 x∈M.curve.support; rw [←e.eq_of_nhds],?_⟩).trans (radial_pullback u).symm ).2
 show (M.curve.conormal (radialCoordinate 0 (f x)) ∘L _) ∘L _ = M.curve.conormal _ ∘L _
 conv_rhs => rw[←e.eq_of_nhds]
 change _ = M.curve.conormal _ ∘L fderiv ℝ _ _
 rw[←e.fderiv_eq, fderiv_comp _ ((smoothAt_radialCoordinate b).differentiableAt (by simp)) n.differentiableAt];rfl

namespace RadialDilation

structure RadialScale (s : ℝ→ℝ) where
 smooth : ContDiff ℝ ∞ s
 mon : Monotone s
 pos (r : ℝ) : 0 < s r
 constantNearZero : s=ᶠ[𝓝 (0 : ℝ)] fun _ => s 0
 one_atTop : ∀ᶠ t in atTop, s t = 1

def scaleMap (s : ℝ→ℝ) (x : SpaceTime) : SpaceTime := s (euclideanRadius x) • x

lemma RadialScale.locallyInvertible {s} (q : RadialScale s) (x : SpaceTime) :
    LocallyInvertible (scaleMap s) x := by
 let f := s ∘ euclideanRadius
 by_cases u : x = 0
 · subst x
   have n : LocallyInvertible (dilation (s 0) (0 : SpaceTime)) 0 :=
     (dilation.f (q.pos 0).ne' _).locallyInvertible _
   refine n.congr ?_
   filter_upwards [(show Tendsto euclideanRadius (𝓝 (0 : SpaceTime))
         (𝓝 0) from euclideanRadius.zero ▸ euclideanRadius.continuous.continuousAt).eventually
       q.constantNearZero.eventually] with y e
   simp [scaleMap, dilation, e]
 have hw : SmoothNear f x := (euclideanRadius.smooth u).mono fun _ h => q.smooth.contDiffAt.comp _ h
 refine ⟨ hw.mono fun y m =>
   show ContDiffAt ℝ ∞ (fun v => f v • v) y from m.smul contDiffAt_id, ?_⟩

 erw [((hw.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.smul (hasFDerivAt_id _)).fderiv]
 let m := fderiv ℝ f x
 have e : 0 ≤ m x := by
    have t : DifferentiableAt ℝ euclideanRadius x :=
      (euclideanRadius.smooth u).self_of_nhds.differentiableAt (by simp)

    dsimp [m, f]
    rw [fderiv_comp x (q.smooth.differentiable (by simp) _) t,
      ContinuousLinearMap.comp_apply, euclideanRadius.fderiv_apply_self u, fderiv_eq_smul_deriv]
    exact mul_nonneg (euclideanRadius.nonneg _) q.mon.deriv_nonneg
 -- Apply m to equation to solve kernel.
 have w : 0 < f x := q.pos _
 refine LinearMap.injective_iff_surjective.mp ?_

 intro y z b
 have t : f x • (y-z) + m (y-z) • x = (0 : SpaceTime) := by
    exact (map_sub (f x • ContinuousLinearMap.id ℝ SpaceTime + m.smulRight x) y z).trans
      (sub_eq_zero.mpr b)
 have j := congrArg m t; rw[map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul,
    mul_comm (m _), ← add_mul] at j
 rw[(mul_eq_zero.mp j).resolve_left (add_pos_of_pos_of_nonneg w e).ne',
    zero_smul, add_zero] at t
 exact sub_eq_zero.mp ((smul_eq_zero.mp t).resolve_left w.ne')

lemma RadialScale.ambientHomeomorph {s} (w : RadialScale s) :
    SmoothInvertible.CompactlySupported (scaleMap s) := by
 have t : (scaleMap s)=ᶠ[cocompact SpaceTime]id :=
   (euclideanRadius.tendsto_atTop.eventually w.one_atTop).mono fun _ m=>by simp [scaleMap,m]
 obtain ⟨g, h⟩ :=
   LocalHomeomorphisms.global_homeomorph (g := 1)
     (fun _ => LocalHomeomorphisms.LocallyHomeomorphic.make (w.locallyInvertible _)) t
 refine ⟨?_, t⟩
 have k := w.locallyInvertible
 rw[h] at k ⊢
 exact LocallyInvertible.smoothInvertible k

lemma choose {k a b : ℝ} (i : k ∈ Ioc 0 1) (p : 0 < a) (r : a < b) :
   ∃s, RadialScale s ∧ (∀y ≤ a, s y = k) ∧ (∀y ≥ b, s y = 1) := by
 let s := fun x => k+(1-k)*Real.smoothTransition ((x-a)/(b-a))
 have b0 := sub_pos.mpr r
 have e(y)(h:y≤a): s y=k:=by simp [s,Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) b0.le)]
 have h(y)(g : b ≤ y) : s y = 1 := by
    dsimp [s];rw [ Real.smoothTransition.one_of_one_le
       ((one_le_div b0).mpr (sub_le_sub_right g _))];ring
 refine ⟨s,⟨by dsimp [s]; fun_prop,fun y x m=> add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone
          (div_le_div_of_nonneg_right (sub_le_sub_right m a) b0.le)) (sub_nonneg.mpr i.2)),
      fun _ => add_pos_of_pos_of_nonneg i.1 (mul_nonneg (sub_nonneg.mpr i.2)
         (Real.smoothTransition.nonneg _)), ?_, (eventually_ge_atTop b).mono h⟩, e, h⟩
 exact Eventually.mono (Iic_mem_nhds p : ∀ᶠ x in 𝓝 0, x ≤ a) fun _ m => (e _ m).trans
   (e 0 p.le).symm

end RadialDilation

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

lemma LocallyInvertible.inverse_at {f : AmbientHomeomorph} {x}
    (n : LocallyInvertible f (f.symm x)) :
    LocallyInvertible f.symm x := by
  rw [←f.apply_symm_apply x];exact n.inverse

namespace ConeChart

def pushforward {f : AmbientHomeomorph} (a : SmoothInvertible f) (i : ConeChart) : ConeChart :=
  ⟨i.link, f * i.chart, fun _ t => (a.locallyInvertible _).comp (i.locallyInvertible _ t)⟩

lemma match_pushed {f : AmbientHomeomorph} (a : SmoothInvertible f) (i : ConeChart) :
    Matches (f : SpaceTime→SpaceTime) (pushforward a i) i :=
  ⟨rfl, 1, one_pos, Eventually.of_forall fun x => by rw[one_smul];rfl⟩

lemma vertex_pushforward {f : AmbientHomeomorph} (a : SmoothInvertible f) (i : ConeChart) :
    (pushforward a i).vertex = f i.vertex := rfl

def radius(i : ConeChart) (x : SpaceTime) : ℝ := euclideanRadius (i.chart.symm x)

lemma continuous_radius(i : ConeChart) : Continuous i.radius :=
  euclideanRadius.continuous.comp i.chart.symm.continuous

lemma radius_tendsto_atTop(i : ConeChart) : Tendsto i.radius (cocompact SpaceTime) atTop :=
  euclideanRadius.tendsto_atTop.comp i.chart.symm.map_cocompact.le

lemma radius_vertex(i : ConeChart) : i.radius i.vertex = 0 := by simp [radius, vertex]

lemma radius_chart(i : ConeChart) (x) : i.radius (i.chart x) = euclideanRadius x := by simp[radius]

end ConeChart

namespace ChartGluing

variable {f g : AmbientHomeomorph} {X N Y : ConeChart} {l t r : List ConeChart}
  {A W V : FramedSurface}

structure PreservesInputCharts(f : AmbientHomeomorph) (l : List ConeChart) (W : FramedSurface) :
    Prop where
 matchesInputs : ∀i ∈ l, ConeChart.Matches f i i
 locallyInvertible : ∀x, AvoidsVertices l x→LocallyInvertible f x
 preservesSurface : ∀x, PullsBackAt W W f x

lemma PreservesInputCharts.read (h : PreservesInputCharts f l W)
    (e : (f : SpaceTime→SpaceTime)=ᶠ[cocompact SpaceTime] id)
   (N : ConeChart) : ConeEquivalence f l l N N W W :=
  ⟨⟨forall₂_refl _ h.matchesInputs, rfl, Tendsto.eventually N.chart.map_cocompact.le e.eventually,
        h.locallyInvertible⟩, h.preservesSurface⟩

lemma PreservesInputCharts.skip(h : PreservesInputCharts f l W) (z) (v : AvoidsVertices l z) :
    AvoidsVertices l (f z) :=
   fun i b y => v i b (f.injective (y.trans (h.matchesInputs i b).base.symm))

structure RadialDiffeomorphism(g : AmbientHomeomorph) : Prop where
   nice : SmoothInvertible g
   radial : ∀z, ∃r : ℝ, 0 < r ∧ g z = r • z

def conjugate(X : ConeChart) (g : AmbientHomeomorph) : AmbientHomeomorph :=
  X.chart * g * X.chart.symm

lemma RadialDiffeomorphism.locallyInvertible_out (h : RadialDiffeomorphism g) {y : SpaceTime}
    (m : y ≠ X.vertex) :
    LocallyInvertible (conjugate X g) y := by
  have b := X.locallyInvertible _ (show X.chart.symm y ≠ 0 by rw [Ne, X.chart.symm_apply_eq];exact m)
  have a : X.chart.symm y ≠ 0 := fun e => m (X.chart.symm_apply_eq.mp e)
  have d : g (X.chart.symm y) ≠ 0 := by
     obtain ⟨r, v, w⟩ := h.radial (X.chart.symm y)

     rw[w]; exact smul_ne_zero v.ne' a
  exact (((X.locallyInvertible _ d).comp (h.nice.locallyInvertible _)).comp b.inverse_at)

lemma RadialDiffeomorphism.lift (h : RadialDiffeomorphism g)
 {x : SpaceTime} (i : PullsBackAt W (X.link.Cone 0) X.chart (X.chart.symm x))
   (p : PullsBackAt W (X.link.Cone 0) X.chart (g (X.chart.symm x))) :
    PullsBackAt W W (conjugate X g) x := by

 have v := i.inv
 rw[X.chart.apply_symm_apply] at v
 exact (p.comp (PullsBackAt.radial (h.nice.locallyInvertible _) (Eventually.of_forall h.radial)
       _)).comp v

lemma conjugate_eq_id {x} (e : g=ᶠ[𝓝 (X.chart.symm x)] id) :
    (conjugate X g : SpaceTime→SpaceTime)=ᶠ[𝓝 x] id := by
 filter_upwards [X.chart.symm.continuous.continuousAt.eventually e.eventually] with y h
 change X.chart (g (X.chart.symm y)) = y
 rw[h, id_eq, X.chart.apply_symm_apply]

lemma rescale_input {u b d h : ℝ} (m : u ∈ Ioc 0 1) (v : 0 < b) (i : b < d) (j : d < h)
    (R : ∀z, euclideanRadius z ≤ h→PullsBackAt W (X.link.Cone 0) X.chart z)
    (out : ∀y ∈ l++r, h ≤ X.radius (ConeChart.vertex y)) :
   ∃f : AmbientHomeomorph, PreservesInputCharts f (l++X::r) W ∧
      (f : SpaceTime→SpaceTime)=ᶠ[cocompact SpaceTime] id ∧
      (∀z, euclideanRadius z ≤ b→f (X.chart z) = X.chart (u • z)) := by
   obtain ⟨s, k, a, e⟩ := RadialDilation.choose m v i
   let g : AmbientHomeomorph := k.ambientHomeomorph.homeomorph
   have n : RadialDiffeomorphism g :=
     ⟨k.ambientHomeomorph.toSmoothInvertible, fun _ => ⟨_, k.pos _, rfl⟩⟩
   have tail(x : SpaceTime)(q : d < X.radius x) :
       (conjugate X g : SpaceTime→SpaceTime)=ᶠ[𝓝 x] id := by
      refine conjugate_eq_id ?_
      filter_upwards [(isOpen_lt continuous_const euclideanRadius.continuous
        ).eventually_mem q] with z w
      change s _ • z = z
      rw [e _ w.le, one_smul]
   have inner(z)(q : euclideanRadius z ≤ b) : conjugate X g (X.chart z) = X.chart (u • z) := by
      change X.chart (g (X.chart.symm (X.chart z))) = _
      rw [X.chart.symm_apply_apply]
      change X.chart (s (euclideanRadius z) • z) = _
      rw [a _ q]

   refine ⟨conjugate X g, ⟨?_, fun x skip => n.locallyInvertible_out
         (skip X (List.mem_append.mpr (.inr List.mem_cons_self))), ?_⟩,
     (X.radius_tendsto_atTop.eventually (eventually_gt_atTop d)).mono fun x t => (tail x t).eq_of_nhds, inner⟩

   · have ext(y)(w : y ∈ l++r) : ConeChart.Matches (conjugate X g) y y :=
       (ConeChart.Matches.refl y).resp
        (tail y.vertex (j.trans_le (out y (by assumption))))
     intro y t
     rcases List.mem_append.mp t with o|o
     · exact ext _ (List.mem_append.mpr (.inl o))
     rcases List.mem_cons.mp o with rfl|p
     · exact ⟨rfl, u, m.1, (euclideanRadius.continuous.continuousAt.eventually
          (isOpen_Iio.eventually_mem (show euclideanRadius 0∈Iio b by unfold Iio; simpa using v))).mono fun _ y=>inner _ (le_of_lt y)⟩
     exact ext _ (List.mem_append.mpr (.inr p))
   intro x
   by_cases w : d < X.radius x
   · exact (PullsBackAt.refl ..).resp (tail x w)
   refine n.lift (R _ ((le_of_not_gt w).trans j.le)) (R _ ?_)
   change euclideanRadius (s (X.radius x) • _ ) ≤ h
   rw [euclideanRadius.smul_of_nonneg (k.pos _).le]
   exact (mul_le_of_le_one_left (euclideanRadius.nonneg _) ((k.mon (le_of_not_gt w)).trans_eq
         (e d le_rfl))).trans
        ((le_of_not_gt w).trans j.le)

end ChartGluing

def dilationHomeomorph(t : ℝ) (p : t ≠ 0) : AmbientHomeomorph :=
   (show SmoothInvertible (fun x : SpaceTime => t • x) from by convert dilation.f p (0 : SpaceTime) using 1; funext x; exact (add_zero _).symm).homeomorph

lemma dilationHomeomorph.smoothInvertible {t} (p : t ≠ 0) :
    SmoothInvertible (dilationHomeomorph t p) := by
   change SmoothInvertible (fun x : SpaceTime => t • x)
   convert dilation.f p (0 : SpaceTime) using 1; funext x; exact (add_zero _).symm

namespace ChartGluing
variable {W : FramedSurface} {Y : ConeChart} {t : List ConeChart}

lemma rescale_output {u a b c : ℝ} (m : u ∈ Ioc 0 1)
    (h : 0 < a)(p : a < b)(w : b < c)
    (R : ∀z, a ≤ euclideanRadius z→PullsBackAt W (Y.link.Cone 0) Y.chart z)
    (inn : ∀i ∈ t, Y.radius (ConeChart.vertex i) ≤ a) :
    ∃f : AmbientHomeomorph, PreservesInputCharts f t W ∧
     ∀z, c ≤ euclideanRadius z→f (Y.chart z) = Y.chart (u⁻¹ • z) := by
   obtain ⟨s, k, g, e⟩ := RadialDilation.choose m (h.trans p) w
   have t0 := (inv_pos.mpr m.1)
   let d : AmbientHomeomorph := (dilationHomeomorph _ t0.ne') * k.ambientHomeomorph.homeomorph
   have z(x : SpaceTime) : d x = (u⁻¹*s (euclideanRadius x)) • x :=
     (mul_smul u⁻¹ (s (euclideanRadius x)) x).symm
   have n : RadialDiffeomorphism d :=
     ⟨(dilationHomeomorph.smoothInvertible t0.ne').mul k.ambientHomeomorph.toSmoothInvertible,
         fun x => ⟨_, mul_pos t0 (k.pos _), z x⟩⟩
   have small(x : SpaceTime)(v : Y.radius x < b) :
       (conjugate Y d : SpaceTime→SpaceTime)=ᶠ[𝓝 x]id := by
     refine conjugate_eq_id ?_
     filter_upwards [(isOpen_lt euclideanRadius.continuous continuous_const).eventually_mem
         v] with y t
     rw[z, g _ t.le, inv_mul_cancel₀ m.1.ne', one_smul];rfl
   refine ⟨conjugate Y d, ⟨fun _ i => (ConeChart.Matches.refl _).resp
         (small _ ((inn _ i).trans_lt p)), ?_, ?_⟩, ?_⟩
   · intro x _
     by_cases y : x = Y.vertex
     · subst y
       exact LocallyInvertible.id.congr (small _ (by rw [ConeChart.radius_vertex];exact h.trans p))
     exact n.locallyInvertible_out y
   · intro x
     by_cases y : Y.radius x < b
     · exact (PullsBackAt.refl ..).resp (small _ y)
     refine n.lift (R _ (p.le.trans (le_of_not_gt y))) (R _ ?_)
     rw[z, euclideanRadius.smul_of_nonneg (mul_pos t0 (k.pos _)).le]
     exact (p.le.trans (le_of_not_gt y)).trans (le_mul_of_one_le_left (euclideanRadius.nonneg _)
       ((show 1 = u⁻¹*u from (inv_mul_cancel₀ m.1.ne').symm).le.trans
          (mul_le_mul_of_nonneg_left ((g b le_rfl).symm.le.trans
             (k.mon (le_of_not_gt y))) t0.le)))
   intro x i
   change Y.chart (d (Y.chart.symm (Y.chart x))) = _
   rw[Y.chart.symm_apply_apply, z, e _ i, mul_one]

end ChartGluing

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

namespace euclideanRadius

lemma eventually_outside_ball{A : Set SpaceTime} (s : A ∈ cocompact SpaceTime) :
    ∀ᶠ d in atTop, ∀x, d ≤ euclideanRadius x→x ∈ A := by
  obtain ⟨K, y, m⟩ := mem_cocompact.mp s
  obtain ⟨b, h⟩ := (y.image continuous).bddAbove
  filter_upwards [eventually_gt_atTop b] with _ t x n
  exact m (fun a => (not_le.mpr (t.trans_le n)) (h ⟨x, a, rfl⟩))

end euclideanRadius

section lists
variable {α β : Type*} {l : List α} {r : List β} {R S : α→β→Prop}

lemma forall₂_more (v : List.Forall₂ R l r) (e : ∀i ∈ l, ∀j ∈ r, R i j → S i j) :
    List.Forall₂ S l r := by
 induction v with
 | nil=> exact .nil
 | cons h _ ih=> exact .cons (e _ List.mem_cons_self _ List.mem_cons_self h)
                       (ih fun i y j z => e i (List.mem_cons_of_mem _ y) j (List.mem_cons_of_mem _ z))

end lists

namespace ChartGluing
variable {l t r : List ConeChart} {N X Y : ConeChart} {A B W : FramedSurface} {p j : ClosedMap}

structure InnerIdentification(t : List ConeChart) (Y : ConeChart) (B Z : FramedSurface)
   (v : List LocatedLink)(β : AmbientHomeomorph)(c u : ℝ) : Prop where
  front : List.Forall₂ (fun y x => ConeChart.Matches β (LocatedLink.translatedChart y) x) v t
  locallyInvertible(x)(i : AvoidsVertices t x) : LocallyInvertible β x
  lift(x) : PullsBackAt Z B β x
  tail(z)(h : c ≤ euclideanRadius z) : β (Y.chart z) = u⁻¹ • z

lemma exists_innerIdentification {a c : ℝ}
 (v : SurfaceMap t Y B j)(h : 0 < a)(w : a < c)
 (R : ∀z, a ≤ euclideanRadius z→PullsBackAt B (Y.link.Cone 0) Y.chart z)
 (inn : ∀i ∈ t, Y.radius (ConeChart.vertex i) ≤ a) :
 ∃s Z, PositiveOrderedCones s Y.link Z ∧ LimitingMovieMap Z j ∧
  ∀ᶠ u in 𝓝[>] (0 : ℝ), ∃β, InnerIdentification t Y B Z s β c u := by
 obtain ⟨b, x, y⟩ := exists_between w
 obtain ⟨s, Z, g, m, o, k⟩ := v
 refine ⟨s, Z, m, k, ?_⟩
 have r := o.inv
 have c0 : 0 < c := h.trans w
 filter_upwards [(tendsto_inv_nhdsGT_zero.atTop_mul_const c0).eventually
     (euclideanRadius.eventually_outside_ball r.agreesAtInfinity),
     Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with u z i
 obtain ⟨f, t', p⟩ := rescale_output i h x y R inn
 refine ⟨g.symm*f, forall₂_more (List.forall₂_map_left_iff.mp r.inputs)
        (fun _ _ i m a => a.trans (t'.matchesInputs i m)),
      fun _ e => (r.locallyInvertible _ (t'.skip _ e)).comp (t'.locallyInvertible _ e),
      fun _ => (r.pull _).comp (t'.preservesSurface _), ?_⟩
 intro q n
 change g.symm (f (Y.chart q)) = _
 rw[p _ n]
 exact z _ (by rw [euclideanRadius.smul_of_nonneg (inv_nonneg.mpr i.1.le)]; exact mul_le_mul_of_nonneg_left n (inv_nonneg.mpr i.1.le))

/-- Witnesses including list front and collar. -/
structure OuterIdentification (l r : List ConeChart) (N X : ConeChart) (D A : FramedSurface)
 (l' r' : List LocatedLink)(s : LocatedLink)(α : AmbientHomeomorph)(b d : ℝ) : Prop where
 read : ConeEquivalence α ((l'++s::r').map LocatedLink.translatedChart) (l++X::r) (standardChart N.link) N D A
 fore : List.Forall₂ (fun y x => ConeChart.Matches α (LocatedLink.translatedChart y) x) l' l
 rear : List.Forall₂ (fun y x => ConeChart.Matches α (LocatedLink.translatedChart y) x) r' r
 eqn(z)(p : euclideanRadius z ≤ b) : α (X.chart z) = s.translatedChart.chart (d • z)
 cp(z)(p : X.radius z ≤ b) : D.AgreeAt s.cone (α z)

lemma exists_outerIdentification {b h : ℝ}
 (v : SurfaceMap (l++X::r) N A p)(j : 0 < b)(i : b < h)
 (R : ∀z, euclideanRadius z ≤ h→PullsBackAt A (X.link.Cone 0) X.chart z)
 (out : ∀y ∈ l++r, h ≤ X.radius (ConeChart.vertex y)) :
 ∃l' r' s D α d, 0 < d ∧
      OuterIdentification l r N X D A l' r' s α b d ∧
      s.1 = X.link ∧ PositiveOrderedCones (l'++s::r') N.link D ∧ LimitingMovieMap D p := by
 obtain ⟨c, e, k⟩ := exists_between i
 obtain ⟨_, D, g, o, v, pD⟩ := v
 obtain ⟨l', s, r', rfl, L, J, U⟩ := charge_split (List.forall₂_map_right_iff.mp v.inputs)
 obtain ⟨m, M, P, Q⟩ := J.inv

 have f0 := o.agreesNearVertex s (List.mem_append.mpr (.inr List.mem_cons_self))
 have f := Q.and (((g.symm.continuous.comp X.chart.continuous).continuousAt (x := 0)).eventually
    (by rw [Function.comp_apply,←ConeChart.vertex,J.inv.base,LocatedLink.translatedChart_vertex]; exact f0 :
       ∀ᶠ x in _, D.AgreeAt s.cone x))

 obtain ⟨u, n, q⟩ := Eventually.exists (((((continuousAt_id (x := (0 : ℝ))).mul_const b).eventually
       (by rw[zero_mul]; exact euclideanRadius.locally_in f: ∀ᶠ w in 𝓝 ((0:ℝ)*b),OAI.Geometry.Skein.Projection.euclideanRadius.closedBall w ⊆ _)).filter_mono nhdsWithin_le_nhds).and
       (Ioc_mem_nhdsGT (zero_lt_one' ℝ) : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioc 0 1))
 have step(z)(y : euclideanRadius z ≤ b) :
     g.symm (X.chart (u • z)) = s.translatedChart.chart (M • u • z) ∧ D.AgreeAt s.cone (g.symm (X.chart (u • z))) :=
     n (show euclideanRadius (u • z) ≤ u*b by rw[euclideanRadius.smul_of_nonneg q.1.le];exact mul_le_mul_of_nonneg_left y q.1.le)

 obtain ⟨f, y, z, B⟩ := rescale_input q j e k R out
 refine ⟨l', r', s, D, g.symm*f, _, mul_pos P q.1, ?_, m, o, pD⟩
 refine ⟨v.inv.mul (y.read z N), ?_, ?_, ?_, ?_⟩
 · exact forall₂_flip (fun _ _ h => h) (forall₂_more L
      (fun i b _ _ a => a.inv.trans (y.matchesInputs i (List.mem_append.mpr (.inl b)))))
 · exact forall₂_flip (fun _ _ h => h) (forall₂_more U
      (fun i b _ _ a => a.inv.trans (y.matchesInputs i (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ b))))))
 · intro t u
   change g.symm (f (X.chart t)) = _
   rw [B _ u, (step _ u).1, mul_smul]
 intro w d
 obtain ⟨x, rfl⟩ := X.chart.surjective w
 rw [ConeChart.radius_chart] at d
 change D.AgreeAt _ (g.symm (f (X.chart x)))
 rw [B _ d];exact (step _ d).2

end ChartGluing

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

lemma ConeChart.radius_pushforward {f : AmbientHomeomorph} (n : SmoothInvertible f) (i : ConeChart)
    (x) :
   (pushforward n i).radius (f x) = i.radius x := by
  change euclideanRadius (i.chart.symm (f.symm (f x))) = _
  rw[f.symm_apply_apply];rfl

namespace ConeInsertion
variable {s : LocatedLink} {ρ : ℝ}

def insertHomeomorph(s : LocatedLink) {ρ : ℝ} (m : 0 < ρ) : AmbientHomeomorph :=
  s.translatedChart.chart * dilationHomeomorph ρ m.ne'

lemma invertible_insertHomeomorph(m : 0 < ρ) : SmoothInvertible (insertHomeomorph s m) :=
  (translation_smoothInvertible _).mul (dilationHomeomorph.smoothInvertible _)

lemma insertHomeomorph_apply(i : 0 < ρ) (z) :
    insertHomeomorph s i z = ρ • z + GenericLink.vertex s.2 := rfl

lemma inverse_insertHomeomorph(m : 0 < ρ) :
    ((insertHomeomorph s m).symm : SpaceTime→SpaceTime) = GenericLink.zoom s.2 0 ρ⁻¹ := by
    funext x
    obtain ⟨x, rfl⟩ := (insertHomeomorph s m).surjective x
    rw [(insertHomeomorph s m).symm_apply_apply, insertHomeomorph_apply, GenericLink.zoom,
        show GenericLink.vertex 0 = 0 from rfl]
    simp [m.ne']

lemma translatedCharts_match (m : 0 < ρ) (i : LocatedLink) :
    ConeChart.Matches (insertHomeomorph s m) (LocatedLink.translatedChart (scaledLink s ρ i))
      i.translatedChart :=
  ⟨rfl, ρ, m, Eventually.of_forall fun x => by
     rw[insertHomeomorph_apply]
     change _ • (x+GenericLink.vertex i.2) + _ = _+GenericLink.vertex (ρ • i.2+s.2)
     rw [smul_add, add_assoc]
     simp [GenericLink.vertex]⟩

end ConeInsertion

lemma inverse_avoidsVertices {f : AmbientHomeomorph} (y : SmoothInvertible f) (x : SpaceTime)
    {t : List ConeChart}
   (e : AvoidsVertices (t.map (ConeChart.pushforward y)) x) : AvoidsVertices t (f.symm x) :=
   fun i a v => e (ConeChart.pushforward y i) (List.mem_map.mpr ⟨_, a, rfl⟩) (f.symm_apply_eq.mp v)

open ConeInsertion
namespace ChartGluing
variable {l t r : List ConeChart} {l' v r' : List LocatedLink}
   {N Y X : ConeChart}{A D B Z W : FramedSurface}{s : LocatedLink}{p j : ClosedMap}{α β F :
       AmbientHomeomorph}
   {a b c d u h ρ : ℝ}

lemma glue_identifications
   (y : SmoothInvertible F)
   (outer : OuterIdentification l r N (Y.pushforward y) D A l' r' s α b d)
   (inner : InnerIdentification t Y B Z v β c u)

   (out : ∀z ∈ l++r, b ≤ (Y.pushforward y).radius (ConeChart.vertex z))
   (inn : ∀i ∈ t, Y.radius (ConeChart.vertex i) ≤ c)

   (q : 0 < c)(k : c < b)
   (j : 0 < ρ)(m : 0 < u)(ur : ρ = u*d) :
   ∃γ : AmbientHomeomorph,
    (∀x, (Y.pushforward y).radius x < b→(γ : SpaceTime→SpaceTime)=ᶠ[𝓝 x] insertHomeomorph s j ∘ β ∘ F.symm) ∧
    (∀x, c < (Y.pushforward y).radius x→(γ : SpaceTime→SpaceTime)=ᶠ[𝓝 x] α) ∧
    MatchesCharts γ
       ((l'++v.map (scaledLink s ρ)++r').map LocatedLink.translatedChart)
       (l++t.map (ConeChart.pushforward y)++r) (standardChart N.link) N := by
 let φ : AmbientHomeomorph := insertHomeomorph s j * (β *F.symm)
 let X := Y.pushforward y
 obtain ⟨γ, S, T⟩ :=
   LocalHomeomorphisms.glue_at_level X.continuous_radius X.radius_tendsto_atTop k (f := φ) (g := α)
     (by
   intro x e g
   obtain ⟨z, rfl⟩ := X.chart.surjective x
   rw[ConeChart.radius_chart] at e g
   rw[outer.eqn z g.le]
   change s.translatedChart.chart (ρ • (β (F.symm (F (Y.chart z))))) = _
   rw [F.symm_apply_apply, inner.tail _ e.le]
   rw [←mul_smul, ur, mul_right_comm, mul_inv_cancel₀ m.ne', one_mul])

 have rv(i)(e : i ∈ l++r) : c < X.radius (ConeChart.vertex i) := k.trans_le (out _ e)
 refine ⟨γ, S, T, ?_, rfl, ?_, ?_⟩
 · rw[List.forall₂_map_left_iff]
   apply List.rel_append
   swap
   · exact forall₂_more outer.rear (fun _ _ i e h => h.resp
         (T _ (rv _ (List.mem_append.mpr (.inr e)))))
   refine List.rel_append (forall₂_more outer.fore (fun _ _ i e h => h.resp
         (T _ (rv _ (List.mem_append.mpr (.inl e)))))) ?_
   rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]

   refine forall₂_more inner.front fun _ _ i e h =>
      ((translatedCharts_match j _).trans (h.trans (ConeChart.match_pushed y i).inv)).resp (S _ ?_)
   rw[ConeChart.vertex_pushforward, ConeChart.radius_pushforward]
   exact (inn _ e).trans_lt k
 · filter_upwards [outer.read.agreesAtInfinity.eventually,
       (X.radius_tendsto_atTop.comp N.chart.map_cocompact.le).eventually
         (eventually_gt_atTop c)] with z p0 t
   exact ((T _ t).eq_of_nhds).trans p0

 intro x p0
 by_cases g : c < X.radius x
 · refine (outer.read.locallyInvertible x ?_).congr (T _ g)
   intro i v
   rcases List.mem_append.mp v with w|w
   · exact p0 _ (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl w))))
   rcases List.mem_cons.mp w with rfl|w
   · intro n
     change x = X.vertex at n
     rw[n, ConeChart.radius_vertex] at g
     exact asymm q g
   exact p0 _ (List.mem_append.mpr (.inr w))
 refine ((invertible_insertHomeomorph j).locallyInvertible _).comp
   ((inner.locallyInvertible _ ?_).comp ((y.locallyInvertible _).inverse_at)) |>.congr
   (S _ ((le_of_not_gt g).trans_lt k))
 apply inverse_avoidsVertices y _ (t := t)
 intro i v
 exact p0 _ (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr v))))

/-- Use complement of the untouched exterior, not depending on beta. -/
def insertionRegion(X:ConeChart)(a:ℝ)(α:AmbientHomeomorph):Set SpaceTime:={x | X.radius (α.symm x)≤a}

lemma OuterIdentification.hood (o : OuterIdentification l r N X D A l' r' s α b d)
   (i : 0 < a)(j : a < b) :
   insertionRegion X a α ∈𝓝 (GenericLink.vertex s.2) ∧
      ∀x ∈ insertionRegion X a α, D.AgreeAt s.cone x := by
 constructor
 · refine (X.continuous_radius.comp α.symm.continuous).continuousAt (x := GenericLink.vertex s.2)
     (show Iic a∈𝓝 _ from ?_)
   rw[ show GenericLink.vertex s.2 = α (X.chart 0) by rw[o.eqn 0 (by rw [euclideanRadius.zero];exact (i.trans j).le), smul_zero];exact s.translatedChart_vertex.symm ]
   exact Iic_mem_nhds (by rw [Function.comp_apply, α.symm_apply_apply, X.radius_chart, euclideanRadius.zero];exact i)
 intro x w
 have h := o.cp _ ((show _ ≤ a from w).trans j.le)
 rwa [α.apply_symm_apply] at h

lemma replacesCone {γ : AmbientHomeomorph}
   (y : SmoothInvertible F)
   (outer : OuterIdentification l r N (Y.pushforward y) D A l' r' s α b d)
   (inner : InnerIdentification t Y B Z v β c u)
   (k : c < b)
   (j : 0 < ρ)
   (S : ∀x, (Y.pushforward y).radius x < b→(γ : SpaceTime→SpaceTime)=ᶠ[𝓝 x] insertHomeomorph s j ∘
       β ∘ F.symm)
   (T : ∀x, c < (Y.pushforward y).radius x→(γ : SpaceTime→SpaceTime)=ᶠ[𝓝 x] α)
   (w : W.ZeroOffSupport)(z : Z.ZeroOffSupport)(e : D.ZeroOffSupport)
   (on : ∀x, Y.radius x ≤ b → PullsBackAt W B F x)
   (off : ∀x, c ≤ (Y.pushforward y).radius x→PullsBackAt A W id x) :
   ReplacesCone s ρ (insertionRegion (Y.pushforward y) c α) D Z (W.pullback γ.symm) := by
 refine ⟨j, ?_, ?_⟩
 · rintro x m
   obtain ⟨x, rfl⟩ := γ.surjective x
   have h : (Y.pushforward y).radius x ≤ c := by
     by_contra! a
     unfold insertionRegion at m
     rw[(T _ a).eq_of_nhds] at m
     exact (not_le.mpr a) (by simpa using (show (Y.pushforward y).radius (α.symm (α x)) ≤ c from m))
   have f : PullsBackAt B W F.symm x := by
      have v:Y.radius (F.symm x)≤b:= by rw [←ConeChart.radius_pushforward y,F.apply_symm_apply];exact h.trans k.le
      have u := (on _ v).inv
      rwa [F.apply_symm_apply] at u
   have g(u : SpaceTime) : PullsBackAt (insertScaled s ρ Z) Z (insertHomeomorph s j) u := by
      have t :
          PullsBackAt Z (insertScaled s ρ Z) (insertHomeomorph s j).symm
            (insertHomeomorph s j u) := by
          unfold insertScaled
          rw [←inverse_insertHomeomorph j]
          exact PullsBackAt.pullback ((invertible_insertHomeomorph _).locallyInvertible _).inverse
      have v := t.inv; rwa [(insertHomeomorph s j).symm_apply_apply] at v

   exact (((((g _).comp ((inner.lift _).comp f)).resp (S _ (h.trans_lt k))).inv).agrees_pullback w
       (z.etch _))
 intro x m
 obtain ⟨x, rfl⟩ := α.surjective x
 have h : c < (Y.pushforward y).radius x := lt_of_not_ge fun a => m
   (by simpa[insertionRegion] using a)
 rw [←(T _ h).eq_of_nhds]
 exact ((((outer.read.pull _).comp (off _ h.le)).resp (T _ h)).inv).agrees_pullback w e

end ChartGluing

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

open ChartGluing ConeInsertion
variable {l t r : List ConeChart} {N Y : ConeChart} {A B W : FramedSurface} {F : AmbientHomeomorph}
   {p j : ClosedMap}{lo hi : ℝ}

theorem SurfaceMap.substitute (y : SmoothInvertible F)
   (v : SurfaceMap (l++ Y.pushforward y :: r) N A p)
   (w : SurfaceMap t Y B j)
   (p0 : 0 < lo)(range : lo < hi)
   (R : ∀z, euclideanRadius z ≤ hi→PullsBackAt A (Y.link.Cone 0) (Y.pushforward y).chart z)
   (U : ∀z, lo ≤ euclideanRadius z→ PullsBackAt B (Y.link.Cone 0) Y.chart z)
   (out : ∀z ∈ l++r, hi ≤ (Y.pushforward y).radius (ConeChart.vertex z))
   (inn : ∀i ∈ t, Y.radius (ConeChart.vertex i) ≤ lo)

   (z : ConicalSurface (l++t.map (ConeChart.pushforward y)++r) N W)
   (on : ∀x, Y.radius x ≤ hi → PullsBackAt W B F x)
   (off : ∀x, lo ≤ (Y.pushforward y).radius x→PullsBackAt A W id x)
   :
   SurfaceMap (l++t.map (ConeChart.pushforward y)++r) N W ((insertMap l r ConeChart.link j).vcomp p) := by
 obtain ⟨c, u, g⟩ := exists_between range
 obtain ⟨b, n, o⟩ := exists_between g
 have e := p0.trans u

 obtain ⟨l', r', s, D, α, d, d0, L, m, H, K⟩ := exists_outerIdentification v (e.trans n) o R out
 obtain ⟨t', Z, G, U, P⟩ := exists_innerIdentification w p0 u U inn
 change s.1 = Y.link at m
 rw[←m] at G
 obtain ⟨q, f⟩ := L.hood e n
 have t0 : Tendsto (·*d) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨(show Tendsto (·*d) (𝓝 0) (𝓝 0) by
        simpa [ContinuousAt] using (continuousAt_id (x := (0 : ℝ))).mul_const d).mono_left nhdsWithin_le_nhds,
       Eventually.mono (self_mem_nhdsWithin : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u) fun u h => mul_pos h d0⟩
 obtain ⟨a, ⟨β, Bt⟩, p1, Q, V⟩ := Eventually.exists (P.and
   (Eventually.and (self_mem_nhdsWithin : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a)
      (t0.eventually (eventually_substitution H K G U q f))))
 obtain ⟨γ, S, T, J⟩ := glue_identifications y L Bt (fun _ i => o.le.trans (out _ i))
    (fun _ i => (inn _ i).trans u.le) e n (mul_pos p1 d0) p1 rfl

 have E :=
   replacesCone y L Bt n (mul_pos p1 d0) S T z.zeroOffSupport G.zeroOffSupport H.zeroOffSupport
    (fun _ h => on _ (h.trans o.le)) (fun _ h => off _ (u.le.trans h))
 refine ⟨_, _, _, ⟨(J.inv.conicalSurface z).orderedCones Q, E.pos H.positive G.positive⟩,
     J.inv.coneEquivalence z, ?_⟩
 unfold insertMap
 rw[← map_eq_of_forall₂ L.fore Prod.fst _ (fun _ _ h => h.1), ← map_eq_of_forall₂ L.rear Prod.fst _
     (fun _ _ h => h.1)]
 exact V _ E

end

end OAI.Geometry.Skein.Projection
