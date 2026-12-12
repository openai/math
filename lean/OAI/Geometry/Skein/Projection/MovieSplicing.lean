import OAI.Geometry.Skein.Projection.MovingCenters

/-!
Loops of small disjoint links give identity maps. Splice regular movies that agree near their common
time.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

variable {n : ℕ} (C : LinkFamily n)
namespace LinkFamily

lemma eventually_copySupport
 {J : Type}[TopologicalSpace J]
 {X : J→Set Space}
 {x : J} (k : UpperCompactAt X x)
 {q : TransverseCenters n}
 {P : Space→Space→Prop}
 (h : ∀i, ∀v ∈ X x,
     ∀ᶠ z in 𝓝 (C.centerWith i q, v), P z.1 z.2) :
 ∀ᶠ y in 𝓝 ((x, q), (0 : ℝ)), ∀i, ∀v ∈ C.copySupport y.2 y.1.2 i, ∀a ∈ X y.1.1, P v a := by
 refine eventually_all.mpr fun i => ?_
 let p := ((x, q), (0 : ℝ))
 let j := k.back (f := fun z : (J×TransverseCenters n)×ℝ => z.1.1) (d := p) continuousAt_fst.fst
 let s : UpperCompactAt (fun y => C.copySupport y.2 y.1.2 i) p :=
    ((C.copySupport_upperCompactAt (p := q) i).back (d := p) (fun y : (J×TransverseCenters n)×ℝ => (y.2, y.1.2)) (continuousAt_snd.prodMk continuousAt_fst.snd))
 have r := UpperCompactAt.test_near (P := fun a b => P a.2 b.2) s j
 refine (continuousAt_id.prodMk continuousAt_id (x := p)).eventually (r ?_)
 rintro _ ⟨z, _, u⟩ v d
 simp [dilation, p] at u
 subst u
 exact (((continuousAt_fst.snd.prodMk continuousAt_snd.snd (x := ((p, C.centerWith i q), p,
         v)))).eventually
     (h i v d)).mono fun _ b _ _ => b

lemma locally_avoids
 {J : Type}[TopologicalSpace J]
 {X : J→Set Space}
 {x : J} (k : UpperCompactAt X x)
 {q : TransverseCenters n}
 (d : ∀i, C.centerWith i q ∉ X x) :
 ∀ᶠ y in 𝓝 ((x, q), (0 : ℝ)), Avoids C y.2 y.1.2 (X y.1.1) :=
  (eventually_copySupport C (P := fun u v => v ≠ u) k (q := q)
     fun i v a => isOpen_compl_iff.mpr (isClosed_eq continuous_snd continuous_fst) |>.eventually_mem
         (fun e => d i ((show v = C.centerWith i q from e) ▸ a))).mono fun _ p _ => disjoint_left.mpr fun _ s h => p _ _ h _ s rfl

lemma locally_separatedInY {E : FramedSurface} {q : TransverseCenters n}
   (s : RegularSlice (fun _ : ℝ => E) 0 0)
   (h : E.genericSlice 0)
   (m : ∀i, ∀v ∈ (E.slice 0).support, v.2.1 ≠ (q i).1)
   (g : ∀i, RegularFiber (E.slice 0).curve (C.centers i).1) :
    ∀ᶠ r in 𝓝 (0 : ℝ), SeparatedInY C r q (E.slice 0) := by
 have y := eventually_copySupport C (P := fun u v => u.2.1 ≠ v.2.1) s.upperCompact (q := q)
     (fun i v a => (isClosed_eq continuous_fst.snd.fst continuous_snd.snd.fst).isOpen_compl.eventually_mem
        (Ne.symm (m i _ a)))
 let I := framedSlices (fun _ : ℝ => E)
 have n : ∀ᶠ r in 𝓝 (0 : ℝ), ∀i, ∀x ∈ C.ProjectedSupport i r, RegularFiber (E.slice 0).curve x := by
    apply eventually_all.mpr;intro i
    obtain ⟨_, _, v⟩ :=
      (s.genericFiberAt _ (h _)).regular_branches (regularFiber_params (g i)).1
        (regularFiber_params (g i)).2
    exact C.projectedSupport_shrinks i (((continuousAt_const.prodMk continuousAt_id).eventually
          v.eventually_sorted).mono fun x d => ⟨_, _, d.1⟩)
 exact (n.and ((continuousAt_const.prodMk continuousAt_id).eventually y)).mono
     fun _ k i => ⟨k.2 _, k.1 i⟩

variable {E : FramedSurface} {w : ℝ→TransverseCenters n}

abbrev stationarySum (E : FramedSurface) (r : ℝ) (w : TransverseCenters n) :=
  C.AddMovingLinks (constantMovie (E.slice 0)) (fun _ => r) (fun _ => w)

lemma identity_reparam_loop (c : ContDiff ℝ ∞ w) (loop : w 1 = w 0)
    (s : RegularSlice (fun _ : ℝ => E) 0 0) (b : E.ZeroOffSupport)(p : E.genericSlice 0)
    (k : ∀i, RegularFiber (E.slice 0).curve (C.centers i).1)
    (m : ∀i, ∀v ∈ (E.slice 0).support, v.2.1 ≠ (w 0 i).1)
    (h : ∀i, ∀t ∈ unitSegment, C.centerWith i (w t) ∉ (E.slice 0).support) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∀ᶠ e in 𝓝 (0 : ℝ),
     ClosedMovieMap (C.AddMovingLinks (E.pullback (scaleTime e)) (fun _ => r) w) 0 1
       (MovieMap.identity (closedWord ((C.stationarySum E r (w 0)).slice 0))) := by
 let Z : E.ZeroOffSupport := b
 have l:(E.slice 0).ZeroOffSupport:=fun v z=>by change _ ∘L _=_; rw[b _ z];rfl
 have d : ∀ᶠ r in 𝓝 (0 : ℝ), ∀t ∈ unitSegment, Avoids C r (w t) (E.slice 0).support := by
   refine UpperCompactAt.near_uniform isCompact_Icc fun t i => ?_
   exact (((continuousAt_const (x := ((0 : ℝ), t)) (y := ((0 : ℝ), (0 : ℝ)))).prodMk
         (c.continuous.comp continuous_snd).continuousAt).prodMk continuousAt_fst).eventually
      (C.locally_avoids s.upperCompact (q := w t) fun _ => h _ t i)
 filter_upwards [C.identity_moving_loop c loop _ l s.upperCompact.compact k m h,
    eventually_nhdsWithin_of_eventually_nhds C.locally_disjoint_projections,
    eventually_nhdsWithin_of_eventually_nhds d,
    eventually_nhdsWithin_of_eventually_nhds (C.locally_separatedInY s p m k),
    show ∀ᶠ v in 𝓝[>] (0 : ℝ), v ≠ 0 from eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun _ a => ne_of_gt a)]
    with r I i j x v
 let R := fun t : ℝ => r
 let F := constantMovie (E.slice 0)
 let L : GenericLink := ⟨_, l, regular_of_slice s p, p⟩
 have g : RegularSlice (fun _ : ℝ => F) 0 0 := RegularSlice.constant (M := L)
 have D : C.Avoids r (w 0) (F.slice 0).support := slice_constantMovie .. ▸ j _ zero_mem_unitSegment
 have y : RegularSlice (fun _ : ℝ => C.stationarySum E r (w 0)) 0 0 :=
    AddMovingLinks.regularSlice (ρ := fun _ => R) (u := fun _ _ => w 0) C v i
     (Eventually.of_forall fun _ => contDiffAt_const)
     (Eventually.of_forall fun _ => contDiffAt_const)
     g (Eventually.of_forall fun _ => L.zeroOffSupport_constantMovie) D

 have U : (C.stationarySum E r (w 0)).genericSlice 0 :=
    AddMovingLinks.pure (σ := fun _ : ℝ => F) (ρ := fun _ => R) (u := fun _ _ => w 0) C v i
     (Eventually.of_forall fun _ => contDiffAt_const)
     (Eventually.of_forall fun _ => contDiffAt_const)
     g L.zeroOffSupport_constantMovie (show FramedCurve.generic _ from (slice_constantMovie (E.slice 0) _).symm ▸ (show FramedCurve.generic _ from p)) ((slice_constantMovie _ _).symm ▸ x)
 let σ := fun e => C.AddMovingLinks (E.pullback (scaleTime e)) R w
 have f : E.pullback (scaleTime 0) = F := by
    show E.pullback (scaleTime 0) = constantMovie (E.slice 0)
    rw[show scaleTime 0 = freezeTime 0 from funext fun _ => Prod.ext (zero_mul _) rfl,
        pullback_freezeTime]
 have n :
     ClosedMovieMap (σ 0) 0 1 (MovieMap.identity (closedWord
           ((C.stationarySum E r (w 0)).slice 0))) := by
    dsimp only [σ];rw[f];exact I y U
 refine (RegularMovie.locally_isotopic (W := σ) ?_).mono fun _ d => n.isotopy_invariant d
 refine ⟨fun t a => ?_, (RegularMovie.span n.admissible),
     (RegularMovie.begin (σ := fun _ : ℝ => σ 0) n.admissible),
     (RegularMovie.end_ (σ := fun _ : ℝ => σ 0) n.admissible)⟩

 refine AddMovingLinks.regularSlice (ρ := fun _ => R) (σ := fun e => E.pullback (scaleTime e))
    (u := fun _ => w) C v i
     (Eventually.of_forall fun _ => contDiffAt_const)
     (Eventually.of_forall fun _ => c.contDiffAt.comp _ contDiffAt_snd)
     (RegularSlice.scaleTime (σ := fun _ => E) ?_ ?_) (Eventually.of_forall fun _ => b.etch _) ?_
 · simpa using s
 · simpa using p
 simpa [slice_scaleTime] using j t a

end LinkFamily

def affineRescaling {k : ℝ} (v : 0 < k) : AffineTime where
 toOrderIso :=
    { toFun := fun x => x/k
      invFun := fun x => x*k
      left_inv := fun _ => div_mul_cancel₀ _ v.ne'
      right_inv := fun _ => mul_div_cancel_right₀ _ v.ne'
      map_rel_iff' := div_le_div_iff_of_pos_right v }
 scale := k⁻¹
 pos := inv_pos.mpr v
 offset := 0
 form:=fun t=>by show t/k=_; ring

lemma reparam_movingLink {f : ℝ→Space} (L : GenericLink) (c : ContDiff ℝ ∞ f)
   (p : AffineTime)(r : ℝ) :
  (movingLink L (fun _ => r) f).pullback p.lift = movingLink L (fun _ => r) (f ∘ p.toOrderIso) := by
 let q := fun f : ℝ→Space => spatialDilation (fun _ => r⁻¹) (fun x => -r⁻¹ • f x)
 have d(g : ℝ→Space)(h : ContDiff ℝ ∞ g) : Differentiable ℝ (q g) := by
   have := h.differentiable (by simp)
   unfold q spatialDilation dilation;fun_prop
 have b : ContDiff ℝ ∞ p.toOrderIso := by
    rw[funext p.form]
    fun_prop
 change ((constantMovie _).pullback (q f)).pullback _ = (constantMovie _).pullback
   (q (f ∘ p.toOrderIso))
 rw [pullback_comp _ (d _ c) (p.smooth.differentiable (by simp)),
     pullback_constantMovie (c := ((d _ c).comp (p.smooth.differentiable (by simp)))),
     pullback_constantMovie (c := d _ (c.comp b))]
 rfl

namespace LinkFamily
variable {E : FramedSurface} {w : ℝ→TransverseCenters n}

theorem identity_small_loop (c : ContDiff ℝ ∞ w) (loop : w 1 = w 0)
    (s : RegularSlice (fun _ : ℝ => E) 0 0) (b : E.ZeroOffSupport)(p : E.genericSlice 0)
    (k : ∀i, RegularFiber (E.slice 0).curve (C.centers i).1)
    (m : ∀i, ∀v ∈ (E.slice 0).support, v.2.1 ≠ (w 0 i).1)
    (h : ∀i, ∀t ∈ unitSegment, C.centerWith i (w t) ∉ (E.slice 0).support) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
    ∀ᶠ e in 𝓝[>] (0 : ℝ),
     ClosedMovieMap (C.AddMovingLinks E (fun _ => r) (fun t => w (t/e))) 0 e
       (MovieMap.identity (closedWord ((C.stationarySum E r (w 0)).slice 0))) := by
 filter_upwards [C.identity_reparam_loop c loop s b p k m h] with r i
 apply eventually_nhdsWithin_iff.mpr
 filter_upwards [i] with e j v
 have u : 0 < e := v
 have N :=
   AffineTime.closedMovieMap (a := 0) (b := e) (p := affineRescaling u)
     (W := C.AddMovingLinks (E.pullback (scaleTime e)) (fun _ => r) w)
     (i := MovieMap.identity (closedWord ((C.stationarySum E r (w 0)).slice 0)))
 rw [show affineRescaling u 0 = 0 from zero_div _, show affineRescaling u e =
     1 from div_self u.ne'] at N
 specialize N j

 unfold AffineTime.pullback AddMovingLinks movingSum at N
 rw[FramedSurface.pullback_add, FramedSurface.pullback_sum,
    pullback_comp _ (by unfold scaleTime;fun_prop)
       ((affineRescaling u).smooth.differentiable (by simp)),
    show scaleTime e ∘ (affineRescaling u).lift = fun x => x from
      funext fun x=>Prod.ext (show e*(x.1/e)=x.1 by field_simp[u.ne']) rfl, FramedSurface.pullback_id] at N
 simp_rw [reparam_movingLink _ (C.smooth_center_path c _) _ _] at N
 exact N

end LinkFamily

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section
open scoped ContDiff _root_.Topology Classical

open Set Filter
open Lee.Diagram

variable {W Z T : FramedSurface} {t a b : ℝ}

lemma AgreeAtTime.trans (p : AgreeAtTime W Z t) (q : AgreeAtTime Z T t) : AgreeAtTime W T t :=
   fun v => ⟨(p v).1.trans (q v).1, (p v).2.trans (q v).2⟩

lemma AgreeAtTime.refl : AgreeAtTime W W t := fun _ => ⟨Iff.rfl, rfl⟩

lemma ClosedMovieMap.agreeAtTime {i : ClosedMap} (e : ClosedMovieMap W a b i)
    (h : AgreeNearSlab W Z a b) :
    ClosedMovieMap Z a b i :=
 e.isotopy_invariant (h.isotopic e.admissible).symm

def splice (W Z : FramedSurface) (t : ℝ) : FramedSurface where
 support:={p| if p.1≤t then p∈W.support else p∈Z.support}
 conormal := fun p => if p.1 ≤ t then W.conormal p else Z.conormal p

lemma splice_left {x : ℝ} (h : x ≤ t) : AgreeAtTime W (splice W Z t) x := by
 intro v; change (_ ↔ ite _ _ _) ∧ _ = ite _ _ _
 rw [ite_eq_left h, ite_eq_left h]; exact ⟨Iff.rfl, rfl⟩

lemma splice_right {x : ℝ} (h : t < x) : AgreeAtTime Z (splice W Z t) x := by
 intro v; change (_ ↔ ite _ _ _) ∧ _ = ite _ _ _
 rw [ite_eq_right (not_le.mpr h), ite_eq_right (not_le.mpr h)]
 exact ⟨Iff.rfl, rfl⟩

lemma agree_splice {U R : FramedSurface} (h : AgreeAtTime W U t) (f : AgreeAtTime Z R t) (s : ℝ) :
    AgreeAtTime (splice W Z s) (splice U R s) t :=
  if k : t ≤ s then (splice_left k).symm.trans (h.trans (splice_left k))
    else (splice_right (lt_of_not_ge k)).symm.trans (f.trans (splice_right (lt_of_not_ge k)))

variable {J : Type}[NormedAddCommGroup J][NormedSpace ℝ J] {p : J}
 {σ τ : J→FramedSurface}

lemma RegularMovie.splice (f : a < t) (g : t < b)
  (k : ∀ᶠ z in 𝓝 (p, t), AgreeAtTime (σ z.1) (τ z.1) z.2)
  (s : RegularSlab σ p a t)(u : RegularSlab τ p t b)
  (r : (σ p).genericSlice a)(v : (τ p).genericSlice b) :
  RegularMovie (fun q => splice (σ q) (τ q) t) p a b := by
 refine ⟨?_, f.trans g, ?_, ?_⟩
 · intro y i
   rcases lt_trichotomy y t with h|e|h

   · exact (s _ ⟨i.1, h.le⟩).congr ((continuousAt_snd.eventually (gt_mem_nhds h :
       ∀ᶠ z in 𝓝 y, z < t)).mono fun _ m => splice_left m.le)
   · subst y
     apply (s t (right_mem_Icc.mpr f.le)).congr
     exact k.mono fun z h => if j : z.2 ≤ t then splice_left j
         else h.trans (splice_right (lt_of_not_ge j))
   exact (u _ ⟨h.le, i.2⟩).congr ((continuousAt_snd.eventually (lt_mem_nhds h :
       ∀ᶠ z in 𝓝 y, t < z)).mono fun _ m => splice_right m)
 · show FramedCurve.generic _
   rw[←(splice_left (W := σ p) f.le).ends];exact r
 show FramedCurve.generic _
 rw[←(splice_right (Z := τ p) g).ends];exact v

end

end OAI.Geometry.Skein.Projection
