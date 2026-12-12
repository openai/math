import Mathlib.Analysis.Real.Cardinality
import OAI.Geometry.Skein.Projection.MovingSingularities

/-!
A suitable linear projection embeds a sufficiently small surface rectangle. Convex local charts
describe the interior and frontier of its image.
-/

namespace OAI.Geometry.Skein.Projection

noncomputable section

open scoped ContDiff _root_.Topology Classical
open Set Filter

/-- Suitable planar coordinates for given local conormal. -/
def Transverse (f M : SurfaceFrame) := ∀w, f w = 0 → M w = 0 → w = 0

private abbrev assocPlane := ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ TransversePlane

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {σ : J→FramedSurface} {p : J} {v : SpaceTime} {M : SurfaceFrame}

structure SurfaceChart (σ : J→FramedSurface) (p : J) (v : SpaceTime) (M : SurfaceFrame)
  (g : J×TransversePlane→SpaceTime) : Prop where
  base : g (p, M v) = v
  chart_cOne : IsCOneAt g (p, M v)
  right_inv : ∀ᶠ q in 𝓝 (p, M v), g q ∈ (σ q.1).support ∧ M (g q) = q.2
  left_inv : ∀ᶠ q in 𝓝 (p, v), q.2 ∈ (σ q.1).support → g (q.1, M q.2) = q.2

lemma exists_surfaceChart (h : v ∈ (σ p).support) (n : locallyImplicitSurface σ p v)
    (d : Transverse ((σ p).conormal v) M) :
    ∃g, SurfaceChart σ p v M g := by
 obtain ⟨f, c, u, y⟩ := n
 let H := fun z => assocPlane (f z, M z.2)
 have i : IsCOneAt H (p, v) := assocPlane.contDiff.comp_contDiffAt _
   ((c.self_of_nhds.of_le (by simp)).prodMk (M.contDiff.comp_contDiffAt _ contDiffAt_snd))
 have w :
     fiberDeriv H (p, v) = assocPlane.toContinuousLinearMap ∘L (((σ p).conormal v).prod M) := by
    rw [←y.self_of_nhds h]
    exact (assocPlane.hasFDerivAt.comp v ((hasFiberDeriv (c.self_of_nhds.differentiableAt
            (by simp))).prodMk
      M.hasFDerivAt)).fderiv
 obtain ⟨g, r, F, t, s⟩ := implicit_equation i (q := M v)
    (fun z e=>by rw [w] at e; change assocPlane (_,_) = assocPlane (0,0) at e;
                 exact d z (congrArg Prod.fst (assocPlane.injective e)) (congrArg Prod.snd (assocPlane.injective e)))
    (b := fun z => assocPlane (0, z)) (assocPlane.contDiff.comp_contDiffAt _ (contDiffAt_const.prodMk contDiffAt_id))
    (congrArg assocPlane <| Prod.ext (u.self_of_nhds.mp h) rfl)
 refine ⟨_, ⟨r, F, ?_, ?_⟩⟩
 · have m : Tendsto (fun z => (z.1, g z)) (𝓝 (p, M v)) (𝓝 (p, v)) :=
      by simpa [r] using (continuousAt_fst.prodMk F.continuousAt).tendsto
   filter_upwards [t, m.eventually u] with z j b
   exact ⟨b.mpr (congrArg Prod.fst (assocPlane.injective j)), congrArg Prod.snd
       (assocPlane.injective j)⟩
 have m : Tendsto (fun z : J×SpaceTime => ((z.1, M z.2), z.2)) (𝓝 (p, v)) (𝓝 _) :=
    (continuousAt_fst.prodMk (M.continuous.continuousAt.comp continuousAt_snd)).prodMk continuousAt_snd
 exact ((m.eventually s).and u).mono fun z w e =>
   w.1 <| congrArg assocPlane (Prod.ext (w.2.mp e) rfl)

omit [FiniteDimensional ℝ J] in
lemma eventually_transverse (h : v ∈ (σ p).support) (n : locallyImplicitSurface σ p v)
    (d : Transverse ((σ p).conormal v) M) :
    ∀ᶠ z in 𝓝 (p, v), z.2 ∈ (σ z.1).support → Transverse ((σ z.1).conormal z.2) M := by
 obtain ⟨f, c, u, y⟩ := n
 let P := SpaceTime
 let K : Set P := Metric.sphere 0 1
 have t : ∀ᶠ z in 𝓝 (p, v), ∀w ∈ K, (fiberDeriv f z w, M w) ≠ ((0 : TransversePlane), 0) := by
    apply UpperCompactAt.near_uniform (isCompact_sphere 0 1)
    intro w b
    have e : (fiberDeriv f (p, v) w, M w) ≠ ((0 : TransversePlane), 0) := by
      rw [y.self_of_nhds h]
      intro g
      have := d w (congrArg Prod.fst g) (congrArg Prod.snd g)
      simp [this] at b
    exact (((continuous_fiberDeriv (n := 0) (c.self_of_nhds.of_le (by simp))).continuousAt.comp
          (x := ((p, v), w)) (f := Prod.fst) continuousAt_fst
     ).clm_apply continuousAt_snd |>.prodMk (M.continuous.continuousAt.comp continuousAt_snd)).eventually
        (eventually_ne_nhds e)
 filter_upwards [t, y] with z b l k w e q
 by_contra g
 let a := (‖w‖)⁻¹
 apply b (a • w) (by simp [K, norm_smul, a, inv_mul_cancel₀ (norm_ne_zero_iff.mpr g)])
 simp [l k, e, q]

def EmbedsOn (W : FramedSurface) (K : Set SpaceTime) (M : SurfaceFrame) :=
   (∀v ∈ W.support∩K, Transverse (W.conormal v) M) ∧ InjOn M (W.support∩K)

-- Uniform extension from compact core along tube `UpperCompactAt`.
variable {A : Type} [TopologicalSpace A] {F : A→J} {K : A→Set SpaceTime} {a : A}

lemma eventually_embeds (C : ContinuousAt F a)
   (k : UpperCompactAt (fun b => (σ (F b)).support ∩ K b) a)
   (h : ∀v ∈ (σ (F a)).support∩ K a, locallyImplicitSurface σ (F a) v)
   (s : EmbedsOn (σ (F a)) (K a) M) :
   ∃U∈𝓝 a,
    (∀b ∈ U, ∀v ∈ (σ (F b)).support∩K b, Transverse ((σ (F b)).conormal v) M) ∧
    ∀b ∈ U, ∀v ∈ (σ (F b)).support∩K b, ∀b' ∈ U, ∀w ∈ (σ (F b')).support∩K b', F b = F b' → M v =
      M w→v = w := by
 have i := k.test_near k (P := fun x y => F x.1 = F y.1 → M x.2 = M y.2 → x.2 = y.2)
    (by
     intro x e y f
     by_cases b : x = y
     · subst y
       obtain ⟨_, g⟩ := exists_surfaceChart e.1 (h _ e) (s.1 _ e)
       let v := (C.comp (continuousAt_fst (p := (a, x)))).prodMk continuousAt_snd
       filter_upwards [continuousAt_fst.eventually (v.eventually g.left_inv),
        continuousAt_snd.eventually (v.eventually g.left_inv)] with t j o m d q w
       exact (j m.1).symm.trans
          ((congrArg _ (show (_, _) = (F t.2.1, M t.2.2) from Prod.ext q w)).trans (o d.1))
     exact ((M.continuous.continuousAt.comp (continuousAt_fst.snd (x := ((a, x), a, y)))).prodMk
       (M.continuous.continuousAt.comp continuousAt_snd.snd) |>.eventually ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.eventually_mem
       (fun j => b (s.2 e f j)))).mono fun _ j _ _ _ p => (j p).elim)
 obtain ⟨V, q, W, y, l⟩ := mem_nhds_prod_iff.mp i
 have m := k.through (P := fun a x => Transverse ((σ (F a)).conormal x) M) fun x e =>
   (((C.comp (continuousAt_fst (p := (a, x)))).prodMk continuousAt_snd).eventually
      (eventually_transverse e.1 (h _ e) (s.1 _ e))).mono fun _ j g => j g.1
 refine ⟨_ , m.and (inter_mem q y), fun z b => b.1, ?_⟩
 exact fun u b v e t j x d => l (show (u, t) ∈ _ from ⟨b.2.1, j.2.2⟩) _ e _ d

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open scoped ContDiff _root_.Topology Classical
open Set Filter

abbrev Covector := SpaceTime →L[ℝ] ℝ

abbrev dt : Covector := ContinuousLinearMap.fst ℝ ℝ Space

abbrev dx : Covector :=
  ContinuousLinearMap.fst ℝ ℝ TransversePlane ∘L ContinuousLinearMap.snd ℝ ℝ Space

abbrev dy : Covector := ContinuousLinearMap.fst ℝ ℝ ℝ ∘L .snd ℝ ℝ TransversePlane ∘L .snd ℝ ℝ Space

abbrev dz : Covector := ContinuousLinearMap.snd ℝ ℝ ℝ ∘L .snd ℝ ℝ TransversePlane ∘L .snd ℝ ℝ Space

structure ProjectionParameters where
 timeTilt : ℝ
 depthTilt : ℝ
 horizontalTilt : ℝ

def ProjectionParameters.projection (d : ProjectionParameters) : SurfaceFrame :=
  (dt+d.timeTilt • dx).prod (d.depthTilt • dy+dz+d.horizontalTilt • dx)

variable {F : SurfaceFrame} {L : Covector}

abbrev Visible (F : SurfaceFrame) := ∃w, F w = 0 ∧ (dt w, dx w) ≠ (0, 0)

lemma surjective_prod {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] {f : SpaceTime →L[ℝ] U}
    (h : Function.Surjective f) {w : SpaceTime} (v : f w = 0) (j : L w ≠ 0) :
      Function.Surjective (f.prod L) := by
 rintro ⟨q, r⟩
 obtain ⟨u, rfl⟩ := h q
 exact ⟨u + ((r-L u)/L w) • w, Prod.ext (by simp [v]) (by simp [j])⟩

lemma transverse_prod (h : Function.Surjective F) {w} (v : F w = 0) (j : L w ≠ 0)
    {u} (g : F u = 0) (b : L u = 0)
    {R : Covector} (e : R u ≠ 0) : Transverse F (L.prod R) := by
 have h' := surjective_prod (surjective_prod h v j) (w := u) (by simp [g, b]) e
 intro x p q
 apply ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
       (by simp [SpaceTime, Space, TransversePlane, Module.finrank_prod])
    (f := ((F.prod L).prod R).toLinearMap)).mpr h')
 simp [p]
 exact Prod.ext_iff.mp q

lemma exists_common_kernel (F : SurfaceFrame) (L : Covector) :
    ∃u, F u = 0 ∧ L u = 0 ∧ u ≠ 0 := by
 by_contra! h
 have d : Function.Injective (F.prod L) := by
    intro x y e; exact sub_eq_zero.mp (h _ (by rw [map_sub];exact sub_eq_zero.mpr (congrArg Prod.fst e))
       (by rw [map_sub];exact sub_eq_zero.mpr (congrArg Prod.snd e)))

 have i := LinearMap.finrank_le_finrank_of_injective (f := (F.prod L).toLinearMap) d
 norm_num [SpaceTime, Space, TransversePlane, Module.finrank_prod] at i

lemma exists_outside {K : Set ℝ} (e : K.Countable) : ∃s, s ∉ K := by
  by_contra! h
  exact not_countable_univ (e.mono fun x _ => h x)

lemma exists_separating_slope {K : Set TransversePlane} (e : K.Countable) :
    ∃s : ℝ, ∀u ∈ K, u ≠ 0 → u.1+s*u.2 ≠ 0 := by
 obtain ⟨s, t⟩ := exists_outside (e.image (fun u => -u.1/u.2))
 refine ⟨s, ?_⟩
 rintro ⟨x, y⟩ m d k; change x+s*y = 0 at k
 by_cases w : y = 0
 · exact d (Prod.ext (by change x = 0;simpa [w] using k) w)
 exact t ⟨(x, y), m, (div_eq_iff w).mpr (by dsimp; linarith)⟩

lemma exists_separating_plane {K : Set Space} (E : K.Countable) : ∃ h j : ℝ,
    ∀u ∈ K, u ≠ 0 → h*u.2.1+u.2.2+j*u.1 ≠ 0 := by
 obtain ⟨h, t⟩ := exists_separating_slope (E.image fun u => (u.2.2, u.2.1))
 obtain ⟨j, d⟩ := exists_separating_slope (E.image fun u => (h*u.2.1+u.2.2, u.1))
 exact ⟨_, _, fun u i k => d _ (mem_image_of_mem _ i)
     (by
      intro w
      have e := congrArg Prod.fst w
      change h*_+_ = 0 at e
      have b : (u.2.2, u.2.1) ≠ 0 :=
         fun v => k (Prod.ext (congrArg Prod.snd w)
            (Prod.ext (congrArg Prod.snd v) (congrArg Prod.fst v)))
      exact t _ (mem_image_of_mem _ i) b <| (add_comm ..).trans e)⟩

lemma exists_projection {K : Set SpaceTime} (w : K→SurfaceFrame) (m : ∀i, Function.Surjective (w i))
   (e : K.Countable) (h : ∀i, Visible (w i)) :
   ∃ d : ProjectionParameters, (∀i, Transverse (w i) d.projection) ∧ InjOn d.projection K := by
 have := e.to_subtype

 choose X r q using h
 obtain ⟨s, t⟩ := exists_separating_slope (countable_range fun i => (dt (X i), dx (X i)))
 let L := dt+s • dx
 choose Y n u v using fun i => exists_common_kernel (w i) L
 obtain ⟨a, b, j⟩ := exists_separating_plane ((countable_range fun i => (Y i).2).union
   ((e.prod e).image fun z => z.1.2-z.2.2))
 refine ⟨⟨s, a, b⟩, fun i => transverse_prod (m _) (r i) (L := L) (t _ (mem_range_self i) (q i))
      (n i) (u i) ?_, ?_⟩
 · apply j _ (Or.inl (mem_range_self i))
   intro g; apply v _
   have q : (Y i).1+s*(Y i).2.1 = 0 := u i
   exact Prod.ext (by simpa [g] using q) g
 intro x ix y iy g
 have z := (((ProjectionParameters.projection ⟨s, a, b⟩).map_sub x y).trans (sub_eq_zero.mpr g))
 have f : x.2-y.2 = 0 := by
    by_contra d
    exact j _ (.inr ⟨(x, y), ⟨ix, iy⟩, rfl⟩) d (congrArg Prod.snd z)
 exact sub_eq_zero.mp (Prod.ext
   (by have k:(x-y).1+s*(x.2-y.2).1=0:=congrArg Prod.fst z
       simpa [f] using k) f)

variable {a b l r : ℝ} {W : FramedSurface}

def cube (a b l r:ℝ) : Set SpaceTime:={v | v.1∈ Icc a b ∧ v.2.1∈ Icc l r}

def AdmitsProjection (W : FramedSurface) (a b l r : ℝ) :=
  ∃d : ProjectionParameters, EmbedsOn W (cube a b l r) d.projection

variable {d : ProjectionParameters}

lemma distinctDepth_of_embed (h : EmbedsOn W (cube a b l r) d.projection) {t x} (e : t ∈ Icc a b)
    (m : x ∈ Icc l r) :
    DistinctDepth (W.slice t).curve d.depthTilt x := by
    intro v s w z k
    exact congrArg (fun u : SpaceTime => u.2.2)
       (h.2 (x₁ := (t, x, v)) (x₂ := (t, x, w))
          ⟨s, ⟨e, m⟩⟩ ⟨z, e, m⟩ (Prod.ext rfl
             (congrArg (fun j => j+d.horizontalTilt*x)
               (show d.depthTilt*v.1+v.2=d.depthTilt*w.1+w.2 by unfold shearedDepth at k; linarith))))

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
 {σ : J→FramedSurface} {p : J}

lemma eventually_thin (h : RegularSlab σ p a b) (s : AdmitsProjection (σ p) a b l r) :
    ∀ᶠ q in 𝓝 p, AdmitsProjection (σ q) a b l r := by
 have e (W:FramedSurface) : W.support∩cube a b l r=W.rectangle a b l r:=by ext; exact ⟨fun x=>⟨⟨x.2.1,x.1⟩,x.2.2⟩,fun x=>⟨x.1.2,x.1.1,x.2⟩⟩
 obtain ⟨d, s⟩ := s
 obtain ⟨U, z, j, m⟩ := eventually_embeds (σ := σ) (a := p) continuousAt_id
       (K := fun _ => cube a b l r) (by simp_rw [e];exact h.compact_rectangle)
       (fun _ g => (h _ g.2.1).implicitSurface _ g.1)
       s
 exact (eventually_mem_set.mpr z).mono fun _ t => ⟨d, j _ t, fun _ f _ g => m _ t _ f _ t _ g rfl⟩

lemma locally_thin {t x : ℝ} (h : RegularSlice σ p t) (n : ((σ p).fiber t x).Countable)
   (v : ∀z ∈ (σ p).fiber t x, Visible ((σ p).conormal (t, x, z))) :
   ∃U∈𝓝 t, ∃V∈𝓝 x, ∀ a b l r, Icc a b ⊆ U → Icc l r ⊆ V →
       AdmitsProjection (σ p) a b l r := by
 let K:=fun z:TransversePlane=> {w:SpaceTime|w.1=z.1 ∧ w.2.1=z.2}
 have e (w : SpaceTime) (m : w ∈ K (t, x)) : w = (t, x, w.2.2) := Prod.ext m.1 (Prod.ext m.2 rfl)
 have f : ((σ p).support∩K (t, x)).Countable := by
   refine (n.image fun z => (t, x, z)).mono ?_
   intro w m; exact ⟨w.2.2,
     show (t,x,w.2.2)∈(σ p).support by rw [←e _ m.2]; exact m.1,(e _ m.2).symm⟩
 obtain ⟨d, g, z⟩ := exists_projection (fun w => (σ p).conormal w.1) (fun w => by
    rw [e w.1 w.2.2]
    have s: (t,x,w.1.2.2)∈(σ p).support:= by rw [←e w.1 w.2.2];exact w.2.1
    exact h.rank _ s) f (fun w=>by
    rw [e w.1 w.2.2]
    have s: (t,x,w.1.2.2)∈(σ p).support:= by rw [←e w.1 w.2.2];exact w.2.1
    exact v _ s)

 have b :=
   h.upperCompact.back (fun z : TransversePlane => (p, z.1)) (d := (t, x))
     (continuousAt_const.prodMk continuousAt_fst)
 let O:Set SpaceTime:= {z|True}
 -- `UpperCompactAt` for support ∩ K over Q via graph.
 have k : UpperCompactAt (fun z => (σ p).support ∩ K z) (t, x) := by
    refine ⟨?_, fun {U} o j => ?_⟩
    · convert (h.upperCompactFiber x).compact.image (f := fun z : TransversePlane => (t, x, z)) (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      ext ⟨s, y, z⟩
      simp [FramedCurve.curve, OrientedCurve.fiber, FramedCurve.fiber, framedSlices, FramedSurface.slice, K]; grind
    have a := b.through (P := fun y v => v.1 = y.2 → (y.1, v) ∈ U)
      (fun v m => by
       by_cases d : v.1 = x
       · exact ((continuousAt_fst.fst (x := ((t, x), v))|>.prodMk continuousAt_snd).eventually
           (o.eventually_mem (j (show (t, v) ∈ _ from ⟨m, rfl, d⟩)))).mono fun _ h _ _ => h
       exact ((continuousAt_snd.fst (x := ((t, x), v))|>.prodMk continuousAt_fst.snd).eventually
          ((isClosed_eq continuous_fst continuous_snd).isOpen_compl.eventually_mem d)).mono fun _ h _ k => (h k).elim)
    exact a.mono fun y h w m => by
       rcases w with ⟨s, v⟩
       have q : s = y.1 := m.2.1
       subst s
       exact h _ m.1 m.2.2
 obtain ⟨E, w, c, a⟩ := eventually_embeds (σ := σ) (a := (t, x))
    (continuousAt_const (y := p)) k (fun u m => by
      rcases u with ⟨_, _, _⟩;rcases m with ⟨s, rfl, _⟩;exact h.implicitSurface _ s)
      (show EmbedsOn (σ p) (K (t, x)) d.projection from ⟨fun _ y => g ⟨_, y⟩, z⟩)
 obtain ⟨U, u, Y, y, m⟩ := mem_nhds_prod_iff.mp w
 exact ⟨_, u, _, y, fun j l r g s t => ⟨d, fun _ b => c (_, _) (m ⟨s b.2.1, t b.2.2⟩) _
       ⟨b.1, rfl, rfl⟩,
   fun _ b _ e => a (_, _) (m ⟨s b.2.1, t b.2.2⟩) _ ⟨b.1, rfl, rfl⟩ (_, _) (m ⟨s e.2.1, t e.2.2⟩) _ ⟨e.1, rfl, rfl⟩ rfl⟩⟩

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open scoped ContDiff _root_.Topology Classical
open Set Filter

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {a b l r t : ℝ} {W : FramedSurface} {σ : J→FramedSurface} {p : J}

abbrev timeX : SurfaceFrame := dt.prod dx

abbrev timeY : SurfaceFrame := dt.prod dy

lemma transverse_timeX {f : SurfaceFrame} {m : Space→L[ℝ] ℝ}
    (e : m (tangent (f ∘L .inr ℝ ℝ Space)) ≠ 0) :
    Transverse f (dt.prod (m ∘L ContinuousLinearMap.snd ℝ ℝ Space)) := by
 intro w s d
 rcases w with ⟨b, v⟩
 have k : b = 0 := congrArg Prod.fst d
 have j : m v = 0 := congrArg Prod.snd d
 subst b
 have n := ker_vector_parallel (z := show (f ∘L .inr ℝ ℝ Space) v = 0 from s) m
 rw [j, zero_smul] at n
 exact Prod.ext rfl ((smul_eq_zero.mp n).resolve_left e)

lemma FramedSurface.regularSide.point {x : ℝ} {v : SpaceTime}
    (s : FramedSurface.regularSide W a b x) (e : v ∈ W.slab a b) (m : v.2.1 = x) :
   Transverse (W.conormal v) timeX := by
 subst x
 exact transverse_timeX (m := .fst ℝ ℝ TransversePlane) ((regularFiber_params (s _ e.1)).1 _ e.2)

def FramedSurface.timeTransverse (W : FramedSurface) (t l r : ℝ) :=
  ∀v, (t, v) ∈ W.support → v.1 ∈ Icc l r →
    Transverse (W.conormal (t, v)) timeX ∨ Transverse (W.conormal (t, v)) timeY

lemma FramedSurface.genericOn.ten (k : W.genericOn t l r) : W.timeTransverse t l r := by
 intro v e y
 by_cases d : vx ((W.slice t).conormal v) = 0
 · exact .inr (transverse_timeX (m := ContinuousLinearMap.fst ℝ ℝ ℝ ∘L .snd ℝ ℝ TransversePlane)
    (((k _ y).fold _ e d).1))
 exact .inl (transverse_timeX (m := .fst ℝ ℝ TransversePlane) d)

omit [FiniteDimensional ℝ J] in
lemma RegularSlice.eventually_timeTransverse (n : RegularSlice σ p t)
     (k : (σ p).timeTransverse t l r) : ∀ᶠ q in 𝓝 p, (σ q).timeTransverse t l r := by
 let h :=
   UpperCompactAt.inter (n.upperCompact.back (d := p) _ (continuousAt_id.prodMk continuousAt_const))
     {z:J×Space | z.2.1∈Icc l r} (isClosed_Icc.preimage continuous_snd.fst)
 have e := h.through (P := fun q v =>
    Transverse ((σ q).conormal (t,v)) timeX ∨ Transverse ((σ q).conormal (t,v)) timeY) (by
     intro v y
     have w (R : SurfaceFrame) (g : Transverse ((σ p).conormal (t, v)) R) :
        ∀ᶠ z in 𝓝 (p, v), (t, z.2) ∈ (σ z.1).support → Transverse ((σ z.1).conormal (t, z.2)) R :=
       (continuousAt_fst.prodMk (continuousAt_const.prodMk continuousAt_snd)).eventually
          (eventually_transverse y.1 (n.implicitSurface _ y.1) g)
     rcases k _ y.1 y.2 with a|b
     exacts [(w _ a).mono fun _ j f => .inl (j f.1), (w _ b).mono fun _ j f => .inr (j f.1)])
 exact e.mono fun _ u _ q z => u _ ⟨q, z⟩

structure RegularBoundary (W : FramedSurface) (a b l r : ℝ) : Prop where
 span : a < b
 wide : l < r
 left : W.regularSide a b l
 right : W.regularSide a b r
 base : W.timeTransverse a l r
 cap : W.timeTransverse b l r

def core (a b l r:ℝ) : Set SpaceTime := {v | v.1∈Ioo a b ∧ v.2.1∈ Ioo l r}

lemma core_open : IsOpen (core a b l r) :=
 (isOpen_Ioo.preimage continuous_fst).inter (isOpen_Ioo.preimage continuous_snd.fst)

lemma core_cube : core a b l r ⊆ cube a b l r :=
  fun _ v => ⟨⟨v.1.1.le, v.1.2.le⟩, v.2.1.le, v.2.2.le⟩

variable {v : SpaceTime}

def FramedSurface.border (W : FramedSurface) (a b l r : ℝ) := W.rectangle a b l r \ core a b l r

structure ConvexChart (σ : J→FramedSurface) (p : J) (v : SpaceTime) (a b l r : ℝ)
  (M : SurfaceFrame) (g : J×TransversePlane→SpaceTime) (K K₀ : Set TransversePlane) :
    Prop extends SurfaceChart σ p v M g where
  mem : M v ∈ K
  closed : IsClosed K
  convex : Convex ℝ K
  interior_eq : K₀ = interior K
  closure_eq : closure K₀ = K
  keep : ∀ᶠ z in 𝓝 (p, M v),
    (z.2 ∈ K ↔ g z ∈ cube a b l r) ∧
    (z.2 ∈ K₀ ↔ g z ∈ core a b l r)

lemma exists_convexChart {M₁ : SurfaceFrame} (n : RegularSlab σ p a b)
    (s : RegularBoundary (σ p) a b l r)
    (d : EmbedsOn (σ p) (cube a b l r) M₁)
    (e : v ∈ (σ p).rectangle a b l r) :
    ∃M g K K₀, ConvexChart σ p v a b l r M g K K₀ := by
 have w := (n _ e.1.1).implicitSurface _ e.1.2
 by_cases h : v ∈ core a b l r
 · obtain ⟨g, z⟩ := exists_surfaceChart e.1.2 w (d.1 _ ⟨e.1.2, e.1.1, e.2⟩)
   exact ⟨_, _, univ, univ, ⟨z, trivial, isClosed_univ, convex_univ, interior_univ.symm,
       closure_univ, (z.chart_cOne.continuousAt.eventually (core_open.eventually_mem
          (show g (p,M₁ v)∈core a b l r from by rw [z.base];exact h))).mono fun _ m=>
           ⟨iff_of_true trivial (core_cube m), iff_of_true trivial m⟩⟩⟩
 have x : Transverse ((σ p).conormal v) timeX ∨
   Transverse ((σ p).conormal v) timeY ∧ v.2.1 ∈ Ioo l r := by
      rcases eq_or_lt_of_le e.2.1 with b|b
      · exact .inl (s.left.point e.1 b.symm)
      rcases eq_or_lt_of_le e.2.2 with c|c
      · exact .inl (s.right.point e.1 c)
      have j : Transverse ((σ p).conormal v) timeX ∨ Transverse ((σ p).conormal v) timeY := by
        rcases eq_or_lt_of_le e.1.1.1 with u|u
        · let m := s.base;rw [u] at m;exact m _ e.1.2 e.2
        rcases eq_or_lt_of_le e.1.1.2 with y|y
        · let m := s.cap; rw [←y] at m; exact m _ e.1.2 e.2
        exact (h ⟨⟨u, y⟩, b, c⟩).elim
      exact j.imp id fun m => ⟨m, b, c⟩
 have i : closure (Ioo a b) = Icc a b := closure_Ioo s.span.ne
 rcases x with j|⟨j,k⟩
 · obtain ⟨g, z⟩ := exists_surfaceChart e.1.2 w j
   refine ⟨timeX, g, Icc a b ×ˢ Icc l r, Ioo a b ×ˢ Ioo l r,
        ⟨z,⟨e.1.1,e.2⟩,isClosed_Icc.prod isClosed_Icc,(convex_Icc ..).prod (convex_Icc ..),by rw [interior_prod_eq];simp,by
             rw [closure_prod_eq, i, closure_Ioo s.wide.ne], ?_⟩⟩
   filter_upwards [z.right_inv] with t y
   exact ⟨Iff.of_eq (congrArg _ y.2.symm), Iff.of_eq (congrArg _ y.2.symm)⟩
 obtain ⟨g, z⟩ := exists_surfaceChart e.1.2 w j
 refine ⟨timeY, g, Icc a b ×ˢ univ, Ioo a b ×ˢ univ,
        ⟨z,⟨e.1.1,trivial⟩,isClosed_Icc.prod isClosed_univ,(convex_Icc ..).prod convex_univ,by rw [interior_prod_eq];simp,by
             rw [closure_prod_eq, i, closure_univ], ?_⟩⟩
 filter_upwards [z.right_inv, z.chart_cOne.continuousAt.eventually
      ((isOpen_Ioo.preimage continuous_snd.fst).eventually_mem
        (by rw [z.base]; exact k))] with t y k
 have x : (g t).2.1 ∈ Ioo l r := k
 have n : (g t).1 = t.2.1 := congrArg Prod.fst y.2
 exact ⟨⟨fun h => ⟨n.symm ▸ h.1, x.1.le, x.2.le⟩, fun h => ⟨n ▸ h.1, trivial⟩⟩,
      ⟨fun h => ⟨n.symm ▸ h.1, x⟩, fun h => ⟨n ▸ h.1, trivial⟩⟩⟩

variable {M₁ : SurfaceFrame}

lemma mem_interior_image (h : RegularSlab σ p a b) (d : EmbedsOn (σ p) (cube a b l r) M₁)
    (e : v ∈ (σ p).rectangle a b l r) (j : v ∈ core a b l r) :
    M₁ v ∈ interior (M₁ '' (σ p).rectangle a b l r) := by
 obtain ⟨g, s⟩ :=
   exists_surfaceChart e.1.2 ((h _ e.1.1).implicitSurface _ e.1.2) (d.1 _ ⟨e.1.2, e.1.1, e.2⟩)
 rw [mem_interior_iff_mem_nhds]
 have m := s.chart_cOne.continuousAt.eventually
     (core_open.eventually_mem (show g (p, M₁ v) ∈ core a b l r by rw [s.base]; exact j))
 exact ((continuousAt_const.prodMk continuousAt_id).eventually (s.right_inv.and m)).mono
       fun _ y => ⟨_, ⟨⟨(core_cube y.2).1, y.1.1⟩, (core_cube y.2).2⟩, y.1.2⟩

lemma closure_interior_image (h : RegularSlab σ p a b) (s : RegularBoundary (σ p) a b l r)
    (d : EmbedsOn (σ p) (cube a b l r) M₁) :
    closure (interior (M₁ '' (σ p).rectangle a b l r)) = M₁ '' (σ p).rectangle a b l r := by
 refine le_antisymm (closure_minimal interior_subset
   (h.compact_rectangle.compact.image M₁.continuous).isClosed) ?_
 rintro _ ⟨x, e, rfl⟩
 obtain ⟨M, g, K, S, j⟩ := exists_convexChart h s d e
 rw [mem_closure_iff_frequently]
 have c : Tendsto (fun w => M₁ (g (p, w))) (𝓝 (M x)) (𝓝 (M₁ x)) := by
    simpa [Function.comp_def, j.base] using
      (M₁.continuous.continuousAt.comp (j.chart_cOne.continuousAt.comp
       (f := fun w => (p, w)) (continuousAt_const.prodMk continuousAt_id))).tendsto
 have f : ∃ᶠ y in 𝓝 (M x), y ∈ S := mem_closure_iff_frequently.mp (j.closure_eq.symm ▸ j.mem)
 exact c.frequently <| (f.and_eventually ((continuousAt_const.prodMk continuousAt_id).eventually
     (j.right_inv.and j.keep))).mono fun _ w =>
      mem_interior_image h d
       ⟨⟨(w.2.2.1.mp ((j.interior_eq ▸ interior_subset) w.1)).1, w.2.1.1⟩,
           (w.2.2.1.mp ((j.interior_eq ▸ interior_subset) w.1)).2⟩
       (w.2.2.2.mp w.1)

lemma frontier_image (h : RegularSlab σ p a b) (s : RegularBoundary (σ p) a b l r)
    (d : EmbedsOn (σ p) (cube a b l r) M₁) :
    frontier (M₁ '' (σ p).rectangle a b l r) = M₁ '' (σ p).border a b l r := by
 rw [(h.compact_rectangle.compact.image M₁.continuous).isClosed.frontier_eq]
 apply le_antisymm
 · rintro _ ⟨⟨x, m, rfl⟩, u⟩; exact ⟨_, ⟨m, fun i => u (mem_interior_image h d m i)⟩, rfl⟩
 rintro _ ⟨x, ⟨e, j⟩, rfl⟩
 refine ⟨mem_image_of_mem _ e, fun i => ?_⟩
 obtain ⟨M, g, K, U, m⟩ := exists_convexChart h s d e
 suffices m' : ∀ᶠ y in 𝓝 x, y ∈ (σ p).support → y ∈ cube a b l r by
    apply j; rw [←m.base]
    apply m.keep.self_of_nhds.2.mp
    rw [m.interior_eq, mem_interior_iff_mem_nhds]
    have t : Tendsto (fun y => g (p, y)) (𝓝 (M x)) (𝓝 x) := by
       simpa [Function.comp_def, m.base] using (m.chart_cOne.continuousAt.comp
          (f := fun y => (p, y)) (continuousAt_const.prodMk continuousAt_id)).tendsto
    exact ((t.eventually m').and
           ((continuousAt_const.prodMk continuousAt_id).eventually (m.right_inv.and m.keep))).mono
       fun _ y => y.2.2.1.mpr (y.1 y.2.1.1)
 obtain ⟨c, n⟩ :=
   exists_surfaceChart e.1.2 ((h _ e.1.1).implicitSurface _ e.1.2) (d.1 _ ⟨e.1.2, e.1.1, e.2⟩)
 let O:=interior {y|(y∈(σ p).support → c (p,M₁ y)=y)}
 have A : x ∈ O :=
   mem_interior_iff_mem_nhds.mpr ((continuousAt_const.prodMk continuousAt_id).eventually n.left_inv)
 have C := (h.compact_rectangle (l := l) (r := r)).compact
 let S := M₁ '' ((σ p).rectangle a b l r \ O)
 have b : M₁ x ∉ S := by
   rintro ⟨z, ⟨g, k⟩, v⟩
   exact k ((d.2 ⟨g.1.2, g.1.1, g.2⟩ ⟨e.1.2, e.1.1, e.2⟩ v).symm ▸ A)
 filter_upwards [M₁.continuous.continuousAt.eventually (mem_interior_iff_mem_nhds.mp i),
    M₁.continuous.continuousAt.eventually (((C.diff isOpen_interior).image M₁.continuous).isClosed.isOpen_compl.eventually_mem b),
    isOpen_interior.eventually_mem A] with y u l k r
 obtain ⟨w, e, v⟩ := u
 have f:w∈O:=by by_contra q; exact l ⟨_,⟨e,q⟩,v⟩
 have g := interior_subset f e.1.2
 rw [v, interior_subset k r] at g
 rw [g]
 exact ⟨e.1.1, e.2⟩

end

end OAI.Geometry.Skein.Projection

namespace OAI.Geometry.Skein.Projection

noncomputable section

open scoped ContDiff _root_.Topology Classical
open Set Filter

section Freq
variable {J : Type} [TopologicalSpace J] {p : J}
   {X : Type} [TopologicalSpace X] [RegularSpace X] {s : J→Set X}

def ColorsConstantOn (s : Set X) (U : Set X) :=
    ∀f : X→Bool, ContinuousOn f s → ∀x ∈ s∩U, ∀y ∈ s∩U, f x = f y

lemma exists_finite_colorings
   (h : UpperCompactAt s p)
   (k : ∀x ∈ s p, ∃U∈𝓝 x, ∀ᶠ q in 𝓝 p, ColorsConstantOn (s q) U)
   (c : ∀x ∈ s p, ∀V∈𝓝 x, ∀ᶠ q in 𝓝 p, (s q∩V).Nonempty) :
   ∃D : Set (X→Bool), D.Finite ∧
     (∀ᶠ q in 𝓝 p, ∀ f : X→Bool, ContinuousOn f (s q) → ∃g ∈ D, EqOn f g (s q)) ∧
     ∀g ∈ D, ∀x ∈ s p, ContinuousAt g x := by
 choose V v t using fun x : s p => k _ x.2
 choose T o d n using fun x => exists_mem_nhds_isClosed_subset (interior_mem_nhds.mpr (v x))

 obtain ⟨I, r⟩ := h.compact.elim_finite_subcover (fun x => interior (T x))
     (fun _ => isOpen_interior) (fun x e => mem_iUnion.mpr
       ⟨⟨_, e⟩, mem_interior_iff_mem_nhds.mpr (o ⟨x, e⟩)⟩)
 let agree := fun f : I→Bool => ∀ i j : I, (s p ∩ T i.1 ∩ T j.1).Nonempty → f i = f j
 let E := ⋃i ∈ I, interior (T i)
 have b : IsOpen E := isOpen_biUnion fun _ _ => isOpen_interior
 choose R a using fun x : E => show ∃i : I, x.1 ∈ T i.1 from by
     obtain ⟨_, g, j⟩ := mem_iUnion₂.mp x.2
     exact ⟨⟨_, g⟩, interior_subset j⟩
 let name := fun (f : I→Bool) (x : X) => if l : x ∈ E then f (R ⟨x, l⟩) else false
 refine ⟨name '' {f|agree f},(toFinite _).image _,?_,?_⟩
 swap
 · rintro _ ⟨f, hf, rfl⟩ x j
   apply continuousAt_const.congr_of_eventuallyEq (f := fun _ => f (R ⟨x, r j⟩))
   have k : ∀ᶠ y in 𝓝 x, ∀i : I, y ∈ T i.1 → x ∈ T i.1 :=
     eventually_all.mpr fun i => if e : x ∈ T i.1 then
       Eventually.of_forall fun _ _ => e else ((d _).isOpen_compl.eventually_mem e).mono fun _ h m =>
        (h m).elim
   filter_upwards [k, b.eventually_mem (r j)] with y h g
   rw [show name f y = f (R ⟨y, g⟩) by simp [name, g]]
   exact hf _ _ ⟨x, ⟨j, h _ (a _)⟩, a _⟩
 have y : ∀ᶠ q in 𝓝 p, ∀i j : I, (s p∩T i.1∩T j.1).Nonempty →
        (s q∩V i.1∩V j.1).Nonempty := eventually_all.mpr fun i => eventually_all.mpr fun j => by
    by_cases e : (s p∩T i.1∩T j.1).Nonempty
    · obtain ⟨x, ⟨u, k⟩, l⟩ := e
      exact (c _ u _ (inter_mem (mem_interior_iff_mem_nhds.mp (n _ k))
         (mem_interior_iff_mem_nhds.mp (n _ l)))).mono fun _ s _ =>
           s.mono fun _ a => ⟨⟨a.1, a.2.1⟩, a.2.2⟩
    exact Eventually.of_forall fun _ u => (e u).elim
 filter_upwards [h.eventually_subset b r, y, eventually_all.mpr (fun i : I => t i.1)] with z w l k f
   j
 have lin : ∀i : I, ∃r : Bool, ∀x ∈ s z∩V i.1, f x = r := by
    intro i
    by_cases m : (s z∩V i.1).Nonempty
    · obtain ⟨x, e⟩ := m;exact ⟨_, fun _ m => k i _ j _ m _ e⟩
    exact ⟨false, fun _ h => (m ⟨_, h⟩).elim⟩
 choose F u using lin
 refine ⟨_, ⟨F, ?_, rfl⟩, ?_⟩
 · intro i j y
   obtain ⟨x, p, t⟩ := l _ _ y
   exact (u _ _ p).symm.trans (u _ _ ⟨p.1, t⟩)
 intro x e
 rw [show name F x = F (R ⟨x, w e⟩) by simp [name, w e]]
 exact u _ _ ⟨e, interior_subset (n _ (a _))⟩

omit [RegularSpace X] in
lemma eventually_continuousOn {D : Set (X→Bool)} (h : UpperCompactAt s p)
    (m : D.Finite) (c : ∀g ∈ D, ∀x ∈ s p, ContinuousAt g x) :
    ∀ᶠ q in 𝓝 p, ∀g ∈ D, ContinuousOn g (s q) := by
 apply eventually_all_finite m |>.mpr
 intro g d
 have e : ∀x ∈ s p, ∀ᶠ y in 𝓝 x, ContinuousAt g y := by
    intro x b
    have h' : ∀ᶠ y in 𝓝 x, g x = g y := ((c g d x b).eventually
        ((isOpen_discrete _).eventually_mem (mem_singleton _))).mono fun _ e => Eq.symm e
    exact h'.eventually_nhds.mono fun y m => continuousAt_const.congr m
 exact (h.eventually_subset isOpen_interior fun x b => mem_interior_iff_mem_nhds.mpr (e _ b)).mono
     fun q j _ s=>(interior_subset (s:={x|ContinuousAt g x}) (j s)).continuousWithinAt

end Freq

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J] [FiniteDimensional ℝ J]
  {a b l r : ℝ} {σ : J→FramedSurface} {p : J}

def FiniteColorRepresentatives (σ : J→FramedSurface) (p : J) (a b l r : ℝ) :=
  ∃D : Set SurfaceColoring, D.Finite ∧
   (∀f ∈ D, ∀x ∈ (σ p).rectangle a b l r, ContinuousAt f x) ∧
   ∀ᶠ q in 𝓝 p, (∀f ∈ D, ContinuousOn f ((σ q).rectangle a b l r)) ∧
      ∀f : SurfaceColoring, ContinuousOn f ((σ q).rectangle a b l r)→ ∃g ∈ D,
        EqOn f g ((σ q).rectangle a b l r)

lemma finite_color_representatives (h : RegularSlab σ p a b) (s : RegularBoundary (σ p) a b l r)
     (d : AdmitsProjection (σ p) a b l r) : FiniteColorRepresentatives σ p a b l r := by
 obtain ⟨d, c⟩ := d
 suffices y : ∃D : Set SurfaceColoring, D.Finite ∧
     (∀ᶠ q in 𝓝 p, ∀ f : SurfaceColoring, ContinuousOn f ((σ q).rectangle a b l r) →
        ∃g ∈ D, EqOn f g ((σ q).rectangle a b l r)) ∧
     ∀g ∈ D, ∀x ∈ (σ p).rectangle a b l r, ContinuousAt g x by
       obtain ⟨D, E, Y, G⟩ := y; exact ⟨_, E, G, (eventually_continuousOn h.compact_rectangle E G).and Y⟩
 apply exists_finite_colorings h.compact_rectangle
 · intro x e
   obtain ⟨M, g, K, U, m⟩ := exists_convexChart h s c e
   obtain ⟨W, w, V, fJ, j⟩ := mem_nhds_prod_iff.mp
      ((m.chart_cOne.eventually (by simp)).and (m.keep.and m.right_inv))
   obtain ⟨z, o, R⟩ := Metric.mem_nhds_iff.mp fJ
   obtain ⟨A, y, T, u, l₁⟩ := mem_nhds_prod_iff.mp m.left_inv
   refine ⟨_, inter_mem u (M.continuous.continuousAt.eventually
      (Metric.ball_mem_nhds _ o)), ?_⟩
   filter_upwards [eventually_mem_set.mpr w, eventually_mem_set.mpr y] with q aw y f F
   let B := Metric.ball (M x) z
   let S := (σ q).rectangle a b l r
   have h0 (v : TransversePlane) (e : v ∈ B) := j (show (q, v) ∈ _ from ⟨aw, R e⟩)
   have k:{v:SpaceTime|v∈S∩T∩(M⁻¹' B)} ⊆ (fun v=>g (q,v)) '' (B ∩ K):=by
      rintro v ⟨⟨t, o⟩, b⟩
      have i := l₁ (show (q, v) ∈ _ from ⟨y, o⟩) t.1.2
      exact ⟨_, ⟨b, (h0 _ b).2.1.1.mpr (by rw [i];exact ⟨t.1.1, t.2⟩)⟩, i⟩
   have b' := ((convex_ball (M x) z).inter m.convex).isPreconnected.image (f := fun v => g (q, v))
      (fun _ d => (((h0 _ d.1).1.continuousAt).comp
        (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt)
   have P : (fun v => g (q, v)) '' (B∩K) ⊆ S := by
      rintro _ ⟨i, t, rfl⟩
      have d := (h0 _ t.1).2.1.1.mp t.2
      exact ⟨⟨d.1, (h0 _ t.1).2.2.1⟩, d.2⟩
   exact fun v j z g => b'.constant (F.mono P)
      (k ⟨⟨j.1, j.2.1⟩, j.2.2⟩) (k ⟨⟨g.1, g.2.1⟩, g.2.2⟩)
 intro x e V j
 obtain ⟨M, g, K, U, m⟩ := exists_convexChart h s c e
 refine ((continuousAt_id.prodMk continuousAt_const).eventually
    (m.right_inv.and (m.keep.and (m.chart_cOne.continuousAt.eventually (by rw [m.base];exact j))))).mono fun q t=>?_
 have b := t.2.1.1.mp m.mem
 exact ⟨_, ⟨⟨b.1, t.1.1⟩, b.2⟩, t.2.2⟩

end

end OAI.Geometry.Skein.Projection
