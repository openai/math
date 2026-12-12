import Mathlib.Topology.TietzeExtension
import OAI.Geometry.DifferentialTopology.AmbientIsotopy
import OAI.Geometry.DifferentialTopology.Orientation

/-!
Extend families of embeddings and compatible thickenings to ambient isotopies with prescribed
support.
-/

namespace OAI

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open OAI.Geometry.Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z E : Type}
 [TopologicalSpace X] [Geometry.DifferentialTopology.SmoothRetract X] [TopologicalSpace Y]
   [Geometry.DifferentialTopology.SmoothRetract Y] [TopologicalSpace Z]
   [Geometry.DifferentialTopology.SmoothRetract Z]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section
variable {T W : Type*}[TopologicalSpace T][TopologicalSpace W]
  {K L : Set T}{f g : T→W}

lemma Geometry.DifferentialTopology.glue_continuousOn (k : IsClosed K) (l : IsClosed L)
    (a : ContinuousOn f K)(b : ContinuousOn g L)(e : EqOn f g (K∩L)) :
    ∃v : T→W, ContinuousOn v (K∪L) ∧ EqOn v f K ∧ EqOn v g L := by
 classical
 let v := K.piecewise f g
 have d : EqOn v f K := fun _ m => ite_eq_left m
 have r : EqOn v g L := fun _ m => by
    unfold v
    rename_i x; by_cases h : x ∈ K
    · exact (d h).trans (e ⟨h, m⟩)
    exact ite_eq_right h
 exact ⟨_, ContinuousOn.union_of_isClosed (a.congr d) (b.congr r) k l, d, r⟩

end

section
variable {X : Type}[TopologicalSpace X][NormalSpace X]
variable {K : Set X} {f : X→Y}

lemma Geometry.DifferentialTopology.tietze_euclideanRetract {f : X→E} (k : IsClosed K)
    (c : ContinuousOn f K) :
    ∃g, Continuous g ∧ EqOn g f K := by
 have : TietzeExtension.{0} E := TietzeExtension.of_homeo
       (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.toHomeomorph
 obtain ⟨g, e⟩ := ContinuousMap.exists_restrict_eq k
    (⟨_, continuousOn_iff_continuous_domRestrict.mp c⟩ : C(↥K, E))
 exact ⟨_, g.continuous, fun x m => ContinuousMap.congr_fun e ⟨x, m⟩⟩

lemma Geometry.DifferentialTopology.extends_continuously_near (k : IsClosed K)
    (c : ContinuousOn f K) :
    ∃g : X→Y, (∀x ∈ K, ∀ᶠy in 𝓝 x, ContinuousAt g y) ∧ EqOn g f K := by
 cases isEmpty_or_nonempty X
 · exact ⟨f, fun x => isEmptyElim x, fun _ _ => rfl⟩
 have : Nonempty Y := Nonempty.map f inferInstance
 obtain ⟨g, c, d⟩ :=
   Geometry.DifferentialTopology.tietze_euclideanRetract k
     ((Geometry.DifferentialTopology.continuous_embed Y).comp_continuousOn c)
 refine ⟨retract∘g, ?_, fun x i => by rw[comp_apply, d i];exact Geometry.DifferentialTopology.SmoothRetract.retract_embed _⟩
 intro x m
 filter_upwards[c.continuousAt (x := x) |>.eventually
      (show ∀ᶠy in 𝓝 (g x), ContinuousAt retract y from (d m).symm ▸ Geometry.DifferentialTopology.eventually_continuousAt_retract (f x))] with u w
 exact w.comp c.continuousAt

end

variable {f : X→Y} {K L : Set X} {U : Set Y}

lemma Geometry.DifferentialTopology.extend_embeddingFamilyAt {g : ℝ×X→Y}
    (k : IsCompact K)(l : IsCompact L)(a : ContinuousOn f K)
    (b : ContinuousOn g (Geometry.DifferentialTopology.timeInterval×ˢ L))(e :
        EqOn (fun x => g (0, x)) f (L∩K))
    (o : IsOpen U)(v : MapsTo f K U)(u : MapsTo g (Geometry.DifferentialTopology.timeInterval×ˢ L)
        U) :
    ∃h : ℝ×X→Y, ContinuousOn h (Geometry.DifferentialTopology.timeInterval×ˢ K) ∧
      MapsTo h (Geometry.DifferentialTopology.timeInterval×ˢ K) U ∧
      EqOn (fun x => h (0, x)) f K ∧ EqOn h g (Geometry.DifferentialTopology.timeInterval×ˢ L) := by
 let D := (Geometry.DifferentialTopology.timeInterval×ˢ L) ∪ {(0 : ℝ)}×ˢ K
 obtain ⟨t, w, q, r⟩ :=
   Geometry.DifferentialTopology.glue_continuousOn (isClosed_Icc.prod l.isClosed)
     (isClosed_singleton.prod k.isClosed) b
     (g := f∘Prod.snd) (a.comp continuousOn_snd (fun _ n => n.2))
     (by rintro ⟨_,x⟩ ⟨d,h⟩
         obtain ⟨rfl, m⟩ := h
         exact e ⟨d.2, m⟩)
 obtain ⟨p, y, j⟩ := Geometry.DifferentialTopology.extends_continuously_near (K := D)
    ((isClosed_Icc.prod l.isClosed).union (isClosed_singleton.prod k.isClosed)) w

 have m : MapsTo t D U := by
    rintro z (d|d)
    · rw[q d]; exact u d
    rw[r d];exact v d.2
 obtain ⟨C, H, w, d⟩ :=
   Geometry.DifferentialTopology.exists_smoothCutoff l (p := fun x => ∀s ∈
       Geometry.DifferentialTopology.timeInterval, ContinuousAt p (s, x) ∧ p (s, x) ∈ U)
    (by
      intro x n
      refine (OAI.Topology.Compactness.eventually_forall_of_prod_nhds isCompact_Icc) ?_
      intro s b
      have z : (s, x) ∈ D := Or.inl ⟨b, n⟩
      have T := y _ z
      exact ((continuousAt_snd (p := (x, s))).prodMk continuousAt_fst).eventually
         (T.and (T.self_of_nhds.eventually (o.eventually_mem (j z ▸ m z)))))
 let G(z : ℝ×X) := (z.1*C z.2, z.2)
 have T(x : X)(s : ℝ)(b : s ∈ Geometry.DifferentialTopology.timeInterval)(n : x ∈ K) :
     ContinuousAt p (G (s, x)) ∧ p (G (s, x)) ∈ U := by
    by_cases hx : x ∈ tsupport C
    · exact d _ hx _ ⟨mul_nonneg b.1 (H.range_subset _).1,
          (mul_le_of_le_one_left (H.range_subset _).1 b.2).trans (H.range_subset _).2⟩
    have z : ((0 : ℝ), x) ∈ D := Or.inr ⟨rfl, n⟩
    rw[show G (s, x) = (0, x) by simp [G, image_eq_zero_of_notMem_tsupport hx]]
    exact ⟨(y _ z).self_of_nhds, j z ▸ m z⟩

 have h : Continuous G := by
   have r : Continuous C := continuous_iff_continuousAt.2 (fun _ => (H.smoothAt _).cont)
   unfold G; fun_prop
 refine ⟨p ∘ G, fun z n => ((T _ _ n.1 n.2).1.comp h.continuousAt).continuousWithinAt,
    fun z n => (T _ _ n.1 n.2).2, ?_, ?_⟩
 · intro x i
   have z : (0, x) ∈ {(0 : ℝ)}×ˢK := ⟨rfl, i⟩
   simp only [G, comp_apply, zero_mul]; exact (j (Or.inr z)).trans (r z)
 rintro ⟨s, x⟩ z
 simp only [comp_apply, G, w.self_of_nhdsSet (x := x) z.2, mul_one]; exact (j (Or.inl z)).trans (q z)

lemma Geometry.DifferentialTopology.HomotopicOn.extend {f0 g : X→Y}
    (k : IsCompact K)(l : IsCompact L)
    (a : ContinuousOn f K)(o : IsOpen U)(v : MapsTo f K U)
    (e : EqOn f f0 (L∩K))(q : Geometry.DifferentialTopology.HomotopicOn f0 g L U) :
    ∃h, Geometry.DifferentialTopology.HomotopicOn f h K U ∧ EqOn h g L :=
 let ⟨_, c⟩ := q
 let ⟨t, d, u, w, z⟩ :=
   Geometry.DifferentialTopology.extend_embeddingFamilyAt k l a c.cont
     ((c.left.mono inter_subset_left).trans e.symm) o v c.maps
 ⟨fun x => t (1, x), ⟨t, d, u, w, fun _ _ => rfl, fun _ _ _ _ m => m.elim⟩,
     fun x m => (z (x := (1, x)) ⟨Geometry.DifferentialTopology.one_mem_timeInterval, m⟩).trans (c.right m)⟩

end

end OAI

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {S X Y : Type}
 [TopologicalSpace S] [SmoothRetract S] [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y]
   [SmoothRetract Y]

structure EmbeddingFamilyAt (f : S×X→Y) (s : S) (K : Set X) : Prop where
 injectiveImmersionOn : InjectiveImmersionOn (fun x => f (s, x)) K
 smoothAt : ∀x ∈ K, SmoothAt f (s, x)

def RelStationary (f : S×X→Y) (s : S) (K : Set X) (P : Set Y) : Prop :=
 ∀x ∈ K, ∀g : Y→X, SmoothLeftInverseAt (fun x => f (s, x)) g x→
    ∀ᶠz in 𝓝 (s, f (s, x)), z.2 ∈ P→f (z.1, g z.2) = f (s, g z.2)

variable {f : S×X→Y} {s : S} {K : Set X} {P U : Set Y}

lemma embeddingFamilyAt_track (a : InjectiveImmersionOn (track f) ({s}×ˢ K)) :
    EmbeddingFamilyAt f s K :=
 ⟨a.ofTrack s rfl, fun x m => (a.smoothAt (s, x) ⟨rfl, m⟩).compWith (SmoothAt.snd _)⟩

lemma EmbeddingFamilyAt.extend (a : EmbeddingFamilyAt f s K) (b : RelStationary f s K P)
    (k : IsCompact K)
    (u : U∈𝓝ˢ ((fun x => f (s, x)) '' K)) :
    ∀ᶠt in 𝓝 s, IsotopicOn (fun x => f (s, x)) (fun x => f (t, x)) K U P := by
 cases isEmpty_or_nonempty X
 · exact Filter.Eventually.of_forall fun _ => .congr
     (Filter.Eventually.of_forall fun x => isEmptyElim x)
 have n : Nonempty Y := Nonempty.map (fun x => f (s, x)) inferInstance
 let h(x) := f (s, x)
 obtain ⟨g, d⟩ := a.injectiveImmersionOn.smoothLeftInverseAt k
 let p(z : S×Y) := retract (X := Y) (embed z.2+ (embed (f (z.1, g z.2))-embed (h (g z.2))))
 have w(t:S)(y:Y)(e:f (t,g y)=h (g y)):p (t,y)=y:=by simp [p,e]
 have i : RelativeMotionAt p s (h '' K) P := by
    refine ⟨?_, Filter.Eventually.of_forall fun _ => w _ _ rfl, ?_⟩
    · rintro _ ⟨x, m, rfl⟩
      have v : SmoothAt g (h x) := (d x m).smooth_inverse
      have y:SmoothAt f (s,g (h x)):=by rw [show g (h x)=x from (d x m).left_apply];exact a.smoothAt _ m
      have j : SmoothAt h (g (h x)) := y.right
      unfold p
      have r : SmoothAt (retract (X := Y))
          (embed (h x)+(embed (f (s, g (h x))) -embed (h (g (h x))))) := by
         simpa[h] using SmoothAt.retract (h x)
      fun_prop
    rintro _ ⟨x, m, rfl⟩
    exact (b x m _ (d x m)).mono fun _ c z => w _ _ (c z)
 filter_upwards[i.ambientIsotopic (k.image_of_continuousOn a.injectiveImmersionOn.cont) u] with t j
 obtain ⟨e, l, y, o⟩ := j
 refine ⟨e, l, y, eventually_nhdsSet_iff_forall.mpr ?_⟩
 intro x m
 filter_upwards[(d x m).smoothAt.cont.eventually (o.filter_mono
       (nhds_le_nhdsSet (mem_image_of_mem h m))),
    (d x m).left] with r q v
 refine q.trans ?_
 change g (h r) = r at v
 change p (_, h r) = _
 simp [p, v]

lemma embeddingFamilyAt_extend (a : InjectiveImmersionOn (fun x => f (s, x)) K)
    (b : ∀x ∈ K, SmoothAt f (s, x)) (k : IsCompact K)
    (u : U∈𝓝ˢ ((fun x => f (s, x)) '' K)) :
    ∀ᶠt in 𝓝 s, IsotopicOn (fun x => f (s, x)) (fun x => f (t, x)) K U ∅:=
 (EmbeddingFamilyAt.extend ⟨a, b⟩ (fun _ _ _ _ => Filter.Eventually.of_forall fun _ h => h.elim) k
     u)

variable {I : Set S}

lemma isotopicOn_embeddingFamilyAt_rel (r : IsPreconnected I) (a : ∀s ∈ I, EmbeddingFamilyAt f s K)
    (b : ∀s ∈ I, RelStationary f s K P)(k : IsCompact K)
    (u : ∀s ∈ I, U∈𝓝ˢ ((fun x => f (s, x)) '' K))
    {s t : S}(c : s ∈ I)(d : t ∈ I) :
    IsotopicOn (fun x => f (s, x)) (fun x => f (t, x)) K U P := by
 refine r.induction₂' (fun s t => IsotopicOn (fun x => f (s, x)) (fun x => f (t, x)) K U P)
                ?_ (fun _ _ _ _ _ _ h w => h.trans w) c d
 intro z m
 exact (((a _ m).extend (b _ m) k (u _ m)).mono fun _ h => ⟨h, h.swap⟩)
             |>.filter_mono nhdsWithin_le_nhds

lemma isotopicOn_embeddingFamilyAt (r : IsPreconnected I) (a : ∀s ∈ I, EmbeddingFamilyAt f s K)
    (k : IsCompact K)
    (u : ∀s ∈ I, U∈𝓝ˢ ((fun x => f (s, x)) '' K))
    {s t : S}(c : s ∈ I)(d : t ∈ I) :
    IsotopicOn (fun x => f (s, x)) (fun x => f (t, x)) K U ∅:=
 isotopicOn_embeddingFamilyAt_rel r a (fun _ _ _ _ _ _ => Filter.Eventually.of_forall fun _
     h => h.elim) k u c d

omit [SmoothRetract S] in
lemma relStationary_open (m : ∀x ∈ K, localDim x = localDim (f (s, x)))
    (v : ∀x ∈ K, ∀ᶠz in 𝓝 (s, x), f (s, z.2) ∈ P→ f z = f (s, z.2)) :
    RelStationary f s K P := by
 intro x n g h
 have c : ContinuousAt (fun r : S×Y => (r.1, g r.2)) (s, f (s, x)) :=
    continuousAt_fst.prodMk (h.smooth_inverse.cont.comp (f := Prod.snd) continuousAt_snd)
 rw [ContinuousAt, show ((s, f (s, x)).1, g (s, f (s, x)).2) =
     (s, x) from Prod.ext rfl h.left_apply] at c
 filter_upwards[c.eventually (v x n), continuousAt_snd.eventually (h.partner (m x n)).right] with z
   t q
 intro d;exact t (by rwa[show f (s, g z.2) = z.2 from q])

lemma InjectiveImmersionOn.embeddingFamilyAt {s : S} (a : InjectiveImmersionOn (DifferentialTopology.track f) (I×ˢ K))
    (m : s ∈ I) :
    EmbeddingFamilyAt f s K :=
 embeddingFamilyAt_track (a.mono (prod_mono (singleton_subset_iff.2 m) Subset.rfl))

lemma InjectiveImmersionOn.embeddingFamilyAtIsotopicOn (a : InjectiveImmersionOn (DifferentialTopology.track f) (I×ˢ K))
    (r : IsPreconnected I) (k : IsCompact K)
    (u : U∈𝓝ˢ (f '' (I×ˢ K))){s t : S}(c : s ∈ I)(d : t ∈ I) :
    IsotopicOn (fun x => f (s, x)) (fun x => f (t, x)) K U ∅:=by
 refine isotopicOn_embeddingFamilyAt r (fun _ m => a.embeddingFamilyAt m) k ?_ c d
 intro z m;apply nhdsSet_mono _ u; rintro _ ⟨x, n, rfl⟩;exact ⟨(z, x), ⟨m, n⟩, rfl⟩

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y E F : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

section
variable {x : X} {f : X→Y} {j : X×E→Y}

def reframe (j : X×E→Y) (M : X→F→L[ℝ] E) (p : X×F) : Y := j (p.1, M p.1 p.2)

omit [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
@[simp] lemma reframe_zero (M : X→F→L[ℝ] E) (x : X) : reframe j M (x, 0) = j (x, 0) := by
  simp[reframe]

namespace ThickeningAt
variable (a : ThickeningAt j f x) {M : X→F→L[ℝ] E} (m : SmoothAt M x)
include a

lemma normalTransition_reframe (M : X→F→L[ℝ] E) :
    normalTransition (DifferentialTopology.reframe j M) j x = M x := by
 apply ContinuousLinearMap.ext;intro v
 rw[normalTransition_eq, verticalDeriv]
 have s := a.smoothAt.right
 show normalComponent j x (ambientDeriv ((fun u => j (x, u)) ∘ M x) 0 v) = M x v
 rw[d_comp (SmoothAt.lin (M x) 0) (by rw[map_zero]; exact s), map_zero]
 simp only [ambientDerivProc]
 exact a.normalComponent_verticalDeriv _

include m
lemma reframe (u : (M x).IsInvertible) : ThickeningAt (DifferentialTopology.reframe j M) f x := by
 apply a.relative
 · have p := a.smoothAt
   unfold DifferentialTopology.reframe
   exact SmoothAt.comp (by simpa using p) (by fun_prop)
 · simp;exact a.restrict_zero
 rw [a.normalTransition_reframe];exact u

end ThickeningAt

lemma interpolate_at {g : X→Y} {b : X→ℝ}
    (a : SmoothAt f x)(d : SmoothAt g x)(e : f x = g x)(q : SmoothAt b x) :
    SmoothAt (fun x => interpolate (b x) (f x) (g x)) x :=
 ((q.mk a).mk d).compWith (g := interpolationMap)
   (by simpa only [e] using interpolate_smoothAt (g x) (b x))

lemma d_interpolate_at {g : X→Y} {b : X→ℝ}
    (a : SmoothAt f x)(d : SmoothAt g x)(e : f x = g x)(q : SmoothAt b x)(v : Ambient X) :
    ambientDeriv (fun x => interpolate (b x) (f x) (g x)) x v =
    ambientDeriv f x v+b x • (ambientDeriv g x v-ambientDeriv f x v) := by
 have : Nonempty Y := ⟨f x⟩
 let p (x : X) : Ambient Y := embed (f x)+b x • (embed (g x)-embed (f x))
 have s:SmoothAt p x:=by unfold p;fun_prop
 have i:p x=embed (f x):=by simp[p,e]
 change ambientDeriv (retract (X := Y) ∘ p) x v = _
 rw[d_comp s (by rw[i];exact SmoothAt.retract (f x)), i, d_retract]
 simp only[p, ambientDerivProc, a.tangentProj_deriv, map_add, map_smul, map_sub]
 rw[e, d.tangentProj_deriv v, sub_self, smul_zero, add_zero]
 rw[d.tangentProj_deriv]

/-- Interpolate thickenings with the same normal transition. -/
lemma ThickeningAt.combine {h l : X×F→Y} {b : X×F→ℝ}
    (a : ThickeningAt j f x)(c : ThickeningAt h f x)(d : ThickeningAt l f x)
    (e : normalTransition h j x = normalTransition l j x) (q : SmoothAt b (x, 0)) :
    let g := fun z => interpolate (b z) (h z) (l z)
    ThickeningAt g f x ∧ normalTransition g j x = normalTransition h j x := by
 intro g
 have i : h (x, 0) = l (x, 0) := c.apply_zero.trans d.apply_zero.symm
 have s : SmoothAt g (x, 0) := interpolate_at c.smoothAt d.smoothAt i q
 have r : normalTransition g j x = normalTransition h j x := by
   apply ContinuousLinearMap.ext;intro v
   rw[normalTransition_eq, verticalDeriv_eq s]
   unfold g
   rw[d_interpolate_at c.smoothAt d.smoothAt i q, ←verticalDeriv_eq c.smoothAt,
       ←verticalDeriv_eq d.smoothAt, map_add, map_smul, map_sub,
      ←normalTransition_eq, ←normalTransition_eq, e, sub_self, smul_zero, add_zero]
 exact ⟨a.relative s
       (by filter_upwards[c.restrict_zero,d.restrict_zero] with y m n using
            show interpolate _ _ _=_ from by rw[m,n,interpolate_self])
       (r.symm ▸ c.invert a), r⟩

end

variable {x : X} {f : X→Y} {K L : Set X} {j : X×E→Y} {h g : X×F→Y}

omit [SmoothRetract X] in
lemma verticalDeriv_congr (e : h =ᶠ[𝓝 (x, 0)] g) : verticalDeriv h x = verticalDeriv g x :=
 ambientDeriv_congr (e.comp_tendsto (continuousAt_const.prodMk continuousAt_id))

lemma normalTransition_congr_left (e : h =ᶠ[𝓝 (x, 0)] g) (j : X×E→Y) :
    normalTransition h j x = normalTransition g j x := by
 rw[normalTransition, normalTransition, verticalDeriv_congr e]

/-- Extend a thickening when the normal transition extends through invertible maps. -/
lemma thickeningAt_extend (k : IsCompact K) (l : IsCompact L)
    (a : ∀x ∈ K, ThickeningAt j f x) (c : ∀x ∈ L, ThickeningAt h f x)
    {M : X→F→L[ℝ] E} (d : ContinuousOn M K) (u : MapsTo M K (invertibles F E))
    (t : EqOn M (normalTransition h j) (K∩L)) :
    ∃w, (∀x ∈ K, ThickeningAt w f x) ∧ (∀x ∈ L, w =ᶠ[𝓝 (x, 0)] h) ∧
        HomotopicOn M (normalTransition w j) K (invertibles F E) L := by
 have r := smooth_approx_rel k (k.inter l) d (h := normalTransition h j)
    (fun _ i => (c _ i.2).normalTransition_smoothAt (a _ i.1)) (fun _ i => (t i.1).symm)
 obtain ⟨n, ⟨y, z⟩, v⟩ := (r.and_eventually (compactOpenNhds_rel k d invertibles_open u)).exists

 have s := fun x (m : x ∈ K∩L) => show n=ᶠ[𝓝 x] normalTransition h j from nhds_le_nhdsSet m z
 have q := v (fun x m => (y x m).cont.continuousWithinAt) L
   (t.trans (fun x m => (s x m).eq_of_nhds.symm))
 obtain ⟨b, B, i, p⟩ :=
   exists_smoothCutoff l (p := fun x => x ∈ K→ThickeningAt h f x ∧ n x = normalTransition h j x) (by
   intro x m;by_cases h : x ∈ K
   · filter_upwards[(c x m).eventually, s x ⟨h, m⟩] with _ g j _ using ⟨g, j⟩
   filter_upwards[k.isClosed.compl_mem_nhds h] with _ g j using (g j).elim)

 let w (v : X×F) := interpolate (b v.1) (reframe j n v) (h v)
 have A (x : X)(m : x ∈ K) : ThickeningAt w f x ∧ normalTransition w j x = n x := by
   have g := (a _ m).reframe (y _ m) (q.swap.maps m)
   by_cases r : x ∈ tsupport b
   · obtain ⟨g', d⟩ := p _ r m
     obtain ⟨u, v⟩ := (a _ m).combine g g' (((a _ m).normalTransition_reframe _).trans d)
         ((SmoothAt.fst (x, 0)).compWith (B.smoothAt _))
     exact ⟨u, v.trans ((a _ m).normalTransition_reframe _)⟩

   have e : w =ᶠ[𝓝 (x, 0)] reframe j n := by
     filter_upwards[(continuousAt_fst (p := (x, (0 : F)))).eventually
        ((isClosed_tsupport b).isOpen_compl.eventually_mem r)] with v d
     simp[w, image_eq_zero_of_notMem_tsupport d]
   exact ⟨g.congr e, (normalTransition_congr_left e _).trans ((a _ m).normalTransition_reframe _)⟩

 refine ⟨w, fun _ m => (A _ m).1, ?_, q.congr (fun _ _ => rfl) (fun _ m => (A _ m).2)⟩
 intro x m
 filter_upwards[((continuousAt_fst (p := (x, (0 : F)))).tendsto.mono_right
     (nhds_le_nhdsSet m)).eventually i] with _ u
 simp[w, u]

end

end OAI.Geometry.DifferentialTopology

/-! Match full-dimensional charts near compact subsets with compatible framings. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y E F : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {K : Set X} {f g : X→Y} {U : Set Y}

lemma HomotopicOn.exists_smooth (q : HomotopicOn f g K U) (o : IsOpen U) (k : IsCompact K)
    (a : ∀x ∈ K, SmoothAt f x)(b : ∀x ∈ K, SmoothAt g x) :
    ∃h : ℝ×X→Y, (∀x ∈ timeInterval×ˢK, SmoothAt h x) ∧ MapsTo h (timeInterval×ˢK) U ∧
      (∀x ∈ K, h =ᶠ[𝓝 (0, x)] f∘Prod.snd) ∧
      (∀x ∈ K, h =ᶠ[𝓝 (1, x)] g∘Prod.snd) := by
 obtain ⟨p, d, e⟩ := glue_germs (f := f∘Prod.snd) (g := g∘Prod.snd)
     ((isCompact_singleton (x := (0 : ℝ))).prod k)
     ((isCompact_singleton (x := 1)).prod k)
     (by rintro ⟨x, y⟩ ⟨⟨rfl, _⟩, m⟩; simp at m)
 have R (x : X)(m : x ∈ K) := d.filter_mono (nhds_le_nhdsSet (show (0, x) ∈ _ from ⟨rfl, m⟩))
 have S (x : X)(m : x ∈ K) := e.filter_mono (nhds_le_nhdsSet (show (1, x) ∈ _ from ⟨rfl, m⟩))

 obtain ⟨c, t⟩ := q
 let L := ({0}×ˢK ∪ {(1 : ℝ)}×ˢK)
 have E : ∀x ∈ L, SmoothAt p x ∧ p x = c x := by
    rintro ⟨_,y⟩ (⟨rfl,m⟩ | ⟨rfl,m⟩)
    · exact ⟨((SmoothAt.snd _).compWith (a _ m)).congr (R _ m),
          (R _ m).eq_of_nhds.trans (t.left m).symm⟩
    exact ⟨((SmoothAt.snd _).compWith (b _ m)).congr (S _ m),
         (S _ m).eq_of_nhds.trans (t.right m).symm⟩
 have w := isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.prod k
 obtain ⟨h, ⟨A, B⟩, C⟩ := ((smooth_approx_rel w (L := L)
       ((isCompact_singleton.prod k).union (isCompact_singleton.prod k))
       t.cont (fun x m => (E _ m).1) (fun x m => (E _ m.1).2)).and_eventually
        (compactOpenNhds_open w Subset.rfl o t.maps)).exists
 exact ⟨h, A, C,
    fun x m => (B.filter_mono (nhds_le_nhdsSet (show (0, x) ∈ L from Or.inl ⟨rfl, m⟩))).trans (R _ m),
    fun x m => (B.filter_mono (nhds_le_nhdsSet (show (1, x) ∈ L from Or.inr ⟨rfl, m⟩))).trans (S _ m)⟩

variable {P : Set Y} {x : X}

/-- Near the image point, every point of the fixed set lies on this sheet. -/
def CoversLocally (f : X→Y) (x : X) (P : Set Y) : Prop :=
 ∀W∈𝓝 x, ∀ᶠy in 𝓝 (f x), y ∈ P → y ∈ f '' W

omit [SmoothRetract X][SmoothRetract Y] in
lemma coversLocally_empty (f : X→Y) (x : X) : CoversLocally f x ∅:=
 fun _ _ => Filter.Eventually.of_forall (fun _ m => m.elim)

lemma InjectiveImmersionOn.coversLocally (a : InjectiveImmersionOn f K) (k : IsCompact K)
    (m : x ∈ K) :
   CoversLocally f x (f '' K) := by
 intro W n
 filter_upwards[OAI.Topology.Compactness.eventually_forall_fiber k (y := f x) (p := fun u => u ∈
       W) a.cont
     (fun u r e => a.inj r m e ▸ nhdsWithin_le_nhds n)] with y d
 rintro ⟨u, r, e⟩;exact ⟨u, d u r e, e⟩

variable {j h : X×E→Y}

lemma ThickeningAt.normal_eq_zero (a : ThickeningAt j f x) (p : CoversLocally f x P) :
    ∀ᶠv in 𝓝 (x, (0 : E)), j v ∈ P → v.2 = 0 := by
 obtain ⟨g, d⟩ := a.regularAt.smoothInverseAt
 have e : ∀ᶠy in 𝓝 (j (x, 0)), y ∈ P→(g y).2 = 0 := by
    rw[a.apply_zero]
    filter_upwards[p _ (a.restrict_zero.and
        ((continuousAt_id.prodMk continuousAt_const).eventually d.left))] with _ u i
    obtain ⟨t, ⟨r, s⟩, rfl⟩ := u i
    exact congrArg Prod.snd ((congrArg g r.symm).trans s)

 filter_upwards[d.left, a.smoothAt.cont.eventually e] with _ u r m using congrArg Prod.snd
   u.symm |>.trans (r m)

section
variable {J : ℝ×(X×E)→Y}

/-- Germs at all times over the center. -/
structure ThickeningFamilyAt (J : ℝ×(X×E)→Y) (f : X→Y) (t : ℝ) (x : X) : Prop where
 thickeningAt : ThickeningAt (fun v => J (t, v)) f x
 smoothAt : SmoothAt J (t, x, 0)
 joint : ∀ᶠz : ℝ×X in 𝓝 (t, x), J (z.1, z.2, 0) = f z.2

lemma ThickeningFamilyAt.relStationary {t : ℝ} (a : ThickeningFamilyAt J f t x)
    (p : CoversLocally f x P) :
    ∀ᶠv in 𝓝 (t, x, (0 : E)), J (t, v.2) ∈ P→J v = J (t, v.2) := by
 have c:ContinuousAt (fun v:ℝ×(X×E)=>(v.1,v.2.1)) (t,x,0):=by fun_prop
 filter_upwards[c.eventually a.joint, (continuousAt_snd.fst).eventually a.thickeningAt.restrict_zero
    , continuousAt_snd.eventually (a.thickeningAt.normal_eq_zero p)] with v b d e m
 obtain ⟨s, y, r⟩ := v; obtain rfl := e m;exact b.trans d.symm

lemma thickeningFamilyAt_isotopicOn
    (k : IsCompact K) (m : InjOn f K) (u : U∈𝓝ˢ (f '' K))
    (p : ∀x ∈ K, CoversLocally f x P)
    (d : ∀t ∈ timeInterval, ∀x ∈ K, ThickeningFamilyAt J f t x)
    (e : ∀x ∈ K, (fun v => J (0, v)) =ᶠ[𝓝 (x, 0)] j)
    (r : ∀x ∈ K, (fun v => J (1, v)) =ᶠ[𝓝 (x, 0)] h) :
    IsotopicOn j h (K×ˢ{0}) U P := by
 have a(t : ℝ)(n : t ∈ timeInterval) :=
   thickeningAt_injectiveRegularOn (fun x s => (d t n x s).thickeningAt) m
 have b : IsotopicOn (fun v => J (0, v)) (fun v => J (1, v)) (K×ˢ{0}) U P := by
    refine isotopicOn_embeddingFamilyAt_rel isPreconnected_Icc
      (fun t n => ⟨(a t n).toInjectiveImmersionOn, ?_⟩)
           (fun t n => relStationary_open (fun z s => ((a t n).regularAt z s).dim_eq) ?_)
           (k.prod isCompact_singleton) ?_ zero_mem_timeInterval one_mem_timeInterval
    · rintro ⟨_, _⟩ ⟨s, rfl⟩; exact (d t n _ s).smoothAt
    · rintro ⟨_, _⟩ ⟨s, rfl⟩; exact (d t n _ s).relStationary (p _ s)
    intro t n
    refine nhdsSet_mono ?_ u
    rintro _ ⟨⟨_, _⟩, ⟨i, rfl⟩, rfl⟩;exact ⟨_, i, (d t n _ i).thickeningAt.apply_zero.symm⟩

 refine IsotopicOn.trans (IsotopicOn.congr ?_) (b.trans (IsotopicOn.congr ?_))
 · apply eventually_nhdsSet_iff_forall.mpr
   rintro ⟨_, _⟩ ⟨s, rfl⟩; exact (e _ s).symm
 · apply eventually_nhdsSet_iff_forall.mpr
   rintro ⟨_, _⟩ ⟨s, rfl⟩; exact r _ s

end

/-- Extend local changes near a compact set to ambient isotopies. -/
lemma isotopic_thickenings_rel
    (k : IsCompact K)(a : ∀x ∈ K, ThickeningAt j f x)(b : ∀x ∈ K, ThickeningAt h f x)
    (m : InjOn f K) (u : U∈𝓝ˢ (f '' K))
    (p : ∀x ∈ K, CoversLocally f x P)
    (q : HomotopicOn 1 (normalTransition h j) K (invertibles E E)) :
    IsotopicOn j h (K×ˢ{0}) U P := by
 obtain ⟨M, d, g, l, r⟩ := q.exists_smooth isOpen_invertible_endomorphisms k (fun _ _ => .away _ _)
     (fun _ i => (b _ i).normalTransition_smoothAt (a _ i))
 let n := reframe j (normalTransition h j)

 have T : IsotopicOn j n (K×ˢ{0}) U P := by
   refine thickeningFamilyAt_isotopicOn (J := fun z => j (z.2.1, M (z.1, z.2.1) z.2.2)) k m u p ?_
     ?_ ?_
   · intro t i x v
     have s := d (t, x) ⟨i, v⟩
     refine ⟨(a x v).reframe s.right (g ⟨i, v⟩), ?_,
         ((continuousAt_snd (p := (t, x))).eventually (a x v).restrict_zero).mono
             (fun _ e=>by rw [map_zero];exact e)⟩
     exact SmoothAt.comp (show SmoothAt j ((t, x, (0 : E)).2.1, M (t, x) 0) by
         rw [map_zero]; exact (a x v).smoothAt) (by fun_prop)
   · intro x v
     filter_upwards[(((continuousAt_const (x := (x, (0 : E))) (y := (0 : ℝ))).prodMk
             continuousAt_fst)).eventually (l x v)] with _ e
     rw[e];rfl
   intro x v
   filter_upwards[(((continuousAt_const (x := (x, (0 : E))) (y := (1 : ℝ))).prodMk
           continuousAt_fst)).eventually (r x v)] with _ e
   rw[e];rfl
 refine T.trans (thickeningFamilyAt_isotopicOn (J := interpolateMaps n h) k m u p ?_ ?_ ?_)
 · intro t _ x i
   have c : ThickeningAt n f x :=
     (a _ i).reframe ((b _ i).normalTransition_smoothAt (a _ i)) ((b _ i).invert (a _ i))
   refine ⟨((a _ i).combine c (b _ i) ((a _ i).normalTransition_reframe _) (SmoothAt.away _ t)).1,
       ?_, ?_⟩
   · exact interpolate_at ((SmoothAt.snd (t, x, 0)).compWith c.smoothAt)
       ((SmoothAt.snd _).compWith (b _ i).smoothAt)
        (c.apply_zero.trans (b _ i).apply_zero.symm) (SmoothAt.fst _)
   filter_upwards[(continuousAt_snd (p := (t, x))).eventually (c.restrict_zero.and
         (b _ i).restrict_zero)]
       with _ e
   rw[interpolateMaps, e.1, e.2, interpolate_self]
 · exact fun _ _ => Filter.Eventually.of_forall (fun _ => interpolateMaps_zero ..)
 · exact fun _ _ => Filter.Eventually.of_forall (fun _ => interpolateMaps_one ..)

lemma isotopic_thickenings
    (k : IsCompact K)(a : ∀x ∈ K, ThickeningAt j f x)(b : ∀x ∈ K, ThickeningAt h f x)
    (m : InjOn f K) (u : U∈𝓝ˢ (f '' K))
    (q : HomotopicOn 1 (normalTransition h j) K (invertibles E E)) :
    IsotopicOn j h (K×ˢ{0}) U ∅:=
 isotopic_thickenings_rel k a b m u (fun x _ => coversLocally_empty f x) q

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y E F : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

variable {K L R : Set X}

omit [SmoothRetract Y] in
lemma HomotopicOn.disj
    (l : IsCompact L)(r : IsCompact R)(d : Disjoint L R)
    {f g : X→Y}{U : Set Y} (a : HomotopicOn f g L U)(b : HomotopicOn f g R U) :
    HomotopicOn f g (L∪R) U := by
 obtain ⟨_, w⟩ := a
 obtain ⟨_, v⟩ := b
 obtain ⟨t, c, A, B⟩ :=
   glue_continuousOn (isClosed_Icc.prod l.isClosed) (isClosed_Icc.prod r.isClosed)
        w.cont v.cont (fun _ m => (Set.disjoint_left.1 d m.1.2 m.2.2).elim)
 refine ⟨t, by rw[Set.prod_union]; exact c, ?_, ?_, ?_, fun _ _ _ _ q => q.elim⟩
 · rintro x ⟨i,q|q⟩
   · rw[A ⟨i, q⟩];exact w.maps ⟨i, q⟩
   rw[B ⟨i, q⟩];exact v.maps ⟨i, q⟩
 · exact EqOn.union (fun _ m => (A ⟨zero_mem_timeInterval, m⟩).trans (w.left m))
       (fun _ m => (B ⟨zero_mem_timeInterval, m⟩).trans (v.left m))
 exact EqOn.union (fun _ m => (A ⟨one_mem_timeInterval, m⟩).trans (w.right m))
       (fun _ m => (B ⟨one_mem_timeInterval, m⟩).trans (v.right m))

variable {j h g : X×E→Y} {f : X→Y}

lemma thickeningAt_handle
    (k : IsCompact K)(a : ∀x ∈ K, ThickeningAt j f x)
    (l : IsCompact L)(p : ∀x ∈ L, ThickeningAt h f x)
    {A : E→L[ℝ] E}(d : A.IsInvertible)
    (m : HomotopicOn (fun _ => A) (normalTransition h j) (L∩K) (invertibles E E)) :
    ∃w, (∀x ∈ K, ThickeningAt w f x) ∧
       (∀x ∈ L, w=ᶠ[𝓝 (x, 0)] h) ∧ HomotopicOn (fun _ => A) (normalTransition w j) K
         (invertibles E E) := by
 obtain ⟨r, u, v⟩ :=
   HomotopicOn.extend k (l.inter k) (f := fun _ => A) continuousOn_const invertibles_open
       (fun _ _ => d) (fun _ _ => rfl) m
 obtain ⟨w, n, z, i⟩ := thickeningAt_extend k l a p u.swap.cont u.swap.maps (by rw[inter_comm];exact v)
 exact ⟨w, n, z, u.trans i.forget⟩

variable {x y : X}

lemma normalTransition_homotopic_const
    (a : ∀x ∈ L, ThickeningAt j f x)(p : ∀x ∈ L, ThickeningAt h f x)
    (b : x ∈ L)
    (q : HomotopicOn (fun _ => x) id L L)
    {A : E→L[ℝ] E}(d : A.IsInvertible)
    (t : detSign (normalTransition h j x) = detSign A) :
    HomotopicOn (fun _ => A) (normalTransition h j) L (invertibles E E) :=
 (detSign_homotopicOn d ((p _ b).invert (a _ b)) t).trans
    (q.compWith (h := normalTransition h j) (fun _ m => ((p _ m).normalTransition_smoothAt
            (a _ m)).cont.continuousWithinAt)
          (fun _ m => (p _ m).invert (a _ m)))

lemma interpolate_frames (k : IsCompact K) (a : ∀x ∈ K, ThickeningAt j f x)
    (l : IsCompact L)(r : IsCompact R)
    (i : L ⊆ K)(s : R ⊆ K)(u : x ∈ L)(v : y ∈ R)(z : Disjoint L R)
    (p : HomotopicOn (fun _ => x) id L L)(m : HomotopicOn (fun _ => y) id R R)
    (c : ∀x ∈ L, ThickeningAt h f x)(d : ∀x ∈ R, ThickeningAt g f x)
    (e : detSign (normalTransition g j y) = detSign (normalTransition h j x)) :
    ∃w, (∀x ∈ K, ThickeningAt w f x) ∧
       (∀x ∈ L, w=ᶠ[𝓝 (x, 0)] h) ∧ (∀x ∈ R, w=ᶠ[𝓝 (x, 0)] g) := by
 obtain ⟨n, U, V⟩ := glue_germs (f := h) (g := g) (l.prod (isCompact_singleton (x := (0 : E))))
    (r.prod (isCompact_singleton (x := (0 : E))))
    (fun _ n => (Set.disjoint_left.1 z n.1.1 n.2.1).elim)
 have y1 := fun t (h : t ∈ L) => U.filter_mono (nhds_le_nhdsSet (show (t, 0) ∈ _ from ⟨h, rfl⟩))
 have y2 := fun t (h : t ∈ R) => V.filter_mono (nhds_le_nhdsSet (show (t, 0) ∈ _ from ⟨h, rfl⟩))
 have w : ∀t ∈ L∪R, ThickeningAt n f t := fun _ o => o.elim (fun h => (c _ h).congr (y1 _ h))
                   (fun h => (d _ h).congr (y2 _ h))
 have O := (c _ u).invert (a _ (i u))
 have Q := (normalTransition_homotopic_const (fun _ h => a _ (i h)) c u p O rfl).congr
        (fun _ _ => rfl) (g' := normalTransition n j) (fun _ h => normalTransition_congr_left (y1 _ h) _)
 have Z := (normalTransition_homotopic_const (fun _ h => a _ (s h)) d v m O e).congr
        (fun _ _ => rfl) (g' := normalTransition n j) (fun _ h => normalTransition_congr_left (y2 _ h) _)
 obtain ⟨tt, r1, r2, _⟩ := thickeningAt_handle k a (l.union r) w O
       ((HomotopicOn.disj l r z Q Z).weaken inter_subset_left Subset.rfl Subset.rfl)
 exact ⟨tt, r1,
    fun _ h => (r2 _ (Or.inl h)).trans (y1 _ h),
    fun _ h => (r2 _ (Or.inr h)).trans (y2 _ h)⟩

lemma interpolate_frames_of_localSign (k : IsCompact K) (cK : IsPreconnected K)
    (a : ∀x ∈ K, ThickeningAt j f x)
    (l : IsCompact L)(r : IsCompact R)
    (i : L ⊆ K)(s : R ⊆ K)(u : x ∈ L)(v : y ∈ R)(z : Disjoint L R)
    (p : HomotopicOn (fun _ => x) id L L)(m : HomotopicOn (fun _ => y) id R R)
    (c : ∀x ∈ L, ThickeningAt h f x)(d : ∀x ∈ R, ThickeningAt g f x)
    (o : Orientation (X×E) (F×E))(b : Orientation Y (F×E))
    (e : localSign o b g (y, 0) = localSign o b h (x, 0)) :
    ∃w, (∀x ∈ K, ThickeningAt w f x) ∧
       (∀x ∈ L, w=ᶠ[𝓝 (x, 0)] h) ∧ (∀x ∈ R, w=ᶠ[𝓝 (x, 0)] g) := by
 refine interpolate_frames k a l r i s u v z p m c d ?_
 have H := localSign_constant o b (cK.prod (isPreconnected_singleton (x := (0 : E)))) (f := j)
      (by rintro ⟨_, _⟩ ⟨w, rfl⟩;exact (a _ w).regularAt)
      (show (y, 0) ∈ _ from ⟨s v, rfl⟩) (show (x, 0) ∈ _ from ⟨i u, rfl⟩)
 rw[localSign_normalTransition o b (d _ v) (a _ (s v)), localSign_normalTransition o b (c _ u)
     (a _ (i u)),
       H] at e
 exact mul_left_cancel e

lemma interpolate_frames_up_to_reflection (k : IsCompact K) (a : ∀x ∈ K, ThickeningAt j f x)
    (l : IsCompact L)(r : IsCompact R)
    (i : L ⊆ K)(s : R ⊆ K)(u : x ∈ L)(v : y ∈ R)(z : Disjoint L R)
    (p : HomotopicOn (fun _ => x) id L L)(m : HomotopicOn (fun _ => y) id R R)
    (c : ∀x ∈ L, ThickeningAt h f x)(d : ∀x ∈ R, ThickeningAt g f x)
    {M : E→L[ℝ] E}(me : M.det < 0) :
    ∃N ∈ ({1, M} : Set (E→L[ℝ] E)), ∃w, (∀x ∈ K, ThickeningAt w f x) ∧
       (∀x ∈ L, w=ᶠ[𝓝 (x, 0)] h) ∧ (∀x ∈ R, w=ᶠ[𝓝 (x, 0)] reframe g (fun _ => N)) := by
 suffices e : ∃N ∈ ({1, M} : Set (E→L[ℝ] E)), N.IsInvertible ∧
     detSign (normalTransition g j y)*detSign N = detSign (normalTransition h j x) by
   obtain ⟨N, U, V, W⟩ := e
   refine ⟨N, U, interpolate_frames k a l r i s u v z p m c
      (fun t h => (d t h).reframe (SmoothAt.away _ N) V) ?_⟩
   rw [←(d y v).normalTransition_comp (a y (s v)), (d y v).normalTransition_reframe]
   exact (detSign_comp ((d _ v).invert (a _ (s v))) V).trans W

 have w :=
   Int.units_eq_one_or ((detSign (normalTransition g j y))⁻¹*detSign (normalTransition h j x))
 rcases w with w|w
 · exact ⟨1, .inl rfl, invertible_one _, (inv_mul_eq_iff_eq_mul.mp
         (w.trans (detSign_one E).symm)).symm⟩
 exact ⟨M, .inr rfl, invertible_det.mpr me.ne,
     (inv_mul_eq_iff_eq_mul.mp (w.trans (detSign_minus me).symm)).symm⟩

end

end OAI.Geometry.DifferentialTopology
