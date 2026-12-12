import OAI.Geometry.DifferentialTopology.LocalSmoothMaps

/-!
Smooth motions with fixed support yield ambient isotopies. Relative motions also preserve a
prescribed subset.
-/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z W : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z]
   [SmoothRetract Z] [TopologicalSpace W] [SmoothRetract W]

/-- Diffeomorphisms given as maps. -/
structure IsDiffeomorphism (g : X→Y) : Prop where
 regularAt : ∀x, DifferentialTopology.RegularAt g x
 bij : Bijective g

variable {g : X→Y} {f : Z→X}

lemma IsDiffeomorphism.injectiveRegularOn (a : IsDiffeomorphism g) (K : Set X) :
    InjectiveRegularOn g K :=
  ⟨fun _ _ => a.regularAt _, a.bij.1.injOn⟩

lemma IsDiffeomorphism.id(X : Type)[TopologicalSpace X][SmoothRetract X] :
    IsDiffeomorphism (id : X→X) :=
 ⟨fun x => (SmoothInverseAt.id x).regularAt, bijective_id⟩

lemma IsDiffeomorphism.isOpen (a : IsDiffeomorphism g) : IsOpenMap g :=
 isOpenMap_iff_nhds_le.2 (fun _ => le_map_iff.2 (fun _ => (a.regularAt _).image_mem_nhds))

def IsDiffeomorphism.homeomorph (a : IsDiffeomorphism g) : X≃ₜY :=
     Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective g a.bij)
       (continuous_iff_continuousAt.2 fun x => (a.regularAt x).smoothAt.cont) a.isOpen

lemma IsDiffeomorphism.smoothInverseAt (a : IsDiffeomorphism g) {u : Y→X} (b : LeftInverse u g)
    (x : X) :
    SmoothInverseAt g u x := by
 obtain ⟨v, d⟩ := (a.regularAt x).smoothInverseAt
 exact d.congr Filter.EventuallyEq.rfl
   (d.right.mono fun _ e => (congrArg u e.symm).trans (b _))

lemma IsDiffeomorphism.flip (a : IsDiffeomorphism g) {u : Y→X} (b : LeftInverse u g) :
    IsDiffeomorphism u := by
 have h := b.rightInverse_of_surjective a.bij.2
 refine ⟨fun y => ?_, h.injective, b.surjective⟩
 obtain ⟨x, rfl⟩ := a.bij.2 y; exact (a.smoothInverseAt b _).flip.regularAt

lemma IsDiffeomorphism.smoothAt (a : IsDiffeomorphism g) (x : X) : SmoothAt g x :=
  (a.regularAt x).smoothAt

lemma IsDiffeomorphism.cont (a : IsDiffeomorphism g) : Continuous g := a.homeomorph.continuous

lemma IsDiffeomorphism.symm {g : X≃ₜY} (a : IsDiffeomorphism ⇑g) : IsDiffeomorphism ⇑g.symm :=
  a.flip g.left_inv

lemma IsDiffeomorphism.compWith (a : IsDiffeomorphism f) (b : IsDiffeomorphism g) :
    IsDiffeomorphism (g∘f) :=
 ⟨fun _ => (a.regularAt _).compWith (b.regularAt _), b.bij.comp a.bij⟩

lemma IsDiffeomorphism.trans {e : X≃ₜY} {d : Y≃ₜZ} (a : IsDiffeomorphism ⇑e)
    (b : IsDiffeomorphism ⇑d) :
    IsDiffeomorphism ⇑(e.trans d) := a.compWith b

lemma IsDiffeomorphism.prodMap (a : IsDiffeomorphism f) (b : IsDiffeomorphism g) :
    IsDiffeomorphism (Prod.map f g) :=
 ⟨fun _ => (a.regularAt _).prodMap (b.regularAt _), a.bij.prodMap b.bij⟩

lemma IsDiffeomorphism.ofTrack {h : Z×X→Y} (a : IsDiffeomorphism (track h)) (z : Z) :
    IsDiffeomorphism (fun x => h (z, x)) where
 regularAt x := (a.regularAt _).ofTrack
 bij := by
   constructor
   · intro x y e;exact Prod.mk.inj (a.bij.1 (show track h (z, x) = track h (z, y) from Prod.ext rfl e)) |>.2
   intro y;obtain ⟨⟨w, x⟩, e⟩ := a.bij.2 (z, y)
   obtain ⟨rfl, q⟩ := Prod.mk.inj e;exact ⟨_, q⟩

lemma IsDiffeomorphism.track {h : Z×X→Y} (b : ∀z, IsDiffeomorphism (fun x => h (z, x)))
    (a : ∀x, SmoothAt h x) :
    IsDiffeomorphism (track h) where
 regularAt _ := RegularAt.track ((b _).regularAt _) (a _)
 bij := by
   constructor
   · rintro ⟨z, x⟩ ⟨w, y⟩ e;obtain ⟨rfl, q⟩ := Prod.mk.inj e;exact Prod.ext rfl ((b z).bij.1 q)
   rintro ⟨z, y⟩;obtain ⟨x, e⟩ := (b z).bij.2 y;exact ⟨(z, x), Prod.ext rfl e⟩

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y]

/-- Via uniformly compactly supported smooth isotopy. -/
def AmbientIsotopic (e : X≃ₜX) (U : Set X) : Prop :=
 ∃p : ℝ×X→X, IsDiffeomorphism (track p) ∧
           (∀x, p (0, x) = x) ∧ (∀x, p (1, x) = e x) ∧
           ∃K, IsCompact K ∧ K ⊆ U ∧ ∀t : ℝ, ∀x ∉ K, p (t, x) = x

variable {e d : X≃ₜX} {U V : Set X}

lemma AmbientIsotopic.isDiffeomorphism (a : AmbientIsotopic e U) : IsDiffeomorphism ⇑e := by
 obtain ⟨p, h, _, r, _⟩ := a
 rw[show ⇑e = (fun x => p (1, x)) from (funext r).symm]
 exact h.ofTrack _

lemma AmbientIsotopic.regularAt (a : AmbientIsotopic e U) (x : X) :
    DifferentialTopology.RegularAt ⇑e x :=
  a.isDiffeomorphism.regularAt _

lemma AmbientIsotopic.smoothAt (a : AmbientIsotopic e U) (x : X) : SmoothAt ⇑e x :=
  a.isDiffeomorphism.smoothAt _

lemma AmbientIsotopic.symm (a : AmbientIsotopic e U) : AmbientIsotopic e.symm U := by
 obtain ⟨p, h, b, r, K, k, i, j⟩ := a
 let q := fun v : ℝ×X => h.homeomorph.symm v|>.2
 have m(v : ℝ×X) : (h.homeomorph.symm v).1 = v.1 :=
   by have:=congrArg Prod.fst (h.homeomorph.apply_symm_apply v);exact this
 have l:⇑h.homeomorph.symm = track q := funext fun v => Prod.ext (m v) rfl
 have d(t : ℝ)(x : X) : q (t, p (t, x)) = x :=
    congrArg Prod.snd (h.homeomorph.symm_apply_apply (t, x))
 exact ⟨q, l ▸ IsDiffeomorphism.symm (g := h.homeomorph) h,
        fun x=> by simpa only[b] using d 0 x, fun x=> by simpa[r] using d 1 (e.symm x),
        K,k,i,fun t x y=>by simpa[j t x y] using d t x⟩

lemma AmbientIsotopic.trans (a : AmbientIsotopic e U) (b : AmbientIsotopic d U) :
    AmbientIsotopic (e.trans d) U := by
 obtain ⟨p, c, l, m, K, k, s, v⟩ := a; obtain ⟨q, n, i, j, L, u, t, w⟩ := b
 let r(a) := q (track p a)
 refine ⟨r, c.compWith n, ?_, ?_, _, k.union u, union_subset s t, ?_⟩
 · intro;simp [r, track, l, i]
 · intro; simp [r, track, m, j]
 intro y x a
 rw [mem_union, not_or] at a
 simp [r, track, v _ x a.1, w _ x a.2]

lemma AmbientIsotopic.refl (U : Set X) : AmbientIsotopic (.refl X) U :=
 ⟨Prod.snd, IsDiffeomorphism.id _, fun _ => rfl, fun _ => rfl,∅, isCompact_empty, empty_subset _,
     fun _ _ _ => rfl⟩

lemma AmbientIsotopic.weaken (a : AmbientIsotopic e U) (s : U ⊆ V) : AmbientIsotopic e V :=
 let ⟨p, c, l, m, K, k, h, v⟩ := a;⟨p, c, l, m, K, k, h.trans s, v⟩

lemma AmbientIsotopic.exists_compact_support (a : AmbientIsotopic e U) :
    ∃K, IsCompact K ∧ K ⊆ U ∧ EqOn (⇑e) id Kᶜ :=
 let ⟨_, _, _, h, K, u, v, w⟩ := a;⟨K, u, v, fun _ m => (h _).symm.trans (w _ _ m)⟩

lemma AmbientIsotopic.fixed_off (a : AmbientIsotopic e U) : ∀x ∉ U, e x = x :=
 let ⟨_, _, u, w⟩ := a.exists_compact_support;fun _ m => w (fun b => m (u b))

lemma AmbientIsotopic.mapsTo (a : AmbientIsotopic e U) : MapsTo (⇑e) U U :=
 fun _ h => by_contra fun m => m (e.injective (a.fixed_off _ m).symm ▸ h)

lemma AmbientIsotopic.germ (a : AmbientIsotopic e U) : (⇑e)=ᶠ[𝓝ˢ Uᶜ]id := by
 obtain ⟨K, k, i, w⟩ := a.exists_compact_support

 exact mem_of_superset (k.isClosed.isOpen_compl.mem_nhdsSet.mpr (compl_subset_compl.mpr i)) w
/-- An ambient isotopy matches the germs and fixes a prescribed set at the final time. -/
def IsotopicOn (f g : Y→X) (K : Set Y) (U P : Set X) : Prop :=
 ∃e : X≃ₜX, AmbientIsotopic e U ∧ EqOn ⇑e id P ∧ (⇑e)∘f=ᶠ[𝓝ˢ K] g

variable {f g h : Y→X} {K : Set Y} {P : Set X}

lemma IsotopicOn.swap (a : IsotopicOn f g K U P) : IsotopicOn g f K U P := by
 obtain ⟨e, b, c, d⟩ := a
 refine ⟨e.symm, b.symm, fun x m => ?_, ?_⟩
 · exact e.symm_apply_eq.mpr (c m).symm
 exact d.mono fun _ t => e.symm_apply_eq.mpr t.symm

lemma IsotopicOn.trans (a : IsotopicOn f g K U P) (b : IsotopicOn g h K U P) :
    IsotopicOn f h K U P := by
 obtain ⟨e, u, v, w⟩ := a;obtain ⟨d, i, j, k⟩ := b
 exact ⟨_, u.trans i, fun _ m => (congrArg d (v m)).trans (j m),
    ((w.fun_comp ⇑d).trans k)⟩

lemma IsotopicOn.congr (e : f=ᶠ[𝓝ˢ K]g) : IsotopicOn f g K U P :=
  ⟨_, AmbientIsotopic.refl U, fun _ _ => rfl, e⟩

end

end OAI.Geometry.DifferentialTopology

/-! Compactly supported deformation starting at identity. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {S X : Type}
 [TopologicalSpace S] [SmoothRetract S] [TopologicalSpace X] [SmoothRetract X]

structure MotionAt (p : S×X→X) (s : S) (K : Set X) : Prop where
 smoothAt : ∀x, SmoothAt p (s, x)
 eq : ∀x, p (s, x) = x
 off : ∀t, ∀x ∉ K, p (t, x) = x
 compact : IsCompact K

variable {p : S×X→X} {s : S} {K : Set X}

lemma MotionAt.injectiveRegularOn_track (a : MotionAt p s K) (L : Set X) :
    InjectiveRegularOn (track p) ({s}×ˢ L) := by
 refine ⟨?_, ?_⟩
 · rintro ⟨t, x⟩ ⟨rfl, h⟩
   refine RegularAt.track ?_ (a.smoothAt _)
   exact (SmoothInverseAt.id x).regularAt.congr (Filter.Eventually.of_forall a.eq)
 rintro ⟨t, x⟩ ⟨rfl, _⟩ ⟨z, w⟩ ⟨rfl, _⟩ e
 simpa[track, a.eq] using e

lemma MotionAt.isDiffeomorphism (a : MotionAt p s K) :
    ∀ᶠt in 𝓝 s, IsDiffeomorphism (fun x => p (t, x)) ∧ ∀x, SmoothAt p (t, x) := by
 obtain ⟨V, o, h, d⟩ :=
   (a.injectiveRegularOn_track K).exists_open_extension (isCompact_singleton.prod a.compact)
 have v(x : X)(m : x ∈ K) : V∈𝓝 (s, x) := o.mem_nhds (h ⟨rfl, m⟩)
 have b :=
   OAI.Topology.Compactness.eventually_forall_of_prod_nhds a.compact (q := fun t x => (t, x) ∈ V ∧
       track p (t, x) ∈ V ∧ (t, x) ∈ range (track p))
    (by
       intro x m
       have i := d.regularAt (s, x) (h ⟨rfl, m⟩)
       have e : track p (s, x) = (s, x) := Prod.ext rfl (a.eq _)
       exact (o.eventually_mem (h (a := (s, x)) ⟨rfl, m⟩)).and
        ((i.smoothAt.cont.eventually (e.symm ▸ v x m)).and (e ▸ (mem_of_superset (i.image_mem_nhds (v x m)) (image_subset_range ..)))) )
 filter_upwards[b] with t y
 have j(x) : DifferentialTopology.RegularAt (track p) (t, x) := by
    by_cases m : x ∈ K
    · exact d.regularAt _ (y _ m).1
    exact (SmoothInverseAt.id _).regularAt.congr (((continuousAt_snd (p := (t, x))).eventually
          (a.compact.isClosed.isOpen_compl.eventually_mem m)).mono
       (fun _ g => Prod.ext rfl (a.off _ _ g)))
 refine ⟨⟨fun x => (j x).ofTrack, ?_, ?_⟩, fun _ => (j _).smoothAt.compWith (SmoothAt.snd _)⟩
 · have i : ∀x ∈ K, ∀u, p (t, x) = p (t, u)→x = u := by
      intro x m u e
      have l : (t, u) ∈ V := by
         by_cases n : u ∈ K
         · exact (y _ n).1
         rw [←a.off t u n, ←e]; exact (y _ m).2.1
      exact Prod.mk.inj (d.inj (y _ m).1 l (Prod.ext rfl e)) |>.2
   intro x w e
   by_cases m : x ∈ K
   · exact i _ m _ e
   by_cases n : w ∈ K
   · exact (i _ n _ e.symm).symm
   simpa[a.off _ _ m, a.off _ _ n] using e
 · intro x
   by_cases m : x ∈ K
   · obtain ⟨⟨u, w⟩, e⟩ := (y _ m).2.2
     exact ⟨w, by rw [←(show u = t from Prod.mk.inj e|>.1)];exact Prod.mk.inj e|>.2⟩
   exact ⟨x, a.off _ _ m⟩

lemma exists_cutoff_zero_one : ∃b : ℝ→ℝ, SmoothCutoff b ∧ b 0 = 0 ∧ b 1 = 1 := by
 obtain ⟨b, c, w, j⟩ :=
   exists_smoothCutoff (isCompact_singleton (x := (1 : ℝ))) (p := fun x => x ≠ 0)
                         (by simp [eventually_ne_nhds])
 exact ⟨b, c, by_contra fun m => j _ (subset_closure (mem_support.2 m)) rfl,
     w.self_of_nhdsSet _ rfl⟩

lemma MotionAt.ambientIsotopic {U : Set X} (a : MotionAt p s K) (u : K ⊆ U) :
   ∀ᶠt in 𝓝 s, ∃e : X≃ₜX, AmbientIsotopic e U ∧ ∀x, e x = p (t, x) := by
 obtain ⟨V, v, g⟩ := eventually_iff_exists_mem.mp a.isDiffeomorphism
 have h := OAI.Topology.Compactness.eventually_forall_of_prod_nhds isCompact_Icc
   (K := Icc (0 : ℝ) 1) (y := s) (q := fun t r => SmoothAt interpolationMap ((r, s), t) ∧ interpolate r s t ∈ V)
   (fun r _ => by
      have j := interpolate_smoothAt s r
      have c:ContinuousAt (fun u:S×ℝ=>((u.2,s),u.1)) (s,r):=by fun_prop
      exact c.eventually <|j.eventually.and <|j.cont.eventually <|(
        show V∈𝓝 (interpolationMap ((r,s),s)) by simpa [interpolationMap]))
 obtain ⟨b, k, y, z⟩ := exists_cutoff_zero_one
 filter_upwards [a.isDiffeomorphism, h] with t T w
 let q(l) := interpolate (b l) s t
 have e : ∀l, SmoothAt q l := fun l =>
     (((k.smoothAt _).mk (SmoothAt.away ..)).mk (SmoothAt.away ..)).compWith (w _ (k.range_subset l)).1
 have i := fun l => g _ (w (b l) (k.range_subset l)).2
 have R := IsDiffeomorphism.track
     (h := fun d : ℝ×X => p (q d.1, d.2))
     (fun l => (i l).1)
     (fun x => (((SmoothAt.fst _).compWith (e _)).mk (SmoothAt.snd _)).compWith ((i _).2 _))
 refine ⟨T.1.homeomorph, ⟨_, R, ?_, ?_, K, a.compact, u, fun _ _ m => a.off _ _ m⟩, fun _ => rfl⟩
 · simp [q, y, a.eq]
 intro; simp [q, z]
 rfl

end

end OAI.Geometry.DifferentialTopology

/-! Small local deformations. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {S X : Type}
 [TopologicalSpace S] [SmoothRetract S] [TopologicalSpace X] [SmoothRetract X]

variable {K U P : Set X} {s : S} {g : S×X→X}

/-- A local deformation that is stationary in a neighborhood of the fixed part. -/
structure RelativeMotionAt (g : S×X→X) (s : S) (K P : Set X) : Prop where
 smoothAt : ∀x ∈ K, SmoothAt g (s, x)
 eq : (fun x => g (s, x))=ᶠ[𝓝ˢ K] id
 fixes : ∀x ∈ K, ∀ᶠz in 𝓝 (s, x), z.2 ∈ P→g z = z.2

lemma RelativeMotionAt.motionAt (a : RelativeMotionAt g s K P) (k : IsCompact K) (u : U∈𝓝ˢ K) :
    ∃p : S×X→X, ∃B ⊆ U, MotionAt p s B ∧
        (∀ᶠx in 𝓝ˢ K, ∀t : S, p (t, x) = g (t, x)) ∧
        ∀ᶠt in 𝓝 s, EqOn (fun x => p (t, x)) id P := by
 let q(x) := x ∈ U ∧ g (s, x) = x ∧ SmoothAt g (s, x) ∧ ∀ᶠz in 𝓝 (s, x), z.2 ∈ P→g z = z.2
 have b : ∀x ∈ K, ∀ᶠy in 𝓝 x, q y := by
    intro x m
    have h:ContinuousAt (fun x=>(s,x)) x:=by fun_prop
    exact (show ∀ᶠy in 𝓝 x, y ∈ U from nhds_le_nhdsSet m u).and
       ((a.eq.filter_mono (nhds_le_nhdsSet m)).and ((h.eventually (a.smoothAt x m).eventually).and
       (h.eventually (eventually_eventually_nhds.2 (a.fixes x m)))))
 obtain ⟨r, c, h, i⟩ := exists_smoothCutoff k b
 let p(z : S×X) := interpolate (r z.2) z.2 (g z)
 have off(t : S)(x : X)(n : x ∉ tsupport r) : p (t, x) = x := by
    have e : r x = 0 := by_contra fun m => n (subset_closure (mem_support.2 m))
    simp[p, e]
 refine ⟨p, tsupport r, fun _ m => (i _ m).1,
    ⟨?_, ?_, off, c.compactSupport⟩, ?_, ?_⟩
 · intro x
   by_cases m : x ∈ tsupport r
   · have b := i x m
     exact ((((SmoothAt.snd _).compWith (c.smoothAt _)).mk (SmoothAt.snd _)).mk b.2.2.1).compWith
        (show SmoothAt interpolationMap ((r x, x), g (s, x)) by rw[b.2.1];exact interpolate_smoothAt ..)
   apply (SmoothAt.snd _).congr
   filter_upwards[(continuousAt_snd (p := (s, x))).eventually
      ((isClosed_tsupport r).isOpen_compl.eventually_mem m)] using fun _ t => off _ _ t
 · intro x;by_cases m : x ∈ tsupport r
   · simp[p, (i _ m).2.1]
   exact off _ _ m
 · exact h.mono fun _ e _ => by simp[p,e]
 filter_upwards[OAI.Topology.Compactness.eventually_forall_of_prod_nhds c.compactSupport.isCompact
     (q := fun s x => x ∈ P→g (s, x) = x) (y := s)
    (fun x m => (i _ m).2.2.2)] with t j
 intro x m
 by_cases y : x ∈ tsupport r
 · simp [p, j x y m]
 exact off _ _ y

lemma RelativeMotionAt.ambientIsotopic (a : RelativeMotionAt g s K P) (k : IsCompact K)
    (u : U∈𝓝ˢ K) :
    ∀ᶠt in 𝓝 s, ∃e : X≃ₜX, AmbientIsotopic e U ∧
       EqOn ⇑e id P ∧ (⇑e)=ᶠ[𝓝ˢ K] (fun x => g (t, x)) := by
 obtain ⟨p, r, v, d, w, j⟩ := a.motionAt k u
 filter_upwards[d.ambientIsotopic v, j] with t b i
 obtain ⟨e, h, y⟩ := b
 exact ⟨e, h, fun _ m => (y _).trans (i m), w.mono fun _ z => (y _).trans (z _)⟩

end

end OAI.Geometry.DifferentialTopology
