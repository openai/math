import OAI.Geometry.DifferentialTopology.RelativeGeneralPosition

/-!
Compare embeddings of a star-convex set using the signs of their derivatives and construct tubular
charts along embedded arcs.
-/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z]
   [SmoothRetract Z]

variable {f g : X→Y} {K : Set X} {U : Set Y} {n m : ℕ}

lemma expand_injectiveImmersionOn (a : InjectiveImmersionOn f K) (b : InjectiveImmersionOn g K)
    (k : IsCompact K) :
    ∃L, IsCompact L ∧ L∈𝓝ˢ K ∧ InjectiveImmersionOn f L ∧ InjectiveImmersionOn g L := by
 obtain ⟨X, u, x, v⟩ := a.exists_open_extension k
 obtain ⟨Y, o, y, i⟩ := b.exists_open_extension k
 obtain ⟨L, l, n, d⟩ :=
   OAI.Topology.Compactness.exists_compact_nhdsSet k (p := fun w => w ∈ X ∧ w ∈ Y)
    (fun w m => (u.eventually_mem (x m)).and (o.eventually_mem (y m)))
 exact ⟨L, l, n, v.mono (fun _ m => (d _ m).1), i.mono (fun _ m => (d _ m).2)⟩

lemma hasDimension_real : HasDimension ℝ 1 := fun _ => (localDim_low _).trans (finrank_self _)

lemma interpolate_endpoints (a : InjectiveImmersionOn f K) (b : InjectiveImmersionOn g K)
    (k : IsCompact K) :
   ∃p : ℝ×X→Y, InjectiveImmersionOn (track p) ({0, 1}×ˢ K) ∧
      EqOn (fun x => p (0, x)) f K ∧ EqOn (fun x => p (1, x)) g K := by
 obtain ⟨p, c, d⟩ := glue_germs (f := fun z : ℝ×X => f z.2) (g := fun z => g z.2)
      ((isCompact_singleton (x := (0 : ℝ))).prod k)
      ((isCompact_singleton (x := 1)).prod k)
      (by rintro ⟨x, y⟩ ⟨⟨rfl, _⟩, m⟩; simp at m)
 have u(x : X)(m : x ∈ K) := c.filter_mono (nhds_le_nhdsSet (show (0, x) ∈ _ from ⟨rfl, m⟩))
 have v(x : X)(m : x ∈ K) := d.filter_mono (nhds_le_nhdsSet (show (1, x) ∈ _ from ⟨rfl, m⟩))
 refine ⟨_, InjectiveImmersionOn.track ?_ ?_, fun _ m => (u _ m).eq_of_nhds,
     fun _ m => (v _ m).eq_of_nhds⟩
 · rintro _ (rfl|ht)
   · exact a.congr fun _ m => (u _ m).comp_tendsto (continuousAt_const.prodMk continuousAt_id)
   obtain rfl := mem_singleton_iff.mp ht
   exact b.congr fun _ m => (v _ m).comp_tendsto (continuousAt_const.prodMk continuousAt_id)
 · rintro ⟨_,x⟩ ⟨e,m⟩;rcases mem_insert_iff.mp e with rfl|e
   · exact ((SmoothAt.snd _).compWith (a.smoothAt _ m)).congr (u x m)
   obtain rfl := mem_singleton_iff.mp e
   exact ((SmoothAt.snd _).compWith (b.smoothAt _ m)).congr (v x m)

lemma HomotopicOn.isotopicOn (a : InjectiveImmersionOn f K) (b : InjectiveImmersionOn g K)
    (k : IsCompact K)
    (hy : HasDimension Y m)(hx : HasDimension X n)(h : 1+2*n < m)
    (o : IsOpen U)(v : HomotopicOn f g K U) :
    IsotopicOn f g K U ∅:=by
 obtain ⟨q, t⟩ := v
 obtain ⟨L, l, r, c, d⟩ := expand_injectiveImmersionOn a b k
 obtain ⟨p, w, u, j⟩ := interpolate_endpoints c d l
 have e : EqOn p q (({0, 1}×ˢ L)∩(timeInterval×ˢ K)) := by
    rintro ⟨s, x⟩ ⟨⟨m, n⟩, _, z⟩
    change s = 0 ∨ s = 1 at m
    rcases m with rfl| rfl
    · exact (u n).trans (t.left z).symm
    · exact (j n).trans (t.right z).symm
 have k0 : IsCompact (timeInterval×ˢ K) := isCompact_Icc.prod k
 obtain ⟨g', ⟨y, _, m⟩, z⟩ :=
    ((time_preserving_generalPosition k0 ((isCompact_singleton.insert _).prod l) countable_empty t.cont w e
         hasDimension_real hx hy h).and_eventually
         (compactOpenNhds_open k0 Subset.rfl o t.maps)).exists
 have q :=
   m.embeddingFamilyAtIsotopicOn isPreconnected_Icc k (o.mem_nhdsSet.2
       (mapsTo_iff_image_subset.1 z)) zero_mem_timeInterval one_mem_timeInterval
 have i : (fun x => g' (0, x))=ᶠ[𝓝ˢ K] f :=
   (show ∀ᶠx in 𝓝ˢ K, x ∈ L from r).mono fun _ n =>
      (y.eqOn ⟨Or.inl rfl, n⟩).trans (u n)
 have j' : (fun x => g' (1, x))=ᶠ[𝓝ˢ K] g :=
   (show ∀ᶠx in 𝓝ˢ K, x ∈ L from r).mono fun x n =>
      (y.eqOn (show (1, x) ∈ _ from ⟨Or.inr rfl, n⟩)).trans (j n)
 exact (IsotopicOn.congr i.symm).trans (q.trans (IsotopicOn.congr j'))

lemma AmbientIsotopic.homotopicOn {d : Y≃ₜY} (a : AmbientIsotopic d U) :
   HomotopicOn id (⇑d) univ univ Uᶜ := by
 obtain ⟨p, v, l, r, J, k, i, j⟩ := a
 exact ⟨p, (continuous_snd.comp v.cont).continuousOn, fun _ _ => trivial,
    fun x _ => l x, fun x _ => r x, fun _ _ _ _ y => j _ _ (fun m => y (i m))⟩

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

scoped instance (priority:=low) : LocallyPathConnectedSpace X:=by
 rw [locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds]
 intro x U o h
 have : Nonempty X := ⟨x⟩
 obtain ⟨V, d, v, w⟩ := _root_.mem_nhds_iff.mp
   (show {r:Ambient X| ContinuousAt retract r ∧ retract r ∈ U}∈𝓝 (embed x) from
      (eventually_continuousAt_retract x).and (tendsto_retract x (o.mem_nhds h)))
 refine mem_of_superset (((continuous_embed X).continuousAt (x := x)).preimage_mem_nhds
    ((locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mp inferInstance) (embed x) _ v w)) ?_
 intro y b
 have j : JoinedIn _ (embed x) (embed y) := b
 change JoinedIn U x y; simpa using (j.map (f := retract) (fun _ n => (d n).1.continuousWithinAt)).mono
     (show (retract '' V) ⊆ U from image_subset_iff.mpr (fun _ n => (d n).2))

variable {K U : Set X}

lemma ambientIsotopic_local (x : X) (u : U∈𝓝 x) :
   ∀ᶠy in 𝓝 x, ∃e : X≃ₜX, AmbientIsotopic e U ∧ e x = y := by
 have p : InjectiveImmersionOn (fun _ : Fin 0→ℝ => x) {0} :=
    ⟨fun _ _ => ⟨SmoothAt.away _ _, fun _ _ _ => Subsingleton.elim ..⟩, injOn_singleton ..⟩
 have b :=
   embeddingFamilyAt_extend (f := Prod.fst) p (fun _ _ => SmoothAt.fst _) isCompact_singleton
     (U := U) (by rw [image_singleton, nhdsSet_singleton];exact u)
 filter_upwards[b] with y t
 obtain ⟨e, h, _, r⟩ := t
 exact ⟨e, h, r.self_of_nhdsSet (mem_singleton 0)⟩

lemma ambientIsotopic_point (c : IsPreconnected K) (u : U∈𝓝ˢ K)
   {x y : X}(v : x ∈ K)(w : y ∈ K) :
   ∃e : X≃ₜX, AmbientIsotopic e U ∧ e x = y := by
 refine c.induction₂' (fun x y => ∃e, AmbientIsotopic e U ∧ e x = y) ?_ ?_ v w
 · intro p m
   exact ((ambientIsotopic_local p (nhds_le_nhdsSet m u)).filter_mono nhdsWithin_le_nhds).mono (by
      rintro z ⟨e, v, w⟩;exact ⟨⟨e, v, w⟩, _, v.symm, e.symm_apply_eq.mpr w.symm⟩)
 rintro _ _ _ _ _ _ ⟨e, m, r⟩ ⟨d, n, l⟩
 exact ⟨_, m.trans n, (congrArg d r).trans l⟩

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y E : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {U : Set Y}

omit [SmoothRetract X] in
lemma HomotopicOn.of_pos_det {x : X} {A : E→L[ℝ] E} (m : A.IsInvertible) (s : detSign A = 1) :
    HomotopicOn (1 : X→E→L[ℝ] E) (fun _ => A) {x} (invertibles E E) :=
 detSign_homotopicOn (invertible_one _) m (s.trans (detSign_one E).symm)

lemma isotopicAt_zero {f g : E→Y}
    (a : DifferentialTopology.RegularAt f 0)(b : DifferentialTopology.RegularAt g 0)(e : f 0 = g 0)
    (s : detSign (inverseDeriv f 0 ∘L ambientDeriv g 0) = 1)(u : U∈𝓝 (f 0)) :
    IsotopicOn f g {0} U ∅:=by
 let := discreteRetract Unit
 let c(_ : Unit) := f 0
 have d := (smoothInverseAt_mk () (0 : E)).flip
 have h (r : E→Y)(m : DifferentialTopology.RegularAt r 0)(e : r 0 = f 0) :
     ThickeningAt (r ∘ Prod.snd) c () := ⟨d.regularAt.compWith m, Filter.Eventually.of_forall fun _ => e⟩
 have i := h f a rfl
 have j := h g b e.symm

 have p : normalTransition (g∘Prod.snd) (f∘Prod.snd) () = inverseDeriv f 0 ∘L ambientDeriv g 0 := by
   apply ContinuousLinearMap.ext;intro v
   rw[normalTransition_eq, normalComponent_eq, d.regularAt.inv_comp a, d.inverseDeriv_eq]
   simp[verticalDeriv, ambientDerivProc, tangentProj_euclidean]
 obtain ⟨r, m, y, z⟩ :=
   isotopic_thickenings (K := {()}) isCompact_singleton (fun _ _ => i) (fun _ _ => j)
     (injOn_singleton ..) (U := U)
     (by rw[image_singleton, nhdsSet_singleton];exact u)
     ((HomotopicOn.of_pos_det (j.invert i) (p.symm ▸ s)).congr (fun _ _ => rfl) (fun _ _ => rfl))
 refine ⟨r, m, y, ?_⟩
 rw[nhdsSet_singleton]
 rw[singleton_prod_singleton, nhdsSet_singleton] at z
 exact z.comp_tendsto ((continuousAt_const (x := (0 : E)) (y := ())).prodMk continuousAt_id)

lemma SmoothInverseAt.add_const (x y : E) :
    SmoothInverseAt (fun u => u+x) (fun v => v-x) y :=
 ⟨⟨by fun_prop, by fun_prop, Filter.Eventually.of_forall fun _ => add_sub_cancel_right ..⟩,
   Filter.Eventually.of_forall fun _ => sub_add_cancel ..⟩

lemma centered_chart (x : X) (e : localDim x = finrank ℝ E) :
    ∃(f : E→X), ∃g, SmoothInverseAt f g 0 ∧ f 0 = x := by
 obtain ⟨a, b, h⟩ := has_chart x E e
 refine ⟨_, _, (SmoothInverseAt.add_const (a x) 0).compWith (k := a) (h := b)
     (by simpa using h.flip),?_⟩
 simp [h.left_apply]

lemma AmbientIsotopic.localSign_eq_one (b : Orientation Y E) {e : Y≃ₜ Y} (a : AmbientIsotopic e U)
    (x : Y) :
    localSign b b (⇑e) x = 1 := by
 obtain ⟨p, m, u, r, _⟩ := a
 let t (s : ℝ) := localSign b b (fun y => p (s, y)) x
 have d(s : ℝ) : t =ᶠ[𝓝 s] fun _ => t s :=
    (continuousAt_id.prodMk (continuousAt_const (y := x))).eventually (localSign_track b b (m.regularAt (s, x)))

 have h := isPreconnected_Icc.induction₂' (fun s r => t s = t r)
    (fun s _ => ((d s).mono fun _ e => ⟨e.symm, e⟩).filter_mono nhdsWithin_le_nhds)
    (fun _ _ _ _ _ _ => Eq.trans) one_mem_timeInterval zero_mem_timeInterval
 calc
    _ = t 1 := localSign_congr b b (Filter.Eventually.of_forall fun _ => (r _).symm)
    _ = t 0 := h
    _=_:=by rw[
     show t 0 = localSign b b id x from localSign_congr b b (Filter.Eventually.of_forall u), localSign_id]

variable {x : X} {f g : X→Y}

lemma isotopicAt_of_chart
    {L : E→X}(o : DifferentialTopology.RegularAt L 0)(l : L 0 = x)
    (a : DifferentialTopology.RegularAt f x)(b : DifferentialTopology.RegularAt g x)(e : f x = g x)
    (s : detSign (inverseDeriv (f∘ L) 0 ∘L ambientDeriv (g∘ L) 0) = 1) (u : U∈𝓝 (f x)) :
    IsotopicOn f g {x} U ∅:=by
 obtain ⟨m, p, t, d⟩ := isotopicAt_zero (o.compWith (l.symm ▸ a)) (o.compWith (l.symm ▸ b))
      (by simpa [l] using e) s (by simpa [l] using u)
 refine ⟨m, p, t, ?_⟩
 rw[nhdsSet_singleton] at d ⊢
 rw[←l]
 filter_upwards[o.image_mem_nhds d]
 rintro _ ⟨_, z, rfl⟩;exact z

lemma point_localSign
   (r : Orientation X E)(t : Orientation Y E)
   (a : DifferentialTopology.RegularAt f x)(b : DifferentialTopology.RegularAt g x)(e : f x = g x)
   (m : localSign r t f x = localSign r t g x)(u : U∈𝓝 (f x)) :
   IsotopicOn f g {x} U ∅:=by
 obtain ⟨L, k, v, w⟩ := centered_chart x (r.hasDimension x)
 have h := v.regularAt.emb
 rw[w] at h
 refine isotopicAt_of_chart v.regularAt w a b e ?_ u
 have d := h.forward b
 rw[←e] at d
 rw[localSign_eq _ _ a h, localSign_eq _ _ b h, mul_right_inj, ←e,
     t.sign_eq_mul (h.forward a) d] at m
 rw [v.regularAt.inv_comp (w.symm ▸ a), ambientDeriv_comp v.smoothAt (w.symm ▸ b.smoothAt), w]
 exact mul_left_cancel (m.symm.trans (mul_one _).symm)

omit [SmoothRetract X] in
lemma AmbientIsotopic.isotopicOn
    {M : Y≃ₜ Y}(h : AmbientIsotopic M U)(f : X→Y)(K : Set X) :
    IsotopicOn f (M∘f) K U ∅:=
 ⟨M, h, fun _ i => i.elim, Filter.EventuallyEq.rfl⟩

lemma isotopicAt_of_sign
    (r : Orientation X E)(t : Orientation Y E)
    (a : DifferentialTopology.RegularAt f x)(b : DifferentialTopology.RegularAt g x)
    {Z : Set Y}(c : IsPreconnected Z)(u : U∈𝓝ˢ Z)(i : f x ∈ Z)(j : g x ∈ Z)
    (m : localSign r t f x = localSign r t g x) :
    IsotopicOn f g {x} U ∅:=
 let ⟨M, p, e⟩ := ambientIsotopic_point c u i j
 (p.isotopicOn _ _).trans
    (point_localSign r t (a.compWith (p.regularAt _)) b e
      (by rw[localSign_compWith r t t a (p.regularAt _), p.localSign_eq_one, mul_one, m])
      (show U∈𝓝 (M (f x)) from e.symm ▸ nhds_le_nhdsSet j u))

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

def homothety (x : E) (t : ℝ) (y : E) : E := (1-t) • x+t • y

variable {x : E} {t : ℝ} {K : Set E}

omit [FiniteDimensional ℝ E] in
lemma homothety_alt (x : E) (t : ℝ) (y : E) : homothety x t y = x+t • (y-x) := by
  simp[homothety, sub_smul, smul_sub];abel

section
omit [FiniteDimensional ℝ E]
@[fun_prop] lemma continuous_homothety (x : E) :
    Continuous (fun z : ℝ×E => homothety x z.1 z.2) := by
  unfold homothety;fun_prop

@[simp] lemma homothety_zero (x y : E) : homothety x 0 y = x := by simp[homothety]

@[simp] lemma homothety_one (x : E) : homothety x 1 = id := by ext;simp [homothety]

lemma homothety_trans (x : E) (t s : ℝ) : homothety x t ∘ homothety x s = homothety x (t*s) := by
 ext v;rw[comp_apply]; simp [homothety_alt, smul_smul]

lemma homothety_maps (a : StarConvex ℝ x K) (m : t ∈ timeInterval) : MapsTo (homothety x t) K K :=
 fun _ i => a i (sub_nonneg.2 m.2) m.1 (sub_add_cancel ..)

lemma homotopicOn_of_starConvex (a : StarConvex ℝ x K) : HomotopicOn (fun _ => x) id K K :=
 ⟨fun z => homothety x z.1 z.2, (continuous_homothety x).continuousOn,
    fun _ i=>homothety_maps a i.1 i.2,fun _ _=>homothety_zero .., fun _ _=>by simp,fun _ _ _ _ i=>i.elim⟩

end

lemma smoothAt_homothety (x : E) (t : ℝ) (y : E) :
    SmoothAt (fun z : ℝ×E => homothety x z.1 z.2) (t, y) := by
  unfold homothety;fun_prop

lemma isDiffeomorphism_homothety (x : E) (d : t ≠ 0) : IsDiffeomorphism (homothety x t) := by
 have i : LeftInverse (homothety x t⁻¹) (homothety x t) :=
   congr_fun (show homothety x t⁻¹ ∘ homothety x t =
       id by rw[homothety_trans, inv_mul_cancel₀ d, homothety_one])
 have j : LeftInverse (homothety x t) (homothety x t⁻¹) :=
   congr_fun (show homothety x t ∘ homothety x t⁻¹ =
       id by rw[homothety_trans, mul_inv_cancel₀ d, homothety_one])
 refine {regularAt := fun y => (?_ : SmoothInverseAt _ (homothety x t⁻¹) _).regularAt, bij := ⟨i.injective, j.surjective⟩}
 exact ⟨⟨(smoothAt_homothety ..).right, (smoothAt_homothety ..).right,
       Filter.Eventually.of_forall i⟩,
          Filter.Eventually.of_forall j⟩

variable {f g : E→Y} {U : Set Y}

lemma InjectiveImmersionOn.isotopic_homothety (a : InjectiveImmersionOn f K) (k : IsCompact K)
    (q : StarConvex ℝ x K)
    (u : U∈𝓝ˢ (f '' K))(d : t ∈ Ioc 0 1) : IsotopicOn f (f ∘ homothety x t) K U ∅:=by
 have m : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := right_mem_Ioc.2 zero_lt_one
 have s := fun i (c : i ∈ Ioc (0 : ℝ) 1) => homothety_maps q ⟨c.1.le, c.2⟩
 let p : ℝ×E→Y := fun z => f (homothety x z.1 z.2)
 have r(i)(c : i ∈ Ioc (0 : ℝ) 1) : EmbeddingFamilyAt p i K :=
   ⟨(((isDiffeomorphism_homothety x c.1.ne').injectiveRegularOn K).toInjectiveImmersionOn.compWith a (s i c)),
     fun y n => (smoothAt_homothety x i y).compWith (a.smoothAt _ (s i c n))⟩
 have z(i)(c : i ∈ Ioc (0 : ℝ) 1) : U∈𝓝ˢ ((fun y => p (i, y)) '' K) := by
    refine nhdsSet_mono ?_ u
    exact image_subset_iff.2 (fun _ n => mem_image_of_mem f (s i c n))
 have y := isotopicOn_embeddingFamilyAt isPreconnected_Ioc r k z m d
 simp only[p, homothety_one] at y
 exact y

omit [FiniteDimensional ℝ E] in
lemma homothety_small (k : IsCompact K) {p : E→Prop} (m : ∀ᶠy in 𝓝 x, p y) :
    ∀ᶠt in 𝓝 (0 : ℝ), ∀ᶠy in 𝓝ˢ K, p (homothety x t y) :=
 (OAI.Topology.Compactness.eventually_nhdsSet_of_prod_nhds k) fun y _=>(continuous_homothety x).continuousAt.eventually <|
    show ∀ᶠz in 𝓝 (homothety x 0 y),p z from by simpa [homothety_zero] using m

lemma isotopicOn_star_of_germ (k : IsCompact K) (q : StarConvex ℝ x K)
    (a : InjectiveImmersionOn f K) (b : InjectiveImmersionOn g K)
    (u : U∈𝓝ˢ (f '' K))(v : U∈𝓝ˢ (g '' K))
    (e : IsotopicOn f g {x} U ∅) : IsotopicOn f g K U ∅:=by
 obtain ⟨h, d, w, s⟩ := e
 rw[nhdsSet_singleton] at s
 obtain ⟨t, i, j⟩ := (((homothety_small k s).filter_mono nhdsWithin_le_nhds).and
     (show ∀ᶠt : ℝ in 𝓝[>] 0, t ∈ Ioc 0 1 from Ioc_mem_nhdsGT zero_lt_one)).exists
 exact (a.isotopic_homothety k q u j).trans (IsotopicOn.trans ⟨h, d, w, i⟩
     (b.isotopic_homothety k q v j).swap)

lemma isotopicOn_star_of_sign (k : IsCompact K) (q : StarConvex ℝ x K) (m : x ∈ K)
    (a : InjectiveRegularOn f K)(b : InjectiveRegularOn g K)
    {Z : Set Y}(c : IsPreconnected Z)(n : U∈𝓝ˢ Z)(i : MapsTo f K Z)(j : MapsTo g K Z)
    (r : Orientation Y E)(e : r.read (f x) (ambientDeriv f x) = r.read (g x) (ambientDeriv g x)) :
    IsotopicOn f g K U ∅:=by
 have h := isotopicAt_of_sign (.std E) r (a.regularAt x m) (b.regularAt x m) c n (i m) (j m)
    (by rwa[localSign_read _ (a.regularAt x m), localSign_read _ (b.regularAt x m)])
 exact isotopicOn_star_of_germ k q a.toInjectiveImmersionOn b.toInjectiveImmersionOn
    (nhdsSet_mono (image_subset_iff.mpr i) n) (nhdsSet_mono (image_subset_iff.mpr j) n) h

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]

variable {K L : Set X} {U R : Set Y} {t m n : ℕ} {f g : X→Y}

lemma smooth_approx_avoiding_rel (k : IsCompact K) (l : IsCompact L)
    (c : ContinuousOn f K)(w : ∀x ∈ L, SmoothAt g x)(q : EqOn g f (L∩K))
    (h : SmoothDimLE t R)(dx : HasDimension X n)(dy : HasDimension Y m)(v : n+t < m) :
    ∃ᶠa in compactOpenNhds K f,
       (∀x ∈ K, SmoothAt a x) ∧ AgreesToFirstOrder a g L ∧ ∀x ∈ K, x ∉ L→a x ∉ R := by
 obtain ⟨A, u, p⟩ := h
 exact (generalPosition_position k l u c w q).mono fun _ z =>
    ⟨z.2.smoothAt, z.1, fun x i j => z.2.avoids p i j (by rw[dx, dy];exact v)⟩

lemma smooth_approx_avoiding (k : IsCompact K) (c : ContinuousOn f K)
    (h : SmoothDimLE t R)(dx : HasDimension X n)(dy : HasDimension Y m)(v : n+t < m) :
    ∃ᶠa in compactOpenNhds K f,
       (∀x ∈ K, SmoothAt a x) ∧ MapsTo a K Rᶜ :=
 (smooth_approx_avoiding_rel (g := f) k isCompact_empty c (by simp) (fun _ _ => rfl) h dx dy v).mono
   fun _ z => ⟨z.1, fun _ n => z.2.2 _ n (notMem_empty _)⟩

lemma smooth_path_avoiding (h : SmoothDimLE t R) (dy : HasDimension Y m) (v : 1+t < m)
    (o : IsOpen U)
    {f : ℝ→Y}(c : ContinuousOn f timeInterval)(j : MapsTo f timeInterval U)
    (q : f 0 ∉ R)(r : f 1 ∉ R) :
    ∃ᶠa in compactOpenNhds timeInterval f, (∀x ∈ timeInterval, SmoothAt a x) ∧
         a 0 = f 0 ∧ a 1 = f 1 ∧ MapsTo a timeInterval (U\R) := by
 obtain ⟨g, c0, c1⟩ := glue_germs (f := fun _ : ℝ => f 0) (g := fun _ => f 1)
       (isCompact_singleton (x := (0 : ℝ))) (isCompact_singleton (x := 1))
         (by rintro _ ⟨rfl, m⟩;simp at m)
 simp only[nhdsSet_singleton] at c0 c1
 let K := ({0, 1} : Set ℝ)
 have b : ∀x ∈ K, SmoothAt g x := by
    rintro _ (rfl|m)
    · exact (SmoothAt.away _ _).congr c0
    obtain rfl := mem_singleton_iff.mp m;exact (SmoothAt.away _ _).congr c1
 have k : IsCompact timeInterval := isCompact_Icc
 have d : EqOn g f (K∩timeInterval) := by
   intro x m
   rcases show x=0∨x=1 from m.1 with rfl|rfl
   exacts [c0.eq_of_nhds, c1.eq_of_nhds]
 refine ((smooth_approx_avoiding_rel k (isCompact_singleton.insert _) c b d h hasDimension_real dy
       v).and_eventually
         (compactOpenNhds_open k Subset.rfl o j)).mono ?_
 rintro a ⟨⟨p, e, z⟩, l⟩
 have u : a 0 = f 0 := (e.eqOn (.inl rfl)).trans c0.eq_of_nhds
 have w : a 1 = f 1 := (e.eqOn (.inr rfl)).trans c1.eq_of_nhds
 refine ⟨p, u, w, fun x m => ⟨l m, ?_⟩⟩
 by_cases i : x ∈ K
 · rcases show x=0∨x=1 from i with rfl|rfl
   · rwa [u]
   · rwa [w]
 exact z x m i

lemma SmoothDimLE.cut (h : SmoothDimLE t R) (dy : HasDimension Y m) (v : 1+t < m)
    (o : IsOpen U)
    {x y : Y}(c : JoinedIn U x y)(q : x ∉ R)(r : y ∉ R) :
    JoinedIn (U\R) x y := by
 let d := c.somePath
 have w : MapsTo d.extend timeInterval U := by
   intro x _
   obtain ⟨z, j⟩ := d.extend_range ▸ (mem_range_self (f:=⇑d.extend) x)
   exact j ▸ c.somePath_mem z
 obtain ⟨a, b, l, j, i⟩ := (smooth_path_avoiding h dy v o d.extend.continuous.continuousOn w
      (by rwa[d.extend_zero]) (by rwa[d.extend_one])).exists
 have u : IsPathConnected timeInterval :=
    (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).isPathConnected ⟨_, zero_mem_timeInterval⟩
 rw [←d.extend_zero, ←l, ←d.extend_one, ←j]
 exact ((u.joinedIn 0 zero_mem_timeInterval 1 one_mem_timeInterval).map
     (fun x m => (b x m).cont.continuousWithinAt)).mono
       (image_subset_iff.mpr i)

lemma SmoothDimLE.point (h : SmoothDimLE t R) (dy : HasDimension Y m) (v : t < m)
    (o : IsOpen U)(d : U.Nonempty) :
    (U\R).Nonempty := by
 obtain ⟨x, l⟩ := d
 have k := isCompact_singleton (x := (0 : Fin 0→ℝ))
 have z : HasDimension (Fin 0→ℝ) 0 :=
   fun x => (localDim_low _).trans (finrank_zero_iff.mpr inferInstance)
 obtain ⟨a, d, u⟩ :=
   ((smooth_approx_avoiding (f := fun _ : Fin 0→ℝ => x) k continuousOn_const h z dy
         (by omega)).and_eventually
       (compactOpenNhds_open k Subset.rfl o (fun _ _ => l))).exists
 exact ⟨_, u rfl, d.2 rfl⟩

lemma SmoothDimLE.isPathConnected_diff (h : SmoothDimLE t R) (dy : HasDimension Y m) (v : 1+t < m)
    (o : IsOpen U)(d : IsConnected U) : IsPathConnected (U\R) :=
 isPathConnected_iff.mpr
   ⟨h.point dy (by omega) o d.nonempty, fun _ q _ r =>
     h.cut dy v o ((o.isConnected_iff_isPathConnected.mp d).joinedIn _ q.1 _ r.1) q.2 r.2⟩

end

end OAI.Geometry.DifferentialTopology

/-! Tubular charts for arcs with prescribed germs at the endpoints. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {Y E : Type}
 [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [SmoothRetract Y] in lemma join_intervals {a b c d:ℝ}
    (ab : a ≤ b)(bc : b < c)(cd : c ≤ d)
    {f g j : ℝ→Y}(l : ContinuousOn f (Icc a b))
    (r : ContinuousOn g (Icc c d))(m : ContinuousOn j (Icc b c))
    (v : f b = j b)(w : j c = g c) :
    ∃p : ℝ→Y, ContinuousOn p (Icc a d) ∧ EqOn p f (Icc a b) ∧
        EqOn p g (Icc c d) ∧ EqOn p j (Icc b c) := by
 obtain ⟨h, k, u, t⟩ := glue_continuousOn isClosed_Icc isClosed_Icc l m
    (by rintro x ⟨p, q⟩; simpa [p.2.antisymm q.1] using v)
 rw [Icc_union_Icc_eq_Icc ab bc.le] at k
 obtain ⟨z, p, n, o⟩ := glue_continuousOn isClosed_Icc isClosed_Icc k r
    (by
      rintro x ⟨q, r⟩
      rw [q.2.antisymm r.1, t ⟨bc.le, le_rfl⟩, w])
 rw [Icc_union_Icc_eq_Icc (ab.trans bc.le) cd] at p
 exact ⟨z, p, fun x i => (n ⟨i.1, i.2.trans bc.le⟩).trans (u i),
    o, fun x i => (n ⟨ab.trans i.1, i.2⟩).trans (t i)⟩

variable {f g : ℝ→Y}

lemma interval_nhds {x : ℝ} {p : ℝ→Prop} (a : ∀ᶠy in 𝓝 x, p y) :
    ∃ u v : ℝ, u < x ∧ x < v ∧ ∀y ∈ Icc u v, p y := by
  obtain ⟨r, b, h⟩ := Metric.mem_nhds_iff.1 a
  refine ⟨x-r/2, x+r/2, by linarith, by linarith, fun y k => h ?_⟩
  rw [mem_ball, Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith [k.1], by linarith [k.2]⟩

lemma exists_path_with_germs (a : SmoothAt f 0) (b : SmoothAt g 1)
    (c : ∀x y : Y, Joined x y) :
    ∃ h : ℝ→Y, ContinuousOn h timeInterval ∧ h=ᶠ[𝓝 0]f ∧ h=ᶠ[𝓝 1]g := by
 obtain ⟨l, m, t, u, p⟩ :=
   interval_nhds (a.eventually.and (Iio_mem_nhds (show (0 : ℝ) < 1/2 by norm_num)))
 obtain ⟨n, r, v, w, q⟩ :=
   interval_nhds (b.eventually.and (Ioi_mem_nhds (show 1/2 < (1 : ℝ) by norm_num)))
 have y := t.le.trans u.le
 have z := v.le.trans w.le
 have h : m < n := lt_trans (p _ ⟨y, le_rfl⟩).2 (q _ ⟨le_rfl, z⟩).2
 obtain ⟨d⟩ := c (f m) (g n)
 have u' : n-m ≠ 0 := sub_ne_zero.mpr h.ne.symm
 obtain ⟨k, cc, A, B, _⟩ := join_intervals (f := f) (g := g) y h z
   (fun i j => (p i j).1.cont.continuousWithinAt) (fun i j => (q i j).1.cont.continuousWithinAt)
   (j := fun s => d.extend ((s-m)/(n-m)))
   (by fun_prop) (by simp) (by simp [u'])
 exact ⟨k, cc.mono (Icc_subset_Icc t.le w.le),
    mem_of_superset (Icc_mem_nhds t u) (fun {_} j => A j),
    mem_of_superset (Icc_mem_nhds v w) (fun {_} j => B j)⟩

def MeetsOnlyAtEndpoints (p : ℝ→Y) (R : Set Y) := fun x : ℝ => p x ∈ R → x = 0 ∨ x = 1

variable {m n : ℕ} {R : Set Y}

lemma arc_position (c : ContinuousOn f timeInterval)
    (a : ImmersionAt f 0)(b : ImmersionAt f 1)(e : f 0 ≠ f 1)
    (d : HasDimension Y m)(s : 2 < m)
    (j : SmoothDimLE n R)(w : n+1 < m)
    (l : ∀ᶠx in 𝓝 0, MeetsOnlyAtEndpoints f R x) (r : ∀ᶠx in 𝓝 1, MeetsOnlyAtEndpoints f R x) :
    ∃ᶠg in compactOpenNhds timeInterval f, InjectiveImmersionOn g timeInterval ∧ g=ᶠ[𝓝 0] f ∧
      g=ᶠ[𝓝 1] f ∧
         ∀x ∈ timeInterval, MeetsOnlyAtEndpoints g R x := by
 let K : Set ℝ := {0, 1}
 let k : IsCompact K := isCompact_singleton.insert _
 let u : 0 ∈ K := .inl rfl
 let v : 1 ∈ K := .inr rfl
 have t:InjectiveImmersionOn f K:=⟨fun x i=>by rcases i with rfl|rfl; exact a;exact b,
    by rintro _ (rfl|rfl) _ (rfl|rfl) <;>simp[e,e.symm]⟩
 obtain ⟨U, o, kU, T⟩ := t.exists_open_extension k
 obtain ⟨L, h, hk, jl⟩ :=
   OAI.Topology.Compactness.exists_compact_nhdsSet k (p := fun x => x ∈ U ∧
       MeetsOnlyAtEndpoints f R x)
   (fun x hx => Eventually.and (o.eventually_mem (kU hx))
                         (by rcases hx with rfl|rfl;exact l;exact r))
 have y := injectiveImmersionOn_position (k := isCompact_Icc) h c (T.mono (fun _ i => (jl _ i).1))
    (fun _ _ => rfl) j
    (show HasDimension ℝ 1 by intro; simp[localDim_low]) d (by omega) (by omega)
 refine y.mono ?_
 rintro g ⟨p, q, j⟩
 let B : g=ᶠ[𝓝ˢ K] f := mem_of_superset hk (fun _ i => q.eqOn i)
 refine ⟨p, B.filter_mono (nhds_le_nhdsSet u), B.filter_mono (nhds_le_nhdsSet v), ?_⟩
 intro x m z
 by_cases i : x ∈ L
 · exact (jl _ i).2 (by rwa[←q.eqOn i])
 exact (j _ m i z).elim

variable {j h : ℝ×E→Y} {M : E→L[ℝ] E}

lemma InjectiveImmersionOn.interpolate_thickenings (p : InjectiveImmersionOn f timeInterval)
    (d : HasDimension Y (1+finrank ℝ E))
    (a : ThickeningAt j f 0) (b : ThickeningAt h f 1) (c : M.det < 0) :
    ∃ N ∈ ({1, M} : Set _), ∃q, (∀x ∈ timeInterval, ThickeningAt q f x) ∧
       q=ᶠ[𝓝 (0, 0)] j ∧ q=ᶠ[𝓝 (1, 0)] reframe h (fun _ => N) := by
 obtain ⟨w, r⟩ := frame_thickeningAt E isCompact_Icc p.immersionAt
   (by intro x _; rw [d]; simp[localDim_low])
   (homotopicOn_of_starConvex ((convex_Icc _ _).starConvex zero_mem_timeInterval))
 obtain ⟨N, tc, q, n, U, V⟩ := interpolate_frames_up_to_reflection isCompact_Icc r
      isCompact_singleton isCompact_singleton
      (singleton_subset_iff.mpr zero_mem_timeInterval) (singleton_subset_iff.mpr one_mem_timeInterval)
      rfl rfl (by simp) (homotopicOn_of_starConvex (starConvex_singleton _))
                        (homotopicOn_of_starConvex (starConvex_singleton _))
      (by rintro _ rfl; exact a) (by rintro _ rfl; exact b) c
 exact ⟨N, tc, q, n, U _ rfl, V _ rfl⟩

lemma exists_tubular_box (t : InjectiveRegularOn h (timeInterval×ˢ{0})) {D : Set (ℝ×E)}
    (a : D∈𝓝ˢ (timeInterval×ˢ{0})) :
     ∃ A W, IsOpen A ∧ IsPreconnected A ∧ IsOpen W ∧ timeInterval ⊆ A ∧ (0 : E) ∈ W ∧
          InjectiveRegularOn h (A×ˢW) ∧ A×ˢW ⊆ D := by
 obtain ⟨U, o, l, p⟩ := t.exists_open_extension (isCompact_Icc.prod isCompact_singleton)
 have s := inter_mem (o.mem_nhdsSet.mpr l) a
 rw [isCompact_Icc.nhdsSet_prod_eq isCompact_singleton] at s
 obtain ⟨_, b, _, w, k⟩ := mem_prod_iff.1 s
 obtain ⟨B, c, i, bc⟩ := mem_nhdsSet_iff_exists.1 b
 obtain ⟨W, v, z, wv⟩ := mem_nhdsSet_iff_exists.1 w
 have m : connectedComponentIn B 0 ×ˢ W ⊆ _ :=
     (Set.prod_mono ((connectedComponentIn_subset _ _).trans bc) wv).trans k
 exact ⟨_, _, c.connectedComponentIn, isPreconnected_connectedComponentIn, v,
   isPreconnected_Icc.subset_connectedComponentIn zero_mem_timeInterval i, z rfl,
   p.mono (m.trans inter_subset_left), m.trans inter_subset_right⟩

end

end OAI.Geometry.DifferentialTopology
