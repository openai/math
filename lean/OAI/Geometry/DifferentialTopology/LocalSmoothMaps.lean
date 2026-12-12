import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.Geometry.DifferentialTopology.InjectiveImmersions
import OAI.Topology.LocalProperties

/-!
Compact-open neighborhoods and smooth cutoffs control interpolation on compact sets. Hadamard's
lemma gives local quadratic coordinates at a nondegenerate critical point.
-/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open OAI.Geometry.Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
 {S : Type*} {m : Filter S}
 {K L : Set X}

omit [TopologicalSpace Y] in
lemma glue_germs [T2Space X] {f g : X→Y} (k : IsCompact K) (l : IsCompact L)
    (e : ∀x ∈ K∩L, f=ᶠ[𝓝 x]g) :
    ∃h : X→Y, h=ᶠ[𝓝ˢ K]f ∧ h=ᶠ[𝓝ˢ L]g := by
 classical
 have d : f=ᶠ[𝓝ˢ K ⊓ 𝓝ˢ L] g := k.nhdsSet_inter_eq l ▸ eventually_nhdsSet_iff_forall.mpr e
 obtain ⟨A, u, B, v, r⟩ := mem_inf_iff.mp d
 refine ⟨fun x => if x ∈ A then f x else g x, ?_, ?_⟩
 · filter_upwards[u] with _ p;exact ite_eq_left p
 filter_upwards[v] with x h
 by_cases c : x ∈ A
 · exact (ite_eq_left c).trans (show x∈{x|f x=g x} from r.symm ▸ show x∈A∩B from ⟨c,h⟩)
 exact ite_eq_right c

def compactOpenSubbasis (K : Set X) (Y : Type*) [TopologicalSpace Y] : Set (Set (X→Y)) :=
 {A| ∃ C⊆K, ∃V, IsCompact C ∧ IsOpen V ∧ A={f:X→Y|MapsTo f C V}}

def compactOpenNhds (K : Set X) (f : X→Y) : Filter (X→Y) :=
 @nhds _ (generateFrom (compactOpenSubbasis K Y)) f

variable {f : X→Y}

instance compactOpenNhds_neBot (K : Set X) (f : X→Y) : NeBot (compactOpenNhds K f) :=
 @nhds_neBot _ (generateFrom (compactOpenSubbasis K Y)) f

lemma compactOpenNhds_eventually_eventually {P : (X→Y)→Prop} (a : ∀ᶠ h in compactOpenNhds K f,
      P h) :
    ∀ᶠ g in compactOpenNhds K f, ∀ᶠ h in compactOpenNhds K g, P h := by
 let _ := generateFrom (compactOpenSubbasis K Y)
 unfold compactOpenNhds at *; exact eventually_eventually_nhds.mpr a

lemma center_of {P : (X→Y)→Prop} (a : ∀ᶠh in compactOpenNhds K f, P h) : P f := by
 let _ := generateFrom (compactOpenSubbasis K Y)
 unfold compactOpenNhds at *;exact a.self_of_nhds

lemma compactOpenNhds_open {C : Set X} {V : Set Y}
    (k : IsCompact C)(q : C ⊆ K)(o : IsOpen V)(m : MapsTo f C V) :
    ∀ᶠ g in compactOpenNhds K f, MapsTo g C V :=
 let _ := generateFrom (compactOpenSubbasis K Y)
 (isOpen_generateFrom_of_mem (g:=compactOpenSubbasis K Y) (s:={f|MapsTo f C V}) ⟨C,q,V,k,o,rfl⟩).mem_nhds m

lemma tendsto_compactOpenNhds {g : S→X→Y}
    (a : ∀x ∈ K, Tendsto (fun z : S×X => g z.1 z.2) (m ×ˢ 𝓝[K] x) (𝓝 (f x))) :
    Tendsto g m (compactOpenNhds K f) := by
 unfold compactOpenNhds; rw[nhds_generateFrom]
 simp_rw[tendsto_iInf]
 rintro _ ⟨d, C, c, V, w, o, rfl⟩
 apply tendsto_principal.2
 have h :=
   OAI.Topology.Compactness.eventually_forall_of_prod_nhdsWithin w (m := m) (p := fun z y => g z y ∈
       V) (fun x b =>
     ((a x (c b)).mono_left (Filter.prod_mono le_rfl (nhdsWithin_mono x c))).eventually
        (o.eventually_mem (d b)))
 exact h.mono fun _ n _ y => n _ y

lemma compactOpen_tendsto_eval [RegularSpace X]
    {x : X}(k : IsCompact K)
    (a : ContinuousWithinAt f K x) :
    Tendsto (fun z => z.1 z.2) (compactOpenNhds K f ×ˢ 𝓝[K] x) (𝓝 (f x)) := by
 intro u h
 obtain ⟨V, q, o, d⟩ := _root_.mem_nhds_iff.mp h
 obtain ⟨W, e, g⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (a (o.mem_nhds d))
 obtain ⟨B, b, r, c⟩ := exists_mem_nhds_isClosed_subset e
 have m := compactOpenNhds_open (f := f) (K := K) (k.inter_right r) inter_subset_left o
            (fun _ h => g ⟨c h.2, h.1⟩)
 refine mem_prod_iff.mpr ⟨_, m, K∩B, inter_mem_nhdsWithin _ b, fun z p => ?_⟩
 exact q (p.1 p.2)

lemma compactOpenNhds_frequent {A B : (X→Y)→Prop}
    (a : ∃ᶠg in compactOpenNhds K f, A g)
    (b : ∀g, A g→∃ᶠh in compactOpenNhds K g, B h) :
    ∃ᶠh in compactOpenNhds K f, B h := by
 intro e
 obtain ⟨g, t, y⟩ := (a.and_eventually (compactOpenNhds_eventually_eventually e)).exists
 exact b g t y

lemma compactOpenNhds_pair [RegularSpace X] {x : X}
    (k : IsCompact K)(a : ContinuousWithinAt f K x){u : X×Y→Prop}
    (e : ∀ᶠz in 𝓝 (x, f x), u z) :
    ∀ᶠz in compactOpenNhds K f ×ˢ 𝓝[K] x, u (z.2, z.1 z.2) :=
 ((tendsto_snd.mono_right nhdsWithin_le_nhds).prodMk_nhds (compactOpen_tendsto_eval k a)).eventually
   e

lemma compactOpenNhds_uniform [RegularSpace X]
    (k : IsCompact K)(a : ContinuousOn f K){u : X×Y→Prop}
    (e : ∀x ∈ K, ∀ᶠz in 𝓝 (x, f x), u z) :
    ∀ᶠg in compactOpenNhds K f, ∀x ∈ K, u (x, g x) :=
 (OAI.Topology.Compactness.eventually_forall_of_prod_nhdsWithin k)
   (fun x t => compactOpenNhds_pair k (a x t) (e x t))

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open OAI.Geometry.Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y E : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {K L U : Set X}

structure SmoothCutoff (b : X→ℝ) : Prop where
 smoothAt : ∀x, SmoothAt b x
 range_subset : ∀x, b x ∈ Icc 0 1
 compactSupport : HasCompactSupport b

lemma exists_smoothCutoff (k : IsCompact K) {p : X→Prop} (e : ∀x ∈ K, ∀ᶠ y in 𝓝 x, p y) :
    ∃b : X→ℝ, SmoothCutoff b ∧ (∀ᶠx in 𝓝ˢ K, b x = 1) ∧ ∀x ∈ tsupport b, p x := by
 obtain ⟨V, m, o, d⟩ := mem_nhdsSet.mp (eventually_nhdsSet_iff_forall.mpr e)
 obtain ⟨W, w, q, c, l⟩ := exists_open_between_and_isCompact_closure k o d
 obtain ⟨U, u, a⟩ := (SmoothRetract.isEmbedding (X := X)).isInducing.isOpen_iff.mp w
 obtain ⟨b, h, j, _, g, r⟩ :=
   exists_cutoff (k.image (continuous_embed X)) u (image_subset_iff.2 (a.symm ▸ q))
 have s : tsupport (b∘embed) ⊆ W :=
   a ▸ ((tsupport_comp_subset_preimage _ (continuous_embed X)).trans (preimage_mono j))
 refine ⟨b∘embed, ⟨fun x => (SmoothAt.embed x).compWith (SmoothAt.of_contDiff h), fun x => r _,
    l.of_isClosed_subset (isClosed_tsupport _) (s.trans subset_closure)⟩,
    eventually_nhdsSet_iff_forall.mpr (fun x n => (continuous_embed X).continuousAt.eventually
       (eventually_nhdsSet_iff_forall.mp g _ ⟨x, n, rfl⟩)),
    fun x i => m (c (subset_closure (s i)))⟩

lemma exists_smooth_support (o : IsOpen U) :
    ∃b : X→ℝ, (∀x, SmoothAt b x) ∧ (∀x, b x ∈ Icc 0 1) ∧ support b = U := by
 obtain ⟨V, v, rfl⟩ := (SmoothRetract.isEmbedding (X := X)).isInducing.isOpen_iff.mp o
 obtain ⟨g, k, h, w⟩ := v.exists_contDiff_support_eq (n:=⊤)
 exact ⟨g∘embed, fun x => (SmoothAt.embed x).compWith (SmoothAt.of_contDiff h), fun _ => w (mem_range_self _), by rw[←k];rfl⟩

def blend (b : X→ℝ) (f g : X→E) (x : X) := f x + b x • (g x-f x)

variable {b : X→ℝ} {f g : X→E} {x : X}

omit [SmoothRetract X] [FiniteDimensional ℝ E] in
lemma blend_off (g : X→E) (f : X→E) (h : x ∉ tsupport b) :
    blend b f g=ᶠ[𝓝 x] f := by
 filter_upwards[(isClosed_tsupport _).compl_mem_nhds h] with _ e
 simp [blend, image_eq_zero_of_notMem_tsupport e]

lemma SmoothCutoff.blend_off_smoothAt (h : SmoothCutoff b) (a : SmoothAt f x) (g : X→E)
    (d : x ∈ tsupport b→SmoothAt g x) :
    SmoothAt (blend b f g) x := by
 by_cases j : x ∈ tsupport b
 · have := d j; have := h.smoothAt x; unfold blend; fun_prop
 exact a.congr (blend_off g f j)

omit [FiniteDimensional ℝ E] in
lemma blend_mem (h : SmoothCutoff b) {P : Set E} (v : Convex ℝ P)
    (d : f x ∈ P)(u : x ∈ tsupport b→g x ∈ P) :
    blend b f g x ∈ P := by
 by_cases j : x ∈ tsupport b
 · exact v.add_smul_mem d (by simpa using u j) (h.range_subset _)
 rw [(blend_off g f j).eq_of_nhds];exact d

lemma smooth_selection (k : IsCompact K)
    {P : X→ Set E}
    (c : ∀x ∈ K, Convex ℝ (P x))
    (a : ∀x ∈ K, ∃f, SmoothAt f x ∧ ∀ᶠy in 𝓝[K] x, f y ∈ P y) :
    ∃f, (∀x, SmoothAt f x) ∧ ∀x ∈ K, f x ∈ P x := by

 choose g b d i j using show ∀x : K, ∃g : X→E, ∃b : X→ℝ,
    SmoothCutoff b ∧ {y|b y=1}∈𝓝 x.val ∧ ∀y∈tsupport b,SmoothAt g y ∧ (y∈K→g y∈P y) from fun ⟨x,n⟩=>by
      obtain ⟨g, q, t⟩ := a x n
      obtain ⟨b, s, r, h⟩ := exists_smoothCutoff (isCompact_singleton (x := x)) (by
          rintro _ rfl; exact q.eventually.and (eventually_nhdsWithin_iff.mp t))
      rw[nhdsSet_singleton] at r;exact ⟨g, b, s, r, h⟩
 suffices q : ∀A : Finset K, ∃f, (∀x, SmoothAt f x) ∧ ∀x ∈ K, ∀z ∈ A, b z x = 1→f x ∈ P x by
    obtain ⟨A,h⟩:=k.elim_nhds_subcover' (fun x n=>{y|b ⟨x,n⟩ y=1}) (fun x n=>i ⟨x,n⟩)
    obtain ⟨f, s, t⟩ := q A
    exact ⟨f, s, fun x n => by obtain ⟨z, e, r⟩ := mem_iUnion₂.mp (h n); exact t x n z e r⟩
 intro A
 classical induction A using Finset.induction with
 | empty=> exact ⟨fun _=>0,fun _=>SmoothAt.away _ _,by simp⟩
 | @insert y A _ H=>
    obtain ⟨f, s, r⟩ := H
    refine ⟨blend (b y) f (g y), fun x => (d y).blend_off_smoothAt (s x) _ (fun k => (j y _ k).1),
        ?_⟩
    rintro x m z h w
    rcases Finset.mem_insert.mp h with rfl|n
    · have t : x ∈ tsupport (b z) := subset_closure (show x ∈ support (b z) by simp [w])
      simpa [blend, w] using (j z _ t).2 m
    exact blend_mem (d y) (c x m) (r x m z n w) (fun k => (j y _ k).2 m)

lemma relative_smooth_selection (k : IsCompact K)
    {P : X→ Set E}
    (c : ∀x ∈ K, Convex ℝ (P x))
    (a : ∀x ∈ K, ∃f, SmoothAt f x ∧ ∀ᶠy in 𝓝[K] x, f y ∈ P y)
    (l : IsCompact L)
    (u : ∀x ∈ L, SmoothAt g x ∧ ∀ᶠy in 𝓝[K] x, g y ∈ P y) :
    ∃f, (∀x, SmoothAt f x) ∧ (∀x ∈ K, f x ∈ P x) ∧ f=ᶠ[𝓝ˢ L] g := by
 obtain ⟨f, s, j⟩ := smooth_selection k c a
 obtain ⟨b, p, q, r⟩ := exists_smoothCutoff l fun x n =>
    ((u x n).1.eventually.and (eventually_nhdsWithin_iff.mp (u x n).2))
 exact ⟨blend b f g, fun x => p.blend_off_smoothAt (s x) g (fun h => (r _ h).1),
    fun x i => blend_mem p (c x i) (j x i) (fun h => (r x h).2 i),
    q.mono fun _ e=>by simp[blend,e]⟩

variable {f g : X→Y}

lemma smooth_extension_of_local (k : IsCompact K)
    (a : ∀x ∈ K, ∃g, SmoothAt g x ∧ g =ᶠ[𝓝[K] x] f) :
    ∃g, (∀x ∈ K, SmoothAt g x) ∧ EqOn g f K := by
 rcases K.eq_empty_or_nonempty with rfl|⟨x,_⟩
 · exact ⟨f, by simp, fun _ _ => rfl⟩
 have : Nonempty Y := ⟨f x⟩
 obtain ⟨u, q, h⟩ :=
   smooth_selection k (P := fun y => {embed (f y)}) (fun _ _ => convex_singleton _) (by
    intro x m
    obtain ⟨g, r, d⟩ := a x m
    exact ⟨embed∘g, r.compWith (.embed _), d.mono fun _ e => congrArg embed e⟩)
 refine ⟨retract ∘ u, fun x m => (q x).compWith ((show u x = embed (f x) from h x m).symm ▸
       SmoothAt.retract (f x)), ?_⟩

 intro x m
 rw[comp_apply, show u x = embed (f x) from h x m, SmoothRetract.retract_embed]

lemma InjectiveImmersionOn.exists_leftInverseOn [Nonempty X] (a : InjectiveImmersionOn f K)
    (k : IsCompact K) :
    ∃g, (∀x ∈ K, SmoothAt g (f x)) ∧ LeftInvOn g f K := by
 obtain ⟨g, d, h⟩ :=
   smooth_extension_of_local (k.image_of_continuousOn a.cont) (f := invFunOn f K) (by
    rintro _ ⟨x, m, rfl⟩
    obtain ⟨g, r⟩ := (a.immersionAt x m).smoothLeftInverseAt
    refine ⟨g, r.smooth_inverse, eventually_nhdsWithin_iff.2 ?_⟩
    have q : ∀ᶠ z in 𝓝 (f x), ∀w ∈ K, f w = z→g (f w) = w :=
       (OAI.Topology.Compactness.eventually_forall_fiber k) a.cont fun v n e => (show v = x from a.inj n m e).symm ▸
         (eventually_nhdsWithin_of_eventually_nhds r.left)
    filter_upwards[q] with _ q
    rintro ⟨v, n, rfl⟩
    exact (q _ n rfl).trans (a.inj.leftInvOn_invFunOn n).symm)
 exact ⟨g, fun x m => d _ ⟨x, m, rfl⟩,
    fun x m => (h (x := f x) ⟨x, m, rfl⟩).trans (a.inj.leftInvOn_invFunOn m)⟩

lemma InjectiveImmersionOn.smoothLeftInverseAt [Nonempty X] (a : InjectiveImmersionOn f K)
    (k : IsCompact K) :
    ∃g, ∀x ∈ K, SmoothLeftInverseAt f g x := by
 obtain ⟨U, o, m, b⟩ := a.exists_open_extension k
 obtain ⟨L, l, h, u⟩ :=
   OAI.Topology.Compactness.exists_compact_nhdsSet k (p := fun x => x ∈ U)
     (fun _ p => o.mem_nhds (m p))
 obtain ⟨g, d, t⟩ := (b.mono (fun x => u x)).exists_leftInverseOn l
 exact ⟨g, fun x p => ⟨a.smoothAt x p, d _ (subset_of_mem_nhdsSet h p),
     mem_of_superset (mem_nhdsSet_iff_forall.mp h x p) (fun _ q => t q)⟩⟩

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {X Y Z E : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z]
   [SmoothRetract Z]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {K L : Set X} {f h : X→Y}

variable {S : Type*}

omit [SmoothRetract X] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma tendsto_of_uniform_dist {f : X→E}
    {g : S→X→E} {m : Filter S} (c : ContinuousOn f K)
    (e : ∀ε > 0, ∀ᶠz in m, ∀x ∈ K, dist (g z x) (f x) < ε) :
    Tendsto g m (compactOpenNhds K f) := by
 apply tendsto_compactOpenNhds
 intro x i
 apply Metric.tendsto_nhds.mpr
 intro ε p
 have a := half_pos p
 refine eventually_prod_iff.mpr
    ⟨_, e _ a, _, (c x i).eventually (Metric.eventually_nhds_iff_ball.mpr ⟨_, a, fun _ h => h⟩) |>.and self_mem_nhdsWithin, ?_⟩
 intro v b y d
 exact lt_of_le_of_lt (dist_triangle (g v y) (f y) (f x))
    ((add_lt_add (b y d.2) (d.1)).trans_le (le_of_eq (add_halves ε)))

lemma smooth_approx_euclidean (k : IsCompact K) (l : IsCompact L)
    {f h : X→E}(c : ContinuousOn f K)(d : ∀x ∈ L, SmoothAt h x)(t : EqOn h f (L∩K)) :
    ∃ᶠg in compactOpenNhds K f, (∀x, SmoothAt g x) ∧ g=ᶠ[𝓝ˢ L] h := by
 have w (ε : ℝ)(p : 0 < ε) := relative_smooth_selection (g := h) k (P := fun x => ball (f x) ε)
    (fun _ _ => convex_ball _ _)
    (fun x i => ⟨fun _ => f x, .away _ _, (c x i).eventually
       (eventually_nhds_iff_ball.mpr ⟨ε,p,fun _ a=>mem_ball.mpr ((dist_comm _ _).trans_lt a)⟩)⟩) l (by
       intro x j
       refine ⟨d _ j, ?_⟩
       by_cases i : x ∈ K
       · have e := ((d x j).cont.continuousWithinAt.dist (c x i)).eventually_lt
                     (continuousWithinAt_const (b := ε))
                     (by simpa only [t ⟨j, i⟩, dist_self] using p)
         exact e
       apply eventually_nhdsWithin_iff.mpr
       filter_upwards[k.isClosed.compl_mem_nhds i] with _ v r using (v r).elim)
 choose! g a b u using w
 have h : Tendsto g (𝓝[>] 0) (compactOpenNhds K f) := tendsto_of_uniform_dist c (by
    intro ε p
    filter_upwards[self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds p)] with δ y d
    exact fun x i => lt_trans (mem_ball.mp (b δ y x i)) d)
 apply h.frequently
 exact ((show ∀ᶠδ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).mono fun δ y => ⟨a δ y,
       u δ y⟩).frequently

omit [SmoothRetract Y] [SmoothRetract Z] in
lemma compactOpenNhds_comp
    (k : IsCompact K)
    (c : ContinuousOn f K)
    {p : Y→Z} (d : ∀ x ∈ K, ContinuousAt p (f x)) :
    Tendsto (fun f => p∘f) (compactOpenNhds K f) (compactOpenNhds K (p∘f)) :=
 tendsto_compactOpenNhds (fun x i => (d x i).tendsto.comp (compactOpen_tendsto_eval k (c x i)))

lemma compactOpenNhds_down [Nonempty Y]
    (k : IsCompact K)
    (a : ContinuousOn f K) :
    Tendsto (fun g => retract∘g) (compactOpenNhds K (embed∘f)) (compactOpenNhds K f) := by
 have z := compactOpenNhds_comp k ((continuous_embed Y).comp_continuousOn a)
    (p := retract (X := Y)) fun x _ => (eventually_continuousAt_retract (f x)).self_of_nhds
 rwa[show retract∘embed∘f = f from funext fun _ => SmoothRetract.retract_embed _] at z

/-- Approximate a map with prescribed germs along a closed set. -/
lemma smooth_approx_rel (k : IsCompact K) (l : IsCompact L)
    (c : ContinuousOn f K)(d : ∀x ∈ L, SmoothAt h x)(t : EqOn h f (L∩K)) :
    ∃ᶠg in compactOpenNhds K f, (∀x ∈ K, SmoothAt g x) ∧ g=ᶠ[𝓝ˢ L] h := by
 classical
 cases isEmpty_or_nonempty X
 · exact .of_forall (fun _ => ⟨fun x => isEmptyElim x, Eventually.of_forall fun x => isEmptyElim x⟩)
 have :=‹Nonempty X›.map f
 apply (compactOpenNhds_down k c).frequently
 have n := smooth_approx_euclidean k l ((continuous_embed Y).comp_continuousOn c)
    (h := embed∘h) (fun x m => (SmoothAt.embed _).comp (d x m)) (fun _ m => congrArg embed (t m))
 have e : ∀ᶠg in compactOpenNhds K (embed ∘ f), ∀x ∈ K, SmoothAt (retract (X := Y)) (g x) := by
   refine (OAI.Topology.Compactness.eventually_forall_of_prod_nhdsWithin k) fun x p => ?_
   exact (compactOpen_tendsto_eval k (((continuous_embed Y).continuousAt).comp_continuousWithinAt
         (c x p))).eventually
      (SmoothAt.retract (f x)).eventually
 refine (n.and_eventually e).mono ?_
 rintro g ⟨⟨h, z⟩, i⟩
 exact ⟨fun x m => (h x).compWith (i x m), z.mono fun _ v => (congrArg retract v).trans
     (SmoothRetract.retract_embed _)⟩

lemma smooth_approx (k : IsCompact K) (a : ContinuousOn f K) :
    ∃ᶠg in compactOpenNhds K f, ∀x ∈ K, SmoothAt g x :=
 (smooth_approx_rel k isCompact_empty a (h := f) (by simp) (by simp [EqOn])).mono fun _ p => p.1

def interpolate (e : ℝ) (u v : Y) : Y := retract (h := ⟨u⟩) (embed u+ e • (embed v-embed u))

@[simp] lemma interpolate_zero (u v : Y) : interpolate 0 u v = u := by simp[interpolate]

@[simp] lemma interpolate_one (u v : Y) : interpolate 1 u v = v := by simp[interpolate]

@[simp] lemma interpolate_self (u : Y) (t : ℝ) : interpolate t u u = u := by simp[interpolate]

def interpolationMap (z : (ℝ×Y)×Y) := interpolate z.1.1 z.1.2 z.2

lemma interpolate_smoothAt (y : Y) (t : ℝ) : SmoothAt interpolationMap ((t, y), y) := by
 have : Nonempty Y := ⟨y⟩
 show SmoothAt ((retract (X := Y)) ∘fun z : (ℝ×Y)×Y => embed z.1.2 +
     z.1.1 • (embed z.2-embed z.1.2)) _
 refine SmoothAt.compWith (by fun_prop) ?_
 simpa using SmoothAt.retract y

def interpolateMaps (f g : X→Y) (z : ℝ×X) := interpolate z.1 (f z.2) (g z.2)

/-- Interpolation gives a homotopy between nearby maps. -/
lemma eventually_interpolate_mem {I : Set ℝ} {U : Set Y}
    (i : IsCompact I)(k : IsCompact K)
    (c : ContinuousOn f K)(o : IsOpen U)(d : MapsTo f K U) :
    ∀ᶠg in compactOpenNhds K f, ∀t ∈ I, ∀x ∈ K,
        SmoothAt interpolationMap ((t, f x), g x) ∧ interpolate t (f x) (g x) ∈ U := by
 have r :=
   OAI.Topology.Compactness.eventually_forall_of_prod_nhdsWithin (i.prod k)
     (m := compactOpenNhds K f)
    (p := fun g z => SmoothAt interpolationMap ((z.1, f z.2), g z.2) ∧ interpolate z.1 (f z.2) (g z.2) ∈ U)
 refine (r ?_).mono fun g h t e x j => h (t, x) ⟨e, j⟩
 rintro ⟨t, x⟩ p
 rw[nhdsWithin_prod_eq]
 have T : Tendsto (fun z : (X→Y) × (ℝ×X) => ((z.2.1, f z.2.2), z.1 z.2.2))
    (compactOpenNhds K f ×ˢ 𝓝[I] t ×ˢ 𝓝[K] x) (𝓝 ((t, f x), f x)) :=
   ((tendsto_fst.comp tendsto_snd |>.mono_right nhdsWithin_le_nhds).prodMk_nhds
     ((c x p.2).tendsto.comp (tendsto_snd.comp tendsto_snd))).prodMk_nhds
      ((compactOpen_tendsto_eval k (c x p.2)).comp (tendsto_fst.prodMk (tendsto_snd.comp tendsto_snd)))
 exact T.eventually ((interpolate_smoothAt _ _).eventually.and
    ((interpolate_smoothAt _ _).cont.eventually (o.eventually_mem (by rw[interpolationMap,interpolate_self];exact d p.2))))

/-- The corresponding continuous homotopy statement. -/
lemma eventually_interpolate_mapsTo {I : Set ℝ} {U : Set Y}
    (i : IsCompact I)(k : IsCompact K)
    (c : ContinuousOn f K)(o : IsOpen U)(d : MapsTo f K U) :
    ∀ᶠg in compactOpenNhds K f, ContinuousOn g K→
        ContinuousOn (interpolateMaps f g) (I×ˢK) ∧ MapsTo (interpolateMaps f g) (I×ˢK) U := by
 filter_upwards[eventually_interpolate_mem i k c o d] with g a b
 refine ⟨?_, fun _ m => (a _ m.1 _ m.2).2⟩
 have h : ContinuousOn (fun z : ℝ×X => ((z.1, f z.2), g z.2)) (I×ˢK) := by
    fun_prop (disch := intro x p;exact p.2)
 exact fun x m =>
    ((a _ m.1 _ m.2).1.cont.comp_continuousWithinAt (f := fun z : ℝ×X => ((z.1, f z.2), g z.2)) (h x m))

omit [TopologicalSpace X] [SmoothRetract X]
@[simp] lemma interpolateMaps_zero (g : X→Y) (x : X) : interpolateMaps f g (0, x) = f x := by
  simp[interpolateMaps]

@[simp] lemma interpolateMaps_one (g : X→Y) (x : X) : interpolateMaps f g (1, x) = g x := by
  simp[interpolateMaps]

lemma interpolateMaps_eq {g : X→Y} {x : X} (d : f x = g x) (t : ℝ) :
    interpolateMaps f g (t, x) = f x := by
  simp[interpolateMaps, d]

end

end OAI.Geometry.DifferentialTopology

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {E F : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem SmoothAt.hasFDerivAt {f : E → F} {x : E} (h : SmoothAt f x) :
    HasFDerivAt f (DifferentialTopology.ambientDeriv f x) x := by
 rw [ambientDeriv_low]
 exact (h.contDiffAt.differentiableAt (by simp)).hasFDerivAt

open Interval

theorem contDiff_intervalIntegral {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {f : ℝ × E → F} (h : ∀ z, SmoothAt f z)
   (n : ℕ) : ContDiff ℝ n fun x => ∫ t in (0 : ℝ)..1, f (t, x) := by
 suffices step : ∃ g : ℝ × E → E →L[ℝ] F, (∀ z, SmoothAt g z) ∧
     ∀ x, HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, f (t, y)) (∫ t in (0 : ℝ)..1, g (t, x)) x by
   obtain ⟨g, b, d⟩ := step
   cases n with
   | zero => exact_mod_cast (contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x => (d x).continuousAt))
   | succ n =>
     rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
     exact ⟨_, contDiff_intervalIntegral (f := g) b n, d⟩
 let g : ℝ × E → E →L[ℝ] F := fun z => ambientDeriv (fun x => f (z.1, x)) z.2
 have b : ∀ z, SmoothAt g z := fun z => (h z).d_right_smoothAt
 have C := continuous_iff_continuousAt.mpr fun z => (b z).cont
 refine ⟨g, b, fun x => ?_⟩
 obtain ⟨B, e⟩ :=
   ((show IsCompact [[(0 : ℝ), 1]] from isCompact_uIcc).prod
       (isCompact_closedBall x 1)).exists_bound_of_continuousOn C.continuousOn

 have D (x : E) : Continuous (fun t => f (t, x)) :=
   continuous_iff_continuousAt.mpr fun t => (h (t, x)).left.cont
 refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
   (F := fun x t => f (t, x)) (F' := fun x t => g (t, x)) (bound := fun _ => B)
   (closedBall_mem_nhds x zero_lt_one)
   (Eventually.of_forall fun y => (D y).aestronglyMeasurable)
   ((D x).intervalIntegrable _ _)
   (by exact (show Continuous (fun t => g (t, x)) by fun_prop).aestronglyMeasurable)
   (Eventually.of_forall fun t d y m => e _ ⟨uIoc_subset_uIcc d, m⟩)
   intervalIntegrable_const
   (Eventually.of_forall fun t _ y _ => (h (t, y)).right.hasFDerivAt)
termination_by n

theorem hadamard_global {f : E → F} (h : ∀ z, SmoothAt f z) :
 ∃ g : E → E →L[ℝ] F, (∀ z, SmoothAt g z) ∧ g 0 = ambientDeriv f 0 ∧ ∀ z, f z = f 0 + g z z := by
 let d : ℝ × E → E →L[ℝ] F := fun p => ambientDeriv f (p.1 • p.2)
 have b (p) : SmoothAt d p :=
   (show SmoothAt (fun p : ℝ × E => p.1 • p.2) p by fun_prop).compWith (h _).ambientDeriv
 let g : E → E →L[ℝ] F := fun z => ∫ t in (0 : ℝ)..1, d (t, z)
 refine ⟨g, fun _ => .of_contDiff (contDiff_infty.mpr
       (contDiff_intervalIntegral b)), by simp [g, d], fun z => ?_⟩
 let w := ContinuousLinearMap.apply ℝ F z
 have i : Continuous (fun t => d (t, z)) :=
   continuous_iff_continuousAt.mpr fun t => (b (t, z)).left.cont
 have k (t) : HasDerivAt (fun t : ℝ => f (t • z)) (w (d (t, z))) t := by
   have a : HasDerivAt (fun t : ℝ => t • z) z t := by simpa using (hasDerivAt_id t).smul_const z
   exact (h _).hasFDerivAt.comp_hasDerivAt t a
 have y := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
   (fun t _ => k t) ((w.continuous.comp i).intervalIntegrable _ _)
 rw [w.intervalIntegral_comp_comm (i.intervalIntegrable _ _)] at y
 rw [show g z z = f z - f 0 from ?_]
 · abel
 · simpa +unfoldPartialApp [g, w] using y

theorem SmoothAt.exists_global {f : E → F} {x : E} (a : SmoothAt f x) :
    ∃ g, (∀ y, SmoothAt g y) ∧ g =ᶠ[𝓝 x] f := by
 obtain ⟨b, r, h, k⟩ := exists_smoothCutoff (K := {x}) isCompact_singleton (p := SmoothAt f)
    (by simpa using a.eventually)
 refine ⟨fun y => b y • f y, fun y => ?_, ?_⟩
 · by_cases d : y ∈ tsupport b
   · have w := k y d
     have z := r.smoothAt y
     fun_prop
   · exact (SmoothAt.away y (0 : F)).congr ((notMem_tsupport_iff_eventuallyEq.mp d).mono
        (by intro z hz; simp [show b z = 0 from hz]))
 · simp only [nhdsSet_singleton] at h
   exact h.mono (fun y d => by simp [d])

theorem SmoothAt.hadamard {f : E → F} (a : SmoothAt f 0) :
    ∃ g : E → E →L[ℝ] F, SmoothAt g 0 ∧ g 0 = DifferentialTopology.ambientDeriv f 0 ∧
      f =ᶠ[𝓝 0] fun x => f 0 + g x x := by
 obtain ⟨h, u, w⟩ := a.exists_global
 obtain ⟨g, b, d, k⟩ := hadamard_global u
 refine ⟨g, b 0, d.trans (ambientDeriv_congr w), w.symm.trans (EventuallyEq.of_eq
       (funext fun x => ?_))⟩
 exact (k x).trans (by rw [w.eq_of_nhds])

end

end OAI.Geometry.DifferentialTopology

/-! Reduce to a constant quadratic form near a nondegenerate critical point. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open Manifold.LocalDiffeomorphism

noncomputable section

variable {E : Type}
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

@[reducible] private def instTopologyOfNormedGroup (G : Type)[NormedAddCommGroup G] :
    TopologicalSpace G :=
  inferInstance
attribute [local instance high] instTopologyOfNormedGroup

@[reducible] private def instAddCommMonoidOfNormedGroup (G : Type)[NormedAddCommGroup G] :
    AddCommMonoid G :=
  inferInstance
attribute [local instance high] instAddCommMonoidOfNormedGroup
@[reducible] private def instModuleOfNormedSpace (G : Type)[NormedAddCommGroup G][NormedSpace ℝ G] :
    Module ℝ G :=
  inferInstance
attribute [local instance high] instModuleOfNormedSpace

abbrev BilinearForm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
 E →L[ℝ] E →L[ℝ] ℝ

variable {f : E → ℝ}

lemma SmoothAt.hadamard_quadratic (a : SmoothAt f 0) (d : DifferentialTopology.ambientDeriv f 0 = 0) :
 ∃ B : E → BilinearForm E, SmoothAt B 0 ∧
   B 0 = (2 : ℝ)⁻¹ • DifferentialTopology.ambientDeriv (DifferentialTopology.ambientDeriv f) 0 ∧ (∀ u v : E, B 0 u v = B 0 v u) ∧
     f =ᶠ[𝓝 0] fun z => f 0 + B z z z := by
 obtain ⟨g, b, b₀, t⟩ := a.hadamard
 obtain ⟨B, c, _, r⟩ := b.hadamard
 have t' : f =ᶠ[𝓝 0] fun z => f 0 + B z z z := by
    filter_upwards [t, r] with z k p
    rw [ show f z = f 0 + g z z from k, p]
    simp [b₀, d]
 have dc (u v : E) : DifferentialTopology.ambientDeriv (DifferentialTopology.ambientDeriv f) 0 u v = B 0 u v + B 0 v u := by
    have m :
     (fun x => DifferentialTopology.ambientDeriv f x v) =ᶠ[𝓝 0]
         fun x => B x x v + (B x v + DifferentialTopology.ambientDeriv B x v x) x := by
        filter_upwards [eventually_eventuallyEq_nhds.mpr t', c.eventually] with x e s
        rw [ambientDeriv_congr e]
        simp [ambientDerivProc, tangentProj_euclidean]
    have i := DFunLike.congr_fun (ambientDeriv_congr m) u
    have := a.ambientDeriv
    have := c.ambientDeriv
    simpa [ambientDerivProc, tangentProj_split, tangentProj_euclidean] using i
 let H : BilinearForm E := (2 : ℝ)⁻¹ • DifferentialTopology.ambientDeriv (DifferentialTopology.ambientDeriv f) 0
 refine ⟨fun x => B x + (H - B 0),by fun_prop,by dsimp; abel,?_,t'.trans (EventuallyEq.of_eq
     (funext fun x => ?_))⟩
 · intro u v
   simp [H, dc]
   ring
 · simp [H, dc]
   ring

variable (H : BilinearForm E)

def varyForm (T : E →L[ℝ] E) : BilinearForm E :=
 H + H ∘L T + (4 : ℝ)⁻¹ •
  (((ContinuousLinearMap.compL ℝ E E ℝ).flip T) ∘L H ∘L T)

omit [FiniteDimensional ℝ E] in
lemma varyForm₀ : varyForm H 0 = H := by simp [varyForm]

omit [FiniteDimensional ℝ E] in
lemma varyForm_diag (s : ∀ u v, H u v = H v u) (T : E →L[ℝ] E) (x : E) :
    varyForm H T x x = H (x + (2 : ℝ)⁻¹ • T x) (x + (2 : ℝ)⁻¹ • T x) := by
 simp [varyForm]
 rw [s x (T x)]
 ring

lemma varyForm_smoothAt : SmoothAt (varyForm H) 0 := by unfold varyForm; fun_prop

lemma varyForm_diff (U : E →L[ℝ] E) : ambientDeriv (varyForm H) 0 U = H ∘L U := by
 unfold varyForm
 simp [ambientDerivProc, tangentProj_euclidean]

lemma varyForm_regularAt (i : H.IsInvertible) : DifferentialTopology.RegularAt (varyForm H) 0 := by
 refine ⟨⟨varyForm_smoothAt H, ?_⟩, ?_⟩
 · intro v _ d
   ext x
   apply i.injective
   rw [varyForm_diff] at d
   exact (DFunLike.congr_fun d x).trans (by simp)
 · exact SurjectiveDeriv.iff_surjective.mpr (fun U => ⟨H.inverse ∘L U,
       (varyForm_diff H _).trans (ContinuousLinearMap.ext fun x => i.self_apply_inverse _)⟩)

lemma varyForm_change {B : E → BilinearForm E} (a : SmoothAt B 0) (j : B 0 = H)
   (s : ∀ u v, H u v = H v u) (i : H.IsInvertible) :
 ∃ p : E → E, DifferentialTopology.RegularAt p 0 ∧ p 0 = 0 ∧ ∀ᶠ x in 𝓝 (0 : E), B x x x =
   H (p x) (p x) := by
 obtain ⟨u, m⟩ := (varyForm_regularAt H i).smoothInverseAt
 have e : B 0 = varyForm H 0 := j.trans (varyForm₀ H).symm
 let t := u ∘ B
 have b : SmoothAt t 0 := a.compWith (e.symm ▸ m.smooth_inverse)
 have n : t 0 = 0 := (congrArg u e).trans m.left_apply

 let p : E → E := fun x => x + (2 : ℝ)⁻¹ • t x x
 refine ⟨p, .of_invertible (by unfold p; fun_prop) ?_, by simp [p], ?_⟩
 · have d : ambientDeriv p 0 = (1 : E →L[ℝ] E) := by
     ext x
     simp [p, ambientDerivProc, n, tangentProj_euclidean]
   rw [d]
   exact invertible_one E
 · filter_upwards [a.cont.eventually (e.symm ▸ m.right)] with x k
   rw [← show varyForm H (t x) = B x from k]
   exact varyForm_diag H s _ x

lemma SmoothAt.morse_lemma (a : SmoothAt f 0) (d : DifferentialTopology.ambientDeriv f 0 = 0)
    (b : DifferentialTopology.RegularAt (DifferentialTopology.ambientDeriv f) 0) :
 ∃ (H : BilinearForm E) (p : E → E), H.IsInvertible ∧ (∀ u v, H u v = H v u) ∧
   DifferentialTopology.RegularAt p 0 ∧ p 0 = 0 ∧ f =ᶠ[𝓝 (0 : E)] fun x => f 0 + H (p x) (p x) := by
 obtain ⟨B, s, e, y, h⟩ := a.hadamard_quadratic d
 have i : (B 0).IsInvertible := by
   rw [e]
   refine invertible_of_bijective
      ⟨(smul_right_injective (E →L[ℝ] ℝ) (show (2 : ℝ)⁻¹ ≠ 0 by norm_num)).comp b.invertible.injective, ?_⟩
   intro v
   obtain ⟨u, f⟩ := b.invertible.surjective ((2 : ℝ) • v)
   exact ⟨u, by rw [smul_apply, f]; simp⟩
 obtain ⟨p, c, m, g⟩ := varyForm_change (B 0) s rfl y i
 exact ⟨_, p, i, y, c, m, h.trans (g.mono fun x r => congrArg (f 0 + ·) r)⟩

end

end OAI.Geometry.DifferentialTopology
