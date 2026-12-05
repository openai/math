module

public import OAI.DifferentialTopology.SmoothApproximation

namespace OAI

@[expose] public section

/-! Homotopies on subsets by total functions. -/

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

abbrev timeInterval := Icc (0 : ℝ) 1
lemma zero_mem_timeInterval : (0 : ℝ) ∈ timeInterval := left_mem_Icc.2 zero_le_one
lemma one_mem_timeInterval : (1 : ℝ) ∈ timeInterval := right_mem_Icc.2 zero_le_one

variable {W X Y Z : Type*}
   [TopologicalSpace W][TopologicalSpace X][TopologicalSpace Y][TopologicalSpace Z]

structure RelativeHomotopy (a : ℝ×X → Y) (f g : X → Y) (K : Set X) (U : Set Y) (P : Set X) :
    Prop where
 continuousOn : ContinuousOn a (timeInterval ×ˢ K)
 mapsTo : MapsTo a (timeInterval ×ˢ K) U
 initial : EqOn (fun x => a (0, x)) f K
 final : EqOn (fun x => a (1, x)) g K
 fixedOn :∀ t ∈ timeInterval,∀ x ∈ K, x ∈ P → a (t, x) = f x

def HomotopicOn (f g : X → Y) (K : Set X) (U : Set Y) (P : Set X :=∅) : Prop :=
 ∃ a : ℝ×X → Y, RelativeHomotopy a f g K U P

variable {a b : ℝ×X → Y} {f g h : X → Y} {K L : Set X} {U V : Set Y} {P Q : Set X} {t : ℝ}

lemma RelativeHomotopy.eqOn_fixed (v : RelativeHomotopy a f g K U P) : EqOn f g (K ∩ P) :=
 fun _ m => (v.fixedOn _ one_mem_timeInterval _ m.1 m.2).symm.trans (v.final m.1)

lemma RelativeHomotopy.swap (v : RelativeHomotopy a f g K U P) : RelativeHomotopy
    (fun z => a (1-z.1, z.2)) g f K U P := by
 have k (t : ℝ) (m : t ∈ timeInterval) : 1-t ∈ timeInterval := ⟨sub_nonneg.2 m.2, sub_le_self _ m.1⟩
 have e := fun z (m : z ∈ timeInterval ×ˢ K) => show (1-z.1, z.2) ∈ timeInterval ×ˢ K from ⟨k _ m.1, m.2⟩
 exact ⟨v.continuousOn.comp (by fun_prop) e, v.mapsTo.comp e,
    fun _ m => by simp only [sub_zero]; exact v.final m,
    fun _ m => by simp only [sub_self]; exact v.initial m,
    fun _ m _ j p => (v.fixedOn _ (k _ m) _ j p).trans (v.eqOn_fixed ⟨j, p⟩)⟩

lemma HomotopicOn.refl (a : ContinuousOn f K) (b : MapsTo f K U) : HomotopicOn f f K U P :=
 ⟨f ∘ Prod.snd, a.comp continuousOn_snd (fun _ m => m.2), fun _ m => b m.2,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩

lemma HomotopicOn.swap (v : HomotopicOn f g K U P) : HomotopicOn g f K U P :=
 ⟨_, v.choose_spec.swap⟩

lemma _root_.OAI.DifferentialTopology.union_prod {I J : Set Z} {f : Z×X → Y}
    (a : ContinuousOn f (I ×ˢ K)) (b : ContinuousOn f (J ×ˢ K))
    (c : IsClosed I) (d : IsClosed J) : ContinuousOn f ((I ∪ J) ×ˢ K) := by
 have e {L : Set Z} (a : ContinuousOn f (L ×ˢ K)) (c : IsClosed L) (p : Z×X) (m : p.2 ∈ K) :
       ContinuousWithinAt f (L ×ˢ K) p := by
    by_cases u:p.1∈L
    · exact a p ⟨u, m⟩
    apply continuousWithinAt_of_notMem_closure; rw [closure_prod_eq, c.closure_eq]
    exact fun v => u v.1
 rintro p ⟨_, m⟩; rw[Set.union_prod]
 exact (e a c p m).union (e b d p m)

lemma HomotopicOn.trans (v : HomotopicOn f g K U P) (w : HomotopicOn g h K U P) :
    HomotopicOn f h K U P := by
 obtain ⟨a, A⟩ := v; obtain ⟨b, B⟩ := w
 let D := Icc (0 : ℝ) (1/2)
 let J := Icc (1/2 : ℝ) 1
 have e : timeInterval = D ∪ J := by exact (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
 let q (p : ℝ×X) := if p.1 ≤ 1/2 then a (p.1*2, p.2) else b (p.1*2-1, p.2)
 have i : MapsTo (fun p : ℝ×X => (p.1*2, p.2)) (D ×ˢ K) (timeInterval ×ˢ K) :=
   fun _ m => ⟨⟨by linarith[m.1.1], by linarith[m.1.2]⟩, m.2⟩
 have j : MapsTo (fun p : ℝ×X => (p.1*2-1, p.2)) (J ×ˢ K) (timeInterval ×ˢ K) :=
   fun _ m => ⟨⟨by linarith[m.1.1], by linarith[m.1.2]⟩, m.2⟩
 have c : EqOn q (fun p => a (p.1*2, p.2)) (D ×ˢ K) := fun p m => ite_eq_left m.1.2
 have d : EqOn q (fun p => b (p.1*2-1, p.2)) (J ×ˢ K) := by
    intro p m
    by_cases l : p.1 ≤ 1/2
    · simp only [q, l, ite_true, show p.1*2 = 1 by linarith[m.1.1], sub_self,
        A.final m.2, B.initial m.2]
    exact ite_eq_right l
 refine ⟨q,?_,?_,?_,?_,?_⟩
 · rw [e]
   exact union_prod ((A.continuousOn.comp (by fun_prop) i).congr c)
      ((B.continuousOn.comp (by fun_prop) j).congr d) isClosed_Icc isClosed_Icc
 · rintro p ⟨l, m⟩
   rw [e] at l
   rcases l with l|l
   · rw [c ⟨l, m⟩]; exact A.mapsTo (i ⟨l, m⟩)
   · rw [d ⟨l, m⟩]; exact B.mapsTo (j ⟨l, m⟩)
 · exact fun _ m => by simpa[q] using A.initial m
 · intro x m; norm_num[q]; exact B.final m
 intro l m x n y
 rw [e] at m
 rcases m with m|m
 · rw[c (show (l, x) ∈ _ from ⟨m, n⟩)]
   exact A.fixedOn _ (i (x := (l, x)) ⟨m, n⟩).1 _ n y
 rw[d (show (l, x) ∈ _ from ⟨m, n⟩)]
 exact (B.fixedOn _ (j (x := (l, x)) ⟨m, n⟩).1 _ n y).trans (A.eqOn_fixed ⟨n, y⟩).symm

lemma HomotopicOn.weaken (v : HomotopicOn f g K U P) (a : L ⊆ K) (b : U ⊆ V) (c : Q ⊆ P) :
    HomotopicOn f g L V Q :=
 let ⟨h, w⟩ := v
 ⟨h, w.continuousOn.mono (prod_mono Subset.rfl a),
    fun _ m => b (w.mapsTo ⟨m.1, a m.2⟩), w.initial.mono a, w.final.mono a, fun _ r _ m n => w.fixedOn _ r _ (a m) (c n)⟩

lemma HomotopicOn.forget (v : HomotopicOn f g K U P) : HomotopicOn f g K U :=
    v.weaken Subset.rfl Subset.rfl (empty_subset _)

lemma HomotopicOn.congrNear (v : HomotopicOn f g K U P)
    {f' g'} (c : EqOn f' f K) (d : EqOn g' g K) : HomotopicOn f' g' K U P :=
 let ⟨h, w⟩ := v
 ⟨h, w.continuousOn, w.mapsTo, w.initial.trans c.symm, w.final.trans d.symm, fun _ r _ m n => (w.fixedOn _ r _ m n).trans (c m).symm⟩

lemma HomotopicOn.criticalPoint (c : ContinuousOn f K) (m : MapsTo f K U) (e : EqOn f g K) :
    HomotopicOn f g K U P :=
 (HomotopicOn.refl c m).congrNear (fun _ _ => rfl) e.symm

lemma RelativeHomotopy.continuousOn_mapsTo (v : RelativeHomotopy a f g K U P) :
    ContinuousOn f K ∧ MapsTo f K U :=
 ⟨(v.continuousOn.comp (s := K) (f := fun x => ((0 : ℝ), x)) (by fun_prop)
    (fun _ m => ⟨zero_mem_timeInterval, m⟩)).congr v.initial.symm, fun _ m => v.initial m ▸ v.mapsTo ⟨zero_mem_timeInterval, m⟩⟩
lemma HomotopicOn.cont (v : HomotopicOn f g K U P) : ContinuousOn f K :=
    v.choose_spec.continuousOn_mapsTo.1

lemma HomotopicOn.maps (v : HomotopicOn f g K U P) : MapsTo f K U :=
    v.choose_spec.continuousOn_mapsTo.2
lemma HomotopicOn.eqOn_fixed (v : HomotopicOn f g K U P) : EqOn f g (K ∩ P) :=
    v.choose_spec.eqOn_fixed

lemma HomotopicOn.join (v : HomotopicOn f g K U P) {h : Y → Z} {S : Set Z}
    (c : ContinuousOn h U) (m : MapsTo h U S) :
    HomotopicOn (h ∘ f) (h ∘ g) K S P :=
 let ⟨_, a⟩ := v
 ⟨_, c.comp a.continuousOn a.mapsTo, m.comp a.mapsTo, fun _ p => congrArg h (a.initial p),
     fun _ p => congrArg h (a.final p), fun _ r _ p q => congrArg h (a.fixedOn _ r _ p q)⟩

lemma HomotopicOn.comp (v : HomotopicOn f g K U P) {h : Z → X} {S R : Set Z}
    (c : ContinuousOn h S) (m : MapsTo h S K) (p : MapsTo h R P) :
    HomotopicOn (f ∘ h) (g ∘ h) S U R := by
 obtain ⟨_, a⟩ := v
 let h': ℝ×Z → ℝ×X := fun d => (d.1, h d.2)
 have j : MapsTo h' (timeInterval ×ˢ S) (timeInterval ×ˢ K) := fun _ n => ⟨n.1, m n.2⟩
 exact ⟨_, a.continuousOn.comp (continuousOn_fst.prodMk (c.comp continuousOn_snd (fun _ n => n.2))) j,
    a.mapsTo.comp j, fun _ n => a.initial (m n), fun _ n => a.final (m n), fun _ r _ n z => a.fixedOn _ r _ (m n) (p z)⟩

lemma HomotopicOn.front {h : Z → X} {S : Set Z}
    (v : HomotopicOn f g K U) (c : ContinuousOn h S) (m : MapsTo h S K) :
    HomotopicOn (f ∘ h) (g ∘ h) S U := v.comp c m (fun _ n => n.elim)

lemma compactOpenNhds_mono (i : L ⊆ K) (e : EqOn f g L) :
    compactOpenNhds K f ≤ compactOpenNhds L g := by
 conv => rhs; unfold compactOpenNhds; rw[nhds_generateFrom]
 refine le_iInf₂ fun t m =>?_
 obtain ⟨d, C, c, V, w, o, rfl⟩ := m
 exact le_principal_iff.2 (compactOpenNhds_open w (c.trans i) o (fun _ n => e (c n) ▸ d n))

lemma compactOpenNhds_pull {L : Set Z} (v : Z → X) (c : ContinuousOn v L) (i : MapsTo v L K) :
   Tendsto (fun g => g ∘ v) (compactOpenNhds K f) (compactOpenNhds L (f ∘ v)) := by
 conv => rhs; unfold compactOpenNhds; rw[nhds_generateFrom]
 simp_rw[tendsto_iInf]
 rintro _ ⟨d, C, t, V, w, o, rfl⟩
 exact tendsto_principal.2 <| show ∀ᶠg in compactOpenNhds K f,MapsTo (g∘v) C V from
    (compactOpenNhds_open (f := f) (w.image_of_continuousOn (c.mono t)) (image_subset_iff.mpr (i.mono_left t)) o
      (image_subset_iff.mpr d)).mono fun _ y _ z => y (mem_image_of_mem _ z)

lemma compactOpenNhds_rel {X Y : Type} [TopologicalSpace X] [SmoothRetract X]
    [TopologicalSpace Y][SmoothRetract Y]
    {K : Set X} {U : Set Y} {f : X → Y}
    (k : IsCompact K) (c : ContinuousOn f K) (o : IsOpen U) (m : MapsTo f K U) :
    ∀ᶠg in compactOpenNhds K f,ContinuousOn g K→∀P,EqOn f g (K∩P)→HomotopicOn f g K U P:=by
 filter_upwards[eventually_interpolateMaps (I := timeInterval) isCompact_Icc k c o m] with g a w P q
 obtain ⟨v, h⟩ := a w
 refine ⟨_, v, h,?_,?_,?_⟩
 · intro; simp [interpolateMaps]
 · intro; simp [interpolateMaps]
 intro _ _ _ n t; unfold interpolateMaps; rw [←q ⟨n, t⟩, interpolatePoints_same]

end DifferentialTopology

end

end

end OAI

namespace ContinuousOn

export OAI.DifferentialTopology (union_prod)

end ContinuousOn
