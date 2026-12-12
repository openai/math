import OAI.Geometry.DifferentialTopology.LocalSmoothMaps
import OAI.Topology.LocalProperties

/-!
Develop homotopies on a subset with a prescribed fixed part and compare nearby maps in the
compact-open topology.
-/

/-! Homotopies on subsets by total functions. -/

namespace OAI.Geometry.DifferentialTopology

open Set Function Filter _root_.Topology TopologicalSpace Metric Module
open scoped ContDiff
open OAI.Geometry.Manifold.LocalDiffeomorphism

noncomputable section

abbrev timeInterval := Icc (0 : ℝ) 1

lemma zero_mem_timeInterval : (0 : ℝ) ∈ timeInterval := left_mem_Icc.2 zero_le_one

lemma one_mem_timeInterval : (1 : ℝ) ∈ timeInterval := right_mem_Icc.2 zero_le_one

variable {W X Y Z : Type*}
   [TopologicalSpace W][TopologicalSpace X][TopologicalSpace Y][TopologicalSpace Z]

structure RelativeHomotopy (a : ℝ×X→Y) (f g : X→Y) (K : Set X) (U : Set Y) (P : Set X) : Prop where
 cont : ContinuousOn a (timeInterval×ˢ K)
 maps : MapsTo a (timeInterval×ˢ K) U
 left : EqOn (fun x => a (0, x)) f K
 right : EqOn (fun x => a (1, x)) g K
 rel : ∀t ∈ timeInterval, ∀x ∈ K, x ∈ P→a (t, x) = f x

def HomotopicOn (f g : X→Y) (K : Set X) (U : Set Y) (P : Set X:=∅) : Prop :=
 ∃a : ℝ×X→Y, RelativeHomotopy a f g K U P

variable {a b : ℝ×X→Y} {f g h : X→Y} {K L : Set X} {U V : Set Y} {P Q : Set X} {t : ℝ}

lemma RelativeHomotopy.stay (v : RelativeHomotopy a f g K U P) : EqOn f g (K∩P) :=
 fun _ m => (v.rel _ one_mem_timeInterval _ m.1 m.2).symm.trans (v.right m.1)

lemma RelativeHomotopy.swap (v : RelativeHomotopy a f g K U P) :
    RelativeHomotopy (fun z => a (1-z.1, z.2)) g f K U P := by
 have k(t : ℝ)(m : t ∈ timeInterval) : 1-t ∈ timeInterval := ⟨sub_nonneg.2 m.2, sub_le_self _ m.1⟩
 have e :=
   fun z (m : z ∈ timeInterval×ˢ K) => show (1-z.1, z.2) ∈ timeInterval×ˢ K from ⟨k _ m.1, m.2⟩
 exact ⟨v.cont.comp (by fun_prop) e, v.maps.comp e,
    fun _ m=> by simp only [sub_zero];exact v.right m,
    fun _ m=>by simp only [sub_self]; exact v.left m,
    fun _ m _ j p => (v.rel _ (k _ m) _ j p).trans (v.stay ⟨j, p⟩)⟩

lemma HomotopicOn.refl (a : ContinuousOn f K) (b : MapsTo f K U) : HomotopicOn f f K U P :=
 ⟨f∘Prod.snd, a.comp continuousOn_snd (fun _ m => m.2), fun _ m => b m.2,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩

lemma HomotopicOn.swap (v : HomotopicOn f g K U P) : HomotopicOn g f K U P :=
 ⟨_, v.choose_spec.swap⟩

lemma HomotopicOn.trans (v : HomotopicOn f g K U P) (w : HomotopicOn g h K U P) :
    HomotopicOn f h K U P := by
 obtain ⟨a, A⟩ := v;obtain ⟨b, B⟩ := w
 let D := Icc (0 : ℝ) (1/2)
 let J := Icc (1/2 : ℝ) 1
 have e:timeInterval=D∪J:=by exact (Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)).symm
 let q(p : ℝ×X) := if p.1 ≤ 1/2 then a (p.1*2, p.2) else b (p.1*2-1, p.2)
 have i : MapsTo (fun p : ℝ×X => (p.1*2, p.2)) (D×ˢ K) (timeInterval×ˢ K) :=
   fun _ m => ⟨⟨by linarith[m.1.1], by linarith[m.1.2]⟩, m.2⟩
 have j : MapsTo (fun p : ℝ×X => (p.1*2-1, p.2)) (J×ˢ K) (timeInterval×ˢ K) :=
   fun _ m => ⟨⟨by linarith[m.1.1], by linarith[m.1.2]⟩, m.2⟩
 have c : EqOn q (fun p => a (p.1*2, p.2)) (D×ˢ K) := fun p m => ite_eq_left m.1.2
 have d : EqOn q (fun p => b (p.1*2-1, p.2)) (J×ˢ K) := by
    intro p m
    by_cases l : p.1 ≤ 1/2
    · simp only [q,l,ite_true,show p.1*2=1 by linarith[m.1.1],sub_self,
        A.right m.2, B.left m.2]
    exact ite_eq_right l
 refine ⟨q, ?_, ?_, ?_, ?_, ?_⟩
 · rw [e]
   exact (OAI.Topology.Continuity.continuousOn_union_prod ((A.cont.comp (by fun_prop) i).congr c))
      ((B.cont.comp (by fun_prop) j).congr d) isClosed_Icc isClosed_Icc
 · rintro p ⟨l, m⟩
   rw [e] at l
   rcases l with l|l
   · rw [c ⟨l, m⟩];exact A.maps (i ⟨l, m⟩)
   · rw [d ⟨l, m⟩];exact B.maps (j ⟨l, m⟩)
 · exact fun _ m=> by simpa[q] using A.left m
 · intro x m; norm_num[q];exact B.right m
 intro l m x n y
 rw [e] at m
 rcases m with m|m
 · rw[c (show (l, x) ∈ _ from ⟨m, n⟩)]
   exact A.rel _ (i (x := (l, x)) ⟨m, n⟩).1 _ n y
 rw[d (show (l, x) ∈ _ from ⟨m, n⟩)]
 exact (B.rel _ (j (x := (l, x)) ⟨m, n⟩).1 _ n y).trans (A.stay ⟨n, y⟩).symm

lemma HomotopicOn.weaken (v : HomotopicOn f g K U P) (a : L ⊆ K) (b : U ⊆ V) (c : Q ⊆ P) :
    HomotopicOn f g L V Q :=
 let ⟨h, w⟩ := v
 ⟨h, w.cont.mono (prod_mono Subset.rfl a),
    fun _ m => b (w.maps ⟨m.1, a m.2⟩), w.left.mono a, w.right.mono a, fun _ r _ m n => w.rel _ r _ (a m) (c n)⟩

lemma HomotopicOn.forget (v : HomotopicOn f g K U P) : HomotopicOn f g K U :=
  v.weaken Subset.rfl Subset.rfl (empty_subset _)

lemma HomotopicOn.congr (v : HomotopicOn f g K U P)
    {f' g'}(c : EqOn f' f K)(d : EqOn g' g K) : HomotopicOn f' g' K U P :=
 let ⟨h, w⟩ := v
 ⟨h, w.cont, w.maps, w.left.trans c.symm, w.right.trans d.symm,
     fun _ r _ m n => (w.rel _ r _ m n).trans (c m).symm⟩

lemma RelativeHomotopy.atF (v : RelativeHomotopy a f g K U P) : ContinuousOn f K ∧ MapsTo f K U :=
 ⟨(v.cont.comp (s := K) (f := fun x => ((0 : ℝ), x)) (by fun_prop)
    (fun _ m => ⟨zero_mem_timeInterval, m⟩)).congr v.left.symm, fun _ m => v.left m ▸ v.maps ⟨zero_mem_timeInterval, m⟩⟩

lemma HomotopicOn.cont (v : HomotopicOn f g K U P) : ContinuousOn f K := v.choose_spec.atF.1

lemma HomotopicOn.maps (v : HomotopicOn f g K U P) : MapsTo f K U := v.choose_spec.atF.2

lemma HomotopicOn.compWith (v : HomotopicOn f g K U P) {h : Y→Z} {S : Set Z} (c : ContinuousOn h U)
    (m : MapsTo h U S) :
    HomotopicOn (h∘f) (h∘g) K S P :=
 let ⟨_, a⟩ := v
 ⟨_, c.comp a.cont a.maps, m.comp a.maps, fun _ p => congrArg h (a.left p),
     fun _ p => congrArg h (a.right p), fun _ r _ p q => congrArg h (a.rel _ r _ p q)⟩

lemma HomotopicOn.comp (v : HomotopicOn f g K U P) {h : Z→X} {S R : Set Z}
    (c : ContinuousOn h S)(m : MapsTo h S K)(p : MapsTo h R P) :
    HomotopicOn (f∘h) (g∘h) S U R := by
 obtain ⟨_, a⟩ := v
 let h' : ℝ×Z→ℝ×X := fun d => (d.1, h d.2)
 have j : MapsTo h' (timeInterval×ˢ S) (timeInterval×ˢ K) := fun _ n => ⟨n.1, m n.2⟩
 exact ⟨_, a.cont.comp (continuousOn_fst.prodMk (c.comp continuousOn_snd (fun _ n => n.2))) j,
    a.maps.comp j, fun _ n => a.left (m n), fun _ n => a.right (m n), fun _ r _ n z => a.rel _ r _ (m n) (p z)⟩

lemma HomotopicOn.precomp {h : Z→X} {S : Set Z}
    (v : HomotopicOn f g K U)(c : ContinuousOn h S)(m : MapsTo h S K) :
    HomotopicOn (f∘h) (g∘h) S U := v.comp c m (fun _ n => n.elim)

lemma compactOpenNhds_mono (i : L ⊆ K) (e : EqOn f g L) :
    compactOpenNhds K f ≤ compactOpenNhds L g := by
 conv => rhs;unfold compactOpenNhds;rw[nhds_generateFrom]
 refine le_iInf₂ fun t m => ?_
 obtain ⟨d, C, c, V, w, o, rfl⟩ := m
 exact le_principal_iff.2 (compactOpenNhds_open w (c.trans i) o (fun _ n => e (c n) ▸ d n))

lemma tendsto_precomp {L : Set Z} (v : Z→X) (c : ContinuousOn v L) (i : MapsTo v L K) :
   Tendsto (fun g => g∘v) (compactOpenNhds K f) (compactOpenNhds L (f∘v)) := by
 conv => rhs;unfold compactOpenNhds;rw[nhds_generateFrom]
 simp_rw[tendsto_iInf]
 rintro _ ⟨d, C, t, V, w, o, rfl⟩
 exact tendsto_principal.2 <| show ∀ᶠg in compactOpenNhds K f,MapsTo (g∘v) C V from
    (compactOpenNhds_open (f := f) (w.image_of_continuousOn (c.mono t)) (image_subset_iff.mpr (i.mono_left t)) o
      (image_subset_iff.mpr d)).mono fun _ y _ z => y (mem_image_of_mem _ z)

lemma compactOpenNhds_rel {X Y : Type} [TopologicalSpace X] [SmoothRetract X]
    [TopologicalSpace Y][SmoothRetract Y]
    {K : Set X}{U : Set Y}{f : X→Y}
    (k : IsCompact K)(c : ContinuousOn f K)(o : IsOpen U)(m : MapsTo f K U) :
    ∀ᶠg in compactOpenNhds K f, ContinuousOn g K→∀P, EqOn f g (K∩P)→HomotopicOn f g K U P := by
 filter_upwards[eventually_interpolate_mapsTo (I := timeInterval) isCompact_Icc k c o m] with g a w
   P q
 obtain ⟨v, h⟩ := a w
 refine ⟨_, v, h, ?_, ?_, ?_⟩
 · intro; simp [interpolateMaps]
 · intro; simp [interpolateMaps]
 intro _ _ _ n t;unfold interpolateMaps; rw [←q ⟨n, t⟩, interpolate_self]

end

end OAI.Geometry.DifferentialTopology
