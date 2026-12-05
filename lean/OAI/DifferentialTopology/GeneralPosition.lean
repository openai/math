module

public import OAI.DifferentialTopology.DimensionBounds

/-! Relative perturbations into general position. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y S : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

/-- General position relative to a fixed set and a family of submanifolds. -/
structure GeneralPosition (f : X → Y) (K L : Set X) (A : Set (ParametrizedMap Y)) : Prop where
 smoothAt : ∀ x ∈ K, SmoothAt f x
 immersive : ∀ x ∈ K, x ∉ L → 2*localDim x ≤ localDim (f x) → ImmersionAt f x
 transversePairs : ∀ x ∈ K,∀ y ∈ K, x ∉ L → x ≠ y → localDim x+localDim y ≤ localDim (f x) → f x = f y → TransverseAt f f x y
 avoidsTriples : ∀ x ∈ K,∀ y ∈ K,∀ z ∈ K, x ∉ L → x ≠ y → x ≠ z → localDim x+localDim y+localDim z<2*localDim (f x) →
                      TransverseAt f f y z → f x ≠ f y
 transverseFamily : ∀ x ∈ K, x ∉ L →∀ p ∈ A,∀ z : p.source, SmoothAt p.map z →
                     localDim x+localDim z ≤ localDim (f x) → f x = p.map z → TransverseAt f p.map x z
 avoidsSharedValues : ∀ x ∈ K, x ∉ L →∀ p ∈ A,∀ y ∈ K, x ≠ y →∀ z : p.source, localDim x+localDim y+localDim z<2*localDim (f x) →
                     TransverseAt f p.map y z → f x ≠ f y

/-- First-order agreement on the prescribed set. -/
structure FixedFirstJet (f g : X → Y) (L : Set X) : Prop where
 smoothAt : ∀x∈L,SmoothAt f x
 eqOn : EqOn f g L
 sameDifferential : ∀x∈L, differential f x=differential g x

variable {f g h : X → Y} {K L : Set X} {A : Set (ParametrizedMap Y)}
lemma FixedFirstJet.trans (a : FixedFirstJet f g L) (b : FixedFirstJet g h L) : FixedFirstJet f h L :=
 ⟨a.smoothAt, a.eqOn.trans b.eqOn, fun x m => (a.sameDifferential x m).trans (b.sameDifferential x m)⟩

lemma fixedFirstJet_from (a:∀x∈L,SmoothAt g x)(d:f=ᶠ[𝓝ˢ L] g):FixedFirstJet f g L:=by
 have t(x:X)(m:x∈L):f=ᶠ[𝓝 x] g:=d.filter_mono (nhds_le_nhdsSet m)
 exact ⟨fun x m => (a x m).congrOfEqOnNhd (t x m), fun _ m => (t _ m).eq_of_nhds, fun x m => differential_congrNear (t x m)⟩

lemma FixedFirstJet.immersionAt
    (a:FixedFirstJet f g L){x:X}(m:x∈L)(j:ImmersionAt g x):ImmersionAt f x:=by
 refine ⟨a.smoothAt x m,?_⟩
 unfold InjectiveDifferential; rw [a.sameDifferential x m]; exact j.injectiveDifferential

variable {n:X→S→L[ℝ]Ambient Y}{b:X→ℝ}

@[reducible] def eventuallyPredicate {α : Type*} {l : Filter α} {p : α → Prop} (_h : Filter.Eventually p l) := p

lemma perturbedMap_generalPosition (a:A.Countable)(d:PerturbationFamily n)(f:X→Y)(t:support b=Lᶜ):
    ∀ᶠs in genericParameters S,∀K,(∀x∈K,RegularPerturbation f n b s x)→
               GeneralPosition (perturbedMap f n b s) K L A := by
 filter_upwards [genericParameters_immersionAt f d b, genericParameters_self f d b, genericParameters_triples f d b,
   (eventually_countable_ball a (p := fun s g _ => eventuallyPredicate ((genericParameters_transverseAt f d b g.map).and (genericParameters_triple_transverse f d b g.map)) s)).mpr
     (fun g _ => (genericParameters_transverseAt f d b g.map).and (genericParameters_triple_transverse f d b g.map))]
   with s i j k l K w
 have r {x : X} (v : x ∉ L) : b x ≠ 0 := by rwa [←mem_support, t]
 exact ⟨fun x m => (w x m).smooth_perturbedMap, fun x m v h => i x (w x m) h (r v),
   fun x m y d v e h z => j x y e (.inl (r v)) (w x m) (w y d) z h,
   fun x m y d z t v e q h => k x y z (w x m) (w y d) (w z t) h (r v) e q,
   fun x m v p q z u h e => (l p q).1 x _ (r v) (w x m) u e h,
   fun x m v p q y t e z h => (l p q).2 x _ _ (w x m) (w y t) h (r v) e⟩

lemma fixedFirstJet_perturbedMap
    (s:S)(c:∀x∈L,SmoothAt f x)(d:PerturbationFamily n)(a:∀x,SmoothAt b x)(r:support b=Lᶜ):
    FixedFirstJet (perturbedMap f n b s) f L := by
 have v(x:X)(m:x∈L):b x=0:=by simpa using show x∉support b by rwa [r,notMem_compl_iff]
 have p(x:X)(m:x∈L):RegularPerturbation f n b s x:=by
    have : Nonempty Y := ⟨f x⟩
    exact ⟨c _ m, d.smoothAt _, a _, by rw[ambientPerturbation_of_cutoff_zero _ _ _ (v _ m)]; exact SmoothAt.smooth_retract _,
                           by rw[ambientPerturbation_of_cutoff_zero _ _ _ (v _ m)]; exact surjectiveDifferential_retract _⟩
 exact ⟨fun x m => (p x m).smooth_perturbedMap, fun _ m => perturbedMap_of_cutoff_zero f n s (v _ m),
        fun x m => (p x m).differential_of_cutoff_zero (v _ m)⟩

def genericNearZero (S : Type) [NormedAddCommGroup S][NormedSpace ℝ S][FiniteDimensional ℝ S] :=
     𝓝 (0 : S) ⊓ genericParameters S
instance : (genericNearZero S).NeBot := genericParameters_compactOpenNhds _

lemma near_generalPosition (k : IsCompact K) (a : A.Countable) (c :∀ x ∈ K, SmoothAt f x)
    (d : PerturbationFamily n)
    (j:∀x,SmoothAt b x)(r:support b=Lᶜ):
    ∀ᶠs in genericNearZero S, GeneralPosition (perturbedMap f n b s) K L A:=by
 have m := k.eventually_uniform_on_compact (q := RegularPerturbation f n b)
    (fun x m => (regularPerturbation_zero (c _ m) (d.smoothAt _) (j _)).near)
 exact ((perturbedMap_generalPosition a d f r).filter_mono (inf_le_right (a := 𝓝 0)) |>.and
    (m.filter_mono inf_le_left)).mono (fun s t => t.1 _ t.2)

lemma generalPosition_position (k : IsCompact K) (l : IsCompact L) (a : A.Countable)
    (c:ContinuousOn f K)(w:∀x∈L,SmoothAt g x)(q:EqOn g f (L∩K)):
    ∃ᶠh in compactOpenNhds K f, FixedFirstJet h g L ∧ GeneralPosition h K L A:=by
 obtain ⟨S, _, _, _, n, d⟩ := exists_perturbationFamily X (Ambient Y)
 obtain ⟨b, j, _, r⟩ := trivialMeridian l.isClosed.isOpen_compl
 refine compactOpenNhds_frequent (frequently_smooth_with_prescribed_germ k l c w q) ?_
 rintro v ⟨t, e⟩
 have y := fixedFirstJet_from w e
 have h : Tendsto (perturbedMap v n b) (genericNearZero S) (compactOpenNhds K v) :=
   (perturbedMap_closeness t d (fun x _ => j x)).mono_left inf_le_left
 apply h.frequently
 exact (near_generalPosition k a t d j r).frequently.mono (fun s m =>
    ⟨(fixedFirstJet_perturbedMap s y.smoothAt d j r).trans y, m⟩)
lemma frequently_in_generalPosition (k : IsCompact K) (a : A.Countable) (c : ContinuousOn f K) :
   ∃ᶠh in compactOpenNhds K f, GeneralPosition h K ∅ A:=
 (generalPosition_position (g := f) k isCompact_empty a c (by simp) (fun _ _ => rfl)).mono
   (fun _ m => m.2)

lemma GeneralPosition.off {R : Set Y} {t : ℕ} (p : GeneralPosition f K L A)
    (c : HasParametrizedCover t R A)
    {x : X} (m : x ∈ K) (v : x ∉ L) (r : localDim x+t<localDim (f x)) : f x ∉ R := by
 intro i; obtain ⟨a, u, y, h, d, e⟩ := c _ i
 have b : localDim x+localDim y<localDim (f x) := by omega
 exact b.not_ge (p.transverseFamily x m v a u _ h b.le e.symm).size_le

lemma GeneralPosition.miss (p : GeneralPosition f K L A)
    {x y : X} (m : x ∈ K) (d : y ∈ K) (v : x ∉ L) (r : localDim x+localDim y<localDim (f x)) (e : f x = f y) :
    x = y := by_contra fun h => r.not_ge (p.transversePairs x m y d v h r.le e).size_le

variable {n m : ℕ}

lemma GeneralPosition.immersionAt (p : GeneralPosition f K L A) (w : FixedFirstJet f g L)
    (c:∀x∈L,ImmersionAt g x)(dx:HasDimension X n)(dy:HasDimension Y m)(r:2*n≤m):
    ∀ x ∈ K, ImmersionAt f x := by
 intro x i
 by_cases v:x∈L
 · exact w.immersionAt v (c x v)
 exact p.immersive x i v (by rw [dx, dy]; exact r)

lemma GeneralPosition.embeddingOn (p : GeneralPosition f K L A) (w : FixedFirstJet f g L)
    (c : EmbeddingOn g L) (dx : HasDimension X n) (dy : HasDimension Y m) (r : 2*n<m) :
    EmbeddingOn f K := by
 refine ⟨p.immersionAt w c.immersionAt dx dy r.le,?_⟩
 have b (x y : X) : localDim x+localDim y<localDim (f x) := by rw [dx, dx, dy]; omega
 intro x i y j h
 by_cases u:x∈L
 · by_cases v:y∈L
   · exact c.injOn u v (by rwa[←w.eqOn u,←w.eqOn v])
   exact (p.miss j i v (b y x) h.symm).symm
 exact p.miss i j u (b x y) h

lemma embeddingOn_position (k : IsCompact K) (l : IsCompact L)
    (c : ContinuousOn f K) (g0 : EmbeddingOn g L) (q : EqOn g f (L ∩ K))
    {t : ℕ} {R : Set Y} (h : CountablyParametrized t R) (dx : HasDimension X n) (dy : HasDimension Y m) (v : 2*n<m) (w : n+t<m) :
    ∃ᶠa in compactOpenNhds K f,
       EmbeddingOn a K ∧ FixedFirstJet a g L ∧ ∀ x ∈ K, x ∉ L → a x ∉ R := by
 obtain ⟨A, u, p⟩ := h
 exact (generalPosition_position k l u c g0.smoothAt q).mono fun _ z =>
    ⟨z.2.embeddingOn z.1 g0 dx dy v, z.1, fun x i j => z.2.off p i j (by rw[dx, dy]; exact w)⟩

end DifferentialTopology

end

end

end OAI
