module

public import OAI.DifferentialTopology.IsotopyExtension
public import OAI.DifferentialTopology.GeneralPosition

/-! Small ambient isotopies that put two maps in general position. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y Z S : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z]
 [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

def InGeneralPosition (e : Y → Y) (R : Set Y) (A B : Set (ParametrizedMap Y)) : Prop :=
 ∀ f ∈ A,∀ g ∈ B,∀ x : f.source,∀ z : g.source, SmoothAt f.map x → SmoothAt g.map z →
   f.map x ∈ R → localDim x+localDim z ≤ localDim (g.map z) →
   e (f.map x) = g.map z → TransverseAt (e ∘ f.map) g.map x z

variable {n:Y→S→L[ℝ] Ambient Y}{A B:Set (ParametrizedMap Y)}

lemma genericParameters_inGeneralPosition (d : PerturbationFamily n) (b : Y → ℝ)
    (A0 : A.Countable) (B0 : B.Countable) :
    ∀ᶠs in genericParameters S,(∀y,RegularPerturbation id n b s y)→InGeneralPosition (perturbedMap id n b s) (support b) A B:=by
 let c (f g : ParametrizedMap Y) := genericParameters_out id d b (fun r : f.source×g.source => f.map r.1)
                                               (fun r => g.map r.2)
 filter_upwards[(eventually_countable_ball (A0.prod B0) (p := fun t g _ =>
    eventuallyPredicate (c g.1 g.2) t)).mpr (fun z _ => c _ _)] with t a m
 intro f l g r x z u v i j k
 exact TransverseCoincidence.transverse (a (f, g) ⟨l, r⟩ (x, z) ((SmoothAt.fst _).thenComp u) ((SmoothAt.snd _).thenComp v) i
                      (m _) k (by rw [localDim_split]; rwa [←k] at j))

lemma eventually_admissible_perturbation {b : Y → ℝ} (d : PerturbationFamily n)
    (a :∀ x, SmoothAt b x) (k : HasCompactSupport b) :
   ∀ᶠs in 𝓝 (0:S),∀x,RegularPerturbation id n b s x:=by
 have y := k.isCompact.eventually_uniform_on_compact (q := RegularPerturbation id n b)
    (fun x _ => (regularPerturbation_zero (SmoothAt.id x) (d.smoothAt x) (a x)).near)
 filter_upwards[y] with s c x
 by_cases m : x ∈ tsupport b
 · exact c _ m
 have : Nonempty Y := ⟨x⟩
 have r : b x = 0 := by_contra fun e => m (subset_closure (mem_support.mpr e))
 refine ⟨SmoothAt.id _, d.smoothAt _, a _,?_,?_⟩
 · rw [ambientPerturbation_of_cutoff_zero _ _ _ r]; exact SmoothAt.smooth_retract _
 rw [ambientPerturbation_of_cutoff_zero _ _ _ r]; exact surjectiveDifferential_retract _

lemma perturbation_compactDeformation {b : Y → ℝ} (d : PerturbationFamily n)
    (a :∀ x, SmoothAt b x) (k : HasCompactSupport b) :
   CompactDeformation (perturbation id n b) 0 (tsupport b) where
 smoothAt x := (regularPerturbation_zero (SmoothAt.id x) (d.smoothAt x) (a x)).smoothAt
 initial := perturbation_zero _ _ _
 identityOutside _ _ m := perturbedMap_of_cutoff_zero _ _ _ (by_contra fun e => m (subset_closure (mem_support.mpr e)))
 compact := k.isCompact

lemma frequently_transverse_fixed_outside {R U : Set Y} (o : IsOpen R)
    (k : IsCompact (closure R)) (i : closure R ⊆ U)
    (c : A.Countable) (m : B.Countable) :
    ∃ᶠg in compactOpenNhds (univ:Set Y) id, ∃e:Y≃ₜY,⇑e=g ∧ IsAmbientIsotopyEnd e U ∧ FixedFirstJet ⇑e id Rᶜ ∧ InGeneralPosition ⇑e R A B:=by
 obtain ⟨S, _, _, _, n, d⟩ := exists_perturbationFamily Y (Ambient Y)
 obtain ⟨b, a, _, w⟩ := trivialMeridian o
 have j : tsupport b = closure R := congrArg closure w
 have t : Tendsto (perturbedMap id n b) (genericNearZero S) (compactOpenNhds univ id) :=
    (perturbedMap_closeness (fun x _ => SmoothAt.id _) d (fun x _ => a x)).mono_left inf_le_left
 rw [←j] at k i
 apply t.frequently; apply Filter.Eventually.frequently
 filter_upwards[(eventually_admissible_perturbation d a k).filter_mono inf_le_left,
          (genericParameters_inGeneralPosition d b c m).filter_mono inf_le_right,
          ((perturbation_compactDeformation d a k).ambientIsotopy i).filter_mono inf_le_left] with s y l q
 obtain ⟨e, r, v⟩ := q
 refine ⟨e, funext v, r,?_,?_⟩
 have e0 : (⇑e) = perturbedMap id n b s := funext v

 rw [e0]
 exact fixedFirstJet_perturbedMap s (fun x _ => SmoothAt.id _) d a (by simpa)
 rw [show (⇑e) = perturbedMap id n b s from funext v,←w]
 exact l y

variable {R K U : Set Y}

lemma InGeneralPosition.disjoint {L : Set Y} {m n d : ℕ} {g : Y → Y}
    (h : InGeneralPosition g R A B)
    (a : HasParametrizedCover m K A) (b : HasParametrizedCover n L B) (j : K ⊆ R)
    (r : m+n<d) (y : HasDimension Y d) : Disjoint (g '' K) L := by
 apply disjoint_left.mpr
 rintro _ ⟨t, i, rfl⟩ l
 obtain ⟨p, u, x, f, m', rfl⟩ := a _ i
 obtain ⟨q, v, w, c, n', e⟩ := b _ l
 have h' := (h _ u _ v _ _ f c (j i) (by rw [y]; omega) e.symm).size_le
 rw [y] at h'; omega

lemma frequently_transverse_isotopy (k : IsCompact K) (u : U ∈ 𝓝ˢ K)
    (a : A.Countable) (b : B.Countable) :
    ∃ᶠg in compactOpenNhds (univ:Set Y) id,∃e:Y≃ₜY,⇑e=g ∧ IsAmbientIsotopyEnd e U ∧ InGeneralPosition ⇑e K A B:=by
 obtain ⟨r, c, w, j⟩ := exists_smooth_cutoff k (p := fun x => x ∈ U) (mem_nhdsSet_iff_forall.1 u)
 have t : K ⊆ support r := fun x l => mem_support.2 (by rw[w.self_of_nhdsSet x l]; exact one_ne_zero)
 exact (frequently_transverse_fixed_outside (Continuous.isOpen_support (continuous_iff_continuousAt.mpr fun x => (c.smoothAt x).continuousAt)) c.compactSupport.isCompact j a b).mono fun _ g =>
    let ⟨e, m, h, _, v⟩ := g; ⟨e, m, h, fun f n d q x z p u y => v _ n _ q _ _ p u (t y)⟩

end DifferentialTopology

end

end

end OAI
