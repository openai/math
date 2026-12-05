module

public import OAI.DifferentialTopology.Handles.MorsePerturbation
public import OAI.DifferentialTopology.RadialCompression

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology.Handles

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

variable {x y : X} {f : X → ℝ} {s : ℝ}

lemma criticalPoint_of_min (a : ∀ y, f x ≤ f y) : CriticalPoint f x := by
 have : Nonempty X := ⟨x⟩
 apply IsLocalMin.fderiv_eq_zero (f := ambientMap f) (a := embed x)

 exact Eventually.of_forall fun u => by rw [ambientMap_embed, ambientMap_eq_comp]; exact a (retract u)

lemma MorsePresentation.bottom (a : MorsePresentation f) (m : ∀ y, f x ≤ f y) (l : f y ≤ f x) :
    y = x :=
 a.distinctCriticalValues (criticalPoint_of_min fun z => l.trans (m z)) (criticalPoint_of_min m) (l.antisymm (m y))

def RegularValue (f : X → ℝ) (s : ℝ) : Prop := ∀ x, f x = s → SurjectiveDifferential f x

lemma MorsePresentation.regular_near_punctured_value (a : MorsePresentation f) (s : ℝ) :
    ∀ᶠ r in 𝓝 s, r ≠ s → RegularValue f r := by
 let U := f '' {x | CriticalPoint f x} \ {s}
 have k : Uᶜ ∈ 𝓝 s :=
   ((a.finiteCriticalSet.image f).sdiff.isClosed).isOpen_compl.mem_nhds (by simp)
 exact (eventually_mem_nhds_iff.mpr k).mono fun t w n y e => regular (fun d =>
    (mem_of_mem_nhds w) ⟨⟨y, d, e⟩, n⟩)

lemma HasMorseChart.neg (h : HasMorseChart f x) : HasMorseChart (-f) x := by
 obtain ⟨p, q, g, b, e, j⟩ := h
 let u := ContinuousLinearEquiv.prodComm ℝ (euclidean q) (euclidean p)
 refine ⟨q, p, g ∘ u, (LocalDiffeoAt.lin u _).join (by simpa), by simpa,?_⟩
 filter_upwards [j.comp_tendsto (show Tendsto u (𝓝 0) (𝓝 0) by simpa using u.continuous.tendsto 0)] with z k
 change - f (g (u z)) = - f x + _
 simp [comp_apply, u] at k ⊢; linarith

lemma neg_criticalPoint (b : SmoothAt f x) : CriticalPoint (-f) x ↔ CriticalPoint f x := by
 unfold CriticalPoint
 rw [show differential (-f) x = -differential f x from ContinuousLinearMap.ext (differential_apply_neg b)]
 exact neg_eq_zero

lemma MorsePresentation.neg (a : MorsePresentation f) : MorsePresentation (-f) where
 smoothAt x := (a.smoothAt x).neg
 hasMorseChart _ k := (a.hasMorseChart ((neg_criticalPoint (a.smoothAt _)).mp k)).neg
 distinctCriticalValues _ u _ v e :=
    a.distinctCriticalValues ((neg_criticalPoint (a.smoothAt _)).mp u) ((neg_criticalPoint (a.smoothAt _)).mp v)
      (neg_injective e)
 finiteCriticalSet := a.finiteCriticalSet.subset fun x k => (neg_criticalPoint (a.smoothAt x)).mp k

lemma neg_regularValue (a : MorsePresentation f) (m : RegularValue (-f) (-s)) : RegularValue f s :=
    fun x e => regular fun k => (m x (congrArg Neg.neg e)).not_critical_of_submersion ((neg_criticalPoint (a.smoothAt x)).mpr k)

lemma MorsePresentation.relabel {Y : Type} [TopologicalSpace Y] [SmoothRetract Y] {i : Y ≃ₜ X}
   (a : MorsePresentation f) (r : IsDiffeomorphism ⇑i) : MorsePresentation (f ∘ i) := by
 have d (x : Y) (h : CriticalPoint (f ∘ i) x) : CriticalPoint f (i x) := by
    have z := CriticalPoint.precompose (r.symm.smoothAt (i x))
       ((r.smoothAt _).thenComp (a.smoothAt _))
       (show CriticalPoint (f ∘ i) (i.symm (i x)) by rwa [i.symm_apply_apply])
    rwa [show (f ∘ i) ∘ i.symm = f by ext; simp] at z
 refine ⟨fun x => (r.smoothAt x).thenComp (a.smoothAt _),
    fun x h => ?_, fun x h y k e => i.injective (a.distinctCriticalValues (d _ h) (d _ k) e),
    (a.finiteCriticalSet.preimage i.injective.injOn).subset fun y h => d y h⟩
 rw [← i.symm_apply_apply x]
 exact (a.hasMorseChart (d _ h)).of_localDiffeoAt (r.symm.localDiffeoAt _) (.of_eq (by ext; simp))

theorem exists_morse_maximum [CompactSpace X] (p : IsPreconnected (univ : Set X)) (x : X) :
    ∃ f, MorsePresentation f ∧ ∀ y, f y ≤ f x := by
 obtain ⟨f, a⟩ := morsePresentation X
 obtain ⟨z,-, m⟩ := isCompact_univ.exists_isMaxOn ⟨x, mem_univ _⟩ a.cont.continuousOn
 obtain ⟨i, b, d⟩ := isAmbientIsotopyEnd_point p (show univ ∈ _ from univ_mem) (mem_univ x) (mem_univ z)
 exact ⟨_, a.relabel b.diffeo, fun y => (by simpa [d] using m (mem_univ (i y)))⟩

lemma local_form_at_minimum {n : ℕ} (h : localDim x = n) (a : MorsePresentation f)
    (m : ∀ y, f x ≤ f y) :
    ∃ g : euclidean n → X, LocalDiffeoAt g 0 ∧ g 0 = x ∧
                       f ∘ g =ᶠ[𝓝 0] fun z => f x + ‖z‖^2 := by
 obtain ⟨p, q, g, b, d, e⟩ := a.hasMorseChart (criticalPoint_of_min m)
 have k (v : euclidean p) : v = 0 := by
   have t : Tendsto (fun r : ℝ => (r • v, (0 : euclidean q))) (𝓝 0) (𝓝 0) := by
     have c : Continuous (fun r : ℝ => (r • v, (0 : euclidean q))) := by fun_prop
     simpa only [zero_smul, Prod.mk_zero_zero] using c.tendsto 0
   obtain ⟨r, w, l⟩ := ((e.comp_tendsto t).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and
      (eventually_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ)) |>.exists
   dsimp at w
   rw [norm_zero] at w
   have d : ‖r • v‖ = 0 := by nlinarith [m (g (r • v, 0))]
   exact (smul_eq_zero.mp (norm_eq_zero.mp d)).resolve_left l
 have : Subsingleton (euclidean p) := ⟨fun v w => (k v).trans (k w).symm⟩
 have u := b.same
 rw [localDim_split, localDim_eq_finrank, localDim_eq_finrank, finrank_zero_iff.mpr (inferInstance : Subsingleton (euclidean p)), euclidean_rank, d, h, zero_add] at u

 rw [←u]
 let j : euclidean q → euclidean p × euclidean q := fun z => (0, z)
 have c : InverseGerms j Prod.snd 0 :=
    ⟨⟨by unfold j; fun_prop,.snd _,.rfl⟩,
     .of_eq (funext fun _ => Prod.ext (Subsingleton.elim ..) rfl)⟩
 refine ⟨g ∘ j, c.localDiffeoAt.join b, d,?_⟩
 exact (e.comp_tendsto (c.smoothAt.continuousAt.tendsto : Tendsto j _ (𝓝 0))).trans
      (.of_eq (by ext; simp [j]))

end DifferentialTopology.Handles

end

end

end OAI
