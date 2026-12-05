module

public import OAI.DifferentialTopology.Homotopies
public import Mathlib.Topology.TietzeExtension

/-! Extension of continuous maps and homotopies from closed subsets. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y Z E : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y] [TopologicalSpace Z] [SmoothRetract Z]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

section
variable {T W : Type*}[TopologicalSpace T][TopologicalSpace W]
  {K L : Set T} {f g : T → W}

lemma _root_.OAI.DifferentialTopology.on_closed_union (k : IsClosed K) (l : IsClosed L)
    (a : ContinuousOn f K) (b : ContinuousOn f L) : ContinuousOn f (K ∪ L) :=
 fun x _ => ContinuousWithinAt.union (by
    by_cases h : x ∈ K
    · exact a x h
    exact continuousWithinAt_of_notMem_closure (by rwa[k.closure_eq]))
   (by by_cases h:x∈L
       · exact b x h
       exact continuousWithinAt_of_notMem_closure (by rwa[l.closure_eq]))

lemma glued (k : IsClosed K) (l : IsClosed L)
    (a : ContinuousOn f K) (b : ContinuousOn g L) (e : EqOn f g (K ∩ L)) :
    ∃ v : T → W, ContinuousOn v (K ∪ L) ∧ EqOn v f K ∧ EqOn v g L := by
 classical
 let v := K.piecewise f g
 have d : EqOn v f K := fun _ m => ite_eq_left m
 have r : EqOn v g L := fun _ m => by
    unfold v
    rename_i x; by_cases h : x ∈ K
    · exact (d h).trans (e ⟨h, m⟩)
    exact ite_eq_right h
 exact ⟨_, on_closed_union k l (a.congr d) (b.congr r), d, r⟩
end

section
variable {X : Type}[TopologicalSpace X][NormalSpace X]
variable {K : Set X} {f : X → Y}

lemma tietze_flat {f : X → E} (k : IsClosed K) (c : ContinuousOn f K) :
    ∃ g, Continuous g ∧ EqOn g f K := by
 have : TietzeExtension.{0} E := TietzeExtension.of_homeo
       (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv.toHomeomorph
 obtain ⟨g, e⟩ := ContinuousMap.exists_restrict_eq k
    (⟨_, continuousOn_iff_continuous_domRestrict.mp c⟩ : C(↥K, E))
 exact ⟨_, g.continuous, fun x m => ContinuousMap.congr_fun e ⟨x, m⟩⟩

lemma extends_to_neighborhood (k : IsClosed K) (c : ContinuousOn f K) :
    ∃g:X→Y,(∀x∈K,∀ᶠy in 𝓝 x,ContinuousAt g y) ∧ EqOn g f K:=by
 cases isEmpty_or_nonempty X
 · exact ⟨f, fun x => isEmptyElim x, fun _ _ => rfl⟩
 have : Nonempty Y := Nonempty.map f inferInstance
 obtain ⟨g, c, d⟩ := tietze_flat k ((continuous_embed Y).comp_continuousOn c)
 refine ⟨retract ∘ g,?_, fun x i => by rw[comp_apply, d i]; exact SmoothRetract.retract_embed _⟩
 intro x m
 filter_upwards[c.continuousAt (x := x) |>.eventually
      (show ∀ᶠy in 𝓝 (g x),ContinuousAt retract y from (d m).symm ▸ continuousAt_retract (f x))] with u w
 exact w.comp c.continuousAt
end

section
variable {f : X → Y} {K L : Set X} {U : Set Y}
lemma extend_homotopy {g : ℝ×X → Y}
    (k : IsCompact K) (l : IsCompact L) (a : ContinuousOn f K)
    (b : ContinuousOn g (timeInterval ×ˢ L)) (e : EqOn (fun x => g (0, x)) f (L ∩ K))
    (o : IsOpen U) (v : MapsTo f K U) (u : MapsTo g (timeInterval ×ˢ L) U) :
    ∃ h : ℝ×X → Y, ContinuousOn h (timeInterval ×ˢ K) ∧ MapsTo h (timeInterval ×ˢ K) U ∧
      EqOn (fun x => h (0, x)) f K ∧ EqOn h g (timeInterval ×ˢ L) := by
 let D := (timeInterval ×ˢ L) ∪ {(0 : ℝ)} ×ˢ K
 obtain ⟨t, w, q, r⟩ := glued (isClosed_Icc.prod l.isClosed)
     (isClosed_singleton.prod k.isClosed) b
     (g := f ∘ Prod.snd) (a.comp continuousOn_snd (fun _ n => n.2))
     (by rintro ⟨_, x⟩ ⟨d, h⟩
         obtain ⟨rfl, m⟩ := h
         exact e ⟨d.2, m⟩)
 obtain ⟨p, y, j⟩ := extends_to_neighborhood (K := D)
    ((isClosed_Icc.prod l.isClosed).union (isClosed_singleton.prod k.isClosed)) w

 have m : MapsTo t D U := by
    rintro z (d|d)
    · rw[q d]; exact u d
    rw[r d]; exact v d.2
 obtain ⟨C, H, w, d⟩ := exists_smooth_cutoff l (p := fun x =>∀ s ∈ timeInterval, ContinuousAt p (s, x) ∧ p (s, x) ∈ U)
    (by
      intro x n
      refine isCompact_Icc.eventually_uniform_on_compact ?_
      intro s b
      have z : (s, x) ∈ D := Or.inl ⟨b, n⟩
      have T := y _ z
      exact ((continuousAt_snd (p := (x, s))).prodMk continuousAt_fst).eventually
         (T.and (T.self_of_nhds.eventually (o.eventually_mem (j z ▸ m z)))))
 let G (z : ℝ×X) := (z.1*C z.2, z.2)
 have T (x : X) (s : ℝ) (b : s ∈ timeInterval) (n : x ∈ K) : ContinuousAt p (G (s, x)) ∧ p (G (s, x)) ∈ U := by
    by_cases hx : x ∈ tsupport C
    · exact d _ hx _ ⟨mul_nonneg b.1 (H.values _).1, (mul_le_of_le_one_left (H.values _).1 b.2).trans (H.values _).2⟩
    have z : ((0 : ℝ), x) ∈ D := Or.inr ⟨rfl, n⟩
    rw[show G (s, x) = (0, x) by simp [G, image_eq_zero_of_notMem_tsupport hx]]
    exact ⟨(y _ z).self_of_nhds, j z ▸ m z⟩

 have h : Continuous G := by
   have r : Continuous C := continuous_iff_continuousAt.2 (fun _ => (H.smoothAt _).continuousAt)
   unfold G; fun_prop
 refine ⟨p ∘ G, fun z n => ((T _ _ n.1 n.2).1.comp h.continuousAt).continuousWithinAt,
    fun z n => (T _ _ n.1 n.2).2, ?_,?_⟩
 · intro x i
   have z : (0, x) ∈ {(0 : ℝ)} ×ˢ K := ⟨rfl, i⟩
   simp only [G, comp_apply, zero_mul]; exact (j (Or.inr z)).trans (r z)
 rintro ⟨s, x⟩ z
 simp only [comp_apply, G, w.self_of_nhdsSet (x := x) z.2, mul_one]; exact (j (Or.inl z)).trans (q z)

lemma HomotopicOn.extend {f0 g : X → Y}
    (k : IsCompact K) (l : IsCompact L)
    (a : ContinuousOn f K) (o : IsOpen U) (v : MapsTo f K U)
    (e : EqOn f f0 (L ∩ K)) (q : HomotopicOn f0 g L U) :
    ∃ h, HomotopicOn f h K U ∧ EqOn h g L :=
 let ⟨_, c⟩ := q
 let ⟨t, d, u, w, z⟩ := extend_homotopy k l a c.continuousOn ((c.initial.mono inter_subset_left).trans e.symm) o v c.mapsTo
 ⟨fun x => t (1, x), ⟨t, d, u, w, fun _ _ => rfl, fun _ _ _ _ m => m.elim⟩,
     fun x m => (z (x := (1, x)) ⟨one_mem_timeInterval, m⟩).trans (c.final m)⟩
end

end DifferentialTopology

end

end

end OAI

namespace ContinuousOn

export OAI.DifferentialTopology (on_closed_union)

end ContinuousOn
