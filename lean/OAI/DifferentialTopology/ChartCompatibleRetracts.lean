module

public import OAI.DifferentialTopology.RetractionGerms

/-! Construction of a smooth retraction from compatible local charts. -/

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X ι : Type} [TopologicalSpace X]

section Pi
variable [SmoothRetract X] [Fintype ι]
 {D : ι → Type} [∀ i, NormedAddCommGroup (D i)] [∀ i, NormedSpace ℝ (D i)] [∀ i, FiniteDimensional ℝ (D i)]

lemma SmoothAt.all {f : X →∀ i, D i} {x : X} (d :∀ i, SmoothAt (fun y => f y i) x) :
    SmoothAt f x := by
 have : Nonempty X := ⟨x⟩
 unfold SmoothAt SmoothNear at *
 simp_rw [ambientMap_eq_comp] at *
 exact (eventually_all.mpr d).mono fun _ g => contDiffAt_pi.2 g

lemma SmoothAt.eval (x : (i : ι) → D i) (i : ι) : SmoothAt (fun y => y i) x :=
    SmoothAt.lin (ContinuousLinearMap.proj (R := ℝ) (φ := D) i) x
end Pi

namespace SmoothChart
variable {A : Set (SmoothChart X)}
structure LocalChartData (u : SmoothChart X) where
 coordinates : X → ℝ×Ambient u.targetSpace
 domain : Set X
 isOpen : IsOpen domain
 subsetSource : domain ⊆ u.domain
 agrees :∀ x ∈ domain, coordinates x = (1, embed (u.chartMap x))
 separatesPoints :∀ x ∈ domain, ∀ y, coordinates x = coordinates y → x = y
 smooth :∀ b : SmoothChart X, Compatible b u →∀ x ∈ b.domain, SmoothAt (coordinates ∘ b.inverseChart) (b.chartMap x)

lemma exists_local_coordinates [T2Space X] (a : SmoothChart X) (x : X) (w : x ∈ a.domain) :
    ∃ g : LocalChartData a, x ∈ g.domain := by
 classical
 let e := a.chart
 obtain ⟨b, d, n, t⟩ := exists_smooth_cutoff (isCompact_singleton (x := e x))
      (by rintro _ rfl; exact e.open_target.eventually_mem (e.map_source w))
 let o (y : X) : ℝ×Ambient a.targetSpace :=
    if y ∈ e.source then (b (e y), b (e y) • embed (e y)) else 0
 let V := interior (e.source ∩ {y|b (e y) = 1})
 have p (y) (m : y ∈ V) : o y = (1, embed (e y)) := by
    obtain ⟨h, l⟩ := interior_subset (s := e.source ∩ {y|b (e y) = 1}) m
    change b (e y) = 1 at l; simp[o, h, l]
 refine ⟨⟨o, V, isOpen_interior, interior_subset.trans inter_subset_left, p,?_,?_⟩,?_⟩
 · intro y h z E
   rw[p y h] at E
   dsimp [o] at E
   split_ifs at E with r
   · obtain ⟨u, i⟩ := Prod.mk.inj E
     rw[←u, one_smul] at i
     exact e.injOn (interior_subset h).1 r (SmoothRetract.isEmbedding.injective i)
   · exact False.elim (one_ne_zero (α := ℝ) (congrArg Prod.fst E))
 · intro c h y m
   have tcm : Tendsto c.inverseChart (𝓝 (c.chartMap y)) (𝓝 y) := by
      conv => rhs; rw[←c.chart.left_inv m]
      exact c.chart.continuousAt_symm (c.chart.map_source m)
   by_cases l : y ∈ e.source
   · let r (z : a.targetSpace) := (b z, b z • embed z)
     have H : SmoothAt (e ∘ c.inverseChart) (c.chartMap y) := h y ⟨m, l⟩
     have q : SmoothAt r ((e ∘ c.inverseChart) (c.chartMap y)) := by have := d.smoothAt ((e ∘ c.inverseChart) (c.chartMap y)); unfold r; fun_prop
     refine (H.thenComp q).congrOfEqOnNhd ?_
     filter_upwards[tcm.eventually (e.open_source.eventually_mem l)] with _ u
     exact ite_eq_left u
   let D := e.symm '' tsupport b
   have i : IsClosed D := (d.compactSupport.image_of_continuousOn (e.continuousOn_symm.mono (fun x => t x))).isClosed
   have m : y ∉ D := by rintro ⟨z, u, h⟩; exact l (h ▸ e.map_target (t _ u))
   apply (SmoothAt.const _ 0).congrOfEqOnNhd
   filter_upwards[tcm.eventually (i.isOpen_compl.eventually_mem m)] with z u
   by_cases v : c.inverseChart z ∈ e.source
   · have N : e (c.inverseChart z) ∉ tsupport b := fun S => u ⟨_, S, e.left_inv v⟩
     simp[o, v, image_eq_zero_of_notMem_tsupport N]
   exact ite_eq_right v
 · rw[nhdsSet_singleton] at n
   exact mem_interior_iff_mem_nhds.2 (inter_mem (e.open_source.mem_nhds w)
       ((e.continuousAt w).eventually n))

variable [CompactSpace X] [T2Space X]

/-- Smooth retraction on a compact space with compatible charts. -/
lemma exists_compatible_retract (A : Set (SmoothChart X)) (cov :∀ x : X,∃ a ∈ A, x ∈ a.domain)
    (c :∀ a ∈ A,∀ b ∈ A, Compatible a b) :
    ∃ _g : SmoothRetract X, ∀ a ∈ A, IsSmooth a := by
 classical
 choose s sA ws using cov
 choose g t using fun x => exists_local_coordinates (s x) x (ws x)
 obtain ⟨I, h⟩ := isCompact_univ.elim_finite_subcover _ (fun x => (g x).isOpen)
    fun x _ => mem_iUnion.mpr ⟨x, t x⟩
 have u (x) :∃ i : I, x ∈ (g i).domain :=
    let ⟨y, o, r⟩ := mem_iUnion₂.mp (h (mem_univ x))
    ⟨⟨y, o⟩, r⟩
 let D (i : I) := ℝ × Ambient (s i.val).targetSpace
 let p (x : X) (i : I) : D i := (g i).coordinates x
 have T (a) (m : a ∈ A) (x) (l : x ∈ a.domain) :
    SmoothAt (p ∘ a.inverseChart) (a.chartMap x) := by
    refine SmoothAt.all (fun i => (g i.val).smooth a (c a m _ (sA i.val)) x l)

 have ct : Continuous p := by
   rw[continuous_iff_continuousAt]
   intro x
   apply ((T _ (sA x) x (ws x)).continuousAt.comp ((s x).chart.continuousAt (ws x))).congr
   exact (EventuallyEq.fun_comp ((s x).chart.eventually_left_inverse (ws x)) p)
 have inj : Injective p := by
   intro x y e
   obtain ⟨i, d⟩ := u x
   exact (g _).separatesPoints x d y (congrFun e i)
 refine exists_retract_of_compatible_embedding A (fun x => ⟨_, sA x, ws x⟩) (ct.isClosedEmbedding inj |>.isEmbedding) ?_
 intro a m x l
 refine ⟨T a m x l,?_⟩
 obtain ⟨i, d⟩ := u x
 let b := s i.val
 have : Nonempty b.targetSpace := ⟨b.chartMap x⟩
 let proj (z :∀ i, D i) := (z i).2
 let q : (∀ i, D i) → b.targetSpace := retract ∘ proj
 have o : q ∘ p=ᶠ[𝓝 x] b.chartMap:=by
   filter_upwards [(g _).isOpen.eventually_mem d] with y h
   exact (congrArg (retract (X := b.targetSpace) ∘ Prod.snd) ((g i.val).agrees _ h)).trans (SmoothRetract.retract_embed _)
 have S : SmoothAt q (p x) :=
   ((SmoothAt.eval (p x) i).thenComp (SmoothAt.snd _)).thenComp (by
     change SmoothAt retract (( (g i.val).coordinates x).2)
     rw[(g i.val).agrees x d]; exact SmoothAt.smooth_retract _)

 have l' : x ∈ b.domain := (g i.val).subsetSource d
 have y := c _ (sA i.val) a m x ⟨l', l⟩
 rw[←o.eq_of_nhds] at y
 refine ⟨(a.chartMap ∘ b.inverseChart) ∘ q, S.thenComp y, (o.fun_comp (a.chartMap ∘ b.inverseChart)).trans ?_⟩
 exact EventuallyEq.fun_comp (b.chart.eventually_left_inverse l') a.chartMap

end SmoothChart
end DifferentialTopology

end

end

end OAI
