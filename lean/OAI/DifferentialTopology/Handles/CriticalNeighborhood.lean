module

public import OAI.DifferentialTopology.Handles.AttachingCharts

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
open scoped Levels

variable {p q : ℕ} {a R δ : ℝ}
 {g : morseCoordinates p q → X} {f : X → ℝ}

def chartExterior (g : morseCoordinates p q → X) (R : ℝ) : Set X := (g '' openCoordinateBall p q R)ᶜ
lemma isClosed_chartExterior (P : DiffeoOn g (closedCoordinateBall p q R)) :
    IsClosed (chartExterior g R) := by
 apply IsOpen.isClosed_compl
 have r : IsOpen (openCoordinateBall p q R) := isOpen_lt length_cont continuous_const
 apply isOpen_iff_mem_nhds.mpr
 rintro _ ⟨z, b, rfl⟩
 exact (P.localDiffeoAt z (show z ∈ closedCoordinateBall p q R from (show radiusSq z < R from b).le)).image_mem_nhds (r.mem_nhds b)

variable [MorseData f] [RegularLevel f a] [Nonempty (levelSet f a)]

lemma lower_side_chart (d : δ ∈ Ioo 0 R) (P : DiffeoOn g (closedCoordinateBall p q R))
   (j : ∀ z ∈ closedCoordinateBall p q R, ∀ᶠ w in 𝓝 z, f (g w) = a ↔ morseForm w = -δ)
   (H : p + q = 5) :
   ∃ L : SingleAttachingMap p q (levelSet f a), AdmissibleAttachingMaps (singletonAttachment L) ∧
     closedExterior (singletonAttachment L) = levelRestriction (chartExterior g R) f a ∧
     (∀ x : levelSet f a, x.val ∈ g '' closedCoordinateBall p q R ↔ x ∈ range (singleAttachingMap L)) ∧
     (∀ᶠ r : ℝ in 𝓝 1, ∀ x y,
       (L (radialCoordinates x y r)).val = g (cornerParametrization (radiusSqAt R δ r) (-δ) (x, y))) := by
 let L := toSubtypeOrDefault (levelSet f a) ∘ g ∘ levelParametrization R δ (p := p) (q := q)
 have m : MapsTo (levelParametrization R δ) (closedAttachingDomain p q) (closedCoordinateBall p q R) :=
    fun _ v => (levelParametrization_weak d _).mpr v
 have near (y) (w : y ∈ closedAttachingDomain p q) :=
      ((levelParametrization_smoothAt d y).continuousAt.eventually (j _ (m w)))
 have eq (y) (w : y ∈ closedAttachingDomain p q) :
    Subtype.val ∘ L =ᶠ[𝓝 y] g ∘ levelParametrization R δ := (near y w).mono
      fun z h => toSubtypeOrDefault_eq (h.mpr (levelParametrization_morseForm d _))
 have T : AdmissibleAttachingMaps (singletonAttachment L) := by
    refine single_admissibleAttachments (fun z w => ImmersionAt.localDiffeoAt_of_dim_eq (immersion_of_subtype_val (levelSet_immersionAt _)
         ((((levelParametrization_embeddingOn d).immersionAt _ (mem_univ _)).join
         (P.localDiffeoAt _ (m w)).toImmersionAt).congrNear (eq z w))) ?_) ?_
    · have := size_attachingChartDomain z
      rw [levelSet_height _]
      omega
    · intro x y h
      have e := (eq _ (attachingCoordinates_closedAttachingDomain x)).eq_of_nhds.symm.trans
          ((congr_arg Subtype.val h).trans (eq _ (attachingCoordinates_closedAttachingDomain y)).eq_of_nhds)
      exact (continuousInjection_attachingCoordinates _ _).injective ((levelParametrization_embeddingOn d).injOn (mem_univ _) (mem_univ _)
          (P.injOn (m (attachingCoordinates_closedAttachingDomain x)) (m (attachingCoordinates_closedAttachingDomain y)) e))
 have u {x : levelSet f a} {z} (w : z ∈ closedCoordinateBall p q R) (e : g z = x.val) :
    ∃ y, levelParametrization R δ y = z ∧ ‖y.2‖ ≤ 1 ∧ L y = x := by
    obtain ⟨y, rfl⟩ := (levelParametrization_range d z).mpr ((j _ w).self_of_nhds.mp (e.symm ▸ x.prop))
    have w := (levelParametrization_weak d _).mp w
    exact ⟨y, rfl, w, Subtype.ext ((eq _ w).eq_of_nhds.trans e)⟩

 refine ⟨L, T,?_,?_,?_⟩
 · ext x
   exact not_congr <| show (_ ↔ _) from by
     constructor
     · intro w
       obtain ⟨⟨⟩, z, h, rfl⟩ := mem_iUnion.mp w
       exact ⟨_, (levelParametrization_strong d z).mpr h, (eq _ (show ‖_‖ < 1 from h).le).eq_of_nhds.symm⟩
     rintro ⟨z, h, e⟩
     obtain ⟨y, rfl, _, n⟩ := u (show z ∈ closedCoordinateBall p q R from (show radiusSq z < R from h).le) e
     exact mem_iUnion.mpr ⟨(), y, (levelParametrization_strong d y).mp h, n⟩
 · intro x
   constructor
   · rintro ⟨z, h, e⟩
     obtain ⟨y, _, v, rfl⟩ := u h e
     exact ⟨asAttachment _ v, rfl⟩
   rintro ⟨y, rfl⟩
   exact ⟨_, m (attachingCoordinates_closedAttachingDomain y), (eq _ (attachingCoordinates_closedAttachingDomain y)).eq_of_nhds.symm⟩
 let v (r : ℝ × cornerSphereProduct p q) := radialCoordinates r.2.1 r.2.2 r.1
 have t := (isCompact_univ (X := cornerSphereProduct p q)).eventually_uniform_on_compact (y := (1 : ℝ))
   (q := fun r z => (L (v (r, z))).val = g (levelParametrization R δ (v (r, z)))) (by
     intro z _
     have c : ContinuousAt v (1, z) := by unfold v radialCoordinates; fun_prop
     exact c.eventually (eq _ (radialCoordinates_mem _ _ (right_mem_Ioc.mpr zero_lt_one))))
 filter_upwards [lt_mem_nhds zero_lt_one, t] with r h i
 intro x y
 exact (i _ (mem_univ (x, y))).trans (congr_arg _ (attach_radialCoordinates d _ _ r h.le))

lemma upper_side_chart (d : δ ∈ Ioo 0 R) (P : DiffeoOn g (closedCoordinateBall p q R))
   (j : ∀ z ∈ closedCoordinateBall p q R, ∀ᶠ w in 𝓝 z, f (g w) = a ↔ morseForm w = δ)
   (H : p + q = 5) :
   ∃ L : SingleAttachingMap q p (levelSet f a), AdmissibleAttachingMaps (singletonAttachment L) ∧
     closedExterior (singletonAttachment L) = levelRestriction (chartExterior g R) f a ∧
     (∀ x : levelSet f a, x.val ∈ g '' closedCoordinateBall p q R ↔ x ∈ range (singleAttachingMap L)) ∧
     (∀ᶠ r : ℝ in 𝓝 1, ∀ x y,
       (L (radialCoordinates x y r)).val = g (cornerParametrization (radiusSqAt R δ r) δ (y, x))) := by
 let G : morseCoordinates q p → X := g ∘ Prod.swap
 have swap (p q) (z) : LocalDiffeoAt (Prod.swap : morseCoordinates q p → _) z :=
    InverseGerms.localDiffeoAt (g := Prod.swap) ⟨⟨(SmoothAt.snd _).mk (SmoothAt.fst _),
       (SmoothAt.snd _).mk (SmoothAt.fst _),.rfl⟩,.rfl⟩
 have m (p q) : MapsTo Prod.swap (closedCoordinateBall q p R) (closedCoordinateBall p q R) :=
    fun z h => show radiusSq z.swap ≤ _ by rw [ballQ_swap]; exact h
 have n (p q) : MapsTo Prod.swap (openCoordinateBall q p R) (openCoordinateBall p q R) :=
    fun z h => show radiusSq z.swap < _ by rw [ballQ_swap]; exact h
 have p0 : DiffeoOn G (closedCoordinateBall q p R) :=
    DiffeoOn.join ⟨fun _ _ => swap _ _ _, Prod.swap_injective.injOn⟩ P (m _ _)
 obtain ⟨L, w, u, v, b⟩ := lower_side_chart (f := f) (a := a) d p0 (by
    intro z h
    filter_upwards [(swap _ _ z).smoothAt.continuousAt.eventually (j _ (m _ _ h))] with z e
    exact e.trans (by rw [morseForm_swap]; rw [neg_eq_iff_eq_neg])) (add_comm p q ▸ H)
 have e : g '' closedCoordinateBall p q R = G '' closedCoordinateBall q p R :=
    subset_antisymm (by rintro _ ⟨z, t, rfl⟩; exact ⟨_, m _ _ t, rfl⟩)
        (by rintro _ ⟨z, t, rfl⟩; exact ⟨_, m _ _ t, rfl⟩)
 have e' : g '' openCoordinateBall p q R = G '' openCoordinateBall q p R :=
    subset_antisymm (by rintro _ ⟨z, t, rfl⟩; exact ⟨_, n _ _ t, rfl⟩)
        (by rintro _ ⟨z, t, rfl⟩; exact ⟨_, n _ _ t, rfl⟩)
 refine ⟨L, w, by unfold chartExterior; rw [e']; exact u, by rw [e]; exact v,?_⟩
 filter_upwards [b] with r t
 intro x y; simp only [t, G, comp_apply, cornerParametrization_swap, neg_neg]; rfl

end DifferentialTopology.Handles

end

end

end OAI
