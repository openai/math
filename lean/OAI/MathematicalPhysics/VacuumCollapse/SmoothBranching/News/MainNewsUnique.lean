module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchNews
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricChart

/-!
# Uniqueness from universality

The notion of marked embedding used for retarded solutions has the
immediate composition property (we include details for the germs).
Consequently universality implies uniqueness of the spacetime with its
marking. We use this to see disjointness even for *news* sets between
Theorems B and C.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News

set_option autoImplicit false
public section

open Set NP
open scoped ContDiff

variable {X Y Z : Collar} {f : News}

namespace Collar.Identifies

theorem refl (X : Collar) : X.Identifies X univ id (fun _ => 1) where
  isOpen := isOpen_univ
  sub := subset_univ _
  cd := contDiffOn_id
  cdA := contDiffOn_const
  positive := fun _ _ => zero_lt_one
  tip := rfl
  mark := fun _ _ => rfl
  inside := fun _ hx => hx.2
  conformal _ _ := by rw [Coord.pullback_id, one_pow, one_smul]
  scale _ _ := (one_mul _).symm

variable {U W : Set (V 4)} {φ ψ : V 4 → V 4} {a b : V 4 → ℝ}

lemma maps_boundary (h : X.Identifies Y U φ a)
    (hx : X.Valid f) (hy : Y.Valid f) : MapsTo φ scri scri := by
  intro y hmem
  by_cases he : y = 0
  · rwa [he, h.tip, ← he]
  obtain ⟨p, hp, rfl⟩ := hx.parametrizes.bij.surjOn ⟨hmem, he⟩
  rw [h.mark _ hp]
  exact (hy.parametrizes.bij.mapsTo hp).1

lemma maps_past (h : X.Identifies Y U φ a)
    (hx : X.Valid f) (hy : Y.Valid f) :
    MapsTo φ (U ∩ (scri ∪ X.body)) (scri ∪ Y.body) := by
  rintro x ⟨hx', hmem | hmem⟩
  · exact .inl (h.maps_boundary hx hy hmem)
  · exact .inr (h.inside ⟨hx', hmem⟩)

theorem comp (k : Y.Identifies Z W ψ b) (h : X.Identifies Y U φ a)
    (hx : X.Valid f) (hy : Y.Valid f) :
    X.Identifies Z (U ∩ φ ⁻¹' W) (ψ ∘ φ) (fun x => b (φ x) * a x) where
  isOpen := h.cd.continuousOn.isOpen_inter_preimage h.isOpen k.isOpen
  sub _ hy' := ⟨h.sub hy', k.sub (h.maps_boundary hx hy hy')⟩
  cd := k.cd.comp (h.cd.mono inter_subset_left) fun _ hz => hz.2
  cdA := (k.cdA.comp (h.cd.mono inter_subset_left) fun _ hz => hz.2).mul
    (h.cdA.mono inter_subset_left)
  positive _ hmem := mul_pos (k.positive _ hmem.2) (h.positive _ hmem.1)
  tip := by rw [Function.comp_apply, h.tip, k.tip]
  mark p hp := by rw [Function.comp_apply, h.mark p hp, k.mark p hp]
  inside _ hm := k.inside ⟨hm.1.2, h.inside ⟨hm.1.1, hm.2⟩⟩
  conformal x hmem := by
    have hu : x ∈ U ∩ (scri ∪ X.body) := ⟨hmem.1.1, hmem.2⟩
    have hw : φ x ∈ W ∩ (scri ∪ Y.body) := ⟨hmem.1.2, h.maps_past hx hy hu⟩
    rw [Coord.pullback_comp (k.cd.differentiableOn (by decide) |>.differentiableAt
      (k.isOpen.mem_nhds hw.1))
      (h.cd.differentiableOn (by decide) |>.differentiableAt (h.isOpen.mem_nhds hu.1)),
      Coord.pullback, k.conformal _ hw, smul_pull, ← Coord.pullback, h.conformal _ hu,
      smul_smul, mul_pow]
  scale x hmem := by
    have hu : x ∈ U ∩ (scri ∪ X.body) := ⟨hmem.1.1, hmem.2⟩
    have hw : φ x ∈ W ∩ (scri ∪ Y.body) := ⟨hmem.1.2, h.maps_past hx hy hu⟩
    rw [Function.comp_apply, k.scale _ hw, h.scale _ hu, mul_assoc]

end Collar.Identifies

variable {N N' N'' : Mfd 4} {g : Lor N} {M : Set N} {e : V 4 → N}
    {g' : Lor N'} {M' : Set N'} {e' : V 4 → N'}
    {g'' : Lor N''} {M'' : Set N''} {e'' : V 4 → N''} {F : N → N'} {G : N' → N''}

theorem MarkedEmbedding.refl (h : Retarded g M X e f) :
    MarkedEmbedding g M X e g M X e id :=
  ⟨h.vacuum.toRegular.isoEmb_id, _, _, _, .refl _, fun _ _ => rfl⟩

theorem MarkedEmbedding.comp (hG : MarkedEmbedding g' M' Y e' g'' M'' Z e'' G)
    (hF : MarkedEmbedding g M X e g' M' Y e' F)
    (h : Retarded g M X e f) (h' : Retarded g' M' Y e' f) :
    MarkedEmbedding g M X e g'' M'' Z e'' (G ∘ F) := by
  obtain ⟨hgi, _, _, _, k, kg⟩ := hG
  obtain ⟨hfi, _, _, _, j, jf⟩ := hF
  refine ⟨hgi.comp hfi, _, _, _, k.comp j h.collar h'.collar, fun x hx => ?_⟩
  rw [Function.comp_apply, jf x ⟨hx.1.1, hx.2⟩]
  exact kg _ ⟨hx.1.2, j.inside ⟨hx.1.1, hx.2⟩⟩

theorem Universal.end_id (h : Universal g M X e f) {F : N → N}
    (hf : MarkedEmbedding g M X e g M X e F) :
    EqOn F id M := by
  obtain ⟨_, _, unique⟩ := h.2 N g M X e h.1
  exact (unique _ hf).trans (unique _ (.refl h.1)).symm

/-- Any two universal solutions are isomorphic (and the identity on the
marking determines this isomorphism uniquely on each physical point). -/
theorem Universal.equiv (h : Universal g M X e f) (h' : Universal g' M' Y e' f) :
    ∃ (F : N → N') (G : N' → N),
     MarkedEmbedding g M X e g' M' Y e' F ∧
     MarkedEmbedding g' M' Y e' g M X e G ∧
     EqOn (G ∘ F) id M ∧ EqOn (F ∘ G) id M' := by
  obtain ⟨F, hF, -⟩ := h'.2 _ _ _ _ _ h.1
  obtain ⟨G, hG, -⟩ := h.2 _ _ _ _ _ h'.1
  exact ⟨F, G, hF, hG,
    h.end_id (hG.comp hF h.1 h'.1),
    h'.end_id (hF.comp hG h'.1 h.1)⟩

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News
