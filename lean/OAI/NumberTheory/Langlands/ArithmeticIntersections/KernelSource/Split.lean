module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SplitLaw
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.FocusClopen

/-!
# Splitting

`transfer:split`, Paper 1. Obtain the same input laws (hence conclusions)
as for the original sample and kernel. The depth multiplier changes with
the horizon multiplier; the matching condition over *all* sufficiently short
depths is independent of that multiplier.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

namespace KernelSource

open Split

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {C : Type} [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
  [Group C] [IsTopologicalGroup C] [CompactSpace C]
variable (H : OpenSubgroup G) (φ : H →ₜ* C)
variable {R : Arith} {P : PrimePlaces R} {k : KernelSource R G} {s : Sample P G} {m : ℝ}

lemma Focus.split (ψ : C → H) (hψ : Continuous ψ) (he : Function.RightInverse ψ φ)
    {w c : ℝ} {U : Set (TimeGroup C)} {S : Set (TimeGroup G)} {f : Profile G}
    (hf : k.Focus w S c f)
    (hS : ∀ z ∈ S, z.2 ∈ H ∧ send H φ z ∈ U)
    (hdesc : ∀ t, ∀ g g' : H, φ g = φ g' → f (t, g) = f (t, g')) :
    ∃ f', (k.split H φ).Focus w U c f' := by
  have hφ := he.surjective
  let q (z : TimeGroup C) : TimeGroup G := (z.1, ψ z.2)
  have hq : Continuous q :=
    continuous_fst.prodMk (continuous_subtype_val.comp (hψ.comp continuous_snd))
  have hi := one_le_index H
  have hp : 0 < (H.index : ℝ) := zero_lt_one.trans_le hi
  let f' : Profile C :=
    { toFun := fun z => (H.index : ℝ)⁻¹ * f (q z)
      isSignal := (f.isSignal.comp hq.measurable (compactSupport_time q (fun _ => rfl)
        f.hasCompactSupport)).const_smul (H.index : ℝ)⁻¹
      nonneg := fun _ => mul_nonneg (inv_nonneg.2 hp.le) (f.nonneg _) }
  have heq : lift H φ f' = f := by
    ext z
    by_cases hz : z.2 ∈ H
    · rw [lift_pos _ _ _ hz]
      change _ * (_ * f (q (send H φ z))) = _
      rw [mul_inv_cancel_left₀ hp.ne']
      exact (hdesc z.1 (ψ _) (back H z.2) (he _)).trans (by rw [coe_back H hz])
    · rw [lift_neg _ _ _ hz]
      exact (not_not.mp (fun h => hz (hS z (hf.support h)).1)).symm
  refine ⟨f', ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mass_lift _ _ hφ, heq]
    exact hf.mass_pos
  · intro z a ha
    have ha' := (lt_inv_mul_iff₀ hp).mp (show a < _ * f (q z) from ha)
    filter_upwards [hf.lsc.comp hq z _ ha'] with z' hz'
    exact (lt_inv_mul_iff₀ hp).mpr hz'
  · intro z hz
    have hz' : f (q z) ≠ 0 := right_ne_zero_of_mul hz
    have : send H φ (q z) = z := by simp [q, send, proj, he z.2]
    rw [← this]
    exact (hS _ (hf.support hz')).2
  · intro z
    exact (mul_le_of_le_one_left (f.nonneg _) (inv_le_one_of_one_le₀ hi)).trans (hf.le _)
  · rw [height_split, ← moment_lift _ _ hφ, ← mass_lift _ _ hφ, heq]
    exact hf.cheap

lemma CanFocus.split_id (hk : k.CanFocus) :
    (k.split H (ContinuousMonoidHom.id _)).CanFocus := by
  intro w hw z U hU c hc
  obtain ⟨f, hf⟩ := hk hw (incl H z) _ ((isOpenEmbedding_incl H).isOpenMap.image_mem_nhds hU) c hc
  refine hf.split _ _ id continuous_id (fun _ => rfl) ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [send_incl]
    exact ⟨x.2.property, hx⟩
  · intro t g g' h
    change g = g' at h
    rw [h]

lemma Good.split_id [T2Space G] (hk : k.Good s m) :
    (k.split H (ContinuousMonoidHom.id _)).Good
      (s.split H (ContinuousMonoidHom.id _)) (m * H.index) :=
  hk.split _ _ Function.surjective_id (CanFocus.split_id H hk.canFocus)

variable [DiscreteTopology C]

lemma CanFocusClopen.split (hk : k.CanFocusClopen) (hφ : Function.Surjective φ) :
    (k.split H φ).CanFocus := by
  intro w hw z U hU c hc
  let t : Multiplicative ℝ → TimeGroup C := fun x => (x, z.2)
  have ht : Continuous t := continuous_id.prodMk continuous_const
  obtain ⟨I, hI, ho, hz⟩ := mem_nhds_iff.mp ((ht.tendsto z.1) hU)
  let V := (H : Set G) ∩ proj H φ ⁻¹' {z.2}
  have hV : IsClopen V :=
    H.isClopen.inter ((isClopen_discrete _).preimage (continuous_proj H φ))
  have hmem (g : H) : (g : G) ∈ V ↔ φ g = z.2 := by simp [V, proj]

  have hn : V.Nonempty := by
    obtain ⟨g, hg⟩ := hφ z.2
    exact ⟨g, (hmem g).2 hg⟩
  obtain ⟨f, hf, he⟩ := hk hw I ho ⟨_, hz⟩ V hV hn c hc
  choose ψ hψ using hφ
  refine hf.split _ _ ψ continuous_of_discreteTopology hψ ?_ ?_
  · intro x hx
    have : send H φ x = t x.1 := Prod.ext rfl hx.2.2
    rw [this]
    exact ⟨hx.2.1, hI hx.1⟩
  · intro t g g' h
    have iff : (g : G) ∈ V ↔ (g' : G) ∈ V := by rw [hmem, hmem, h]
    by_cases hg : (g : G) ∈ V
    · exact he t _ hg _ (iff.mp hg)
    · exact (not_not.mp (fun e => hg (hf.support e).2)).trans
        (not_not.mp (fun e => hg (iff.mpr (hf.support e).2))).symm

lemma Good.split_discrete (hk : k.Good s m) (hf : k.CanFocusClopen) (hφ : Function.Surjective φ) :
    (k.split H φ).Good (s.split H φ) (m * H.index) :=
  hk.split H φ hφ (hf.split H φ hφ)

end KernelSource

end OAI.NumberTheory.Langlands.ArithmeticIntersections
