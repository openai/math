module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.KernelCoarsen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.SampleProjection
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Laws
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSpecAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ContactLimit
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.CellInduction
import OAI.NumberTheory.Langlands.QuotientSeparation

/-!
# Lifting kernel-source laws along a projective system
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open FundamentalCurve

open scoped Ac

open ArithmeticIntersections

open Filter Topology _root_.MeasureTheory TimeGroup

variable {G H : Type}
  [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
  {R : Arith} {P : PrimePlaces R} {k : KernelSource R G} {s : Sample P G} {m w : ℝ}
open scoped RankMetric

section
variable [IsTopologicalGroup H] [CompactSpace H]

private theorem focus_pull {φ : G →ₜ* H} (hs : Function.Surjective φ)
    {f : Profile H} {c : ℝ} {U : Set (TimeGroup H)}
    (h : (k.coarsen φ).Focus w U c f) :
    k.Focus w (TimeGroup.map φ ⁻¹' U) c (f.pull φ) where
  mass_pos := by rw [Profile.mass_pull _ _ hs]; exact h.mass_pos
  lsc := h.lsc.comp (map_continuous _)
  support := fun _ hz => h.support hz
  le _ := h.le _
  cheap := by
    rw [Profile.mass_pull _ _ hs, Profile.moment_pull _ _ hs]
    exact h.cheap

omit [CompactSpace H] in
private theorem contact_pull {φ : G →ₜ* H} {γ : ReturnGerm P}
    {U : Profile.Cell G} {V : Profile.Cell H} {z : TimeGroup G} {l r a t b : ℝ}
    (hu : ∀ c, U.layer c = (V.layer c).pull φ)
    (hv : (k.coarsen φ).LayerContact γ m (TimeGroup.map φ z) w l r V a t b) :
    k.LayerContact γ m z w l r U a t b := by
  have e (n) : TimeGroup.map φ (tauBack n) = tauBack n := Prod.ext rfl (map_one φ)
  simp only [LayerContact, hu, right_pull, map_mul, map_inv, e]
  exact hv

end

private theorem cheap_of_approx (hk : k.RankLaws) (hw : 0 ≤ w)
    {f : Profile G} (hf : f ∈ closure {f : Profile G |
      (k.T w).Cheap (fun n => k.ker w (f.right (tauBack n)))}) :
    (k.T w).Cheap (fun n => k.ker w (f.right (tauBack n))) := by
  intro ε hε
  obtain ⟨g,hg,h⟩ := Metric.mem_closure_iff.mp hf _ (div_pos (half_pos hε) hk.source.mult_pos)
  have hm : k.mult * dist f g ≤ ε/2 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hk.source.mult_pos).mp h).le
  filter_upwards [hg _ (half_pos hε)] with n hn
  obtain ⟨z,hz,hd⟩ := hn
  refine ⟨z, ?_, ?_⟩
  · refine (dist_triangle ..).trans ((add_le_add ((hk.dist_ker_le hw ..).trans
      (show _ ≤ ε/2 by rwa [Profile.dist_right])) hz).trans ?_)
    exact (add_halves _).le
  · exact (EReal.coe_le_coe_iff.mpr
      (show 0 - ε ≤ 0 - ε/2 by linarith)).trans hd

variable [T2Space G] [SecondCountableTopology G] [GermSpecAPI]

/-- Lifting the laws. We require the elementary continuity
and meet laws already at full level. -/
theorem laws_lift (hp : ∀ γ : ReturnGerm P, γ.Selected s → γ.Good)
    (hd : Dense {f : Profile G | ∃ q : LieQuotient G, ∃ g, Profile.pull g q.proj = f})
    (hc : ∀ w, 0 ≤ w → Continuous (k.ker w))
    (hm : ∀ w, 0 ≤ w → ∀ f g, k.ker w (f ⊔ g) = k.ker w f ⊓ k.ker w g)
    (hq : ∀ q : LieQuotient G, ∃ u : Sample P q.G,
      s.Projects u q.proj ∧ (k.coarsen q.proj).Laws u m) :
    k.Laws s m := by
  choose u hπ hu using hq
  have hr : k.RankLaws := by
    refine ⟨(hu ⊥).source, ?_, hm _⟩
    intro w hw f
    refine hd.induction ?_ ?_ f
    swap
    · exact isClosed_eq (continuous_rk.comp (hc _ hw))
        (continuous_const.mul ((continuous_const.sub Profile.continuous_mass).max continuous_const))
    · rintro _ ⟨q,g,rfl⟩
      rw [Profile.mass_pull _ _ q.proj_surjective]
      exact (hu q).rk_ker hw g
  refine ⟨hr, ?_, ?_, ?_, ?_⟩
  · intro w hw f
    refine hd.induction ?_ ?_ f
    swap
    · exact isClosed_closure.preimage (hc _ hw)
    · rintro _ ⟨q,g,rfl⟩
      exact (hu q).visible hw g
  · intro w hw f
    apply cheap_of_approx hr hw
    refine closure_mono ?_ (hd f)
    rintro _ ⟨q,g,rfl⟩
    simp only [Set.mem_ofPred, right_pull_back]
    exact (hu q).cheap hw g
  · intro w hw z U hU c hc
    rw [nhds_prod_eq] at hU
    obtain ⟨I,hI,J,hJ,hsub⟩ := mem_prod_iff.mp hU
    obtain ⟨q,V,ho,hz,hV⟩ := LieQuotient.basis hJ
    obtain ⟨f,hf⟩ := (hu q).canFocus hw (TimeGroup.map q.proj z) (I ×ˢ V)
      (prod_mem_nhds hI (ho.mem_nhds hz)) c hc
    exact ⟨_, (focus_pull q.proj_surjective hf).mono
      (fun _ hx => hsub ⟨hx.1, hV hx.2⟩) le_rfl⟩
  · intro γ hg w hw l H hl hH U hU a t r ha ht hr' ha'
    refine Tower.cell_induction_lie (fun U => k.LayerContact _ _ _ _ _ _ U _ _ _)
      _ (Tower.layerContact_limit hr (hp γ hg) hw) ?_ U hU
    intro q W hW U' e
    apply contact_pull e
    rw [(hπ q).theta]
    exact (hu q).contact γ (((hπ q).selected γ).mp hg) hw hl hH W hW ha ht hr' ha'

end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
