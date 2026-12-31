module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CompactFactor.Locus
public import OAI.NumberTheory.Langlands.FiniteOffOne

/-!
# Pulling density tests to the full level
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace FundamentalCurve.CompactFactor

open LocalLaw _root_.MeasureTheory Set Topology Function

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]

lemma factor_of_finiteLaw (h : FiniteLaw D) : ∃ F : Factor D, F.Law := by
  obtain ⟨G,_,_,_,_,σ,q,h⟩ := h
  let F : Factor D := ⟨G,σ,q,h.surj_sigma,h.surj_q⟩
  have base t s (hs : MeasurableSet s) (sub : s ⊆ {g | time g = t}) :
      baseSlice σ q t s = F.dens t s := by
    rw [baseSlice, withDensity_apply _ hs, F.density_apply hs,
      Measure.restrict_restrict hs, inter_eq_left.mpr sub]
    rfl
  have pos t (ht : 0 < t) s (hs : MeasurableSet s) (sub : s ⊆ {g | time g = t}) :
      lam s = F.dens t s := by
    rw [← base t s hs sub, ← h.pos t ht, Measure.restrict_apply hs, inter_eq_left.mpr sub]
  refine ⟨F,⟨fun t ht s hs sub off => ?_, fun t ht s hs sub off => ?_⟩⟩
  · rcases ht.eq_or_lt with rfl|ht
    · have b := h.lower s
      rw [Measure.restrict_apply hs, inter_eq_left.mpr (subset_compl_singleton_iff.mpr off),
        base 0 s hs sub] at b
      exact b
    · exact (pos t ht s hs sub).ge
  · rcases ht.eq_or_lt with rfl|ht
    · apply le_of_eq
      have b := congrArg (fun μ : Measure D => μ s) h.off_ker
      simpa only [Measure.restrict_apply hs, inter_eq_left.mpr
          (show s ⊆ {g | time g = 0 ∧ q g ≠ 1} from fun _ hx => ⟨sub hx, off rfl _ hx⟩),
        inter_eq_left.mpr (show s ⊆ {g | q g ≠ 1} from fun _ hx => off rfl _ hx),
        base 0 s hs sub] using b
    · exact (pos t ht s hs sub).le

theorem pull {E : Type} [Group E] [TopologicalSpace E] [MeasurableSpace E] [Setup E]
    (p : D →ₜ* E) (hp : Surjective p) (ht : ∀ x, time (p x) = time x)
    (hv : MeasurePreserving p vol vol)
    (hl : (lam : Measure E) = mapOffOne p (lam : Measure D))
    (h : ∃ G : Factor E, G.Law) :
    ∃ F : Factor D, F.LawAt p.toMonoidHom.ker := by
  obtain ⟨G,hG⟩ := h
  let F : Factor D :=
    ⟨G.G,G.σ,G.q.comp p,G.surj,by
      intro g
      obtain ⟨y,hy,hq⟩ := G.ker_surj g
      obtain ⟨x,rfl⟩ := hp y
      exact ⟨x,(mem_kerTime x).mpr ((ht x).symm.trans hy),hq⟩⟩
  have qm : IsQuotientMap p := by
    have pr : IsProperMap p := by
      apply isProperMap_of_comp_of_t2 (map_continuous _) continuous_time
      rw [show time ∘ p = time from funext ht]
      exact isProperMap_time
    exact pr.isClosedMap.isQuotientMap pr.continuous hp
  have trans (t : ℝ) s (ho : IsOpen s) (sat : Saturated p.toMonoidHom.ker s)
      (sub : s ⊆ slice t) (off : 1 ∉ s) :
      MeasurableSet (p '' s) ∧ p '' s ⊆ slice t ∧ 1 ∉ p '' s ∧
      lam (p '' s) = lam s ∧ G.dens t (p '' s) = F.dens t s := by
    have pre : p ⁻¹' (p '' s) = s := by
      refine Subset.antisymm ?_ (subset_preimage_image ..)
      rintro x ⟨y,hy,e⟩
      simpa using sat (x/y) (show p _ = 1 by rw [map_div,e,div_self']) y hy
    have meas := (qm.isOpen_preimage (s := p '' s) |>.mp (by rwa [pre])).measurableSet
    have ne : 1 ∉ p '' s := by
      rw [← pre] at off
      simpa only [mem_preimage,map_one] using off
    refine ⟨meas, ?_, ne, ?_, ?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact (ht x).trans (sub hx)
    · rw [hl,mapOffOne_apply hv.measurable meas ne,pre]
    · rw [G.density_apply meas,F.density_apply ho.measurableSet,
        ← hv.setLIntegral_comp_preimage meas (G.measurable t).ennreal_ofReal, pre]
      rfl
  refine ⟨F,⟨fun n hn => ?_, ?_, ?_⟩⟩
  · change G.q (p n) = 1
    rw [show p n = 1 from hn, map_one]
  · intro t ht s ho sat sub off
    obtain ⟨m,u,n,l,d⟩ := trans t s ho sat sub off
    rw [← l, ← d]
    exact hG.lower t ht _ m u n
  · intro t ht s ho sat sub off
    obtain ⟨m,u,n,l,d⟩ := trans t s ho sat sub
      (fun he => off ((sub he).symm.trans time_one) _ he (map_one _))
    rw [← l, ← d]
    apply hG.upper t ht _ m u
    rintro e _ ⟨x,hx,rfl⟩
    exact off e x hx

end OAI.NumberTheory.Langlands.FundamentalCurve.CompactFactor
