module

public import OAI.AlgebraicGeometry.ZilberPink.Listing.FixedFlag
import OAI.NumberTheory.Transcendence.Geo.SA.TopologyStep
import Mathlib.Topology.Separation.Lemmas

/-!
# Overlap constraints

The change-of-marking matrices, rational at each point of overlap,
are therefore semialgebraic there.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Listing

open OAI.NumberTheory.Transcendence Effective Geo
open Set Classical

open Period Groups PeriodBounds Matrix
open Filter _root_.Topology

variable {i : FI} (X : AffineSystem i)

variable {X} (h : X.Good)
-- Same good-cover reasoning as e.g.
-- `OAI.NumberTheory.Transcendence.IteratedPeriods.Nash.Branch` on clopen sets; here for functions.
private lemma sa_of_cont_rat {D : Type} [TopologicalSpace D] [SACoord D] [SASpace ∅ D]
    {f : D → ℂ} {S : Set D}
    (hs : SA ∅ (fun x => x ∈ S)) (hf : ContinuousOn f S)
    (r : ∀ x ∈ S, ∃ y : ℚ, f x = y) :
    SA ∅ (fun p : D × ℂ => p.1 ∈ S → f p.1 = p.2) := by
  have := SASpace.subtype hs
  have := SATopology.assemblyStep
  obtain ⟨n,W,c⟩ := SATopology.exists_good_cover ∅ S
  have val (k) : ∃ y : ℚ, ∀ x ∈ W k, f x = y := by
    rcases (W k).eq_empty_or_nonempty with e|ne
    · exact ⟨0,by simp [e]⟩
    have := (c.contractible k ne).space
    have pc : IsPreconnected (W k) := isPreconnected_iff_preconnectedSpace.mpr inferInstance
    have s : (fun x : S => f x) '' W k ⊆ Set.range (Rat.cast : ℚ → ℂ) := by
      rintro _ ⟨x,_,rfl⟩
      obtain ⟨y,r⟩ := r x x.2
      exact ⟨_,r.symm⟩
    have e := (countable_range _).isTotallyDisconnected _ s (pc.image _
      (continuousOn_iff_continuous_domRestrict.mp hf).continuousOn)
    obtain ⟨x,hx⟩ := ne
    obtain ⟨y,hy⟩ := r x x.2
    exact ⟨y,fun z hz => (e ⟨_,hz,rfl⟩ ⟨_,hx,rfl⟩).trans hy⟩
  choose y v using val
  have m : SA ∅ (fun p : D × ℂ => ∀ k, ∀ x ∈ W k, x.val = p.1 → (y k : ℂ) = p.2) := by
    refine SA.forall_finite fun k => ?_
    have : SA ∅ (fun x : (D × ℂ) × S => x.2 ∈ W k) := (c.sa k).comp (by sadef)
    sadef
  refine m.congr' (fun ⟨x,z⟩ => ⟨?_,?_⟩)
  · intro a hx
    obtain ⟨k,hk⟩ := c.cover ⟨x,hx⟩
    exact (v k _ hk).trans (a k _ hk rfl)
  · rintro a k x hx (e : x.val = _)
    exact (v k _ hx).symm.trans (e ▸ a (e ▸ x.2))

def seam (X : AffineSystem i) (j k : X.patch) (x : i → ℂ) : GroupGL X :=
  X.P k x * (X.P j x)⁻¹

include h
lemma continuousOn_P (j : X.patch) : ContinuousOn (X.P j) (X.U j) :=
  h.sound.cont.comp_continuousOn (h.continuousOn j)

variable [ERep i] [Easy i] [ERep X.n] [Easy X.n]

lemma can_seam (j k : X.patch) :
    Can (esa (fun p : (i → ℂ) × GroupGL X =>
      p.1 ∈ X.U j ∩ X.U k → seam X j k p.1 = p.2)) := by
  have c : ContinuousOn (seam X j k) (X.U j ∩ X.U k) :=
    ((continuousOn_P h k).mono inter_subset_right).mul
      ((continuousOn_P h j).mono inter_subset_left).inv
  have a : Can (INPUT l m, esa (fun p : (i → ℂ) × ℂ =>
      p.1 ∈ X.U j ∩ X.U k → (seam X j k p.1).val l m = p.2)) := by
    refine (can_input_finite (by eff)).mpr fun l => (can_input_finite (by eff)).mpr fun m =>
      (can_esa_iff (by eff) (by eff)).mpr
        (sa_of_cont_rat ((h.sa j).and (h.sa k))
          ((Units.continuous_val.matrix_elem l m).comp_continuousOn c) ?_)
    intro x hx
    have e : X.H.loc (X.lift j x) = X.H.loc (X.lift k x) := h.isEmbedding_coords.injective
      ((h.section_lift _ _ hx.1).trans (h.section_lift _ _ hx.2).symm)
    have v : seam X j k x = _ := mul_inv_eq_of_eq_mul (X.V.P_eq _ _ e)
    exact ⟨(X.V.shift _ _ e).val l m, by simp only [Function.comp_apply,v]; rfl⟩
  esa_via fun p => ∀ l m, p.1 ∈ X.U j ∩ X.U k →
    (seam X j k p.1).val l m = p.2.val l m
  · esa_eff
  · funext p
    exact propext ⟨fun h hx => Units.ext (Matrix.ext fun l m => h l m hx),
      fun h _ _ hx => by rw [h hx]⟩

end OAI.AlgebraicGeometry.ZilberPink.Listing
