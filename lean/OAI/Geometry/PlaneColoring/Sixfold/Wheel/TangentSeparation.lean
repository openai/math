module

public import OAI.Geometry.PlaneColoring.Sixfold.Wheel.Gap
import OAI.Geometry.PlaneColoring.Cover.BeamPairs
import OAI.Geometry.PlaneColoring.Fan.Directions

/-!
# Gap selector for separating tangent signs at a pair blocker
-/

open OAI.Tactic

public section

noncomputable section

namespace OAI.Geometry.PlaneColoring.Sixfold

namespace Wheel

open FiniteModel Fan Words

namespace Trial

variable {l : Lot} {i : Ix} (T : Trial l i)

open Filter _root_.Topology
open scoped InnerProductSpace

variable {a b : Color}

structure Sep (a b : Color) (d : D) : Prop where
  a_neg : ¬ T.f.InInner d.gap.opp (T.H.ThroughTangent T.x a)
  b_pos : ¬ T.f.InInner d.gap (T.H.ThroughTangent T.x b)
  a_any : T.H.Through T.x b → ¬ T.f.InInner d.gap.opp (T.H.Tangent T.x a)
  b_any : T.H.Through T.x a → ¬ T.f.InInner d.gap (T.H.Tangent T.x b)

/-- Oriented sign pattern at diameter θ (no bins). -/
private structure Pattern (θ : ℝ) (a b : Color) (minus : Prop) : Prop where
  at_a : ∀ u, T.H.ThroughTangent T.x a u → (⟪ray u, ray θ⟫_ℝ < 0 ↔ minus)
  at_b : ∀ u, T.H.ThroughTangent T.x b u → (⟪ray u, ray θ⟫_ℝ < 0 ↔ ¬ minus)
  any_a : T.H.Through T.x b → ∀ u, T.H.Tangent T.x a u → (⟪ray u, ray θ⟫_ℝ < 0 ↔ minus)
  any_b : T.H.Through T.x a → ∀ u, T.H.Tangent T.x b u → (⟪ray u, ray θ⟫_ℝ < 0 ↔ ¬ minus)

private lemma signs_opposite {x y : ℝ} (h : x * y < 0) : (x < 0 ↔ ¬ y < 0) := by
  rcases mul_neg_iff.mp h with ⟨hp,hn⟩|⟨hn,hp⟩ <;> simp [hn,hp.not_gt]

private lemma pattern_exists {θ : ℝ}
    (h : T.H.Reading T.x θ {a,b}) : ∃ m, T.Pattern θ a b m := by
  -- Use a representative tangent of a; choose through if possible.
  obtain ⟨s,hs,hthrough⟩ :
      ∃ s, T.H.Tangent T.x a s ∧ (T.H.Through T.x a → T.H.ThroughTangent T.x a s) := by
    by_cases ha : T.H.Through T.x a
    · obtain ⟨s,hs⟩ := ha
      exact ⟨s,hs.tangent,fun _ => hs⟩
    obtain ⟨s,hs⟩ := Cover.tangent_of_mem (show a ∈ T.H.M T.x by simp [T.full])
    exact ⟨s,hs,fun h => (ha h).elim⟩
  have h' : T.H.Reading T.x θ {b,a} := (Finset.pair_comm a b) ▸ h
  refine ⟨⟪ray s, ray θ⟫_ℝ < 0, ?_, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨v,hv⟩ := Cover.tangent_of_mem (show b ∈ T.H.M T.x by simp [T.full])
    exact (signs_opposite (h.opposite_dots hu hv)).trans
      (signs_opposite (h.opposite_dots (hthrough ⟨u,hu⟩) hv)).symm
  · exact fun _ hu => signs_opposite (h'.opposite_dots hu hs)
  · rintro ⟨v,hv⟩ u hu
    exact (signs_opposite ((mul_comm ..).symm.trans_lt (h'.opposite_dots hv hu))).trans
      (signs_opposite ((mul_comm ..).symm.trans_lt (h'.opposite_dots hv hs))).symm
  · exact fun ha _ hu =>
      signs_opposite ((mul_comm ..).symm.trans_lt (h.opposite_dots (hthrough ha) hu))

lemma sep_exists (h : T.H.Letter T.x {a,b}) :
    ∃ d : D, d.ok l ∧ T.Sep a b d := by
  obtain ⟨t,h⟩ := h
  obtain ⟨θ,hr,d,g⟩ :=
    ((h.eventually.filter_mono nhdsWithin_le_nhds).and (T.eventually_gap t)).exists
  obtain ⟨m,hp⟩ := T.pattern_exists hr
  have pos {s : Prop} {P : ℝ → Prop} (hs : s)
      (h : ∀ u, P u → (⟪ray u, ray θ⟫_ℝ < 0 ↔ s)) :
      ¬ T.f.InInner d.gap.opp P := by
    intro hi; obtain ⟨u,hu,hu'⟩ := g.pos hi
    exact hu.not_gt ((h u hu').mpr hs)
  have neg {s : Prop} {P : ℝ → Prop} (hs : ¬s)
      (h : ∀ u, P u → (⟪ray u, ray θ⟫_ℝ < 0 ↔ s)) :
      ¬ T.f.InInner d.gap P := by
    intro hi; obtain ⟨u,hu,hu'⟩ := g.neg hi
    exact hs ((h u hu').mp hu)
  by_cases hm : m
  · have hm' : ¬¬m := fun h => h hm
    exact ⟨d,g.ok,pos hm hp.at_a,neg hm' hp.at_b,
      fun h => pos hm (hp.any_a h), fun h => neg hm' (hp.any_b h)⟩
  · refine ⟨d.opp,g.ok.opp,?_,?_,?_,?_⟩
    · rw [D.gap_opp,g.ok.opp_opp]; exact neg hm hp.at_a
    · rw [← D.gap_opp]; exact pos hm hp.at_b
    · rw [D.gap_opp,g.ok.opp_opp]; exact fun h => neg hm (hp.any_a h)
    · rw [← D.gap_opp]; exact fun h => pos hm (hp.any_b h)
