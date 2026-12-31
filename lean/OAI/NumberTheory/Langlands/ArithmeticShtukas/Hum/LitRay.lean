module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum.String
public import OAI.NumberTheory.Langlands.Rack.MarkGeo
import OAI.NumberTheory.Langlands.BLine.Access
import OAI.NumberTheory.Langlands.Rack.SignedOps
import OAI.NumberTheory.Langlands.BTMetric

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum
open BLine Cyc Rack Ranked
universe u v
variable {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C} {A : Row C} {Ω : Type v}
  {p : ℕ} [Fact p.Prime] {W : Set (BLine (K p)) → Gens S (K p) → Prop}

/-- A fixed straight ray at bounded harmonic time. -/
lemma pace [MarkGeoAPI.{u,v}] (J : JensenTest Ω) (g : Gens S Ω) (x : ℝ → S A)
    (r : ℝ) (lin : ∀ s t, 0 ≤ s → s ≤ t → dist (x s) (x t) = r * (t - s))
    (d : Ω → ℝ) (hd : d ∈ J.h) (h0 : ∀ i, 0 ≤ d i) :
    Mark J S g (fun i => x (d i)) := by
  obtain ⟨b,hb⟩ := (J.bounded hd).upper
  refine MarkGeoAPI.result.segment (Mark.const (x 0)) (Mark.const (x b)) ?_ ?_ ?_
  · intro i
    rw [lin _ _ le_rfl (h0 _), lin _ _ (h0 _) (hb _), lin _ _ le_rfl ((h0 _).trans (hb i))]
    ring
  · simp_rw [lin _ _ le_rfl (h0 _), sub_zero]
    exact J.h.smul_mem _ hd
  · simp_rw [lin _ _ (h0 _) (hb _)]
    exact J.h.smul_mem _ (J.h.sub_mem (J.const_mem _) hd)

lemma Lit.straight [MarkGeoAPI.{u,0}] (x : ℝ → S A) (r : ℝ) (hx : x 0 = 0)
    (lin : ∀ s t, 0 ≤ s → s ≤ t → dist (x s) (x t) = r * (t - s)) :
    Lit W (fun _ t => x t) where
  linear := by
    refine ⟨r, ?_⟩
    intro z hz t ht
    rw [dist_comm, ← hx, lin _ _ le_rfl ht.le, sub_zero]
  hold := by
    intro ε hε
    refine ⟨1, one_pos, ?_⟩
    intro z y _ _ t ht _
    rw [gap_self]
    positivity
  pos _ b _ w hw hw' T := by
    refine (pace T.test _ x r lin (fun z => w z) (T.harm_mem hw) ?_).signed _
    intro i
    simpa [(hw _ i.property).extend_pt] using (hw' _ i.property).le

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Hum
