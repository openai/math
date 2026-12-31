module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Forecast
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle.Mean
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Ripple.Dew
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Ripple.Pollen
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Ripple.Scent

/-!
# Mint-weight prediction lemmas
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle

open LatticeModifications Sweep

open Peak MeasureTheory Filter Topology

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G]
 {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {Ω : Jordan μ}
 {d : ℕ}

variable {V : Set G}

lemma Kindled.origin {r : Jordan μ → Ripple} {z}
    (k : Kindled V r z) (pattern : Pattern V d r) (pool : Consistent V r)
    (h : Thick V Ω) {p} (fit : (r Ω).Fits p) :
    ev p 0 0 = z := by
  apply Ripple.read_origin (G := G) fit
  intro ε pos
  obtain ⟨p,test⟩ := k Ω h ε pos
  refine ⟨_,pool _ h p,fun i => ⟨?_,test _ i.prop⟩⟩
  obtain ⟨_,fit,_⟩ := pattern _ (h.drop i.prop)
  exact ⟨_,fit⟩

lemma Kindled.flow {r : Jordan μ → Ripple} {z}
    (k : Kindled V r z) (pattern : Pattern V d r) (pool : Consistent V r)
    (h : Thick V Ω) :
    (r Ω).Flow d z := by
  obtain ⟨p,fit,deg⟩ := pattern Ω h
  exact ⟨_,deg,fit,k.origin pattern pool h fit⟩


variable {E : Type*} [MetricSpace E]
 {R : Jordan μ → E → Ripple}
 {S : Set E} {L : E → ℂ} {w : E}

lemma rises_early (h : Thick V Ω)
    (pattern : ∀ v ∈ S, Pattern V d (fun k => R k v))
    (pool : ∀ v ∈ S, Consistent V (fun k => R k v))
    (k : ∀ v ∈ S, Kindled V (fun k => R k v) (L v))
    (hf : Ripple.Wafts (R Ω) w S)
    (cl : w ∈ closure S) (ct : ContinuousWithinAt L S w) :
    (R Ω w).Rises d (L w) :=
  Ripple.rises_of_flow hf cl ct fun v vS =>
    (k v vS).flow (pattern _ vS) (pool _ vS) h


/-- The late leading value via fine-piece fitting. Accuracy
δ for that piece needs only early/late weights close enough to
their desired values (early: orbit at a point x; late: w). -/
lemma rises_late (wet : Thick V Ω)
    (pattern : ∀ v ∈ S, Pattern V d (fun k => R k v))
    (pool : ∀ v ∈ S, Consistent V (fun k => R k v))
    (hf : Ripple.Wafts (R Ω) w S)
    (cl : w ∈ closure S)
    {f : G → E} {z : ℂ} (m : Mean Ω (L ∘ f) z)
    (sample : ∀ x ∈ Ω, f x ∈ closure S ∧ ContinuousWithinAt L S (f x))
    (pay : ∀ δ, 0 < δ → ∃ r > 0,
      ∀ᶠ p : Finpartition Ω in atBot,
        ∀ k ∈ drops p, ∀ x ∈ k, ∀ u ∈ S, ∀ v ∈ S, dist u (f x) < r → dist v w < r →
          ∃ q, (R k v).Fits q ∧ dist (ev q 0 0) (L u) ≤ δ) :
    (R Ω w).Rises d z := by
  apply Ripple.rises_pooled (row m.pos) atBot hf (m.tendsto m.pos)
  intro ε pos
  obtain ⟨r,rpos,t⟩ := pay _ (half_pos pos)
  obtain ⟨v,vS,h⟩ := Metric.mem_closure_iff.mp cl _ (lt_min pos rpos)
  rw [dist_comm,lt_min_iff] at h
  filter_upwards [t] with p tp
  refine ⟨v,vS,h.1.le,pattern _ vS Ω wet,pool _ vS Ω wet p,fun i => ?_⟩
  obtain ⟨_,_,sub,mem⟩ := row_ok m.pos p i
  obtain ⟨b,ct⟩ := sample _ (sub mem)
  obtain ⟨t,tpos,near⟩ := Metric.continuousWithinAt_iff.mp ct _ (half_pos pos)
  obtain ⟨u,uS,g⟩ := Metric.mem_closure_iff.mp b _ (lt_min tpos rpos)
  rw [dist_comm,lt_min_iff] at g
  obtain ⟨q,fit,e⟩ := tp _ i.prop _ mem u uS v vS g.2 h.2
  exact ⟨q,fit,(dist_triangle _ _ _).trans
    ((add_le_add e (near uS g.1).le).trans (by linarith))⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Mizzle
