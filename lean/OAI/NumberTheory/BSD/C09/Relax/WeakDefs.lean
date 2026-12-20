module

public import OAI.NumberTheory.BSD.C09.Relax.UpperDefs
public import OAI.NumberTheory.BSD.Prob.Penalty.Degree
public import OAI.NumberTheory.BSD.Prob.Degree.LawDefs

/-!
# Convergence of degrees by all finite pressure tests

The `Degree.WeakLim` convergence condition does not require surjectivity
of the map on cuts. In the `RLim` (surjective) case, with countably incomplete
ultrafilter, it will be equivalent to relaxation. We require closedness in the
limit only. When eventually all degrees are closed, an equivalent formulation
will be convergence of law for each penalty.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
open HeckeWeil.AR Filter
open scoped Topology

variable {I : Type*} {L : I → Type*} {M : Type*}
  [∀ i, RankLat (L i)] [RankLat M]
  (U : Ultrafilter I) (k : I → ℝ)
  (D : ∀ i, Degree (L i)) (E : Degree M)
  (q : (∀ i, L i) → M)

structure Degree.WeakLim : Prop extends RankCompat U k q where
  closed : E.Closed
  tendsto_top : Tendsto (fun i => k i * (D i).d ⊤) U (𝓝 (E.d ⊤))
  pressure (t : ℝ) (p : Penalty (∀ i, L i)) :
    Tendsto (fun i => k i * (D i).pressure t (p.push (· i))) U (𝓝 (E.pressure t (p.push q)))

variable {U k D E q}

lemma RankCompat.tendsto_cost (h : RankCompat U k q) (p : Penalty (∀ i, L i)) (x) :
    Tendsto (fun i => k i * (p.push (· i)).cost (x i)) U (𝓝 ((p.push q).cost (q x))) := by
  simp only [Penalty.cost, Penalty.push_sum, ← Penalty.sum_mul']
  exact p.tendsto_sum (fun y _ => h.tendsto_gap x y)

namespace Degree.WeakLim
variable (h : WeakLim U k D E q)
include h

lemma call (t : ℝ) :
    Tendsto (fun i => k i * (D i).call t) U (𝓝 (E.call t)) := by
  simpa only [Penalty.zero_push, pressure_zero, neg_neg] using h.pressure (-t) 0

lemma rec_top : Recovers U k D E (fun _ => ⊤) (q (fun _ => ⊤)) := by
  rw [h.lim_top]
  exact ⟨.of_forall fun _ => reg_top _, reg_top _, h.tendsto_top⟩

lemma rec_bot : Recovers U k D E (fun _ => ⊥) (q (fun _ => ⊥)) := by
  rw [h.lim_bot]
  exact ⟨.of_forall fun _ => reg_bot _, reg_bot _, by simp⟩

lemma penalize (p : Penalty (∀ i, L i)) :
    WeakLim U k (fun i => (D i).penalize (p.push (· i))) (E.penalize (p.push q)) q where
  toRankCompat := h.toRankCompat
  closed := h.closed.penalize _
  tendsto_top := by
    simp only [d_penalize _ (reg_top _), mul_sub]
    exact h.tendsto_top.sub (by simpa [h.lim_top] using h.tendsto_cost p (fun _ => ⊤))
  pressure t r := by
    simpa only [Penalty.add_push, pressure_add] using h.pressure t (p + r)

end Degree.WeakLim
end OAI.NumberTheory.BSD

/-!
# Limit of slope laws (at all penalties)

Raw convergence predicate for use with closed degrees. Given rank
compatibility, will be equivalent to `WeakLim`.
-/

namespace OAI.NumberTheory.BSD
open HeckeWeil.AR Filter
open scoped Topology

variable {I : Type*} {L : I → Type*} {M : Type*}
  [∀ i, RankLat (L i)] [RankLat M]
  (U : Ultrafilter I) (k : I → ℝ)
  (D : ∀ i, Degree (L i)) (E : Degree M)
  (q : (∀ i, L i) → M)

namespace Degree

def LawLim : Prop :=
  ∀ p : Penalty (∀ i, L i),
    Tendsto (fun i => ((D i).penalize (p.push (· i))).law.amp (k i)) U
      (𝓝 (E.penalize (p.push q)).law)

namespace LawLim
variable {U k D E q}

lemma law (h : LawLim U k D E q) :
    Tendsto (fun i => (D i).law.amp (k i)) U (𝓝 E.law) := by
  simpa only [Penalty.zero_push, penalize_zero] using h 0

lemma penalize (h : LawLim U k D E q) (p : Penalty (∀ i, L i)) :
    LawLim U k (fun i => (D i).penalize (p.push (· i))) (E.penalize (p.push q)) q :=
  fun r => by simpa only [Penalty.add_push, penalize_add] using h (p + r)

end LawLim
end Degree
end OAI.NumberTheory.BSD
