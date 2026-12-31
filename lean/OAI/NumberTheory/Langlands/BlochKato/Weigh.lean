module

public import OAI.NumberTheory.Langlands.BlochKato.Log
import OAI.NumberTheory.Langlands.BlochKato.PhaseScript

/-!
# Weighing ordinary thermal tests phase by phase

A transfer identity, for arbitrary geometry-dependent measurements vanishing
at zero. Each phase at most sees one slot of the presentation, up to a scaling
factor. We represent the weighted sum of slot measurements as integrals of
scalings of measurements on the phase tones. This is useful especially for
uniform estimates on costs.

See `Plan.Log.Good.weigh`. Slots weighted by degree; phases already include
the `u` density on vertical relative. The scale factor is *not* pushed through a
score-state homogeneity; we do not require the target geometry of each test
to be conical.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato

open Analysis.Langlands

open Lab EN

namespace Test

variable {K : LabelKit} {X : Geo K} {A : Lab K}

def weigh (T : Test X) (z : T.Refs A) (Φ : ∀ H, State H A → ℝ) :=
  ∑ i, T.w i * Φ (T.H i) (z i)

lemma weigh_concat (T U : Test X) (z : T.Refs A) (y : U.Refs A)
    (Φ : ∀ H, State H A → ℝ) :
    (T.append U).weigh (T.concat U z y) Φ = T.weigh z Φ + U.weigh y Φ := by
  simp [append, concat, weigh]
  exact Fintype.sum_sum_type _

lemma weigh_extracts (L : Lottery) (T : L → Test X) (z : ∀ k, (T k).Refs A)
    (Φ : ∀ H, State H A → ℝ) :
    (extract L T).weigh (extracts L T z) Φ = L.avg fun k => (T k).weigh (z k) Φ := by
  simp [extract, extracts, weigh, Lottery.avg, Fintype.sum_sigma, Finset.mul_sum, mul_assoc]

end Test

private lemma warm_rate {K : LabelKit} {G H : Geo K} {J : Interaction G H}
    (h : J.Law) : rate H = rate G := by
  funext A
  trans J (warm (0 : State G A) 1) (warm 0 1)
  · rw [h.warm_left]; simp [h.zero_left, lon_warm]
  · rw [h.warm_right]; simp [h.zero_right, lon_warm]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {E : Engine B} {A : Lab finiteKit}

/-- Measurement at a tone, allowing the reference geometry and scale to vary. -/
def Test.Cost (X : Geo finiteKit) (Φ : ∀ H, State H A → ℝ) (t : Tone A) (y : ℝ) :=
  ∃ H, ∃ c : ℝ, rate H = rate X ∧ 0 < c ∧ y = c * Φ H ((c⁻¹ • t).state H)

lemma Test.Cost.zero {X : Geo finiteKit} {Φ : ∀ H, State H A → ℝ} {y}
    (h : Cost X Φ 0 y) (zero : ∀ H, rate H = rate X → Φ H 0 = 0) : y = 0 := by
  obtain ⟨H,c,e,-,rfl⟩ := h
  simp [zero H e]

open _root_.MeasureTheory TimeGroup

namespace Script.Chart.Presents

variable {C : Chart B A} {s : Script B.D A}

private def div (C : Chart B A) (E : Engine B) (i : Bool) (Φ : ∀ H, State H A → ℝ) : B.D :=
  ∑ j : C.ι, Φ _ (E.refs i C.d C.t j) • C.d j

private lemma weigh_eq (C : Chart B A) (E : Engine B) (i) (Φ : ∀ H, State H A → ℝ) :
    (E.test i C.d).weigh (E.refs i C.d C.t) Φ =
      B.D.deg (div C E i Φ) i := by
  simp [Test.weigh, div, mul_comm, Engine.test]

open Section in
private lemma cost (hc : C.Presents s) (h : E.CoreLaw)
    (i) (Φ : ∀ H, State H A → ℝ)
    (zero : ∀ H, rate H = rate E.X → Φ H 0 = 0)
    (v : LHom B.D ℝ) :
    Test.Cost E.X Φ (s.see v) (v (div C E i Φ)) := by
  rw [← hc.2, script, div, map_sum]
  by_cases hv : ∀ j, v (C.d j) = 0
  · exact ⟨E.X,1,rfl,one_pos,by simp [hv, see_chart, zero _ rfl]⟩
  obtain ⟨j,hj⟩ := not_forall.mp hv
  have age := (v.nonneg (hc.1.slot j).nonneg).lt_of_ne (Ne.symm hj)
  refine ⟨_, _, warm_rate (h.site i (hc.1.slot j)), age, ?_⟩
  rw [hc.1.see_eq v hj, inv_smul_smul₀ hj, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  · intro k _ hk
    rw [map_smul, hc.1.alone v hj hk, smul_zero]

lemma weigh_rel (hc : C.Presents s) (pure : C.Relative) (h : E.CoreLaw)
    (i) (Φ : ∀ H, State H A → ℝ)
    (zero : ∀ H, rate H = rate E.X → Φ H 0 = 0) :
    ∃ f : TimeGroup G → ℝ,
      (∀ z, Test.Cost E.X Φ (s.rel z) (f z)) ∧
      Integrable (fun z => (if i = true then Age.u z else 1) * f z) (kappa G) ∧
      (E.test i C.d).weigh (E.refs i C.d C.t) Φ =
        ∫ z, (if i then Age.u z else 1) * f z ∂kappa G := by
  let d := div C E i Φ
  have hd : B.rel (B.age d) = d := by simp [d, div, pure _]
  refine ⟨B.age d, fun z => hc.cost h i Φ zero (B.readRel z), ?_, ?_⟩
  · cases i
    · simpa using (B.age d).integrable
    · exact (B.age d).integrable_u
  · rw [weigh_eq]
    change B.D.deg d i = _
    conv_lhs => rw [← hd, B.deg_rel]
    cases i <;> simp [Age.H_def, Age.V_def]

lemma weigh_axis (hc : C.Presents s) {i} (pure : C.Axial i) (h : E.CoreLaw)
    (Φ : ∀ H, State H A → ℝ)
    (zero : ∀ H, rate H = rate E.X → Φ H 0 = 0)
    (D : Finset Nat.Primes)
    (off : ∀ p, p ∉ D → ∀ z, s.axis i p z = 0) :
    ∃ g : ∀ p, Phase G p → ℝ,
      (∀ p z, Test.Cost E.X Φ (s.axis i p z) (g p z)) ∧
      (∀ p, Integrable (g p) (phaseMeasure G p)) ∧
      (E.test i C.d).weigh (E.refs i C.d C.t) Φ =
        ∑ p ∈ D, ∫ z, g p z ∂phaseMeasure G p := by
  let x := B.side i (div C E i Φ)
  have hx : B.axis i x = div C E i Φ := by simp [x, div, pure _]
  have hc' (p z) : Test.Cost E.X Φ (s.axis i p z) (B.depth p x z) :=
    hc.cost h i Φ zero (B.readAxis i p z)
  have hs : B.supp x ⊆ D := by
    intro p hp
    by_contra hD
    refine (B.mem_supp _ _).mp hp ?_
    ext z
    have c := hc' p z
    rw [off p hD] at c
    exact c.zero zero
  refine ⟨fun p => B.depth p x, hc', fun p => Mask.integrable _ (B.m_le p), ?_⟩
  rw [weigh_eq, ← hx, B.deg_axis]
  have sum : ∑ p ∈ D, B.prime p (B.depth p x) = x := by
    rw [← Finset.sum_subset hs, B.sum_depth]
    intro p hp hn
    rw [B.mem_supp, not_ne_iff] at hn
    rw [hn, map_zero]
  trans B.mass x
  · simp
  · conv_lhs => rw [← sum]
    simp

end Script.Chart.Presents

lemma Plan.Log.Good.weigh {P : Plan E.remote A} {L : P.Log}
    (h : L.Good) (core : E.CoreLaw) (i)
    (Φ : ∀ H, State H A → ℝ)
    (zero : ∀ H, rate H = rate E.X → Φ H 0 = 0)
    (D : Finset Nat.Primes)
    (off : ∀ k p, p ∉ D → ∀ z, (P.axis i k).axis i p z = 0) :
    ∃ (f : TimeGroup G → ℝ) (g : P.L i → ∀ p, Phase G p → ℝ),
      (∀ z, Test.Cost E.X Φ (P.rel.rel z) (f z)) ∧
      (∀ k p z, Test.Cost E.X Φ ((P.axis i k).axis i p z) (g k p z)) ∧
      Integrable (fun z => (if i then Age.u z else 1) * f z) (kappa G) ∧
      (∀ k p, Integrable (g k p) (phaseMeasure G p)) ∧
      (L.near E i).weigh (L.heat E i) Φ =
        (∫ z, (if i then Age.u z else 1) * f z ∂kappa G) +
          (P.L i).avg (fun k => ∑ p ∈ D, ∫ z, g k p z ∂phaseMeasure G p) := by
  obtain ⟨f,cf,hf,ef⟩ := h.rel.weigh_rel h.relative core i Φ zero
  choose g cg hg eg using fun k =>
    (h.axis i k).weigh_axis (h.axial i k) core Φ zero D (off k)
  refine ⟨f,g,cf,cg,hf,hg,?_⟩
  unfold Plan.Log.heat Plan.Log.near
  rw [Test.weigh_concat, Test.weigh_extracts, ef]
  simp only [eg]

end OAI.NumberTheory.Langlands.BlochKato
