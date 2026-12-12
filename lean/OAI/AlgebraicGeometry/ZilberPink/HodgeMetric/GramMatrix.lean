module

public import OAI.AlgebraicGeometry.ZilberPink.HodgeMetric.ApproximateOrbit
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RDefs
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.RGram
import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.Cusp.CenterReflection
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.FlagCalculus


public section

noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.HodgeMetric

namespace GermGeometry

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems Matrix
open scoped Matrix.Norms.Operator

variable {n : Type} [DecidableEq n] [Fintype n]

open Filter _root_.Topology OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.IteratedPeriods.Monodromy

@[expose] def comb (d : n → ℤ) (j : ℤ) : Mat n :=
  diagonal (fun i => if j ≤ d i then 1 else 0)

@[expose] def harp (d : n → ℤ) (A : GL n ℂ) : Fr n :=
  ⟨comb d,A.val⟩

lemma harp_valid (d : n → ℤ) (A : GL n ℂ) : (harp d A).Valid := by
  refine ⟨fun j => ?_,A.isUnit⟩
  simp [harp,comb,diagonal_mul_diagonal]

lemma harp_fil (d : n → ℤ) (A : GL n ℂ) :
    (harp d A).fil = FlagInterpolation.push A.val (FlagInterpolation.std d) := by
  ext j x
  constructor
  · rintro ⟨v,rfl⟩
    refine ⟨comb d j *ᵥ v,FlagInterpolation.mem_std.mpr ?_,mulVec_mulVec ..⟩
    intro i lt; simp [comb,mulVec_diagonal,not_le.mpr lt]
  · rintro ⟨v,hv,rfl⟩
    refine ⟨v,?_⟩
    have e : comb d j *ᵥ v = v := by
      ext i
      by_cases h : j ≤ d i
      · simp [comb,mulVec_diagonal,h]
      · simp [comb,mulVec_diagonal,h,FlagInterpolation.mem_std.mp hv _ (not_le.mp h)]
    change (A.val * comb d j) *ᵥ v = A.val *ᵥ v
    rw [← mulVec_mulVec,e]

variable {d : n → ℤ} {P : Pairing n}

private lemma crawl {α : Type} {l : Filter α} {A : α → GL n ℂ} {B : GL n ℂ}
    (t : Tendsto (fun i => (A i).val) l (𝓝 B.val)) :
    ConvergesByGauges l (fun i => (harp d (A i)).fil) (harp d B).fil := by
  refine ⟨fun i => (A i).val * B⁻¹.val, ?_,.of_forall fun i => ?_⟩
  · rw [← B.mul_inv]
    exact t.mul_const _
  dsimp only
  rw [harp_fil,harp_fil]
  change _ = FlagInterpolation.push _ _
  rw [← FlagInterpolation.push_mul,mul_assoc,Units.inv_mul,mul_one]

private lemma passes {A : ℝ → GL n ℂ} {B : GL n ℂ}
    (t : Tendsto (fun i => (A i).val) atTop (𝓝 B.val))
    (p : ∀ᶠ i in atTop, P.Positive (harp d (A i)).fil)
    (u : ∀ j, IsUnit ((harp d B).gram P j)) :
    P.Positive (harp d B).fil := by
  obtain ⟨F,f⟩ := FlagLimit.of_proj p (by
    intro j
    have c : Tendsto (fun i => (harp d (A i)).columns j) atTop (𝓝 ((harp d B).columns j)) :=
      t.mul_const _
    have g : Tendsto (fun i => (harp d (A i)).gram P j) atTop
        (𝓝 ((harp d B).gram P j)) :=
      ((c.star.mul_const _).mul c).add_const _
    exact ⟨_, (((c.mul ((mat_inv_analytic (u j)).continuousAt.tendsto.comp g)).mul
      c.star).mul_const P.Q).congr' (p.mono fun i h => (harp_valid _ _).gram_proj h j)⟩)
  rw [ConvergesByGauges.unique (crawl t) (SchwarzBounds.Foam.crawl_of_flagLimit f)]
  exact f.positive

lemma isOpen_positive {A : ℝ → GL n ℂ} (t : Continuous (fun y => (A y).val)) :
    IsOpen {y | P.Positive (harp d (A y)).fil} :=
  isOpen_iff_mem_nhds.mpr (fun _ p => SchwarzBounds.Foam.crawl_positive (crawl (t.tendsto _)) p)

lemma gram_unit {A} (p : P.Positive (harp d A).fil) (j) : IsUnit ((harp d A).gram P j) :=
  (harp_valid ..).gram_unit p j

lemma propagate {A : ℝ → GL n ℂ} (t : Continuous (fun y => (A y).val))
    {r : ℝ} (p : P.Positive (harp d (A r)).fil)
    (u : ∀ y, r ≤ y → ∀ j, IsUnit ((harp d (A y)).gram P j))
    (y) (h : r ≤ y) : P.Positive (harp d (A y)).fil := by
  let S := {x : Set.Ici r | P.Positive (harp d (A x)).fil}
  have so : IsOpen S := (isOpen_positive t).preimage continuous_subtype_val
  have sc : IsClosed S := by
    apply IsSeqClosed.isClosed
    intro x a hx ta
    exact passes (A := fun i => A (x ⌊i⌋₊)) (((t.comp continuous_subtype_val).tendsto a).comp
      (ta.comp tendsto_nat_floor_atTop)) (.of_forall fun _ => hx _) (u _ a.property)
  have : PreconnectedSpace (Set.Ici r) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ici
  change (⟨y,h⟩ : Set.Ici r) ∈ S
  exact ((isClopen_iff.mp ⟨sc,so⟩).resolve_left
    (Set.Nonempty.ne_empty (show S.Nonempty from ⟨⟨r,Set.self_mem_Ici⟩,p⟩))).ge
    (show (⟨y,h⟩ : Set.Ici r) ∈ Set.univ from trivial)

end GermGeometry
end OAI.AlgebraicGeometry.ZilberPink.HodgeMetric
