module

public import OAI.NumberTheory.Langlands.BlochKato.Surveyed
public import OAI.NumberTheory.Langlands.BlochKato.Radar.JetLaws
public import OAI.NumberTheory.Langlands.BlochKato.Section.Fam.Affine
public import OAI.Analysis.Langlands.Age.Laws
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Cap
import OAI.NumberTheory.Langlands.BlochKato.Transverse.Survey.Profile

/-!
# Completing jet laws from the survey

For a short pitch piece at most one leg contributes to the footprint.
Contact composes.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.Transverse

open Section Fam _root_.MeasureTheory Filter Topology

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D}
variable {p : Nat.Primes} {J : Gap F} {c : Corners F}
  {sym : F.Aut → Prop} {j : (p : Nat.Primes) → PhasePair G p → Gap F}


namespace Survey

open Analysis.Langlands

variable (q : Survey c sym J j)
variable [F.Sound] [AxisAPI]
local notation "μ" => legMeasure G p
variable {M : F.Model} {x y : F.Generic}

include q

lemma axis_test (hp : p ∈ B.good) (M : F.Model) (x y) (i) {a} (ha : 0 ≤ a) :
    ∀ᵐ z ∂μ, ∀ s,
      j p z ((twist (-B.axis i a) M).sect x y)
        (F.triangle p s (B.foot z s (B.axis i a)) (M.sect x y)) = 0 := by
  filter_upwards [(q.scan hp).axial_uniform i a] with z hz s
  rw [← B.coe_ax, ← F.ax.cut_sect]
  refine (j p z).zero_trans (hz _) ((j p z).zero ?_)
  have ht := Mask.nonneg_iff.mp ((B.depth p).nonneg ha) (eye i z)
  rw [B.coe_ax]
  cases i
  · rw [B.foot_horizontal]
    simpa only [Fam.monoCut,map_zero,add_zero] using
      F.monoCut_le_triangle p s ht le_rfl (by simp) (M.sect x y)
  · rw [B.foot_vertical]
    simpa only [Fam.monoCut,map_zero,zero_add] using
      F.monoCut_le_triangle p s le_rfl ht (by simp) (M.sect x y)

variable [RRAPI] [SecondCountableTopology G] [T2Space G]

local notation "leg" => phaseLeg (B.phi p) (p := p)

lemma short_test (hs : B.score.Sound) (adm : F.AdmFacts)
    (hm : M.Admissible) (hc : F.Cell x y)
    (hp : p ∈ B.good) {f : Age G} (hf : 0 ≤ f)
    {a b} (hi : f.InPitch (Set.Icc a b)) (hlen : b-a < logPrime p) :
    ∀ᵐ z ∂μ, ∀ {s}, 0 < s →
      j p z ((twist (-B.rel f) M).sect x y)
        (F.triangle p s (B.foot z s (B.rel f)) (M.sect x y)) = 0 := by
  filter_upwards [q.leg_test hs adm hm hc hp hf] with z hz s hs
  by_cases h : ∃ n, (leg n z).1.toAdd ∈ Set.Icc a b
  · obtain ⟨n,hn⟩ := h
    rw [B.foot_rel_leg _ _ hlen hi hn]
    exact hz hs n
  have e (n) : f (leg n z) = 0 := hi _ (fun hn => h ⟨_,hn⟩)
  rw [B.foot_rel]
  simpa [e] using hz hs 0

lemma contact (hs : B.score.Sound) (adm : F.AdmFacts)
    (hm : M.Admissible) (hc : F.Cell x y)
    {d} (hd : Cap d) (hp : p ∈ B.good) :
    ∀ᵐ z ∂μ, ∀ {s}, 0 < s → ∀ t,
      j p z
        (F.triangle p s t ((twist (-d) M).sect x y))
        (F.triangle p s (t + B.foot z s d) (M.sect x y)) = 0 := by
  let P (d) := ∀ M : F.Model, M.Admissible → ∀ᵐ z ∂μ, ∀ {s}, 0 < s → ∀ t,
      j p z
        (F.triangle p s t ((twist (-d) M).sect x y))
        (F.triangle p s (t + B.foot z s d) (M.sect x y)) = 0
  refine hd.pieces P (half_pos (logPrime_pos p)) ?_ ?_ ?_ M hm
  · intro i v a ha M hm
    filter_upwards [q.axis_test hp M x y i ((B.prime v).nonneg ha)] with z hz s hs
    exact (q.film (adm.twist hm _).finite hc hp z).contact hs (hz _)
  · intro a f hf hi M hm
    filter_upwards [q.short_test hs adm hm hc hp hf (hi.mono Set.Ioc_subset_Icc_self)
      (by linarith only [logPrime_pos p])] with z hz s hs
    exact (q.film (adm.twist hm _).finite hc hp z).contact hs (hz hs)
  · intro d e hd he Pd Pe M hm
    filter_upwards [Pe M hm,Pd _ (adm.twist hm (-e))] with z h k s hs t
    rw [neg_add, twist_add, B.foot_add _ _ hd.compact he.compact, ← add_assoc]
    exact (j p z).zero_trans (k hs t) (h hs _)

omit q in
public theorem jet {R : Radar F} (h : R.Surveyed c)
    (hs : B.score.Sound) (adm : F.AdmFacts) : R.JetLaws where
  inv_J := ⟨h.total.cut, fun _ _ _ => h.total.aut ..⟩
  inv_j hp z := ⟨(h.scan hp).cut z, h.aut hp z⟩
  J_of_limit := h.total.limit
  meas hp := (h.scan hp).meas
  cost := h.cost
  rect hm := h.rect hm.finite
  triangle := by
    intro M hm x y hc p hp z s hs t ht
    exact (h.film hm.finite hc hp z).triangle hs ht
  contact := by
    intro M hm x y hc d hd hd' p hp
    exact h.contact hs adm hm hc ⟨hd,hd'⟩ hp

end Survey
end OAI.NumberTheory.Langlands.BlochKato.Transverse
