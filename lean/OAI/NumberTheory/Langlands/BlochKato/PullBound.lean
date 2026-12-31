module

public import OAI.NumberTheory.Langlands.BlochKato.Wash
import OAI.NumberTheory.Langlands.BlochKato.Float
import OAI.NumberTheory.Langlands.BlochKato.Assay.SceneBand
import OAI.NumberTheory.Langlands.BlochKato.EngineBounds
import OAI.NumberTheory.Langlands.PhaseUnfold

/-! # Pull and discrepancy bounds -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab Filter _root_.MeasureTheory TimeGroup Topology

variable {A : Lab finiteKit}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {E : Engine B} {p : Nat.Primes} {M : Mesh}
  {s : Script B.D A}


lemma Script.Valid.legs (h : s.Valid) (p : Nat.Primes) :
    ∃ l : Finset ℤ, ∀ n ∉ l, ∀ z : PhasePair G p, s.rel (phaseLeg (B.phi p) n z) = 0 := by
  obtain ⟨R,hR⟩ := h.peak_age_compact
  let S : Assay.Scene := ⟨-R,R,∅⟩
  exact ⟨S.legs p,fun _ hn z => s.rel_vanish (hR _ (S.leg_miss hn _ z)).le⟩

namespace Engine

open Analysis.Langlands

lemma pull_eq (h : E.rel.Basic (kappa G)) {l : Finset ℤ}
    (hl : ∀ n ∉ l, ∀ z : PhasePair G p, s.rel (phaseLeg (B.phi p) n z) = 0)
    (x r z) :
    E.pull s x p r z =
      E.Jaxis false s x p z.1 + r * E.Jaxis true s x p z.2 +
      ∑ n ∈ l, B.contact z (.leg n) r * E.Jrel s x (phaseLeg (B.phi p) n z) := by
  refine congrArg (_ + ·) (finsum_eq_finsetSum_of_support_subset _ (fun n hn => ?_))
  by_contra q
  exact hn (by simp [Jrel, hl n q, h.zero_right])

variable [SecondCountableTopology G]


lemma contact_mem (B : Surface G) (p n) {r} (hr : 0 < r) :
    MemLp (fun z => B.contact z (.leg n) r) ⊤ (legMeasure G p) := by
  have f : Measurable (fun z : PhasePair G p => (phaseLeg (B.phi p) n z).1.toAdd) :=
    (show Measurable (phaseLeg (B.phi p) n (p := p)) from (continuous_phaseLeg ..).measurable).fst
  refine memLp_top_of_bound
    (measurable_const.min (measurable_const.mul f.exp)).aestronglyMeasurable 1
    (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, Surface.contact, Age.u, abs_of_nonneg
    (le_min zero_le_one (mul_nonneg hr.le (Real.exp_pos _).le))]
  exact min_le_left ..

lemma CoreLaw.pull_mem (h : E.CoreLaw) (hs : s.Valid) (x p) {r} (hr : 0 < r) :
    MemLp (E.pull s x p r) ⊤ (legMeasure G p) := by
  obtain ⟨l,hl⟩ := hs.legs p
  rw [funext (pull_eq h.rel hl x r)]
  have a i : MemLp (E.Jaxis i s x p) ⊤ (phaseMeasure G p) :=
    (hs.axis_wash i p).read (h.axis i p) x
  have b : MemLp (E.Jrel s x) ⊤ (kappa G) := hs.rel_wash.read h.rel x
  refine ((memLp_top_pull (a false) Measure.quasiMeasurePreserving_fst).add
    ((memLp_top_pull (a true) Measure.quasiMeasurePreserving_snd).const_mul r)).add
    (memLp_finsetSum _ fun n _ => ?_)
  exact (contact_mem _ _ _ hr).mul (memLp_top_pull b (quasiMeasurePreserving_phaseLeg ..))


lemma CoreLaw.leak_mem (h : E.CoreLaw) (hs : s.Valid) (hp : p ∈ B.good)
    {t : Bend G M p A} (ht : t.Valid (rate E.X) s) (x j) :
    MemLp (E.leak s t x j) ⊤ (legMeasure G p) :=
  let hr := M.pos _ j.property
  ((ht.wash j).read (h.ray hp hr) x).sub (h.pull_mem hs x p hr)

end Engine
end OAI.NumberTheory.Langlands.BlochKato
