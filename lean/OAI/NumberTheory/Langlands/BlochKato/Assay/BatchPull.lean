module

public import OAI.NumberTheory.Langlands.BlochKato.Assay.Batch
import OAI.NumberTheory.Langlands.BlochKato.PlanRead

/-! # Pulling back response records to rays -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Assay

open EN Lab TimeGroup Filter UFrame
open scoped RealInnerProductSpace

section

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {E : Engine B} {A : Lab finiteKit}
  {L : Bool → Lottery} {p : Pad E.remote A L} {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {W : Logbook G L V} {S : Scene} {C : ℝ}

omit [InnerProductSpace ℝ V] in
lemma Entry.pull (h : Entry E p W S C) (k : joint L) (q r z x) :
    E.pull (p.plan.cell k).s x q r z =
      E.Jaxis false (p.axis false k.1) x q z.1 +
        r * E.Jaxis true (p.axis true k.2) x q z.2 +
        ∑ n ∈ S.legs q,
          B.contact z (.leg n) r * E.Jrel p.rel x (phaseLeg (B.phi q) n z) := by
  have e (a) : E.Jrel (p.plan.cell k).s x a = E.Jrel p.rel x a := by
    rw [Engine.Jrel, h.valid.cell_rel]; rfl
  simp only [Engine.pull, e, Engine.Jaxis, h.valid.cell_axis]
  rw [finsum_eq_finsetSum_of_support_subset _ (s := S.legs q)]
  · rfl
  · intro n ne; by_contra hn
    exact ne (by dsimp only; rw [h.off x (S.leg_miss hn _ z), mul_zero])

lemma Entry.book_pull (h : Entry E p W S C) (k : joint L) (q r z x) :
    W.pull B x k q r z =
      ⟪W.axis false k.1 q z.1, x⟫ + r * ⟪W.axis true k.2 q z.2, x⟫ +
        ∑ n ∈ S.legs q,
          B.contact z (.leg n) r * ⟪W.rel (phaseLeg (B.phi q) n z), x⟫ := by
  rw [Logbook.pull, finsum_eq_finsetSum_of_support_subset]
  intro n ne; by_contra hn
  exact ne (by dsimp only; rw [(h.fits.rel _ (S.leg_miss hn _ z)).2, inner_zero_left, mul_zero])

end

variable {I V : Type} {G : I → Type}
  [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)]
  [∀ i, CompactSpace (G i)] [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  {B : ∀ i, Surface (G i)} {A : I → Lab finiteKit}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (U : UFrame I) (E : ∀ i, Engine (B i)) {L : Bool → Lottery}
  (p : ∀ i, Pad (E i).remote (A i) L)
  (c : ∀ i, Chart (E i).X (A i) V)
  (W : ∀ i, Logbook (G i) L V) (S : Scene) (C : ℝ)

variable {U E p c W S C} [∀ i, SecondCountableTopology (G i)] [FiniteDimensional ℝ V]

lemma contact_tame (U : UFrame I) (B : ∀ i, Surface (G i))
    (q) {r} (hr : 0 < r) (n : ℤ) :
    U.Tame (fun i => legMeasure (G i) q) (fun i z => (B i).contact z (.leg n) r) := by
  refine ⟨⟨Set.Icc 0 1, isCompact_Icc, Eventually.of_forall fun i =>
    Eventually.of_forall fun z =>
      ⟨le_min zero_le_one (mul_nonneg hr.le (Real.exp_pos _).le), min_le_left ..⟩⟩,
    Eventually.of_forall fun i => ?_⟩
  have f : Measurable (fun z : PhasePair (G i) q =>
      (phaseLeg ((B i).phi q) n z).1.toAdd) :=
    (show Measurable (phaseLeg ((B i).phi q) n (p := q)) from (continuous_phaseLeg ..).measurable).fst
  exact (measurable_const.min (measurable_const.mul f.exp)).aestronglyMeasurable

lemma Batch.pull (h : Batch U E p c W S C) (k : joint L) (q) {r} (hr : 0 < r)
    {w} (hw : U.Tame (fun i => legMeasure (G i) q) w) :
    Patch U (fun i => legMeasure (G i) q)
      (fun i x z => w i z * (E i).pull ((p i).plan.cell k).s ((c i).pt x) q r z)
      (fun i x z => w i z * (W i).pull (B i) x k q r z) := by
  have hm := thick_pair U G q
  have axes := (h.axis false k.1 q hm hw (slide_fst U G q)).add
    (h.axis true k.2 q hm (hw.mul (Tame.const r)) (slide_snd U G q))
  have legs := Patch.sum (S.legs q) fun n =>
    h.rel hm (hw.mul (contact_tame U B q hr n))
      (slide_leg U G q (fun i => (B i).phi q) n)
  refine (axes.add legs).congr (fun x => h.entry.mono fun i hi z => ?_)
    (fun x => h.entry.mono fun i hi z => ?_)
  · rw [hi.pull]
    simp only [mul_add, Finset.mul_sum, mul_assoc]
  · rw [hi.book_pull]
    simp only [mul_add, Finset.mul_sum, mul_assoc]

end OAI.NumberTheory.Langlands.BlochKato.Assay
