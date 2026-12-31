module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness
import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasHinge.Limit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.OpenBar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars

/-!
# Atlas price at width zero

Variance check for `Atlas.Valid`. For a *given* compatible family
of valid Lie labels with crossing rules on a scalar tape and cells priced
on enough open sets at width zero, we can use an atlas with those cells.

The price-to-separation argument follows `../../ArithmeticIntersections/Tape/Label/ArtinPhase`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AtlasHinge

open ArithmeticIntersections Set Filter Topology

section
variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type}

/-- Quote with constant `c`, candidate `fc:axes:cellbound` at width zero. -/
def Priced (l : t.Label G) (s : Set G) (c : ℝ) : Prop :=
  ∀ B, (t.S B 0).Rational (l.cell B 0 sᶜ) ∧
    (t.S B 0).deg - ((t.S B 0).d (l.cell B 0 sᶜ)).toReal ≤
      t.mult * B.moment * (c * B.age * Real.log (2 / B.band.len))

variable [TopologicalSpace G]

def Enough (l : t.Label G) : Prop :=
  ∀ K U : Set G, IsCompact K → IsOpen U → K ⊆ U →
    ∃ s c, IsOpen s ∧ K ⊆ s ∧ s ⊆ U ∧ Priced l s c

variable [Group G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem Enough.separation [LengthComplete R.G] {l : t.Label G} (he : Enough l)
    (ht : t.Valid) (hl : l.Valid) : l.Separation := by
  intro K U hK hU hKU
  obtain ⟨s,c,ho,h₁,h₂,h⟩ := he K U hK hU hKU
  refine ⟨L, ht.pos, fun x _ _ => ?_⟩
  let cost (a : ℝ) := (Real.exp x - 1) * (c * a * Real.log (2 / x))
  have lim : Tendsto cost (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous cost := by unfold cost; fun_prop
    simpa [cost] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨cost, lim, fun B e =>
    ⟨B.openBar ho.measurableSet, ?_, B.openBar_lsc _ ho,
      B.interiorBar_mono h₁, B.interiorBar_mono h₂, ?_⟩⟩
  · have hb : l.Regular (B.bar ho.measurableSet) := by
      refine hl.regular_of_fit ht (w := 0) (Box.bar_le_profile _) ?_
      rw [hl.slot_bar_self ht]
      exact (h B).1
    exact hb.congr hl ht (B.openBar_ae_eq _).symm
  · rw [Tape.Label.qdeg, (hl.slot_laws ht B 0).of_ae_eq (B.openBar_ae_eq _),
      hl.slot_bar_self ht]
    refine (div_le_iff₀ ht.mult_pos).mpr ((h B).2.trans ?_)
    have upper : B.band.upper = Real.exp x * B.band.lower := by
      rw [← e, FBand.len, FBand.lower, ← Real.exp_add, sub_add_cancel]
      rfl
    rw [e, Box.moment, FBand.moment, upper]
    unfold cost
    exact le_of_eq (by ring)

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] in
private theorem enough_congr {l l' : t.Label G} (he : Enough l)
    (eq : ∀ B w {s}, MeasurableSet s → l'.cell B w s = l.cell B w s) :
    Enough l' := by
  intro K U hK hU hKU
  obtain ⟨s,c,ho,h₁,h₂,h⟩ := he K U hK hU hKU
  refine ⟨s,c,ho,h₁,h₂,fun B => ?_⟩
  rw [eq _ _ ho.measurableSet.compl]; exact h B

omit [CompactSpace G] in
private theorem localAt_congr {l l' : t.Label G} {p} {h : P.Eval p → G}
    (hc : l.LocalAt p h)
    (eq : ∀ B w {s}, MeasurableSet s → l'.cell B w s = l.cell B w s) :
    l'.LocalAt p h where
  disjoint B w a b s hab hs := by
    unfold Tape.Label.spCell
    rw [eq _ _ hs, eq _ _ hs.compl]
    exact hc.disjoint B w hab hs
  cross {j B C} w a b s e hj hs := by
    unfold Tape.Label.spCell
    have hm : MeasurableSet ((· * h e ^ j) ⁻¹' s) :=
      (continuous_id.mul continuous_const).measurable hs
    rw [eq _ _ hm, eq _ _ hs]
    exact hc.cross w e hj hs

end

theorem atlas {B : Base} [LengthComplete B.R.G] {T : Tower B} [T.Valid]
    {t : Tape B.P (1/50)} (uses : t.uses = univ) (ht : t.Valid) (full : t.Full)
    (l : ∀ q : LieQuotient T.K, t.Label q.G)
    (valid : ∀ q, (l q).Valid)
    (compat : ∀ {q r} (h : q ≤ r) B w {s}, MeasurableSet s →
      (l q).cell B w s = (l r).cell B w (LieQuotient.projOfLE h ⁻¹' s))
    (hc : ∀ q {p}, p ∈ (T.motion q).retained → (l q).LocalAt p ((T.motion q).h p))
    (he : ∀ q, Enough (l q)) :
    ∃ m : t.Label T.K, (⟨t,m⟩ : T.Atlas).Valid ∧
      ∀ q B w {s}, MeasurableSet s →
        m.cell B w ((q : LieQuotient T.K).proj ⁻¹' s) = (l q).cell B w s := by
  obtain ⟨m,hm,eq⟩ := limit l valid compat
  refine ⟨m,⟨uses,ht,full,hm,fun q => ?_⟩,eq⟩
  change (m.post q.proj).Phase _
  have hv := hm.post q.proj q.proj_surjective
  have level := Tower.Valid.level q
  exact {
    tape := ht
    motion := level.valid
    label := hv
    separation := (enough_congr (he q) (eq q)).separation ht hv
    subset := by rw [uses]; apply subset_univ
    localAt h := localAt_congr (hc q h) (eq q)
    horizon := level.horizon
  }

end OAI.NumberTheory.Langlands.FundamentalCurve.AtlasHinge
