module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.StageProbe
public import OAI.NumberTheory.Langlands.ArtinLaw
public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Wire
import OAI.NumberTheory.Langlands.Base.PalettesBase
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.MatchPort
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.IsSlots.SlotLattice
import OAI.NumberTheory.Langlands.ArithPortBasic

/-!
# Powered stages via epoch amplification
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith

variable [HaveGroupingKit] [HaveCanSpec]

private theorem goodWire {B : Base} [B.Regular] [Full B.R] {K : Set GField} {x : Hub B.R} {F : GField}
    (hF : F ∈ K) {w} (hw : 0 < w) (hx : x.Works B.pal K 1 w) :
    (EpochWire.mk x.X (x.slot F)).Good (B.artin F) w :=
  (hx.active hF).goodWire one_pos hw (B.palGood.good (Set.mem_univ F))
    B.valid_P (B.palGood.prime (Set.mem_univ F))

open TopologicalSpace

omit [HaveGroupingKit] [HaveCanSpec] in
private theorem profiles_dense (K : GField) : ∃ f : ℕ → Profile K.G, DenseRange f := by
  have iso : Isometry (Profile.toL1 (G := K.G)) := fun _ _ => rfl
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  have : SecondCountableTopology (Profile K.G) :=
    iso.isUniformInducing.isInducing.secondCountableTopology
  exact ⟨_, denseRange_denseSeq _⟩

theorem Probe.power [HaveHorizonFrob] (B : Base) [B.Regular] [Full B.R] (g : Probe B.R) :
    StagePower B := by
  intro K x s w hw hx hs
  have hy : (s.hub w).Works B.pal Set.univ 1 w := hs.holds hw.le
  have gx := goodWire (Set.self_mem_Iic (a := K)) hw hx
  have gy := goodWire (Set.mem_univ K) hw hy
  obtain ⟨t,ht⟩ := profiles_dense K
  obtain ⟨M,hm,r,p,q,h⟩ : ∃ M : B.R.Bundle, M.Neutral ∧ M.rank = 1 ∧
      ∃ (p : BPort x.X M) (q : BPort (s.hub w).X M),
        ∀ i, p.cut (x.slot K (t i)) = q.cut ((s.hub w).slot K (t i)) := by
    obtain ⟨M,p,q,hm,r,h⟩ := g (B.valid_artin K) (B.horizon_artin K) gx gy t
    exact ⟨M,hm,r,p,q,h⟩
  have eq : p.cut ∘ x.slot K = q.cut ∘ (s.hub w).slot K :=
    ht.equalizer (p.cut_continuous.comp
      (hx.active Set.self_mem_Iic).toIsSlots.continuous_slot)
      (q.cut_continuous.comp (hy.active (Set.mem_univ K)).toIsSlots.continuous_slot)
      (funext h)
  simp only [Hub.amp_at]
  apply match_port hw hx.neutral hy.neutral (hx.rank.trans (one_mul _))
    (hy.rank.trans (one_mul _)) hm r p q
  intro F hF f
  rw [← hx.refine hF Set.self_mem_Iic hF, ← hy.refine trivial trivial hF]
  exact congrFun eq _

theorem poweredAPI [HaveHorizonFrob] [EpochAmplification] : PoweredAPI where
  identify {B} _ {_ _ _ _} hw hx hs := Probe.power B (probe B) hw hx hs

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
