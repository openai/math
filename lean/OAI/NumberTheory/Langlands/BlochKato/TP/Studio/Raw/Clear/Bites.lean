module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Dust
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Raw.Facets
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RawPortal
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Bar.Cast
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Woven
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.DyeCast
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.PairCuts

/-!
# Eligible bites inherit presentations
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Function Filter
open scoped ENNReal

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [BorelSpace K]
variable {E : ℕ → Point} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
variable {P : Packets K} {b : ℕ → ℝ} {T : Point.Transfer E Scale.uf.ultra s κ}
variable {U : Raw P b T} {I : ℕ → Type}

namespace Raw.Clear

open Bar Envelope
open scoped DC

private theorem high_calm (p q : Submodule T.target.R (U.ambient I))
    (hc : (P.hbar I b).Calm U.w) :
    (P.hbar I b).Calm (high U.w p q) := by
  intro d hd L
  filter_upwards [hc d hd L] with ε he v hv
  obtain ⟨ha,hb⟩ := he v hv
  exact ⟨congrArg (onInterval p q) ha, fun hh ↦ congrArg (onInterval p q) (hb hh)⟩

variable [Grid.Theory] [RawPortal] (h : U.Clear I) (ha : U.Air I)
variable {p q : (U.F I).A.Sub} (hp : (U.crew I).elig p) (hq : (U.crew I).elig q) (pq : p ≤ q)

local notation "t" => P.hbar I b
local notation "F" => Fabric.bite (U.F I) p q

include h ha hp hq pq

/-- Bite inherits a fueled, calm presentation, and monicity on facets. -/
theorem bites :
    (∃ (M : Type) (_ : AddCommGroup M) (_ : Module T.target.R M), ∃ X,
      (t).Fueled X (P.wind I b) ∧ (t).Calm X ∧
        ∃ f : Lens.T T.target.R M ⟶d (F).A, (t).Dye X F (hyperScore I K) f) ∧
    (∀ {a c : HD I K}, 0 ≤ a → 0 ≤ c → U.Facet a c → (F).Monic {c} a) := by
  obtain ⟨g,hg,rfl⟩ := hp
  obtain ⟨l,hl,rfl⟩ := hq
  have le := fold_le_fold.mp pq
  have fuel := h.ok.fueled ha h.batch
  have fp := h.prism hg h.bar
  have fq := h.prism hl h.bar
  have src := high_fueled fp fq le fuel
  have dye := (P.woven I b).dye fuel fp fq le
  refine ⟨⟨_,_,_,_,src,high_calm _ _ (h.ok.calm h.batch),_,dye⟩, ?_⟩
  rintro a c ha hc ⟨v,av,w,cw,nv,nw,hd⟩
  have m := src.toSeed.sat_meet (ha.trans av) (hc.trans cw) nv nw ((hd _ hg).touch le)
  exact Fabric.monic_singleton_left ha hc
    ((dye.cast src.toSource).meets (m.shrink sat_mono av cw))

theorem bite_loupe : (F).Loupe := by
  obtain ⟨_,_,_,_,src,-,_,dye⟩ := (h.bites ha hp hq pq).1
  exact (dye.reveals src.toSeed).loupe

theorem bite_cast :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module T.target.R M), ∃ X,
      (t).Fueled X (P.wind I b) ∧ (t).Calm X ∧
        ∃ η : M →ₗ[T.target.R] (F).A, (t).Cast X F η := by
  obtain ⟨_,_,_,_,src,calm,_,dye⟩ := (h.bites ha hp hq pq).1
  exact ⟨_,_,_,_,src,calm,_,dye.cast src.toSource⟩

end Raw.Clear

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
