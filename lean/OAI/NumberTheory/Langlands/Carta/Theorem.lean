module

public import OAI.NumberTheory.Langlands.Carta.Series
public import OAI.NumberTheory.Langlands.Carta.Eigen
import OAI.NumberTheory.Langlands.HilbRep.Basic

/-!
# Dictionary theorem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Carta

open Filter _root_.MeasureTheory Topology _root_.NumberField
open scoped Matrix InnerProductSpace

set_option autoImplicit false



variable (F : Type) [Field F] [NumberField F] (n : ℕ)
local notation "A" => atlas F n

open ArchGL

variable [WellDefined] [Injectivity] [HasFlath]

lemma arch (P : UCusp F n) {π : Global F n} (e : π.IsIso P.rep)
    (v : InfinitePlace F) (t : (P.loc v).ArchTempered) (s : Shape n) :
    (A).ArchMatch π v s ↔ (A).Valid v s ∧ s.labels = (P.loc v).archBlocks := by
  unfold Atlas.ArchMatch
  rw [component F n P e]
  refine and_congr_right (fun h => ?_)
  have o := model F n v _ h
  constructor
  · intro i
    exact (o.congr i).unique t.of
  · intro l
    rw [l] at o
    exact o.isIso t.of

omit [WellDefined] [Injectivity] in
lemma infinity (P : UCusp F n) {π : Global F n} (e : π.IsIso P.rep)
    (v : InfinitePlace F) (t : (P.loc v).ArchTempered) :
    ∃ s, (A).ArchMatch π v s := by
  obtain ⟨_, val, ι, _, _, b, h, rfl, i⟩ := t
  refine ⟨⟨ι, b, h⟩, fun j => ?_, (component F n P e _ _).mpr i.symm⟩
  have mem : b j ∈ Finset.univ.val.map b := by simp
  exact ⟨val.degree _ mem, val.unitary _ mem⟩


theorem dictionary [NeZero n] [Satake.Law] [HaveUnipotentDHaar F]
    [HasFiniteVolume] [Operations] [Irreducibility]
    (sp : SpectralConvention.Specification F n)
    (cs : ArchInduction F n)
    (unit : ∀ (P : UCusp F n) (v : FinPlace F), (P.loc v).Spherical →
      ∀ z ∈ P.satake v, ‖z‖ = 1)
    (temp : ∀ (P : UCusp F n) (v : InfinitePlace F), (P.loc v).ArchTempered) :
    Dictionary F n where
  charter := {
    fields := fields F n
    charts := atlas_charts F n
    quotient := quotient F n
    periods := periods F n sp
    series := series F n cs
    cusp _ := isoCusp F n
    regular _ h :=
      let ⟨P, e⟩ := (cusp_iff F n sp _).mp h
      regular F n P e (unit P) (fun v => infinity F n P e v (temp P v))
  }
  cusp := cusp_iff F n sp
  component := component F n
  satake := satake F n
  arch P _ e v := arch F n P e v (temp P v)

end OAI.NumberTheory.Langlands.Carta
