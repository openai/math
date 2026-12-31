module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Criterion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Models.ModelFuel
public import OAI.NumberTheory.Langlands.Degree.DegreeMesh
import Mathlib.Order.Monotone.Extension

/-! Bridge the scalar input to HN meshes of degrees. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle

open scoped Matrix.Norms.Elementwise ENNReal

open Ledger

universe u

theorem ScalarMesh.of_degree
    (hm : ∀ {L : Type u} [CompleteLattice L] [Ranked L] [CutOK L]
      (D : Degree L), D.hn.L2 → ∀ {ε : ℝ}, 0 < ε →
        ∃ n, ∃ G : FlagChain L n, D.Mesh G ∧
          D.energy.toReal - G.normSq (D.meshSlope G) ≤ ε) : ScalarMesh.{u} where
  mesh {L} _ _ _ {p d D} h hf ε hε := by
    obtain ⟨n,G,hg,he⟩ := hm D (h.warm_iff.mp ⟨h.goodRaw,hf⟩) hε
    have hall : All G p := fun i => h.ne_bot.mp (hg.tight i).ne_bot
    have hs : D.meshSlope G = avg G d := by
      funext i
      rw [Degree.meshSlope,h.rawD_eq_on (show p (G.hi i) from hall _),
        h.rawD_eq_on (show p (G.lo i) from hall _),div_eq_inv_mul]
      rfl
    refine ⟨n,G,hall,?_,?_,?_⟩
    · have ha : AntitoneOn (D.meshSlope G) {i | 0 < G.mass i} := by
        intro i hi j hj hij
        rcases hij.eq_or_lt with rfl|hij
        · exact le_rfl
        · exact hg.antitone_pos hi hj hij
      rw [hs] at ha
      have hf := (Set.finite_univ.subset (Set.subset_univ {i | 0 < G.mass i})).image (avg G d)
      obtain ⟨s,hs,hs'⟩ := ha.exists_antitone_extension hf.bddBelow hf.bddAbove
      exact ⟨s,hs,fun _ hi => (hs' hi).symm⟩
    · rw [h.chain_eq hall,D.chainFuel_tight G hg.tight,h.energy_eq]
    · have hnorm : G.normSq (D.meshSlope G) = gram G d d := by
        simp [FlagChain.normSq,gram,hs,sq,mul_comm]
      rwa [←hnorm,←h.energy_eq]
