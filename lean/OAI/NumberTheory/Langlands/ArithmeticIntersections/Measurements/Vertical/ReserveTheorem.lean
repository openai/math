module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ReserveAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Process
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.GateAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.DeckAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Helpers
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Vault.Pair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Vault.License
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Vault.Access
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Run
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.FullCap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.BillOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Reserve.Testable

/-!
# Component licensing theorem
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {N L : Type}

namespace Vault

open Template

variable [Finite L] {c : LocalScene p N}

variable [Process] [Helpers] [GateStartAPI] [Nontrivial N]

private lemma covers {X H : Type} [Finite X] (cash : Probe c.D.data L)
    {K : Kit c.s p N L} (hK : K.Good) {x : X → Signal p L}
    (hx : ∀ j, K.Live 0 (x j)) (P : Poly p (X ⊕ H)) (b : ℝ) :
    let fund := fun u => total c cash (K.add (full c.frame (0,0) (run x P u) b)) .one
    (reserve c).Covers (fun j u y => y = u j) fund fund := by
  choose gr hg using fun j => exists_gauss_all K.osc.base (x j)
  have hs := fun j => (GateStartAPI.law c 1 K).supply_default hK (hx j) (hg j)
  intro _ u v huv
  obtain rfl : v = u := funext huv
  apply le_trans (total_full_cap (b := b) hK (run_live x P v hx).isOpen Stamp.legal_one).le
  exact iSup_le fun j => iSup_le fun n => iSup₂_le fun w hw => iSup_le fun cap =>
    le_iSup₂_of_le _ (accessible cash hK hx hs P b v hw _ _ _) le_rfl

private lemma test {X H α : Type} [Finite X] [Finite H] (cash : Probe c.D.data L)
    {K : Kit c.s p N L} (hK : K.Good) {x : X → Signal p L}
    (hx : ∀ j, K.Live 0 (x j)) (P : Poly p (X ⊕ H)) (b : ℝ) (u : α → H → QpBar p) :
    (reserve c).Testable (Set.range fun j i y => y = u i j) (fun i =>
      total c cash (K.add (full c.frame (0,0) (run x P (u i)) b)) .one) := by
  intro ε hε
  refine ⟨H,‹_›,_,Set.mem_range_self,(covers cash hK hx P b).descent id fun i v hi =>
    ⟨u i,hi,?_,Probe.le_shift _ (by exact_mod_cast hε.le)⟩⟩
  exact le_trans (Probe.shift_mono le_rfl (b := 0) (by simpa using hε.le)) (by simp)

private lemma test_const {α : Type} {allow} (cash : Probe c.D.data L) :
    (reserve c).Testable allow (fun _ : α => cash) := by
  have hg : (Kit.empty : Kit c.s p N L).Good := Kit.good_empty
  have h := test (X := Empty) cash hg (x := 0) (fun j => j.elim) 0 0
    (fun _ : α => (0 : Empty → QpBar p))
  have hs : Supply c cash Kit.empty (0,0) 0 0 := Supply.zero hg
  simp only [run,map_zero,hs.charge.eq Stamp.legal_one,total_empty_one] at h
  exact h.mono (Set.range_subset_iff.mpr fun i => i.elim)

end Vault

theorem funding [Process] [Helpers] [GateStartAPI] [DeckAPI] : FundingAPI where
  funded c := ⟨Vault.reserve c, {
    law := {
      toLaw := c.readerLaw
      license := Vault.license
      pair := Vault.pair
      relabel := Vault.relabel
      const := Vault.test_const }
    test := Vault.test }⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
