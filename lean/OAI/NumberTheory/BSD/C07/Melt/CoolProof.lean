module

public import OAI.NumberTheory.BSD.C07.Cool
public import OAI.NumberTheory.BSD.C07.Melt.Reactor
public import OAI.NumberTheory.BSD.C07.Trial.Assembly
public import OAI.NumberTheory.BSD.C07.Local.RotationAPI
public import OAI.NumberTheory.BSD.C07.Separator.TrialSpec
public import OAI.NumberTheory.BSD.C07.Profile.Generic

import OAI.NumberTheory.BSD.C07.Profile.Null

/-!
# From trials to raw payload
-/

set_option autoImplicit false

open OAI.NumberTheory.RankCircuits.EC (Geo)

namespace OAI.NumberTheory.BSD.C07
open Trial

variable [RFClosed] {S : ArithSys} {E : Geo} {P : Probes E S.A.N} {K : ℝ}

section One

variable {κ : Type} [Finite κ]

private structure Prepared (D : Kit S E ⊤ κ) (K : ℝ) (P : Probes E S.A.N) : Prop extends
    Local.Ready D K P where
  feeds {a : κ → ℚ} (ha : ∀ i, 0 < a i) : (D.mask (.diag a)).Feeds

variable [Nonempty κ]

private theorem prepare [Reactor] [Assembly] [S.A.Dense] [S.A.Trimmed] (hp : P.Good S.k.N)
    (F : Fridge S E κ (fuel S E P)) (h : F.Valid K) :
    ∃ D : Kit S E ⊤ κ, Prepared D K P := by
  obtain ⟨input⟩ := Reactor.thaw hp h
  obtain ⟨D, valid, cal, masks⟩ := Assembly.assemble h.root hp input
  exact ⟨D, {
    toValid := valid
    calibrated := cal
    special ha := (masks ha).1
    cross ha := (masks ha).2.1
    feeds ha := (masks ha).2.2
  }⟩

private theorem raw [Masks.GenericAPI] [Masks.SeparatorAPI]
    {R} (hr : Local.Forced (S := S) P R) {D : Kit S E ⊤ κ}
    (h : Prepared D K P) :
    D.Raw K P R := by
  suffices ∀ A, (D.mask A).Candidate R ∧ (D.mask A).HereditarySep R from {
    toValid := h.toValid
    calibrated := h.calibrated
    candidate A := (this A).1
    hereditary A := (this A).2
  }
  refine h.toValid.all_of_diag ?_ ?_
  · intro a ha
    apply (hr.raw h.toReady ha).separator (D.pkt.full _) _ (h.feeds ha)
    rw [h.toValid.rho_diag ha]
    exact widthProd_pos ha
  · intro A hz
    have hx := (h.toValid.mask A).pre
    refine ⟨(D.mask A).candidate_of_zero hx hz R, ?_⟩
    intro _ _ _ _ f hf _
    exact (((D.mask A).map f hf).special_of_zero hx hz).cost.sep_of_zero hz

end One

public theorem cool [Reactor] [Assembly] [Local.RotationAPI] [Masks.GenericAPI]
    [Masks.SeparatorAPI] : Cool where
  good_fuel := Reactor.good_fuel
  build {S} _ _ {E P} hp {K} h := by
    have obtain_kit (n : ℕ) (hn : 0 < n) :
        ∃ D : Kit S E ⊤ (Fin n), Prepared D K P := by
      obtain ⟨F,hF⟩ := h n hn
      have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
      exact prepare hp F hF
    choose D hD using obtain_kit
    obtain ⟨R,hR⟩ := Local.RotationAPI.exists_forced hp (hD 1 (by decide)).toReady
    exact ⟨{
      probes := P
      probes_good := hp
      r := R
      trace := hR.trace
      K := K
      kit := D
      raw n hn :=
        have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
        raw hR (hD n hn)
    }⟩

end OAI.NumberTheory.BSD.C07
