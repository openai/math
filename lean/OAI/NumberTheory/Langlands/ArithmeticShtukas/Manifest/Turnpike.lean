module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Manifest
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Ticker

/-!
# Late years followed by main

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}

open Supply

variable {H N : Type} {X : UFrame H} {Z : UFrame N}

namespace Manifest

abbrev hitch (M : Manifest V X) (r : X.Reindex Z) : V.Reindex Z :=
  ⟨r ∘ M.row, r.tendsto.comp M.tendsto⟩

structure Turnpike (M : Manifest V X) (r : X.Reindex Z)
    (b : U.Branch V) (s : Tempo U) (t : Tempo V) : Prop where
  ci : X.CI
  after (i) : Tendsto (M.hitch r) (b.over i).f Z.f
  steady : (M.beat t).Steady
  meets : M.Meets b
  time : s.roll b ≤ t

abbrev main (X : UFrame H) : Manifest (X.bindConst mainU) X :=
  ⟨.id _, Function.bijective_id, Sigma.fst, fun _ _ => rfl⟩


lemma turnpike [StandardLaw] {s : Tempo U} (v : s.Valid) (Z : UFrame N) :
    ∃ (H J : Type) (X : UFrame H) (V : UFrame J)
      (M : Manifest V X) (r : X.Reindex Z) (b : U.Branch V) (t : Tempo V),
      M.Turnpike r b s t := by
  let X := U.bindConst Z
  have := v.ci
  let r : X.Reindex Z := ⟨Sigma.snd, by
    intro p hp
    change ∀ᶠ j in (U.bind _).f, _
    rw [U.eventually_bind]
    exact .of_forall fun _ => hp⟩
  let b := (podium U Z).trans (podium X mainU)
  refine ⟨_, _, X, _, main X, r, b, (ticker X mainTempo).t, ?_⟩
  have ok := StandardLaw.main_valid
  refine ⟨inferInstance, ?_, ticker_steady X ok, ⟨Sigma.fst, fun _ _ => rfl⟩, ?_⟩
  · intro i
    apply tendsto_iff_eventually.2
    intro p hp
    unfold b podium
    rw [UFrame.Branch.eventually_trans_iff, UFrame.Branch.eventually_left_iff]
    simp only [UFrame.Branch.eventually_left_iff]
    exact hp.mono fun _ hn => .of_forall fun _ => hn
  · unfold b
    rw [← Tempo.roll_trans]
    exact ticker_roll (v.play _) ok

end Manifest
end OAI.NumberTheory.Langlands.ArithmeticShtukas
