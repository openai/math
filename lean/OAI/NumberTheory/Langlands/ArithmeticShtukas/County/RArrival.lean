module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.County.Stay
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Assignment

/-!
# Eligible regular terrains
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications Filter Topology
variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {c : County g K I} {x : Ramp g.clock I}
variable {d : Donor K} {l : g.setup.Scope d.p}

namespace County

lemma Eligible.arrives (h : c.Eligible U x) (p : c.Port) (e : p.d = d) (b : U.Branch V)
    (theta : l.theta = g.frob d.F) :
    p.Arrives d b x (p.terrains l x ∘ b.base) := by
  subst d
  exact ⟨h, rfl, b.tendsto.eventually (h.mild.stable.bank_port l p rfl theta x)⟩

lemma Port.Arrives.fitting {p : c.Port} {b : U.Branch V} {y} {T : J → Terrain l y}
    (a : p.Arrives d b x T) (theta : l.theta = g.frob d.F) :
    Terrain.Fitting V x.shape T := by
  have ed := a.donor
  subst d
  have e : ∀ᶠ j in V.f,
      (⟨_, T j⟩ : Sigma (Terrain l)) = ⟨_, p.terrains l x (b.base j)⟩ := by
    filter_upwards [a.matches_ae, (a.eligible.arrives p rfl b theta).matches_ae]
      with j h k using h.trans k.symm
  have he := congrArg Sigma.fst e.exists.choose_spec
  dsimp at he
  subst y
  obtain ⟨D,H,m⟩ := (a.eligible.mild.fitting l p rfl).reindex b.reindex
  refine ⟨D,H, ?_⟩
  filter_upwards [e,m] with j h hj
  rw [eq_of_heq (Sigma.mk.inj h).2]
  exact hj

end County

end OAI.NumberTheory.Langlands.ArithmeticShtukas
