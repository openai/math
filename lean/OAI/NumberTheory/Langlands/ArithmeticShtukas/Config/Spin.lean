module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Config.Ripple
public import OAI.NumberTheory.Langlands.LatticeModifications.Jog

/-!
# The ripple executes the two recut jogs
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications FieldSetup Supply Filter Topology

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {p : Nat.Primes} {I J : Type} {U : UFrame I} {V : UFrame J}

namespace Config

variable (g) (l : g.setup.Scope p) {f r : Fold g.d.Leg}
    (X : Col → g.clock.Color) (s : Face)

/-- The terrain displaying the ripple at each slot. Literally bankVisit
for any donor. -/
abbrev bankRipple (f r) (X : Col → g.clock.Color) :=
  g.bank l f r (g.tags p f.turn) X

lemma runs_cw {i m} (hf : f.order = m ++ [i]) (hr : r.order = i :: m)
    (hi : r.turn i = f.turn i + 1)
    (hj : ∀ j, j ≠ i → r.turn j = f.turn j) (n) :
    (Jog.cw false false i).Runs s
      (g.bankRipple l f f X)
      (g.bankRipple l r r X) n where
  links := ⟨rfl,rfl,g.ripple_rotate l hf hr hi hj⟩
  color a _ _ := by
    classical
    refine ⟨g.bankSide_self .., g.bankSide_self .., ?_⟩
    let δ (j : g.d.Leg) := if j = i then -Real.log p else 0
    change Jog.shift (S := g.setup) p i (g.clock.fold p f (X a)) (g.clock.fold p r (X a))
    rw [g.fold_rotate p hi hj δ (by simp [δ]) (by simp +contextual [δ])]
    rintro ⟨j|j,k⟩
    · change _ + δ j = _
      simp only [δ, Sum.inl.injEq]
      by_cases e : j = i <;> simp [e, sub_eq_add_neg]
    · exact Fin.elim0 j

lemma runs_cross (h : f.Wall r) (b : Bool)
    (k : ∀ a ∈ s, g.clock.Chamber p (cond b r f) (X a)) (n) :
    (Jog.cross false b).Runs s
      (g.bankRipple l (cond b r f) (cond b r f) X)
      (g.bankRipple l f r X) n where
  links := by
    have t := g.ripple_same l h b
    exact ⟨rfl, t.order.symm, t.step.symm, t.tag.symm⟩
  color a ha _ :=
    ⟨g.bankSide_self .., g.bankSide_wall p h b (k a ha),
      congrFun (g.fold_wall p h b).symm _⟩

end Config
end OAI.NumberTheory.Langlands.ArithmeticShtukas
