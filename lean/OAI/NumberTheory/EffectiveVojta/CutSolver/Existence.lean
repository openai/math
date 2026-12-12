module

public import OAI.NumberTheory.EffectiveVojta.CutSolver.Feasibility

/-!
# Existence of an accepted equation and bound

On a nonempty patch, consider all equations with nonempty principal open and all
candidate bounds. A simultaneous rejection would give a point in every dense
principal open, with arbitrarily large slack. The promise excludes this generic
counterexample.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx
open ManySortedModel

universe u
variable {C : Type u} {L G : Type} [Primcodable L] [Primcodable G]
  [Nonempty L] [Nonempty G] [Named L] [Named G] [ValidCode C L] [ValidCode C G]
  {F : Fam C} [∀ c, Field (F c)] [∀ c, CharZero (F c)]

def ready (D : Ctx L G F) {W : ManySortedModel C → Prop} (hw : Event W) : D.Ready W where
  U M := W M ∧ D.Reliable M
  evt := hw.and D.reliable
  ready := by
    rintro ⟨⟨k, rows⟩, g⟩ promise
    obtain ⟨q, l, inRows, K, _, _, X, _, π, _, P, α, hα, hq, hne, safe⟩ := promise
    have hU : genericPoint X ∈ P.U := by
      obtain ⟨z, hz⟩ := hne
      exact (genericPoint_specializes z).mem_open P.U.isOpen hz
    obtain ⟨j, e⟩ := List.mem_iff_getElem?.mp inRows
    let ok (p : Poly) := genericPoint X ∈ P.outside α p
    have feasible {p} (hp : ok p) : Feasible k q p := by
      intro T _ _ _
      exact (exists_off_iff hα hq p T).mpr ⟨_, hp⟩
    let a (p : Poly) (n : ℕ) : Answer := ((j, p), n)
    refine ⟨{b | ∃ p n, ok p ∧ b = a p n}, ?_, ?_⟩
    · rintro M ⟨hW, _, _, inj, read⟩ reject
      -- Consequences of rejecting all candidates.
      have failures := fun (p) (hp : ok p) (n) =>
        (read k rows g j q l p n e (feasible hp)).mp (reject (a p n) ⟨p, n, hp, rfl⟩)
      -- Use one to identify the counterexample point.
      obtain ⟨p₀, hp₀, -⟩ := P.exists_outside_le hα hU hU
      obtain ⟨⟨xs, hx, ho⟩, -, bad⟩ := failures p₀ hp₀ 0
      obtain ⟨_, x, hβ, hπ, rfl, hout⟩ := (off_iff hα hq p₀ _ _).mp ho
      refine safe M hW x hπ ?_ hout.1 hβ hx (fun n => (failures p₀ hp₀ n).2.1) bad
      -- Using all gives genericity of x.
      refine P.eq_genericPoint hα hU fun p hp => ?_
      obtain ⟨xs, hxs, ho⟩ := (failures p hp 0).1
      refine (P.mem_outside α p hπ).mpr ⟨hout.1, ?_⟩
      rw [hβ, inj (hx.trans hxs.symm)]
      exact ho.2.2
    · rintro _ ⟨p₁, n₁, hp₁, rfl⟩ _ ⟨p₂, n₂, hp₂, rfl⟩
      obtain ⟨p, hp, hsub⟩ := P.exists_outside_le hα hU
        (V := P.outside α p₁ ⊓ P.outside α p₂) ⟨hp₁, hp₂⟩
      refine ⟨a p (max n₁ n₂), ⟨_, _, hp, rfl⟩, ?_⟩
      rintro M ⟨-, _, _, -, read⟩ reject
      specialize read k rows g j q l
      obtain ⟨⟨xs, hx, ho⟩, hn, bad⟩ := (read _ _ e (feasible hp)).mp reject
      obtain ⟨alg, x, hβ, hπ, rfl, hout⟩ := (off_iff hα hq p _ _).mp ho
      -- The same counterexample also fails each of the two weaker tests.
      have also (p' : Poly) (n' : ℕ) (hp' : ok p') (hout' : x.support ∈ P.outside α p')
          (hn' : n' ≤ max n₁ n₂) :
          M.test D.Reject ((k, rows), g) (a p' n') :=
        (read _ _ e (feasible hp')).mpr
          ⟨⟨_, hx, (off_iff hα hq p' _ _).mpr ⟨alg, x, hβ, hπ, rfl, hout'⟩⟩,
          le_trans (Nat.cast_le.mpr hn') hn, bad⟩
      exact ⟨also _ _ hp₁ (hsub hout).1 (le_max_left _ _),
        also _ _ hp₂ (hsub hout).2 (le_max_right _ _)⟩

end OAI.NumberTheory.EffectiveVojta.CutSolver.Ctx
