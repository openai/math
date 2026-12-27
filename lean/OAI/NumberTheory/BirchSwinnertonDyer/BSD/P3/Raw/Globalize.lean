module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw.Finite
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.GalRep
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Admissible
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.SPlace
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Eventual
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CRep.Extend
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.CompactSES

/-!
# Arbitrary local coefficients as retracts of globalized
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw

open Common _root_.CategoryTheory CategoryTheory Filter

variable {K : Type} [Field K] [NumberField K] [Places K]

theorem globalize (S : Finset Nat.Primes) (r : Ref K)
    (w : Place K) (M : FRep (GalAbs w.Completion)) :
    ∃ T, S ⊆ T ∧ w ∈ Splaces K T ∧ Admissible T M.obj ∧
    ∃ N : FRep (GalS K T), Nonempty (Retract M (N.res (GalS.loc T r w))) ∧
      ∀ U, Admissible U M.obj → Admissible U N.obj := by
  obtain ⟨X, x, d, ⟨a⟩, I, _, _, ⟨e⟩⟩ :=
    M.obj.exists_retract_res (r.loc w)
      ((r.loc w).continuous.isClosedEmbedding (r.loc_injective w)).isInducing
  have l : ∀ᶠ T in atTop, w ∈ Splaces K T := by
    cases w with
    | finite v => simpa using eventually_finset_mem_atTop v.p
    | infinite _ => simp
  obtain ⟨T, t, m, b, u⟩ := ((eventually_ge_atTop S).and
    (l.and ((eventually_admissible M.obj).and X.eventually_unramOutside))).exists
  refine ⟨T, t, m, b, ⟨X.descend u, x, d⟩, ⟨⟨⟨a.i⟩, ⟨a.r⟩, (finiteRep _).hom_ext a.retract⟩⟩,
    fun _ h => h.fun_space.of_equiv e.symm.toEquiv⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Raw
