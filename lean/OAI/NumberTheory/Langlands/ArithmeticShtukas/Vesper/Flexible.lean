module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper.Motion
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.FrameStill

public section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper

open Display LatticeModifications Supply
variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
open FieldSetup Scope.Quake

lemma flexible (v : Vesper l y) : v.Flexible := by
  intro s h z X
  obtain ⟨E,e,f⟩ := h.frozen
  have reg := v.regularTags h z
  obtain ⟨L,k,still⟩ := extend_still v.root.uniformRing reg e (fun z' => f z' z) X
  exact ⟨⟨L,
    fun z z' => ⟨(k.touch z).symm.trans (k.touch z'),(reg.contact z).symm.trans (reg.contact z')⟩,
    still,k.toRegularPairs⟩,k.center⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper
