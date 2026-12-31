module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Flat.Algebra
public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Look

/-!
Detection hypothesis in rank case.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Flat
open LatticeModifications Couture

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {Ω : Store.{0}} {book : ChartBook Ω} {M : PackOn book B.N.op} {g : Foundry B S}
  {X : WireSys B.N} [Reamp.{0}]

lemma detects_rank (h : Hallway M g) (d : RankDress X.op M) :
    DetectsIso (h.actor (h.look d)) (h.look d).v := by
  intro _ f e
  let f' := ((h.actor (h.look d)).eye (h.look d).v).map f
  have p : f'.Epic := Mor.epic_iff_range.mpr e
  have q : f'.Monic := Measured.faithful.monic_of_rk ((len _).rk_epic p)
  exact (Mor.isIso_iff (f := f')).mpr ⟨q,p⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Flat
