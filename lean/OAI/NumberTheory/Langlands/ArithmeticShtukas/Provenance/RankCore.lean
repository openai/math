module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger.Manager
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare

/-!
All rank grains are in the global core.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup Couture Supply Emission PIT

lemma grains_all {K : Ac.{0}} [Tensor K] {I : Type} {x : Lot K I}
    (h : ∀ i, Function.Bijective (x.wires i)) :
    Function.Bijective x.grain := by
  constructor
  · rintro ⟨w,l,u⟩ ⟨w',l',u'⟩ e
    obtain rfl : w = w' := congrArg Grain.w e
    obtain rfl : l = l' := congrArg Grain.width e
    obtain rfl : u = u' := funext fun i => (h i).1 (congrArg (fun g => g.aux i) e)
    rfl
  · rintro ⟨w,l,u⟩
    choose v e using fun i => (h i).2 (u i)
    exact ⟨⟨w,l,v⟩, congrArg (Grain.mk w l) (funext e)⟩

variable {F : Type} [Field F] [NumberField F] {g : Config F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Serre.Available.{0}] [Brew] [Blend] [VelocityKit.{0}] [Reamp.{0}]
variable (W : Hanger g) (S : Finset Nat.Primes)

/-- At any rank venue, core=all grains. -/
theorem rank_core {I : Type} (U : UFrame I) (s A m) :
    Function.Bijective (((W.G S s).years _).lot U A m).grain :=
  grains_all fun _ => (W.gdress S s).expand_bijective

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
