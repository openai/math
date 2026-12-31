module

public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Shipment
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Launch
import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Matin.MatinPull

/-!
# Opening the compartment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold


open scoped Ac
open LatticeModifications Slot FieldSetup Filter
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {I : Type} {U : UFrame I} {B : Backdrop} {o : Outpost B}
  {l : S.Scope o.p} {a : S.QuakeShape}

/-- The cut through a shipment as a cut at a tensor on the wire. -/
abbrev release (s : Almanac.Shipment) (x : o.Cuts S s.w) :
    Sb (gen o.C (o.bundle S s.x ⊗ₒ o.bundle S s.y)) :=
  (o.fiber.mul _ _).sub.symm (s.unload S o.sys x)

lemma Launch.release {s : Almanac.Shipment} {d : Slot.Diary o.p o.C}
    {t : ℤ → Terrain l (fun _ => a)}
    {x : ℤ → o.Cuts S s.w} {dc}
    (h : Launch d t (X := o.bundle S s.w) x dc) :
    Launch d t (X := o.bundle S s.x ⊗ₒ o.bundle S s.y)
      (fun k => release s (x k)) dc := by
  have mul (A C) : (o.fiber.mul A C).hom = ((gen o.C).map (o.cast.mul A C).hom) := by
    exact Mor.aid_seq ((gen o.C).map (o.cast.mul A C).hom)
  refine { h with target := ?_ }
  change Matin d (fun k => (o.fiber.mul _ _).hom.pull (s.unload S o.sys (x k)))
  rw [mul]
  exact (h.target.pull (o.cast.map (s.mul B S))).pull _

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold
