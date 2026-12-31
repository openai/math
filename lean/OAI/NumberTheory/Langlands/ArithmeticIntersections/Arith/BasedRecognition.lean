module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTMap.Iso.BasedIso
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Square.SquareBundle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.AF.SubquotDense.DensityAT

/-! Recognition and uniqueness of based isomorphisms. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTMap

open scoped Ac

variable {C : Ac} [Tensor C] {R S : Arith} {F : TFun C R.B} {G : TFun C S.B}
  {m n : BasedTMap F G}

namespace Iso

variable (i : Iso m n)

theorem gfits (X : C) :
    (i.g.app (F.bundle X).gen).hom ≫ₐ (n.giso X).hom = (m.giso X).hom := by
  have e : (i.g.app _).hom =
      (m.bundle (F.bundle X)).map (n.bundle (F.bundle X)) (i.c.app _).hom :=
    (i.square.bundle_map _).symm
  rw [e, n.giso_hom, Bundle.map_seq_map, i.fits]
  rfl

include i

theorem cut {X : C} (p : (F.bundle X).Cut) : m.cut p = n.cut p := by
  rw [BasedAddMap.cut, BasedAddMap.cut, ← i.gfits, Mor.seq_push]
  erw [i.g.toAI.push_sub]
  rfl

theorem sub {X : C} (p : Sb (F.bundle X).obj) : m.sub p = n.sub p := by
  rw [BasedAddMap.sub, BasedAddMap.sub, ← i.fits, Mor.seq_push]
  erw [i.c.toAI.push_sub]
  rfl

end Iso

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedTMap

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {C : Ac.{0}} {R S : Arith} {close : Bool} [BasedUniqueAPI]

theorem TMap.Iso.ext_wires {m n : TMap R S} {i j : Iso m n} {F : AF C R.B}
    (hf : F.FormGenerates close)
    (h : ∀ X, (i.c.app (F.bundle X).obj).hom = (j.c.app (F.bundle X).obj).hom) :
    i = j := by
  have hc : i.c.toAI.hom = j.c.toAI.hom :=
    BasedUniqueAPI.at_ext m.toAddMap n.toAddMap hf h
  have hg : i.g.toAI.hom = j.g.toAI.hom :=
    hf.generic.at_ext m.exactG n.exactG (fun X =>
      (i.square.bundle_map (F.bundle X)).symm.trans (by rw [hc, j.square.bundle_map]; rfl))
  exact TMap.Iso.ext (fun X => congrArg (·.app X) hc) (fun X => congrArg (·.app X) hg)

namespace BasedTMap

variable [Tensor C] {F : TFun C R.B} {G : TFun C S.B}

theorem subsingleton_iso (m n : BasedTMap F G) (hf : F.FormGenerates close) :
    Subsingleton (m.Iso n) :=
  ⟨fun i j => Iso.ext (TMap.Iso.ext_wires hf (fun X =>
    (n.ciso X).hom_monic.cancel.mp ((i.fits X).trans (j.fits X).symm)))⟩

theorem nonempty_iso_iff (m n : BasedTMap F G) (hf : F.FormGenerates close)
    (hm : close = true → m.ContinuousForms) (hn : close = true → n.ContinuousForms) :
    Nonempty (m.Iso n) ↔ ∀ ⦃X⦄ (p : (F.bundle X).Cut), m.cut p = n.cut p := by
  constructor
  · rintro ⟨i⟩ X p
    exact i.cut p
  · intro h
    obtain ⟨i, hi⟩ := BasedUniqueAPI.tensor m n (.refl G) hf hm hn (by
      intro X p
      simpa using h p)
    exact ⟨i, fun X => (hi X).trans (Mor.seq_aid _)⟩

end BasedTMap
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
