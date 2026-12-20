module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassPush
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.ClassMeasures
public import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.Polarized
import OAI.AlgebraicGeometry.FunctionFieldBSD.Gerbes.SheafPush
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.BoundPush
import OAI.AlgebraicGeometry.FunctionFieldBSD.CoherentSheaves.EulerBase

/-! # Direct image effects on class invariants -/

public section

open CategoryTheory OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.Scheme

open TC

variable {X Y : Scheme.{0}} {f : X ⟶ Y} {A : X.TC}
variable [EtIntegralBC.{0}] [EtIntegralBC.{1}]

lemma TC.Neutral.isPush (ha : A.Neutral) (hf : f.TCFinite) :
    ∃ u : ModSh.Map f.map𝒪 (f.tcPush A).sheaf A.sheaf, u.IsPush := by
  have := hf.finite
  obtain ⟨_,h⟩ := hf.direct A
  exact ⟨_,h.isPush_sheaf ha.rep⟩

lemma TC.Neutral.fwd (ha : A.Neutral) (hf : f.TCFinite) :
    Nonempty ((f.tcPush A).sheaf.Equiv (A.sheaf.fwd f)) := by
  obtain ⟨_,hu⟩ := ha.isPush hf
  exact ⟨hu.fwdEquiv⟩

namespace Hom.TCFinite

section
variable {k : Type} [Field k] (hf : f.TCFinite) (π : Y ⟶ Sp k)

include hf

lemma h (ha : A.Neutral) (i : ℤ) : (f.tcPush A).h π i = A.h (f ≫ π) i := by
  have := hf.finite
  obtain ⟨_,hu⟩ := ha.isPush hf
  exact hu.h_eq π ha.vb.qc i

lemma euler (ha : A.Neutral) : (f.tcPush A).euler π = A.euler (f ≫ π) := by
  have := hf.finite
  obtain ⟨_,hu⟩ := ha.isPush hf
  exact hu.euler_eq π ha.vb.qc

end

lemma bound (hf : f.TCFinite) {L : X.Line} {K : Y.Line}
    (pol : L.Polarized) (pol' : K.Polarized)
    {r : ℕ} (hr : 0 < r) (e : f.lineMap K = L ^ r) :
    ∃ c : ℤ, 0 ≤ c ∧ ∀ {A : X.TC} {b d}, A.Bound L b →
      b ≤ r*d → (f.tcPush A).Bound K (d+c) := by
  have := hf.finite
  have := hf.flat
  obtain ⟨c,hc,h⟩ := pol.bound_push f pol' (q := (r:ℤ)) (by rw [e,zpow_natCast]) (by omega)
  exact ⟨c,hc,fun ha le =>
    ⟨ha.neutral.push hf, (h ha.bd le).of_equiv (ha.neutral.fwd hf).some.symm⟩⟩

end Hom.TCFinite
end AlgebraicGeometry.Scheme
