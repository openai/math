module

public import OAI.NumberTheory.Langlands.ED.Gauge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormDomainTensor

/-!
# Gauges after a spectator
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Gauge

open ArithmeticIntersections Division
open scoped Ac
variable {R : Arith} [Division] {d : Type} [Fintype d]
variable {A : Diagram d R.B} {X : R.Bundle} (g : Gauge A X)

@[expose] public def spect (Z : R.Bundle) :
    Gauge (A.post (tRight Z.inB)) (X.tensor Z) :=
  ⟨fun W => (g.e W).tensor (.refl _)⟩

public lemma op_spect (Z : R.Bundle) {W V} (a : Arrow W V) :
    (g.spect Z).op a = g.op a ▷ₐ Z.gen := by
  have hm : R.gen.map ((A.post (tRight Z.inB)).map a) =
      R.gen.map (A.map a) ⊗ₐ aid Z.gen := by
    have h := Arith.Bundle.map_tensor (A W) Z (A V) Z (A.map a) (aid _)
    rw [Arith.Bundle.map_aid] at h
    exact h
  rw [op, hm, op]
  change (g.e W).inv ⊗ₐ aid Z.gen ≫ₐ _ ≫ₐ (g.e V).hom ⊗ₐ aid Z.gen = _
  rw [← tMap_seq, ← tMap_seq, Mor.aid_seq, Mor.aid_seq]

set_option backward.isDefEq.respectTransparency.types false in
public lemma lat_spect (Z : R.Bundle) (W) :
    (g.spect Z).lat W = (g.lat W).tensor Z.form := by
  have h := Arith.Form.tensor_reframe (L := Arith.Bundle.form (A W)) (M := Z.form)
    (g.e W) (.refl _)
  rw [Arith.Form.reframe_refl, Arith.Bundle.tensor_form] at h
  exact h.symm

omit [Division] in
public lemma tensor_finite {X Y : R.Bundle} {L : Arith.Form X.gen} {M : Arith.Form Y.gen}
    (h : edist L X.form < ⊤) (k : edist M Y.form < ⊤) :
    edist (L.tensor M) (X.tensor Y).form < ⊤ := by
  rw [← Arith.Bundle.tensor_form]
  refine (edist_triangle _ (X.form.tensor M) _).trans_lt ?_
  rw [Arith.Form.edist_tensor_right h, Arith.Form.edist_tensor_left k]
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top h,
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top k⟩

public lemma Based.spect {g : Gauge A X} (h : g.Based) (Z : R.Bundle) : (g.spect Z).Based := by
  rw [Based, lat_spect]
  exact tensor_finite h (by simp)

end OAI.NumberTheory.Langlands.ED.Gauge
