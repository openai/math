module

public import OAI.NumberTheory.Langlands.ED.Gauge
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-! # Exact generation at one pencil step -/

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace ArithmeticIntersections.Arith.Bundle

variable {R : Arith} {A B C X : R.Bundle}

public theorem integral_of_short {i : Mor A.obj B.obj} {p : Mor B.obj C.obj}
    (h : ShortExactA i p) {f : Mor C.gen X.gen}
    (hf : B.Integral X (B.map C p ≫ₐ f)) :
    C.Integral X f := by
  obtain ⟨u,hu⟩ := hf
  have hz : i ≫ₐ u = 0 := by
    apply map_injective A X
    rw [map_seq, hu, ← Mor.seq_assoc, ← map_seq, h.exact.seq_eq_zero,
      map_zero, map_zero, Mor.zero_seq]
  have ep : (B.map C p).Epic :=
    (R.exact.map_epic h.epic).of_iso B.iso C.iso (iso_seq_map B C p).symm
  refine ⟨h.exact.desc h.epic u hz, ep.cancel.mp ?_⟩
  rw [← map_seq, ExactA.seq_desc]
  exact hu

public theorem integral_of_pair {i : Mor A.obj (Langlands.bip B.obj B.obj)}
    {p q : Mor B.obj C.obj}
    (h : ShortExactA i (bip.desc p q)) {f : Mor C.gen X.gen}
    (hp : B.Integral X (B.map C p ≫ₐ f)) (hq : B.Integral X (B.map C q ≫ₐ f)) :
    C.Integral X f := by
  apply integral_of_short (B := B.bip B) h
  refine ⟨bip.desc hp.lift hq.lift, ?_⟩
  rw [map_desc, map_desc, bip.desc_seq, hp.map_lift, hq.map_lift]

end ArithmeticIntersections.Arith.Bundle

namespace ED.Gauge
open ArithmeticIntersections

variable [Division] {R : Arith} {d : Type} [Fintype d]
variable {A : Diagram d R.B} {X : R.Bundle} (g : Gauge A X)

public theorem integral_op {W V} (a : Division.Arrow W V) :
    (g.lat W).Integral (g.lat V) (g.op a) := by
  let B : R.Bundle := A W
  let C : R.Bundle := A V
  have h : B.form.Integral C.form (R.gen.map (A.map a)) :=
    (Arith.Bundle.integral_form ..).mpr ⟨_, rfl⟩
  exact (B.form.integral_reframe_inv _).seq (h.seq (C.form.integral_reframe_hom _))

lemma integral_lemma {W V} {a : Division.Arrow W V} {M : Arith.Form X.gen}
    (h : (g.lat W).Integral M (g.op a)) :
    Arith.Bundle.Integral (A W) M.rep (R.gen.map (A.map a) ≫ₐ (g.e V).hom) := by
  let B : R.Bundle := A W
  have hh := (B.form.integral_reframe_hom (g.e W)).seq h
  erw [op, IsoA.hom_inv_seq] at hh
  apply (Arith.Bundle.integral_form ..).mp
  change B.form.Integral M.rep.form _
  rw [M.form_rep]
  exact hh

public theorem lat_le {W V} {a b : Division.Arrow W V}
    {U : R.B} {i : Mor U (bip (A W) (A W))} {M : Arith.Form X.gen}
    (h : ShortExactA (R.obj.map i) (R.obj.map (bip.desc (-A.map b) (A.map a))))
    (ha : (g.lat W).Integral M (g.op a)) (hb : (g.lat W).Integral M (g.op b)) :
    g.lat V ≤ M := by
  let B : R.Bundle := A W
  let C : R.Bundle := A V
  rw [lat, Arith.Form.reframe_le_iff]
  change C.form.Integral M _
  have target : C.Integral M.rep (g.e V).hom := by
    apply Arith.Bundle.integral_of_pair (A := U) (B := B)
      (p := -R.obj.map (A.map b)) (q := R.obj.map (A.map a)) h _ (integral_lemma g ha)
    obtain ⟨u,hu⟩ := integral_lemma g hb
    refine ⟨-u, ?_⟩
    erw [Arith.Bundle.map_neg, hu, Arith.Bundle.map_neg, Mor.neg_seq]
    rfl
  rw [← Arith.Bundle.integral_form, M.form_rep] at target
  exact target

end ED.Gauge
end OAI.NumberTheory.Langlands
