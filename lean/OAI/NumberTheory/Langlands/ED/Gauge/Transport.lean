module

public import OAI.NumberTheory.Langlands.ED.Gauge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AddMap.Forms
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap
import OAI.NumberTheory.Langlands.ED.Gauge.Box

/-! # Gauge operations -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ED.Gauge

open ArithmeticIntersections Division
open scoped Ac

variable [Division] {R S : Arith} {d : Type} [Fintype d]
variable {A : Diagram d R.B} {X : R.Bundle} (g : Gauge A X)
variable {U V : Width d}

/-- Change the carrier bundle. -/
def rebase (Y : R.Bundle) (i : IsoA X.gen Y.gen) : Gauge A Y where
  e W := (g.e W).trans i

lemma op_rebase (Y : R.Bundle) (i : IsoA X.gen Y.gen) (a : Arrow U V) :
    (g.rebase Y i).op a = i.inv ≫ₐ g.op a ≫ₐ i.hom := by
  simp [op,rebase]

lemma lat_rebase (Y : R.Bundle) (i : IsoA X.gen Y.gen) (W) :
    (g.rebase Y i).lat W = (g.lat W).reframe i :=
  Arith.Form.reframe_trans ..

/-- Transport by an additive map. -/
def post (m : Arith.AddMap R S) :
    Gauge (A.post m.bundleAF) (m.bundle X) where
  e W := m.g.iso (g.e W)

lemma op_post (m : Arith.AddMap R S) (a : Arrow U V) :
    (g.post m).op a = m.g.map (g.op a) := by
  have h : S.gen.map ((A.post m.bundleAF).map a) = m.g.map (R.gen.map (A.map a)) :=
    m.bundle_map (A U) (A V) _
  rw [op, op, AF.map_seq, AF.map_seq, h]
  rfl

lemma lat_post (m : Arith.AddMap R S) (W) :
    (g.post m).lat W = m.form (g.lat W) := by
  erw [lat, lat, m.form_reframe, m.form_bundle]
  rfl

/-- Tensor a spectator on the right. -/
def pad (Y : R.Bundle) :
    Gauge (A.post (tRight Y.inB)) (X.tensor Y) where
  e W := (g.e W).tensor (.refl _)

lemma lat_pad (Y : R.Bundle) (W) :
    (g.pad Y).lat W = (g.lat W).tensor Y.form := by
  erw [lat, lat, ← Arith.Form.reframe_refl Y.form, Arith.Form.tensor_reframe,
    Arith.Bundle.tensor_form]
  rfl

lemma op_pad (Y : R.Bundle) (a : Arrow U V) :
    (g.pad Y).op a = g.op a ▷ₐ Y.gen := by
  have h : R.gen.map ((A.post (tRight Y.inB)).map a) = R.gen.map (A.map a) ▷ₐ Y.gen := by
    have hh := Arith.Bundle.map_tensor (A U) Y (A V) Y (A.map a) (aid _)
    rw [Arith.Bundle.map_aid] at hh
    exact hh
  rw [op, h, op]
  change ((g.e U).inv ▷ₐ Y.gen) ≫ₐ (R.gen.map (A.map a) ▷ₐ Y.gen) ≫ₐ
    ((g.e V).hom ▷ₐ Y.gen) = _
  rw [← tMap_seq, ← tMap_seq, Mor.aid_seq, Mor.aid_seq]

variable {D : Diagram d R.B}

/-- Change the family along pointwise isomorphisms. -/
def change (i : ∀ W, IsoA (D W) (A W)) : Gauge D X where
  e W := (R.gen.iso (i W)).trans (g.e W)

lemma lat_change (i : ∀ W, IsoA (D W) (A W)) (W) :
    (g.change i).lat W = g.lat W := by
  exact (Arith.Form.reframe_trans ..).trans
    (congrArg (·.reframe (g.e W)) (Gauge.reframe_gen (i W)))

lemma op_change (i : ∀ W, IsoA (D W) (A W)) (a : Arrow U V)
    (h : D.map a ≫ₐ (i V).hom = (i U).hom ≫ₐ A.map a) :
    (g.change i).op a = g.op a := by
  change ((g.e U).inv ≫ₐ R.gen.map (i U).inv) ≫ₐ R.gen.map (D.map a) ≫ₐ
    R.gen.map (i V).hom ≫ₐ (g.e V).hom = _
  rw [← Mor.seq_assoc (R.gen.map (D.map a)), ← AF.map_seq, h,
    Mor.seq_assoc, ← Mor.seq_assoc (R.gen.map (i U).inv), ← AF.map_seq,
    IsoA.inv_hom_seq]
  rfl

end OAI.NumberTheory.Langlands.ED.Gauge
