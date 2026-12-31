module

public import OAI.NumberTheory.Langlands.ED.Diagram.PostIso.Match.PostPrice
import OAI.NumberTheory.Langlands.ED.Scalar.Ambient

/-!
# Iso and pushforward invariance
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Diagram

open ArithmeticIntersections
open scoped Ac

variable [Division] {d : Type} [Fintype d]
variable {R : Arith}

open Set
variable {A B : Diagram d R.B}
variable {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
variable {m : A.EMeter S} {n : B.EMeter T} {E : Set S} {U : Set T}
variable [PencilExtension.{0}] {s : Scalar R}

namespace PostIso.Match
variable {i : PostIso (AF.id R.B) A B}
variable [R.Coherent]

theorem price_iso (k : i.Match m n E U)
    (ha : s.Family univ A) (hb : s.Family univ B)
    (pm : A.Paints m) (pn : B.Paints n)
    (hE : MeasurableSet E) (hU : MeasurableSet U)
    (x y) :
    B.price n x y U = A.price m x y E := by
  simpa only [div_one, one_smul] using
    k.price ha hb pm pn hE hU (r := 1) (a := 1) (b := 0)
      (fun _ => (one_mul _).symm)
      (fun _ => by rw [one_mul, zero_mul, add_zero]; rfl) x y

variable [Division.Laws]

theorem charge_iso (k : i.Match m n E U) (hs : s.Valid)
    (ha : s.Horizontal A) (hb : s.Horizontal B)
    (pm : A.Paints m) (pn : B.Paints n)
    (hE : MeasurableSet E) (hU : MeasurableSet U) (x) :
    B.charge s n x U = A.charge s m x E := by
  have l := k.law (hb.family hs) pm pn hE hU (r := 1) (fun _ => (one_mul _).symm) hb.pos
  rw [Diagram.charge, Diagram.charge, l]
  rcases (MeasureTheory.measureReal_nonneg (μ := m.law) (s := E)).eq_or_lt with z|p
  · rw [← z, zero_smul, zero_smul]
  have a := pm.slice_horizontal ha hs hE p
  have b := pn.slice_horizontal hb hs hU (l.symm ▸ p)
  have h : (A.slice m E).IsoOn (B.slice n U) univ :=
    (k.slice (hb.determined hs) pn hU).isoOn
  rw [a.vec_compare hs b h.compare, rowAct_id]

end PostIso.Match

namespace Paints

variable {f : S → T} (pm : A.Paints m) (hf : Measurable f) (hU : MeasurableSet U)
include pm hf hU

omit [PencilExtension.{0}] in
private theorem match_map :
    (PostIso.post (AF.id R.B) A).Match m (show A.EMeter T from m.map f hf)
      (f ⁻¹' U) U := by
  change R.gen.map _ ≫ₐ R.gen.map (aid _) = R.gen.map (aid _) ≫ₐ (m.map f hf).proj U
  erw [AF.map_aid, Mor.seq_aid, Mor.aid_seq, Meter.proj_map _ _ hU,
    ← pm.gen_proj (hf hU)]
  rfl

variable [R.Coherent]

theorem price_map (ha : s.Family univ A) (x y) :
    A.price (m.map f hf) x y U = A.price m x y (f ⁻¹' U) :=
  (pm.match_map hf hU).price_iso ha ha pm (pm.map hf) (hf hU) hU x y

theorem charge_map [Division.Laws] (hs : s.Valid) (ha : s.Horizontal A) (x) :
    A.charge s (m.map f hf) x U = A.charge s m x (f ⁻¹' U) :=
  (pm.match_map hf hU).charge_iso hs ha ha pm (pm.map hf) (hf hU) hU x

end Paints
end OAI.NumberTheory.Langlands.ED.Diagram
