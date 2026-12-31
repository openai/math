module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist.Cable
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Pasting.Paste
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Coordinates.CoordArray
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NWire.NeutralWire

/-! Feeding the dew samples from separation in neutrals. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist

open CategoryTheory.Langlands

open Arith Separation Pasting
open scoped Ac NNRat

private def rotate {C : Ac} [QLinear C] {A B : C} {ι : Type} [Fintype ι]
    (P : Tray ι A) (Q : Tray ι B)
    (m : MatIso ι ι) (r : IsoA A B) : IsoA P.obj Q.obj where
  hom := P.mat Q m.mat r.hom
  inv := Q.mat P m.invMat r.inv
  hom_inv := by classical rw [← BiproData.mat_mul, r.hom_inv, m.inverse_mat, BiproData.mat_id]
  inv_hom := by classical rw [← BiproData.mat_mul, r.inv_hom, m.mat_inverse, BiproData.mat_id]

variable {I : Type} {c : Clock I} (s : Snow c)
  {R : Arith} {J : Ribbon R.B} (v : J.Valid)

private def jar (a : ℚ≥0) :
    Tray ((c.binary a).idx s.i) ((v.neutral ((c.binary a).energy s.i)).inN) :=
  let p := shelf J (c.binary a) s.i
  { obj := ((Coordinates.standard (fun _ => J) (c.binary a)).neutral
        (fun _ => v) s.i).inN
    incl := p.incl
    proj := p.proj
    diag := p.diag
    off := p.off
    ext_out := fun {Y} => p.ext_out (Y := R.nIncl Y) }

variable {s} {a : ℚ≥0} {n k : ℕ} {q : Nozzle c}

private abbrev row (t : s.Slot a n) := (jar s v a).reindex t.decode

variable [Full R] (w : s.Socket q n k)

private abbrev sourceRow :=
  pair (row v w.left) (row v w.right) (wordsAdd ..)

private def toll :
    IsoA ((v.neutral ((c.binary q.a).energy s.i)).inN ⊗ₒ
      (v.neutral ((c.binary q.b).energy s.i)).inN)
      (v.neutral ((c.binary (q.a+q.b)).energy s.i)).inN :=
  let e := (J.mul ((c.binary q.a).energy s.i) _).trans (J.changeIso w.energy)
  ⟨e.hom,e.inv,e.hom_inv,e.inv_hom⟩

private def drip : Mor (sourceRow v w).obj (row v w.result).obj :=
  let f := (shelfMul J (c.binary q.a) (c.binary q.b) s.i).hom ≫ₐ
    shelfMap J _ (c.binary (q.a+q.b)) s.i (q.tip.mat s.i)
  f

private theorem coeff (i j) :
    (sourceRow v w).incl i ≫ₐ drip v w ≫ₐ (row v w.result).proj j =
    w.target.mat j i • (toll v w).hom := by
  let A := c.binary q.a
  let B := c.binary q.b
  let D := c.binary (q.a+q.b)
  let l := w.sourceDecode i
  change (shelf J A s.i).incl l.1 ⊗ₐ (shelf J B s.i).incl l.2 ≫ₐ
    ((shelfMul J A B s.i).hom ≫ₐ shelfMap J _ D s.i (q.tip.mat s.i)) ≫ₐ
      (shelf J D s.i).proj (w.result.decode j) =
    w.target.mat j i • ((J.mul _ _).hom ≫ₐ J.change _ _)
  erw [Mor.seq_assoc, ← Mor.seq_assoc, shelfMul_incl, Mor.seq_assoc, shelfMap_spec,
    Mor.seq_qsmul, Valve.mat, dite_eq_left w.energy, Snow.Socket.target, MatIso.mat_pull]
  rfl

variable (E : R.N) {X Y Z : R.N}

private theorem dip (f : Mor X Y) (x : Sb (E ⊗ₒ X)) :
    (R.nGen E ◁ₐ R.nGen.map f).push (R.nGen.sub x) =
    R.nGen.sub ((E ◁ₐ f).push x) := by
  erw [R.exact_nGen.sub_push, NWire.tMap, R.nGen.map_aid]

private theorem widen (Y : R.N) (x : Sb (E ⊗ₒ X)) :
    R.wireSys.rkCyl12 (R.nGen Y) (R.nGen.sub x) =
    R.nGen.sub ((tAssoc E X Y).hom.push (x.tensor ⊤)) := by
  erw [R.exact_nGen.sub_push, NWire.assoc, Sb.tensor_top, NWire.cyl]
  rfl

private theorem widen' (Y : R.N) (x : Sb (E ⊗ₒ X)) :
    R.wireSys.rkCyl13 (R.nGen Y) (R.nGen.sub x) =
    R.nGen.sub ((E ◁ₐ (tBraid X Y).hom).push
      ((tAssoc E X Y).hom.push (x.tensor ⊤))) := by
  erw [← dip, NWire.braid, ← widen]
  rfl

variable (s)

include v in
private theorem unitCable (h : len R.N E = 1) :
    Nonempty (Cable s J E) := by
  let H : R.Spectator := ⟨R.ofN E, h, R.neutral_ofN E⟩
  refine ⟨⟨H, fun t => (R.scales_nGen.rankHom _).comp (paste (row v t) E),
    ?_, fun t x => R.clear_sub_nGen (paste (row v t) E x), ?_⟩⟩
  · intro a
    have e : (glass c s.i J a).rank = 1 :=
      ((Coordinates.standard (fun _ => J) (c.binary a)).rank
        (fun _ => v) s.i).trans (one ..)
    refine (len_tObj H.obj.gen _).trans ?_
    change H.obj.rank * (glass c s.i J a).rank = 1
    rw [H.rank, e, mul_one]
  intro q n k w
  let d := rotate (sourceRow v w) (row v w.result) w.target (toll v w)
  have eq : d.hom = drip v w :=
    ((BiproData.eq_mat_iff ..).mpr fun j i => coeff v w i j).symm
  refine ⟨R.nGen.iso d, congrArg R.nGen.map eq, ?_, ?_⟩
  · intro x
    change (R.nGen E ◁ₐ R.nGen.map d.hom).push
      (R.wireSys.rkCyl12 (R.nGen (row v w.right).obj)
        (R.nGen.sub (paste (row v w.left) E x))) =
      R.nGen.sub (paste (row v w.result) E _)
    erw [widen, eq, dip, ← paste_tile _ _ _ (wordsAdd ..), paste_mat _ _ _ _ _ _ (coeff v w)]
  · intro y
    change (R.nGen E ◁ₐ R.nGen.map d.hom).push
      (R.wireSys.rkCyl13 (R.nGen (row v w.left).obj)
        (R.nGen.sub (paste (row v w.right) E y))) =
      R.nGen.sub (paste (row v w.result) E _)
    erw [widen', eq, dip, ← paste_tile_right _ _ _ (wordsAdd ..),
      paste_mat _ _ _ _ _ _ (coeff v w)]

public theorem hasCable : HasCable := by
  intro I c s R _ _ J v E h
  let P := (v.neutral (Real.log (len R.N E))).inN
  have m : len R.N ((tRight P) E) = 1 := by
    have e : len R.N P = Real.exp (-Real.log (len R.N E)) := v.rank _
    exact (len_tObj E P).trans (by rw [e, Real.exp_neg, Real.exp_log h, mul_inv_cancel₀ h.ne'])
  obtain ⟨b⟩ := unitCable s v _ m
  refine ⟨⟨b.H, fun t => (b.feed t).comp ((tRight_scales P).arrayHom _ E),
    b.mass, fun t x => b.lit t _, ?_⟩⟩
  intro q n k w
  obtain ⟨e,f,l,r⟩ := b.works w
  refine ⟨e,f,?_,?_⟩ <;> intro x <;>
    simp only [RankHom.comp_apply, AF.Scales.arrayHom_apply,
      AF.arraySb_onCut, AF.arraySb_tile]
  · exact l _
  · exact r _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mist
