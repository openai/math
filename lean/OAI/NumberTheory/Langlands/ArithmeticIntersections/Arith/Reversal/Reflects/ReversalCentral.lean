module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalShift
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Central
import OAI.NumberTheory.Langlands.TensorSbBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LineCoherence

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor

/-! # Reflection of central depth action -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects

open scoped Ac

variable {R : Arith} {S : Arith} {r : Reversal R S} {v : R.Place} {w : S.Place}
  (h : r.Reflects v w)
variable {a b c d e f : ℝ}

theorem lineIso_mul (ha : a + d = 0) (hb : b + e = 0) (hc : c + f = 0)
    (hl : a + b = c) (hr : d + e = f) :
    (w.lineMul hr).hom ≫ₐ (h.lineIso hc).hom =
      (h.lineIso ha).hom ⊗ₐ (h.lineIso hb).hom ≫ₐ
      (r.mulBundle (v.lineBundle a) (v.lineBundle b)).hom ≫ₐ
      r.map (v.lineBundle c) ((v.lineBundle a).tensor (v.lineBundle b)) (v.lineMul hl).inv := by
  apply ((w.lineBundle d).tensor (w.lineBundle e)).map_injective (r.bundle (v.lineBundle c))
  rw [Bundle.map_seq _ (w.lineBundle f), map_lineIso, Place.map_lineMul_hom,
    Bundle.map_seq _ ((r.bundle _).tensor (r.bundle _)), Bundle.map_tensor,
    map_lineIso, map_lineIso, Bundle.map_seq _ (r.bundle _), map_mulBundle_hom, map_map,
    Place.map_lineMul_inv]
  erw [← wl_seq_wr, Mor.seq_assoc, r.mon.lunit, tLUnit_nat]

theorem torShiftIso_mul (ha : a + d = 0) (hb : b + e = 0) (hc : c + f = 0)
    (hl : a + b = c) (hr : d + e = f) (X : R.C) [IsTorsion X] :
    (w.shiftMul hr _).hom ≫ₐ (h.torShiftIso hc X).hom =
      (w.shift e).map (h.torShiftIso ha X).hom ≫ₐ
      (h.torShiftIso hb (v.shift a X)).hom ≫ₐ r.tmap (v.shiftMul hl X).inv := by
  have j := r.torMulRight_nat (v.lineBundle c) ((v.lineBundle a).tensor (v.lineBundle b))
    (aid X) (v.lineMul hl).inv
  rw [tmap_aid] at j
  rw [w.shiftMul_hom, torShiftIso_hom, Mor.seq_assoc, ← raₐ% wl_seq, h.lineIso_mul ha hb hc hl hr,
    raₐ% wl_seq, raₐ% wl_seq, j, ← raₐ% tAssoc_nat, ← raₐ% torMulRight_assoc,
    torShiftIso_hom, torShiftIso_hom, v.shiftMul_inv, tmap_seq, w.shift_map, Mor.seq_assoc,
    raₐ% wr_seq_wl, ← raₐ% tMap_seq, Mor.seq_aid]
  rfl

theorem torShiftIso_tensor (ha : a + d = 0) (A : R.Bundle) (X : R.C) [IsTorsion X] :
    (w.shift d).map (r.torMul A X).hom ≫ₐ (h.torShiftIso ha (A.obj ⊗ₒ X)).hom ≫ₐ
        r.tmap (tAssoc _ _ _).inv =
      (tAssoc _ _ _).hom ≫ₐ (r.bundle A).obj ◁ₐ (h.torShiftIso ha X).hom ≫ₐ
        (r.torMul A (v.shift a X)).hom := by
  rw [torShiftIso_hom, torShiftIso_hom, w.shift_map, Mor.seq_assoc, raₐ% wr_seq_wl,
    raₐ% wl_seq, ← raₐ% tAssoc_nat, tMap_aid]
  erw [← torMul_assocRight, raₐ% wl_seq_wr]
  rfl

variable [w.Central] {X Y : R.C}

def Compat (hx : v.IsLocal X) (t : IsoA (v.shift a X) X) : Prop :=
  letI := hx.isTorsion
  (w.triv (-a) ((h.local_tor X).mpr hx)).hom ≫ₐ r.tmap t.hom =
    (h.torShiftIso (add_neg_cancel _) X).hom

theorem exists_pull (hx : v.IsLocal X) (a : ℝ) :
    ∃ t : IsoA (v.shift a X) X, Compat h hx t := by
  let := hx.isTorsion
  let u := w.triv (-a) ((h.local_tor X).mpr hx)
  let k := h.torShiftIso (add_neg_cancel a) X
  obtain ⟨t,e⟩ := r.tmap_surjective (u.inv ≫ₐ k.hom)
  have i : t.IsIso := Mor.isIso_iff.mpr ⟨r.epic_tmap.mp (e.symm ▸ u.inv_epic.seq k.hom_epic),
    r.monic_tmap.mp (e.symm ▸ u.inv_monic.seq k.hom_monic)⟩
  refine ⟨i.iso, ?_⟩
  change u.hom ≫ₐ r.tmap t = k.hom
  rw [e, IsoA.hom_inv_seq]

def pullTriv (a : ℝ) (hx : v.IsLocal X) : IsoA (v.shift a X) X :=
  (exists_pull h hx a).choose

theorem pullTriv_hom [IsTorsion X] (hx : v.IsLocal X) (ha : a + d = 0) :
    (w.triv d ((h.local_tor X).mpr hx)).hom ≫ₐ r.tmap (h.pullTriv a hx).hom =
      (h.torShiftIso ha X).hom := by
  obtain rfl : d = -a := by linarith
  exact (exists_pull h hx a).choose_spec

theorem pullTriv_nat (hx : v.IsLocal X) (hy : v.IsLocal Y) (g : Mor X Y) (a : ℝ) :
    (v.shift a).map g ≫ₐ (h.pullTriv a hy).hom =
      (h.pullTriv a hx).hom ≫ₐ g := by
  let := hx.isTorsion
  let := hy.isTorsion
  apply r.tmap_injective
  apply (w.triv (-a) ((h.local_tor Y).mpr hy)).hom_epic.cancel.mp
  rw [tmap_seq, tmap_seq, raₐ% (h.pullTriv_hom hy (add_neg_cancel a)), ← h.torShiftIso_nat,
    ← raₐ% (w.triv_nat _ _ ((h.local_tor X).mpr hx)),
    h.pullTriv_hom hx (add_neg_cancel a)]

theorem pullTriv_mul (hx : v.IsLocal X) (hl : a + b = c) :
    (v.shiftMul hl X).hom ≫ₐ (h.pullTriv c hx).hom =
      (v.shift b).map (h.pullTriv a hx).hom ≫ₐ (h.pullTriv b hx).hom := by
  let := hx.isTorsion
  suffices (h.pullTriv c hx).hom = (v.shiftMul hl X).inv ≫ₐ
      (v.shift b).map (h.pullTriv a hx).hom ≫ₐ (h.pullTriv b hx).hom by
    rw [this,IsoA.hom_inv_seq]
  apply r.tmap_injective
  have hr : -a + -b = -c := by linarith
  apply (w.triv (-c) ((h.local_tor X).mpr hx)).hom_epic.cancel.mp
  apply (w.shiftMul hr (r.tor X)).hom_epic.cancel.mp
  rw [h.pullTriv_hom _ (add_neg_cancel _),
    h.torShiftIso_mul (add_neg_cancel _) (add_neg_cancel _) _ hl,
    raₐ% w.triv_mul, tmap_seq, tmap_seq, Mor.seq_assoc (r.tmap _),
    raₐ% (h.pullTriv_hom _ (add_neg_cancel _)),
    ← raₐ% torShiftIso_nat, ← raₐ% AF.map_seq, h.pullTriv_hom _ (add_neg_cancel _)]

theorem pullTriv_zero (hx : v.IsLocal X) :
    h.pullTriv 0 hx = v.shiftUnit X := by
  have e := ((h.pullTriv 0 hx).hom_monic.cancel.mp (h.pullTriv_mul hx (zero_add 0)).symm)
  rw [Place.shiftMul_zero_add] at e
  apply IsoA.ext
  apply (v.shiftUnit (v.shift 0 X)).hom_epic.cancel.mp
  rw [← Place.shiftUnit_nat, ← Place.shiftUnit_nat, e]

theorem pullTriv_bundle (hx : v.IsLocal X) (a : ℝ) (A : R.Bundle) :
    (h.pullTriv a (hx.tensor_left A.obj)).hom =
      (tAssoc _ _ _).hom ≫ₐ A.obj ◁ₐ (h.pullTriv a hx).hom := by
  let := hx.isTorsion
  apply (tAssoc _ _ _).inv_epic.cancel.mp
  rw [IsoA.inv_hom_seq]
  apply r.tmap_injective
  apply (r.torMul A X).hom_epic.cancel.mp
  have j := r.torMul_nat A A (aid _) (h.pullTriv a hx).hom
  rw [map_aid] at j
  have hu := (h.local_tor X).mpr hx
  apply (w.triv (-a) (hu.tensor_left (r.bundle A).obj)).hom_epic.cancel.mp
  rw [tmap_seq,
    ← raₐ% (w.triv_nat _ _ ((h.local_tor _).mpr (hx.tensor_left A.obj))),
    raₐ% (h.pullTriv_hom _ (add_neg_cancel _)), torShiftIso_tensor, ← j, w.triv_tensor _ _ hu,
    Mor.seq_assoc, ← raₐ% wl_seq, h.pullTriv_hom _ (add_neg_cancel _)]

theorem pullTriv_tensor (hx : v.IsLocal X) (a : ℝ) (Y : R.C) :
    (h.pullTriv a (hx.tensor_left Y)).hom = (tAssoc _ _ _).hom ≫ₐ Y ◁ₐ (h.pullTriv a hx).hom := by
  obtain ⟨A,p,hA,hp⟩ := R.cover' Y
  let : IsBundle A := ⟨hA⟩
  have epi : ((v.shift a).map (p ▷ₐ X)).Epic :=
    (hp.tensor (IsoA.hom_epic (.refl X))).tensor (IsoA.hom_epic (.refl _))
  apply epi.cancel.mp
  rw [pullTriv_nat h (hx.tensor_left A)]
  erw [h.pullTriv_bundle hx a (.of A), Mor.seq_assoc, wl_seq_wr, v.shift_map,
    raₐ% tAssoc_nat, tMap_aid, wr_seq_wl]
  rfl

@[instance_reducible] def pullCentral : v.Central where
  triv t := h.pullTriv t
  nat _ {_ _} hx hy g := h.pullTriv_nat hx hy g _
  tensor _ Y {_} hx _ := h.pullTriv_tensor hx _ Y
  zero := h.pullTriv_zero
  mul {_ _ _} hl {_} hx := h.pullTriv_mul hx hl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects
