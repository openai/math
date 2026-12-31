module

public import OAI.NumberTheory.Langlands.Stern
public import OAI.NumberTheory.Langlands.LatticeModifications.RibOps
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rib.RibTape
import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Grade.LensMat

/-! # Palm calculus: rib operations -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
set_option backward.isDefEq.lazyProjDelta false

open LatticeModifications PIT Emission Filter
open scoped Ac

variable {K : Ac} [Tensor K] {I J : Type} [Serre.Available.{0}]
    {x : Cruise K I} {y : Cruise K J} {b : x.U.Branch y.U}

open Rib
section

variable {M : Machine I} {p q r : Batch M.N}
omit [Serre.Available]

private theorem rewind_eq (d : Rib p q) {f : Tape M q p}
    (h : d.band.seq f = Tape.id M p) : d.rewind = f := by
  rw [← Tape.seq_id d.rewind, ← h, rewind_band_seq]

private theorem rewind_refl : (refl p).rewind = Tape.id M p :=
  rewind_eq _ (by rw [band_refl, Tape.id_seq])

private theorem rewind_symm (d : Rib p q) : d.symm.rewind = d.band :=
  rewind_eq _ (by rw [band_symm, rewind_band])

private theorem rewind_trans (d : Rib p q) (e : Rib q r) :
    (d.trans e).rewind = e.rewind.seq d.rewind :=
  rewind_eq _ (by rw [band_trans, Tape.assoc, band_rewind_seq, band_rewind])

private theorem rewind_wl (d : Rib p q) :
    (d.wl r).rewind = d.rewind.wl r :=
  rewind_eq _ (by rw [band_wl, ← Tape.wl_seq, band_rewind, Tape.wl_id])

private theorem rewind_wr (d : Rib p q) :
    (d.wr r).rewind = d.rewind.wr r :=
  rewind_eq _ (by rw [band_wr, ← Tape.wr_seq, band_rewind, Tape.wr_id])

end

namespace Folio

variable {H : Helm x y b} {p q u : Batch x.M.N} {p' q' u' : Batch y.M.N}
    {r : Folio H p p'} {s : Folio H q q'} {t : Folio H u u'}
    {d : Rib p q} {d' : Rib p' q'}

abbrev Flies (r : Folio H p p') (s : Folio H q q') (d : Rib p q) (d' : Rib p' q') :=
  r.Wing s (.rib d) (.rib d')

theorem flies_iff : r.Flies s d d' ↔
    r.Trades s d.band d'.band ∧ s.Trades r d.rewind d'.rewind :=
  ⟨fun h => ⟨h.hom, h.inv⟩, fun h => ⟨h.1, h.2⟩⟩

namespace Flies

theorem refl (r : Folio H p p') : r.Flies r (.refl _) (.refl _) := by
  simp only [flies_iff, band_refl, rewind_refl]
  exact ⟨r.trades_id, r.trades_id⟩

theorem symm (h : r.Flies s d d') : s.Flies r d.symm d'.symm := by
  simp only [flies_iff, band_symm, rewind_symm]
  exact ⟨h.inv, h.hom⟩

theorem trans (h : r.Flies s d d') {e e'} (k : s.Flies t e e') :
    r.Flies t (d.trans e) (d'.trans e') := by
  simp only [flies_iff, band_trans, rewind_trans]
  exact ⟨h.hom.seq k.hom, k.inv.seq h.inv⟩

variable (t)

theorem wl (h : r.Flies s d d') : (t.mul r).Flies (t.mul s) (d.wl _) (d'.wl _) := by
  simp only [flies_iff, band_wl, rewind_wl]
  exact ⟨h.hom.wl t, h.inv.wl t⟩

theorem wr (h : r.Flies s d d') : (r.mul t).Flies (s.mul t) (d.wr _) (d'.wr _) := by
  simp only [flies_iff, band_wr, rewind_wr]
  exact ⟨h.hom.wr t, h.inv.wr t⟩

end Flies

variable (r s t)

theorem braid : (r.mul s).Flies (s.mul r) (.braid _ _) (.braid _ _) := by
  let D := r.console.zip s.console
  constructor
  · exact Stereo.dry
      (D.patch (fun _ u => (u.1.mul u.2, u.2.mul u.1))
        ((r.mul s).channel (s.mul r)))
      (fun d u => (PktPerm.braid u.1 u.2).hom d.R d.bench.A) (fun i h =>
        let C := (H.foot i h).grade
        C.mat_rows _ _ _ (fun j => C.ent_ofEq _ _ _ ((H.foot i h).lens.braid _ _)))
  · exact Stereo.dry
      (D.patch (fun _ u => (u.2.mul u.1, u.1.mul u.2))
        ((s.mul r).channel (r.mul s)))
      (fun d u => (PktPerm.braid u.1 u.2).inv d.R d.bench.A) (fun i h =>
        let C := (H.foot i h).grade
        C.mat_cols _ _ _ (fun j => C.ent_ofEq _ _ _ ((H.foot i h).lens.braid_inv _ _)))

theorem assoc : ((r.mul s).mul t).Flies (r.mul (s.mul t)) (.assoc _ _ _) (.assoc _ _ _) := by
  let D := (r.console.zip s.console).zip t.console
  constructor
  · exact Stereo.dry
      (D.patch (fun _ u => ((u.1.1.mul u.1.2).mul u.2, u.1.1.mul (u.1.2.mul u.2)))
        (((r.mul s).mul t).channel (r.mul (s.mul t))))
      (fun d u => (PktPerm.assoc u.1.1 u.1.2 u.2).hom d.R d.bench.A) (fun i h =>
        let C := (H.foot i h).grade
        C.mat_rows _ _ _ (fun _ => C.ent_ofEq _ _ _ ((H.foot i h).lens.assoc _ _ _)))
  · exact Stereo.dry
      (D.patch (fun _ u => (u.1.1.mul (u.1.2.mul u.2), (u.1.1.mul u.1.2).mul u.2))
        ((r.mul (s.mul t)).channel ((r.mul s).mul t)))
      (fun d u => (PktPerm.assoc u.1.1 u.1.2 u.2).inv d.R d.bench.A) (fun i h =>
        let C := (H.foot i h).grade
        C.mat_cols _ _ _ (fun _ => C.ent_ofEq _ _ _ ((H.foot i h).lens.assoc_inv _ _ _)))

theorem left : (H.foil.mul r).Flies r (.left _) (.left _) := by
  let D := r.console
  constructor
  · exact Stereo.dry
      (D.patch (fun _ u => ((Pkt.unit _ _).mul u, u))
        ((H.foil.mul r).channel r))
      (fun d u => (PktPerm.left u).hom d.R d.bench.A) (fun i h =>
        let C := (H.foot i h).grade
        C.mat_rows _ _ _ (fun _ => C.ent_ofEq _ _ _ ((H.foot i h).lens.lunit _)))
  · exact Stereo.dry
      (D.patch (fun _ u => (u, (Pkt.unit _ _).mul u))
        (r.channel (H.foil.mul r)))
      (fun d u => (PktPerm.left u).inv d.R d.bench.A) (fun i h =>
        let C := (H.foot i h).grade
        C.mat_cols _ _ _ (fun _ => C.ent_ofEq _ _ _ ((H.foot i h).lens.lunit_inv _)))

theorem right : (r.mul H.foil).Flies r (.right _) (.right _) := by
  let D := r.console
  constructor
  · exact Stereo.dry
      (D.patch (fun _ u => (u.mul (Pkt.unit _ _), u))
        ((r.mul H.foil).channel r))
      (fun d u => (PktPerm.right u).hom d.R d.bench.A) (fun i h =>
        let C := (H.foot i h).grade
        C.mat_rows _ _ _ (fun _ => C.ent_ofEq _ _ _ ((H.foot i h).lens.runit _)))
  · exact Stereo.dry
      (D.patch (fun _ u => (u, u.mul (Pkt.unit _ _)))
        (r.channel (r.mul H.foil)))
      (fun d u => (PktPerm.right u).inv d.R d.bench.A) (fun i h =>
        let C := (H.foot i h).grade
        C.mat_cols _ _ _ (fun _ => C.ent_ofEq _ _ _ ((H.foot i h).lens.runit_inv _)))

end Folio
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Galley
